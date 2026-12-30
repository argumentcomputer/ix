module

public import IxCK.Kernel.Checker.NativeTypes
public import IxCK.Kernel.Checker.FinalCheck
public import IxCK.Kernel.Checker.Indexed

@[expose] public section

/-!
# Pure-`Array` Cached `Circuit` Engine & Declaration Checkers (`Native`)

Additive cached twin of `IxCK/Kernel/Checker/Circuit.lean` and
`IxCK/Kernel/Checker/FinalCheck.lean` operating over:
* `HExpr md` (explicit O(1) 63-bit hash + 62-bit packed metadata, zero `@[computed_field]`);
* `FinalHEnv md` (immortal read-only Phase-A environment with O(1) 128-slot role array
  and `.packed .w64`-filtered open-addressed `KeyTable`, `mprotect(PROT_READ)` safe);
* `CheckCache md` (per-worker flat `.packed`-compatible `Array` caches for `whnfCore`,
  `whnf`, `infer`, `inferIO`, symmetric `defeq`, `lvlEquiv`, `constTyAt`, `constValAt`,
  kept warm across declarations in a batch with zero cross-thread mutable state).

Key design properties:
* **Zero `Std.HashMap`, zero `String` literals, zero `USize`, zero `unsafe`, zero `partial`,
  zero `csimp`**: every function is total and structurally terminating on explicit `Nat` fuel.
* **Certified `PtrEqReflect` fast paths**: preserves `hexprEqFO`, `levelEqFO`, `levelListEqFO`,
  `keyEqFO` so `IxCC`'s x86-64 `PtrEqReflect` prologue emits 2-instruction `cmp rdi, rsi; je`
  automatically.
* **No `whnfCoreC` pollution**: caches only at top-level `whnfCoreCached`, keeping recursive
  β/ι/proj steps inside `whnfCoreStepCached`.
* **ZFC soundness**: proved directly into `Ix.Kernel.Rules.{Red,Infer,DefEq,Annot}`,
  `Model.EnvModelT`, `Cached.StrongModel`, `no_proof_of_False`, and `checkBytesFinal_has_model`
  in `IxCK/Kernel/Verify/Native*.lean` and `IxCK/Kernel/Audit/FinalAudit.lean` using only
  `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Ix.Kernel

/-! ## Dedicated monomorphic result types (zero `Prod` with `Array UInt64`!) -/

inductive CacheRes (md : Mode) where
  | ok (val : HExpr md) (cache : CheckCache md)
  | err

inductive CacheBoolRes (md : Mode) where
  | ok (val : Bool) (cache : CheckCache md)
  | err

inductive CacheOptRes (md : Mode) where
  | ok (val : Option (HExpr md)) (cache : CheckCache md)
  | err

inductive CacheLvlRes (md : Mode) where
  | ok (val : Level) (cache : CheckCache md)
  | err

inductive CacheLvlPwRes (md : Mode) where
  | ok (val : Level) (pw : PropWhen) (cache : CheckCache md)
  | err

/-! ## Non-mutual `FinalHEnv` helper queries -/

structure HConstHead (md : Mode) where
  name : Key md
  levels : List Level

structure HBinderParts (md : Mode) where
  ty : HExpr md
  body : HExpr md
  bmeta : BinderMeta

structure HBinderPair (md : Mode) where
  ty₁ : HExpr md
  body₁ : HExpr md
  m₁ : BinderMeta
  ty₂ : HExpr md
  body₂ : HExpr md
  m₂ : BinderMeta

structure HProjParts (md : Mode) where
  structName : Key md
  idx : Nat
  sub : HExpr md

structure HCtorParts (md : Mode) where
  cv : HConstantVal md
  nParams : Nat
  nFields : Nat

structure HIndParts (md : Mode) where
  cv : HConstantVal md
  caps : IndCaps md

structure HRecParts (md : Mode) where
  cv : HConstantVal md
  majorIdx : Nat
  ruleParams : Nat
  rules : List (HRecRule md)

structure HUnfoldInfo (md : Mode) where
  key : Key md
  hint : ReducibilityHint
  levelParams : List LevelParam
  us : List Level
  value : HExpr md

structure HCtorShortcutInfo (md : Mode) where
  arity : Nat
  ctorLevelParamsLen : Nat
  indLevelParams : List LevelParam
  caps : IndCaps md

structure HIotaRecHead (md : Mode) where
  recName : Key md
  us : List Level
  cv : HConstantVal md
  majorIdx : Nat
  ruleParams : Nat
  rules : List (HRecRule md)
  args : List (HExpr md)

structure HIotaMajorRule (md : Mode) where
  ctorName : Key md
  usj : List Level
  cvj : HConstantVal md
  rule : HRecRule md
  margs : List (HExpr md)

structure HIotaMajorHit (md : Mode) where
  major : HExpr md
  mr : HIotaMajorRule md

structure HStructEtaHead (md : Mode) where
  us : List Level
  aArgs : List (HExpr md)
  T : Key md
  us' : List Level
  cvT : HConstantVal md
  caps : IndCaps md
  wArgs : List (HExpr md)

structure HStructUnitHead (md : Mode) where
  us' : List Level
  cvT : HConstantVal md
  wArgs : List (HExpr md)

inductive HRescuePlan (md : Mode) where
  | k (rl : HRecRule md) (cvj : HConstantVal md) (cnP : Nat) (T : Key md)
  | eta (rl : HRecRule md) (cvj : HConstantVal md) (T : Key md)
      (cvT : HConstantVal md) (caps : IndCaps md)
  | andR (rl : HRecRule md) (cvj : HConstantVal md) (cnP : Nat)
  | none

inductive HProjHeadAction (md : Mode) where
  | beta (lamFn : HExpr md) (bArgs : List (HExpr md))
  | constSpine (n : Key md) (us : List Level) (cArgsRev : List (HExpr md))
  | stuck

inductive HSameHeadAction (md : Mode) where
  | constEq (us us' : List Level) (as bs : List (HExpr md))
  | fvarEq (as bs : List (HExpr md))
  | none

inductive HStuckAction (md : Mode) where
  | okTrue
  | okFalse
  | eqLevel (u v : Level)
  | eqConst (us us' : List Level)
  | defeqPair (x y : HExpr md)
  | strLitL (st : String)
  | strLitR (st : String)
  | binders (isForall : Bool) (ty₁ body₁ : HExpr md) (m₁ : BinderMeta)
      (ty₂ body₂ : HExpr md) (m₂ : BinderMeta)
  | appApp (fn₁ fn₂ : HExpr md) (as₁ as₂ : List (HExpr md))
  | projSub (e₁ e₂ : HExpr md)
  | etaL (ty₁ body₁ : HExpr md) (m₁ : BinderMeta)
  | etaR (ty₂ body₂ : HExpr md) (m₂ : BinderMeta)
  | irrel

structure HExprPair (md : Mode) where
  lhs : HExpr md
  rhs : HExpr md

inductive HStrLitStep (md : Mode) where
  | cont (e' : HExpr md)
  | done (e : HExpr md)

@[inline] def hExprAsSort? {md : Mode} : HExpr md → Option Level
  | .sort _ _ u => some u | _ => none

@[inline] def hExprAsFvarIdx? {md : Mode} : HExpr md → Option Nat
  | .fvar _ _ i _ => some i | _ => none

@[inline] def hExprAsConst? {md : Mode} : HExpr md → Option (HConstHead md)
  | .const _ _ n us => some ⟨n, us⟩ | _ => none

@[inline] def hExprAsLam? {md : Mode} : HExpr md → Option (HBinderParts md)
  | .lam _ _ ty b bm => some ⟨ty, b, bm⟩ | _ => none

@[inline] def hExprAsForall? {md : Mode} : HExpr md → Option (HBinderParts md)
  | .forallE _ _ ty b bm => some ⟨ty, b, bm⟩ | _ => none

@[inline] def hExprAsProj? {md : Mode} : HExpr md → Option (HProjParts md)
  | .proj _ _ s i sub => some ⟨s, i, sub⟩ | _ => none

@[inline] def hExprIsApp {md : Mode} : HExpr md → Bool
  | .app _ _ _ _ => true
  | .bvar _ _ _ | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lam _ _ _ _ _
  | .forallE _ _ _ _ _ | .letE _ _ _ _ _ _ | .lit _ _ _ | .proj _ _ _ _ _ => false

@[inline] def hExprIsForall {md : Mode} : HExpr md → Bool
  | .forallE _ _ _ _ _ => true
  | .bvar _ _ _ | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .app _ _ _ _
  | .lam _ _ _ _ _ | .letE _ _ _ _ _ _ | .lit _ _ _ | .proj _ _ _ _ _ => false

/-- Zero-allocation O(1)-indexed check `ta == instantiateList e argsRev[base..base+count) d`
(explicit 10-constructor `HExpr` dispatch avoids wildcard join points in `IxCC`). -/
def hEqInstArrRevRangeGo {md : Mode} (argsRev : Array (HExpr md)) (base count d : Nat)
    (ta e : HExpr md) : Bool :=
  if Nat.ble (HExpr.bvarBound e) d then hexprEqFO ta e
  else
    match e with
    | .bvar _ _ i =>
      if Nat.blt i d then hexprEqFO ta e
      else
        let rel := i - d
        if Nat.blt rel count then hexprEqFO ta (argsRev.getD (base + rel) HExpr.dummy)
        else
          match ta with
          | .bvar _ _ j => Nat.beq j (d + (rel - count))
          | .fvar _ _ _ _ => false | .sort _ _ _ => false | .const _ _ _ _ => false
          | .app _ _ _ _ => false | .lam _ _ _ _ _ => false | .forallE _ _ _ _ _ => false
          | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
    | .app _ _ ef ea =>
      match ta with
      | .app _ _ tf ta' =>
        hEqInstArrRevRangeGo argsRev base count d ta' ea &&
          hEqInstArrRevRangeGo argsRev base count d tf ef
      | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
      | .const _ _ _ _ => false | .lam _ _ _ _ _ => false | .forallE _ _ _ _ _ => false
      | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
    | .lam _ _ ety eb ebm =>
      match ta with
      | .lam _ _ tty tb tbm =>
        binderMetaEqFO tbm ebm &&
          hEqInstArrRevRangeGo argsRev base count d tty ety &&
          hEqInstArrRevRangeGo argsRev base count (d + 1) tb eb
      | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
      | .const _ _ _ _ => false | .app _ _ _ _ => false | .forallE _ _ _ _ _ => false
      | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
    | .forallE _ _ ety eb ebm =>
      match ta with
      | .forallE _ _ tty tb tbm =>
        binderMetaEqFO tbm ebm &&
          hEqInstArrRevRangeGo argsRev base count d tty ety &&
          hEqInstArrRevRangeGo argsRev base count (d + 1) tb eb
      | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
      | .const _ _ _ _ => false | .app _ _ _ _ => false | .lam _ _ _ _ _ => false
      | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
    | .letE _ _ ety ev eb elm =>
      match ta with
      | .letE _ _ tty tv tb tlm =>
        letMetaEqFO tlm elm &&
          hEqInstArrRevRangeGo argsRev base count d tty ety &&
          hEqInstArrRevRangeGo argsRev base count d tv ev &&
          hEqInstArrRevRangeGo argsRev base count (d + 1) tb eb
      | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
      | .const _ _ _ _ => false | .app _ _ _ _ => false | .lam _ _ _ _ _ => false
      | .forallE _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
    | .proj _ _ es ei esub =>
      match ta with
      | .proj _ _ ts ti tsub =>
        Nat.beq ti ei && keyEqArr ts es &&
          hEqInstArrRevRangeGo argsRev base count d tsub esub
      | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
      | .const _ _ _ _ => false | .app _ _ _ _ => false | .lam _ _ _ _ _ => false
      | .forallE _ _ _ _ _ => false | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false
    | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => hexprEqFO ta e

@[inline] def hEqInstArrRevRange {md : Mode} (ta e : HExpr md) (argsRev : Array (HExpr md))
    (base count : Nat) (d : Nat := 0) : Bool :=
  if Nat.beq count 0 || Nat.ble (HExpr.bvarBound e) d then hexprEqFO ta e
  else if !hIsSmallMeta e.metaW then false
  else hEqInstArrRevRangeGo argsRev base count d ta e

def hExtractBinderPair {md : Mode} (isForall : Bool) (a b : HExpr md) : Option (HBinderPair md) :=
  if isForall then
    match hExprAsForall? a with
    | some p₁ =>
      match hExprAsForall? b with
      | some p₂ => some ⟨p₁.ty, p₁.body, p₁.bmeta, p₂.ty, p₂.body, p₂.bmeta⟩
      | none => none
    | none => none
  else
    match hExprAsLam? a with
    | some p₁ =>
      match hExprAsLam? b with
      | some p₂ => some ⟨p₁.ty, p₁.body, p₁.bmeta, p₂.ty, p₂.body, p₂.bmeta⟩
      | none => none
    | none => none

@[inline] def hCiAsCtorInfo? {md : Mode} : HConstInfo md → Option (HCtorParts md)
  | .ctorInfo cv nP nF _ _ => some ⟨cv, nP, nF⟩ | _ => none

@[inline] def hCiAsIndInfo? {md : Mode} : HConstInfo md → Option (HIndParts md)
  | .indInfo cv caps => some ⟨cv, caps⟩ | _ => none

@[inline] def hCiAsRecInfo? {md : Mode} : HConstInfo md → Option (HRecParts md)
  | .recInfo cv mI rP rs _ => some ⟨cv, mI, rP, rs⟩ | _ => none

def hFindRecRuleByCtor {md : Mode} (cj : Key md) : List (HRecRule md) → Option (HRecRule md)
  | [] => none
  | r :: rest => if keyEqArr r.ctor cj then some r else hFindRecRuleByCtor cj rest

@[inline] def hRecRuleK {md : Mode} : List (HRecRule md) → Bool
  | [rl] => rl.k
  | _ => false

@[inline] def hRecRuleFireIsInert {md : Mode} : HRecRuleFire md → Bool
  | .inert => true | .plain => false | .nested _ _ => false

def hRecFirePins {md : Mode} (lps : List LevelParam) (us : List Level)
    (prefixArgs : List (HExpr md)) (top : Nat) : List (HExpr md) → List (HExpr md)
  | [] => []
  | p :: ps =>
    hInstSpine prefixArgs top (hInstLevelParams lps us p) ::
      hRecFirePins lps us prefixArgs top ps

def hRecFireComparands {md : Mode} (rl : HRecRule md) (lps : List LevelParam) (us : List Level)
    (cvjLps : List LevelParam) (args : List (HExpr md)) (rP : Nat) :
    List Level × List (HExpr md) :=
  match rl.fire with
  | .plain => (levelSubstParamsFO lps us cvjLps, args.take rl.ctorParams)
  | .nested lvls pins =>
    (levelSubstListFO lps us lvls, hRecFirePins lps us (args.take rP) (rP - 1) pins)
  | .inert => ([], [])

/-! ## Cached constant-instantiation and level-equivalence helpers -/

/-- Cached level equivalence (`u ≡ v`) using `cache.lvlEquivC` + `levelEqFO` (`PtrEqReflect`). -/
@[inline] def isEquivLvlCached {md : Mode} (fuel : Nat) (u v : Level)
    (cache : CheckCache md) : CacheBoolRes md :=
  if levelEqFO u v then .ok true cache
  else
    let hit := cache.lvlEquivC.getRaw u v
    if hit == (2 : UInt8) then .ok true cache
    else if hit == (1 : UInt8) then .ok false cache
    else
      match Level.isEquivPure fuel u v with
      | none => .err
      | some b => .ok b (cache.setLvlEquiv u v b)

def isEquivLvlListCached {md : Mode} (fuel : Nat) :
    List Level → List Level → CheckCache md → CacheBoolRes md
  | [], [], cache => .ok true cache
  | l :: ls, r :: rs, cache =>
    match isEquivLvlCached fuel l r cache with
    | .err => .err
    | .ok false cache1 => .ok false cache1
    | .ok true cache1 => isEquivLvlListCached fuel ls rs cache1
  | _, _, cache => .ok false cache

/-- Cached level-instantiated constant type (zero cache touch when `us = []`). -/
@[inline] def constTyAtH {md : Mode} (cv : HConstantVal md) (us : List Level)
    (cache : CheckCache md) : HExpr md × CheckCache md :=
  match us with
  | [] => (cv.type, cache)
  | _ :: _ =>
    if Nat.beq (HExpr.maxLP cv.type) 0 then (cv.type, cache)
    else
      match cache.constTyC.get? cv.name us with
      | some ty => (ty, cache)
      | none =>
        let ⟨ty, c1⟩ := cache.instLevelParamsC cv.levelParams us cv.type
        (ty, c1.setConstTy cv.name us ty)

/-- Cached level-instantiated definition value (zero cache touch when `us = []`). -/
@[inline] def constValAtH {md : Mode} (k : Key md) (lps : List LevelParam) (us : List Level)
    (val : HExpr md) (cache : CheckCache md) : HExpr md × CheckCache md :=
  match us with
  | [] => (val, cache)
  | _ :: _ =>
    if Nat.beq (HExpr.maxLP val) 0 then (val, cache)
    else
      match cache.constValC.get? k us with
      | some v => (v, cache)
      | none =>
        let ⟨v, c1⟩ := cache.instLevelParamsC lps us val
        (v, c1.setConstVal k us v)

/-- Cached level-instantiated recursor rule RHS (zero cache touch when `us = []` or `maxLP = 0`). -/
@[inline] def ruleBodyAtH {md : Mode} (recKey ctorKey : Key md) (lps : List LevelParam)
    (us : List Level) (rhs : HExpr md) (cache : CheckCache md) : HExpr md × CheckCache md :=
  match us with
  | [] => (rhs, cache)
  | _ :: _ =>
    if Nat.beq (HExpr.maxLP rhs) 0 then (rhs, cache)
    else
      match cache.ruleBodyC.get? recKey ctorKey us with
      | some v => (v, cache)
      | none =>
        let ⟨v, c1⟩ := cache.instLevelParamsC lps us rhs
        (v, c1.setRuleBody recKey ctorKey us v)

/-! ## `FinalHEnv` environment guards and classifiers -/

@[inline] def hLitToCtorIfNat {md : Mode} (ctx : FinalHEnv md) (e : HExpr md) : HExpr md :=
  match e with
  | .lit _ _ (.natVal n) => if ctx.hasNat then hNatLitToCtor n else e
  | _ => e

def hIsCtorApp {md : Mode} (ctx : FinalHEnv md) (e : HExpr md) : Bool :=
  match hGetAppFn e with
  | .const _ _ c _ =>
    match ctx.find? c with
    | some (.ctorInfo _ _ _ _ _) => true
    | _ => false
  | _ => false

@[inline] def hIsUnitLikeTy {md : Mode} (ctx : FinalHEnv md) : HExpr md → Bool
  | .const _ _ c _ => keyEqArr c punitName && ctx.hasPUnit
  | _ => false

def hNatOpStored {md : Mode} (ctx : FinalHEnv md) (c : Key md) : Bool :=
  if ctx.natOps then
    match ctx.find? c with
    | some (.defnInfo _ _ _) => true
    | _ => false
  else false

def hNatAddTyOk {md : Mode} (ctx : FinalHEnv md) : Bool :=
  if ctx.natOps then
    match ctx.find? natAddName with
    | some (.defnInfo cv _ _) =>
      match cv.levelParams with
      | [] =>
        match cv.type with
        | .forallE _ _ (.const _ _ d₁ []) (.forallE _ _ (.const _ _ d₂ []) (.const _ _ c []) _) mb =>
          keyEqArr d₁ natName && keyEqArr d₂ natName && keyEqArr c natName && mb.pw.isNever
        | _ => false
      | _ :: _ => false
    | _ => false
  else false

def hTowerSlotsAll {md : Mode} (ctx : FinalHEnv md) (T : Key md) : Nat → Bool
  | 0 => true
  | n + 1 => hTowerSlotsAll ctx T n && (ctx.findProj? T n).isSome

def hRecSlotsAll {md : Mode} (ctx : FinalHEnv md) (T : Key md) : Nat → Bool
  | 0 => true
  | n + 1 =>
    hRecSlotsAll ctx T n &&
      match ctx.find? (projFnName T n) with
      | some (.recInfo _ _ _ _ _) => true
      | _ => false

def hEtaProjsTowerAcc {md : Mode} (T : Key md) (b : HExpr md) :
    Nat → List (HExpr md) → List (HExpr md)
  | 0, acc => acc
  | n + 1, acc => hEtaProjsTowerAcc T b n (HExpr.mkProj T n b :: acc)

def hEtaProjsRecAcc {md : Mode} (T : Key md) (us : List Level) (targs : List (HExpr md))
    (b : HExpr md) : Nat → List (HExpr md) → List (HExpr md)
  | 0, acc => acc
  | n + 1, acc =>
    let p := hMkAppN (HExpr.mkConst (projFnName T n) us) (targs ++ [b])
    hEtaProjsRecAcc T us targs b n (p :: acc)

def hEtaProjs {md : Mode} (ctx : FinalHEnv md) (T : Key md) (us : List Level)
    (targs : List (HExpr md)) (b : HExpr md) (nF : Nat) : List (HExpr md) :=
  if hTowerSlotsAll ctx T nF then hEtaProjsTowerAcc T b nF []
  else hEtaProjsRecAcc T us targs b nF []

def hEtaCtorShape {md : Mode} (ctx : FinalHEnv md) (a : HExpr md) : Bool :=
  let sp := hCollectAppSpineRev a
  match sp.fn with
  | .const _ _ c _ =>
    match ctx.find? c with
    | some (.ctorInfo _ cnP cnF _ _) => Nat.beq sp.argsRev.length (cnP + cnF)
    | _ => false
  | _ => false

def hEtaFabArgsE {md : Mode} (ctx : FinalHEnv md) (T : Key md) (ust : List Level)
    (targs : List (HExpr md)) (major : HExpr md) (nF : Nat) : List (HExpr md) :=
  targs ++ hEtaProjs ctx T ust targs major nF

def hHeadTypePW {md : Mode} (ctx : FinalHEnv md) : HExpr md → Nat → Option PropWhen
  | .const _ _ I us, n =>
    match ctx.find? I with
    | some ci =>
      if ci.isTowerEntry then none
      else
        let cv := ci.toConstantVal
        if Nat.beq us.length cv.levelParams.length then
          match hResidualPW (hPeelNeverPis cv.type n) with
          | some pw => some (substPWFO cv.levelParams us pw)
          | none => none
        else none
    | none => none
  | .fvar _ _ _ ty, n => hResidualPW (hPeelNeverPis ty n)
  | _, _ => none

def hTypeSortPW {md : Mode} (ctx : FinalHEnv md) : HExpr md → Option PropWhen
  | .forallE _ _ _ _ m => some m.pw
  | .sort _ _ _ => some .never
  | e@(.const _ _ _ _) => hHeadTypePW ctx e 0
  | e@(.fvar _ _ _ _) => hHeadTypePW ctx e 0
  | .app _ _ f _ => hHeadTypePW ctx (hGetAppFn f) (hNumArgs f + 1)
  | _ => none

def hHeadProofPW {md : Mode} (ctx : FinalHEnv md) : HExpr md → Option PropWhen
  | .const _ _ c us =>
    match ctx.find? c with
    | some ci =>
      if ci.isTowerEntry then none
      else
        let cv := ci.toConstantVal
        if Nat.beq us.length cv.levelParams.length then
          match hTypeSortPW ctx cv.type with
          | some pw => some (substPWFO cv.levelParams us pw)
          | none => none
        else none
    | none => none
  | .fvar _ _ _ ty => hTypeSortPW ctx ty
  | .sort _ _ _ | .forallE _ _ _ _ _ | .lit _ _ _ => some .never
  | _ => none

def hProofPW {md : Mode} (ctx : FinalHEnv md) : HExpr md → Option PropWhen
  | .lam _ _ _ _ m => some m.pw
  | e@(.const _ _ _ _) => hHeadProofPW ctx e
  | e@(.fvar _ _ _ _) => hHeadProofPW ctx e
  | .sort _ _ _ | .forallE _ _ _ _ _ | .lit _ _ _ => some .never
  | .app _ _ f _ => hHeadProofPW ctx (hGetAppFn f)
  | _ => none

def hProofFastPair {md : Mode} (ctx : FinalHEnv md) (a b : HExpr md) : ProofFastResult :=
  match hProofPW ctx a with
  | some pwa =>
    if pwIsPropFO pwa then
      match hProofPW ctx b with
      | some pwb => if pwIsPropFO pwb then .yes else .no
      | none => .slow
    else .no
  | none =>
    match hProofPW ctx b with
    | some pwb => if pwIsPropFO pwb then .slow else .no
    | none => .slow

def hCtorShortcutHead {md : Mode} (ctx : FinalHEnv md) (c : Key md) :
    Option (HCtorShortcutInfo md) :=
  match ctx.find? c with
  | some (.ctorInfo cvc nP nF (some T) _) =>
    if keyEqArr T natName then none
    else
      match ctx.find? T with
      | some (.indInfo cvT caps) =>
        if !caps.eta && !caps.unitlike then
          some ⟨nP + nF, cvc.levelParams.length, cvT.levelParams, caps⟩
        else none
      | _ => none
  | _ => none

def hClosedCtorHead {md : Mode} (ctx : FinalHEnv md) (e : HExpr md) : Option (Key md) :=
  match e with
  | .const _ _ c us =>
    match hCtorShortcutHead ctx c with
    | some info =>
      if Nat.beq 0 info.arity && Nat.beq us.length info.ctorLevelParamsLen &&
          Nat.beq us.length info.indLevelParams.length &&
          capsNeverZeroFO info.indLevelParams us info.caps then some c else none
    | none => none
  | .app _ _ _ _ =>
    let sp := hCollectAppSpineRev e
    match sp.fn with
    | .const _ _ c us =>
      match hCtorShortcutHead ctx c with
      | some info =>
        if Nat.beq sp.argsRev.length info.arity && Nat.beq us.length info.ctorLevelParamsLen &&
            Nat.beq us.length info.indLevelParams.length &&
            capsNeverZeroFO info.indLevelParams us info.caps then some c else none
      | none => none
    | _ => none
  | _ => none

def hClassifyCtorPair {md : Mode} (ctx : FinalHEnv md) (a b : HExpr md) : CtorPairAction md :=
  match hClosedCtorHead ctx a with
  | some cA =>
    match hClosedCtorHead ctx b with
    | some cB => if keyEqArr cA cB then .sameCtor else .diffCtor
    | none => .leftCtor cA
  | none =>
    match hClosedCtorHead ctx b with
    | some cB => .rightCtor cB
    | none => .neither

def hUnfoldInfo {md : Mode} (ctx : FinalHEnv md) (e : HExpr md) : Option (HUnfoldInfo md) :=
  match hGetAppFn e with
  | .const _ _ n us =>
    match ctx.find? n with
    | some (.defnInfo cv value hint) =>
      if Nat.beq us.length cv.levelParams.length then
        some ⟨n, hint, cv.levelParams, us, value⟩
      else none
    | _ => none
  | _ => none

@[inline] def hApplyUnfoldInfo {md : Mode} (info : HUnfoldInfo md) (e : HExpr md)
    (cache : CheckCache md) : HExpr md × CheckCache md :=
  let (v, cache1) := constValAtH info.key info.levelParams info.us info.value cache
  match e with
  | .app _ _ _ _ =>
    let sp := hCollectAppSpineArr e
    if hExprIsLam v && Nat.beq (HExpr.bvarBound e) 0 then
      let bp := hPeelBetaNeverArr v sp.argsRev.size
      if Nat.beq bp.consumed 0 then
        let ⟨r, cache2⟩ := cache1.mkAppNArrRevC v sp.argsRev
        (r, cache2)
      else
        let rem := sp.argsRev.size - bp.consumed
        let ⟨body', cache2⟩ := cache1.instArrRevRangeC bp.expr sp.argsRev rem bp.consumed 0
        if Nat.beq rem 0 then (body', cache2)
        else
          let ⟨r, cache3⟩ := cache2.mkAppNArrRevDropC body' sp.argsRev bp.consumed
          (r, cache3)
    else
      let ⟨r, cache2⟩ := cache1.mkAppNArrRevC v sp.argsRev
      (r, cache2)
  | _ => (v, cache1)

def hUnfoldDefinition {md : Mode} (ctx : FinalHEnv md) (e : HExpr md)
    (cache : CheckCache md) : Option (HExpr md) × CheckCache md :=
  match hUnfoldInfo ctx e with
  | none => (none, cache)
  | some info =>
    let (v, cache1) := hApplyUnfoldInfo info e cache
    (some v, cache1)

def hUnfoldConstHead {md : Mode} (ctx : FinalHEnv md) (e : HExpr md)
    (cache : CheckCache md) : Option (HExpr md) × CheckCache md :=
  match e with
  | .const _ _ n us =>
    match ctx.find? n with
    | some (.defnInfo cv value _) =>
      if Nat.beq us.length cv.levelParams.length then
        let (v, cache1) := constValAtH n cv.levelParams us value cache
        (some v, cache1)
      else (none, cache)
    | _ => (none, cache)
  | _ => (none, cache)

def hRecHeadArr {md : Mode} (ctx : FinalHEnv md) (n : Key md) (us : List Level)
    (argsRev : Array (HExpr md)) : Option (HIotaRecHead md) :=
  match ctx.find? n with
  | some (.recInfo cv mI rP rules _) =>
    let need := mI + 1
    if Nat.ble need argsRev.size && Nat.beq us.length cv.levelParams.length then
      let recArgs := hArrRevPrefixToList argsRev need (argsRev.size - need) []
      some ⟨n, us, cv, mI, rP, rules, recArgs⟩
    else none
  | _ => none

def hRecHead {md : Mode} (ctx : FinalHEnv md) (n : Key md) (us : List Level)
    (argsRev : List (HExpr md)) : Option (HIotaRecHead md) :=
  match ctx.find? n with
  | some (.recInfo cv mI rP rules _) =>
    let need := mI + 1
    if Nat.ble need argsRev.length && Nat.beq us.length cv.levelParams.length then
      let args := hListRevFast argsRev
      let recArgs := if Nat.beq argsRev.length need then args else args.take need
      some ⟨n, us, cv, mI, rP, rules, recArgs⟩
    else none
  | _ => none

def hIotaMajorRule {md : Mode} (ctx : FinalHEnv md) (rules : List (HRecRule md))
    (major : HExpr md) : Option (HIotaMajorRule md) :=
  let sp := hCollectAppSpineAcc major []
  match hExprAsConst? sp.fn with
  | none => none
  | some hd =>
    match ctx.find? hd.name with
    | some (.ctorInfo cv _ _ _ _) =>
      match hFindRecRuleByCtor hd.name rules with
      | none => none
      | some rl =>
        if Nat.beq sp.args.length (rl.ctorParams + rl.nfields) then
          some ⟨hd.name, hd.levels, cv, rl, sp.args⟩
        else none
    | _ => none

def hRescuePlan {md : Mode} (ctx : FinalHEnv md) (rules : List (HRecRule md))
    (major : HExpr md) : HRescuePlan md :=
  if hIsCtorApp ctx major then .none
  else
    match rules with
    | [rl] =>
      match ctx.find? rl.ctor with
      | some (.ctorInfo cvC nP _ (some T) _) =>
        match ctx.find? T with
        | some (.indInfo cvT caps) =>
          if rl.k then .k rl cvC nP T
          else if rl.eta then .eta rl cvC T cvT caps
          else if keyEqArr T andName then .andR rl cvC nP
          else .none
        | _ => .none
      | _ => .none
    | _ => .none

def hStructEtaHead {md : Mode} (ctx : FinalHEnv md) (a wtb : HExpr md) :
    Option (HStructEtaHead md) :=
  let spA := hCollectAppSpineAcc a []
  match hExprAsConst? spA.fn with
  | none => none
  | some hda =>
    match ctx.find? hda.name with
    | some (.ctorInfo cvC nP nF _ _) =>
      if Nat.beq spA.args.length (nP + nF) then
        let spW := hCollectAppSpineAcc wtb []
        match hExprAsConst? spW.fn with
        | none => none
        | some hdw =>
          match ctx.find? hdw.name with
          | some (.indInfo cvT caps) =>
            if caps.eta && optKeyEqFO caps.etaCtor (some hda.name) &&
                !keyListContainsFO reservedBasisNames hdw.name &&
                !keyListContainsFO reservedBasisNames hda.name &&
                Nat.beq spW.args.length caps.etaParams &&
                Nat.beq hdw.levels.length cvT.levelParams.length &&
                natListEqFO cvC.levelParams cvT.levelParams &&
                (hTowerSlotsAll ctx hdw.name caps.etaFields ||
                  hRecSlotsAll ctx hdw.name caps.etaFields) then
              some ⟨hda.levels, spA.args, hdw.name, hdw.levels, cvT, caps, spW.args⟩
            else none
          | _ => none
      else none
    | _ => none

def hStructUnitHead {md : Mode} (ctx : FinalHEnv md) (wta : HExpr md) :
    Option (HStructUnitHead md) :=
  let sp := hCollectAppSpineRev wta
  match hExprAsConst? sp.fn with
  | none => none
  | some hd =>
    match ctx.find? hd.name with
    | some (.indInfo cvT caps) =>
      if caps.unitlike && !keyListContainsFO reservedBasisNames hd.name &&
          Nat.beq sp.argsRev.length caps.unitParams &&
          Nat.beq hd.levels.length cvT.levelParams.length then
        some ⟨hd.levels, cvT, hListRevFast sp.argsRev⟩
      else none
    | _ => none

def hAndRescueSlotOk {md : Mode} (ctx : FinalHEnv md)
    (ctor : Key md) (nP : Nat) (ust : List Level) (j : Nat) : Bool :=
  match ctx.findProj? andName j with
  | some e =>
    keyEqArr e.ctor ctor && Nat.beq e.numParams nP && Nat.beq e.numFields 2 && e.fireOk ust
  | none => false

def hAndRescueSlots {md : Mode} (ctx : FinalHEnv md)
    (ctor : Key md) (nP : Nat) (ust : List Level) : Bool :=
  hAndRescueSlotOk ctx ctor nP ust 0 && hAndRescueSlotOk ctx ctor nP ust 1

def hNatAddSuccStep {md : Mode} (ctx : FinalHEnv md) (e : HExpr md) : Option (HExpr md) :=
  match hMatchNatAddSucc e with
  | .none => none
  | .step b k =>
    if ctx.hasNat && hNatAddTyOk ctx then
      some (HExpr.mkApp (HExpr.mkConst natSuccName []) (hNatAddLit b k))
    else none

def hStrLitWhnfStep {md : Mode} (ctx : FinalHEnv md) (s : String)
    (cache : CheckCache md) : HStrLitStep md × CheckCache md :=
  if ctx.hasStr then
    let eStr := hStrLitToCtor s
    let (uOpt, cache1) := hUnfoldDefinition ctx eStr cache
    match uOpt with
    | some eStr' => (.cont eStr', cache1)
    | none => (.done eStr, cache1)
  else (.done (HExpr.mkLit (.strVal s)), cache)

def hStrLitDefEqStepL {md : Mode} (ctx : FinalHEnv md) (st : String) (b' : HExpr md)
    (cache : CheckCache md) : Option (HExprPair md) × CheckCache md :=
  if ctx.hasStr then
    let (uOpt, cache1) := hUnfoldDefinition ctx (hStrLitToCtor st) cache
    match uOpt with
    | some eStr' => (some ⟨eStr', b'⟩, cache1)
    | none =>
      match hMatchStringOfList b' with
      | some x => (some ⟨hStrLitToCtorListNat st, x⟩, cache1)
      | none => (none, cache1)
  else (none, cache)

def hStrLitDefEqStepR {md : Mode} (ctx : FinalHEnv md) (a' : HExpr md) (st : String)
    (cache : CheckCache md) : Option (HExprPair md) × CheckCache md :=
  if ctx.hasStr then
    let (uOpt, cache1) := hUnfoldDefinition ctx (hStrLitToCtor st) cache
    match uOpt with
    | some eStr' => (some ⟨a', eStr'⟩, cache1)
    | none =>
      match hMatchStringOfList a' with
      | some x => (some ⟨x, hStrLitToCtorListNat st⟩, cache1)
      | none => (none, cache1)
  else (none, cache)

def hClassifyProjHead {md : Mode} (fn' : HExpr md) (argsRev : List (HExpr md)) :
    HProjHeadAction md :=
  match fn' with
  | .lam _ _ _ _ _ => .beta fn' (hListRevFast argsRev)
  | .const _ _ n us => .constSpine n us argsRev
  | .app _ _ _ _ =>
    let sp := hCollectAppSpineRev fn'
    match hExprAsConst? sp.fn with
    | some hd => .constSpine hd.name hd.levels (argsRev ++ sp.argsRev)
    | none => .stuck
  | _ => .stuck

def hSameHeadMatch {md : Mode} (a' b' : HExpr md) : HSameHeadAction md :=
  let spA := hCollectAppSpineRev a'
  let spB := hCollectAppSpineRev b'
  match spA.fn with
  | .const _ _ n us =>
    match hExprAsConst? spB.fn with
    | some hd =>
      if keyEqArr n hd.name && Nat.beq spA.argsRev.length spB.argsRev.length then
        .constEq us hd.levels spA.argsRev spB.argsRev
      else .none
    | none => .none
  | .fvar _ _ i _ =>
    match hExprAsFvarIdx? spB.fn with
    | some j =>
      if Nat.beq i j && Nat.beq spA.argsRev.length spB.argsRev.length then
        .fvarEq spA.argsRev spB.argsRev
      else .none
    | none => .none
  | _ => .none

def hStuckEtaROrIrrel {md : Mode} : HExpr md → HStuckAction md
  | .lam _ _ ty₂ body₂ m₂ => .etaR ty₂ body₂ m₂
  | _ => .irrel

def hStuckStrLitROrEtaROrIrrel {md : Mode} : HExpr md → HStuckAction md
  | .lam _ _ ty₂ body₂ m₂ => .etaR ty₂ body₂ m₂
  | .lit _ _ (.strVal st) => .strLitR st
  | _ => .irrel

def hClassifyStuckLitL {md : Mode} (l₁ : Literal) (b' : HExpr md) : HStuckAction md :=
  match l₁ with
  | .strVal st =>
    match b' with
    | .lit _ _ l₂ => if litEqFO (.strVal st) l₂ then .okTrue else .okFalse
    | .const _ _ _ _ | .app _ _ _ _ | .fvar _ _ _ _ | .proj _ _ _ _ _ => .strLitL st
    | .lam _ _ ty₂ body₂ m₂ => .etaR ty₂ body₂ m₂
    | _ => .irrel
  | .natVal n =>
    match b' with
    | .lit _ _ l₂ => if litEqFO (.natVal n) l₂ then .okTrue else .okFalse
    | .const _ _ c [] =>
      if keyEqArr c natZeroName then (if Nat.beq n 0 then .okTrue else .okFalse) else .irrel
    | .app _ _ (.const _ _ c []) x =>
      match n with
      | 0 => .irrel
      | k + 1 =>
        if keyEqArr c natSuccName then .defeqPair (HExpr.mkLit (.natVal k)) x else .irrel
    | .lam _ _ ty₂ body₂ m₂ => .etaR ty₂ body₂ m₂
    | _ => .irrel

def hClassifyStuckConst {md : Mode} (n : Key md) (us : List Level) (b' : HExpr md) :
    HStuckAction md :=
  match b' with
  | .lit _ _ (.natVal k) =>
    match us with
    | [] => if keyEqArr n natZeroName then (if Nat.beq k 0 then .okTrue else .okFalse) else .irrel
    | _ :: _ => .irrel
  | .lit _ _ (.strVal st) => .strLitR st
  | .const _ _ n' us' => if keyEqArr n n' then .eqConst us us' else .irrel
  | .lam _ _ ty₂ body₂ m₂ => .etaR ty₂ body₂ m₂
  | _ => .irrel

def hClassifyStuckApp {md : Mode} (f₁ a₁ b' : HExpr md) : HStuckAction md :=
  match b' with
  | .lit _ _ (.natVal n) =>
    match f₁ with
    | .const _ _ c [] =>
      match n with
      | 0 => .irrel
      | k + 1 => if keyEqArr c natSuccName then .defeqPair a₁ (HExpr.mkLit (.natVal k)) else .irrel
    | _ => .irrel
  | .lit _ _ (.strVal st) => .strLitR st
  | .app _ _ _ _ =>
    let sp1 := hCollectAppSpineRev f₁
    let args1 := a₁ :: sp1.argsRev
    let sp2 := hCollectAppSpineRev b'
    if Nat.beq args1.length sp2.argsRev.length then
      .appApp sp1.fn sp2.fn args1 sp2.argsRev
    else .irrel
  | .lam _ _ ty₂ body₂ m₂ => .etaR ty₂ body₂ m₂
  | _ => .irrel

def hClassifyStuck {md : Mode} (a' b' : HExpr md) : HStuckAction md :=
  match a' with
  | .sort _ _ u =>
    match hExprAsSort? b' with
    | some v => .eqLevel u v
    | none => hStuckEtaROrIrrel b'
  | .lit _ _ l₁ => hClassifyStuckLitL l₁ b'
  | .const _ _ n us => hClassifyStuckConst n us b'
  | .fvar _ _ i _ =>
    match hExprAsFvarIdx? b' with
    | some j => if Nat.beq i j then .okTrue else .irrel
    | none => hStuckStrLitROrEtaROrIrrel b'
  | .forallE _ _ ty₁ body₁ m₁ =>
    match hExprAsForall? b' with
    | some p => .binders true ty₁ body₁ m₁ p.ty p.body p.bmeta
    | none => hStuckEtaROrIrrel b'
  | .lam _ _ ty₁ body₁ m₁ =>
    match hExprAsLam? b' with
    | some p => .binders false ty₁ body₁ m₁ p.ty p.body p.bmeta
    | none => .etaL ty₁ body₁ m₁
  | .app _ _ f₁ a₁ => hClassifyStuckApp f₁ a₁ b'
  | .proj _ _ s₁ i₁ e₁ =>
    match hExprAsProj? b' with
    | some p =>
      if keyEqArr s₁ p.structName && Nat.beq i₁ p.idx then .projSub e₁ p.sub else .irrel
    | none => hStuckStrLitROrEtaROrIrrel b'
  | .bvar _ _ _ => hStuckEtaROrIrrel b'
  | .letE _ _ _ _ _ _ => hStuckEtaROrIrrel b'

@[inline] def hProjEntryTypeAtClosedRev? {md : Mode} (entry : HProjEntry md)
    (us : List Level) (targsRev : List (HExpr md)) (pe : HExpr md) : Option (HExpr md) :=
  let subs := pe :: targsRev
  if hAllBVarClosed subs then
    some (hInstListClosed (hInstLevelParams entry.levelParams us entry.body) subs 0)
  else none

@[inline] def hProjEntryTypeAtClosedRevC {md : Mode} (entry : HProjEntry md)
    (us : List Level) (targsRev : List (HExpr md)) (pe : HExpr md)
    (cache : CheckCache md) : CacheRes md :=
  let subs := pe :: targsRev
  if hAllBVarClosed subs then
    let ⟨b1, c1⟩ := cache.instLevelParamsC entry.levelParams us entry.body
    let ⟨b2, c2⟩ := c1.instListClosedC b1 subs 0
    .ok b2 c2
  else .err

/-- Linear-RC result for iota major preparation (returns no stale cache on `.err`). -/
inductive IotaPrepRes (md : Mode) where
  | ok (hit : Option (HIotaMajorHit md)) (cache : CheckCache md)
  | err

/-- Linear-RC result for binder `PropWhen` inference inside `annotateCached`. -/
inductive AnnotPWRes (md : Mode) where
  | ok (pw : PropWhen) (cache : CheckCache md)
  | err

/-- Flush accumulated `whnfLoopCached` chain keys into `cache.whnfC` when `out` has
`fvarBoundLe depth out` (every key in `pend` satisfies `depth ≤ fvarBound p`). -/
@[inline] def flushWhnfPend {md : Mode} (depth : Nat) (pend : List (HExpr md))
    (out : HExpr md) (cache : CheckCache md) : CacheRes md :=
  match pend with
  | [] => .ok out cache
  | _ :: _ =>
    if HExpr.fvarBoundLe depth out then
      .ok out (cache.storeWhnfChain pend out)
    else .ok out cache

/-- Zero-allocation unboxed classification of an `.app` spine head for `whnfCoreCached`. -/
inductive WhnfAppKind where
  | stuck
  | stepNonProj
  | stepProj

@[inline] def WhnfAppKind.isStuck : WhnfAppKind → Bool
  | .stuck => true | .stepNonProj => false | .stepProj => false

@[inline] def WhnfAppKind.isProj : WhnfAppKind → Bool
  | .stepProj => true | .stuck => false | .stepNonProj => false

/-- Classify an `.app` spine head & arity in ONE tail-recursive walk with zero heap allocation
(fuses `hGetAppFn`, `hNumArgs`, and `hHeadIsProj`). -/
def hClassifyWhnfAppGo {md : Mode} (ctx : FinalHEnv md) : HExpr md → Nat → WhnfAppKind
  | .app _ _ f _, n => hClassifyWhnfAppGo ctx f (n + 1)
  | .lam _ _ _ _ _, _ | .letE _ _ _ _ _ _, _ | .bvar _ _ _, _ => .stepNonProj
  | .proj _ _ _ _ _, _ => .stepProj
  | .const _ _ name _, n =>
    match ctx.find? name with
    | some (.recInfo _ mI _ _ _) => if Nat.ble (mI + 1) n then .stepNonProj else .stuck
    | _ => .stuck
  | .sort _ _ _, _ | .fvar _ _ _ _, _ | .forallE _ _ _ _ _, _ | .lit _ _ _, _ => .stuck

/-! ## Cached core reduction, definitional equality, and io-grade inference -/

mutual

/-- First-order cached `reduceNat` (all 15 certified `Nat` operations, arbitrary precision). -/
def reduceNatCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → CheckCache md → CacheOptRes md
  | 0, _, _, _, _ => .err
  | fuel + 1, ctx, depth, e, cache =>
    match hClassifyNatRed e with
    | .none => .ok none cache
    | .succ b =>
      if ctx.hasNat then
        match whnfCached fuel ctx depth b cache with
        | .err => .err
        | .ok wa c1 =>
          match hRawNatLit? wa with
          | some n =>
            if hNatFitsHalfMax n then .ok (some (HExpr.mkLit (.natVal (n + 1)))) c1
            else .ok none c1
          | none => .ok none c1
      else .ok none cache
    | .pred b =>
      if hNatOpStored ctx natPredName then
        match whnfCached fuel ctx depth b cache with
        | .err => .err
        | .ok wa c1 =>
          match hRawNatLit? wa with
          | some n => .ok (some (HExpr.mkLit (.natVal (n - 1)))) c1
          | none => .ok none c1
      else .ok none cache
    | .bin c a b =>
      if isNatBinOp c && hNatOpStored ctx c then
        match whnfCached fuel ctx depth a cache with
        | .err => .err
        | .ok wa c1 =>
          match hRawNatLit? wa with
          | some n₁ =>
            match whnfCached fuel ctx depth b c1 with
            | .err => .err
            | .ok wb c2 =>
              match hRawNatLit? wb with
              | some n₂ => .ok (hNatOpResult c n₁ n₂) c2
              | none => .ok none c2
          | none =>
            if keyEqArr c natAddName && ctx.hasNat && hNatAddTyOk ctx then
              match hRawNatLit? b with
              | some n₂ => if Nat.beq n₂ 0 then .ok (some a) c1 else .ok none c1
              | none => .ok none c1
            else .ok none c1
      else .ok none cache
termination_by structural fuel => fuel

/-- Cached `iotaRec` over `FinalHEnv` with direct K-major, `hSlotsNever`, and `.never`-λ peeling. -/
def iotaRecCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HIotaRecHead md → CheckCache md → CacheOptRes md
  | 0, _, _, _, _ => .err
  | fuel + 1, ctx, depth, h, cache =>
    let rawMajor := h.args.getD h.majorIdx HExpr.dummy
    let prepHit : IotaPrepRes md :=
      if hRecRuleK h.rules then
        match hIotaMajorRule ctx h.rules rawMajor with
        | some mr => .ok (some ⟨rawMajor, mr⟩) cache
        | none =>
          match majorToCtorCached fuel ctx depth h.rules rawMajor cache with
          | .err => .err
          | .ok majorK c1 =>
            if hexprEqFO majorK rawMajor then .ok none c1
            else
              match hIotaMajorRule ctx h.rules majorK with
              | some mr => .ok (some ⟨majorK, mr⟩) c1
              | none => .ok none c1
      else
        match hNatAddSuccStep ctx rawMajor with
        | some majorS =>
          match hIotaMajorRule ctx h.rules majorS with
          | some mr => .ok (some ⟨majorS, mr⟩) cache
          | none => .ok none cache
        | none =>
          match whnfCached fuel ctx depth rawMajor cache with
          | .err => .err
          | .ok major₀ c1 =>
            match hNatAddSuccStep ctx major₀ with
            | some majorS =>
              match hIotaMajorRule ctx h.rules majorS with
              | some mr => .ok (some ⟨majorS, mr⟩) c1
              | none => .ok none c1
            | none =>
              let litRes : CacheRes md :=
                match hClassifyLit major₀ with
                | .strExpand s =>
                  let (step, c2) := hStrLitWhnfStep ctx s c1
                  match step with
                  | .cont eStr' => whnfCached fuel ctx depth eStr' c2
                  | .done eStr => .ok eStr c2
                | .natCtor n => .ok (hLitToCtorIfNat ctx (HExpr.mkLit (.natVal n))) c1
                | .keep => .ok major₀ c1
              match litRes with
              | .err => .err
              | .ok major₁ c2 =>
                match hIotaMajorRule ctx h.rules major₁ with
                | some mr => .ok (some ⟨major₁, mr⟩) c2
                | none =>
                  match majorToCtorCached fuel ctx depth h.rules major₁ c2 with
                  | .err => .err
                  | .ok major c3 =>
                    if hexprEqFO major major₁ then .ok none c3
                    else
                      match hIotaMajorRule ctx h.rules major with
                      | some mr => .ok (some ⟨major, mr⟩) c3
                      | none => .ok none c3
    match prepHit with
    | .err => .err
    | .ok none c1 => .ok none c1
    | .ok (some hit) c1 =>
      let major := hit.major
      let mr := hit.mr
      if hRecRuleFireIsInert mr.rule.fire then .err
      else
        let comps := hRecFireComparands mr.rule h.cv.levelParams h.us
          mr.cvj.levelParams h.args h.ruleParams
        match isEquivLvlListCached fuel mr.usj comps.1 c1 with
        | .err => .err
        | .ok false c2 => .ok none c2
        | .ok true c2 =>
          let paramStep : CacheBoolRes md :=
            if mr.rule.compareParams then
              defEqListCached fuel ctx depth (mr.margs.take mr.rule.ctorParams) comps.2 c2
            else .ok true c2
          match paramStep with
          | .err => .err
          | .ok false c3 => .ok none c3
          | .ok true c3 =>
            let recArity := h.majorIdx + 1
            let ok1Step : CacheBoolRes md :=
              if hSlotsNever h.cv.type recArity then .ok true c3
              else
                let (recTyInst, c3a) := constTyAtH h.cv h.us c3
                if hSlotsNever recTyInst recArity then .ok true c3a
                else iotaCertsSpineCached fuel ctx depth true recTyInst []
                  (h.args.take h.majorIdx ++ [major]) c3a
            match ok1Step with
            | .err => .err
            | .ok false c4 => .ok none c4
            | .ok true c4 =>
              let ctorArity := mr.rule.ctorParams + mr.rule.nfields
              let needIdx := !Nat.beq h.majorIdx h.ruleParams
              let ok2Step : CacheBoolRes md :=
                if hSlotsNever mr.cvj.type ctorArity && !needIdx then .ok true c4
                else
                  let (ctorTyInst, c4a) := constTyAtH mr.cvj mr.usj c4
                  let step2 : CacheBoolRes md :=
                    if hSlotsNever mr.cvj.type ctorArity || hSlotsNever ctorTyInst ctorArity then
                      .ok true c4a
                    else iotaCertsSpineCached fuel ctx depth true ctorTyInst [] mr.margs c4a
                  match step2 with
                  | .err => .err
                  | .ok false c5 => .ok false c5
                  | .ok true c5 =>
                    if !needIdx then .ok true c5
                    else
                      match hPiResidual ctorTyInst mr.margs with
                      | some residual =>
                        defEqListCached fuel ctx depth
                          ((hGetAppArgs residual).drop mr.rule.ctorParams)
                          ((h.args.take h.majorIdx).drop h.ruleParams) c5
                      | none => .ok false c5
              match ok2Step with
              | .err => .err
              | .ok false c5 => .ok none c5
              | .ok true c5 =>
                let (rhsInst, c6) := ruleBodyAtH h.recName mr.ctorName h.cv.levelParams h.us mr.rule.rhs c5
                let rhsArgs := h.args.take h.ruleParams ++ mr.margs.drop mr.rule.ctorParams
                if hExprIsLam rhsInst && hAllBVarClosed rhsArgs then
                  let bp := hPeelBetaNever rhsInst [] rhsArgs
                  let ⟨body', c7⟩ := c6.instListClosedC bp.expr bp.subsRev 0
                  match bp.rest with
                  | [] => .ok (some body') c7
                  | _ :: _ =>
                    let ⟨appR, c8⟩ := c7.mkAppNC body' bp.rest
                    .ok (some appR) c8
                else
                  let ⟨appR, c7⟩ := c6.mkAppNC rhsInst rhsArgs
                  .ok (some appR) c7
termination_by structural fuel => fuel

/-- Cached `majorToCtor` (K rescue, structure-η rescue, `And` rescue). -/
def majorToCtorCached {md : Mode} :
    Nat → FinalHEnv md → Nat → List (HRecRule md) → HExpr md → CheckCache md → CacheRes md
  | 0, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, rules, major, cache =>
    match hRescuePlan ctx rules major with
    | .none => .ok major cache
    | .k rl cvj cnP T =>
      match inferIOCached fuel ctx depth major cache with
      | .err => .err
      | .ok tm c1 =>
        match whnfCached fuel ctx depth tm c1 with
        | .err => .err
        | .ok tmaj c2 =>
          let sp := hCollectAppSpineAcc tmaj []
          match hExprAsConst? sp.fn with
          | none => .ok major c2
          | some hd =>
            if keyEqArr hd.name T && Nat.beq cvj.levelParams.length hd.levels.length &&
                Nat.ble cnP sp.args.length then
              let kArgs := sp.args.take cnP
              let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) kArgs
              if !HExpr.looseBVarsBounded 0 fab then .ok major c2
              else
                let ⟨wsOk, c2w⟩ := hExprListWscopedC depth kArgs c2
                if !wsOk then .ok major c2w
                else
                  let ⟨subOk, c2s⟩ := hExprListFvarLeavesSubC major kArgs c2w
                  if !subOk then .ok major c2s
                  else
                    let (ctorTy, c2a) := constTyAtH cvj hd.levels c2s
                    match iotaCertsSpineCached fuel ctx depth false ctorTy [] kArgs c2a with
                    | .err => .err
                    | .ok false c3 => .ok major c3
                    | .ok true c3 =>
                      match inferIOCached fuel ctx depth fab c3 with
                      | .err => .err
                      | .ok tf c4 =>
                        match defeqCached fuel ctx depth true tmaj tf c4 with
                        | .err => .err
                        | .ok false c5 => .ok major c5
                        | .ok true c5 =>
                          match proofIrrelCached fuel ctx depth fab major c5 with
                          | .err => .err
                          | .ok true c6 => .ok fab c6
                          | .ok false c6 => .ok major c6
            else .ok major c2
    | .eta rl cvj T cvT caps =>
      match inferIOCached fuel ctx depth major cache with
      | .err => .err
      | .ok tm c1 =>
        match whnfCached fuel ctx depth tm c1 with
        | .err => .err
        | .ok tmaj c2 =>
          let sp := hCollectAppSpineAcc tmaj []
          match hExprAsConst? sp.fn with
          | none => .ok major c2
          | some hd =>
            if keyEqArr hd.name T && Nat.beq sp.args.length caps.etaParams &&
                Nat.beq hd.levels.length cvT.levelParams.length &&
                capsNeverZeroFO cvT.levelParams hd.levels caps &&
                (hTowerSlotsAll ctx T caps.etaFields || hRecSlotsAll ctx T caps.etaFields) then
              let fabArgs := hEtaFabArgsE ctx T hd.levels sp.args major caps.etaFields
              let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) fabArgs
              if !HExpr.looseBVarsBounded 0 fab then .ok major c2
              else
                let ⟨majOk, c2m⟩ :=
                  if Nat.beq caps.etaFields 0 then ⟨true, c2⟩ else hWscopedC depth major c2
                if !majOk then .ok major c2m
                else
                  let ⟨wsOk, c2w⟩ := hExprListWscopedC depth sp.args c2m
                  if !wsOk then .ok major c2w
                  else
                    let ⟨subOk, c2s⟩ := hExprListFvarLeavesSubC major sp.args c2w
                    if !subOk then .ok major c2s
                    else
                      let (ctorTy, c2a) := constTyAtH cvj hd.levels c2s
                      match iotaCertsSpineCached fuel ctx depth false ctorTy [] fabArgs c2a with
                      | .err => .err
                      | .ok false c3 => .ok major c3
                      | .ok true c3 =>
                        match structEtaCertWithCached fuel ctx depth fab major tmaj c3 with
                        | .err => .err
                        | .ok true c4 => .ok fab c4
                        | .ok false c4 =>
                          if Nat.beq caps.etaFields 0 then
                            match proofIrrelCached fuel ctx depth fab major c4 with
                            | .err => .err
                            | .ok true c5 => .ok fab c5
                            | .ok false c5 => .ok major c5
                          else .ok major c4
            else .ok major c2
    | .andR rl cvj cnP =>
      match inferIOCached fuel ctx depth major cache with
      | .err => .err
      | .ok tm c1 =>
        match whnfCached fuel ctx depth tm c1 with
        | .err => .err
        | .ok tmaj c2 =>
          let sp := hCollectAppSpineAcc tmaj []
          match hExprAsConst? sp.fn with
          | none => .ok major c2
          | some hd =>
            if keyEqArr hd.name andName && Nat.beq sp.args.length cnP &&
                Nat.beq cvj.levelParams.length hd.levels.length &&
                hAndRescueSlots ctx rl.ctor cnP hd.levels then
              let fabArgs := sp.args ++ [HExpr.mkProj andName 0 major, HExpr.mkProj andName 1 major]
              let fab := hMkAppN (HExpr.mkConst rl.ctor hd.levels) fabArgs
              if !HExpr.looseBVarsBounded 0 fab then .ok major c2
              else
                let ⟨majOk, c2m⟩ := hWscopedC depth major c2
                if !majOk then .ok major c2m
                else
                  let ⟨wsOk, c2w⟩ := hExprListWscopedC depth sp.args c2m
                  if !wsOk then .ok major c2w
                  else
                    let ⟨subOk, c2s⟩ := hExprListFvarLeavesSubC major sp.args c2w
                    if !subOk then .ok major c2s
                    else
                      let (ctorTy, c2a) := constTyAtH cvj hd.levels c2s
                      match iotaCertsSpineCached fuel ctx depth false ctorTy [] fabArgs c2a with
                      | .err => .err
                      | .ok false c3 => .ok major c3
                      | .ok true c3 =>
                        match inferIOCached fuel ctx depth fab c3 with
                        | .err => .err
                        | .ok tf c4 =>
                          match defeqCached fuel ctx depth true tmaj tf c4 with
                          | .err => .err
                          | .ok false c5 => .ok major c5
                          | .ok true c5 =>
                            match proofIrrelCached fuel ctx depth fab major c5 with
                            | .err => .err
                            | .ok true c6 => .ok fab c6
                            | .ok false c6 => .ok major c6
            else .ok major c2
termination_by structural fuel => fuel

/-- Cached `structEtaCertWith`. -/
def structEtaCertWithCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → HExpr md → HExpr md → CheckCache md → CacheBoolRes md
  | 0, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, a, b, wtb, cache =>
    match hStructEtaHead ctx a wtb with
    | none => .ok false cache
    | some h =>
      match isEquivLvlListCached fuel h.us h.us' cache with
      | .err => .err
      | .ok false c1 => .ok false c1
      | .ok true c1 =>
        let (indTy, c1a) := constTyAtH h.cvT h.us' c1
        match iotaCertsSpineCached fuel ctx depth false indTy [] h.wArgs c1a with
        | .err => .err
        | .ok false c2 => .ok false c2
        | .ok true c2 =>
          let projStep : CacheBoolRes md :=
            if hTowerSlotsAll ctx h.T h.caps.etaFields then .ok true c2
            else structEtaProjCertsCached fuel ctx depth h.T h.us' h.wArgs b
              h.cvT.levelParams (List.range h.caps.etaFields) c2
          match projStep with
          | .err => .err
          | .ok false c3 => .ok false c3
          | .ok true c3 =>
            match defEqListCached fuel ctx depth (h.aArgs.take h.caps.etaParams) h.wArgs c3 with
            | .err => .err
            | .ok false c4 => .ok false c4
            | .ok true c4 =>
              defEqListCached fuel ctx depth (h.aArgs.drop h.caps.etaParams)
                (hEtaProjs ctx h.T h.us' h.wArgs b h.caps.etaFields) c4
termination_by structural fuel => fuel

/-- Core definitional equality on already-`whnfCore`'d `(a', b')`. -/
def defeqCoreCached {md : Mode} :
    Nat → FinalHEnv md → Nat → Bool → HExpr md → HExpr md → CheckCache md → CacheBoolRes md
  | 0, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, pi, a', b', cache =>
    if hexprEqFO a' b' then .ok true cache
    else
      let k := HExpr.clampDepthPair depth a' b'
      if Nat.blt k depth then defeqCoreCached fuel ctx k pi a' b' cache
      else
        let piRes : ProofFastResult :=
          if pi && !hExprQuickPair a' b' then hProofFastPair ctx a' b' else .no
        match (if proofFastIsYesFO piRes then CacheBoolRes.ok true cache
               else if proofFastIsNoFO piRes then .ok false cache
               else propIrrelCached fuel ctx depth a' b' cache) with
        | .err => .err
        | .ok true c1 => .ok true c1
        | .ok false c1 =>
          let redL : CacheOptRes md :=
            if hIsNatRedCandidate a' && Nat.beq (HExpr.fvarBound a') 0 then
              reduceNatCached fuel ctx 0 a' c1
            else .ok none c1
          match redL with
          | .err => .err
          | .ok (some a₂) c2 =>
            if hExprIsLit a₂ then defeqCoreCached fuel ctx depth true a₂ b' c2
            else
              match whnfCoreCached fuel ctx true depth a₂ c2 with
              | .err => .err
              | .ok a₂' c3 => defeqCoreCached fuel ctx depth true a₂' b' c3
          | .ok none c2 =>
            let redR : CacheOptRes md :=
              if hIsNatRedCandidate b' && Nat.beq (HExpr.fvarBound b') 0 then
                reduceNatCached fuel ctx 0 b' c2
              else .ok none c2
            match redR with
            | .err => .err
            | .ok (some b₂) c3 =>
              if hExprIsLit b₂ then defeqCoreCached fuel ctx depth true a' b₂ c3
              else
                match whnfCoreCached fuel ctx true depth b₂ c3 with
                | .err => .err
                | .ok b₂' c4 => defeqCoreCached fuel ctx depth true a' b₂' c4
            | .ok none c3 =>
              let offStep : CacheBoolRes md :=
                match hMatchNatOffsetPair a' b' with
                | .none => .ok false c3
                | .eq ba bb needsAdd =>
                  if ctx.hasNat && (!needsAdd || hNatAddTyOk ctx) then
                    defeqCached fuel ctx depth true ba bb c3
                  else .ok false c3
                | .zeroL ba =>
                  if ctx.hasNat && hNatAddTyOk ctx then defeqCached fuel ctx depth true ba b' c3
                  else .ok false c3
                | .zeroR bb =>
                  if ctx.hasNat && hNatAddTyOk ctx then defeqCached fuel ctx depth true a' bb c3
                  else .ok false c3
              match offStep with
              | .err => .err
              | .ok true c4 => .ok true c4
              | .ok false c4 =>
                match hUnfoldInfo ctx a' with
                | some infoA =>
                  match hUnfoldInfo ctx b' with
                  | some infoB =>
                    if reducibilityHintLtFO infoB.hint infoA.hint then
                      let (ua, c4a) := hApplyUnfoldInfo infoA a' c4
                      if hExprNeedsWhnfCore ua then
                        match whnfCoreCached fuel ctx true depth ua c4a with
                        | .err => .err
                        | .ok a₂' c5 => defeqCoreCached fuel ctx depth false a₂' b' c5
                      else defeqCoreCached fuel ctx depth false ua b' c4a
                    else if reducibilityHintLtFO infoA.hint infoB.hint then
                      let (ub, c4a) := hApplyUnfoldInfo infoB b' c4
                      if hExprNeedsWhnfCore ub then
                        match whnfCoreCached fuel ctx true depth ub c4a with
                        | .err => .err
                        | .ok b₂' c5 => defeqCoreCached fuel ctx depth false a' b₂' c5
                      else defeqCoreCached fuel ctx depth false a' ub c4a
                    else if reducibilityHintSameRegularFO infoA.hint infoB.hint &&
                        keyEqArr infoA.key infoB.key then
                      let sameHeadStep : CacheBoolRes md :=
                        match hSameHeadMatch a' b' with
                        | .constEq us us' as bs =>
                          match isEquivLvlListCached fuel us us' c4 with
                          | .err => .ok false c4
                          | .ok true c4a => defEqListCached fuel ctx depth as bs c4a
                          | .ok false c4a => .ok false c4a
                        | .fvarEq _ _ => .ok false c4
                        | .none => .ok false c4
                      match sameHeadStep with
                      | .err => .err
                      | .ok true c5 => .ok true c5
                      | .ok false c5 =>
                        let (ua, c5a) := hApplyUnfoldInfo infoA a' c5
                        let (ub, c5b) := hApplyUnfoldInfo infoB b' c5a
                        defeqCached fuel ctx depth false ua ub c5b
                    else
                      let (ua, c4a) := hApplyUnfoldInfo infoA a' c4
                      let (ub, c4b) := hApplyUnfoldInfo infoB b' c4a
                      defeqCached fuel ctx depth false ua ub c4b
                  | none =>
                    if hHeadIsProj b' then
                      match whnfCoreCached fuel ctx false depth b' c4 with
                      | .err => .err
                      | .ok b₂ c5 =>
                        if !hexprEqFO b₂ b' then defeqCoreCached fuel ctx depth true a' b₂ c5
                        else
                          let (ua, c5a) := hApplyUnfoldInfo infoA a' c5
                          if hExprNeedsWhnfCore ua then
                            match whnfCoreCached fuel ctx true depth ua c5a with
                            | .err => .err
                            | .ok a₂' c6 => defeqCoreCached fuel ctx depth false a₂' b' c6
                          else defeqCoreCached fuel ctx depth false ua b' c5a
                    else
                      let (ua, c4a) := hApplyUnfoldInfo infoA a' c4
                      if hExprNeedsWhnfCore ua then
                        match whnfCoreCached fuel ctx true depth ua c4a with
                        | .err => .err
                        | .ok a₂' c5 => defeqCoreCached fuel ctx depth false a₂' b' c5
                      else defeqCoreCached fuel ctx depth false ua b' c4a
                | none =>
                  match hUnfoldInfo ctx b' with
                  | some infoB =>
                    if hHeadIsProj a' then
                      match whnfCoreCached fuel ctx false depth a' c4 with
                      | .err => .err
                      | .ok a₂ c5 =>
                        if !hexprEqFO a₂ a' then defeqCoreCached fuel ctx depth true a₂ b' c5
                        else
                          let (ub, c5a) := hApplyUnfoldInfo infoB b' c5
                          if hExprNeedsWhnfCore ub then
                            match whnfCoreCached fuel ctx true depth ub c5a with
                            | .err => .err
                            | .ok b₂' c6 => defeqCoreCached fuel ctx depth false a' b₂' c6
                          else defeqCoreCached fuel ctx depth false a' ub c5a
                    else
                      let (ub, c4a) := hApplyUnfoldInfo infoB b' c4
                      if hExprNeedsWhnfCore ub then
                        match whnfCoreCached fuel ctx true depth ub c4a with
                        | .err => .err
                        | .ok b₂' c5 => defeqCoreCached fuel ctx depth false a' b₂' c5
                      else defeqCoreCached fuel ctx depth false a' ub c4a
                  | none =>
                    let hpA := hHeadIsProj a'
                    let hpB := hHeadIsProj b'
                    if !hpA && !hpB then
                      defeqStuckCached fuel ctx depth a' b' c4
                    else
                      let projPairRes : CacheBoolRes md :=
                        if hpA && hpB then
                          let spA := hCollectAppSpineRev a'
                          let spB := hCollectAppSpineRev b'
                          match spA.fn, spB.fn with
                          | .proj _ _ s₁ i₁ e₁, .proj _ _ s₂ i₂ e₂ =>
                            if keyEqArr s₁ s₂ && Nat.beq i₁ i₂ &&
                                Nat.beq spA.argsRev.length spB.argsRev.length then
                              match defeqCached fuel ctx depth true e₁ e₂ c4 with
                              | .err => .err
                              | .ok false c5 => .ok false c5
                              | .ok true c5 =>
                                match spA.argsRev with
                                | [] => .ok true c5
                                | _ :: _ =>
                                  defEqListCached fuel ctx depth spA.argsRev spB.argsRev c5
                            else .ok false c4
                          | _, _ => .ok false c4
                        else .ok false c4
                      match projPairRes with
                      | .err => .err
                      | .ok true c5 => .ok true c5
                      | .ok false c5 =>
                        let fullA : CacheRes md :=
                          if hpA then whnfCoreCached fuel ctx false depth a' c5 else .ok a' c5
                        match fullA with
                        | .err => .err
                        | .ok a₂ c6 =>
                          let fullB : CacheRes md :=
                            if hpB then whnfCoreCached fuel ctx false depth b' c6 else .ok b' c6
                          match fullB with
                          | .err => .err
                          | .ok b₂ c7 =>
                            if hexprEqFO a₂ a' && hexprEqFO b₂ b' then
                              defeqStuckCached fuel ctx depth a' b' c7
                            else defeqCoreCached fuel ctx depth true a₂ b₂ c7
termination_by structural fuel => fuel

/-- Internal non-caching `whnfCore` body so intermediate β/ι/proj steps never pollute `whnfCoreC`.
When `cheap = true`, projections normalize their scrutinee with `whnfCoreCached true` (no δ)
so `defeq` can match projection heads without unfolding expensive typeclass instances. -/
def whnfCoreStepCached {md : Mode} :
    Nat → FinalHEnv md → Bool → Nat → HExpr md → CheckCache md → CacheRes md
  | 0, _, _, _, _, _ => .err
  | fuel + 1, ctx, cheap, depth, e, cache =>
    match e with
    | .sort _ _ _ | .fvar _ _ _ _ | .forallE _ _ _ _ _ | .lam _ _ _ _ _
    | .const _ _ _ _ | .lit _ _ _ => .ok e cache
    | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err
    | .app _ _ _ _ =>
      let k := HExpr.clampDepth depth e
      if Nat.blt k depth then
        match whnfCoreStepCached fuel ctx cheap k e cache with
        | .ok out c1 => if HExpr.fvarBoundLe k out then .ok out c1 else .err
        | .err => .err
      else
        let sp := hCollectAppSpineArr e
        match sp.fn with
        | .lam _ _ _ _ _ =>
          if Nat.beq (HExpr.bvarBound e) 0 then
            let bp := hPeelBetaNeverArr sp.fn sp.argsRev.size
            let rem := sp.argsRev.size - bp.consumed
            if Nat.beq rem 0 then
              let ⟨e', c1⟩ := cache.instArrRevRangeC bp.expr sp.argsRev 0 bp.consumed 0
              if hExprIsLam e' then .ok e' c1
              else if hExprNeedsWhnfCore e' then whnfCoreStepCached fuel ctx cheap depth e' c1
              else .ok e' c1
            else if hExprIsLam bp.expr then
              let subsRev := hArrSliceToList sp.argsRev rem bp.consumed
              let rest := hArrRevDropFwdToList sp.argsRev bp.consumed
              whnfBetaSpineCached fuel ctx cheap depth bp.expr subsRev rest cache
            else
              let ⟨h', c1⟩ := cache.instArrRevRangeC bp.expr sp.argsRev rem bp.consumed 0
              let ⟨e', c2⟩ := c1.mkAppNArrRevDropC h' sp.argsRev bp.consumed
              if hExprNeedsWhnfCore e' then whnfCoreStepCached fuel ctx cheap depth e' c2
              else .ok e' c2
          else whnfBetaSpineCached fuel ctx cheap depth sp.fn [] (hArrRevToList sp.argsRev) cache
        | .const _ _ n us =>
          match hRecHeadArr ctx n us sp.argsRev with
          | none => .ok e cache
          | some h =>
            match iotaRecCached fuel ctx depth h cache with
            | .err => .err
            | .ok none c1 => .ok e c1
            | .ok (some r) c1 =>
              let need := h.majorIdx + 1
              if Nat.beq sp.argsRev.size need then
                if hExprNeedsWhnfCore r then whnfCoreCached fuel ctx cheap depth r c1 else .ok r c1
              else
                let ⟨e', c2⟩ := c1.mkAppNArrRevDropC r sp.argsRev need
                whnfCoreCached fuel ctx cheap depth e' c2
        | .proj _ _ _ _ _ =>
          match whnfCoreCached fuel ctx cheap depth sp.fn cache with
          | .err => .err
          | .ok fn' c1 =>
            if hexprEqFO fn' sp.fn then .ok e c1
            else match hClassifyProjHead fn' sp.argsRev.toList with
            | .beta lamFn bArgs =>
              if Nat.beq (HExpr.bvarBound e) 0 then
                let bp := hPeelBetaNever lamFn [] bArgs
                match bp.rest with
                | [] =>
                  let ⟨e', c2⟩ := c1.instListClosedC bp.expr bp.subsRev 0
                  if hExprIsLam e' then .ok e' c2
                  else if hExprNeedsWhnfCore e' then whnfCoreStepCached fuel ctx cheap depth e' c2
                  else .ok e' c2
                | _ :: _ =>
                  if hExprIsLam bp.expr then
                    whnfBetaSpineCached fuel ctx cheap depth bp.expr bp.subsRev bp.rest c1
                  else
                    let ⟨h', c2⟩ := c1.instListClosedC bp.expr bp.subsRev 0
                    let ⟨e', c3⟩ := c2.mkAppNC h' bp.rest
                    if hExprNeedsWhnfCore e' then whnfCoreStepCached fuel ctx cheap depth e' c3
                    else .ok e' c3
              else whnfBetaSpineCached fuel ctx cheap depth lamFn [] bArgs c1
            | .constSpine n us cArgsRev =>
              match hRecHead ctx n us cArgsRev with
              | none =>
                let ⟨e', c2⟩ := c1.mkAppNArrRevC fn' sp.argsRev
                .ok e' c2
              | some h =>
                match iotaRecCached fuel ctx depth h c1 with
                | .err => .err
                | .ok none c2 =>
                  let ⟨e', c3⟩ := c2.mkAppNArrRevC fn' sp.argsRev
                  .ok e' c3
                | .ok (some r) c2 =>
                  let need := h.majorIdx + 1
                  if Nat.beq cArgsRev.length need then
                    if hExprNeedsWhnfCore r then whnfCoreStepCached fuel ctx cheap depth r c2 else .ok r c2
                  else
                    let ⟨e', c3⟩ := c2.mkAppNC r ((hListRevFast cArgsRev).drop need)
                    whnfCoreStepCached fuel ctx cheap depth e' c3
            | .stuck =>
              let ⟨e', c2⟩ := c1.mkAppNArrRevC fn' sp.argsRev
              .ok e' c2
        | .fvar _ _ _ _ | .sort _ _ _ | .forallE _ _ _ _ _ | .lit _ _ _ | .app _ _ _ _ =>
          .ok e cache
        | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err
    | .proj _ _ sn i pe =>
      let k := HExpr.clampDepth depth e
      if Nat.blt k depth then
        match whnfCoreStepCached fuel ctx cheap k e cache with
        | .ok out c1 => if HExpr.fvarBoundLe k out then .ok out c1 else .err
        | .err => .err
      else
        let scrutStep : CacheRes md :=
          if cheap then whnfCoreCached fuel ctx true depth pe cache
          else whnfCached fuel ctx depth pe cache
        match scrutStep with
        | .err => .err
        | .ok e₀ c1 =>
          let litStep : CacheRes md :=
            if cheap then .ok e₀ c1
            else
              match hExprAsStrLit? e₀ with
              | some s =>
                let (st, c1a) := hStrLitWhnfStep ctx s c1
                match st with
                | .cont eStr' => whnfCached fuel ctx depth eStr' c1a
                | .done eStr => .ok eStr c1a
              | none => .ok e₀ c1
          match litStep with
          | .err => .err
          | .ok e' c2 =>
            match ctx.findProj? sn i with
            | none => .ok e c2
            | some entry =>
              let sp := hCollectAppSpineArr e'
              match hExprAsConst? sp.fn with
              | none => .ok e c2
              | some hd =>
                if keyEqArr hd.name entry.ctor && Nat.blt i entry.numFields &&
                    Nat.beq sp.argsRev.size (entry.numParams + entry.numFields) &&
                    Nat.beq hd.levels.length entry.levelParams.length &&
                    entry.fireOk hd.levels then
                  match ctx.find? hd.name with
                  | some (.ctorInfo cvC nP nF _ sn) =>
                    let ctorArity := entry.numParams + entry.numFields
                    let okicStep : CacheBoolRes md :=
                      if sn && Nat.beq (nP + nF) ctorArity then .ok true c2
                      else
                        let (ctorTyInst, c2a) := constTyAtH cvC hd.levels c2
                        if hSlotsNever ctorTyInst ctorArity then .ok true c2a
                        else iotaCertsSpineCached fuel ctx depth true ctorTyInst []
                          (hArrRevToList sp.argsRev) c2a
                    match okicStep with
                    | .err => .err
                    | .ok true c3 =>
                      let projOut := sp.argsRev.getD (entry.numFields - 1 - i) HExpr.dummy
                      if hExprNeedsWhnfCore projOut then whnfCoreCached fuel ctx cheap depth projOut c3
                      else .ok projOut c3
                    | .ok false c3 => .ok e c3
                  | _ => .ok e c2
                else .ok e c2
termination_by structural fuel => fuel

/-- Top-level memoized `whnfCore` probing `cache.whnfCoreC` (and `cache.whnfCoreCheapC` when
`effCheap = true`) at clamped depth `k`. Under-applied recursors short-circuit before probing;
cheap-mode and stuck `.proj` results are cached cleanly without polluting full `whnfCoreC`. -/
def whnfCoreCached {md : Mode} :
    Nat → FinalHEnv md → Bool → Nat → HExpr md → CheckCache md → CacheRes md
  | 0, _, _, _, _, _ => .err
  | fuel + 1, ctx, cheap, depth, e, cache =>
    match e with
    | .sort _ _ _ | .fvar _ _ _ _ | .forallE _ _ _ _ _ | .lam _ _ _ _ _
    | .const _ _ _ _ | .lit _ _ _ => .ok e cache
    | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err
    | .app _ _ f _ =>
      let kind := hClassifyWhnfAppGo ctx f 1
      if kind.isStuck then .ok e cache
      else
        let effCheap := cheap && kind.isProj
        let k := HExpr.fvarBound e
        if Nat.ble k depth then
          let hit? : Option (HExpr md) :=
            match cache.whnfCoreC.get? e with
            | some hit => some hit
            | none => if effCheap then cache.whnfCoreCheapC.get? e else none
          match hit? with
          | some hit => .ok hit cache
          | none =>
            match whnfCoreStepCached fuel ctx effCheap k e cache with
            | .err => .err
            | .ok out c1 =>
              if HExpr.fvarBoundLe k out then
                if effCheap then .ok out (c1.setWhnfCoreCheap e out)
                else if hexprEqFO e out then .ok out c1
                else .ok out (c1.setWhnfCore e out)
              else .err
        else whnfCoreStepCached fuel ctx effCheap depth e cache
    | .proj _ _ _ _ _ =>
      let k := HExpr.fvarBound e
      if Nat.ble k depth then
        let hit? : Option (HExpr md) :=
          match cache.whnfCoreC.get? e with
          | some hit => some hit
          | none => if cheap then cache.whnfCoreCheapC.get? e else none
        match hit? with
        | some hit => .ok hit cache
        | none =>
          match whnfCoreStepCached fuel ctx cheap k e cache with
          | .err => .err
          | .ok out c1 =>
            if HExpr.fvarBoundLe k out then
              if cheap then .ok out (c1.setWhnfCoreCheap e out)
              else .ok out (c1.setWhnfCore e out)
            else .err
      else whnfCoreStepCached fuel ctx cheap depth e cache
termination_by structural fuel => fuel

/-- Memoized io-grade type inference (`inferIO`) probing `cache.inferIOC`. -/
def inferIOCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → CheckCache md → CacheRes md
  | 0, _, _, _, _ => .err
  | fuel + 1, ctx, depth, e, cache =>
    match e with
    | .sort _ _ u => .ok (HExpr.mkSort (.succ u)) cache
    | .fvar _ _ idx ty => if Nat.blt idx depth then .ok ty cache else .err
    | .const _ _ n us =>
      match ctx.find? n with
      | none => .err
      | some ci =>
        if ci.isTowerEntry then .err
        else
          let cv := ci.toConstantVal
          if Nat.beq us.length cv.levelParams.length then
            let (ty, c1) := constTyAtH cv us cache
            .ok ty c1
          else .err
    | .lit _ _ (.natVal _) => if ctx.hasNat then .ok (HExpr.mkConst natName []) cache else .err
    | .lit _ _ (.strVal _) => if ctx.hasStr then .ok (HExpr.mkConst stringName []) cache else .err
    | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err
    | .forallE _ _ _ _ _ | .lam _ _ _ _ _ | .app _ _ _ _ | .proj _ _ _ _ _ =>
      let k := HExpr.fvarBound e
      if Nat.ble k depth then
        match cache.inferIOC.get? e with
        | some hit => .ok hit cache
        | none =>
          match cache.inferC.get? e with
          | some hit => .ok hit cache
          | none =>
            match inferIOStepCached fuel ctx k e cache with
            | .err => .err
            | .ok out c1 =>
              if HExpr.fvarBoundLe k out then
                .ok out (c1.setInferIO e out)
              else .err
      else inferIOStepCached fuel ctx depth e cache
termination_by structural fuel => fuel

/-- Non-caching compound step for `inferIOCached`. -/
def inferIOStepCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → CheckCache md → CacheRes md
  | 0, _, _, _, _ => .err
  | fuel + 1, ctx, depth, e, cache =>
    match e with
    | .forallE _ _ ty body mb =>
      match inferIOCached fuel ctx depth ty cache with
      | .err => .err
      | .ok sty c1 =>
        match whnfCached fuel ctx depth sty c1 with
        | .err => .err
        | .ok wty c2 =>
          match hExprAsSort? wty with
          | none => .err
          | some u =>
            let ⟨fv, c2a⟩ := c2.internFVarC depth ty
            match inferIOForallTeleCached fuel ctx (depth + 1) body [fv] c2a with
            | .err => .err
            | .ok v pv c3 =>
              if pwEqFO pv mb.pw then .ok (HExpr.mkSort (.imax u v)) c3
              else .err
    | .lam _ _ ty body mb =>
      if Nat.beq (HExpr.bvarBound e) 0 && Nat.ble (HExpr.fvarBound e) depth then
        inferIOLamTeleCached fuel ctx depth 0 e [] cache
      else
        let ⟨fv, c00⟩ := cache.internFVarC depth ty
        let ⟨bOpen, c0⟩ := c00.inst1C body fv 0
        match inferIOCached fuel ctx (depth + 1) bOpen c0 with
        | .err => .err
        | .ok bt c1 =>
          match hLamPw body with
          | some pwI =>
            if pwEqFO mb.pw pwI then
              let ⟨bAbs, c2⟩ := c1.abstract1C bt depth 0
              let ⟨res, c3⟩ := c2.internForallEC ty bAbs mb
              .ok res c3
            else .err
          | none =>
            match hTypeSortPW ctx bt with
            | some pw =>
              if pwEqFO pw mb.pw then
                let ⟨bAbs, c2⟩ := c1.abstract1C bt depth 0
                let ⟨res, c3⟩ := c2.internForallEC ty bAbs mb
                .ok res c3
              else .err
            | none =>
              match inferIOCached fuel ctx (depth + 1) bt c1 with
              | .err => .err
              | .ok btt c2 =>
                match whnfCached fuel ctx (depth + 1) btt c2 with
                | .err => .err
                | .ok wb c3 =>
                  match hExprAsSort? wb with
                  | none => .err
                  | some vb =>
                    if pwEqFO (Level.zeronessOf vb) mb.pw then
                      let ⟨bAbs, c4⟩ := c3.abstract1C bt depth 0
                      let ⟨res, c5⟩ := c4.internForallEC ty bAbs mb
                      .ok res c5
                    else .err
    | .app _ _ f a =>
      if !hExprIsApp f then
        match inferIOCached fuel ctx depth f cache with
        | .err => .err
        | .ok tf c1 =>
          let wfStep : CacheRes md :=
            if hExprIsForall tf then .ok tf c1
            else whnfCached fuel ctx depth tf c1
          match wfStep with
          | .err => .err
          | .ok wf c2 =>
            match hExprAsForall? wf with
            | none => .err
            | some p =>
              if p.bmeta.pw.isNever then
                let ⟨v, c3⟩ := c2.inst1C p.body a 0
                .ok v c3
              else
                match inferIOCached fuel ctx depth a c2 with
                | .err => .err
                | .ok ta c3 =>
                  if hexprEqFO ta p.ty then
                    let ⟨v, c4⟩ := c3.inst1C p.body a 0
                    .ok v c4
                  else
                    match defeqCached fuel ctx depth true ta p.ty c3 with
                    | .err => .err
                    | .ok true c4 =>
                      let ⟨v, c5⟩ := c4.inst1C p.body a 0
                      .ok v c5
                    | .ok false _ => .err
      else if Nat.beq (HExpr.bvarBound e) 0 then
        let sp := hCollectAppSpineArr e
        match inferIOCached fuel ctx depth sp.fn cache with
        | .err => .err
        | .ok tf c1 => inferIOAppSpineArrCached fuel ctx depth tf sp.argsRev sp.argsRev.size 0 c1
      else
        let sp := hCollectAppSpineAcc e []
        match inferIOCached fuel ctx depth sp.fn cache with
        | .err => .err
        | .ok tf c1 => inferIOAppSpineCached fuel ctx depth tf [] sp.args c1
    | .proj _ _ sn i pe =>
      match inferIOCached fuel ctx depth pe cache with
      | .err => .err
      | .ok tpe c1 =>
        match whnfCached fuel ctx depth tpe c1 with
        | .err => .err
        | .ok te c2 =>
          let sp := hCollectAppSpineRev te
          match hExprAsConst? sp.fn with
          | none => .err
          | some hd =>
            match ctx.findProj? hd.name i with
            | some entry =>
              if keyEqArr hd.name sn && Nat.beq sp.argsRev.length entry.numParams &&
                  Nat.beq hd.levels.length entry.levelParams.length &&
                  entry.fireOk hd.levels then
                hProjEntryTypeAtClosedRevC entry hd.levels sp.argsRev pe c2
              else .err
            | none => .err
    | _ => inferIOCached fuel ctx depth e cache
termination_by structural fuel => fuel

/-- Cached `structUnitCert`. -/
def structUnitCertCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → HExpr md → CheckCache md → CacheBoolRes md
  | 0, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, a, b, cache =>
    match inferIOCached fuel ctx depth a cache with
    | .err => .err
    | .ok ta c1 =>
      match whnfCached fuel ctx depth ta c1 with
      | .err => .err
      | .ok wta c2 =>
        match hStructUnitHead ctx wta with
        | none => .ok false c2
        | some h =>
          match inferIOCached fuel ctx depth b c2 with
          | .err => .err
          | .ok tb c3 =>
            match whnfCached fuel ctx depth tb c3 with
            | .err => .err
            | .ok wtb c4 =>
              match defeqCached fuel ctx depth true wta wtb c4 with
              | .err => .err
              | .ok false c5 => .ok false c5
              | .ok true c5 =>
                let (indTy, c5a) := constTyAtH h.cvT h.us' c5
                iotaCertsSpineCached fuel ctx depth false indTy [] h.wArgs c5a
termination_by structural fuel => fuel

/-- Cached `proofIrrel` (O(1) `hProofFastPair` + unit-like + `Prop` with `hTypeSortPW` early reject). -/
def proofIrrelCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → HExpr md → CheckCache md → CacheBoolRes md
  | 0, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, a, b, cache =>
    if proofFastIsYesFO (hProofFastPair ctx a b) then .ok true cache
    else
    match inferIOCached fuel ctx depth a cache with
    | .err => .err
    | .ok ta c1 =>
      match whnfCached fuel ctx depth ta c1 with
      | .err => .err
      | .ok wta c2 =>
        if hIsUnitLikeTy ctx wta then
          match inferIOCached fuel ctx depth b c2 with
          | .err => .err
          | .ok tb c3 =>
            match whnfCached fuel ctx depth tb c3 with
            | .err => .err
            | .ok wtb c4 => .ok (hIsUnitLikeTy ctx wtb) c4
        else
          -- Early-out when O(1) `hTypeSortPW` knows `ta` is definitely not `Prop` (sound: returns `false`).
          let maybePropA : Bool :=
            match hTypeSortPW ctx ta with
            | some pw => pwIsPropFO pw
            | none => true
          if !maybePropA then .ok false c2
          else
            match inferIOCached fuel ctx depth ta c2 with
            | .err => .err
            | .ok tta c3 =>
              match whnfCached fuel ctx depth tta c3 with
              | .err => .err
              | .ok wa c4 =>
                match hExprAsSort? wa with
                | none => .ok false c4
                | some uT =>
                  if Level.isAlwaysZero uT then
                    match inferIOCached fuel ctx depth b c4 with
                    | .err => .err
                    | .ok tb c5 =>
                      let maybePropB : Bool :=
                        match hTypeSortPW ctx tb with
                        | some pw => pwIsPropFO pw
                        | none => true
                      if !maybePropB then .ok false c5
                      else
                        match inferIOCached fuel ctx depth tb c5 with
                        | .err => .err
                        | .ok ttb c6 =>
                          match whnfCached fuel ctx depth ttb c6 with
                          | .err => .err
                          | .ok wb c7 =>
                            match hExprAsSort? wb with
                            | none => .ok false c7
                            | some vT => .ok (Level.isAlwaysZero vT) c7
                  else .ok false c4
termination_by structural fuel => fuel

/-- Cached `propIrrel` slow path (called by `defeqCoreCached` after `hProofFastPair` returned `.slow`)
with O(1) `hTypeSortPW` early reject. -/
def propIrrelCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → HExpr md → CheckCache md → CacheBoolRes md
  | 0, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, a, b, cache =>
    match inferIOCached fuel ctx depth a cache with
    | .err => .err
    | .ok ta c1 =>
      let maybePropA : Bool :=
        match hTypeSortPW ctx ta with
        | some pw => pwIsPropFO pw
        | none => true
      if !maybePropA then .ok false c1
      else
        match inferIOCached fuel ctx depth ta c1 with
        | .err => .err
        | .ok tta c2 =>
          match whnfCached fuel ctx depth tta c2 with
          | .err => .err
          | .ok wa c3 =>
            match hExprAsSort? wa with
            | none => .ok false c3
            | some uT =>
              if Level.isAlwaysZero uT then
                match inferIOCached fuel ctx depth b c3 with
                | .err => .err
                | .ok tb c4 =>
                  let maybePropB : Bool :=
                    match hTypeSortPW ctx tb with
                    | some pw => pwIsPropFO pw
                    | none => true
                  if !maybePropB then .ok false c4
                  else
                    match inferIOCached fuel ctx depth tb c4 with
                    | .err => .err
                    | .ok ttb c5 =>
                      match whnfCached fuel ctx depth ttb c5 with
                      | .err => .err
                      | .ok wb c6 =>
                        match hExprAsSort? wb with
                        | none => .ok false c6
                        | some vT => .ok (Level.isAlwaysZero vT) c6
              else .ok false c3
termination_by structural fuel => fuel

/-- Cached `stuckIrrel` (structEta both ways, structUnit, proofIrrel). -/
def stuckIrrelCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → HExpr md → CheckCache md → CacheBoolRes md
  | 0, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, a, b, cache =>
    let tryEtaL : CacheBoolRes md :=
      if hEtaCtorShape ctx a then
        match inferIOCached fuel ctx depth b cache with
        | .err => .err
        | .ok tb c1 =>
          match whnfCached fuel ctx depth tb c1 with
          | .err => .err
          | .ok wtb c2 => structEtaCertWithCached fuel ctx depth a b wtb c2
      else .ok false cache
    match tryEtaL with
    | .err => .err
    | .ok true c1 => .ok true c1
    | .ok false c1 =>
      let tryEtaR : CacheBoolRes md :=
        if hEtaCtorShape ctx b then
          match inferIOCached fuel ctx depth a c1 with
          | .err => .err
          | .ok ta c2 =>
            match whnfCached fuel ctx depth ta c2 with
            | .err => .err
            | .ok wta c3 => structEtaCertWithCached fuel ctx depth b a wta c3
        else .ok false c1
      match tryEtaR with
      | .err => .err
      | .ok true c2 => .ok true c2
      | .ok false c2 =>
        match structUnitCertCached fuel ctx depth a b c2 with
        | .err => .err
        | .ok true c3 => .ok true c3
        | .ok false c3 => proofIrrelCached fuel ctx depth a b c3
termination_by structural fuel => fuel

/-- Cached structural/stuck definitional equality step. -/
def defeqStuckCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → HExpr md → CheckCache md → CacheBoolRes md
  | 0, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, a', b', cache =>
    match hClassifyStuck a' b' with
    | .okTrue => .ok true cache
    | .okFalse => .ok false cache
    | .eqLevel u v => isEquivLvlCached fuel u v cache
    | .eqConst us us' =>
      match isEquivLvlListCached fuel us us' cache with
      | .err => .err
      | .ok true c1 => .ok true c1
      | .ok false c1 => stuckIrrelCached fuel ctx depth a' b' c1
    | .defeqPair x y => defeqCached fuel ctx depth true x y cache
    | .strLitL st =>
      let (step, c1) := hStrLitDefEqStepL ctx st b' cache
      match step with
      | some p => defeqCached fuel ctx depth true p.lhs p.rhs c1
      | none => stuckIrrelCached fuel ctx depth a' b' c1
    | .strLitR st =>
      let (step, c1) := hStrLitDefEqStepR ctx a' st cache
      match step with
      | some p => defeqCached fuel ctx depth true p.lhs p.rhs c1
      | none => stuckIrrelCached fuel ctx depth a' b' c1
    | .binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
      match defeqCached fuel ctx depth true ty₁ ty₂ cache with
      | .err => .err
      | .ok false c1 => .ok false c1
      | .ok true c1 =>
        let ⟨fv, c1a⟩ := c1.internFVarC depth ty₂
        match defeqTeleCached fuel ctx (depth + 1) isForall body₁ body₂ [fv] c1a with
        | .err => .err
        | .ok false c2 => .ok false c2
        | .ok true c2 => if pwEqFO m₁.pw m₂.pw then .ok true c2 else .err
    | .appApp fn₁ fn₂ as₁ as₂ =>
      match defeqCached fuel ctx depth true fn₁ fn₂ cache with
      | .err => .err
      | .ok false c1 => stuckIrrelCached fuel ctx depth a' b' c1
      | .ok true c1 =>
        match defEqListCached fuel ctx depth as₁ as₂ c1 with
        | .err => .err
        | .ok true c2 => .ok true c2
        | .ok false c2 => stuckIrrelCached fuel ctx depth a' b' c2
    | .projSub e₁ e₂ =>
      match defeqCached fuel ctx depth true e₁ e₂ cache with
      | .err => .err
      | .ok true c1 => .ok true c1
      | .ok false c1 => stuckIrrelCached fuel ctx depth a' b' c1
    | .etaL ty₁ body₁ m₁ =>
      match etaCertCached fuel ctx depth ty₁ body₁ m₁ b' cache with
      | .err => .err
      | .ok true c1 => .ok true c1
      | .ok false c1 => stuckIrrelCached fuel ctx depth a' b' c1
    | .etaR ty₂ body₂ m₂ =>
      match etaCertCached fuel ctx depth ty₂ body₂ m₂ a' cache with
      | .err => .err
      | .ok true c1 => .ok true c1
      | .ok false c1 => stuckIrrelCached fuel ctx depth a' b' c1
    | .irrel => stuckIrrelCached fuel ctx depth a' b' cache
termination_by structural fuel => fuel

/-- Tail-recursive weak-head normalizer loop accumulating intermediate delta/Nat chain keys
in `pend` and flushing them into `cache.whnfC` via `flushWhnfPend` upon exit (avoiding
re-walking deep delta chains while keeping stack usage O(1)). -/
def whnfLoopCached {md : Mode} :
    Nat → FinalHEnv md → Nat → List (HExpr md) → HExpr md → CheckCache md → CacheRes md
  | 0, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, pend, e, cache =>
    match hClassifyWhnfKind e with
    | .val => flushWhnfPend depth pend e cache
    | .err => .err
    | .constHead =>
      match cache.whnfC.get? e with
      | some hit => flushWhnfPend depth pend hit cache
      | none =>
        let (uOpt, c1) := hUnfoldConstHead ctx e cache
        match uOpt with
        | some e₂ => whnfLoopCached fuel ctx 0 (e :: pend) e₂ c1
        | none => flushWhnfPend depth pend e c1
    | .redex =>
      let k := HExpr.fvarBound e
      let inScope := Nat.ble k depth
      let effDepth := if inScope then k else depth
      let hit? : Option (HExpr md) := if inScope then cache.whnfC.get? e else none
      match hit? with
      | some hit => flushWhnfPend depth pend hit cache
      | none =>
        match whnfCoreCached fuel ctx false effDepth e cache with
        | .err => .err
        | .ok e₁ c1 =>
          let natStep : CacheOptRes md :=
            if hIsNatRedCandidate e₁ then reduceNatCached fuel ctx effDepth e₁ c1
            else .ok none c1
          match natStep with
          | .err => .err
          | .ok (some e₂) c2 =>
            let pend' := if inScope then e :: pend else pend
            if hExprIsLit e₂ then flushWhnfPend effDepth pend' e₂ c2
            else whnfLoopCached fuel ctx effDepth pend' e₂ c2
          | .ok none c2 =>
            let (uOpt, c2a) := hUnfoldDefinition ctx e₁ c2
            match uOpt with
            | some e₂ =>
              let pend' := if inScope then e :: pend else pend
              whnfLoopCached fuel ctx effDepth pend' e₂ c2a
            | none =>
              let pend' := if inScope && !hexprEqFO e e₁ then e :: pend else pend
              flushWhnfPend effDepth pend' e₁ c2a
termination_by structural fuel => fuel

/-- Top-level memoized `whnf` probing `cache.whnfC` at clamped depth `k`.
Delegates intermediate delta/Nat iterations to `whnfLoopCached` which stores the
entire intermediate chain via `storeWhnfChain`, while storing `e ↦ out` at the root. -/
def whnfCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → CheckCache md → CacheRes md
  | 0, _, _, _, _ => .err
  | fuel + 1, ctx, depth, e, cache =>
    match hClassifyWhnfKind e with
    | .val => .ok e cache
    | .err => .err
    | .constHead =>
      match cache.whnfC.get? e with
      | some hit => .ok hit cache
      | none =>
        let (uOpt, c1) := hUnfoldConstHead ctx e cache
        match uOpt with
        | some e₂ =>
          match whnfLoopCached fuel ctx 0 [] e₂ c1 with
          | .err => .err
          | .ok out c2 =>
            if !HExpr.hasFvar out then
              .ok out (c2.setWhnf e out)
            else .err
        | none => .ok e c1
    | .redex =>
      let k := HExpr.fvarBound e
      if Nat.ble k depth then
        match cache.whnfC.get? e with
        | some hit => .ok hit cache
        | none =>
          match whnfCoreCached fuel ctx false k e cache with
          | .err => .err
          | .ok e₁ c1 =>
            let natStep : CacheOptRes md :=
              if hIsNatRedCandidate e₁ then reduceNatCached fuel ctx k e₁ c1
              else .ok none c1
            match natStep with
            | .err => .err
            | .ok (some e₂) c2 =>
              if hExprIsLit e₂ then
                if HExpr.fvarBoundLe k e₂ then
                  .ok e₂ (c2.setWhnf e e₂)
                else .err
              else
                match whnfLoopCached fuel ctx k [] e₂ c2 with
                | .err => .err
                | .ok out c3 =>
                  if HExpr.fvarBoundLe k out then
                    .ok out (c3.setWhnf e out)
                  else .err
            | .ok none c2 =>
              let (uOpt, c2a) := hUnfoldDefinition ctx e₁ c2
              match uOpt with
              | some e₂ =>
                match whnfLoopCached fuel ctx k [] e₂ c2a with
                | .err => .err
                | .ok out c3 =>
                  if HExpr.fvarBoundLe k out then
                    .ok out (c3.setWhnf e out)
                  else .err
              | none =>
                if HExpr.fvarBoundLe k e₁ then
                  if hexprEqFO e e₁ then .ok e₁ c2a
                  else .ok e₁ (c2a.setWhnf e e₁)
                else .err
      else whnfLoopCached fuel ctx depth [] e cache
termination_by structural fuel => fuel

/-- Delayed-substitution telescope spine certification (`iotaCerts`). -/
def iotaCertsSpineCached {md : Mode} :
    Nat → FinalHEnv md → Nat → Bool → HExpr md → List (HExpr md) → List (HExpr md) →
    CheckCache md → CacheBoolRes md
  | 0, _, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, lic, tySpine, subsRev, args, cache =>
    match args with
    | [] => .ok true cache
    | arg :: rest =>
      match hExprAsForall? tySpine with
      | none => .ok false cache
      | some p =>
        if Nat.beq (HExpr.bvarBound arg) 0 then
          if lic && p.bmeta.pw.isNever then
            iotaCertsSpineCached fuel ctx depth lic p.body (arg :: subsRev) rest cache
          else
            match inferIOCached fuel ctx depth arg cache with
            | .err => .err
            | .ok ta c1 =>
              if hEqInstListClosed ta p.ty subsRev 0 then
                iotaCertsSpineCached fuel ctx depth lic p.body (arg :: subsRev) rest c1
              else
                let ⟨pty, c1a⟩ := c1.instListClosedC p.ty subsRev 0
                match defeqCached fuel ctx depth true ta pty c1a with
                | .err => .err
                | .ok true c2 =>
                  iotaCertsSpineCached fuel ctx depth lic p.body (arg :: subsRev) rest c2
                | .ok false c2 => .ok false c2
        else .ok false cache
termination_by structural fuel => fuel

/-- Cached `structEtaProjCerts`. -/
def structEtaProjCertsCached {md : Mode} :
    Nat → FinalHEnv md → Nat → Key md → List Level → List (HExpr md) → HExpr md →
    List LevelParam → List Nat → CheckCache md → CacheBoolRes md
  | 0, _, _, _, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, T, us', targs, b, lpsT, idxs, cache =>
    match idxs with
    | [] => .ok true cache
    | i :: rest =>
      match ctx.find? (projFnName T i) with
      | some (.recInfo cv _ _ _ _) =>
        if natListEqFO cv.levelParams lpsT && hStripPis (targs.length + 1) cv.type then
          let (recTy, c0) := constTyAtH cv us' cache
          match iotaCertsSpineCached fuel ctx depth false recTy [] (targs ++ [b]) c0 with
          | .err => .err
          | .ok true c1 => structEtaProjCertsCached fuel ctx depth T us' targs b lpsT rest c1
          | .ok false c1 => .ok false c1
        else .ok false cache
      | _ => .ok false cache
termination_by structural fuel => fuel

/-- Cached `etaCert`. -/
def etaCertCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → HExpr md → BinderMeta → HExpr md →
    CheckCache md → CacheBoolRes md
  | 0, _, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, ty₁, body₁, m₁, b, cache =>
    match inferIOCached fuel ctx depth b cache with
    | .err => .err
    | .ok tb c1 =>
      match whnfCached fuel ctx depth tb c1 with
      | .err => .err
      | .ok wtb c2 =>
        match hExprAsForall? wtb with
        | none => .ok false c2
        | some p =>
          match defeqCached fuel ctx depth true p.ty ty₁ c2 with
          | .err => .err
          | .ok false c3 => .ok false c3
          | .ok true c3 =>
            let ⟨bOpen, c3a⟩ := c3.inst1C body₁ (HExpr.mkFVar depth ty₁) 0
            match defeqCached fuel ctx (depth + 1) true
                bOpen (HExpr.mkApp b (HExpr.mkFVar depth ty₁)) c3a with
            | .err => .err
            | .ok false c4 => .ok false c4
            | .ok true c4 => if pwEqFO m₁.pw p.bmeta.pw then .ok true c4 else .err
termination_by structural fuel => fuel

/-- Cached pairwise `defEqList`. -/
def defEqListCached {md : Mode} :
    Nat → FinalHEnv md → Nat → List (HExpr md) → List (HExpr md) →
    CheckCache md → CacheBoolRes md
  | 0, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, as, bs, cache =>
    match as with
    | [] => match bs with | [] => .ok true cache | _ :: _ => .ok false cache
    | a :: as' =>
      match bs with
      | [] => .ok false cache
      | b :: bs' =>
        match defeqCached fuel ctx depth true a b cache with
        | .err => .err
        | .ok true c1 => defEqListCached fuel ctx depth as' bs' c1
        | .ok false c1 => .ok false c1
termination_by structural fuel => fuel

/-- Top-level memoized definitional equality (`defeq`) probing symmetric `cache.defeqC`. -/
def defeqCached {md : Mode} :
    Nat → FinalHEnv md → Nat → Bool → HExpr md → HExpr md → CheckCache md → CacheBoolRes md
  | 0, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, pi, a, b, cache =>
    if hexprEqFO a b then .ok true cache
    else
      let k := natMaxFO (HExpr.fvarBound a) (HExpr.fvarBound b)
      let inScope := Nat.ble k depth
      let hit : UInt8 := if inScope then cache.defeqC.getRaw a b else (0 : UInt8)
      if hit == (2 : UInt8) then .ok true cache
      else if pi && hit == (1 : UInt8) then .ok false cache
      else
        let effDepth := if inScope then k else depth
        let piRes : ProofFastResult :=
          if pi && !hExprQuickPair a b then hProofFastPair ctx a b else .slow
        if proofFastIsYesFO piRes then
          .ok true (if inScope then cache.setDefeq a b true else cache)
        else
          let pi' : Bool := if proofFastIsNoFO piRes then false else pi
          let ctorAct : CtorPairAction md :=
            if Nat.beq effDepth 0 then hClassifyCtorPair ctx a b else .neither
          let bodyRes : CacheBoolRes md :=
            match ctorAct with
            | .diffCtor => .ok false cache
            | .sameCtor => defeqCoreCached fuel ctx effDepth pi' a b cache
            | .rightCtor cB =>
              match whnfCached fuel ctx 0 a cache with
              | .err => .err
              | .ok w c1 =>
                if hexprEqFO w b then .ok true c1
                else
                  match hClosedCtorHead ctx w with
                  | some cW =>
                    if keyEqArr cW cB then defeqCoreCached fuel ctx 0 pi' w b c1
                    else .ok false c1
                  | none => defeqCoreCached fuel ctx 0 pi' w b c1
            | .leftCtor cA =>
              match whnfCached fuel ctx 0 b cache with
              | .err => .err
              | .ok w c1 =>
                if hexprEqFO a w then .ok true c1
                else
                  match hClosedCtorHead ctx w with
                  | some cW =>
                    if keyEqArr cA cW then defeqCoreCached fuel ctx 0 pi' a w c1
                    else .ok false c1
                  | none => defeqCoreCached fuel ctx 0 pi' a w c1
            | .neither =>
              let stepA : CacheRes md :=
                if hExprNeedsWhnfCore a then whnfCoreCached fuel ctx true effDepth a cache
                else .ok a cache
              match stepA with
              | .err => .err
              | .ok a' c1 =>
                let stepB : CacheRes md :=
                  if hExprNeedsWhnfCore b then whnfCoreCached fuel ctx true effDepth b c1
                  else .ok b c1
                match stepB with
                | .err => .err
                | .ok b' c2 => defeqCoreCached fuel ctx effDepth pi' a' b' c2
          match bodyRes with
          | .err => .err
          | .ok res cEnd =>
            if inScope && (pi || res) then .ok res (cEnd.setDefeq a b res)
            else .ok res cEnd
termination_by structural fuel => fuel

/-- Batched multi-λ β-reduction over a spine. -/
def whnfBetaSpineCached {md : Mode} :
    Nat → FinalHEnv md → Bool → Nat → HExpr md → List (HExpr md) → List (HExpr md) →
    CheckCache md → CacheRes md
  | 0, _, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, cheap, depth, e, subsRev, args, cache =>
    match args with
    | [] =>
      let ⟨e', c0⟩ := cache.instListClosedC e subsRev 0
      match hExprAsLam? e' with
      | some _ => .ok e' c0
      | none => whnfCoreStepCached fuel ctx cheap depth e' c0
    | arg :: rest =>
      match hExprAsLam? e with
      | none =>
        let ⟨e', c0⟩ := cache.instListClosedC e subsRev 0
        let ⟨appE, c1⟩ := c0.mkAppNC e' (arg :: rest)
        whnfCoreStepCached fuel ctx cheap depth appE c1
      | some p =>
        if Nat.beq (HExpr.bvarBound arg) 0 then
          if p.bmeta.pw.isNever then
            whnfBetaSpineCached fuel ctx cheap depth p.body (arg :: subsRev) rest cache
          else
            match inferIOCached fuel ctx depth arg cache with
            | .err => .err
            | .ok ta c1 =>
              if hEqInstListClosed ta p.ty subsRev 0 then
                whnfBetaSpineCached fuel ctx cheap depth p.body (arg :: subsRev) rest c1
              else
                let ⟨pty, c1a⟩ := c1.instListClosedC p.ty subsRev 0
                match defeqCached fuel ctx depth true ta pty c1a with
                | .err => .err
                | .ok true c2 => whnfBetaSpineCached fuel ctx cheap depth p.body (arg :: subsRev) rest c2
                | .ok false c2 =>
                  let ⟨e', c3⟩ := c2.instListClosedC e subsRev 0
                  let ⟨appE, c4⟩ := c3.mkAppNC e' (arg :: rest)
                  .ok appE c4
        else
          let ⟨e', c0⟩ := cache.instListClosedC e subsRev 0
          let ⟨appE, c1⟩ := c0.mkAppNC e' (arg :: rest)
          .ok appE c1
termination_by structural fuel => fuel

/-- Delayed-substitution io-grade application spine inference (hybrid `List`/thresholded-`Array`). -/
def inferIOAppSpineCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → List (HExpr md) → List (HExpr md) →
    CheckCache md → CacheRes md
  | 0, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, tySpine, subsRev, args, cache =>
    match args with
    | [] =>
      let ⟨v, c0⟩ := cache.instListClosedC tySpine subsRev 0
      .ok v c0
    | arg :: rest =>
      if Nat.beq (HExpr.bvarBound arg) 0 then
        match hExprAsForall? tySpine with
        | some p =>
          if p.bmeta.pw.isNever then
            inferIOAppSpineCached fuel ctx depth p.body (arg :: subsRev) rest cache
          else
            match inferIOCached fuel ctx depth arg cache with
            | .err => .err
            | .ok ta c1 =>
              if hEqInstListClosed ta p.ty subsRev 0 then
                inferIOAppSpineCached fuel ctx depth p.body (arg :: subsRev) rest c1
              else
                let ⟨pty, c1a⟩ := c1.instListClosedC p.ty subsRev 0
                match defeqCached fuel ctx depth true ta pty c1a with
                | .err => .err
                | .ok true c2 => inferIOAppSpineCached fuel ctx depth p.body (arg :: subsRev) rest c2
                | .ok false _ => .err
        | none =>
          let ⟨sp', c0⟩ := cache.instListClosedC tySpine subsRev 0
          match whnfCached fuel ctx depth sp' c0 with
          | .err => .err
          | .ok wf c1 =>
            match hExprAsForall? wf with
            | none => .err
            | some p =>
              if p.bmeta.pw.isNever then
                inferIOAppSpineCached fuel ctx depth p.body [arg] rest c1
              else
                match inferIOCached fuel ctx depth arg c1 with
                | .err => .err
                | .ok ta c2 =>
                  match defeqCached fuel ctx depth true ta p.ty c2 with
                  | .err => .err
                  | .ok true c3 => inferIOAppSpineCached fuel ctx depth p.body [arg] rest c3
                  | .ok false _ => .err
      else .err
termination_by structural fuel => fuel

/-- Zero-`List` array-slice delayed-substitution io-grade application spine inference.
`argsRev` stores arguments in reverse (`argsRev[rem - 1]` is the next argument;
`argsRev[rem .. rem + count)` is the active delayed substitution slice). -/
def inferIOAppSpineArrCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → Array (HExpr md) → Nat → Nat →
    CheckCache md → CacheRes md
  | 0, _, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, tySpine, argsRev, rem, count, cache =>
    match rem with
    | 0 =>
      let ⟨v, c0⟩ := cache.instArrRevRangeC tySpine argsRev 0 count 0
      .ok v c0
    | r + 1 =>
      let arg := argsRev.getD r HExpr.dummy
      match hExprAsForall? tySpine with
      | some p =>
        if p.bmeta.pw.isNever then
          if Nat.beq r 0 then
            let ⟨v, c0⟩ := cache.instArrRevRangeC p.body argsRev 0 (count + 1) 0
            .ok v c0
          else inferIOAppSpineArrCached fuel ctx depth p.body argsRev r (count + 1) cache
        else
          match inferIOCached fuel ctx depth arg cache with
          | .err => .err
          | .ok ta c1 =>
            if hEqInstArrRevRange ta p.ty argsRev (r + 1) count 0 then
              if Nat.beq r 0 then
                let ⟨v, c2⟩ := c1.instArrRevRangeC p.body argsRev 0 (count + 1) 0
                .ok v c2
              else inferIOAppSpineArrCached fuel ctx depth p.body argsRev r (count + 1) c1
            else
              let ⟨pty, c1a⟩ := c1.instArrRevRangeC p.ty argsRev (r + 1) count 0
              match defeqCached fuel ctx depth true ta pty c1a with
              | .err => .err
              | .ok true c2 =>
                if Nat.beq r 0 then
                  let ⟨v, c3⟩ := c2.instArrRevRangeC p.body argsRev 0 (count + 1) 0
                  .ok v c3
                else inferIOAppSpineArrCached fuel ctx depth p.body argsRev r (count + 1) c2
              | .ok false _ => .err
      | none =>
        let ⟨sp', c0⟩ := cache.instArrRevRangeC tySpine argsRev (r + 1) count 0
        match whnfCached fuel ctx depth sp' c0 with
        | .err => .err
        | .ok wf c1 =>
          match hExprAsForall? wf with
          | none => .err
          | some p =>
            if p.bmeta.pw.isNever then
              if Nat.beq r 0 then
                let ⟨v, c2⟩ := c1.inst1C p.body arg 0
                .ok v c2
              else inferIOAppSpineArrCached fuel ctx depth p.body argsRev r 1 c1
            else
              match inferIOCached fuel ctx depth arg c1 with
              | .err => .err
              | .ok ta c2 =>
                if hexprEqFO ta p.ty then
                  if Nat.beq r 0 then
                    let ⟨v, c3⟩ := c2.inst1C p.body arg 0
                    .ok v c3
                  else inferIOAppSpineArrCached fuel ctx depth p.body argsRev r 1 c2
                else
                  match defeqCached fuel ctx depth true ta p.ty c2 with
                  | .err => .err
                  | .ok true c3 =>
                    if Nat.beq r 0 then
                      let ⟨v, c4⟩ := c3.inst1C p.body arg 0
                      .ok v c4
                    else inferIOAppSpineArrCached fuel ctx depth p.body argsRev r 1 c3
                  | .ok false _ => .err
termination_by structural fuel => fuel

/-- Telescope-batched io-grade `∀` sort inference (O(k) threaded `PropWhen` + guarded suffix hit). -/
def inferIOForallTeleCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → List (HExpr md) → CheckCache md → CacheLvlPwRes md
  | 0, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, e, fvsRev, cache =>
    let closedHit : Option Level :=
      if !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 && Nat.ble (HExpr.fvarBound e) depth then
        match cache.inferIOC.get? e with
        | some (.sort _ _ v) => some v
        | _ =>
          match cache.inferC.get? e with
          | some (.sort _ _ v) => some v
          | _ => none
      else none
    match closedHit with
    | some v => .ok v (Level.zeronessOf v) cache
    | none =>
      match hExprAsForall? e with
      | some p =>
        let ⟨ty', c0⟩ := cache.instListClosedC p.ty fvsRev 0
        match inferIOCached fuel ctx depth ty' c0 with
        | .err => .err
        | .ok sty c1 =>
          match whnfCached fuel ctx depth sty c1 with
          | .err => .err
          | .ok wty c2 =>
            match hExprAsSort? wty with
            | none => .err
            | some u =>
              let ⟨fv, c2a⟩ := c2.internFVarC depth ty'
              match inferIOForallTeleCached fuel ctx (depth + 1) p.body (fv :: fvsRev) c2a with
              | .err => .err
              | .ok v pv c3 =>
                if pwEqFO pv p.bmeta.pw then .ok (.imax u v) pv c3 else .err
      | none =>
        let ⟨e', c0⟩ := cache.instListClosedC e fvsRev 0
        match inferIOCached fuel ctx depth e' c0 with
        | .err => .err
        | .ok sb c1 =>
          match whnfCached fuel ctx depth sb c1 with
          | .err => .err
          | .ok wb c2 =>
            match hExprAsSort? wb with
            | none => .err
            | some v => .ok v (Level.zeronessOf v) c2
termination_by structural fuel => fuel

/-- Telescope-batched io-grade `λ` inference (hybrid `List` + guarded closed-suffix cache hit). -/
def inferIOLamTeleCached {md : Mode} :
    Nat → FinalHEnv md → Nat → Nat → HExpr md → List (HExpr md) →
    CheckCache md → CacheRes md
  | 0, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, baseDepth, k, e, fvsRev, cache =>
    let closedHit : Option (HExpr md) :=
      if !Nat.beq k 0 && !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
          Nat.ble (HExpr.fvarBound e) baseDepth then
        match cache.inferIOC.get? e with
        | some hit => some hit
        | none => cache.inferC.get? e
      else none
    match closedHit with
    | some hit => .ok hit cache
    | none =>
      match hExprAsLam? e with
      | none => .err
      | some p =>
        let curDepth := baseDepth + k
        let ⟨ty', c00⟩ := cache.instListClosedC p.ty fvsRev 0
        let ⟨fv, c0⟩ := c00.internFVarC curDepth ty'
        let fvsRev' := fv :: fvsRev
        match hLamPw p.body with
        | some pwI =>
          if pwEqFO p.bmeta.pw pwI then
            match inferIOLamTeleCached fuel ctx baseDepth (k + 1) p.body fvsRev' c0 with
            | .err => .err
            | .ok resBody c1 =>
              let ⟨res, c2⟩ := c1.internForallEC p.ty resBody p.bmeta
              .ok res c2
          else .err
        | none =>
          let ⟨bOpen, c0a⟩ := c0.instListClosedC p.body fvsRev' 0
          match inferIOCached fuel ctx (curDepth + 1) bOpen c0a with
          | .err => .err
          | .ok bt c1 =>
            match hTypeSortPW ctx bt with
            | some pw =>
              if pwEqFO pw p.bmeta.pw then
                let ⟨bAbs, c2⟩ := c1.abstractRangeC bt baseDepth (k + 1) 0
                let ⟨res, c3⟩ := c2.internForallEC p.ty bAbs p.bmeta
                .ok res c3
              else .err
            | none =>
              match inferIOCached fuel ctx (curDepth + 1) bt c1 with
              | .err => .err
              | .ok btt c2 =>
                match whnfCached fuel ctx (curDepth + 1) btt c2 with
                | .err => .err
                | .ok wb c3 =>
                  match hExprAsSort? wb with
                  | none => .err
                  | some vb =>
                    if pwEqFO (Level.zeronessOf vb) p.bmeta.pw then
                      let ⟨bAbs, c4⟩ := c3.abstractRangeC bt baseDepth (k + 1) 0
                      let ⟨res, c5⟩ := c4.internForallEC p.ty bAbs p.bmeta
                      .ok res c5
                    else .err
termination_by structural fuel => fuel

/-- Telescope-batched definitional equality for consecutive `∀` or `λ` binders (hybrid `List`). -/
def defeqTeleCached {md : Mode} :
    Nat → FinalHEnv md → Nat → Bool → HExpr md → HExpr md → List (HExpr md) →
    CheckCache md → CacheBoolRes md
  | 0, _, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, isForall, a, b, fvsRev, cache =>
    if hexprEqFO a b then .ok true cache
    else
      match hExtractBinderPair isForall a b with
      | some bp =>
        let ⟨ty₂', c0⟩ := cache.instListClosedC bp.ty₂ fvsRev 0
        let domStep : CacheBoolRes md :=
          if hexprEqFO bp.ty₁ bp.ty₂ then .ok true c0
          else
            let ⟨ty₁', c0a⟩ := c0.instListClosedC bp.ty₁ fvsRev 0
            defeqCached fuel ctx depth true ty₁' ty₂' c0a
        match domStep with
        | .err => .err
        | .ok false c1 => .ok false c1
        | .ok true c1 =>
          let ⟨fv, c1a⟩ := c1.internFVarC depth ty₂'
          match defeqTeleCached fuel ctx (depth + 1) isForall bp.body₁ bp.body₂ (fv :: fvsRev) c1a with
          | .err => .err
          | .ok false c2 => .ok false c2
          | .ok true c2 => if pwEqFO bp.m₁.pw bp.m₂.pw then .ok true c2 else .err
      | none =>
        let ⟨a', c0⟩ := cache.instListClosedC a fvsRev 0
        let ⟨b', c1⟩ := c0.instListClosedC b fvsRev 0
        defeqCached fuel ctx depth true a' b' c1
termination_by structural fuel => fuel

end

/-! ## Cached full-grade type inference (compact 5-function mutual block) -/

mutual

/-- Memoized full-grade type inference (`infer`) probing `cache.inferC`. -/
def inferCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → CheckCache md → CacheRes md
  | 0, _, _, _, _ => .err
  | fuel + 1, ctx, depth, e, cache =>
    match e with
    | .sort _ _ u => .ok (HExpr.mkSort (.succ u)) cache
    | .fvar _ _ idx ty => if Nat.blt idx depth then .ok ty cache else .err
    | .const _ _ n us =>
      match ctx.find? n with
      | none => .err
      | some ci =>
        if ci.isTowerEntry then .err
        else
          let cv := ci.toConstantVal
          if Nat.beq us.length cv.levelParams.length then
            let (ty, c1) := constTyAtH cv us cache
            .ok ty c1
          else .err
    | .lit _ _ (.natVal _) => if ctx.hasNat then .ok (HExpr.mkConst natName []) cache else .err
    | .lit _ _ (.strVal _) => if ctx.hasStr then .ok (HExpr.mkConst stringName []) cache else .err
    | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err
    | .forallE _ _ _ _ _ | .lam _ _ _ _ _ | .app _ _ _ _ | .proj _ _ _ _ _ =>
      let k := HExpr.fvarBound e
      if Nat.ble k depth then
        match cache.inferC.get? e with
        | some hit => .ok hit cache
        | none =>
          match inferStepCached fuel ctx k e cache with
          | .err => .err
          | .ok out c1 =>
            if HExpr.fvarBoundLe k out then
              .ok out (c1.setInfer e out)
            else .err
      else inferStepCached fuel ctx depth e cache
termination_by structural fuel => fuel

/-- Non-caching compound step for `inferCached`. -/
def inferStepCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → CheckCache md → CacheRes md
  | 0, _, _, _, _ => .err
  | fuel + 1, ctx, depth, e, cache =>
    match e with
    | .forallE _ _ ty body mb =>
      match inferCached fuel ctx depth ty cache with
      | .err => .err
      | .ok sty c1 =>
        match whnfCached fuel ctx depth sty c1 with
        | .err => .err
        | .ok wty c2 =>
          match hExprAsSort? wty with
          | none => .err
          | some u =>
            let ⟨fv, c2a⟩ := c2.internFVarC depth ty
            match inferForallTeleCached fuel ctx (depth + 1) body [fv] c2a with
            | .err => .err
            | .ok v pv c3 =>
              if pwEqFO pv mb.pw then .ok (HExpr.mkSort (.imax u v)) c3
              else .err
    | .lam _ _ ty body mb =>
      if Nat.beq (HExpr.bvarBound e) 0 && Nat.ble (HExpr.fvarBound e) depth then
        inferLamTeleCached fuel ctx depth 0 e [] cache
      else
        match inferCached fuel ctx depth ty cache with
        | .err => .err
        | .ok sty c1 =>
          match whnfCached fuel ctx depth sty c1 with
          | .err => .err
          | .ok wty c2 =>
            match hExprAsSort? wty with
            | none => .err
            | some _ =>
              let ⟨bOpen, c2a⟩ := c2.inst1C body (HExpr.mkFVar depth ty) 0
              match inferCached fuel ctx (depth + 1) bOpen c2a with
              | .err => .err
              | .ok bt c3 =>
                match hLamPw body with
                | some pwI =>
                  if pwEqFO mb.pw pwI then
                    let ⟨bAbs, c4⟩ := c3.abstract1C bt depth 0
                    .ok (HExpr.mkForallE ty bAbs mb) c4
                  else .err
                | none =>
                  match hTypeSortPW ctx bt with
                  | some pw =>
                    if pwEqFO pw mb.pw then
                      let ⟨bAbs, c4⟩ := c3.abstract1C bt depth 0
                      .ok (HExpr.mkForallE ty bAbs mb) c4
                    else .err
                  | none =>
                    match inferIOCached fuel ctx (depth + 1) bt c3 with
                    | .err => .err
                    | .ok btt c4 =>
                      match whnfCached fuel ctx (depth + 1) btt c4 with
                      | .err => .err
                      | .ok wb c5 =>
                        match hExprAsSort? wb with
                        | none => .err
                        | some vb =>
                          if pwEqFO (Level.zeronessOf vb) mb.pw then
                            let ⟨bAbs, c6⟩ := c5.abstract1C bt depth 0
                            .ok (HExpr.mkForallE ty bAbs mb) c6
                          else .err
    | .app _ _ f a =>
      if !hExprIsApp f then
        match inferCached fuel ctx depth f cache with
        | .err => .err
        | .ok tf c1 =>
          let wfStep : CacheRes md :=
            if hExprIsForall tf then .ok tf c1
            else whnfCached fuel ctx depth tf c1
          match wfStep with
          | .err => .err
          | .ok wf c2 =>
            match hExprAsForall? wf with
            | none => .err
            | some p =>
              match inferCached fuel ctx depth a c2 with
              | .err => .err
              | .ok ta c3 =>
                if hexprEqFO ta p.ty then
                  let ⟨v, c4⟩ := c3.inst1C p.body a 0
                  .ok v c4
                else
                  match defeqCached fuel ctx depth true ta p.ty c3 with
                  | .err => .err
                  | .ok true c4 =>
                    let ⟨v, c5⟩ := c4.inst1C p.body a 0
                    .ok v c5
                  | .ok false _ => .err
      else if Nat.beq (HExpr.bvarBound e) 0 then
        let sp := hCollectAppSpineArr e
        match inferCached fuel ctx depth sp.fn cache with
        | .err => .err
        | .ok tf c1 => inferAppSpineArrCached fuel ctx depth tf sp.argsRev sp.argsRev.size 0 c1
      else
        let sp := hCollectAppSpineAcc e []
        match inferCached fuel ctx depth sp.fn cache with
        | .err => .err
        | .ok tf c1 => inferAppSpineCached fuel ctx depth tf [] sp.args c1
    | .proj _ _ sn i pe =>
      match inferCached fuel ctx depth pe cache with
      | .err => .err
      | .ok tpe c1 =>
        match whnfCached fuel ctx depth tpe c1 with
        | .err => .err
        | .ok te c2 =>
          let sp := hCollectAppSpineRev te
          match hExprAsConst? sp.fn with
          | none => .err
          | some hd =>
            match ctx.findProj? hd.name i with
            | some entry =>
              if keyEqArr hd.name sn && Nat.beq sp.argsRev.length entry.numParams &&
                  Nat.beq hd.levels.length entry.levelParams.length &&
                  entry.fireOk hd.levels then
                hProjEntryTypeAtClosedRevC entry hd.levels sp.argsRev pe c2
              else .err
            | none => .err
    | _ => inferCached fuel ctx depth e cache
termination_by structural fuel => fuel

/-- Delayed-substitution full-grade application spine inference (hybrid `List`/thresholded-`Array`). -/
def inferAppSpineCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → List (HExpr md) → List (HExpr md) →
    CheckCache md → CacheRes md
  | 0, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, tySpine, subsRev, args, cache =>
    match args with
    | [] =>
      let ⟨v, c0⟩ := cache.instListClosedC tySpine subsRev 0
      .ok v c0
    | arg :: rest =>
      if Nat.beq (HExpr.bvarBound arg) 0 then
        match hExprAsForall? tySpine with
        | some p =>
          match inferCached fuel ctx depth arg cache with
          | .err => .err
          | .ok ta c1 =>
            if hEqInstListClosed ta p.ty subsRev 0 then
              inferAppSpineCached fuel ctx depth p.body (arg :: subsRev) rest c1
            else
              let ⟨pty, c1a⟩ := c1.instListClosedC p.ty subsRev 0
              match defeqCached fuel ctx depth true ta pty c1a with
              | .err => .err
              | .ok true c2 => inferAppSpineCached fuel ctx depth p.body (arg :: subsRev) rest c2
              | .ok false _ => .err
        | none =>
          let ⟨sp', c0⟩ := cache.instListClosedC tySpine subsRev 0
          match whnfCached fuel ctx depth sp' c0 with
          | .err => .err
          | .ok wf c1 =>
            match hExprAsForall? wf with
            | none => .err
            | some p =>
              match inferCached fuel ctx depth arg c1 with
              | .err => .err
              | .ok ta c2 =>
                match defeqCached fuel ctx depth true ta p.ty c2 with
                | .err => .err
                | .ok true c3 => inferAppSpineCached fuel ctx depth p.body [arg] rest c3
                | .ok false _ => .err
      else .err
termination_by structural fuel => fuel

/-- Zero-`List` array-slice delayed-substitution full-grade application spine inference. -/
def inferAppSpineArrCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → Array (HExpr md) → Nat → Nat →
    CheckCache md → CacheRes md
  | 0, _, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, tySpine, argsRev, rem, count, cache =>
    match rem with
    | 0 =>
      let ⟨v, c0⟩ := cache.instArrRevRangeC tySpine argsRev 0 count 0
      .ok v c0
    | r + 1 =>
      let arg := argsRev.getD r HExpr.dummy
      match hExprAsForall? tySpine with
      | some p =>
        match inferCached fuel ctx depth arg cache with
        | .err => .err
        | .ok ta c1 =>
          if hEqInstArrRevRange ta p.ty argsRev (r + 1) count 0 then
            if Nat.beq r 0 then
              let ⟨v, c2⟩ := c1.instArrRevRangeC p.body argsRev 0 (count + 1) 0
              .ok v c2
            else inferAppSpineArrCached fuel ctx depth p.body argsRev r (count + 1) c1
          else
            let ⟨pty, c1a⟩ := c1.instArrRevRangeC p.ty argsRev (r + 1) count 0
            match defeqCached fuel ctx depth true ta pty c1a with
            | .err => .err
            | .ok true c2 =>
              if Nat.beq r 0 then
                let ⟨v, c3⟩ := c2.instArrRevRangeC p.body argsRev 0 (count + 1) 0
                .ok v c3
              else inferAppSpineArrCached fuel ctx depth p.body argsRev r (count + 1) c2
            | .ok false _ => .err
      | none =>
        let ⟨sp', c0⟩ := cache.instArrRevRangeC tySpine argsRev (r + 1) count 0
        match whnfCached fuel ctx depth sp' c0 with
        | .err => .err
        | .ok wf c1 =>
          match hExprAsForall? wf with
          | none => .err
          | some p =>
            match inferCached fuel ctx depth arg c1 with
            | .err => .err
            | .ok ta c2 =>
              if hexprEqFO ta p.ty then
                if Nat.beq r 0 then
                  let ⟨v, c3⟩ := c2.inst1C p.body arg 0
                  .ok v c3
                else inferAppSpineArrCached fuel ctx depth p.body argsRev r 1 c2
              else
                match defeqCached fuel ctx depth true ta p.ty c2 with
                | .err => .err
                | .ok true c3 =>
                  if Nat.beq r 0 then
                    let ⟨v, c4⟩ := c3.inst1C p.body arg 0
                    .ok v c4
                  else inferAppSpineArrCached fuel ctx depth p.body argsRev r 1 c3
                | .ok false _ => .err
termination_by structural fuel => fuel

/-- Telescope-batched full-grade `∀` sort inference (O(k) threaded `PropWhen` + guarded suffix hit). -/
def inferForallTeleCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → List (HExpr md) → CheckCache md → CacheLvlPwRes md
  | 0, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, e, fvsRev, cache =>
    let closedHit : Option Level :=
      if !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 && Nat.ble (HExpr.fvarBound e) depth then
        match cache.inferC.get? e with
        | some (.sort _ _ v) => some v
        | _ => none
      else none
    match closedHit with
    | some v => .ok v (Level.zeronessOf v) cache
    | none =>
      match hExprAsForall? e with
      | some p =>
        let ⟨ty', c0⟩ := cache.instListClosedC p.ty fvsRev 0
        match inferCached fuel ctx depth ty' c0 with
        | .err => .err
        | .ok sty c1 =>
          match whnfCached fuel ctx depth sty c1 with
          | .err => .err
          | .ok wty c2 =>
            match hExprAsSort? wty with
            | none => .err
            | some u =>
              let ⟨fv, c2a⟩ := c2.internFVarC depth ty'
              match inferForallTeleCached fuel ctx (depth + 1) p.body (fv :: fvsRev) c2a with
              | .err => .err
              | .ok v pv c3 =>
                if pwEqFO pv p.bmeta.pw then .ok (.imax u v) pv c3 else .err
      | none =>
        let ⟨e', c0⟩ := cache.instListClosedC e fvsRev 0
        match inferCached fuel ctx depth e' c0 with
        | .err => .err
        | .ok sb c1 =>
          match whnfCached fuel ctx depth sb c1 with
          | .err => .err
          | .ok wb c2 =>
            match hExprAsSort? wb with
            | none => .err
            | some v => .ok v (Level.zeronessOf v) c2
termination_by structural fuel => fuel

/-- Telescope-batched full-grade `λ` inference (hybrid `List` + guarded closed-suffix cache hit). -/
def inferLamTeleCached {md : Mode} :
    Nat → FinalHEnv md → Nat → Nat → HExpr md → List (HExpr md) →
    CheckCache md → CacheRes md
  | 0, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, baseDepth, k, e, fvsRev, cache =>
    let closedHit : Option (HExpr md) :=
      if !Nat.beq k 0 && !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
          Nat.ble (HExpr.fvarBound e) baseDepth then
        cache.inferC.get? e
      else none
    match closedHit with
    | some hit => .ok hit cache
    | none =>
      match hExprAsLam? e with
      | none => .err
      | some p =>
        let curDepth := baseDepth + k
        let ⟨ty', c0⟩ := cache.instListClosedC p.ty fvsRev 0
        match inferCached fuel ctx curDepth ty' c0 with
        | .err => .err
        | .ok sty c1 =>
          match whnfCached fuel ctx curDepth sty c1 with
          | .err => .err
          | .ok wty c2 =>
            match hExprAsSort? wty with
            | none => .err
            | some _ =>
              let ⟨fv, c20⟩ := c2.internFVarC curDepth ty'
              let fvsRev' := fv :: fvsRev
              match hLamPw p.body with
              | some pwI =>
                if pwEqFO p.bmeta.pw pwI then
                  match inferLamTeleCached fuel ctx baseDepth (k + 1) p.body fvsRev' c20 with
                  | .err => .err
                  | .ok resBody c3 =>
                    let ⟨res, c4⟩ := c3.internForallEC p.ty resBody p.bmeta
                    .ok res c4
                else .err
              | none =>
                let ⟨bOpen, c2a⟩ := c20.instListClosedC p.body fvsRev' 0
                match inferCached fuel ctx (curDepth + 1) bOpen c2a with
                | .err => .err
                | .ok bt c3 =>
                  match hTypeSortPW ctx bt with
                  | some pw =>
                    if pwEqFO pw p.bmeta.pw then
                      let ⟨bAbs, c4⟩ := c3.abstractRangeC bt baseDepth (k + 1) 0
                      let ⟨res, c5⟩ := c4.internForallEC p.ty bAbs p.bmeta
                      .ok res c5
                    else .err
                  | none =>
                    match inferIOCached fuel ctx (curDepth + 1) bt c3 with
                    | .err => .err
                    | .ok btt c4 =>
                      match whnfCached fuel ctx (curDepth + 1) btt c4 with
                      | .err => .err
                      | .ok wb c5 =>
                        match hExprAsSort? wb with
                        | none => .err
                        | some vb =>
                          if pwEqFO (Level.zeronessOf vb) p.bmeta.pw then
                            let ⟨bAbs, c6⟩ := c5.abstractRangeC bt baseDepth (k + 1) 0
                            let ⟨res, c7⟩ := c6.internForallEC p.ty bAbs p.bmeta
                            .ok res c7
                          else .err
termination_by structural fuel => fuel

end

/-! ## Cached annotation (telescope-batched ∀/λ + `annotC` + `SubstMemo`), `ensureSort`, and `isDefEq` -/

/-- Monomorphic result for pointer-preserving `annotateGoCached`. -/
inductive HAnnotRes (md : Mode) where
  | ok (val : HExpr md) (changed : Bool) (cache : CheckCache md)
  | err

structure HAnnotBinder (md : Mode) where
  ty : HExpr md
  mb : BinderMeta

/-- Check whether every binder on `stk` already matches the `PropWhen` that
`hAnnotBindersOutC` would write (enabling O(1) pointer reuse of the entire telescope!). -/
def hAnnotBindersPwUnchanged {md : Mode} : List (HAnnotBinder md) → PropWhen → Bool
  | [], _ => true
  | ⟨_, mb⟩ :: rest, pw =>
    let mbPw := if pwWritten mb.pw then mb.pw else pw
    pwEqFO mbPw mb.pw && hAnnotBindersPwUnchanged rest mbPw

/-- Rebuild a peeled binder telescope outward, abstracting each opened domain with
DAG-memoized `abstractRangeC` and threading the written `PropWhen` outward. -/
def hAnnotBindersOutC {md : Mode} (isForall : Bool) (d : Nat) (pw? : Option PropWhen) :
    List (HAnnotBinder md) → Nat → HExpr md → CheckCache md → HSubstCacheRes md
  | [], _, cur, cache => ⟨cur, cache⟩
  | ⟨ty', mb⟩ :: rest, j, cur, cache =>
    let ⟨tyAbs, c1⟩ := cache.abstractRangeC ty' d j 0
    let mb' : BinderMeta :=
      match pw? with
      | none => mb
      | some pw => if pwWritten mb.pw then mb else { mb with pw }
    let ⟨node, c2⟩ :=
      if isForall then c1.internForallEC tyAbs cur mb' else c1.internLamC tyAbs cur mb'
    let pwNext : Option PropWhen :=
      match pw? with
      | none => none
      | some _ => some mb'.pw
    hAnnotBindersOutC isForall d pwNext rest (j - 1) node c2

/-- O(1) head resolution under `instListClosed t fvsRev 0` for binder/let/proj-free terms. -/
@[inline] def hSubstHead? {md : Mode} (fvsRev : List (HExpr md)) (t : HExpr md) :
    Option (HExpr md) :=
  match hGetAppFn t with
  | .bvar _ _ i => some (hInstBVarList 0 fvsRev i)
  | .fvar _ _ _ ty => if Nat.beq (HExpr.bvarBound ty) 0 then some (hGetAppFn t) else none
  | fn => some fn

mutual
/-- Pointer-preserving DAG-memoized annotation pass probing `cache.annotC` at clamped depth `k`.
Tracks `changed : Bool` so unchanged sub-DAGs reuse their exact original pointer (zero
duplicate non-pointer-equal DAG copies!), and caches idempotent `out ↦ (out, false)` when
changed so `let`-substituted values hit `annotC` in 2 instructions via `PtrEqReflect`! -/
def annotateGoCached {md : Mode} :
    Nat → FinalHEnv md → Bool → Nat → HExpr md → CheckCache md → HAnnotRes md
  | 0, _, _, _, _, _ => .err
  | fuel + 1, ctx, preAnnotated, depth, e, cache =>
    match e with
    | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ => .ok e false cache
    | .fvar _ _ idx _ => if Nat.blt idx depth then .ok e false cache else .err
    | .lit _ _ (.natVal _) => if ctx.hasNat then .ok e false cache else .err
    | .lit _ _ (.strVal _) => if ctx.hasStr then .ok e false cache else .err
    | .app _ _ _ _ | .forallE _ _ _ _ _ | .lam _ _ _ _ _ | .proj _ _ _ _ _ =>
      if !HExpr.hasBLP e && (!HExpr.hasLit e || (ctx.hasNat && ctx.hasStr)) &&
          Nat.ble (HExpr.fvarBound e) depth then .ok e false cache
      else if preAnnotated && !HExpr.hasLet e && Nat.beq (HExpr.bvarBound e) 0 &&
          Nat.ble (HExpr.fvarBound e) depth then .ok e false cache
      else
        let k := HExpr.fvarBound e
        if !preAnnotated && Nat.ble k depth then
          match cache.annotC.getHit e with
          | .hit val ch => .ok val ch cache
          | .miss =>
            match annotateStepCached fuel ctx false k e cache with
            | .err => .err
            | .ok out ch c1 =>
              if HExpr.fvarBoundLe k out then
                let c2 := c1.setAnnot e out ch
                let c3 :=
                  if ch && !hIsSmallMeta out.metaW && Nat.beq (HExpr.bvarBound out) 0 then
                    c2.setAnnot out out false
                  else c2
                .ok out ch c3
              else .err
        else
          let kc := HExpr.clampDepth depth e
          if Nat.blt kc depth then
            match annotateStepCached fuel ctx preAnnotated kc e cache with
            | .ok out ch c1 => if HExpr.fvarBoundLe kc out then .ok out ch c1 else .err
            | .err => .err
          else annotateStepCached fuel ctx preAnnotated depth e cache
    | .letE _ _ _ _ _ _ =>
      let k := HExpr.fvarBound e
      if !preAnnotated && Nat.ble k depth then
        match cache.annotC.getHit e with
        | .hit val ch => .ok val ch cache
        | .miss =>
          match annotateStepCached fuel ctx false k e cache with
          | .err => .err
          | .ok out _ c1 =>
            if HExpr.fvarBoundLe k out then
              let c2 := c1.setAnnot e out true
              let c3 :=
                if !hIsSmallMeta out.metaW && Nat.beq (HExpr.bvarBound out) 0 then
                  c2.setAnnot out out false
                else c2
              .ok out true c3
            else .err
      else
        let kc := HExpr.clampDepth depth e
        if Nat.blt kc depth then
          match annotateStepCached fuel ctx preAnnotated kc e cache with
          | .ok out _ c1 => if HExpr.fvarBoundLe kc out then .ok out true c1 else .err
          | .err => .err
        else annotateStepCached fuel ctx preAnnotated depth e cache
termination_by structural fuel => fuel

/-- Leaf completion for a peeled `∀`-telescope (hybrid `List`, reuses `orig` when unchanged!). -/
def annotatePisLeafCached {md : Mode} :
    Nat → FinalHEnv md → Bool → Nat → Nat → HExpr md → Bool → HExpr md → List (HExpr md) →
    List (HAnnotBinder md) → CheckCache md → HAnnotRes md
  | 0, _, _, _, _, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, preAnnotated, d, k, orig, canReuse, t, fvsRev, stk, cache =>
    if !HExpr.hasBLP t && (!HExpr.hasLit t || (ctx.hasNat && ctx.hasStr)) &&
        Nat.ble (HExpr.fvarBound t) d && Nat.ble (HExpr.bvarBound t) k then
      if preAnnotated then
        if canReuse then .ok orig false cache
        else
          let ⟨out, c3⟩ := hAnnotBindersOutC true d none stk (k - 1) t cache
          .ok out true c3
      else
        let fastPw : Option PropWhen :=
          match hSubstHead? fvsRev t with
          | none => none
          | some fn =>
            match fn with
            | .sort _ _ _ => if Nat.beq (hNumArgs t) 0 then some .never else none
            | _ => hHeadTypePW ctx fn (hNumArgs t)
        match fastPw with
        | some pw =>
          if canReuse && hAnnotBindersPwUnchanged stk pw then .ok orig false cache
          else
            let ⟨out, c4⟩ := hAnnotBindersOutC true d (some pw) stk (k - 1) t cache
            .ok out true c4
        | none =>
          let ⟨tOpen, c0⟩ := cache.instListClosedC t fvsRev 0
          match inferIOCached fuel ctx (d + k) tOpen c0 with
          | .err => .err
          | .ok sb c2 =>
            match whnfCached fuel ctx (d + k) sb c2 with
            | .err => .err
            | .ok wb c3 =>
              match hExprAsSort? wb with
              | none => .err
              | some v =>
                let pw := Level.zeronessOf v
                if canReuse && hAnnotBindersPwUnchanged stk pw then .ok orig false c3
                else
                  let ⟨out, c4⟩ := hAnnotBindersOutC true d (some pw) stk (k - 1) t c3
                  .ok out true c4
    else
      let ⟨tOpen, c0⟩ := cache.instListClosedC t fvsRev 0
      match annotateGoCached fuel ctx preAnnotated (d + k) tOpen c0 with
      | .err => .err
      | .ok leaf' leafCh c1 =>
        if preAnnotated then
          if canReuse && !leafCh then .ok orig false c1
          else
            let ⟨cur, c2⟩ := c1.abstractRangeC leaf' d k 0
            let ⟨out, c3⟩ := hAnnotBindersOutC true d none stk (k - 1) cur c2
            .ok out true c3
        else
          let pwStep : AnnotPWRes md :=
            match hTypeSortPW ctx leaf' with
            | some pw => .ok pw c1
            | none =>
              match inferIOCached fuel ctx (d + k) leaf' c1 with
              | .err => .err
              | .ok sb c2 =>
                match whnfCached fuel ctx (d + k) sb c2 with
                | .err => .err
                | .ok wb c3 =>
                  match hExprAsSort? wb with
                  | none => .err
                  | some v => .ok (Level.zeronessOf v) c3
          match pwStep with
          | .err => .err
          | .ok pw c2 =>
            if canReuse && !leafCh && hAnnotBindersPwUnchanged stk pw then
              .ok orig false c2
            else
              let ⟨cur, c3⟩ := c2.abstractRangeC leaf' d k 0
              let ⟨out, c4⟩ := hAnnotBindersOutC true d (some pw) stk (k - 1) cur c3
              .ok out true c4
termination_by structural fuel => fuel

/-- Telescope-batched `∀`-binder annotation (hybrid `List`, opens and abstracts the whole chain in one pass). -/
def annotatePisCached {md : Mode} :
    Nat → FinalHEnv md → Bool → Nat → Nat → HExpr md → Bool → HExpr md → List (HExpr md) →
    List (HAnnotBinder md) → CheckCache md → HAnnotRes md
  | 0, _, _, _, _, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, preAnnotated, d, k, orig, canReuse, t, fvsRev, stk, cache =>
    let tailHit : Bool :=
      !preAnnotated && !hIsSmallMeta t.metaW && Nat.beq (HExpr.bvarBound t) 0 && cache.annotC.contains t
    if tailHit then
      annotatePisLeafCached fuel ctx preAnnotated d k orig canReuse t fvsRev stk cache
    else
      match t with
      | .forallE _ _ ty body mb =>
        let ⟨tyOpen, c0⟩ := cache.instListClosedC ty fvsRev 0
        match annotateGoCached fuel ctx preAnnotated (d + k) tyOpen c0 with
        | .err => .err
        | .ok ty' chTy c1 =>
          let ⟨fv, c2⟩ := c1.internFVarC (d + k) ty'
          annotatePisCached fuel ctx preAnnotated d (k + 1) orig (canReuse && !chTy) body
            (fv :: fvsRev) (⟨ty', mb⟩ :: stk) c2
      | _ => annotatePisLeafCached fuel ctx preAnnotated d k orig canReuse t fvsRev stk cache
termination_by structural fuel => fuel

/-- Leaf completion for a peeled `λ`-telescope (hybrid `List`, reuses `orig` when unchanged!). -/
def annotateLamsLeafCached {md : Mode} :
    Nat → FinalHEnv md → Bool → Nat → Nat → HExpr md → Bool → HExpr md → List (HExpr md) →
    List (HAnnotBinder md) → CheckCache md → HAnnotRes md
  | 0, _, _, _, _, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, preAnnotated, d, k, orig, canReuse, t, fvsRev, stk, cache =>
    if !HExpr.hasBLP t && (!HExpr.hasLit t || (ctx.hasNat && ctx.hasStr)) &&
        Nat.ble (HExpr.fvarBound t) d && Nat.ble (HExpr.bvarBound t) k then
      if preAnnotated then
        if canReuse then .ok orig false cache
        else
          let ⟨out, c3⟩ := hAnnotBindersOutC false d none stk (k - 1) t cache
          .ok out true c3
      else
        let fastPw : Option PropWhen :=
          match hSubstHead? fvsRev t with
          | none => none
          | some fn => hHeadProofPW ctx fn
        match fastPw with
        | some pw =>
          if canReuse && hAnnotBindersPwUnchanged stk pw then .ok orig false cache
          else
            let ⟨out, c4⟩ := hAnnotBindersOutC false d (some pw) stk (k - 1) t cache
            .ok out true c4
        | none =>
          let ⟨tOpen, c0⟩ := cache.instListClosedC t fvsRev 0
          match inferIOCached fuel ctx (d + k) tOpen c0 with
          | .err => .err
          | .ok bt c2 =>
            let pwStep : AnnotPWRes md :=
              match hTypeSortPW ctx bt with
              | some pw => .ok pw c2
              | none =>
                match inferIOCached fuel ctx (d + k) bt c2 with
                | .err => .err
                | .ok btt c3 =>
                  match whnfCached fuel ctx (d + k) btt c3 with
                  | .err => .err
                  | .ok wb c4 =>
                    match hExprAsSort? wb with
                    | none => .err
                    | some vb => .ok (Level.zeronessOf vb) c4
            match pwStep with
            | .err => .err
            | .ok pw c4 =>
              if canReuse && hAnnotBindersPwUnchanged stk pw then .ok orig false c4
              else
                let ⟨out, c5⟩ := hAnnotBindersOutC false d (some pw) stk (k - 1) t c4
                .ok out true c5
    else
      let ⟨tOpen, c0⟩ := cache.instListClosedC t fvsRev 0
      match annotateGoCached fuel ctx preAnnotated (d + k) tOpen c0 with
      | .err => .err
      | .ok leaf' leafCh c1 =>
        if preAnnotated then
          if canReuse && !leafCh then .ok orig false c1
          else
            let ⟨cur, c2⟩ := c1.abstractRangeC leaf' d k 0
            let ⟨out, c3⟩ := hAnnotBindersOutC false d none stk (k - 1) cur c2
            .ok out true c3
        else
          let pwStep : AnnotPWRes md :=
            match hProofPW ctx leaf' with
            | some pw => .ok pw c1
            | none =>
              match inferIOCached fuel ctx (d + k) leaf' c1 with
              | .err => .err
              | .ok bt c2 =>
                match hTypeSortPW ctx bt with
                | some pw => .ok pw c2
                | none =>
                  match inferIOCached fuel ctx (d + k) bt c2 with
                  | .err => .err
                  | .ok btt c3 =>
                    match whnfCached fuel ctx (d + k) btt c3 with
                    | .err => .err
                    | .ok wb c4 =>
                      match hExprAsSort? wb with
                      | none => .err
                      | some vb => .ok (Level.zeronessOf vb) c4
          match pwStep with
          | .err => .err
          | .ok pw c2 =>
            if canReuse && !leafCh && hAnnotBindersPwUnchanged stk pw then
              .ok orig false c2
            else
              let ⟨cur, c3⟩ := c2.abstractRangeC leaf' d k 0
              let ⟨out, c4⟩ := hAnnotBindersOutC false d (some pw) stk (k - 1) cur c3
              .ok out true c4
termination_by structural fuel => fuel

/-- Telescope-batched `λ`-binder annotation (hybrid `List`, opens and abstracts the whole chain in one pass). -/
def annotateLamsCached {md : Mode} :
    Nat → FinalHEnv md → Bool → Nat → Nat → HExpr md → Bool → HExpr md → List (HExpr md) →
    List (HAnnotBinder md) → CheckCache md → HAnnotRes md
  | 0, _, _, _, _, _, _, _, _, _, _ => .err
  | fuel + 1, ctx, preAnnotated, d, k, orig, canReuse, t, fvsRev, stk, cache =>
    let tailHit : Bool :=
      !preAnnotated && !hIsSmallMeta t.metaW && Nat.beq (HExpr.bvarBound t) 0 && cache.annotC.contains t
    if tailHit then
      annotateLamsLeafCached fuel ctx preAnnotated d k orig canReuse t fvsRev stk cache
    else
      match t with
      | .lam _ _ ty body mb =>
        let ⟨tyOpen, c0⟩ := cache.instListClosedC ty fvsRev 0
        match annotateGoCached fuel ctx preAnnotated (d + k) tyOpen c0 with
        | .err => .err
        | .ok ty' chTy c1 =>
          let ⟨fv, c2⟩ := c1.internFVarC (d + k) ty'
          annotateLamsCached fuel ctx preAnnotated d (k + 1) orig (canReuse && !chTy) body
            (fv :: fvsRev) (⟨ty', mb⟩ :: stk) c2
      | _ => annotateLamsLeafCached fuel ctx preAnnotated d k orig canReuse t fvsRev stk cache
termination_by structural fuel => fuel

def annotateStepCached {md : Mode} :
    Nat → FinalHEnv md → Bool → Nat → HExpr md → CheckCache md → HAnnotRes md
  | 0, _, _, _, _, _ => .err
  | fuel + 1, ctx, preAnnotated, depth, e, cache =>
    match e with
    | .app _ _ f a =>
      match annotateGoCached fuel ctx preAnnotated depth f cache with
      | .err => .err
      | .ok f' chF c1 =>
        match annotateGoCached fuel ctx preAnnotated depth a c1 with
        | .err => .err
        | .ok a' chA c2 =>
          if !chF && !chA then .ok e false c2
          else
            let ⟨res, c3⟩ := c2.internAppC f' a'
            .ok res true c3
    | .forallE _ _ ty body mb =>
      if Nat.beq (HExpr.bvarBound e) 0 then
        match annotateGoCached fuel ctx preAnnotated depth ty cache with
        | .err => .err
        | .ok ty' chTy c1 =>
          let canReuse := Nat.ble (HExpr.fvarBound e) depth && !chTy
          let ⟨fv, c2⟩ := c1.internFVarC depth ty'
          annotatePisCached fuel ctx preAnnotated depth 1 e canReuse body
            [fv] [⟨ty', mb⟩] c2
      else
        match annotateGoCached fuel ctx preAnnotated depth ty cache with
        | .err => .err
        | .ok ty' _ c1 =>
          let ⟨fv, c10⟩ := c1.internFVarC depth ty'
          let ⟨bOpen, c1a⟩ := c10.inst1C body fv 0
          match annotateGoCached fuel ctx preAnnotated (depth + 1) bOpen c1a with
          | .err => .err
          | .ok body' _ c2 =>
            let pwStep : AnnotPWRes md :=
              if preAnnotated || pwWritten mb.pw then .ok mb.pw c2
              else
                match hTypeSortPW ctx body' with
                | some pw => .ok pw c2
                | none =>
                  match inferIOCached fuel ctx (depth + 1) body' c2 with
                  | .err => .err
                  | .ok sb c3 =>
                    match whnfCached fuel ctx (depth + 1) sb c3 with
                    | .err => .err
                    | .ok wb c4 =>
                      match hExprAsSort? wb with
                      | none => .err
                      | some v => .ok (Level.zeronessOf v) c4
            match pwStep with
            | .err => .err
            | .ok pw c3 =>
              let ⟨bAbs, c4⟩ := c3.abstract1C body' depth 0
              let ⟨res, c5⟩ := c4.internForallEC ty' bAbs { mb with pw }
              .ok res true c5
    | .lam _ _ ty body mb =>
      if Nat.beq (HExpr.bvarBound e) 0 then
        match annotateGoCached fuel ctx preAnnotated depth ty cache with
        | .err => .err
        | .ok ty' chTy c1 =>
          let canReuse := Nat.ble (HExpr.fvarBound e) depth && !chTy
          let ⟨fv, c2⟩ := c1.internFVarC depth ty'
          annotateLamsCached fuel ctx preAnnotated depth 1 e canReuse body
            [fv] [⟨ty', mb⟩] c2
      else
        match annotateGoCached fuel ctx preAnnotated depth ty cache with
        | .err => .err
        | .ok ty' _ c1 =>
          let ⟨fv, c10⟩ := c1.internFVarC depth ty'
          let ⟨bOpen, c1a⟩ := c10.inst1C body fv 0
          match annotateGoCached fuel ctx preAnnotated (depth + 1) bOpen c1a with
          | .err => .err
          | .ok body' _ c2 =>
            let pwStep : AnnotPWRes md :=
              if preAnnotated || pwWritten mb.pw then .ok mb.pw c2
              else
                match hProofPW ctx body' with
                | some pw => .ok pw c2
                | none =>
                  match inferIOCached fuel ctx (depth + 1) body' c2 with
                  | .err => .err
                  | .ok bt c3 =>
                    match hTypeSortPW ctx bt with
                    | some pw => .ok pw c3
                    | none =>
                      match inferIOCached fuel ctx (depth + 1) bt c3 with
                      | .err => .err
                      | .ok btt c4 =>
                        match whnfCached fuel ctx (depth + 1) btt c4 with
                        | .err => .err
                        | .ok wb c5 =>
                          match hExprAsSort? wb with
                          | none => .err
                          | some vb => .ok (Level.zeronessOf vb) c5
            match pwStep with
            | .err => .err
            | .ok pw c3 =>
              let ⟨bAbs, c4⟩ := c3.abstract1C body' depth 0
              let ⟨res, c5⟩ := c4.internLamC ty' bAbs { mb with pw }
              .ok res true c5
    | .letE _ _ ty v b _ =>
      match annotateGoCached fuel ctx preAnnotated depth ty cache with
      | .err => .err
      | .ok ty' _ c1 =>
        match inferCached fuel ctx depth ty' c1 with
        | .err => .err
        | .ok sty c2 =>
          match whnfCached fuel ctx depth sty c2 with
          | .err => .err
          | .ok w c3 =>
            match hExprAsSort? w with
            | none => .err
            | some _ =>
              match annotateGoCached fuel ctx preAnnotated depth v c3 with
              | .err => .err
              | .ok v' _ c4 =>
                match inferCached fuel ctx depth v' c4 with
                | .err => .err
                | .ok tv c5 =>
                  match defeqCached fuel ctx depth true tv ty' c5 with
                  | .err => .err
                  | .ok false _ => .err
                  | .ok true c6 =>
                    let ⟨bSub, c7⟩ := c6.inst1C b v' 0
                    match annotateGoCached fuel ctx preAnnotated depth bSub c7 with
                    | .err => .err
                    | .ok out _ c8 => .ok out true c8
    | .proj _ _ sn i pe =>
      match annotateGoCached fuel ctx preAnnotated depth pe cache with
      | .err => .err
      | .ok pe' chP c1 =>
        match inferIOCached fuel ctx depth pe' c1 with
        | .err => .err
        | .ok tpe c2 =>
          match whnfCached fuel ctx depth tpe c2 with
          | .err => .err
          | .ok te c3 =>
            let sp := hCollectAppSpineAcc te []
            match hExprAsConst? sp.fn with
            | none => .err
            | some hd =>
              match ctx.findProj? hd.name i with
              | some entry =>
                if keyEqArr hd.name sn && Nat.beq sp.args.length entry.numParams then
                  if !chP then .ok e false c3
                  else
                    let ⟨res, c4⟩ := c3.internProjC hd.name i pe'
                    .ok res true c4
                else .err
              | none => .err
    | _ => annotateGoCached fuel ctx preAnnotated depth e cache
termination_by structural fuel => fuel
end

/-- Public wrapper returning `CacheRes md` from pointer-preserving `annotateGoCached`. -/
@[inline] def annotateCached {md : Mode} (fuel : Nat) (ctx : FinalHEnv md) (preAnnotated : Bool)
    (depth : Nat) (e : HExpr md) (cache : CheckCache md) : CacheRes md :=
  match annotateGoCached fuel ctx preAnnotated depth e cache with
  | .err => .err
  | .ok val _ c1 => .ok val c1

@[inline] def ensureSortCached {md : Mode} (fuel : Nat) (ctx : FinalHEnv md) (depth : Nat)
    (e : HExpr md) (cache : CheckCache md) : CacheLvlRes md :=
  match whnfCached fuel ctx depth e cache with
  | .err => .err
  | .ok w c1 =>
    match hExprAsSort? w with
    | some u => .ok u c1
    | none => .err

@[inline] def isDefEqCached {md : Mode} (fuel : Nat) (ctx : FinalHEnv md) (depth : Nat)
    (a b : HExpr md) (cache : CheckCache md) : CacheBoolRes md :=
  defeqCached fuel ctx depth true a b cache

/-! ## Declaration-boundary visibility & slot guards over `FinalHEnv` -/

/-- Fast `hConstsResolveAt` with precomputed `natOk`/`strOk` and zero-alloc `ctx.hasAt`. -/
def hConstsResolveAtFlags {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (natOk strOk : Bool)
    (e : HExpr md) : Bool :=
  match e with
  | .bvar _ _ _ | .sort _ _ _ => true
  | .lit _ _ (.natVal _) => natOk
  | .lit _ _ (.strVal _) => strOk
  | .const _ _ n _ => ctx.hasAt limit n
  | .fvar _ _ _ ty => hConstsResolveAtFlags ctx limit natOk strOk ty
  | .app _ _ f a => hConstsResolveAtFlags ctx limit natOk strOk f && hConstsResolveAtFlags ctx limit natOk strOk a
  | .lam _ _ ty b _ => hConstsResolveAtFlags ctx limit natOk strOk ty && hConstsResolveAtFlags ctx limit natOk strOk b
  | .forallE _ _ ty b _ => hConstsResolveAtFlags ctx limit natOk strOk ty && hConstsResolveAtFlags ctx limit natOk strOk b
  | .letE _ _ ty v b _ =>
    hConstsResolveAtFlags ctx limit natOk strOk ty &&
      hConstsResolveAtFlags ctx limit natOk strOk v &&
      hConstsResolveAtFlags ctx limit natOk strOk b
  | .proj _ _ sn _ sub => ctx.hasAt limit sn && hConstsResolveAtFlags ctx limit natOk strOk sub

/-- Check that all constants referenced in `e` resolve in `ctx` at or below `limit`. -/
def hConstsResolveAt {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (e : HExpr md) : Bool :=
  hConstsResolveAtFlags ctx limit (ctx.natLitSupportedAt limit) (ctx.strLitSupportedAt limit) e

structure HResolveRes (md : Mode) where
  ok   : Bool
  memo : SubstMemo md

structure HResolveCacheRes (md : Mode) where
  ok    : Bool
  cache : CheckCache md

/-- DAG-memoized `hConstsResolveAt` reusing `SubstMemo` (precomputed `natOk`/`strOk`, zero-alloc
`ctx.hasAt`, `hIsSmallMeta` `< 64` cutoff). -/
def hConstsResolveAtMemoGo {md : Mode} (ctx : FinalHEnv md) (limit tag : Nat)
    (natOk strOk : Bool) (e : HExpr md) (sm : SubstMemo md) : HResolveRes md :=
  if hIsSmallMeta e.metaW then ⟨hConstsResolveAtFlags ctx limit natOk strOk e, sm⟩
  else
    match e with
    | .bvar _ _ _ | .sort _ _ _ => ⟨true, sm⟩
    | .lit _ _ (.natVal _) => ⟨natOk, sm⟩
    | .lit _ _ (.strVal _) => ⟨strOk, sm⟩
    | .const _ _ n _ => ⟨ctx.hasAt limit n, sm⟩
    | .fvar _ _ _ ty =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hConstsResolveAtMemoGo ctx limit tag natOk strOk ty sm with
        | ⟨true, sm1⟩ => ⟨true, sm1.set e tag e⟩
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
    | .app _ _ f a =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hConstsResolveAtMemoGo ctx limit tag natOk strOk f sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match hConstsResolveAtMemoGo ctx limit tag natOk strOk a sm1 with
          | ⟨true, sm2⟩ => ⟨true, sm2.set e tag e⟩
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
    | .lam _ _ ty b _ =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hConstsResolveAtMemoGo ctx limit tag natOk strOk ty sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match hConstsResolveAtMemoGo ctx limit tag natOk strOk b sm1 with
          | ⟨true, sm2⟩ => ⟨true, sm2.set e tag e⟩
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
    | .forallE _ _ ty b _ =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hConstsResolveAtMemoGo ctx limit tag natOk strOk ty sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match hConstsResolveAtMemoGo ctx limit tag natOk strOk b sm1 with
          | ⟨true, sm2⟩ => ⟨true, sm2.set e tag e⟩
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
    | .letE _ _ ty v b _ =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hConstsResolveAtMemoGo ctx limit tag natOk strOk ty sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match hConstsResolveAtMemoGo ctx limit tag natOk strOk v sm1 with
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
          | ⟨true, sm2⟩ =>
            match hConstsResolveAtMemoGo ctx limit tag natOk strOk b sm2 with
            | ⟨true, sm3⟩ => ⟨true, sm3.set e tag e⟩
            | ⟨false, sm3⟩ => ⟨false, sm3⟩
    | .proj _ _ sn _ sub =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        if !ctx.hasAt limit sn then ⟨false, sm⟩
        else
          match hConstsResolveAtMemoGo ctx limit tag natOk strOk sub sm with
          | ⟨true, sm1⟩ => ⟨true, sm1.set e tag e⟩
          | ⟨false, sm1⟩ => ⟨false, sm1⟩

@[inline] def hConstsResolveAtC {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (e : HExpr md)
    (c : CheckCache md) : HResolveCacheRes md :=
  let natOk := ctx.hasNat
  let strOk := ctx.hasStr
  if hIsSmallMeta e.metaW then ⟨hConstsResolveAtFlags ctx limit natOk strOk e, c⟩
  else
    match c with
    | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
      match hConstsResolveAtMemoGo ctx limit 0 natOk strOk e sm.bump with
      | ⟨ok, sm'⟩ => ⟨ok, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic⟩⟩

def hAllExprsResolveAt {md : Mode} (ctx : FinalHEnv md) (limit : Nat) : List (HExpr md) → Bool
  | [] => true
  | e :: rest => hConstsResolveAt ctx limit e && hAllExprsResolveAt ctx limit rest

def hAllNatOpEqsResolveAt {md : Mode} (ctx : FinalHEnv md) (limit : Nat) :
    List (HExpr md × HExpr md) → Bool
  | [] => true
  | eq :: rest =>
    hConstsResolveAt ctx limit eq.1 && hConstsResolveAt ctx limit eq.2 &&
      hAllNatOpEqsResolveAt ctx limit rest

/-- Verify that `ci` sits at slot `limit + 1` in immortal `ctx` and matches structurally. -/
def hSlotAdvance? {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (ci : ConstantInfo md) :
    Option Nat :=
  match ctx.findSlot? ci.name with
  | none => none
  | some p =>
    if Nat.beq p.1.toNat (limit + 1) && constantInfoEqFO p.2.toConstInfo ci then
      some (limit + 1)
    else none

def hSlotAdvanceRev? {md : Mode} (ctx : FinalHEnv md) (limit : Nat) :
    List (ConstantInfo md) → Option Nat
  | [] => some limit
  | ci :: rest =>
    match hSlotAdvanceRev? ctx limit rest with
    | some limit' => hSlotAdvance? ctx limit' ci
    | none => none

def hAddedNoBackAuxOne {md : Mode} (ctx : FinalHEnv md) (limit : Nat)
    (ci : ConstantInfo md) : Bool :=
  match ci with
  | .projInfo tbl => (ctx.indexedFind? limit tbl.structName).isNone
  | _ => !keyIsProjFnShapeFO ci.name

def hAddedNoBackAux {md : Mode} (ctx : FinalHEnv md) (limit : Nat) :
    List (ConstantInfo md) → Bool
  | [] => true
  | ci :: rest => hAddedNoBackAuxOne ctx limit ci && hAddedNoBackAux ctx limit rest

def hAllRecRulesCtorsResolve {md : Mode} (ctx : FinalHEnv md) (limit : Nat) :
    List (RecRule md) → Bool
  | [] => true
  | rl :: rest => (ctx.indexedFind? limit rl.ctor).isSome && hAllRecRulesCtorsResolve ctx limit rest

def hAddedRecCtorsOk {md : Mode} (ctx : FinalHEnv md) (limit : Nat) :
    List (ConstantInfo md) → Bool
  | [] => true
  | ci :: rest =>
    let ok := match ci with
      | .recInfo _ _ _ rules => hAllRecRulesCtorsResolve ctx limit rules
      | _ => true
    ok && hAddedRecCtorsOk ctx limit rest

def hIndShapeHas {md : Mode} (ctx : FinalHEnv md) (limit : Nat)
    (formers : List (Key md)) (k : Key md) : Bool :=
  (ctx.indexedFind? limit k).isSome || keyListContainsFO formers k

def hConstsResolveShape {md : Mode} (ctx : FinalHEnv md) (limit : Nat)
    (formers : List (Key md)) : Expr md → Bool
  | .bvar _ => true
  | .sort _ => true
  | .lit l =>
    match l with
    | .natVal _ =>
      hIndShapeHas ctx limit formers natName &&
      hIndShapeHas ctx limit formers natZeroName &&
      hIndShapeHas ctx limit formers natSuccName
    | .strVal _ =>
      hIndShapeHas ctx limit formers natName &&
      hIndShapeHas ctx limit formers natZeroName &&
      hIndShapeHas ctx limit formers natSuccName &&
      hIndShapeHas ctx limit formers stringName &&
      hIndShapeHas ctx limit formers stringOfListName &&
      hIndShapeHas ctx limit formers listName &&
      hIndShapeHas ctx limit formers listNilName &&
      hIndShapeHas ctx limit formers listConsName &&
      hIndShapeHas ctx limit formers charName &&
      hIndShapeHas ctx limit formers charOfNatName
  | .const n _ => hIndShapeHas ctx limit formers n
  | .fvar _ ty => hConstsResolveShape ctx limit formers ty
  | .app f a =>
    hConstsResolveShape ctx limit formers f &&
    hConstsResolveShape ctx limit formers a
  | .lam ty body _ =>
    hConstsResolveShape ctx limit formers ty &&
    hConstsResolveShape ctx limit formers body
  | .forallE ty body _ =>
    hConstsResolveShape ctx limit formers ty &&
    hConstsResolveShape ctx limit formers body
  | .letE ty val body _ =>
    hConstsResolveShape ctx limit formers ty &&
    hConstsResolveShape ctx limit formers val &&
    hConstsResolveShape ctx limit formers body
  | .proj s _ e =>
    hIndShapeHas ctx limit formers s &&
    hConstsResolveShape ctx limit formers e

def hIndShapeBlockResolve {md : Mode} (ctx : FinalHEnv md) (limit : Nat)
    (formers : List (Key md)) : List (ConstantInfo md) → Bool
  | [] => true
  | ci :: rest =>
    match ci with
    | .indInfo cv _ =>
      hConstsResolveShape ctx limit formers cv.type &&
      hIndShapeBlockResolve ctx limit formers rest
    | .ctorInfo cv _ _ =>
      hConstsResolveShape ctx limit formers cv.type &&
      hIndShapeBlockResolve ctx limit formers rest
    | .axiomInfo _ => hIndShapeBlockResolve ctx limit formers rest
    | .defnInfo _ _ _ => hIndShapeBlockResolve ctx limit formers rest
    | .thmInfo _ _ => hIndShapeBlockResolve ctx limit formers rest
    | .recInfo _ _ _ _ => hIndShapeBlockResolve ctx limit formers rest
    | .projInfo _ => hIndShapeBlockResolve ctx limit formers rest

def hIndShapeCtorsFresh {md : Mode} (ctx : FinalHEnv md) (limit : Nat)
    (formers : List (Key md)) : List (Key md) → Bool
  | [] => true
  | c :: rest =>
    (ctx.indexedFind? limit c).isNone && !keyListContainsFO formers c &&
    hIndShapeCtorsFresh ctx limit formers rest

def hIndShapeOk {md : Mode} (ctx : FinalHEnv md) (limit : Nat)
    (block : List (ConstantInfo md)) : Bool :=
  let formers := indFormerNamesFO block
  let ctors := indCtorNamesFO block
  hIndShapeBlockResolve ctx limit formers block &&
  hIndShapeCtorsFresh ctx limit formers ctors &&
  keysNodupFO ctors

def hOptIsEqA {md : Mode} : Option (HConstInfo md) → Bool
  | some ci => optIsEqAFO (some ci.toConstInfo)
  | none => false

def hStdAxiomOk {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (cvA : ConstantVal md) : Bool :=
  if keyEqArr cvA.name propextName then
    hOptIsEqA (ctx.indexedFind? limit eqName) &&
    (match ctx.indexedFind? limit iffName with
     | none => false
     | some ci =>
       match ci with
       | .indInfo cvI _ => constantValMatchesPinFO cvI.toConstantVal iffA.toConstantVal
       | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
       | .ctorInfo _ _ _ _ _ => false | .recInfo _ _ _ _ _ => false | .projInfo _ => false) &&
    (match ctx.indexedFind? limit iffIntroName with
     | none => false
     | some ci =>
       match ci with
       | .ctorInfo cvIi nP nF _ _ =>
         Nat.beq nP 2 && Nat.beq nF 2 &&
           constantValMatchesPinFO cvIi.toConstantVal iffIntroA.toConstantVal
       | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
       | .indInfo _ _ => false | .recInfo _ _ _ _ _ => false | .projInfo _ => false) &&
    (match ctx.indexedFind? limit iffRecName with
     | none => false
     | some ci =>
       match ci with
       | .recInfo cvIr mI rP _ _ =>
         Nat.beq mI 4 && Nat.beq rP 4 &&
           constantValMatchesPinFO cvIr.toConstantVal iffRecA.toConstantVal
       | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
       | .indInfo _ _ => false | .ctorInfo _ _ _ _ _ => false | .projInfo _ => false) &&
    constantValMatchesPinFO cvA propextA
  else if keyEqArr cvA.name choiceName then
    (match ctx.indexedFind? limit nonemptyName with
     | none => false
     | some ci =>
       match ci with
       | .indInfo cvN _ => constantValMatchesPinFO cvN.toConstantVal nonemptyA.toConstantVal
       | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
       | .ctorInfo _ _ _ _ _ => false | .recInfo _ _ _ _ _ => false | .projInfo _ => false) &&
    (match ctx.indexedFind? limit nonemptyIntroName with
     | none => false
     | some ci =>
       match ci with
       | .ctorInfo cvNi nP nF _ _ =>
         Nat.beq nP 1 && Nat.beq nF 1 &&
           constantValMatchesPinFO cvNi.toConstantVal nonemptyIntroA.toConstantVal
       | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
       | .indInfo _ _ => false | .recInfo _ _ _ _ _ => false | .projInfo _ => false) &&
    (match ctx.indexedFind? limit nonemptyRecName with
     | none => false
     | some ci =>
       match ci with
       | .recInfo cvNr mI rP _ _ =>
         Nat.beq mI 3 && Nat.beq rP 3 &&
           constantValMatchesPinFO cvNr.toConstantVal nonemptyRecA.toConstantVal
       | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
       | .indInfo _ _ => false | .ctorInfo _ _ _ _ _ => false | .projInfo _ => false) &&
    constantValMatchesPinFO cvA choiceA
  else false

def hIsConstNil {md : Mode} (k : Key md) : HExpr md → Bool
  | .const _ _ n [] => keyEqArr n k
  | _ => false

def hIsSortOne {md : Mode} : HExpr md → Bool
  | .sort _ _ (.succ .zero) => true
  | _ => false

def hNatOpCod {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (c : Key md) (e : HExpr md) : Bool :=
  if keyEqArr c natBeqName || keyEqArr c natBleName then
    hIsConstNil boolName e &&
    (match ctx.indexedFind? limit boolName with
     | some ci => ci.toConstantVal.levelParams.isEmpty && hIsSortOne ci.toConstantVal.type
     | none => false)
  else hIsConstNil natName e

def hNatOpTyPinned {md : Mode} (ctx : FinalHEnv md) (limit : Nat)
    (c : Key md) (ty : HExpr md) : Bool :=
  if keyEqArr c natPredName then
    match ty with
    | .forallE _ _ dom body _ =>
      hIsConstNil natName dom && hNatOpCod ctx limit c body
    | _ => false
  else
    match ty with
    | .forallE _ _ dom inner _ =>
      hIsConstNil natName dom &&
      match inner with
      | .forallE _ _ dom2 body _ =>
        hIsConstNil natName dom2 && hNatOpCod ctx limit c body
      | _ => false
    | _ => false

def hNatOpStoredOk {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (n : Key md) : Bool :=
  match ctx.indexedFind? limit n with
  | none => false
  | some ci =>
    match ci with
    | .defnInfo cv _ _ => cv.levelParams.isEmpty && hNatOpTyPinned ctx limit n cv.type
    | .axiomInfo _ => false | .thmInfo _ _ => false | .indInfo _ _ => false
    | .ctorInfo _ _ _ _ _ => false | .recInfo _ _ _ _ _ => false | .projInfo _ => false

def hAllNatOpDefsEmpty {md : Mode} (ctx : FinalHEnv md) (limit : Nat) : List (Key md) → Bool
  | [] => true
  | n :: rest =>
    (match ctx.indexedFind? limit n with
     | none => false
     | some ci =>
       match ci with
       | .defnInfo cv _ _ => cv.levelParams.isEmpty
       | .axiomInfo _ => false | .thmInfo _ _ => false | .indInfo _ _ => false
       | .ctorInfo _ _ _ _ _ => false | .recInfo _ _ _ _ _ => false | .projInfo _ => false) &&
    hAllNatOpDefsEmpty ctx limit rest

def hAllNatOpStoredOk {md : Mode} (ctx : FinalHEnv md) (limit : Nat) : List (Key md) → Bool
  | [] => true
  | n :: rest => hNatOpStoredOk ctx limit n && hAllNatOpStoredOk ctx limit rest

def hNatOpGuard {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (c : Key md) : Bool :=
  ctx.natLitSupportedAt limit &&
  hAllNatOpDefsEmpty ctx limit (natOpDepsFO c) &&
  (if keyEqArr c natBeqName || keyEqArr c natBleName || keyListContainsFO natDivModNames c then
    (match ctx.indexedFind? limit boolTrueName with
     | some ci => ci.toConstantVal.levelParams.isEmpty
     | none => false) &&
    (match ctx.indexedFind? limit boolFalseName with
     | some ci => ci.toConstantVal.levelParams.isEmpty
     | none => false)
   else true)

def hDivModEnvGuard {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (c : Key md) : Bool :=
  hNatOpGuard ctx limit c && hAllNatOpStoredOk ctx limit (natOpDepsFO c) &&
  hOptIsEqA (ctx.indexedFind? limit eqName) &&
  (match ctx.indexedFind? limit boolTrueName with
   | some ci => hIsConstNil boolName ci.toConstantVal.type
   | none => false) &&
  (match ctx.indexedFind? limit boolFalseName with
   | some ci => hIsConstNil boolName ci.toConstantVal.type
   | none => false)

/-! ## Host-side O(DAG) `Expr → HExpr` lifter (pure flat `Array`, zero `Std.HashMap`) -/

/-- 4-way set-associative `Expr → HExpr` lifter memo (used at declaration boundaries when
checking `Expr`-typed `Declaration md` streams in `leanc`; zero `Std.HashMap`,
sound unconditionally by `BEq` lawfulness). -/
structure LiftCache (md : Mode) where
  hashes : Array UInt32
  keys   : Array (Expr md)
  vals   : Array (HExpr md)
  mask   : UInt32
  clock  : UInt32

namespace LiftCache

def cfMkFillExprLoop {md : Mode} (v : Expr md) : Nat → Array (Expr md) → Array (Expr md)
  | 0, acc => acc
  | n + 1, acc => cfMkFillExprLoop v n (acc.push v)

def empty {md : Mode} (pow2Cap : Nat := 65536) : LiftCache md :=
  let cap := if Nat.blt pow2Cap 16 then 16 else pow2Cap
  { hashes := cfMkFillU32 cap (0 : UInt32)
    keys   := cfMkFillExprLoop (.bvar 0) cap (Array.emptyWithCapacity cap)
    vals   := cfMkFillHExpr cap
    mask   := UInt32.ofNat (cap - 1)
    clock  := (0 : UInt32) }

/-- O(1) shallow tag/param hash for `Level` (zero recursion; uses `mixHash` + full-limb `hHashNat`). -/
def levelShallowHash : Level → UInt64
  | .zero => (17 : UInt64)
  | .succ _ => (19 : UInt64)
  | .max _ _ => (23 : UInt64)
  | .imax _ _ => (29 : UInt64)
  | .param n => mixHash (31 : UInt64) (hHashNat n)

/-- Depth-0 O(1) structural hash for raw `Expr md` (never walks `.fvar` type annotations;
uses uncapped full-limb `hHashNat` for `.lit (.natVal n)` so `k * 2^64` literals never collide). -/
def exprShallowHash0 {md : Mode} : Expr md → UInt64
  | .bvar i => mixHash (3 : UInt64) (UInt64.ofNat i)
  | .fvar idx _ => mixHash (5 : UInt64) (UInt64.ofNat idx)
  | .sort u => mixHash (7 : UInt64) (levelShallowHash u)
  | .const n us =>
    let uh := match us with
      | [] => (13 : UInt64)
      | u :: _ => levelShallowHash u
    mixHash (11 : UInt64) (mixHash (hHashKey n) uh)
  | .lit (.natVal n) => mixHash (31 : UInt64) (hHashNat n)
  | .lit (.strVal s) => mixHash (33 : UInt64) (hHashString s)
  | .app _ _ => (17 : UInt64)
  | .lam _ _ _ => (19 : UInt64)
  | .forallE _ _ _ => (23 : UInt64)
  | .letE _ _ _ _ => (29 : UInt64)
  | .proj s i _ => mixHash (37 : UInt64) (mixHash (hHashKey s) (UInt64.ofNat i))

/-- Depth-1 O(1) structural hash for raw `Expr md`. -/
def exprShallowHash1 {md : Mode} : Expr md → UInt64
  | .app f a => mixHash (17 : UInt64) (mixHash (exprShallowHash0 f) (exprShallowHash0 a))
  | .lam ty b _ => mixHash (19 : UInt64) (mixHash (exprShallowHash0 ty) (exprShallowHash0 b))
  | .forallE ty b _ => mixHash (23 : UInt64) (mixHash (exprShallowHash0 ty) (exprShallowHash0 b))
  | .letE ty v b _ =>
    mixHash (29 : UInt64) (mixHash (exprShallowHash0 ty)
      (mixHash (exprShallowHash0 v) (exprShallowHash0 b)))
  | .proj s i sub =>
    mixHash (37 : UInt64) (mixHash (hHashKey s) (mixHash (UInt64.ofNat i) (exprShallowHash0 sub)))
  | e => exprShallowHash0 e

/-- Depth-2 O(1) structural hash for raw `Expr md` (never walks `.fvar` type annotations
or deep shared DAGs; `LiftCache` verifies exact equality via `exprEqFO` + `PtrEqReflect`). -/
def exprShallowHashW {md : Mode} : Expr md → UInt64
  | .app f a => mixHash (17 : UInt64) (mixHash (exprShallowHash1 f) (exprShallowHash1 a))
  | .lam ty b _ => mixHash (19 : UInt64) (mixHash (exprShallowHash1 ty) (exprShallowHash1 b))
  | .forallE ty b _ => mixHash (23 : UInt64) (mixHash (exprShallowHash1 ty) (exprShallowHash1 b))
  | .letE ty v b _ =>
    mixHash (29 : UInt64) (mixHash (exprShallowHash1 ty)
      (mixHash (exprShallowHash1 v) (exprShallowHash1 b)))
  | .proj s i sub =>
    mixHash (37 : UInt64) (mixHash (hHashKey s) (mixHash (UInt64.ofNat i) (exprShallowHash1 sub)))
  | e => exprShallowHash0 e

@[inline] def get? {md : Mode} (c : LiftCache md) (e : Expr md) : Option (HExpr md) :=
  let h := hNonZeroHash32 (exprShallowHashW e)
  let base := ((h &&& c.mask) &&& (0xfffffffc : UInt32)).toNat
  let i0 := base
  if c.hashes.getD i0 (0 : UInt32) == h && exprEqFO (c.keys.getD i0 (.bvar 0)) e then
    some (c.vals.getD i0 HExpr.dummy)
  else
    let i1 := base + 1
    if c.hashes.getD i1 (0 : UInt32) == h && exprEqFO (c.keys.getD i1 (.bvar 0)) e then
      some (c.vals.getD i1 HExpr.dummy)
    else
      let i2 := base + 2
      if c.hashes.getD i2 (0 : UInt32) == h && exprEqFO (c.keys.getD i2 (.bvar 0)) e then
        some (c.vals.getD i2 HExpr.dummy)
      else
        let i3 := base + 3
        if c.hashes.getD i3 (0 : UInt32) == h && exprEqFO (c.keys.getD i3 (.bvar 0)) e then
          some (c.vals.getD i3 HExpr.dummy)
        else none

@[inline] def set {md : Mode} (c : LiftCache md) (e : Expr md) (v : HExpr md) : LiftCache md :=
  let h := hNonZeroHash32 (exprShallowHashW e)
  match c with
  | ⟨hs, ks, vs, m, clk⟩ =>
    let base := ((h &&& m) &&& (0xfffffffc : UInt32)).toNat
    let i0 := base
    let h0 := hs.getD i0 (0 : UInt32)
    let idx :=
      if h0 == (0 : UInt32) || (h0 == h && exprEqFO (ks.getD i0 (.bvar 0)) e) then i0
      else
        let i1 := base + 1
        let h1 := hs.getD i1 (0 : UInt32)
        if h1 == (0 : UInt32) || (h1 == h && exprEqFO (ks.getD i1 (.bvar 0)) e) then i1
        else
          let i2 := base + 2
          let h2 := hs.getD i2 (0 : UInt32)
          if h2 == (0 : UInt32) || (h2 == h && exprEqFO (ks.getD i2 (.bvar 0)) e) then i2
          else
            let i3 := base + 3
            let h3 := hs.getD i3 (0 : UInt32)
            if h3 == (0 : UInt32) || (h3 == h && exprEqFO (ks.getD i3 (.bvar 0)) e) then i3
            else base + (clk &&& (3 : UInt32)).toNat
    ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), ks.setIfInBounds idx e, vs.setIfInBounds idx v, m, clk + (1 : UInt32)⟩

end LiftCache

/-- DAG-memoized `Expr → HExpr` lifting (structurally recursive on `e`, pointer-preserving `e@(...)`!). -/
def hOfExprMemo {md : Mode} : Expr md → LiftCache md → HExpr md × LiftCache md
  | .bvar i, lc => (HExpr.mkBVar i, lc)
  | .sort u, lc => (HExpr.mkSort u, lc)
  | .const n us, lc => (HExpr.mkConst n us, lc)
  | .lit l, lc => (HExpr.mkLit l, lc)
  | e@(.fvar idx ty), lc =>
    match lc.get? e with
    | some h => (h, lc)
    | none =>
      let (ht, lc1) := hOfExprMemo ty lc
      let res := HExpr.mkFVar idx ht
      (res, lc1.set e res)
  | e@(.app f a), lc =>
    match lc.get? e with
    | some h => (h, lc)
    | none =>
      let (hf, lc1) := hOfExprMemo f lc
      let (ha, lc2) := hOfExprMemo a lc1
      let res := HExpr.mkApp hf ha
      (res, lc2.set e res)
  | e@(.lam ty b bm), lc =>
    match lc.get? e with
    | some h => (h, lc)
    | none =>
      let (ht, lc1) := hOfExprMemo ty lc
      let (hb, lc2) := hOfExprMemo b lc1
      let res := HExpr.mkLam ht hb bm
      (res, lc2.set e res)
  | e@(.forallE ty b bm), lc =>
    match lc.get? e with
    | some h => (h, lc)
    | none =>
      let (ht, lc1) := hOfExprMemo ty lc
      let (hb, lc2) := hOfExprMemo b lc1
      let res := HExpr.mkForallE ht hb bm
      (res, lc2.set e res)
  | e@(.letE ty v b lm), lc =>
    match lc.get? e with
    | some h => (h, lc)
    | none =>
      let (ht, lc1) := hOfExprMemo ty lc
      let (hv, lc2) := hOfExprMemo v lc1
      let (hb, lc3) := hOfExprMemo b lc2
      let res := HExpr.mkLetE ht hv hb lm
      (res, lc3.set e res)
  | e@(.proj s i sub), lc =>
    match lc.get? e with
    | some h => (h, lc)
    | none =>
      let (hs, lc1) := hOfExprMemo sub lc
      let res := HExpr.mkProj s i hs
      (res, lc1.set e res)

/-- Hash-consing DAG-memoized `Expr → HExpr` lifting unifying duplicate input sub-DAGs
directly into `CheckCache.internC` (zero duplicate pointers across input + checked terms!). -/
def hOfExprMemoIC {md : Mode} :
    Expr md → LiftCache md → InternCache md → HExpr md × LiftCache md × InternCache md
  | .bvar i, lc, ic => (HExpr.mkBVar i, lc, ic)
  | .sort u, lc, ic => (HExpr.mkSort u, lc, ic)
  | .const n us, lc, ic => (HExpr.mkConst n us, lc, ic)
  | .lit l, lc, ic => (HExpr.mkLit l, lc, ic)
  | e@(.fvar idx ty), lc, ic =>
    match lc.get? e with
    | some h => (h, lc, ic)
    | none =>
      let (ht, lc1, ic1) := hOfExprMemoIC ty lc ic
      match ic1.internFVar idx ht with
      | ⟨res, ic2⟩ => (res, lc1.set e res, ic2)
  | e@(.app f a), lc, ic =>
    match lc.get? e with
    | some h => (h, lc, ic)
    | none =>
      let (hf, lc1, ic1) := hOfExprMemoIC f lc ic
      let (ha, lc2, ic2) := hOfExprMemoIC a lc1 ic1
      match ic2.internApp hf ha with
      | ⟨res, ic3⟩ => (res, lc2.set e res, ic3)
  | e@(.lam ty b bm), lc, ic =>
    match lc.get? e with
    | some h => (h, lc, ic)
    | none =>
      let (ht, lc1, ic1) := hOfExprMemoIC ty lc ic
      let (hb, lc2, ic2) := hOfExprMemoIC b lc1 ic1
      match ic2.internLam ht hb bm with
      | ⟨res, ic3⟩ => (res, lc2.set e res, ic3)
  | e@(.forallE ty b bm), lc, ic =>
    match lc.get? e with
    | some h => (h, lc, ic)
    | none =>
      let (ht, lc1, ic1) := hOfExprMemoIC ty lc ic
      let (hb, lc2, ic2) := hOfExprMemoIC b lc1 ic1
      match ic2.internForallE ht hb bm with
      | ⟨res, ic3⟩ => (res, lc2.set e res, ic3)
  | e@(.letE ty v b lm), lc, ic =>
    match lc.get? e with
    | some h => (h, lc, ic)
    | none =>
      let (ht, lc1, ic1) := hOfExprMemoIC ty lc ic
      let (hv, lc2, ic2) := hOfExprMemoIC v lc1 ic1
      let (hb, lc3, ic3) := hOfExprMemoIC b lc2 ic2
      match ic3.internLetE ht hv hb lm with
      | ⟨res, ic4⟩ => (res, lc3.set e res, ic4)
  | e@(.proj s i sub), lc, ic =>
    match lc.get? e with
    | some h => (h, lc, ic)
    | none =>
      let (hs, lc1, ic1) := hOfExprMemoIC sub lc ic
      match ic1.internProj s i hs with
      | ⟨res, ic2⟩ => (res, lc1.set e res, ic2)

/-- Linear-RC `CheckCache`-threaded hash-consing `Expr → HExpr` lifting. -/
@[inline] def hLiftExprIC {md : Mode} (e : Expr md) (lc : LiftCache md) (c : CheckCache md) :
    HExpr md × LiftCache md × CheckCache md :=
  match c with
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
    let (h, lc1, ic1) := hOfExprMemoIC e lc ic
    (h, lc1, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic1⟩)

/-- 4-way set-associative `HExpr → Expr` unlifter memo (O(DAG) `toExpr` on shared DAGs,
zero `Std.HashMap`, sound unconditionally by `hexprEqFO_sound`). -/
structure UnliftCache (md : Mode) where
  hashes : Array UInt32
  keys   : Array (HExpr md)
  vals   : Array (Expr md)
  mask   : UInt32
  clock  : UInt32

namespace UnliftCache

def empty {md : Mode} (pow2Cap : Nat := 65536) : UnliftCache md :=
  let cap := if Nat.blt pow2Cap 16 then 16 else pow2Cap
  { hashes := cfMkFillU32 cap (0 : UInt32)
    keys   := cfMkFillHExpr cap
    vals   := LiftCache.cfMkFillExprLoop (.bvar 0) cap (Array.emptyWithCapacity cap)
    mask   := UInt32.ofNat (cap - 1)
    clock  := (0 : UInt32) }

/-- Slow path for ways 1..3 of 4-way `UnliftCache.get?` (stops early on the first empty `0` slot
since `UnliftCache.setWithHash` fills ways 0→3 in order and never clears slots). -/
@[noinline] def getSlow? {md : Mode} (c : UnliftCache md) (h : UInt32) (base : Nat)
    (e : HExpr md) : Option (Expr md) :=
  let i1 := base + 1
  let h1 := c.hashes.getD i1 (0 : UInt32)
  if h1 == (0 : UInt32) then none
  else if h1 == h && hexprEqFO (c.keys.getD i1 HExpr.dummy) e then
    some (c.vals.getD i1 (.bvar 0))
  else
    let i2 := base + 2
    let h2 := c.hashes.getD i2 (0 : UInt32)
    if h2 == (0 : UInt32) then none
    else if h2 == h && hexprEqFO (c.keys.getD i2 HExpr.dummy) e then
      some (c.vals.getD i2 (.bvar 0))
    else
      let i3 := base + 3
      let h3 := c.hashes.getD i3 (0 : UInt32)
      if h3 == h && hexprEqFO (c.keys.getD i3 HExpr.dummy) e then
        some (c.vals.getD i3 (.bvar 0))
      else none

/-- Inline probe-0 fast path using an already-extracted `HExpr` hash word (zero `e.hash` switch,
immediate `none` on empty way 0, `@[noinline]` slow path for ways 1..3). -/
@[inline] def getWithHash? {md : Mode} (c : UnliftCache md) (eh : UInt64)
    (e : HExpr md) : Option (Expr md) :=
  let h := hNonZeroHash32 (eh ||| (0 : UInt64))
  let base := ((h &&& c.mask) &&& (0xfffffffc : UInt32)).toNat
  let h0 := c.hashes.getD base (0 : UInt32)
  if h0 == (0 : UInt32) then none
  else if h0 == h && hexprEqFO (c.keys.getD base HExpr.dummy) e then
    some (c.vals.getD base (.bvar 0))
  else c.getSlow? h base e

@[inline] def get? {md : Mode} (c : UnliftCache md) (e : HExpr md) : Option (Expr md) :=
  c.getWithHash? e.hash e

/-- Linear-RC 4-way insert using an already-extracted `HExpr` hash word (zero `e.hash` switch,
zero `ks.getD` / `hexprEqFO` reads — `hToExprMemo` only inserts after a `getWithHash?` miss). -/
@[noinline] def setWithHash {md : Mode} (c : UnliftCache md) (eh : UInt64)
    (e : HExpr md) (v : Expr md) : UnliftCache md :=
  let h := hNonZeroHash32 (eh ||| (0 : UInt64))
  match c with
  | ⟨hs, ks, vs, m, clk⟩ =>
    let base := ((h &&& m) &&& (0xfffffffc : UInt32)).toNat
    let idx :=
      if hs.getD base (0 : UInt32) == (0 : UInt32) then base
      else if hs.getD (base + 1) (0 : UInt32) == (0 : UInt32) then base + 1
      else if hs.getD (base + 2) (0 : UInt32) == (0 : UInt32) then base + 2
      else if hs.getD (base + 3) (0 : UInt32) == (0 : UInt32) then base + 3
      else base + (clk &&& (3 : UInt32)).toNat
    ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), ks.setIfInBounds idx e,
     vs.setIfInBounds idx v, m, clk + (1 : UInt32)⟩

@[inline] def set {md : Mode} (c : UnliftCache md) (e : HExpr md) (v : Expr md) : UnliftCache md :=
  c.setWithHash e.hash e v

end UnliftCache

/-- DAG-memoized `HExpr → Expr` unlifting (structurally recursive on `e`; bypasses `UnliftCache`
via `HExpr.toExpr` on small subtrees `< 64` nodes to avoid cache probes, inserts, and thrashing). -/
def hToExprMemo {md : Mode} : HExpr md → UnliftCache md → Expr md × UnliftCache md
  | .bvar _ _ i, uc => (.bvar i, uc)
  | .sort _ _ u, uc => (.sort u, uc)
  | .const _ _ n us, uc => (.const n us, uc)
  | .lit _ _ l, uc => (.lit l, uc)
  | e@(.fvar hh m idx ty), uc =>
    if hIsSmallMeta m then (.fvar idx ty.toExpr, uc)
    else
      match uc.getWithHash? hh e with
      | some r => (r, uc)
      | none =>
        let (rt, uc1) := hToExprMemo ty uc
        let res := .fvar idx rt
        (res, uc1.setWithHash hh e res)
  | e@(.app hh m f a), uc =>
    if hIsSmallMeta m then (.app f.toExpr a.toExpr, uc)
    else
      match uc.getWithHash? hh e with
      | some r => (r, uc)
      | none =>
        let (rf, uc1) := hToExprMemo f uc
        let (ra, uc2) := hToExprMemo a uc1
        let res := .app rf ra
        (res, uc2.setWithHash hh e res)
  | e@(.lam hh m ty b bm), uc =>
    if hIsSmallMeta m then (.lam ty.toExpr b.toExpr bm, uc)
    else
      match uc.getWithHash? hh e with
      | some r => (r, uc)
      | none =>
        let (rt, uc1) := hToExprMemo ty uc
        let (rb, uc2) := hToExprMemo b uc1
        let res := .lam rt rb bm
        (res, uc2.setWithHash hh e res)
  | e@(.forallE hh m ty b bm), uc =>
    if hIsSmallMeta m then (.forallE ty.toExpr b.toExpr bm, uc)
    else
      match uc.getWithHash? hh e with
      | some r => (r, uc)
      | none =>
        let (rt, uc1) := hToExprMemo ty uc
        let (rb, uc2) := hToExprMemo b uc1
        let res := .forallE rt rb bm
        (res, uc2.setWithHash hh e res)
  | e@(.letE hh m ty v b lm), uc =>
    if hIsSmallMeta m then (.letE ty.toExpr v.toExpr b.toExpr lm, uc)
    else
      match uc.getWithHash? hh e with
      | some r => (r, uc)
      | none =>
        let (rt, uc1) := hToExprMemo ty uc
        let (rv, uc2) := hToExprMemo v uc1
        let (rb, uc3) := hToExprMemo b uc2
        let res := .letE rt rv rb lm
        (res, uc3.setWithHash hh e res)
  | e@(.proj hh m s i sub), uc =>
    if hIsSmallMeta m then (.proj s i sub.toExpr, uc)
    else
      match uc.getWithHash? hh e with
      | some r => (r, uc)
      | none =>
        let (rs, uc1) := hToExprMemo sub uc
        let res := .proj s i rs
        (res, uc1.setWithHash hh e res)

/-- O(1) short-circuit unlift: returns `orig` without walking when `h == origH`. -/
@[inline] def hUnliftIfChanged {md : Mode} (orig : Expr md) (origH h : HExpr md)
    (uc : UnliftCache md) : Expr md × UnliftCache md :=
  if hexprEqFO h origH then (orig, uc) else hToExprMemo h uc

/-- Lift an `Expr` to `HExpr` using a fresh 1024-slot DAG lift cache (`O(DAG size)`). -/
@[inline] def hLiftExpr {md : Mode} (e : Expr md) : HExpr md :=
  (hOfExprMemo e (LiftCache.empty 1024)).1

def hLiftExprListMemo {md : Mode} : List (Expr md) → LiftCache md → List (HExpr md) × LiftCache md
  | [], lc => ([], lc)
  | e :: es, lc =>
    let (h, lc1) := hOfExprMemo e lc
    let (hs, lc2) := hLiftExprListMemo es lc1
    (h :: hs, lc2)

def hLiftRecRulesMemo {md : Mode} : List (RecRule md) → LiftCache md → List (HRecRule md) × LiftCache md
  | [], lc => ([], lc)
  | r :: rs, lc =>
    let (fireH, lc1) := match r.fire with
      | .inert => (.inert, lc)
      | .plain => (.plain, lc)
      | .nested lvls pins =>
        let (pinsH, lc') := hLiftExprListMemo pins lc
        (.nested lvls pinsH, lc')
    let (rhsH, lc2) := hOfExprMemo r.rhs lc1
    let (rsH, lc3) := hLiftRecRulesMemo rs lc2
    ({ ctor := r.ctor, nfields := r.nfields, ctorParams := r.ctorParams
       fire := fireH, rhs := rhsH, k := r.k, eta := r.eta, paramsBlind := r.paramsBlind } :: rsH, lc3)

def hLiftProjBodiesMemo {md : Mode} (src : Array (Expr md)) :
    Nat → Nat → Array (HExpr md) → LiftCache md → Array (HExpr md) × LiftCache md
  | 0, _, acc, lc => (acc, lc)
  | fuel + 1, i, acc, lc =>
    if Nat.ble src.size i then (acc, lc)
    else
      let (h, lc1) := hOfExprMemo (src.getD i (.bvar 0)) lc
      hLiftProjBodiesMemo src fuel (i + 1) (acc.push h) lc1

/-- Lift a `ConstantInfo` to `HConstInfo` threading a warm `LiftCache`. -/
def hLiftConstInfoMemo {md : Mode} (ci : ConstantInfo md) (lc : LiftCache md) :
    HConstInfo md × LiftCache md :=
  match ci with
  | .axiomInfo cv =>
    let (t, lc1) := hOfExprMemo cv.type lc
    (.axiomInfo ⟨cv.name, cv.levelParams, t⟩, lc1)
  | .defnInfo cv v h =>
    let (t, lc1) := hOfExprMemo cv.type lc
    let (vh, lc2) := hOfExprMemo v lc1
    (.defnInfo ⟨cv.name, cv.levelParams, t⟩ vh h, lc2)
  | .thmInfo cv v =>
    let (t, lc1) := hOfExprMemo cv.type lc
    let (vh, lc2) := hOfExprMemo v lc1
    (.thmInfo ⟨cv.name, cv.levelParams, t⟩ vh, lc2)
  | .indInfo cv nP =>
    let (t, lc1) := hOfExprMemo cv.type lc
    (.indInfo ⟨cv.name, cv.levelParams, t⟩ nP, lc1)
  | .ctorInfo cv nP nF =>
    let (t, lc1) := hOfExprMemo cv.type lc
    (.ctorInfo ⟨cv.name, cv.levelParams, t⟩ nP nF (hCtorInduct? t) (hSlotsNever t (nP + nF)), lc1)
  | .recInfo cv mI rP rules =>
    let (t, lc1) := hOfExprMemo cv.type lc
    let (rs, lc2) := hLiftRecRulesMemo rules lc1
    (.recInfo ⟨cv.name, cv.levelParams, t⟩ mI rP rs (hRecRulesIsK rs), lc2)
  | .projInfo tbl =>
    let init := ((Array.emptyWithCapacity tbl.bodies.size).push HExpr.dummy).pop
    let (bs, lc1) := hLiftProjBodiesMemo tbl.bodies tbl.bodies.size 0 init lc
    (.projInfo
      { structName := tbl.structName, levelParams := tbl.levelParams
        numParams := tbl.numParams, ctor := tbl.ctor, numFields := tbl.numFields
        structSort := tbl.structSort, bodies := bs
        guards := tbl.guards, off := tbl.off }, lc1)

def hInsertListMemo {md : Mode} :
    FinalHEnv md → Nat → List (ConstantInfo md) → LiftCache md → FinalHEnv md × LiftCache md
  | ctx, _, [], lc => (ctx, lc)
  | ctx, slot, ci :: rest, lc =>
    if (ctx.findSlot? ci.name).isNone then
      let (hci, lc1) := hLiftConstInfoMemo ci lc
      hInsertListMemo (ctx.insertSlot (UInt32.ofNat slot) hci) (slot + 1) rest lc1
    else
      hInsertListMemo ctx (slot + 1) rest lc

/-- Build an immortal `FinalHEnv` from `(env₀, plannedNew)` in O(DAG) time using one warm `LiftCache`. -/
def hOfEnvAndPlanned {md : Mode} (natOps : Bool) (env₀ : Env md)
    (plannedNew : List (ConstantInfo md)) : FinalHEnv md × LiftCache md :=
  let total := env₀.consts.length + plannedNew.length
  let cap := FinalHEnv.nextPow2Loop 26 (total * 2 + 16) 256
  let ctx0 := FinalHEnv.empty cap natOps
  let lc0 := LiftCache.empty 16384
  let (ctx1, lc1) := hInsertListMemo ctx0 1 env₀.consts lc0
  let (ctx2, lc2) := hInsertListMemo ctx1 (env₀.consts.length + 1) plannedNew lc1
  (ctx2.refreshCaps env₀.consts.length, lc2)

/-! ## Cached declaration-value & `Nat`-op certification over `FinalHEnv` -/

structure CheckValRes (md : Mode) where
  cv    : ConstantVal md
  typeH : HExpr md
  cache : CheckCache md
  lc    : LiftCache md
  uc    : UnliftCache md

/-- Check a `ConstantVal` header against `(ctx, limit, cache, lc, uc)` using `Native`. -/
def checkConstantValCached {md : Mode} (fuel : Nat) (preAnnotated : Bool)
    (ctx : FinalHEnv md) (limit : Nat) (cv : ConstantVal md)
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md) :
    SilentM md (CheckValRes md) :=
  if (ctx.indexedFind? limit cv.name).isSome then .error ()
  else if keyListContainsFO reservedBasisNames cv.name then .error ()
  else if keyIsProjFnShapeFO cv.name then .error ()
  else if !natListNodupFO cv.levelParams then .error ()
  else
    let (tyH, lc1, cache0) := hLiftExprIC cv.type lc cache
    if !HExpr.looseBVarsBounded 0 tyH then .error ()
    else if HExpr.hasFvar tyH then .error ()
    else
      let ⟨resOk, c0⟩ := hConstsResolveAtC ctx limit tyH cache0
      if !resOk then .error ()
      else
        match annotateCached fuel ctx preAnnotated 0 tyH c0 with
      | .err => .error ()
      | .ok type' c1 =>
        if !(hAllLevelParamsDefined cv.levelParams type' &&
            Bool.casesOn (motive := fun _ => Bool) preAnnotated
              (hAllLevelParamsDefined cv.levelParams tyH) true) then .error ()
        else
          match inferCached fuel ctx 0 type' c1 with
          | .err => .error ()
          | .ok stype c2 =>
            match ensureSortCached fuel ctx 0 stype c2 with
            | .err => .error ()
            | .ok _ c3 =>
              let (typeE, uc1) := hUnliftIfChanged cv.type tyH type' uc
              .ok ⟨{ cv with type := typeE }, type', c3, lc1, uc1⟩

def certifyNatEqsCached {md : Mode} (fuel : Nat) (ctx : FinalHEnv md) :
    List (HExpr md × HExpr md) → CheckCache md → CacheBoolRes md
  | [], cache => .ok true cache
  | eq :: rest, cache =>
    match isDefEqCached fuel ctx 2 eq.1 eq.2 cache with
    | .err => .err
    | .ok true c1 => certifyNatEqsCached fuel ctx rest c1
    | .ok false c1 => .ok false c1

def checkDivModAppliedCached {md : Mode} (fuel : Nat) (pre : Bool) (ctx : FinalHEnv md)
    (applied rhs : HExpr md) (cache : CheckCache md) : CacheBoolRes md :=
  match annotateCached fuel ctx pre 4 applied cache with
  | .err => .err
  | .ok appliedA c1 =>
    match inferCached fuel ctx 4 appliedA c1 with
    | .err => .err
    | .ok tp c2 => isDefEqCached fuel ctx 4 tp rhs c2

def hDivModCertApplied {md : Mode} (proofS : HExpr md) (hyps : List (HExpr md)) : HExpr md :=
  let natC : HExpr md := HExpr.mkConst natName []
  let base : HExpr md :=
    HExpr.mkApp (HExpr.mkApp proofS (HExpr.mkFVar 0 natC)) (HExpr.mkFVar 1 natC)
  match hyps with
  | [h1] => HExpr.mkApp base (HExpr.mkFVar 2 h1)
  | [h1, h2] => HExpr.mkApp (HExpr.mkApp base (HExpr.mkFVar 2 h1)) (HExpr.mkFVar 3 h2)
  | _ => base

def checkDivModCertsCached {md : Mode} (fuel : Nat) (preAnnotated : Bool)
    (ctx : FinalHEnv md) (limit : Nat) (c : Key md) (annVal : Expr md)
    (stmts : List (List (Expr md) × Expr md)) (proofs : List (Expr md))
    (cache : CheckCache md) : CacheBoolRes md :=
  match stmts, proofs with
  | [], [] => .ok true cache
  | s :: srest, proof :: prest =>
    let sp := exprSubstConstAllFO c annVal proof
    let hyps' := substConst0List c annVal s.1
    let rhs := exprSubstConst0FO c annVal s.2
    let spH := hLiftExpr sp
    let rhsH := hLiftExpr rhs
    let hypsH := hyps'.map hLiftExpr
    if HExpr.looseBVarsBounded 0 spH && !HExpr.hasFvar spH &&
        hAllLevelParamsDefined [] spH &&
        hConstsResolveAt ctx limit spH &&
        hAllExprsResolveAt ctx limit hypsH &&
        hConstsResolveAt ctx limit rhsH then
      let appliedH := hDivModCertApplied spH hypsH
      let stepOk : CacheBoolRes md :=
        if !preAnnotated then
          checkDivModAppliedCached fuel false ctx appliedH rhsH cache
        else
          match checkDivModAppliedCached fuel true ctx appliedH rhsH cache with
          | .err => checkDivModAppliedCached fuel false ctx appliedH rhsH CheckCache.empty
          | .ok true c1 => .ok true c1
          | .ok false c1 => checkDivModAppliedCached fuel false ctx appliedH rhsH c1
      match stepOk with
      | .err => .err
      | .ok true c1 => checkDivModCertsCached fuel preAnnotated ctx limit c annVal srest prest c1
      | .ok false c1 => .ok false c1
    else .ok false cache
  | _, _ => .ok false cache

def checkDivModEvidenceCached {md : Mode} (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (ctx ctxGuard : FinalHEnv md) (indTrie : FinalTrie md) (limit limit2 : Nat)
    (c : Key md) (value' : Expr md) (cache : CheckCache md) : SilentM md (CheckCache md) :=
  if ctx.hasNat && hDivModEnvGuard ctxGuard limit2 c then
    match evidenceProofsFO ev c with
    | some proofs =>
      if evidenceLocalIdx indTrie 0 c value' proofs then
        match checkDivModCertsCached fuel preAnnotated ctx limit c value'
            (divModCertStmtsFO c) proofs cache with
        | .ok true c1 => .ok c1
        | _ => .error ()
      else .error ()
    | none => .error ()
  else .error ()

/-- O(DAG size) `SubstMemo`-accelerated `hConstsResolveShape` over lifted `HExpr md`. -/
def hConstsResolveShapeMemoGo {md : Mode} (ctx : FinalHEnv md) (limit tag : Nat)
    (formers : List (Key md)) (e : HExpr md) (sm : SubstMemo md) : HBoolMemoRes md :=
  match e with
  | .bvar _ _ _ | .sort _ _ _ => ⟨true, sm⟩
  | .lit _ _ l =>
    match l with
    | .natVal _ =>
      ⟨hIndShapeHas ctx limit formers natName &&
        hIndShapeHas ctx limit formers natZeroName &&
        hIndShapeHas ctx limit formers natSuccName, sm⟩
    | .strVal _ =>
      ⟨hIndShapeHas ctx limit formers natName &&
        hIndShapeHas ctx limit formers natZeroName &&
        hIndShapeHas ctx limit formers natSuccName &&
        hIndShapeHas ctx limit formers stringName &&
        hIndShapeHas ctx limit formers stringOfListName &&
        hIndShapeHas ctx limit formers listName &&
        hIndShapeHas ctx limit formers listNilName &&
        hIndShapeHas ctx limit formers listConsName &&
        hIndShapeHas ctx limit formers charName &&
        hIndShapeHas ctx limit formers charOfNatName, sm⟩
  | .const _ _ n _ => ⟨hIndShapeHas ctx limit formers n, sm⟩
  | .fvar _ _ _ ty =>
    match sm.getHit e tag with
    | .hit _ _ => ⟨true, sm⟩
    | .miss =>
      match hConstsResolveShapeMemoGo ctx limit tag formers ty sm with
      | ⟨true, sm1⟩ => ⟨true, sm1.set e tag e⟩
      | ⟨false, sm1⟩ => ⟨false, sm1⟩
  | .app _ _ f a =>
    match sm.getHit e tag with
    | .hit _ _ => ⟨true, sm⟩
    | .miss =>
      match hConstsResolveShapeMemoGo ctx limit tag formers f sm with
      | ⟨false, sm1⟩ => ⟨false, sm1⟩
      | ⟨true, sm1⟩ =>
        match hConstsResolveShapeMemoGo ctx limit tag formers a sm1 with
        | ⟨true, sm2⟩ => ⟨true, sm2.set e tag e⟩
        | ⟨false, sm2⟩ => ⟨false, sm2⟩
  | .lam _ _ ty body _ =>
    match sm.getHit e tag with
    | .hit _ _ => ⟨true, sm⟩
    | .miss =>
      match hConstsResolveShapeMemoGo ctx limit tag formers ty sm with
      | ⟨false, sm1⟩ => ⟨false, sm1⟩
      | ⟨true, sm1⟩ =>
        match hConstsResolveShapeMemoGo ctx limit tag formers body sm1 with
        | ⟨true, sm2⟩ => ⟨true, sm2.set e tag e⟩
        | ⟨false, sm2⟩ => ⟨false, sm2⟩
  | .forallE _ _ ty body _ =>
    match sm.getHit e tag with
    | .hit _ _ => ⟨true, sm⟩
    | .miss =>
      match hConstsResolveShapeMemoGo ctx limit tag formers ty sm with
      | ⟨false, sm1⟩ => ⟨false, sm1⟩
      | ⟨true, sm1⟩ =>
        match hConstsResolveShapeMemoGo ctx limit tag formers body sm1 with
        | ⟨true, sm2⟩ => ⟨true, sm2.set e tag e⟩
        | ⟨false, sm2⟩ => ⟨false, sm2⟩
  | .letE _ _ ty val body _ =>
    match sm.getHit e tag with
    | .hit _ _ => ⟨true, sm⟩
    | .miss =>
      match hConstsResolveShapeMemoGo ctx limit tag formers ty sm with
      | ⟨false, sm1⟩ => ⟨false, sm1⟩
      | ⟨true, sm1⟩ =>
        match hConstsResolveShapeMemoGo ctx limit tag formers val sm1 with
        | ⟨false, sm2⟩ => ⟨false, sm2⟩
        | ⟨true, sm2⟩ =>
          match hConstsResolveShapeMemoGo ctx limit tag formers body sm2 with
          | ⟨true, sm3⟩ => ⟨true, sm3.set e tag e⟩
          | ⟨false, sm3⟩ => ⟨false, sm3⟩
  | .proj _ _ s _ sub =>
    if !hIndShapeHas ctx limit formers s then ⟨false, sm⟩
    else
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hConstsResolveShapeMemoGo ctx limit tag formers sub sm with
        | ⟨true, sm1⟩ => ⟨true, sm1.set e tag e⟩
        | ⟨false, sm1⟩ => ⟨false, sm1⟩

def hIndShapeBlockResolveC {md : Mode} (ctx : FinalHEnv md) (limit : Nat)
    (formers : List (Key md)) :
    List (ConstantInfo md) → CheckCache md → LiftCache md →
    Bool × CheckCache md × LiftCache md
  | [], cache, lc => (true, cache, lc)
  | ci :: rest, cache, lc =>
    match ci with
    | .indInfo cv _ | .ctorInfo cv _ _ =>
      let (tyH, lc1, c1) := hLiftExprIC cv.type lc cache
      match c1 with
      | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
        match hConstsResolveShapeMemoGo ctx limit 0 formers tyH sm.bump with
        | ⟨false, sm1⟩ =>
          (false, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm1, ic⟩, lc1)
        | ⟨true, sm1⟩ =>
          hIndShapeBlockResolveC ctx limit formers rest
            ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm1, ic⟩ lc1
    | .axiomInfo _ | .defnInfo _ _ _ | .thmInfo _ _ | .recInfo _ _ _ _ | .projInfo _ =>
      hIndShapeBlockResolveC ctx limit formers rest cache lc

/-- O(DAG size) `hIndShapeOk` using `LiftCache` + `SubstMemo` (zero tree blowup on DAG towers!). -/
def hIndShapeOkC {md : Mode} (ctx : FinalHEnv md) (limit : Nat)
    (block : List (ConstantInfo md)) (cache : CheckCache md) (lc : LiftCache md) :
    Bool × CheckCache md × LiftCache md :=
  let formers := indFormerNamesFO block
  let ctors := indCtorNamesFO block
  if !(hIndShapeCtorsFresh ctx limit formers ctors && keysNodupFO ctors) then
    (false, cache, lc)
  else
    hIndShapeBlockResolveC ctx limit formers block cache lc

/-! ## O(block size) uniform inductive checking over persistent `FinalTrie` (zero `mkTrieOfEnv`!) -/

def overlayListChrono {md : Mode} : FinalTrie md → List (ConstantInfo md) → FinalTrie md
  | trie, [] => trie
  | trie, ci :: rest => overlayListChrono (trie.overlay ci) rest

def checkStructProjTableTrie {md : Mode} (trie : FinalTrie md) (T C : Key md)
    (lps : List LevelParam) (nP nF : Nat) (resSort : Level) (guards : List Level)
    (off : Nat) (cvCa : ConstantVal md) (added : List (ConstantInfo md)) :
    SilentM md (List (ConstantInfo md)) :=
  match structProjBodiesFO T nP nF cvCa.type with
  | none => .error ()
  | some bodies =>
    if !(Nat.beq bodies.size nF && allProjBodyOkIdx lps trie nP bodies.toList) then .error ()
    else if !allProjFnFreeIdx trie T nF then .error ()
    else if (indexedFind? trie 0 (projTableName T)).isSome then .error ()
    else .ok (.projInfo ⟨T, lps, nP, C, nF, resSort, bodies, guards, off⟩ :: added)

/-- Persistent-`FinalTrie` twin of `checkBlockTablesFast` (zero `mkTrieOfEnv`!). -/
def checkBlockTablesTrie {md : Mode} (p : BlockShape md) (lps : List LevelParam) :
    List (MemberShape md) → List (List (ConstantVal md × Nat)) → List (List (List Level)) →
      FinalTrie md → List (ConstantInfo md) → SilentM md (List (ConstantInfo md))
  | [], _, _, _, added => .ok added
  | ms :: restM, ctorsAss, sortsss, trie, added =>
    match ctorsAss with
    | [] => .ok added
    | ctorsA :: restC =>
      match sortsss with
      | [] => .ok added
      | sortss :: restS =>
        match ctorsA with
        | [] => checkBlockTablesTrie p lps restM restC restS trie added
        | cA :: restCA =>
          match restCA with
          | _ :: _ => checkBlockTablesTrie p lps restM restC restS trie added
          | [] =>
            match sortss with
            | [] => checkBlockTablesTrie p lps restM restC restS trie added
            | sorts :: restSO =>
              match restSO with
              | _ :: _ => checkBlockTablesTrie p lps restM restC restS trie added
              | [] =>
                if Nat.beq ms.nIdx 0 then
                  match checkStructProjTableTrie trie ms.cvT.name cA.1.name lps p.nP cA.2 p.resSort
                      (structProjGuardsFO cA.1.type p.nP cA.2 sorts) 1 cA.1 added with
                  | .error _ => .error ()
                  | .ok added' =>
                    match added' with
                    | [] => .ok []
                    | ci :: _ =>
                      checkBlockTablesTrie p lps restM restC restS (trie.overlay ci) added'
                else checkBlockTablesTrie p lps restM restC restS trie added

/-- O(block size) persistent-`FinalTrie` driver over W9's `UniformFast` uniform inductive
installer (`blockRawRecFO`, `checkBlockIndsFast`, `checkBlockCtorsFast`, `blockNestCtxFO`,
`checkBlockClassesFast`, `checkBlockPositivityFast`, `nestSeedsFO`, `checkBlockIdxSortsFast`,
`genRecCheckFast`, `streamRecsCheckFast`, `consBlockRecsTIdx`, `checkBlockTablesTrie`).
Never reads `env`; returns newest-first `added` (`env'.consts = added ++ env.consts`). -/
def checkBlockWithTrie {md : Mode} (trie₀ : FinalTrie md) (block : List (ConstantInfo md))
    (p₀ : BlockParts md) (natOps : Bool := true) : SilentM md (List (ConstantInfo md)) :=
  let memberNames := blockMemberNamesFO p₀.members
  let allCtorNames := mapCtorNames (blockAllCtorsFO p₀.members)
  if !(keysNodupFO allCtorNames && keysNodupFO memberNames) then .error ()
  else if keyListContainsFO memberNames boolTrueName ||
      keyListContainsFO memberNames boolFalseName then .error ()
  else
    let isRec := blockRawRecFO p₀
    match checkBlockIndsFast Env.empty trie₀ p₀ isRec natOps with
    | .error _ => .error ()
    | .ok (added₁, cvTas, p₁) =>
      let pC := p₀.complete p₁
      let trie₁ := overlayListChrono trie₀ added₁.consts.reverse
      match checkBlockCtorsFast trie₀ trie₁ pC.toBlockShape natOps pC.members cvTas with
      | .error _ => .error ()
      | .ok (ctorsAs, sortsss, singleCtorSub) =>
        match blockNestCtxFO pC.toBlockShape cvTas trie₁ with
        | .error _ => .error ()
        | .ok (ctx, holes) =>
          match checkBlockClassesFast trie₁ pC.toBlockShape ctx.params ctorsAs natOps with
          | .error _ => .error ()
          | .ok (rd, Ms, auxList) =>
            match checkBlockPositivityFast trie₁ pC cvTas ctorsAs natOps with
            | .error _ => .error ()
            | .ok (kinds, _, pos) =>
              match nestSeedsFO ctx natOps (classSeedsFO ctx holes Ms) pos with
              | .error _ => .error ()
              | .ok st =>
                match checkBlockIdxSortsFast trie₁ pC.toBlockShape natOps pC.members cvTas with
                | .error _ => .error ()
                | .ok _ =>
                  let added₂ := consBlockCtors pC.nP ctorsAs added₁
                  let trie₂ := overlayListChrono trie₀ added₂.consts.reverse
                  match genRecCheckFast trie₂ pC.toBlockShape
                      (blockNestedBitFO pC.toBlockShape kinds)
                      singleCtorSub ctx.params st.ctorNfsRev.reverse rd Ms auxList cvTas
                      block natOps with
                  | .error _ => .error ()
                  | .ok (out, trieR, _) =>
                    match streamRecsCheckFast trieR pC.toBlockShape auxList.length natOps
                        pC.recs out with
                    | .error _ => .error ()
                    | .ok _ =>
                      let added₃ := consBlockRecsTIdx trie₂ pC.toBlockShape 0 out added₂
                      let trie₃ := overlayListChrono trie₀ added₃.consts.reverse
                      checkBlockTablesTrie pC.toBlockShape (blockLpsFO pC.toBlockShape)
                        pC.members ctorsAs sortsss trie₃ added₃.consts

/-! ## Mode 1: Immortal Phase-A `FinalHEnv` + Phase-B warm-cache batch checking -/

/-- State threaded through `checkDeclNative` / `checkDeclsNativeBatch`.
`ctx` is read-only after prelude capability flags settle (`mprotect(PROT_READ)` safe!).
`indTrie` is a persistent O(1)-overlay `FinalTrie` agreeing with `env`, eliminating `mkTrieOfEnv`.
`arena` is the live `DualArena` separating long-lived persistent environment terms
(`envLevels`, `envExprs`) from ephemeral per-decl scratch allocations (`locLevels`,
`locExprs`) reset in `O(1)` at every declaration boundary via `DualArena.resetLocal`. -/
structure CachedCheckState (md : Mode) where
  ctx     : FinalHEnv md
  limit   : Nat
  env     : Env md
  indTrie : FinalTrie md := KeyTrie.empty
  cache   : CheckCache md
  lc      : LiftCache md := LiftCache.empty 16384
  uc      : UnliftCache md := UnliftCache.empty 16384
  arena   : DualArena md := DualArena.ofEmpty 128

def installBasisDeclH {md : Mode} (ctx : FinalHEnv md)
    (st : Nat × Env md × FinalTrie md) (ci : ConstantInfo md) :
    SilentM md (Nat × Env md × FinalTrie md) :=
  let (limit, env, indTrie) := st
  if (ctx.indexedFind? limit ci.name).isNone then
    match hSlotAdvance? ctx limit ci with
    | some limit' => .ok (limit', ⟨ci :: env.consts⟩, indTrie.overlay ci)
    | none => .error ()
  else .error ()

def installBasisListH {md : Mode} (ctx : FinalHEnv md) :
    Nat × Env md × FinalTrie md → List (ConstantInfo md) →
    SilentM md (Nat × Env md × FinalTrie md)
  | st, [] => .ok st
  | st, ci :: rest =>
    match installBasisDeclH ctx st ci with
    | .error _ => .error ()
    | .ok st' => installBasisListH ctx st' rest

def checkBasisDeclCached {md : Mode} (st : CachedCheckState md) (kind : BasisKind) :
    SilentM md (CachedCheckState md) :=
  match st with
  | ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩ =>
    let res : SilentM md (Nat × Env md × FinalTrie md) :=
      if basisKindIsQuotFO kind then
        if hOptIsEqA (ctx.indexedFind? limit eqName) then
          installBasisListH ctx (limit, env, indTrie) kind.declsA
        else .error ()
      else installBasisListH ctx (limit, env, indTrie) kind.declsA
    match res with
    | .error _ => .error ()
    | .ok (limit', env', indTrie') =>
      .ok ⟨ctx.refreshCaps limit', limit', env', indTrie', cache, lc, uc, arena⟩

/-- Thread `arena`'s ephemeral local overlay through a declaration check by interning
the declaration's scratch `HExpr` into `locExprs`/`locLevels` and resetting the local
overlay in `O(1)` at the declaration boundary (preserving persistent `envLevels`/`envExprs`). -/
@[inline] def DualArena.cycleDeclScratch {md : Mode} (arena : DualArena md)
    (h : HExpr md) : DualArena md :=
  (arena.internHExprDirect h).1.resetLocal

/-- Check one declaration against immortal read-only `st.ctx` (`FinalHEnv`) while keeping
thread-local flat `.packed` `st.cache` warm (bounded by `bumpIntern`) and cycling
`st.arena`'s ephemeral local overlay through each declaration's terms with `O(1)` `resetLocal`. -/
def checkDeclNative {md : Mode} (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (st : CachedCheckState md) (d : Declaration md) : SilentM md (CachedCheckState md) :=
  if !declAnchorOkFO d then .error ()
  else
  match st with
  | ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩ =>
  let cache := cache.bumpIntern
  let arena := arena.resetLocal
  match d with
  | .defnDecl cv value hint =>
    if keyIsCompilerTrustFO cv.name then .error ()
    else
      match checkConstantValCached fuel preAnnotated ctx limit cv cache lc uc with
      | .error _ => .error ()
      | .ok ⟨cv', tyH', c1, lc1, uc1⟩ =>
        let arena := arena.cycleDeclScratch tyH'
        let (valH, lc2, c1i) := hLiftExprIC value lc1 c1
        if !HExpr.looseBVarsBounded 0 valH then .error ()
        else if HExpr.hasFvar valH then .error ()
        else
          let ⟨resOk, c1a⟩ := hConstsResolveAtC ctx limit valH c1i
          if !resOk then .error ()
          else
            match annotateCached fuel ctx preAnnotated 0 valH c1a with
          | .err => .error ()
          | .ok jvH c2 =>
            if !(hAllLevelParamsDefined cv'.levelParams jvH &&
                Bool.casesOn (motive := fun _ => Bool) preAnnotated
                  (hAllLevelParamsDefined cv'.levelParams valH) true) then .error ()
            else
              match inferCached fuel ctx 0 jvH c2 with
              | .err => .error ()
              | .ok vtype c3 =>
                match isDefEqCached fuel ctx 0 vtype tyH' c3 with
                | .ok true c4 =>
                  let (jv, uc2) := hUnliftIfChanged value valH jvH uc1
                  let ci : ConstantInfo md := .defnInfo cv' jv hint
                  match hSlotAdvance? ctx limit ci with
                  | none => .error ()
                  | some limit2 =>
                    let ctx2 := ctx.refreshCaps limit2
                    let env2 : Env md := ⟨ci :: env.consts⟩
                    let indTrie2 := indTrie.overlay ci
                    let natStep : SilentM md (CheckCache md) :=
                      if keyListContainsFO natOpNames cv'.name then
                        if !evidenceDefeqOkFO ev cv'.name then .error ()
                        else if !(hNatOpGuard ctx limit2 cv'.name &&
                            hAllNatOpStoredOk ctx limit2 (natOpDepsFO cv'.name)) then .error ()
                        else
                          let eqs := (substNatOpEqs cv'.name jv (natOpEquationsFO 0 cv'.name)).map
                            fun p => (hLiftExpr p.1, hLiftExpr p.2)
                          if !hAllNatOpEqsResolveAt ctx limit eqs then .error ()
                          else
                            match certifyNatEqsCached fuel ctx eqs c4 with
                            | .ok true c5 => .ok c5
                            | _ => .error ()
                      else .ok c4
                    match natStep with
                    | .error _ => .error ()
                    | .ok c5 =>
                      if keyListContainsFO natDivModNames cv'.name then
                        match checkDivModEvidenceCached fuel preAnnotated ev ctx ctx indTrie limit limit2
                            cv'.name jv c5 with
                        | .ok c6 => .ok ⟨ctx2, limit2, env2, indTrie2, c6, lc2, uc2, arena⟩
                        | .error _ => .error ()
                      else .ok ⟨ctx2, limit2, env2, indTrie2, c5, lc2, uc2, arena⟩
                | _ => .error ()
  | .thmDecl cv value =>
    if keyIsCompilerTrustFO cv.name then .error ()
    else
      match checkConstantValCached fuel preAnnotated ctx limit cv cache lc uc with
      | .error _ => .error ()
      | .ok ⟨cv', tyH', c1, lc1, uc1⟩ =>
        let arena := arena.cycleDeclScratch tyH'
        match inferCached fuel ctx 0 tyH' c1 with
        | .err => .error ()
        | .ok stype c2 =>
          match ensureSortCached fuel ctx 0 stype c2 with
          | .err => .error ()
          | .ok u c3 =>
            if !Level.isAlwaysZero u then .error ()
            else
              let (valH, lc2, c3i) := hLiftExprIC value lc1 c3
              if !HExpr.looseBVarsBounded 0 valH then .error ()
              else if HExpr.hasFvar valH then .error ()
              else
                let ⟨resOk, c3a⟩ := hConstsResolveAtC ctx limit valH c3i
                if !resOk then .error ()
                else
                  match annotateCached fuel ctx preAnnotated 0 valH c3a with
                | .err => .error ()
                | .ok jvH c4 =>
                  if !(hAllLevelParamsDefined cv'.levelParams jvH &&
                      Bool.casesOn (motive := fun _ => Bool) preAnnotated
                        (hAllLevelParamsDefined cv'.levelParams valH) true) then .error ()
                  else
                    match inferCached fuel ctx 0 jvH c4 with
                    | .err => .error ()
                    | .ok vtype c5 =>
                      match isDefEqCached fuel ctx 0 vtype tyH' c5 with
                      | .ok true c6 =>
                        let (jv, uc2) := hUnliftIfChanged value valH jvH uc1
                        let ci : ConstantInfo md := .thmInfo cv' jv
                        match hSlotAdvance? ctx limit ci with
                        | some limit' =>
                          .ok ⟨ctx.refreshCaps limit', limit', ⟨ci :: env.consts⟩,
                               indTrie.overlay ci, c6, lc2, uc2, arena⟩
                        | none => .error ()
                      | _ => .error ()
  | .opaqueDecl cv value =>
    if keyIsCompilerTrustOpaqueFO cv.name then
      if (anchorMismatch?FO cv).isNone then
        if (ctx.indexedFind? limit cv.name).isSome then .error ()
        else
          let (valH, lc1) := hOfExprMemo value lc
          if !HExpr.looseBVarsBounded 0 valH then .error ()
          else if HExpr.hasFvar valH then .error ()
          else if !hAllLevelParamsDefined cv.levelParams valH then .error ()
          else
            match checkConstantValCached fuel preAnnotated ctx limit cv cache lc1 uc with
            | .ok ⟨_, _, c1, lc2, uc1⟩ => .ok ⟨ctx, limit, env, indTrie, c1, lc2, uc1, arena⟩
            | .error _ => .error ()
      else .error ()
    else if keyIsCompilerTrustAxiomFO cv.name then .error ()
    else
      match checkConstantValCached fuel preAnnotated ctx limit cv cache lc uc with
      | .error _ => .error ()
      | .ok ⟨cv', tyH', c1, lc1, uc1⟩ =>
        let (valH, lc2, c1i) := hLiftExprIC value lc1 c1
        if !HExpr.looseBVarsBounded 0 valH then .error ()
        else if HExpr.hasFvar valH then .error ()
        else
          let ⟨resOk, c1a⟩ := hConstsResolveAtC ctx limit valH c1i
          if !resOk then .error ()
          else
            match annotateCached fuel ctx preAnnotated 0 valH c1a with
          | .err => .error ()
          | .ok jvH c2 =>
            if !(hAllLevelParamsDefined cv'.levelParams jvH &&
                Bool.casesOn (motive := fun _ => Bool) preAnnotated
                  (hAllLevelParamsDefined cv'.levelParams valH) true) then .error ()
            else
              match inferCached fuel ctx 0 jvH c2 with
              | .err => .error ()
              | .ok vtype c3 =>
                match isDefEqCached fuel ctx 0 vtype tyH' c3 with
                | .ok true c4 =>
                  let ci : ConstantInfo md := .axiomInfo cv'
                  match hSlotAdvance? ctx limit ci with
                  | some limit' =>
                    .ok ⟨ctx.refreshCaps limit', limit', ⟨ci :: env.consts⟩,
                         indTrie.overlay ci, c4, lc2, uc1, arena⟩
                  | none => .error ()
                | _ => .error ()
  | .axiomDecl cv =>
    if keyEqArr cv.name quotSoundName then
      if quotSoundAxiomCanonEqFO cv then .ok ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩ else .error ()
    else if keyIsCompilerTrustAxiomFO cv.name then
      if (anchorMismatch?FO cv).isNone then
        if (ctx.indexedFind? limit cv.name).isSome then .error ()
        else if keyIsTrustCompilerFO cv.name then
          match checkConstantValCached fuel preAnnotated ctx limit cv cache lc uc with
          | .ok ⟨_, _, c1, lc1, uc1⟩ => .ok ⟨ctx, limit, env, indTrie, c1, lc1, uc1, arena⟩
          | .error _ => .error ()
        else if !natListNodupFO cv.levelParams then .error ()
        else
          let (tyH, lc1) := hOfExprMemo cv.type lc
          if !HExpr.looseBVarsBounded 0 tyH then .error ()
          else if HExpr.hasFvar tyH then .error ()
          else if !hAllLevelParamsDefined cv.levelParams tyH then .error ()
          else .ok ⟨ctx, limit, env, indTrie, cache, lc1, uc, arena⟩
      else .error ()
    else if keyIsCompilerTrustOpaqueFO cv.name then .error ()
    else
      match checkConstantValCached fuel preAnnotated ctx limit cv cache lc uc with
      | .error _ => .error ()
      | .ok ⟨cvA, _, c1, lc1, uc1⟩ =>
        if hStdAxiomOk ctx limit cvA then
          let ci : ConstantInfo md := .axiomInfo cvA
          match hSlotAdvance? ctx limit ci with
          | some limit' =>
            .ok ⟨ctx.refreshCaps limit', limit', ⟨ci :: env.consts⟩,
                 indTrie.overlay ci, c1, lc1, uc1, arena⟩
          | none => .error ()
        else if keyEqArr cvA.name propextName || keyEqArr cvA.name choiceName then .error ()
        else if keyEqArr cvA.name sorryAxName then .ok ⟨ctx, limit, env, indTrie, c1, lc1, uc1, arena⟩
        else .error ()
  | .basisDecl kind => checkBasisDeclCached ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩ kind
  | .indDecl block nP =>
    let (shapeOk, cache0, lc0) := hIndShapeOkC ctx limit block cache lc
    if !shapeOk then .error ()
    else
      match basisPinHitFO block with
      | some kind => checkBasisDeclCached ⟨ctx, limit, env, indTrie, cache0, lc0, uc, arena⟩ kind
      | none =>
        if indParamsOkFO nP block then
          let res : SilentM md (List (ConstantInfo md)) :=
            match blockParts?FO nP block with
            | some p => checkBlockWithTrie indTrie block p ctx.natOps
            | none => .error ()
          match res with
          | .error _ => .error ()
          | .ok added =>
            if !hAddedNoBackAux ctx limit added then .error ()
            else
              match hSlotAdvanceRev? ctx limit added with
              | some limit' =>
                if hAddedRecCtorsOk ctx limit' added then
                  let indTrie' := overlayListChrono indTrie added.reverse
                  .ok ⟨ctx.refreshCaps limit', limit', ⟨added ++ env.consts⟩, indTrie', cache0, lc0, uc, arena⟩
                else .error ()
              | none => .error ()
        else .error ()
  | .quotDecl k cv =>
    if quotPinHitFO k cv then
      match k with
      | .type => checkBasisDeclCached ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩ .quotK
      | .ctor | .lift | .ind | .sound => .ok ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩
    else .error ()

/-- Phase-B batch loop checking `ds` sequentially against immortal `st.ctx`, keeping
`st.cache` warm across all declarations in the batch (zero cache resets!). -/
def checkDeclsNativeBatch {md : Mode} (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md) :
    CachedCheckState md → List (Declaration md) → SilentM md (CachedCheckState md)
  | st, [] => .ok st
  | st, d :: ds =>
    match checkDeclNative fuel preAnnotated ev st d with
    | .error _ => .error ()
    | .ok st' => checkDeclsNativeBatch fuel preAnnotated ev st' ds

/-- Compositional frontier shard-immutable cached checker (exact twin of `checkDeclsTrieFinalFrom`). -/
def checkDeclsNativeFrom {md : Mode} (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (env₀ : Env md) (plannedNew : List (ConstantInfo md)) (ds : List (Declaration md)) :
    SilentM md (Env md) :=
  let lim0 := env₀.consts.length
  if Nat.ble 1073741800 (lim0 + plannedNew.length) then .error ()
  else
  let (ctx0, lc0) := hOfEnvAndPlanned (!listHasNatOpRoleFO env₀.consts) env₀ plannedNew
  if !hAddedRecCtorsOk ctx0 lim0 env₀.consts then .error ()
  else
    let st0 : CachedCheckState md :=
      ⟨ctx0, lim0, env₀, mkTrieOfEnv env₀, CheckCache.empty, lc0, UnliftCache.empty,
       DualArena.ofEmpty 128⟩
    match checkDeclsNativeBatch fuel preAnnotated ev st0 ds with
    | .error _ => .error ()
    | .ok st' =>
      if Nat.beq st'.limit (lim0 + plannedNew.length) then .ok st'.env else .error ()

/-- Full-proof shard-immutable cached checker from `Env.empty` (exact twin of `checkDeclsTrieFinal`). -/
def checkDeclsNative {md : Mode} (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (planned : List (ConstantInfo md)) (ds : List (Declaration md)) : SilentM md (Env md) :=
  checkDeclsNativeFrom fuel preAnnotated ev Env.empty planned ds

/-! ## Mode 2: Sequential incremental `FinalHEnv` checker (no `planned` required — powers `checkBytesFinal`!) -/

/-- Insert a chronological list of checked constants into `(ctx, limit, env, indTrie, lc)` sequentially. -/
def seqInstallList {md : Mode} :
    FinalHEnv md → Nat → Env md → FinalTrie md → LiftCache md → List (ConstantInfo md) →
    SilentM md (FinalHEnv md × Nat × Env md × FinalTrie md × LiftCache md)
  | ctx, limit, env, indTrie, lc, [] => .ok (ctx.refreshCaps limit, limit, env, indTrie, lc)
  | ctx, limit, env, indTrie, lc, ci :: rest =>
    if Nat.ble 1073741823 limit then .error ()
    else if (ctx.indexedFind? limit ci.name).isSome then .error ()
    else
      let limit' := limit + 1
      let (hci, lc1) := hLiftConstInfoMemo ci lc
      let ctx' := ctx.insertSlot (UInt32.ofNat limit') hci
      seqInstallList ctx' limit' ⟨ci :: env.consts⟩ (indTrie.overlay ci) lc1 rest

def seqInstallBasis {md : Mode} (st : CachedCheckState md) (kind : BasisKind) :
    SilentM md (CachedCheckState md) :=
  match st with
  | ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩ =>
    let okQuot := !basisKindIsQuotFO kind || hOptIsEqA (ctx.indexedFind? limit eqName)
    if !okQuot then .error ()
    else
      match seqInstallList ctx limit env indTrie lc kind.declsA with
      | .error _ => .error ()
      | .ok (ctx', limit', env', indTrie', lc') =>
        .ok ⟨ctx', limit', env', indTrie', cache, lc', uc, arena⟩

/-- Sequential incremental declaration checker: checks `d` via `Native`, inserts the
newly checked `HConstInfo` directly into `st.ctx` (no upfront `planned` list required!),
preserves flat `.packed` `st.cache` warm (bounded by `bumpIntern`), and resets
`st.arena`'s ephemeral local overlay in `O(1)` per declaration. -/
def checkDeclNativeSeq {md : Mode} (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (st : CachedCheckState md) (d : Declaration md) : SilentM md (CachedCheckState md) :=
  if Nat.ble 1073741823 st.limit then .error ()
  else if !declAnchorOkFO d then .error ()
  else
  match st with
  | ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩ =>
  let cache := cache.bumpIntern
  let arena := arena.resetLocal
  match d with
  | .defnDecl cv value hint =>
    if keyIsCompilerTrustFO cv.name then .error ()
    else
      match checkConstantValCached fuel preAnnotated ctx limit cv cache lc uc with
      | .error _ => .error ()
      | .ok ⟨cv', tyH', c1, lc1, uc1⟩ =>
        let arena := arena.cycleDeclScratch tyH'
        let (valH, lc2, c1i) := hLiftExprIC value lc1 c1
        if !HExpr.looseBVarsBounded 0 valH then .error ()
        else if HExpr.hasFvar valH then .error ()
        else
          let ⟨resOk, c1a⟩ := hConstsResolveAtC ctx limit valH c1i
          if !resOk then .error ()
          else
            match annotateCached fuel ctx preAnnotated 0 valH c1a with
          | .err => .error ()
          | .ok jvH c2 =>
            if !(hAllLevelParamsDefined cv'.levelParams jvH &&
                Bool.casesOn (motive := fun _ => Bool) preAnnotated
                  (hAllLevelParamsDefined cv'.levelParams valH) true) then .error ()
            else
              match inferCached fuel ctx 0 jvH c2 with
              | .err => .error ()
              | .ok vtype c3 =>
                match isDefEqCached fuel ctx 0 vtype tyH' c3 with
                | .ok true c4 =>
                  let (jv, uc2) := hUnliftIfChanged value valH jvH uc1
                  let ci : ConstantInfo md := .defnInfo cv' jv hint
                  let hci : HConstInfo md := .defnInfo ⟨cv'.name, cv'.levelParams, tyH'⟩ jvH hint
                  let limit2 := limit + 1
                  let env2 : Env md := ⟨ci :: env.consts⟩
                  let indTrie2 := indTrie.overlay ci
                  -- Fast path for 99.998% of definitions: `ctx` is dead after `insertSlot` (RC=1, zero KeyTable copy!).
                  if !(keyListContainsFO natOpNames cv'.name || keyListContainsFO natDivModNames cv'.name) then
                    let ctx2 := (ctx.insertSlot (UInt32.ofNat limit2) hci).refreshCaps limit2
                    .ok ⟨ctx2, limit2, env2, indTrie2, c4, lc2, uc2, arena⟩
                  else
                    let ctx2 := (ctx.insertSlot (UInt32.ofNat limit2) hci).refreshCaps limit2
                    let natStep : SilentM md (CheckCache md) :=
                      if keyListContainsFO natOpNames cv'.name then
                        if !evidenceDefeqOkFO ev cv'.name then .error ()
                        else if !(hNatOpGuard ctx2 limit2 cv'.name &&
                            hAllNatOpStoredOk ctx2 limit2 (natOpDepsFO cv'.name)) then .error ()
                        else
                          let eqs := (substNatOpEqs cv'.name jv (natOpEquationsFO 0 cv'.name)).map
                            fun p => (hLiftExpr p.1, hLiftExpr p.2)
                          if !hAllNatOpEqsResolveAt ctx limit eqs then .error ()
                          else
                            match certifyNatEqsCached fuel ctx eqs c4 with
                            | .ok true c5 => .ok c5
                            | _ => .error ()
                      else .ok c4
                    match natStep with
                    | .error _ => .error ()
                    | .ok c5 =>
                      if keyListContainsFO natDivModNames cv'.name then
                        match checkDivModEvidenceCached fuel preAnnotated ev ctx ctx2 indTrie limit limit2
                            cv'.name jv c5 with
                        | .ok c6 => .ok ⟨ctx2, limit2, env2, indTrie2, c6, lc2, uc2, arena⟩
                        | .error _ => .error ()
                      else .ok ⟨ctx2, limit2, env2, indTrie2, c5, lc2, uc2, arena⟩
                | _ => .error ()
  | .thmDecl cv value =>
    if keyIsCompilerTrustFO cv.name then .error ()
    else
      match checkConstantValCached fuel preAnnotated ctx limit cv cache lc uc with
      | .error _ => .error ()
      | .ok ⟨cv', tyH', c1, lc1, uc1⟩ =>
        let arena := arena.cycleDeclScratch tyH'
        match inferCached fuel ctx 0 tyH' c1 with
        | .err => .error ()
        | .ok stype c2 =>
          match ensureSortCached fuel ctx 0 stype c2 with
          | .err => .error ()
          | .ok u c3 =>
            if !Level.isAlwaysZero u then .error ()
            else
              let (valH, lc2, c3i) := hLiftExprIC value lc1 c3
              if !HExpr.looseBVarsBounded 0 valH then .error ()
              else if HExpr.hasFvar valH then .error ()
              else
                let ⟨resOk, c3a⟩ := hConstsResolveAtC ctx limit valH c3i
                if !resOk then .error ()
                else
                  match annotateCached fuel ctx preAnnotated 0 valH c3a with
                | .err => .error ()
                | .ok jvH c4 =>
                  if !(hAllLevelParamsDefined cv'.levelParams jvH &&
                      Bool.casesOn (motive := fun _ => Bool) preAnnotated
                        (hAllLevelParamsDefined cv'.levelParams valH) true) then .error ()
                  else
                    match inferCached fuel ctx 0 jvH c4 with
                    | .err => .error ()
                    | .ok vtype c5 =>
                      match isDefEqCached fuel ctx 0 vtype tyH' c5 with
                      | .ok true c6 =>
                        let (jv, uc2) := hUnliftIfChanged value valH jvH uc1
                        let ci : ConstantInfo md := .thmInfo cv' jv
                        let hci : HConstInfo md := .thmInfo ⟨cv'.name, cv'.levelParams, tyH'⟩ jvH
                        let limit' := limit + 1
                        let ctx' := (ctx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
                        .ok ⟨ctx', limit', ⟨ci :: env.consts⟩, indTrie.overlay ci, c6, lc2, uc2, arena⟩
                      | _ => .error ()
  | .opaqueDecl cv value =>
    if keyIsCompilerTrustOpaqueFO cv.name then
      if (anchorMismatch?FO cv).isNone then
        if (ctx.indexedFind? limit cv.name).isSome then .error ()
        else
          let (valH, lc1) := hOfExprMemo value lc
          if !HExpr.looseBVarsBounded 0 valH then .error ()
          else if HExpr.hasFvar valH then .error ()
          else if !hAllLevelParamsDefined cv.levelParams valH then .error ()
          else
            match checkConstantValCached fuel preAnnotated ctx limit cv cache lc1 uc with
            | .ok ⟨_, _, c1, lc2, uc1⟩ => .ok ⟨ctx, limit, env, indTrie, c1, lc2, uc1, arena⟩
            | .error _ => .error ()
      else .error ()
    else if keyIsCompilerTrustAxiomFO cv.name then .error ()
    else
      match checkConstantValCached fuel preAnnotated ctx limit cv cache lc uc with
      | .error _ => .error ()
      | .ok ⟨cv', tyH', c1, lc1, uc1⟩ =>
        let (valH, lc2, c1i) := hLiftExprIC value lc1 c1
        if !HExpr.looseBVarsBounded 0 valH then .error ()
        else if HExpr.hasFvar valH then .error ()
        else
          let ⟨resOk, c1a⟩ := hConstsResolveAtC ctx limit valH c1i
          if !resOk then .error ()
          else
            match annotateCached fuel ctx preAnnotated 0 valH c1a with
          | .err => .error ()
          | .ok jvH c2 =>
            if !(hAllLevelParamsDefined cv'.levelParams jvH &&
                Bool.casesOn (motive := fun _ => Bool) preAnnotated
                  (hAllLevelParamsDefined cv'.levelParams valH) true) then .error ()
            else
              match inferCached fuel ctx 0 jvH c2 with
              | .err => .error ()
              | .ok vtype c3 =>
                match isDefEqCached fuel ctx 0 vtype tyH' c3 with
                | .ok true c4 =>
                  let ci : ConstantInfo md := .axiomInfo cv'
                  let hci : HConstInfo md := .axiomInfo ⟨cv'.name, cv'.levelParams, tyH'⟩
                  let limit' := limit + 1
                  let ctx' := (ctx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
                  .ok ⟨ctx', limit', ⟨ci :: env.consts⟩, indTrie.overlay ci, c4, lc2, uc1, arena⟩
                | _ => .error ()
  | .axiomDecl cv =>
    if keyEqArr cv.name quotSoundName then
      if quotSoundAxiomCanonEqFO cv then .ok ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩ else .error ()
    else if keyIsCompilerTrustAxiomFO cv.name then
      if (anchorMismatch?FO cv).isNone then
        if (ctx.indexedFind? limit cv.name).isSome then .error ()
        else if keyIsTrustCompilerFO cv.name then
          match checkConstantValCached fuel preAnnotated ctx limit cv cache lc uc with
          | .ok ⟨_, _, c1, lc1, uc1⟩ => .ok ⟨ctx, limit, env, indTrie, c1, lc1, uc1, arena⟩
          | .error _ => .error ()
        else if !natListNodupFO cv.levelParams then .error ()
        else
          let (tyH, lc1) := hOfExprMemo cv.type lc
          if !HExpr.looseBVarsBounded 0 tyH then .error ()
          else if HExpr.hasFvar tyH then .error ()
          else if !hAllLevelParamsDefined cv.levelParams tyH then .error ()
          else .ok ⟨ctx, limit, env, indTrie, cache, lc1, uc, arena⟩
      else .error ()
    else if keyIsCompilerTrustOpaqueFO cv.name then .error ()
    else
      match checkConstantValCached fuel preAnnotated ctx limit cv cache lc uc with
      | .error _ => .error ()
      | .ok ⟨cvA, tyH', c1, lc1, uc1⟩ =>
        if hStdAxiomOk ctx limit cvA then
          let ci : ConstantInfo md := .axiomInfo cvA
          let hci : HConstInfo md := .axiomInfo ⟨cvA.name, cvA.levelParams, tyH'⟩
          let limit' := limit + 1
          let ctx' := (ctx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
          .ok ⟨ctx', limit', ⟨ci :: env.consts⟩, indTrie.overlay ci, c1, lc1, uc1, arena⟩
        else if keyEqArr cvA.name propextName || keyEqArr cvA.name choiceName then .error ()
        else if keyEqArr cvA.name sorryAxName then .ok ⟨ctx, limit, env, indTrie, c1, lc1, uc1, arena⟩
        else .error ()
  | .basisDecl kind => seqInstallBasis ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩ kind
  | .indDecl block nP =>
    let (shapeOk, cache0, lc0) := hIndShapeOkC ctx limit block cache lc
    if !shapeOk then .error ()
    else
      match basisPinHitFO block with
      | some kind => seqInstallBasis ⟨ctx, limit, env, indTrie, cache0, lc0, uc, arena⟩ kind
      | none =>
        if indParamsOkFO nP block then
          match blockParts?FO nP block with
          | some p =>
            match checkBlockWithTrie indTrie block p ctx.natOps with
            | .error _ => .error ()
            | .ok added =>
              if !hAddedNoBackAux ctx limit added then .error ()
              else
                match seqInstallList ctx limit env indTrie lc0 added.reverse with
                | .error _ => .error ()
                | .ok (ctx', limit', env', indTrie', lc') =>
                  if hAddedRecCtorsOk ctx' limit' added then
                    .ok ⟨ctx', limit', env', indTrie', cache0, lc', uc, arena⟩
                  else .error ()
          | none => .error ()
        else .error ()
  | .quotDecl k cv =>
    if quotPinHitFO k cv then
      match k with
      | .type => seqInstallBasis ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩ .quotK
      | .ctor | .lift | .ind | .sound => .ok ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩
    else .error ()

def checkDeclsNativeSeqLoop {md : Mode} (fuel : Nat) (preAnnotated : Bool)
    (ev : Evidences md) :
    CachedCheckState md → List (Declaration md) → SilentM md (CachedCheckState md)
  | st, [] => .ok st
  | st, d :: ds =>
    match checkDeclNativeSeq fuel preAnnotated ev st d with
    | .error _ => .error ()
    | .ok st' => checkDeclsNativeSeqLoop fuel preAnnotated ev st' ds

/-- Full sequential incremental cached checker from `Env.empty` (no `planned` required). -/
def checkDeclsNativeSeq {md : Mode} (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (ds : List (Declaration md)) : SilentM md (Env md) :=
  let st0 : CachedCheckState md :=
    ⟨FinalHEnv.empty 256 true, 0, Env.empty, KeyTrie.empty, CheckCache.empty,
     LiftCache.empty 65536, UnliftCache.empty 65536, DualArena.ofEmpty 128⟩
  match checkDeclsNativeSeqLoop fuel preAnnotated ev st0 ds with
  | .error _ => .error ()
  | .ok st' => .ok st'.env

/-! ## Direct `HExpr` Phase-B batch verification (zero `Expr` lifting, `mprotect` ready!) -/

/-- Phase-B pure-`HExpr` declaration check against immortal `mprotect(PROT_READ)` `ctx`:
checks a pre-lifted `(type, value)` pair (definition, theorem, or opaque) directly in
`HExpr` with zero `Expr` lifting and zero mutations to `ctx`. -/
def checkHDeclPairCached {md : Mode} (fuel : Nat) (preAnnotated : Bool) (isThm : Bool)
    (ctx : FinalHEnv md) (limit : Nat) (lps : List LevelParam) (tyH valH : HExpr md)
    (cache : CheckCache md) : CacheBoolRes md :=
  let cache := cache.bumpIntern
  if !natListNodupFO lps then .ok false cache
  else if !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH then
    .ok false cache
  else
    let ⟨tyOk, c0⟩ := hConstsResolveAtC ctx limit tyH cache
    if !tyOk then .ok false c0
    else
      match annotateCached fuel ctx preAnnotated 0 tyH c0 with
      | .err => .err
      | .ok tyA c1 =>
        if !hAllLevelParamsDefined lps tyA then .ok false c1
        else
          match inferCached fuel ctx 0 tyA c1 with
          | .err => .err
          | .ok stype c2 =>
            match ensureSortCached fuel ctx 0 stype c2 with
            | .err => .err
            | .ok u c3 =>
              if isThm && !Level.isAlwaysZero u then .ok false c3
              else if !HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH then .ok false c3
              else
                let ⟨valOk, c3a⟩ := hConstsResolveAtC ctx limit valH c3
                if !valOk then .ok false c3a
                else
                  match annotateCached fuel ctx preAnnotated 0 valH c3a with
                  | .err => .err
                  | .ok valA c4 =>
                    if !hAllLevelParamsDefined lps valA then .ok false c4
                    else
                      match inferCached fuel ctx 0 valA c4 with
                      | .err => .err
                      | .ok vtype c5 => isDefEqCached fuel ctx 0 vtype tyA c5

/-- Linear-RC value half of `checkHDeclPairSplitCached` (zero cache duplication!). -/
def checkHDeclValSplitCached {md : Mode} (fuel : Nat) (valPreAnnot : Bool)
    (ctx : FinalHEnv md) (limit : Nat) (lps : List LevelParam)
    (tyA valH : HExpr md) (cache : CheckCache md) : CacheBoolRes md :=
  if valPreAnnot then
    match inferCached fuel ctx 0 valH cache with
    | .err => .err
    | .ok vtype c5 => isDefEqCached fuel ctx 0 vtype tyA c5
  else if !HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH then .ok false cache
  else
    let ⟨valOk, c3a⟩ := hConstsResolveAtC ctx limit valH cache
    if !valOk then .ok false c3a
    else
      match annotateCached fuel ctx false 0 valH c3a with
      | .err => .err
      | .ok valA c4 =>
        if !hAllLevelParamsDefined lps valA then .ok false c4
        else
          match inferCached fuel ctx 0 valA c4 with
          | .err => .err
          | .ok vtype c5 => isDefEqCached fuel ctx 0 vtype tyA c5

/-- Linear-RC post-type-annotation half of `checkHDeclPairSplitCached`. -/
def checkHDeclTyPostSplitCached {md : Mode} (fuel : Nat) (valPreAnnot isThm : Bool)
    (ctx : FinalHEnv md) (limit : Nat) (lps : List LevelParam)
    (tyA valH : HExpr md) (cache : CheckCache md) : CacheBoolRes md :=
  match inferCached fuel ctx 0 tyA cache with
  | .err => .err
  | .ok stype c2 =>
    match ensureSortCached fuel ctx 0 stype c2 with
    | .err => .err
    | .ok u c3 =>
      if isThm && !Level.isAlwaysZero u then .ok false c3
      else checkHDeclValSplitCached fuel valPreAnnot ctx limit lps tyA valH c3

def checkHDeclPairSplitCached {md : Mode} (fuel : Nat) (tyPreAnnot valPreAnnot : Bool)
    (isThm : Bool) (ctx : FinalHEnv md) (limit : Nat) (lps : List LevelParam)
    (tyH valH : HExpr md) (cache : CheckCache md) : CacheBoolRes md :=
  let cache := cache.bumpIntern
  if tyPreAnnot then
    checkHDeclTyPostSplitCached fuel valPreAnnot isThm ctx limit lps tyH valH cache
  else if !natListNodupFO lps || !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH then
    .ok false cache
  else
    let ⟨tyOk, c0⟩ := hConstsResolveAtC ctx limit tyH cache
    if !tyOk then .ok false c0
    else
      match annotateCached fuel ctx false 0 tyH c0 with
      | .err => .err
      | .ok tyA c1 =>
        if !hAllLevelParamsDefined lps tyA then .ok false c1
        else checkHDeclTyPostSplitCached fuel valPreAnnot isThm ctx limit lps tyA valH c1

/-- Pure O(binder depth) outer-`∀` syntactic fast-path for `mode = 2` theorem types:
when every domain and the final body of an outer `∀`-telescope has `!HExpr.hasBLP`
(so no inner `lam`/`forallE`/`letE`/`proj`), every outer `∀` binder sits in a `Prop`
theorem type and receives `pw := .ifAllZero []`, skipping Phase-A `annotateCached`. -/
def hThmFastAnnot? {md : Mode} : HExpr md → Option (HExpr md)
  | e@(.forallE _ _ ty body bm) =>
    if HExpr.hasBLP ty then none
    else match hThmFastAnnot? body with
      | none => none
      | some body' =>
        let bm' : BinderMeta := { bm with pw := .ifAllZero [] }
        if pwEqFO bm.pw (.ifAllZero []) && hexprEqFO body body' then
          some e
        else
          some (HExpr.mkForallE ty body' bm')
  | e =>
    if HExpr.hasBLP e then none else some e

/-- Matching O(binder depth) outer-`∀` raw `Expr` mirror of `hThmFastAnnot?`
(zero `hToExprMemo` / `UnliftCache` / `hexprEqFO`). -/
def exprThmFastAnnot {md : Mode} : Expr md → Expr md
  | .forallE ty body bm => .forallE ty (exprThmFastAnnot body) { bm with pw := .ifAllZero [] }
  | e => e

end Ix.Kernel
