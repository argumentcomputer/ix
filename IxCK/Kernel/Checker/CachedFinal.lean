module

public import IxCK.Kernel.Checker.CachedFinalTypes
public import IxCK.Kernel.Checker.FinalCheck
public import IxCK.Kernel.Checker.Indexed

@[expose] public section

/-!
# Pure-`Array` Cached `CoreFinal` Engine & Declaration Checkers (`CachedFinal`)

Additive cached twin of `IxCK/Kernel/Checker/CoreFinal.lean` and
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
  in `IxCK/Kernel/Verify/CachedFinal*.lean` and `IxCK/Kernel/Audit/FinalAudit.lean` using only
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
  | .ctorInfo cv nP nF => some ⟨cv, nP, nF⟩ | _ => none

@[inline] def hCiAsIndInfo? {md : Mode} : HConstInfo md → Option (HIndParts md)
  | .indInfo cv caps => some ⟨cv, caps⟩ | _ => none

@[inline] def hCiAsRecInfo? {md : Mode} : HConstInfo md → Option (HRecParts md)
  | .recInfo cv mI rP rs => some ⟨cv, mI, rP, rs⟩ | _ => none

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
    | some (.ctorInfo _ _ _) => true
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
      | some (.recInfo _ _ _ _) => true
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
    | some (.ctorInfo _ cnP cnF) => Nat.beq sp.argsRev.length (cnP + cnF)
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
  | some (.ctorInfo cvc nP nF) =>
    match hGetAppFn (hPiResult cvc.type) with
    | .const _ _ T _ =>
      if keyEqArr T natName then none
      else
        match ctx.find? T with
        | some (.indInfo cvT caps) =>
          if !caps.eta && !caps.unitlike then
            some ⟨nP + nF, cvc.levelParams.length, cvT.levelParams, caps⟩
          else none
        | _ => none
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
    let args := hGetAppArgs e
    if hExprIsLam v && Nat.beq (HExpr.bvarBound e) 0 then
      let bp := hPeelBetaNever v [] args
      match bp.subsRev with
      | [] =>
        let ⟨r, cache2⟩ := cache1.mkAppNC v args
        (r, cache2)
      | _ :: _ =>
        let ⟨body', cache2⟩ := cache1.instListClosedC bp.expr bp.subsRev 0
        match bp.rest with
        | [] => (body', cache2)
        | _ :: _ =>
          let ⟨r, cache3⟩ := cache2.mkAppNC body' bp.rest
          (r, cache3)
    else
      let ⟨r, cache2⟩ := cache1.mkAppNC v args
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
  | some (.recInfo cv mI rP rules) =>
    let need := mI + 1
    if Nat.ble need argsRev.size && Nat.beq us.length cv.levelParams.length then
      let recArgs := hArrRevPrefixToList argsRev need (argsRev.size - need) []
      some ⟨n, us, cv, mI, rP, rules, recArgs⟩
    else none
  | _ => none

def hRecHead {md : Mode} (ctx : FinalHEnv md) (n : Key md) (us : List Level)
    (argsRev : List (HExpr md)) : Option (HIotaRecHead md) :=
  match ctx.find? n with
  | some (.recInfo cv mI rP rules) =>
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
    | some (.ctorInfo cv _ _) =>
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
      | some (.ctorInfo cvC nP _) =>
        match hExprAsConst? (hGetAppFn (hPiResult cvC.type)) with
        | some hd =>
          match ctx.find? hd.name with
          | some (.indInfo cvT caps) =>
            if rl.k then .k rl cvC nP hd.name
            else if rl.eta then .eta rl cvC hd.name cvT caps
            else if keyEqArr hd.name andName then .andR rl cvC nP
            else .none
          | _ => .none
        | none => .none
      | _ => .none
    | _ => .none

def hStructEtaHead {md : Mode} (ctx : FinalHEnv md) (a wtb : HExpr md) :
    Option (HStructEtaHead md) :=
  let spA := hCollectAppSpineAcc a []
  match hExprAsConst? spA.fn with
  | none => none
  | some hda =>
    match ctx.find? hda.name with
    | some (.ctorInfo cvC nP nF) =>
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
      else if pi && !hExprQuickPair a' b' &&
          proofFastIsYesFO (hProofFastPair ctx a' b') then
        .ok true cache
      else
        let propStep : CacheBoolRes md :=
          if pi && !hExprQuickPair a' b' then propIrrelCached fuel ctx depth a' b' cache
          else .ok false cache
        match propStep with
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
          let args := hArrRevToList sp.argsRev
          if Nat.beq (HExpr.bvarBound e) 0 then
            let bp := hPeelBetaNever sp.fn [] args
            match bp.rest with
            | [] =>
              let ⟨e', c1⟩ := cache.instListClosedC bp.expr bp.subsRev 0
              if hExprIsLam e' then .ok e' c1
              else if hExprNeedsWhnfCore e' then whnfCoreStepCached fuel ctx cheap depth e' c1
              else .ok e' c1
            | _ :: _ =>
              if hExprIsLam bp.expr then
                whnfBetaSpineCached fuel ctx cheap depth bp.expr bp.subsRev bp.rest cache
              else
                let ⟨h', c1⟩ := cache.instListClosedC bp.expr bp.subsRev 0
                let ⟨e', c2⟩ := c1.mkAppNC h' bp.rest
                if hExprNeedsWhnfCore e' then whnfCoreStepCached fuel ctx cheap depth e' c2
                else .ok e' c2
          else whnfBetaSpineCached fuel ctx cheap depth sp.fn [] args cache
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
                if hExprNeedsWhnfCore r then whnfCoreStepCached fuel ctx cheap depth r c1 else .ok r c1
              else
                let ⟨e', c2⟩ := c1.mkAppNArrRevDropC r sp.argsRev need
                whnfCoreStepCached fuel ctx cheap depth e' c2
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
                  | some (.ctorInfo cvC _ _) =>
                    let ctorArity := entry.numParams + entry.numFields
                    let okicStep : CacheBoolRes md :=
                      if hSlotsNever cvC.type ctorArity then .ok true c2
                      else
                        let (ctorTyInst, c2a) := constTyAtH cvC hd.levels c2
                        if hSlotsNever ctorTyInst ctorArity then .ok true c2a
                        else iotaCertsSpineCached fuel ctx depth true ctorTyInst []
                          (hArrRevToList sp.argsRev) c2a
                    match okicStep with
                    | .err => .err
                    | .ok true c3 =>
                      let projOut := sp.argsRev.getD (entry.numFields - 1 - i) HExpr.dummy
                      if hExprNeedsWhnfCore projOut then whnfCoreStepCached fuel ctx cheap depth projOut c3
                      else .ok projOut c3
                    | .ok false c3 => .ok e c3
                  | _ => .ok e c2
                else .ok e c2
termination_by structural fuel => fuel

/-- Top-level memoized `whnfCore` probing `cache.whnfCoreC` at clamped depth `k`.
Gated on O(1) `HExpr.hasLetProj`: when `cheap = true`, terms without projections run the
full cached path directly (`0` cache-split tax on ~72% of terms), and projection-bearing
terms probe full `whnfCoreC` first (100% sound under `RedCacheRel env`) before running
a non-polluting cheap step. -/
def whnfCoreCached {md : Mode} :
    Nat → FinalHEnv md → Bool → Nat → HExpr md → CheckCache md → CacheRes md
  | 0, _, _, _, _, _ => .err
  | fuel + 1, ctx, cheap, depth, e, cache =>
    match e with
    | .sort _ _ _ | .fvar _ _ _ _ | .forallE _ _ _ _ _ | .lam _ _ _ _ _
    | .const _ _ _ _ | .lit _ _ _ => .ok e cache
    | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err
    | .app _ _ _ _ =>
      let canStep : Bool :=
        match hGetAppFn e with
        | .lam _ _ _ _ _ | .proj _ _ _ _ _ | .letE _ _ _ _ _ _ | .bvar _ _ _ => true
        | .const _ _ n _ =>
          match ctx.find? n with
          | some (.recInfo _ _ _ _) => true
          | _ => false
        | _ => false
      if !canStep then .ok e cache
      else
        let effCheap := cheap && hHeadIsProj e
        let k := HExpr.fvarBound e
        if Nat.ble k depth then
          match cache.whnfCoreC.get? e with
          | some hit => .ok hit cache
          | none =>
            match whnfCoreStepCached fuel ctx effCheap k e cache with
            | .err => .err
            | .ok out c1 =>
              if HExpr.fvarBoundLe k out then
                if effCheap || hexprEqFO e out then .ok out c1
                else .ok out (c1.setWhnfCore e out)
              else .err
        else whnfCoreStepCached fuel ctx effCheap depth e cache
    | .proj _ _ _ _ _ =>
      let k := HExpr.fvarBound e
      if Nat.ble k depth then
        match cache.whnfCoreC.get? e with
        | some hit => .ok hit cache
        | none =>
          match whnfCoreStepCached fuel ctx cheap k e cache with
          | .err => .err
          | .ok out c1 =>
            if HExpr.fvarBoundLe k out then
              if cheap || hexprEqFO e out then .ok out c1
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
    | .app _ _ _ _ =>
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

/-- Cached `propIrrel` with 1-pass `hProofFastPair` and O(1) `hTypeSortPW` early reject. -/
def propIrrelCached {md : Mode} :
    Nat → FinalHEnv md → Nat → HExpr md → HExpr md → CheckCache md → CacheBoolRes md
  | 0, _, _, _, _, _ => .err
  | fuel + 1, ctx, depth, a, b, cache =>
    match hProofFastPair ctx a b with
    | .no => .ok false cache
    | .yes => .ok true cache
    | .slow =>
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

/-- Non-inserting weak-head normalizer loop so intermediate delta/Nat steps never
pollute `cache.whnfC` (still probes `whnfC` on intermediate redexes for sharing hits). -/
def whnfLoopCached {md : Mode} :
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
        | some e₂ => whnfLoopCached fuel ctx 0 e₂ c1
        | none => .ok e c1
    | .redex =>
      let k := HExpr.fvarBound e
      let inScope := Nat.ble k depth
      let effDepth := if inScope then k else depth
      let hit? : Option (HExpr md) := if inScope then cache.whnfC.get? e else none
      match hit? with
      | some hit => .ok hit cache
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
            if hExprIsLit e₂ then .ok e₂ c2
            else whnfLoopCached fuel ctx effDepth e₂ c2
          | .ok none c2 =>
            let (uOpt, c2a) := hUnfoldDefinition ctx e₁ c2
            match uOpt with
            | some e₂ => whnfLoopCached fuel ctx effDepth e₂ c2a
            | none => .ok e₁ c2a
termination_by structural fuel => fuel

/-- Top-level memoized `whnf` probing `cache.whnfC` at clamped depth `k`.
Delegates intermediate delta/Nat iterations to `whnfLoopCached` so only the top-level
entry `e ↦ out` (when changed) is inserted into `whnfC`. -/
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
          match whnfLoopCached fuel ctx 0 e₂ c1 with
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
                match whnfLoopCached fuel ctx k e₂ c2 with
                | .err => .err
                | .ok out c3 =>
                  if HExpr.fvarBoundLe k out then
                    .ok out (c3.setWhnf e out)
                  else .err
            | .ok none c2 =>
              let (uOpt, c2a) := hUnfoldDefinition ctx e₁ c2
              match uOpt with
              | some e₂ =>
                match whnfLoopCached fuel ctx k e₂ c2a with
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
      else whnfLoopCached fuel ctx depth e cache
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
      | some (.recInfo cv _ _ _) =>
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
    | .app _ _ _ _ =>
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
  let natOk := ctx.natLitSupportedAt limit
  let strOk := ctx.strLitSupportedAt limit
  if hIsSmallMeta e.metaW then ⟨hConstsResolveAtFlags ctx limit natOk strOk e, c⟩
  else
    match c with
    | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
      match hConstsResolveAtMemoGo ctx limit 0 natOk strOk e sm.bump with
      | ⟨ok, sm'⟩ => ⟨ok, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic⟩⟩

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
  | .recInfo cv _ _ _ =>
    match cv.name with
    | .aux T (.projFn _) => (ctx.indexedFind? limit T).isNone
    | _ => true
  | _ => true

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
       | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false) &&
    (match ctx.indexedFind? limit iffIntroName with
     | none => false
     | some ci =>
       match ci with
       | .ctorInfo cvIi nP nF =>
         Nat.beq nP 2 && Nat.beq nF 2 &&
           constantValMatchesPinFO cvIi.toConstantVal iffIntroA.toConstantVal
       | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
       | .indInfo _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false) &&
    (match ctx.indexedFind? limit iffRecName with
     | none => false
     | some ci =>
       match ci with
       | .recInfo cvIr mI rP _ =>
         Nat.beq mI 4 && Nat.beq rP 4 &&
           constantValMatchesPinFO cvIr.toConstantVal iffRecA.toConstantVal
       | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
       | .indInfo _ _ => false | .ctorInfo _ _ _ => false | .projInfo _ => false) &&
    constantValMatchesPinFO cvA propextA
  else if keyEqArr cvA.name choiceName then
    (match ctx.indexedFind? limit nonemptyName with
     | none => false
     | some ci =>
       match ci with
       | .indInfo cvN _ => constantValMatchesPinFO cvN.toConstantVal nonemptyA.toConstantVal
       | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
       | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false) &&
    (match ctx.indexedFind? limit nonemptyIntroName with
     | none => false
     | some ci =>
       match ci with
       | .ctorInfo cvNi nP nF =>
         Nat.beq nP 1 && Nat.beq nF 1 &&
           constantValMatchesPinFO cvNi.toConstantVal nonemptyIntroA.toConstantVal
       | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
       | .indInfo _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false) &&
    (match ctx.indexedFind? limit nonemptyRecName with
     | none => false
     | some ci =>
       match ci with
       | .recInfo cvNr mI rP _ =>
         Nat.beq mI 3 && Nat.beq rP 3 &&
           constantValMatchesPinFO cvNr.toConstantVal nonemptyRecA.toConstantVal
       | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
       | .indInfo _ _ => false | .ctorInfo _ _ _ => false | .projInfo _ => false) &&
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
    | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false

def hAllNatOpDefsEmpty {md : Mode} (ctx : FinalHEnv md) (limit : Nat) : List (Key md) → Bool
  | [] => true
  | n :: rest =>
    (match ctx.indexedFind? limit n with
     | none => false
     | some ci =>
       match ci with
       | .defnInfo cv _ _ => cv.levelParams.isEmpty
       | .axiomInfo _ => false | .thmInfo _ _ => false | .indInfo _ _ => false
       | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false) &&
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

/-- O(1) shallow tag/param hash for `Level` (zero recursion; uses `mixHash`). -/
def levelShallowHash : Level → UInt64
  | .zero => (17 : UInt64)
  | .succ _ => (19 : UInt64)
  | .max _ _ => (23 : UInt64)
  | .imax _ _ => (29 : UInt64)
  | .param n => mixHash (31 : UInt64) (UInt64.ofNat n)

/-- Depth-0 O(1) structural hash for raw `Expr md` (never walks `.fvar` type annotations). -/
def exprShallowHash0 {md : Mode} : Expr md → UInt64
  | .bvar i => mixHash (3 : UInt64) (UInt64.ofNat i)
  | .fvar idx _ => mixHash (5 : UInt64) (UInt64.ofNat idx)
  | .sort u => mixHash (7 : UInt64) (levelShallowHash u)
  | .const n us =>
    let uh := match us with
      | [] => (13 : UInt64)
      | u :: _ => levelShallowHash u
    mixHash (11 : UInt64) (mixHash (hHashKey n) uh)
  | .lit (.natVal n) => mixHash (31 : UInt64) (UInt64.ofNat n)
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
  | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
    let (h, lc1, ic1) := hOfExprMemoIC e lc ic
    (h, lc1, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic1⟩)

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

@[inline] def get? {md : Mode} (c : UnliftCache md) (e : HExpr md) : Option (Expr md) :=
  let h := hNonZeroHash32 (e.hash ||| (0 : UInt64))
  let base := ((h &&& c.mask) &&& (0xfffffffc : UInt32)).toNat
  let i0 := base
  if c.hashes.getD i0 (0 : UInt32) == h && hexprEqFO (c.keys.getD i0 HExpr.dummy) e then
    some (c.vals.getD i0 (.bvar 0))
  else
    let i1 := base + 1
    if c.hashes.getD i1 (0 : UInt32) == h && hexprEqFO (c.keys.getD i1 HExpr.dummy) e then
      some (c.vals.getD i1 (.bvar 0))
    else
      let i2 := base + 2
      if c.hashes.getD i2 (0 : UInt32) == h && hexprEqFO (c.keys.getD i2 HExpr.dummy) e then
        some (c.vals.getD i2 (.bvar 0))
      else
        let i3 := base + 3
        if c.hashes.getD i3 (0 : UInt32) == h && hexprEqFO (c.keys.getD i3 HExpr.dummy) e then
          some (c.vals.getD i3 (.bvar 0))
        else none

@[inline] def set {md : Mode} (c : UnliftCache md) (e : HExpr md) (v : Expr md) : UnliftCache md :=
  let h := hNonZeroHash32 (e.hash ||| (0 : UInt64))
  match c with
  | ⟨hs, ks, vs, m, clk⟩ =>
    let base := ((h &&& m) &&& (0xfffffffc : UInt32)).toNat
    let i0 := base
    let h0 := hs.getD i0 (0 : UInt32)
    let idx :=
      if h0 == (0 : UInt32) || (h0 == h && hexprEqFO (ks.getD i0 HExpr.dummy) e) then i0
      else
        let i1 := base + 1
        let h1 := hs.getD i1 (0 : UInt32)
        if h1 == (0 : UInt32) || (h1 == h && hexprEqFO (ks.getD i1 HExpr.dummy) e) then i1
        else
          let i2 := base + 2
          let h2 := hs.getD i2 (0 : UInt32)
          if h2 == (0 : UInt32) || (h2 == h && hexprEqFO (ks.getD i2 HExpr.dummy) e) then i2
          else
            let i3 := base + 3
            let h3 := hs.getD i3 (0 : UInt32)
            if h3 == (0 : UInt32) || (h3 == h && hexprEqFO (ks.getD i3 HExpr.dummy) e) then i3
            else base + (clk &&& (3 : UInt32)).toNat
    ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), ks.setIfInBounds idx e, vs.setIfInBounds idx v, m, clk + (1 : UInt32)⟩

end UnliftCache

/-- DAG-memoized `HExpr → Expr` unlifting (structurally recursive on `e`). -/
def hToExprMemo {md : Mode} : HExpr md → UnliftCache md → Expr md × UnliftCache md
  | .bvar _ _ i, uc => (.bvar i, uc)
  | .sort _ _ u, uc => (.sort u, uc)
  | .const _ _ n us, uc => (.const n us, uc)
  | .lit _ _ l, uc => (.lit l, uc)
  | e@(.fvar _ _ idx ty), uc =>
    match uc.get? e with
    | some r => (r, uc)
    | none =>
      let (rt, uc1) := hToExprMemo ty uc
      let res := .fvar idx rt
      (res, uc1.set e res)
  | e@(.app _ _ f a), uc =>
    match uc.get? e with
    | some r => (r, uc)
    | none =>
      let (rf, uc1) := hToExprMemo f uc
      let (ra, uc2) := hToExprMemo a uc1
      let res := .app rf ra
      (res, uc2.set e res)
  | e@(.lam _ _ ty b bm), uc =>
    match uc.get? e with
    | some r => (r, uc)
    | none =>
      let (rt, uc1) := hToExprMemo ty uc
      let (rb, uc2) := hToExprMemo b uc1
      let res := .lam rt rb bm
      (res, uc2.set e res)
  | e@(.forallE _ _ ty b bm), uc =>
    match uc.get? e with
    | some r => (r, uc)
    | none =>
      let (rt, uc1) := hToExprMemo ty uc
      let (rb, uc2) := hToExprMemo b uc1
      let res := .forallE rt rb bm
      (res, uc2.set e res)
  | e@(.letE _ _ ty v b lm), uc =>
    match uc.get? e with
    | some r => (r, uc)
    | none =>
      let (rt, uc1) := hToExprMemo ty uc
      let (rv, uc2) := hToExprMemo v uc1
      let (rb, uc3) := hToExprMemo b uc2
      let res := .letE rt rv rb lm
      (res, uc3.set e res)
  | e@(.proj _ _ s i sub), uc =>
    match uc.get? e with
    | some r => (r, uc)
    | none =>
      let (rs, uc1) := hToExprMemo sub uc
      let res := .proj s i rs
      (res, uc1.set e res)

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
    (.ctorInfo ⟨cv.name, cv.levelParams, t⟩ nP nF, lc1)
  | .recInfo cv mI rP rules =>
    let (t, lc1) := hOfExprMemo cv.type lc
    let (rs, lc2) := hLiftRecRulesMemo rules lc1
    (.recInfo ⟨cv.name, cv.levelParams, t⟩ mI rP rs, lc2)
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

/-- Check a `ConstantVal` header against `(ctx, limit, cache, lc, uc)` using `CachedFinal`. -/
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
      | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
        match hConstsResolveShapeMemoGo ctx limit 0 formers tyH sm.bump with
        | ⟨false, sm1⟩ =>
          (false, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm1, ic⟩, lc1)
        | ⟨true, sm1⟩ =>
          hIndShapeBlockResolveC ctx limit formers rest
            ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm1, ic⟩ lc1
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

/-! ## O(block size) inductive checking over persistent `FinalTrie` (zero `mkTrieOfEnv`, zero `env.consts` scans!) -/

def overlaySumCtors {md : Mode} (nP : Nat) :
    List (ConstantVal md × Nat) → FinalTrie md → List (ConstantInfo md) →
    FinalTrie md × List (ConstantInfo md)
  | [], trie, added => (trie, added)
  | c :: cs, trie, added =>
    let ci : ConstantInfo md := .ctorInfo c.1 nP c.2
    overlaySumCtors nP cs (trie.overlay ci) (ci :: added)

def checkSumIndTrie {md : Mode} (trie : FinalTrie md) (p : InductiveShape md) (isRec : Bool)
    (natOps : Bool := true) :
    SilentM md (FinalTrie md × ConstantInfo md × ConstantVal md × InductiveShape md) :=
  match checkConstantValFast trie p.cvT natOps with
  | .error _ => .error ()
  | .ok cvTa₀ =>
    match checkSumTeleFast trie p.cvT (p.nP + p.nIdx) cvTa₀ natOps with
    | .error _ => .error ()
    | .ok (cvTa, s) =>
      match stripPisFO (p.nP + p.nIdx) cvTa.type with
      | none => .error ()
      | some (_, tbody) =>
        if exprEqFO tbody (Expr.sort s) then
          let p' := inductiveShapeWithSortFO p s
          let ci : ConstantInfo md := .indInfo cvTa (nativeCapsAtFO p' isRec)
          .ok (trie.overlay ci, ci, cvTa, p')
        else .error ()

def checkNativeRecTrie {md : Mode} (trie : FinalTrie md) (p : NativeParts md)
    (cvTa : ConstantVal md) (ctorsA : List (ConstantVal md × Nat))
    (natOps : Bool := true) : SilentM md (ConstantVal md × List (Expr md)) :=
  if nativeRecLpsOkFO p.toInductiveShape then
    if p.recPinned then
      match checkConstantValFast trie p.cvR natOps with
      | .error _ => .error ()
      | .ok cvRi =>
        let T := p.cvT.name
        let lps := p.cvT.levelParams
        let ctors := nativeCtors4FO ctorsA p.kinds
        match structRecTyRFast T lps p.elim p.large p.nP p.nIdx cvTa.type ctors with
        | none => .error ()
        | some recTy =>
          if exprAllLevelParamsDefinedFO p.cvR.levelParams recTy && constsResolveIdx trie 0 recTy &&
              looseBVarsBoundedFO 0 recTy && !hasFvarFO recTy then
            match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 recTy with
            | .error _ => .error ()
            | .ok sty =>
              match ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 sty with
              | .error _ => .error ()
              | .ok _ =>
                match isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 cvRi.type recTy with
                | .error _ => .error ()
                | .ok b =>
                  if b then
                    let cvRa : ConstantVal md := ⟨p.cvR.name, p.cvR.levelParams, recTy⟩
                    match checkNativeRulesFast (trie.overlay (.recInfo cvRa p.majorIdx p.rulePrefix []))
                        p.cvR.levelParams T lps p.elim p.large p.nP p.nIdx
                        cvTa.type ctors p.cvR.name (levelParamsToLevels p.cvR.levelParams)
                        ctors.length 0 with
                    | .error _ => .error ()
                    | .ok rhss => .ok (cvRa, rhss)
                  else .error ()
          else .error ()
    else .error ()
  else .error ()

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

def checkNativeTableTrie {md : Mode} (trie : FinalTrie md) (p : NativeParts md)
    (ctorsA : List (ConstantVal md × Nat)) (sortss : List (List Level))
    (added : List (ConstantInfo md)) : SilentM md (List (ConstantInfo md)) :=
  match ctorsA with
  | [cA] =>
    match sortss with
    | [sorts] =>
      if Nat.beq p.nIdx 0 then
        checkStructProjTableTrie trie p.cvT.name cA.1.name p.cvT.levelParams p.nP cA.2 p.resSort
          (structProjGuardsFO cA.1.type p.nP cA.2 sorts) 1 cA.1 added
      else .ok added
    | _ => .ok added
  | _ => .ok added

structure NativeTriePass (md : Mode) where
  trie₁  : FinalTrie md
  indCi  : ConstantInfo md
  cvTa   : ConstantVal md
  p      : NativeParts md
  ctorsA : List (ConstantVal md × Nat)
  sortss : List (List Level)

def checkNativePassTrie {md : Mode} (trie₀ : FinalTrie md) (p₀ : NativeParts md)
    (isRec : Bool) (natOps : Bool := true) : SilentM md (NativeTriePass md × Bool) :=
  match checkSumIndTrie trie₀ p₀.toInductiveShape isRec natOps with
  | .error _ => .error ()
  | .ok (trie₁, indCi, cvTa, p₁) =>
    let pC := p₀.complete p₁
    match checkSumCtorsFast trie₁ trie₁ pC.cvT.name pC.cvT.levelParams pC.nP
        pC.nIdx pC.resSort pC.isProp pC.large cvTa natOps pC.ctors with
    | .error _ => .error ()
    | .ok (ctorsA, sortss) =>
      match classifyFixKindsFast pC.cvT.name pC.cvT.levelParams pC.nP pC.nIdx ctorsA with
      | .error _ => .error ()
      | .ok kinds =>
        let p := pC.withKinds kinds
        .ok (⟨trie₁, indCi, cvTa, p, ctorsA, sortss⟩, indCapsEqFO (nativeCapsFO p) (nativeCapsAtFO p₁ isRec))

def checkNativeTailTrie {md : Mode} (trie₀ : FinalTrie md) (q : NativeTriePass md)
    (natOps : Bool := true) : SilentM md (List (ConstantInfo md)) :=
  let p := q.p
  if p.large && !p.resSort.isNeverZero && decide (2 ≤ p.ctors.length) then .error ()
  else
    match openPisAtFvarsFO (p.nP + p.nIdx) q.cvTa.type 0 with
    | none => .error ()
    | some tq =>
      match checkStructFieldSortsIFast q.trie₁ true false p.resSort p.nP
          (tq.1.drop p.nP) [] natOps p.nIdx with
      | .error _ => .error ()
      | .ok _ =>
        if !nativeFieldsOkIdx trie₀ p.cvT.name p.cvT.levelParams p.nP p.nIdx q.ctorsA p.kinds then
          .error ()
        else if !nativeRulesOkFast p.cvR.name (levelParamsToLevels p.cvR.levelParams) .never
            p.nP p.ctors.length q.ctorsA p.kinds p.rhss p.cvR.type then
          .error ()
        else
          let (trie₂, added₂) := overlaySumCtors p.nP q.ctorsA q.trie₁ [q.indCi]
          match checkNativeRecTrie trie₂ p q.cvTa q.ctorsA natOps with
          | .error _ => .error ()
          | .ok (cvRa, rhss) =>
            if !allRecRulePlain cvRa.type p.majorIdx p.rulePrefix p.nP q.ctorsA then .error ()
            else
              let recCi : ConstantInfo md :=
                .recInfo cvRa p.majorIdx p.rulePrefix
                  (sumRulesIdx trie₂ cvRa.name p.nP p.majorIdx p.rulePrefix cvRa.type q.ctorsA rhss)
              checkNativeTableTrie (trie₂.overlay recCi) p q.ctorsA q.sortss (recCi :: added₂)

/-- O(block size) twin of `checkNativeFast` using an incrementally maintained `FinalTrie`.
Returns the newest-first list `added` of checked constants (`env'.consts = added ++ env.consts`). -/
def checkNativeWithTrie {md : Mode} (trie₀ : FinalTrie md) (p₀ : NativeParts md)
    (natOps : Bool := true) : SilentM md (List (ConstantInfo md)) :=
  if !keysNodupFO (mapCtorNames p₀.ctors) then .error ()
  else
    match checkNativePassTrie trie₀ p₀ (nativeRawRecFO p₀) natOps with
    | .error _ => .error ()
    | .ok (q, settled) =>
      if settled then checkNativeTailTrie trie₀ q natOps
      else
        match checkNativePassTrie trie₀ p₀ (nativeIsRecFO q.p.kinds) natOps with
        | .error _ => .error ()
        | .ok (q', settled') =>
          if settled' then checkNativeTailTrie trie₀ q' natOps
          else .error ()

def checkIndMemberTrie {md : Mode} (blockNames : List (Key md)) (caps : IndCaps md)
    (trie : FinalTrie md) (added : List (ConstantInfo md)) (ci : ConstantInfo md)
    (natOps : Bool := true) : SilentM md (FinalTrie md × List (ConstantInfo md)) :=
  match checkMemberValFast blockNames trie ci.toConstantVal natOps with
  | .error _ => .error ()
  | .ok cvA =>
    match ci with
    | .indInfo _ _ =>
      let ci' : ConstantInfo md := .indInfo cvA caps
      .ok (trie.overlay ci', ci' :: added)
    | .ctorInfo _ nP nF =>
      let ci' : ConstantInfo md := .ctorInfo cvA nP nF
      .ok (trie.overlay ci', ci' :: added)
    | .axiomInfo _ => .error () | .defnInfo _ _ _ => .error () | .thmInfo _ _ => .error ()
    | .recInfo _ _ _ _ => .error () | .projInfo _ => .error ()

def checkIndMembersTrie {md : Mode} (blockNames : List (Key md)) (caps : IndCaps md)
    (natOps : Bool := true) :
    FinalTrie md → List (ConstantInfo md) → List (ConstantInfo md) →
    SilentM md (FinalTrie md × List (ConstantInfo md))
  | trie, added, [] => .ok (trie, added)
  | trie, added, ci :: rest =>
    match checkIndMemberTrie blockNames caps trie added ci natOps with
    | .error _ => .error ()
    | .ok (trie', added') => checkIndMembersTrie blockNames caps natOps trie' added' rest

def provisionRecsTrie {md : Mode} (blockNames : List (Key md)) (natOps : Bool := true) :
    FinalTrie md → List (ConstantInfo md) →
    SilentM md (FinalTrie md × List (ConstantVal md × Nat × Nat × List (RecRule md)))
  | trieAcc, [] => .ok (trieAcc, [])
  | trieAcc, ci :: rest =>
    match ci with
    | .recInfo _ mI rP rules =>
      match checkMemberValFast blockNames trieAcc ci.toConstantVal natOps with
      | .error _ => .error ()
      | .ok cvA =>
        match provisionRecsTrie blockNames natOps
            (trieAcc.overlay (.recInfo cvA mI rP [])) rest with
        | .error _ => .error ()
        | .ok (trieSelf, others) => .ok (trieSelf, (cvA, mI, rP, rules) :: others)
    | .axiomInfo _ => .error () | .defnInfo _ _ _ => .error () | .thmInfo _ _ => .error ()
    | .indInfo _ _ => .error () | .ctorInfo _ _ _ => .error () | .projInfo _ => .error ()

def installModeledRecsTrie {md : Mode} (trie₂ trieSelf : FinalTrie md)
    (blockNames : List (Key md)) (natOps : Bool := true) :
    List (ConstantInfo md) → List (ConstantVal md × Nat × Nat × List (RecRule md)) →
    SilentM md (List (ConstantInfo md))
  | added, [] => .ok added
  | added, c :: rest =>
    match checkIotaRulesFast trie₂ trieSelf blockNames c.1.name
        c.1.levelParams c.1.type c.2.1 c.2.2.1 natOps 0 c.2.2.2 with
    | .error _ => .error ()
    | .ok rules' =>
      installModeledRecsTrie trie₂ trieSelf blockNames natOps
        (.recInfo c.1 c.2.1 c.2.2.1 rules' :: added) rest

/-- O(block size) twin of `checkModeledFO` using an incrementally maintained `FinalTrie`.
Returns the newest-first list `added` of checked constants (`env'.consts = added ++ env.consts`). -/
def checkModeledWithTrie {md : Mode} (trie₀ : FinalTrie md) (block : List (ConstantInfo md))
    (natOps : Bool := true) : SilentM md (List (ConstantInfo md)) :=
  let recs := filterRecs block
  let nonrecs := filterNonRecs block
  if !recsFormSuffixFO block then .error ()
  else
    let blockNames := mapConstNames block
    match checkIndMembersTrie blockNames {} natOps trie₀ [] nonrecs with
    | .error _ => .error ()
    | .ok (trie₂, added₂) =>
      match recs with
      | [] => .ok added₂
      | _ :: _ =>
        if !optIsEqAFO (indexedFind? trie₂ 0 eqName) then .error ()
        else
          match provisionRecsTrie blockNames natOps trie₂ recs with
          | .error _ => .error ()
          | .ok (trieSelf, checked) =>
            installModeledRecsTrie trie₂ trieSelf blockNames natOps added₂ checked

def overlayListChrono {md : Mode} : FinalTrie md → List (ConstantInfo md) → FinalTrie md
  | trie, [] => trie
  | trie, ci :: rest => overlayListChrono (trie.overlay ci) rest

/-! ## Mode 1: Immortal Phase-A `FinalHEnv` + Phase-B warm-cache batch checking -/

/-- State threaded through `checkDeclCachedFinal` / `checkDeclsCachedFinalBatch`.
`ctx` is read-only after prelude capability flags settle (`mprotect(PROT_READ)` safe!).
`indTrie` is a persistent O(1)-overlay `FinalTrie` agreeing with `env`, eliminating `mkTrieOfEnv`. -/
structure CachedCheckState (md : Mode) where
  ctx     : FinalHEnv md
  limit   : Nat
  env     : Env md
  indTrie : FinalTrie md := KeyTrie.empty
  cache   : CheckCache md
  lc      : LiftCache md := LiftCache.empty 16384
  uc      : UnliftCache md := UnliftCache.empty 16384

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
  | ⟨ctx, limit, env, indTrie, cache, lc, uc⟩ =>
    let res : SilentM md (Nat × Env md × FinalTrie md) :=
      if basisKindIsQuotFO kind then
        if hOptIsEqA (ctx.indexedFind? limit eqName) then
          installBasisListH ctx (limit, env, indTrie) kind.declsA
        else .error ()
      else installBasisListH ctx (limit, env, indTrie) kind.declsA
    match res with
    | .error _ => .error ()
    | .ok (limit', env', indTrie') =>
      .ok ⟨ctx.refreshCaps limit', limit', env', indTrie', cache, lc, uc⟩

/-- Check one declaration against immortal read-only `st.ctx` (`FinalHEnv`) while keeping
thread-local `st.cache` warm across declarations. -/
def checkDeclCachedFinal {md : Mode} (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (st : CachedCheckState md) (d : Declaration md) : SilentM md (CachedCheckState md) :=
  if !declAnchorOkFO d then .error ()
  else
  match st with
  | ⟨ctx, limit, env, indTrie, cache, lc, uc⟩ =>
  let cache := cache.bumpIntern
  match d with
  | .defnDecl cv value hint =>
    if keyIsCompilerTrustFO cv.name then .error ()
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
                        | .ok c6 => .ok ⟨ctx2, limit2, env2, indTrie2, c6, lc2, uc2⟩
                        | .error _ => .error ()
                      else .ok ⟨ctx2, limit2, env2, indTrie2, c5, lc2, uc2⟩
                | _ => .error ()
  | .thmDecl cv value =>
    if keyIsCompilerTrustFO cv.name then .error ()
    else
      match checkConstantValCached fuel preAnnotated ctx limit cv cache lc uc with
      | .error _ => .error ()
      | .ok ⟨cv', tyH', c1, lc1, uc1⟩ =>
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
                               indTrie.overlay ci, c6, lc2, uc2⟩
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
            | .ok ⟨_, _, c1, lc2, uc1⟩ => .ok ⟨ctx, limit, env, indTrie, c1, lc2, uc1⟩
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
                         indTrie.overlay ci, c4, lc2, uc1⟩
                  | none => .error ()
                | _ => .error ()
  | .axiomDecl cv =>
    if keyEqArr cv.name quotSoundName then
      if quotSoundAxiomCanonEqFO cv then .ok ⟨ctx, limit, env, indTrie, cache, lc, uc⟩ else .error ()
    else if keyIsCompilerTrustAxiomFO cv.name then
      if (anchorMismatch?FO cv).isNone then
        if (ctx.indexedFind? limit cv.name).isSome then .error ()
        else if keyIsTrustCompilerFO cv.name then
          match checkConstantValCached fuel preAnnotated ctx limit cv cache lc uc with
          | .ok ⟨_, _, c1, lc1, uc1⟩ => .ok ⟨ctx, limit, env, indTrie, c1, lc1, uc1⟩
          | .error _ => .error ()
        else if !natListNodupFO cv.levelParams then .error ()
        else
          let (tyH, lc1) := hOfExprMemo cv.type lc
          if !HExpr.looseBVarsBounded 0 tyH then .error ()
          else if HExpr.hasFvar tyH then .error ()
          else if !hAllLevelParamsDefined cv.levelParams tyH then .error ()
          else .ok ⟨ctx, limit, env, indTrie, cache, lc1, uc⟩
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
                 indTrie.overlay ci, c1, lc1, uc1⟩
          | none => .error ()
        else if keyEqArr cvA.name propextName || keyEqArr cvA.name choiceName then .error ()
        else if keyEqArr cvA.name sorryAxName then .ok ⟨ctx, limit, env, indTrie, c1, lc1, uc1⟩
        else .error ()
  | .basisDecl kind => checkBasisDeclCached ⟨ctx, limit, env, indTrie, cache, lc, uc⟩ kind
  | .indDecl block nP =>
    let (shapeOk, cache0, lc0) := hIndShapeOkC ctx limit block cache lc
    if !shapeOk then .error ()
    else
      match basisPinHitFO block with
      | some kind => checkBasisDeclCached ⟨ctx, limit, env, indTrie, cache0, lc0, uc⟩ kind
      | none =>
        if indParamsOkFO nP block then
          let res : SilentM md (List (ConstantInfo md)) :=
            match nativeParts?FO nP block with
            | some p =>
              if (ctx.indexedFind? limit (auxKey p.cvT.name .model)).isSome then
                checkModeledWithTrie indTrie block ctx.natOps
              else checkNativeWithTrie indTrie p ctx.natOps
            | none => checkModeledWithTrie indTrie block ctx.natOps
          match res with
          | .error _ => .error ()
          | .ok added =>
            if !hAddedNoBackAux ctx limit added then .error ()
            else
              match hSlotAdvanceRev? ctx limit added with
              | some limit' =>
                if hAddedRecCtorsOk ctx limit' added then
                  let indTrie' := overlayListChrono indTrie added.reverse
                  .ok ⟨ctx.refreshCaps limit', limit', ⟨added ++ env.consts⟩, indTrie', cache0, lc0, uc⟩
                else .error ()
              | none => .error ()
        else .error ()
  | .quotDecl k cv =>
    if quotPinHitFO k cv then
      match k with
      | .type => checkBasisDeclCached ⟨ctx, limit, env, indTrie, cache, lc, uc⟩ .quotK
      | .ctor | .lift | .ind | .sound => .ok ⟨ctx, limit, env, indTrie, cache, lc, uc⟩
    else .error ()

/-- Phase-B batch loop checking `ds` sequentially against immortal `st.ctx`, keeping
`st.cache` warm across all declarations in the batch (zero cache resets!). -/
def checkDeclsCachedFinalBatch {md : Mode} (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md) :
    CachedCheckState md → List (Declaration md) → SilentM md (CachedCheckState md)
  | st, [] => .ok st
  | st, d :: ds =>
    match checkDeclCachedFinal fuel preAnnotated ev st d with
    | .error _ => .error ()
    | .ok st' => checkDeclsCachedFinalBatch fuel preAnnotated ev st' ds

/-- Compositional frontier shard-immutable cached checker (exact twin of `checkDeclsTrieFinalFrom`). -/
def checkDeclsCachedFinalFrom {md : Mode} (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (env₀ : Env md) (plannedNew : List (ConstantInfo md)) (ds : List (Declaration md)) :
    SilentM md (Env md) :=
  let lim0 := env₀.consts.length
  if Nat.ble 1073741800 (lim0 + plannedNew.length) then .error ()
  else
  let (ctx0, lc0) := hOfEnvAndPlanned (!listHasNatOpRoleFO env₀.consts) env₀ plannedNew
  if !hAddedRecCtorsOk ctx0 lim0 env₀.consts then .error ()
  else
    let st0 : CachedCheckState md :=
      ⟨ctx0, lim0, env₀, mkTrieOfEnv env₀, CheckCache.empty, lc0, UnliftCache.empty⟩
    match checkDeclsCachedFinalBatch fuel preAnnotated ev st0 ds with
    | .error _ => .error ()
    | .ok st' =>
      if Nat.beq st'.limit (lim0 + plannedNew.length) then .ok st'.env else .error ()

/-- Full-proof shard-immutable cached checker from `Env.empty` (exact twin of `checkDeclsTrieFinal`). -/
def checkDeclsCachedFinal {md : Mode} (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (planned : List (ConstantInfo md)) (ds : List (Declaration md)) : SilentM md (Env md) :=
  checkDeclsCachedFinalFrom fuel preAnnotated ev Env.empty planned ds

/-! ## Zero-`exprMetaFO` direct `Expr` helpers for Phase-A inductive checking

`SubstFast` guards every node with `exprMetaFO`, which descends into `.fvar idx ty` type
annotations and becomes exponential on dependent multi-field telescopes without global
pointer memoization. The direct helpers below skip `.fvar` in O(1), match the kernel
`Expr` spec identically, and implement `openPisAtFvarsDirect` as a single bulk pass. -/

def exprInst1Direct {md : Mode} (v : Expr md) (d : Nat) : Expr md → Expr md
  | .bvar i =>
    if Nat.beq i d then v
    else if Nat.blt d i then .bvar (i - 1)
    else .bvar i
  | e@(.fvar _ _) => e
  | e@(.sort _) => e
  | e@(.const _ _) => e
  | .app f a => .app (exprInst1Direct v d f) (exprInst1Direct v d a)
  | .lam ty body bm => .lam (exprInst1Direct v d ty) (exprInst1Direct v (d + 1) body) bm
  | .forallE ty body bm => .forallE (exprInst1Direct v d ty) (exprInst1Direct v (d + 1) body) bm
  | .letE ty val body lm =>
    .letE (exprInst1Direct v d ty) (exprInst1Direct v d val) (exprInst1Direct v (d + 1) body) lm
  | e@(.lit _) => e
  | .proj s i sub => .proj s i (exprInst1Direct v d sub)

def exprInstListClosedDirect {md : Mode} (vs : List (Expr md)) (nVs : Nat) (d : Nat) :
    Expr md → Expr md
  | .bvar i =>
    if Nat.blt i d then .bvar i
    else
      match listNthExpr? vs (i - d) with
      | some v => v
      | none => .bvar (i - nVs)
  | e@(.fvar _ _) => e
  | e@(.sort _) => e
  | e@(.const _ _) => e
  | .app f a => .app (exprInstListClosedDirect vs nVs d f) (exprInstListClosedDirect vs nVs d a)
  | .lam ty body bm =>
    .lam (exprInstListClosedDirect vs nVs d ty) (exprInstListClosedDirect vs nVs (d + 1) body) bm
  | .forallE ty body bm =>
    .forallE (exprInstListClosedDirect vs nVs d ty)
      (exprInstListClosedDirect vs nVs (d + 1) body) bm
  | .letE ty val body lm =>
    .letE (exprInstListClosedDirect vs nVs d ty) (exprInstListClosedDirect vs nVs d val)
      (exprInstListClosedDirect vs nVs (d + 1) body) lm
  | e@(.lit _) => e
  | .proj s i sub => .proj s i (exprInstListClosedDirect vs nVs d sub)

def exprLiftGoDirect {md : Mode} (amount : Nat) (c : Nat) : Expr md → Expr md
  | .bvar i => if Nat.ble c i then .bvar (i + amount) else .bvar i
  | e@(.fvar _ _) => e
  | e@(.sort _) => e
  | e@(.const _ _) => e
  | .app f a => .app (exprLiftGoDirect amount c f) (exprLiftGoDirect amount c a)
  | .lam ty body bm => .lam (exprLiftGoDirect amount c ty) (exprLiftGoDirect amount (c + 1) body) bm
  | .forallE ty body bm =>
    .forallE (exprLiftGoDirect amount c ty) (exprLiftGoDirect amount (c + 1) body) bm
  | .letE ty val body lm =>
    .letE (exprLiftGoDirect amount c ty) (exprLiftGoDirect amount c val)
      (exprLiftGoDirect amount (c + 1) body) lm
  | e@(.lit _) => e
  | .proj s i sub => .proj s i (exprLiftGoDirect amount c sub)

@[inline] def exprLiftDirect {md : Mode} (amount c : Nat) (e : Expr md) : Expr md :=
  if Nat.beq amount 0 then e else exprLiftGoDirect amount c e

def mapLiftLooseBVarsDirect {md : Mode} (amount cutoff : Nat) : List (Expr md) → List (Expr md)
  | [] => []
  | e :: rest => exprLiftDirect amount cutoff e :: mapLiftLooseBVarsDirect amount cutoff rest

def exprInst1LiftDirect {md : Mode} (v : Expr md) (d : Nat) : Expr md → Expr md
  | .bvar i =>
    if Nat.beq i d then exprLiftDirect d 0 v
    else if Nat.blt d i then .bvar (i - 1)
    else .bvar i
  | e@(.fvar _ _) => e
  | e@(.sort _) => e
  | e@(.const _ _) => e
  | .app f a => .app (exprInst1LiftDirect v d f) (exprInst1LiftDirect v d a)
  | .lam ty body bm => .lam (exprInst1LiftDirect v d ty) (exprInst1LiftDirect v (d + 1) body) bm
  | .forallE ty body bm =>
    .forallE (exprInst1LiftDirect v d ty) (exprInst1LiftDirect v (d + 1) body) bm
  | .letE ty val body lm =>
    .letE (exprInst1LiftDirect v d ty) (exprInst1LiftDirect v d val)
      (exprInst1LiftDirect v (d + 1) body) lm
  | e@(.lit _) => e
  | .proj s i sub => .proj s i (exprInst1LiftDirect v d sub)

def exprAbstract1Direct {md : Mode} (d k : Nat) : Expr md → Expr md
  | e@(.bvar _) => e
  | e@(.fvar idx _) => if Nat.beq idx d then .bvar k else e
  | e@(.sort _) => e
  | e@(.const _ _) => e
  | .app f a => .app (exprAbstract1Direct d k f) (exprAbstract1Direct d k a)
  | .lam ty body bm => .lam (exprAbstract1Direct d k ty) (exprAbstract1Direct d (k + 1) body) bm
  | .forallE ty body bm =>
    .forallE (exprAbstract1Direct d k ty) (exprAbstract1Direct d (k + 1) body) bm
  | .letE ty val body lm =>
    .letE (exprAbstract1Direct d k ty) (exprAbstract1Direct d k val)
      (exprAbstract1Direct d (k + 1) body) lm
  | e@(.lit _) => e
  | .proj s i sub => .proj s i (exprAbstract1Direct d k sub)

def exprHasLooseBVarDirect {md : Mode} (i : Nat) : Expr md → Bool
  | .bvar j => Nat.beq j i
  | .fvar _ _ => false
  | .sort _ => false
  | .const _ _ => false
  | .app f a => exprHasLooseBVarDirect i f || exprHasLooseBVarDirect i a
  | .lam ty body _ => exprHasLooseBVarDirect i ty || exprHasLooseBVarDirect (i + 1) body
  | .forallE ty body _ => exprHasLooseBVarDirect i ty || exprHasLooseBVarDirect (i + 1) body
  | .letE ty val body _ =>
    exprHasLooseBVarDirect i ty || exprHasLooseBVarDirect i val ||
      exprHasLooseBVarDirect (i + 1) body
  | .lit _ => false
  | .proj _ _ sub => exprHasLooseBVarDirect i sub

def openPisAtFvarsAccDirect {md : Mode} :
    Nat → Expr md → Nat → List (Expr md) → Nat → Option (List (Expr md) × Expr md)
  | 0, e, _, fvsRev, nVs =>
    if Nat.beq nVs 0 then some ([], e)
    else some ([], exprInstListClosedDirect fvsRev nVs 0 e)
  | n + 1, e, i, fvsRev, nVs =>
    match e with
    | .forallE dom body _ =>
      let dom' :=
        if Nat.beq nVs 0 then dom else exprInstListClosedDirect fvsRev nVs 0 dom
      let fv := Expr.fvar i dom'
      match openPisAtFvarsAccDirect n body (i + 1) (fv :: fvsRev) (nVs + 1) with
      | some (fvs, rem) => some (fv :: fvs, rem)
      | none => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

@[inline] def openPisAtFvarsDirect {md : Mode} (n : Nat) (e : Expr md) (i : Nat) :
    Option (List (Expr md) × Expr md) :=
  openPisAtFvarsAccDirect n e i [] 0

def instPisAtDirect {md : Mode} : List (Expr md) → Expr md → Option (List (Expr md) × Expr md)
  | [], e => some ([], e)
  | a :: as, e =>
    match e with
    | .forallE dom body _ =>
      match instPisAtDirect as (exprInst1Direct a 0 body) with
      | some p => some (dom :: p.1, p.2)
      | none => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

def instLamsAtDirect {md : Mode} : List (Expr md) → Expr md → Option (List (Expr md) × Expr md)
  | [], e => some ([], e)
  | a :: as, e =>
    match e with
    | .lam dom body _ =>
      match instLamsAtDirect as (exprInst1Direct a 0 body) with
      | some p => some (dom :: p.1, p.2)
      | none => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

def instPisAtLiftDirect {md : Mode} : List (Expr md) → Expr md → Option (Expr md)
  | [], e => some e
  | a :: as, e =>
    match e with
    | .forallE _ body _ => instPisAtLiftDirect as (exprInst1LiftDirect a 0 body)
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

def structProjBodiesGoDirect {md : Mode} (T : Key md) : Nat → Nat → Expr md → Option (List (Expr md))
  | 0, _, _ => some []
  | k + 1, i, e =>
    match e with
    | .forallE fdom body _ =>
      match structProjBodiesGoDirect T k (i + 1) (exprInst1LiftDirect (structProjArgP T i) 0 body) with
      | some rest => some (fdom :: rest)
      | none => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

def structProjBodiesDirect {md : Mode} (T : Key md) (nP nF : Nat) (cty : Expr md) :
    Option (Array (Expr md)) :=
  match instPisAtLiftDirect (mkBVarDescAcc (nP + 1) nP []) cty with
  | some r =>
    match structProjBodiesGoDirect T nF 0 r with
    | some bs => some bs.toArray
    | none => none
  | none => none

@[inline] def structUsedLaterDirect {md : Mode} (cty : Expr md) (nP j : Nat) : Bool :=
  match stripPisFO (nP + j + 1) cty with
  | some p => exprHasLooseBVarDirect 0 p.2
  | none => false

def structProjGuardFoldDirect {md : Mode} (cty : Expr md) (nP : Nat) (sorts : List Level)
    (base : Level) : Nat → Level
  | 0 => base
  | j + 1 =>
    let acc := structProjGuardFoldDirect cty nP sorts base j
    if structUsedLaterDirect cty nP j then .max acc (sorts.getD j .zero) else acc

def structProjGuardsAccDirect {md : Mode} (cty : Expr md) (nP : Nat) (sorts : List Level) :
    Nat → List Level → List Level
  | 0, acc => acc
  | i + 1, acc =>
    structProjGuardsAccDirect cty nP sorts i
      (structProjGuardFoldDirect cty nP sorts (sorts.getD i .zero) i :: acc)

def structProjGuardsDirect {md : Mode} (cty : Expr md) (nP nF : Nat) (sorts : List Level) :
    List Level :=
  structProjGuardsAccDirect cty nP sorts nF []

def recCtorKindsAccDirect {md : Mode} (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (cty : Expr md) (cbs : List (Expr md × BinderMeta)) :
    Nat → List RecFieldKind → List RecFieldKind
  | 0, acc => acc
  | i + 1, acc =>
    let k := match recFieldKindFO T lps nP nIdx i (cbs.getD (nP + i) default).1 with
      | .recursive => if structUsedLaterDirect cty nP i then .unsupported else .recursive
      | .reflexive => if structUsedLaterDirect cty nP i then .unsupported else .reflexive
      | .ordinary => .ordinary
      | .negative => .negative
      | .unsupported => .unsupported
    recCtorKindsAccDirect T lps nP nIdx cty cbs i (k :: acc)

def recCtorKindsDirect {md : Mode} (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (c : ConstantVal md × Nat) : Option (List RecFieldKind) :=
  match stripPisFO (nP + c.2) c.1.type with
  | some p =>
    let ks := recCtorKindsAccDirect T lps nP nIdx c.1.type p.1 c.2 []
    if allNoMentionsConst T (p.2.getAppArgsFast.drop nP) then some ks
    else some (negateKindList ks)
  | none => none

def mapRecCtorKindsDirect {md : Mode} (T : Key md) (lps : List LevelParam) (nP nIdx : Nat) :
    List (ConstantVal md × Nat) → Option (List (List RecFieldKind))
  | [] => some []
  | c :: rest =>
    match recCtorKindsDirect T lps nP nIdx c with
    | none => none
    | some ks =>
      match mapRecCtorKindsDirect T lps nP nIdx rest with
      | none => none
      | some kss => some (ks :: kss)

def classifyFixKindsDirect {md : Mode} (T : Key md) (lps : List LevelParam) (nP nIdx : Nat)
    (ctorsA : List (ConstantVal md × Nat)) : SilentM md (List (List RecFieldKind)) :=
  match mapRecCtorKindsDirect T lps nP nIdx ctorsA with
  | none => .error ()
  | some kinds =>
    if kindsAnyNeg kinds then .error ()
    else if kindsAnyUnsup kinds then .error ()
    else .ok kinds

def structMinorTyRDirect {md : Mode} (C : Key md) (lps : List LevelParam) (nP nF o : Nat)
    (pw : PropWhen) (cty : Expr md) (recIdx : List Nat) : Option (Expr md) :=
  match stripPisFO nP cty with
  | none => none
  | some q =>
    match stripPisFO nF q.2 with
    | none => none
    | some r =>
      replacePisPwFO pw nF (exprLiftDirect o 0 q.2)
        (structIhPisFast nF o pw cty nP recIdx 0
          (exprLiftDirect recIdx.length 0 (Expr.mkAppN (.bvar (nF + o - 1))
            (mapLiftLooseBVarsDirect o nF (r.2.getAppArgsFast.drop nP) ++
              [structCtorSpineAtFO C lps o nP nF]))))

def structMinorsPisRDirect {md : Mode} (lps : List LevelParam) (nP : Nat) (pw : PropWhen) :
    List (Key md × Nat × Expr md × List Nat) → Nat → Expr md → Option (Expr md)
  | [], _, body => some body
  | (C, nF, cty, recIdx) :: cs, o, body =>
    match structMinorTyRDirect C lps nP nF o pw cty recIdx with
    | none => none
    | some mty =>
      match structMinorsPisRDirect lps nP pw cs (o + 1) body with
      | none => none
      | some rest => some (.forallE mty rest { pw })

def structMinorsLamsRDirect {md : Mode} (lps : List LevelParam) (nP : Nat) (pw : PropWhen) :
    List (Key md × Nat × Expr md × List Nat) → Nat → Expr md → Option (Expr md)
  | [], _, body => some body
  | (C, nF, cty, recIdx) :: cs, o, body =>
    match structMinorTyRDirect C lps nP nF o pw cty recIdx with
    | none => none
    | some mty =>
      match structMinorsLamsRDirect lps nP pw cs (o + 1) body with
      | none => none
      | some rest => some (.lam mty rest { pw })

def structRecTyRDirect {md : Mode} (T : Key md) (lps : List LevelParam) (elim : LevelParam)
    (large : Bool) (nP nIdx : Nat) (tty : Expr md)
    (ctors : List (Key md × Nat × Expr md × List Nat)) : Option (Expr md) :=
  let ℓ := structElimLevel elim large
  let pw := Level.zeronessOf ℓ
  let n := ctors.length
  match stripPisFO nP tty with
  | none => none
  | some q =>
    match structMotiveTyIFO T lps nP nIdx ℓ q.2 with
    | none => none
    | some motiveTy =>
      match replacePisPwFO pw nIdx (exprLiftDirect (n + 1) 0 q.2)
          (.forallE (structFamIFO T lps nP nIdx (n + 1) 0)
            (Expr.mkAppN (.bvar (nIdx + n + 1)) (structPsAtFO 1 nIdx ++ [.bvar 0]))
            { pw }) with
      | none => none
      | some major =>
        match structMinorsPisRDirect lps nP pw ctors 1 major with
        | none => none
        | some minors =>
          replacePisPwFO pw nP tty (.forallE motiveTy minors { pw })

def structRecRhsRDirect {md : Mode} (T : Key md) (lps : List LevelParam) (elim : LevelParam)
    (large : Bool) (nP nIdx : Nat) (tty : Expr md)
    (ctors : List (Key md × Nat × Expr md × List Nat))
    (recC : Key md) (rlvls : List Level) (j : Nat) : Option (Expr md) :=
  let ℓ := structElimLevel elim large
  let pw := Level.zeronessOf ℓ
  let n := ctors.length
  match ctors[j]? with
  | none => none
  | some (_, nF, cty, recIdx) =>
    match stripPisFO nP tty with
    | none => none
    | some tq =>
      match structMotiveTyIFO T lps nP nIdx ℓ tq.2 with
      | none => none
      | some motiveTy =>
        match stripPisFO nP cty with
        | none => none
        | some q =>
          match pisToLamsPwFO pw nF (exprLiftDirect (n + 1) 0 q.2)
              (structRuleBodyRFast recC rlvls pw nP n nF j recIdx cty) with
          | none => none
          | some inner =>
            match structMinorsLamsRDirect lps nP pw ctors 1 inner with
            | none => none
            | some minors =>
              pisToLamsPwFO pw nP tty (.lam motiveTy minors { pw })

def nativeRulePrefixOkDirect {md : Mode} (recTy : Expr md) (nP n j nF : Nat) (rhs : Expr md) :
    Bool :=
  match stripLamsFO (nP + 1 + n + nF) rhs with
  | none => false
  | some rp =>
    match stripPisFO (nP + 1 + n) recTy with
    | none => false
    | some tp =>
      binderDomsResetEqAt rp.1 tp.1 0 (nP + 1 + n) &&
      match tp.1[nP + 1 + j]? with
      | some mty =>
        match stripPisFO nF (exprLiftDirect (n - j) 0 mty.1) with
        | some fp => binderDomsResetEqAt rp.1 fp.1 (nP + 1 + n) nF
        | none => false
      | none => false

def nativeRulesOkAtDirect {md : Mode} (recC : Key md) (rlvls : List Level) (pw : PropWhen)
    (nP n : Nat) (cs : List (ConstantVal md × Nat)) (kinds : List (List RecFieldKind))
    (rhss : List (Expr md)) (recTy : Expr md) : Nat → Bool
  | 0 => true
  | j + 1 =>
    nativeRulesOkAtDirect recC rlvls pw nP n cs kinds rhss recTy j &&
    match rhss[j]? with
    | none => false
    | some rhs =>
      match cs[j]? with
      | none => false
      | some cA =>
        match kinds[j]? with
        | none => false
        | some ks =>
          Nat.beq ks.length cA.2 &&
          (match stripLamsFO (nP + 1 + n + cA.2) rhs with
           | some rp =>
             exprEqFO rp.2
               (Expr.resetMeta (structRuleBodyRFast recC rlvls pw nP n cA.2 j (recIdxOfFO ks) cA.1.type))
           | none => false) &&
          nativeRulePrefixOkDirect recTy nP n j cA.2 rhs

def nativeRulesOkDirect {md : Mode} (recC : Key md) (rlvls : List Level) (pw : PropWhen)
    (nP n : Nat) (cs : List (ConstantVal md × Nat)) (kinds : List (List RecFieldKind))
    (rhss : List (Expr md)) (recTy : Expr md) : Bool :=
  Nat.beq rhss.length n && Nat.beq kinds.length n &&
  nativeRulesOkAtDirect recC rlvls pw nP n cs kinds rhss recTy n

def instSpineDirect {md : Mode} : List (Expr md) → Nat → Expr md → Expr md
  | [], _, e => e
  | a :: as, t, e => instSpineDirect as (t - 1) (exprInst1Direct a t e)

def mapInstSpineBlockDirect {md : Mode} (blockNames : List (Key md)) (vals : List (Expr md))
    (top : Nat) : List (Expr md) → List (Expr md)
  | [] => []
  | p :: rest =>
    instSpineDirect vals top (renameConstsBlock blockNames p) ::
      mapInstSpineBlockDirect blockNames vals top rest

def mapInstSpinePlainDirect {md : Mode} (vals : List (Expr md)) (top : Nat) :
    List (Expr md) → List (Expr md)
  | [] => []
  | p :: rest => instSpineDirect vals top p :: mapInstSpinePlainDirect vals top rest

/-! ## Cached native inductive checker (`checkNativeCached`) over `FinalHEnv` + `CheckCache` -/

/-- Fast shallow `hConstsResolve` (ignoring `.fvar` type annotations, matching `Expr.constsResolveShallow`). -/
def hConstsResolveShallowAtFlags {md : Mode} (ctx : FinalHEnv md) (limit : Nat)
    (natOk strOk : Bool) (e : HExpr md) : Bool :=
  match e with
  | .bvar _ _ _ | .sort _ _ _ | .fvar _ _ _ _ => true
  | .lit _ _ (.natVal _) => natOk
  | .lit _ _ (.strVal _) => strOk
  | .const _ _ n _ => ctx.hasAt limit n
  | .app _ _ f a =>
    hConstsResolveShallowAtFlags ctx limit natOk strOk f &&
      hConstsResolveShallowAtFlags ctx limit natOk strOk a
  | .lam _ _ ty b _ =>
    hConstsResolveShallowAtFlags ctx limit natOk strOk ty &&
      hConstsResolveShallowAtFlags ctx limit natOk strOk b
  | .forallE _ _ ty b _ =>
    hConstsResolveShallowAtFlags ctx limit natOk strOk ty &&
      hConstsResolveShallowAtFlags ctx limit natOk strOk b
  | .letE _ _ ty v b _ =>
    hConstsResolveShallowAtFlags ctx limit natOk strOk ty &&
      hConstsResolveShallowAtFlags ctx limit natOk strOk v &&
      hConstsResolveShallowAtFlags ctx limit natOk strOk b
  | .proj _ _ sn _ sub =>
    ctx.hasAt limit sn && hConstsResolveShallowAtFlags ctx limit natOk strOk sub

/-- DAG-memoized shallow `hConstsResolve` reusing `SubstMemo` (zero `Expr.eraseFvarTypes` alloc!). -/
def hConstsResolveShallowAtMemoGo {md : Mode} (ctx : FinalHEnv md) (limit tag : Nat)
    (natOk strOk : Bool) (e : HExpr md) (sm : SubstMemo md) : HResolveRes md :=
  if hIsSmallMeta e.metaW then ⟨hConstsResolveShallowAtFlags ctx limit natOk strOk e, sm⟩
  else
    match e with
    | .bvar _ _ _ | .sort _ _ _ | .fvar _ _ _ _ => ⟨true, sm⟩
    | .lit _ _ (.natVal _) => ⟨natOk, sm⟩
    | .lit _ _ (.strVal _) => ⟨strOk, sm⟩
    | .const _ _ n _ => ⟨ctx.hasAt limit n, sm⟩
    | .app _ _ f a =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk f sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk a sm1 with
          | ⟨true, sm2⟩ => ⟨true, sm2.set e tag e⟩
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
    | .lam _ _ ty b _ =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk ty sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk b sm1 with
          | ⟨true, sm2⟩ => ⟨true, sm2.set e tag e⟩
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
    | .forallE _ _ ty b _ =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk ty sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk b sm1 with
          | ⟨true, sm2⟩ => ⟨true, sm2.set e tag e⟩
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
    | .letE _ _ ty v b _ =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk ty sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk v sm1 with
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
          | ⟨true, sm2⟩ =>
            match hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk b sm2 with
            | ⟨true, sm3⟩ => ⟨true, sm3.set e tag e⟩
            | ⟨false, sm3⟩ => ⟨false, sm3⟩
    | .proj _ _ sn _ sub =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        if !ctx.hasAt limit sn then ⟨false, sm⟩
        else
          match hConstsResolveShallowAtMemoGo ctx limit tag natOk strOk sub sm with
          | ⟨true, sm1⟩ => ⟨true, sm1.set e tag e⟩
          | ⟨false, sm1⟩ => ⟨false, sm1⟩

@[inline] def hConstsResolveShallowAtC {md : Mode} (ctx : FinalHEnv md) (limit : Nat)
    (e : HExpr md) (c : CheckCache md) : HResolveCacheRes md :=
  let natOk := ctx.natLitSupportedAt limit
  let strOk := ctx.strLitSupportedAt limit
  if hIsSmallMeta e.metaW then ⟨hConstsResolveShallowAtFlags ctx limit natOk strOk e, c⟩
  else
    match c with
    | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
      match hConstsResolveShallowAtMemoGo ctx limit 0 natOk strOk e sm.bump with
      | ⟨ok, sm'⟩ => ⟨ok, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic⟩⟩

@[inline] def hConstsResolveAtAllowC {md : Mode} (ctx : FinalHEnv md) (limit : Nat)
    (allow : Key md) (e : HExpr md) (c : CheckCache md) : HResolveCacheRes md :=
  match c with
  | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
    match hConstsResolveShapeMemoGo ctx limit 0 [allow] e sm.bump with
    | ⟨ok, sm'⟩ => ⟨ok, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic⟩⟩

/-- Dedicated monomorphic result types for `checkNativeCached` (zero `Prod` over `CheckCache`). -/
structure CacheLcRes (md : Mode) where
  cache : CheckCache md
  lc    : LiftCache md

structure BoolCacheLcRes (md : Mode) where
  ok    : Bool
  cache : CheckCache md
  lc    : LiftCache md

structure WhnfTeleRes (md : Mode) where
  bs    : List (Expr md × BinderMeta)
  sort  : Level
  cache : CheckCache md
  lc    : LiftCache md
  uc    : UnliftCache md

structure SumIndPreRes (md : Mode) where
  cvTa  : ConstantVal md
  tyH   : HExpr md
  p₁    : InductiveShape md
  cache : CheckCache md
  lc    : LiftCache md
  uc    : UnliftCache md

structure NormPosDomRes (md : Mode) where
  expr    : Expr md
  changed : Bool
  cache   : CheckCache md
  lc      : LiftCache md
  uc      : UnliftCache md

structure NormFieldDomsRes (md : Mode) where
  bs      : List (Expr md × BinderMeta)
  rest    : Expr md
  changed : Bool
  cache   : CheckCache md
  lc      : LiftCache md
  uc      : UnliftCache md

structure FieldSortsRes (md : Mode) where
  sorts : List Level
  cache : CheckCache md
  lc    : LiftCache md

structure CtorCheckedH (md : Mode) where
  cv    : ConstantVal md
  typeH : HExpr md
  nF    : Nat

structure SumCtorRes (md : Mode) where
  ctorH : CtorCheckedH md
  sorts : List Level
  cache : CheckCache md
  lc    : LiftCache md
  uc    : UnliftCache md

structure SumCtorsRes (md : Mode) where
  ctorsH : List (CtorCheckedH md)
  sortss : List (List Level)
  cache  : CheckCache md
  lc     : LiftCache md
  uc     : UnliftCache md

structure NativeRecRes (md : Mode) where
  cvRa   : ConstantVal md
  recTyH : HExpr md
  rhss   : List (Expr md)
  cache  : CheckCache md
  lc     : LiftCache md
  uc     : UnliftCache md

structure NativeRulesRes (md : Mode) where
  rhss  : List (Expr md)
  cache : CheckCache md
  lc    : LiftCache md

structure ProjBodiesLiftRes (md : Mode) where
  ok     : Bool
  bodies : Array (HExpr md)
  cache  : CheckCache md
  lc     : LiftCache md

structure InstallCtorsRes (md : Mode) where
  ctx     : FinalHEnv md
  limit   : Nat
  env     : Env md
  indTrie : FinalTrie md

def mapCtorCheckedToVal {md : Mode} : List (CtorCheckedH md) → List (ConstantVal md × Nat)
  | [] => []
  | c :: rest => (c.cv, c.nF) :: mapCtorCheckedToVal rest

def recRuleKOfH {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (ctor : Key md) : Bool :=
  match ctx.indexedFind? limit ctor with
  | none => false
  | some ci =>
    match ci with
    | .ctorInfo cvj _ cnF =>
      match hGetAppFn (hPiResult cvj.type) with
      | .const _ _ T _ =>
        match ctx.indexedFind? limit T with
        | none => false
        | some ciT =>
          match ciT with
          | .indInfo _ caps => caps.ruleK && Nat.beq cnF 0
          | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
          | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
      | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
      | .app _ _ _ _ => false | .lam _ _ _ _ _ => false | .forallE _ _ _ _ _ => false
      | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
    | .indInfo _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false

def recRuleEtaOfH {md : Mode} (ctx : FinalHEnv md) (limit : Nat)
    (recName ctor : Key md) : Bool :=
  match ctx.indexedFind? limit ctor with
  | none => false
  | some ci =>
    match ci with
    | .ctorInfo cvj _ _ =>
      match hGetAppFn (hPiResult cvj.type) with
      | .const _ _ T _ =>
        match ctx.indexedFind? limit T with
        | none => false
        | some ciT =>
          match ciT with
          | .indInfo cvT caps =>
            caps.eta && optKeyEqFO caps.etaCtor (some ctor) && !keyIsProjFnShapeFO recName &&
              natListEqFO cvj.levelParams cvT.levelParams
          | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
          | .ctorInfo _ _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false
      | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
      | .app _ _ _ _ => false | .lam _ _ _ _ _ => false | .forallE _ _ _ _ _ => false
      | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
    | .axiomInfo _ => false | .defnInfo _ _ _ => false | .thmInfo _ _ => false
    | .indInfo _ _ => false | .recInfo _ _ _ _ => false | .projInfo _ => false

def recRuleBitsH {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (recName : Key md)
    (rl : RecRule md) : RecRule md :=
  { rl with k := recRuleKOfH ctx limit rl.ctor,
            eta := recRuleEtaOfH ctx limit recName rl.ctor }

def sumRulesH {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (recName : Key md)
    (nP mI rP : Nat) (recTy : Expr md)
    (cs : List (ConstantVal md × Nat)) (rhss : List (Expr md)) : List (RecRule md) :=
  match cs with
  | [] => []
  | c :: cs' =>
    match rhss with
    | [] => []
    | rhs :: rhss' =>
      recRuleBitsH ctx limit recName
        { ctor := c.1.name, nfields := c.2, ctorParams := nP,
          fire := if recRulePlainFO recTy mI rP nP c.1.levelParams then .plain else .inert,
          rhs := rhs, paramsBlind := true }
        :: sumRulesH ctx limit recName nP mI rP recTy cs' rhss'

def allProjFnFreeH {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (T : Key md) : Nat → Bool
  | 0 => true
  | n + 1 => allProjFnFreeH ctx limit T n && !ctx.hasAt limit (projFnName T n)

def hAllExprsResolveAtCLift {md : Mode} (ctx : FinalHEnv md) (limit : Nat) :
    List (Expr md) → CheckCache md → LiftCache md → BoolCacheLcRes md
  | [], cache, lc => ⟨true, cache, lc⟩
  | e :: rest, cache, lc =>
    let (eH, lc1, c1) := hLiftExprIC e lc cache
    let ⟨ok, c2⟩ := hConstsResolveAtC ctx limit eH c1
    if !ok then ⟨false, c2, lc1⟩
    else hAllExprsResolveAtCLift ctx limit rest c2 lc1

def hAllExprsResolveShallowC {md : Mode} (ctx : FinalHEnv md) (limit : Nat) :
    List (Expr md) → CheckCache md → LiftCache md → BoolCacheLcRes md
  | [], cache, lc => ⟨true, cache, lc⟩
  | e :: rest, cache, lc =>
    let (eH, lc1, c1) := hLiftExprIC e lc cache
    let ⟨ok, c2⟩ := hConstsResolveShallowAtC ctx limit eH c1
    if !ok then ⟨false, c2, lc1⟩
    else hAllExprsResolveShallowC ctx limit rest c2 lc1

def hAllFvarTypeDResolveShallowC {md : Mode} (ctx : FinalHEnv md) (limit : Nat) :
    List (Expr md) → CheckCache md → LiftCache md → BoolCacheLcRes md
  | [], cache, lc => ⟨true, cache, lc⟩
  | a :: rest, cache, lc =>
    let (eH, lc1, c1) := hLiftExprIC a.fvarTypeD lc cache
    let ⟨ok, c2⟩ := hConstsResolveShallowAtC ctx limit eH c1
    if !ok then ⟨false, c2, lc1⟩
    else hAllFvarTypeDResolveShallowC ctx limit rest c2 lc1

def whnfTelescopeCached {md : Mode} (fuel : Nat) (ctx : FinalHEnv md) :
    Nat → Nat → HExpr md → CheckCache md → LiftCache md → UnliftCache md →
    SilentM md (WhnfTeleRes md)
  | i, 0, eH, cache, lc, uc =>
    match whnfCached fuel ctx i eH cache with
    | .err => .error ()
    | .ok w c1 =>
      match hExprAsSort? w with
      | some s => .ok ⟨[], s, c1, lc, uc⟩
      | none => .error ()
  | i, n + 1, eH, cache, lc, uc =>
    match whnfCached fuel ctx i eH cache with
    | .err => .error ()
    | .ok w c1 =>
      match hExprAsForall? w with
      | none => .error ()
      | some p =>
        let (domE, uc1) := hToExprMemo p.ty uc
        let ⟨fv, c1a⟩ := c1.internFVarC i p.ty
        let ⟨bodyOpen, c2⟩ := c1a.inst1C p.body fv 0
        match whnfTelescopeCached fuel ctx (i + 1) n bodyOpen c2 lc uc1 with
        | .error _ => .error ()
        | .ok r => .ok ⟨(domE, p.bmeta) :: r.bs, r.sort, r.cache, r.lc, r.uc⟩

def checkSumIndPreFallback {md : Mode} (fuel : Nat) (pre : Bool) (ctx : FinalHEnv md)
    (limit : Nat) (p : InductiveShape md) (tyH₀ : HExpr md)
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md) :
    SilentM md (SumIndPreRes md) :=
  match whnfTelescopeCached fuel ctx 0 (p.nP + p.nIdx) tyH₀ cache lc uc with
  | .error _ => .error ()
  | .ok wt =>
    let cvNew : ConstantVal md := { p.cvT with type := closeTelescope wt.bs 0 (.sort wt.sort) }
    match checkConstantValCached fuel pre ctx limit cvNew wt.cache wt.lc wt.uc with
    | .error _ => .error ()
    | .ok r2 =>
      match stripPisFO (p.nP + p.nIdx) r2.cv.type with
      | none => .error ()
      | some (_, tbody) =>
        if exprEqFO tbody (.sort wt.sort) then
          .ok ⟨r2.cv, r2.typeH, inductiveShapeWithSortFO p wt.sort, r2.cache, r2.lc, r2.uc⟩
        else .error ()

def checkSumIndPreCached {md : Mode} (fuel : Nat) (pre : Bool) (ctx : FinalHEnv md)
    (limit : Nat) (p : InductiveShape md)
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md) :
    SilentM md (SumIndPreRes md) :=
  match checkConstantValCached fuel pre ctx limit p.cvT cache lc uc with
  | .error _ => .error ()
  | .ok r0 =>
    match stripPisFO (p.nP + p.nIdx) r0.cv.type with
    | none => checkSumIndPreFallback fuel pre ctx limit p r0.typeH r0.cache r0.lc r0.uc
    | some (_, tbody) =>
      match tbody with
      | .sort s =>
        .ok ⟨r0.cv, r0.typeH, inductiveShapeWithSortFO p s, r0.cache, r0.lc, r0.uc⟩
      | .bvar _ => checkSumIndPreFallback fuel pre ctx limit p r0.typeH r0.cache r0.lc r0.uc
      | .fvar _ _ => checkSumIndPreFallback fuel pre ctx limit p r0.typeH r0.cache r0.lc r0.uc
      | .const _ _ => checkSumIndPreFallback fuel pre ctx limit p r0.typeH r0.cache r0.lc r0.uc
      | .app _ _ => checkSumIndPreFallback fuel pre ctx limit p r0.typeH r0.cache r0.lc r0.uc
      | .lam _ _ _ => checkSumIndPreFallback fuel pre ctx limit p r0.typeH r0.cache r0.lc r0.uc
      | .forallE _ _ _ => checkSumIndPreFallback fuel pre ctx limit p r0.typeH r0.cache r0.lc r0.uc
      | .letE _ _ _ _ => checkSumIndPreFallback fuel pre ctx limit p r0.typeH r0.cache r0.lc r0.uc
      | .lit _ => checkSumIndPreFallback fuel pre ctx limit p r0.typeH r0.cache r0.lc r0.uc
      | .proj _ _ _ => checkSumIndPreFallback fuel pre ctx limit p r0.typeH r0.cache r0.lc r0.uc

def checkStructDomsAtCached {md : Mode} (fuel : Nat) (ctx : FinalHEnv md) (limit off : Nat)
    (fvs doms : List (Expr md)) :
    Nat → CheckCache md → LiftCache md → SilentM md (CacheLcRes md)
  | 0, cache, lc => .ok ⟨cache, lc⟩
  | j + 1, cache, lc =>
    match fvs[j]? with
    | none => .error ()
    | some a =>
      match doms[j]? with
      | none => .error ()
      | some b =>
        let af := a.fvarTypeD
        if exprEqFO af b then
          checkStructDomsAtCached fuel ctx limit off fvs doms j cache lc
        else
          let (aH, lc1, c1) := hLiftExprIC af lc cache
          let (bH, lc2, c2) := hLiftExprIC b lc1 c1
          let ⟨okA, c2a⟩ := hConstsResolveAtC ctx limit aH c2
          if !okA then .error ()
          else
            let ⟨okB, c2b⟩ := hConstsResolveAtC ctx limit bH c2a
            if !okB then .error ()
            else
              match isDefEqCached fuel ctx (off + j) aH bH c2b with
              | .ok true c3 => checkStructDomsAtCached fuel ctx limit off fvs doms j c3 lc2
              | .ok false _ => .error ()
              | .err => .error ()

def normPosDomCached {md : Mode} (fuel : Nat) (ctx : FinalHEnv md) (limit : Nat) (T : Key md) :
    Nat → Nat → Expr md → CheckCache md → LiftCache md → UnliftCache md →
    SilentM md (NormPosDomRes md)
  | _, 0, _, _, _, _ => .error ()
  | d, n + 1, e, cache, lc, uc =>
    if !exprMentionsConstFO T e then .ok ⟨e, false, cache, lc, uc⟩
    else
      let (eH, lc1, c1) := hLiftExprIC e lc cache
      let ⟨okE, c1a⟩ := hConstsResolveAtC ctx limit eH c1
      if !okE then .error ()
      else
        match whnfCached fuel ctx d eH c1a with
        | .err => .error ()
        | .ok w c2 =>
          let (wE, uc1) := hUnliftIfChanged e eH w uc
          let chW := !hexprEqFO w eH
          if !exprMentionsConstFO T wE then .ok ⟨wE, chW, c2, lc1, uc1⟩
          else
            match wE with
            | .forallE dom body bm =>
              if exprMentionsConstFO T dom then .error ()
              else
                match normPosDomCached fuel ctx limit T (d + 1) n
                    (exprInst1Direct (.fvar d dom) 0 body) c2 lc1 uc1 with
                | .error _ => .error ()
                | .ok r =>
                  if !r.changed then .ok ⟨wE, chW, r.cache, r.lc, r.uc⟩
                  else .ok ⟨.forallE dom (exprAbstract1Direct d 0 r.expr) bm, true, r.cache, r.lc, r.uc⟩
            | .bvar _ => .ok ⟨wE, chW, c2, lc1, uc1⟩
            | .fvar _ _ => .ok ⟨wE, chW, c2, lc1, uc1⟩
            | .sort _ => .ok ⟨wE, chW, c2, lc1, uc1⟩
            | .const _ _ => .ok ⟨wE, chW, c2, lc1, uc1⟩
            | .app _ _ => .ok ⟨wE, chW, c2, lc1, uc1⟩
            | .lam _ _ _ => .ok ⟨wE, chW, c2, lc1, uc1⟩
            | .letE _ _ _ _ => .ok ⟨wE, chW, c2, lc1, uc1⟩
            | .lit _ => .ok ⟨wE, chW, c2, lc1, uc1⟩
            | .proj _ _ _ => .ok ⟨wE, chW, c2, lc1, uc1⟩

def normFieldDomsCached {md : Mode} (fuel : Nat) (ctx : FinalHEnv md) (limit : Nat) (T : Key md) :
    Nat → Nat → Expr md → CheckCache md → LiftCache md → UnliftCache md →
    SilentM md (NormFieldDomsRes md)
  | _, 0, e, cache, lc, uc => .ok ⟨[], e, false, cache, lc, uc⟩
  | i, n + 1, e, cache, lc, uc =>
    match e with
    | .forallE dom body bm =>
      match normPosDomCached fuel ctx limit T i 1024 dom cache lc uc with
      | .error _ => .error ()
      | .ok rd =>
        match normFieldDomsCached fuel ctx limit T (i + 1) n
            (exprInst1Direct (.fvar i dom) 0 body) rd.cache rd.lc rd.uc with
        | .error _ => .error ()
        | .ok rr => .ok ⟨(rd.expr, bm) :: rr.bs, rr.rest, rd.changed || rr.changed, rr.cache, rr.lc, rr.uc⟩
    | .bvar _ => .error () | .fvar _ _ => .error () | .sort _ => .error ()
    | .const _ _ => .error () | .app _ _ => .error () | .lam _ _ _ => .error ()
    | .letE _ _ _ _ => .error () | .lit _ => .error () | .proj _ _ _ => .error ()

def normCtorValCached {md : Mode} (fuel : Nat) (pre : Bool) (ctx : FinalHEnv md) (limit : Nat)
    (T : Key md) (nP nF : Nat) (cvC cvCa : ConstantVal md) (cTyH : HExpr md)
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md) :
    SilentM md (CheckValRes md) :=
  match stripPisFO nP cvCa.type with
  | none => .error ()
  | some p =>
    match openPisAtFvarsDirect nP cvCa.type 0 with
    | none => .error ()
    | some q =>
      match normFieldDomsCached fuel ctx limit T nP nF q.2 cache lc uc with
      | .error _ => .error ()
      | .ok r =>
        if !r.changed then .ok ⟨cvCa, cTyH, r.cache, r.lc, r.uc⟩
        else
          let pbs := zipParamBinders q.1 p.1
          let ty' := closeTelescope (pbs ++ r.bs) 0 r.rest
          if exprEqFO ty' cvCa.type then .ok ⟨cvCa, cTyH, r.cache, r.lc, r.uc⟩
          else checkConstantValCached fuel pre ctx limit { cvC with type := ty' } r.cache r.lc r.uc

def checkStructFieldSortsICached {md : Mode} (fuel : Nat) (ctx : FinalHEnv md) (limit : Nat)
    (isProp large : Bool) (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) :
    Nat → CheckCache md → LiftCache md → SilentM md (FieldSortsRes md)
  | 0, cache, lc => .ok ⟨[], cache, lc⟩
  | j + 1, cache, lc =>
    match fvs[j]? with
    | none => .error ()
    | some fv =>
      let (tyH, lc1, c1) := hLiftExprIC fv.fvarTypeD lc cache
      let ⟨okRes, c1a⟩ := hConstsResolveAtC ctx limit tyH c1
      if !okRes then .error ()
      else
        match inferCached fuel ctx (nP + j) tyH c1a with
        | .err => .error ()
        | .ok sty c2 =>
          match ensureSortCached fuel ctx (nP + j) sty c2 with
          | .err => .error ()
          | .ok u c3 =>
            let lvlOk : Bool :=
              if !isProp then
                if levelEqFO u s then true
                else
                  match Level.leqPure fastCheckFuel u s with
                  | some true => true
                  | _ => false
              else if large then
                levelIsZeroFO u || exprListContainsFO idxArgs fv
              else true
            if !lvlOk then .error ()
            else
              match checkStructFieldSortsICached fuel ctx limit isProp large s nP fvs idxArgs j c3 lc1 with
              | .error _ => .error ()
              | .ok rr => .ok ⟨rr.sorts ++ [u], rr.cache, rr.lc⟩

def checkSumCtorCached {md : Mode} (fuel : Nat) (pre : Bool) (ctx₁ : FinalHEnv md) (limit₁ : Nat)
    (T : Key md) (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level)
    (isProp large : Bool) (tDoms : List (Expr md)) (cvC : ConstantVal md) (nF : Nat)
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md) :
    SilentM md (SumCtorRes md) :=
  match checkConstantValCached fuel pre ctx₁ limit₁ cvC cache lc uc with
  | .error _ => .error ()
  | .ok r0 =>
    match normCtorValCached fuel pre ctx₁ limit₁ T nP nF cvC r0.cv r0.typeH r0.cache r0.lc r0.uc with
    | .error _ => .error ()
    | .ok r1 =>
      let cvCa := r1.cv
      match stripPisFO (nP + nF) cvCa.type with
      | none => .error ()
      | some (_, cbody) =>
        if !structCtorResidOkFO T lps nP nF nIdx cbody then .error ()
        else
          match openPisAtFvarsDirect nP cvCa.type 0 with
          | none => .error ()
          | some cq =>
            match checkStructDomsAtCached fuel ctx₁ limit₁ 0 cq.1 tDoms nP r1.cache r1.lc with
            | .error _ => .error ()
            | .ok r2 =>
              match openPisAtFvarsDirect nF cq.2 nP with
              | none => .error ()
              | some xq =>
                let rArgs := xq.2.getAppArgsFast
                if !(exprEqFO xq.2.getAppFn (Expr.const T (levelParamsToLevels lps)) &&
                    exprListEqFO (rArgs.take nP) cq.1 &&
                    Nat.beq rArgs.length (nP + nIdx)) then .error ()
                else
                  let idxArgs := rArgs.drop nP
                  let rIdx := hAllExprsResolveAtCLift ctx₁ limit₁ idxArgs r2.cache r2.lc
                  if !rIdx.ok then .error ()
                  else
                    match checkStructFieldSortsICached fuel ctx₁ limit₁ isProp large resSort
                        nP xq.1 idxArgs nF rIdx.cache rIdx.lc with
                    | .error _ => .error ()
                    | .ok r3 =>
                      .ok ⟨⟨cvCa, r1.typeH, nF⟩, r3.sorts, r3.cache, r3.lc, r1.uc⟩

def checkSumCtorsCached {md : Mode} (fuel : Nat) (pre : Bool) (ctx₁ : FinalHEnv md) (limit₁ : Nat)
    (T : Key md) (lps : List LevelParam) (nP nIdx : Nat) (resSort : Level)
    (isProp large : Bool) (tDoms : List (Expr md)) :
    List (ConstantVal md × Nat) → CheckCache md → LiftCache md → UnliftCache md →
    SilentM md (SumCtorsRes md)
  | [], cache, lc, uc => .ok ⟨[], [], cache, lc, uc⟩
  | c :: cs, cache, lc, uc =>
    match checkSumCtorCached fuel pre ctx₁ limit₁ T lps nP nIdx resSort isProp large tDoms
        c.1 c.2 cache lc uc with
    | .error _ => .error ()
    | .ok r1 =>
      match checkSumCtorsCached fuel pre ctx₁ limit₁ T lps nP nIdx resSort isProp large tDoms
          cs r1.cache r1.lc r1.uc with
      | .error _ => .error ()
      | .ok r2 => .ok ⟨r1.ctorH :: r2.ctorsH, r1.sorts :: r2.sortss, r2.cache, r2.lc, r2.uc⟩

def nativeOpenedFieldsOkH {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (fvsP xFvs : List (Expr md)) (xrest : Expr md)
    (ks : List RecFieldKind) :
    Nat → CheckCache md → LiftCache md → BoolCacheLcRes md
  | 0, cache, lc => ⟨true, cache, lc⟩
  | i + 1, cache, lc =>
    match nativeOpenedFieldsOkH ctx limit T lps nP nIdx fvsP xFvs xrest ks i cache lc with
    | ⟨false, c1, lc1⟩ => ⟨false, c1, lc1⟩
    | ⟨true, c1, lc1⟩ =>
      match xFvs[i]? with
      | none => ⟨false, c1, lc1⟩
      | some x =>
        match ks.getD i .ordinary with
        | .ordinary =>
          let (eH, lc2, c2) := hLiftExprIC x.fvarTypeD lc1 c1
          let ⟨ok, c3⟩ := hConstsResolveShallowAtC ctx limit eH c2
          ⟨ok, c3, lc2⟩
        | .recursive =>
          let xArgs := x.fvarTypeD.getAppArgsFast
          if exprEqFO x.fvarTypeD.getAppFn (Expr.const T (levelParamsToLevels lps)) &&
              exprListEqFO (xArgs.take nP) fvsP &&
              Nat.beq xArgs.length (nP + nIdx) &&
              !anyFvarTypeDMentionsFvar (nP + i) (xFvs.drop (i + 1)) &&
              !mentionsFvarFO (nP + i) xrest then
            hAllExprsResolveShallowC ctx limit (xArgs.drop nP) c1 lc1
          else ⟨false, c1, lc1⟩
        | .reflexive =>
          match openPisAtFvarsDirect (x.fvarTypeD.piBinders).1.length x.fvarTypeD (nP + i) with
          | none => ⟨false, c1, lc1⟩
          | some p =>
            let afvs := p.1
            let body := p.2
            let bArgs := body.getAppArgsFast
            if !Nat.beq afvs.length 0 &&
                exprEqFO body.getAppFn (Expr.const T (levelParamsToLevels lps)) &&
                exprListEqFO (bArgs.take nP) fvsP &&
                Nat.beq bArgs.length (nP + nIdx) &&
                !anyFvarTypeDMentionsFvar (nP + i) (xFvs.drop (i + 1)) &&
                !mentionsFvarFO (nP + i) xrest then
              match hAllFvarTypeDResolveShallowC ctx limit afvs c1 lc1 with
              | ⟨false, c2, lc2⟩ => ⟨false, c2, lc2⟩
              | ⟨true, c2, lc2⟩ => hAllExprsResolveShallowC ctx limit (bArgs.drop nP) c2 lc2
            else ⟨false, c1, lc1⟩
        | .negative => ⟨false, c1, lc1⟩
        | .unsupported => ⟨false, c1, lc1⟩

def nativeOpenedOkH {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (cty : Expr md) (nF : Nat) (ks : List RecFieldKind)
    (cache : CheckCache md) (lc : LiftCache md) : BoolCacheLcRes md :=
  match openPisAtFvarsDirect nP cty 0 with
  | none => ⟨false, cache, lc⟩
  | some p =>
    match openPisAtFvarsDirect nF p.2 nP with
    | none => ⟨false, cache, lc⟩
    | some q =>
      match hAllExprsResolveShallowC ctx limit (q.2.getAppArgsFast.drop nP) cache lc with
      | ⟨false, c1, lc1⟩ => ⟨false, c1, lc1⟩
      | ⟨true, c1, lc1⟩ =>
        nativeOpenedFieldsOkH ctx limit T lps nP nIdx p.1 q.1 q.2 ks nF c1 lc1

def nativeFieldsOkAtH {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (ctorsA : List (ConstantVal md × Nat))
    (kinds : List (List RecFieldKind)) :
    Nat → CheckCache md → LiftCache md → BoolCacheLcRes md
  | 0, cache, lc => ⟨true, cache, lc⟩
  | j + 1, cache, lc =>
    match nativeFieldsOkAtH ctx limit T lps nP nIdx ctorsA kinds j cache lc with
    | ⟨false, c1, lc1⟩ => ⟨false, c1, lc1⟩
    | ⟨true, c1, lc1⟩ =>
      match ctorsA[j]? with
      | none => ⟨false, c1, lc1⟩
      | some cA =>
        match kinds[j]? with
        | none => ⟨false, c1, lc1⟩
        | some ks =>
          if !Nat.beq ks.length cA.2 then ⟨false, c1, lc1⟩
          else nativeOpenedOkH ctx limit T lps nP nIdx cA.1.type cA.2 ks c1 lc1

def nativeFieldsOkH {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (T : Key md)
    (lps : List LevelParam) (nP nIdx : Nat) (ctorsA : List (ConstantVal md × Nat))
    (kinds : List (List RecFieldKind)) (cache : CheckCache md) (lc : LiftCache md) :
    BoolCacheLcRes md :=
  if !Nat.beq ctorsA.length kinds.length then ⟨false, cache, lc⟩
  else nativeFieldsOkAtH ctx limit T lps nP nIdx ctorsA kinds ctorsA.length cache lc

def installSumCtorsH {md : Mode} (nP : Nat) :
    List (CtorCheckedH md) → FinalHEnv md → Nat → Env md → FinalTrie md →
    SilentM md (InstallCtorsRes md)
  | [], ctx, limit, env, indTrie => .ok ⟨ctx.refreshCaps limit, limit, env, indTrie⟩
  | c :: cs, ctx, limit, env, indTrie =>
    if (ctx.indexedFind? limit c.cv.name).isSome then .error ()
    else
      let limit' := limit + 1
      let ci : ConstantInfo md := .ctorInfo c.cv nP c.nF
      let hci : HConstInfo md := .ctorInfo ⟨c.cv.name, c.cv.levelParams, c.typeH⟩ nP c.nF
      let ctx' := ctx.insertSlot (UInt32.ofNat limit') hci
      installSumCtorsH nP cs ctx' limit' ⟨ci :: env.consts⟩ (indTrie.overlay ci)

def checkNativeRulesCached {md : Mode} (ctx₂ : FinalHEnv md) (limit₂ : Nat)
    (rlps : List LevelParam) (T : Key md) (lps : List LevelParam)
    (elim : LevelParam) (large : Bool) (nP nIdx : Nat) (tty : Expr md)
    (ctors : List (Key md × Nat × Expr md × List Nat))
    (recC : Key md) (rlvls : List Level) :
    Nat → Nat → CheckCache md → LiftCache md → SilentM md (NativeRulesRes md)
  | 0, _, cache, lc => .ok ⟨[], cache, lc⟩
  | k + 1, j, cache, lc =>
    match structRecRhsRDirect T lps elim large nP nIdx tty ctors recC rlvls j with
    | none => .error ()
    | some rhs =>
      let (rhsH, lc1, c1) := hLiftExprIC rhs lc cache
      if !(hAllLevelParamsDefined rlps rhsH && HExpr.looseBVarsBounded 0 rhsH && !HExpr.hasFvar rhsH) then
        .error ()
      else
        let ⟨okRes, c2⟩ := hConstsResolveAtAllowC ctx₂ limit₂ recC rhsH c1
        if !okRes then .error ()
        else
          match checkNativeRulesCached ctx₂ limit₂ rlps T lps elim large nP nIdx tty ctors
              recC rlvls k (j + 1) c2 lc1 with
          | .error _ => .error ()
          | .ok rr => .ok ⟨rhs :: rr.rhss, rr.cache, rr.lc⟩

/-- Cached recursor check matching `NativeRecRunJ` directly (skips redundant `infer recTy` +
`ensureSort` over giant structure/class recursor types, and uses `hexprEqFO` O(1) fast-path!). -/
def checkNativeRecCached {md : Mode} (fuel : Nat) (pre : Bool) (ctx₂ : FinalHEnv md) (limit₂ : Nat)
    (p : NativeParts md) (cvTa : ConstantVal md) (ctorsA : List (ConstantVal md × Nat))
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md) :
    SilentM md (NativeRecRes md) :=
  if !(nativeRecLpsOkFO p.toInductiveShape && p.recPinned) then .error ()
  else
    match checkConstantValCached fuel pre ctx₂ limit₂ p.cvR cache lc uc with
    | .error _ => .error ()
    | .ok r0 =>
      let T := p.cvT.name
      let lps := p.cvT.levelParams
      let ctors := nativeCtors4FO ctorsA p.kinds
      match structRecTyRDirect T lps p.elim p.large p.nP p.nIdx cvTa.type ctors with
      | none => .error ()
      | some recTy =>
        let (recTyH, lc1, c1) := hLiftExprIC recTy r0.lc r0.cache
        if !(hAllLevelParamsDefined p.cvR.levelParams recTyH &&
            HExpr.looseBVarsBounded 0 recTyH && !HExpr.hasFvar recTyH) then
          .error ()
        else
          let ⟨okRes, c1a⟩ := hConstsResolveAtC ctx₂ limit₂ recTyH c1
          if !okRes then .error ()
          else
            let deqRes : CacheBoolRes md :=
              if hexprEqFO r0.typeH recTyH then .ok true c1a
              else isDefEqCached fuel ctx₂ 0 r0.typeH recTyH c1a
            match deqRes with
            | .ok true c2 =>
              let cvRa : ConstantVal md := ⟨p.cvR.name, p.cvR.levelParams, recTy⟩
              match checkNativeRulesCached ctx₂ limit₂ p.cvR.levelParams T lps p.elim p.large
                  p.nP p.nIdx cvTa.type ctors p.cvR.name (levelParamsToLevels p.cvR.levelParams)
                  ctors.length 0 c2 lc1 with
              | .error _ => .error ()
              | .ok rr => .ok ⟨cvRa, recTyH, rr.rhss, rr.cache, rr.lc, r0.uc⟩
            | .ok false _ => .error ()
            | .err => .error ()

def liftCheckProjBodiesGo {md : Mode} (ctx : FinalHEnv md) (limit : Nat)
    (lps : List LevelParam) (nP : Nat) (src : Array (Expr md)) :
    Nat → Nat → Array (HExpr md) → CheckCache md → LiftCache md → ProjBodiesLiftRes md
  | 0, _, acc, cache, lc => ⟨true, acc, cache, lc⟩
  | rem + 1, i, acc, cache, lc =>
    let b := src.getD i (.bvar 0)
    let (bH, lc1, c1) := hLiftExprIC b lc cache
    if !(!HExpr.hasFvar bH && hAllLevelParamsDefined lps bH && HExpr.looseBVarsBounded (nP + 1) bH) then
      ⟨false, acc, c1, lc1⟩
    else
      let ⟨okRes, c2⟩ := hConstsResolveAtC ctx limit bH c1
      if !okRes then ⟨false, acc, c2, lc1⟩
      else liftCheckProjBodiesGo ctx limit lps nP src rem (i + 1) (acc.push bH) c2 lc1

def checkStructProjTableCached {md : Mode} (T C : Key md) (lps : List LevelParam)
    (nP nF : Nat) (resSort : Level) (guards : List Level) (off : Nat) (cvCa : ConstantVal md)
    (ctx₃ : FinalHEnv md) (limit₃ : Nat) (env₃ : Env md) (indTrie₃ : FinalTrie md)
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md) :
    SilentM md (CachedCheckState md) :=
  match structProjBodiesDirect T nP nF cvCa.type with
  | none => .error ()
  | some bodies =>
    if !Nat.beq bodies.size nF then .error ()
    else if !allProjFnFreeH ctx₃ limit₃ T nF then .error ()
    else if ctx₃.hasAt limit₃ (projTableName T) then .error ()
    else
      let init := ((Array.emptyWithCapacity nF).push HExpr.dummy).pop
      let r := liftCheckProjBodiesGo ctx₃ limit₃ lps nP bodies nF 0 init cache lc
      if !r.ok then .error ()
      else
        let tbl : ProjTable md := ⟨T, lps, nP, C, nF, resSort, bodies, guards, off⟩
        let htbl : HProjTable md := ⟨T, lps, nP, C, nF, resSort, r.bodies, guards, off⟩
        let ci : ConstantInfo md := .projInfo tbl
        let hci : HConstInfo md := .projInfo htbl
        let limit₄ := limit₃ + 1
        let ctx₄ := (ctx₃.insertSlot (UInt32.ofNat limit₄) hci).refreshCaps limit₄
        .ok ⟨ctx₄, limit₄, ⟨ci :: env₃.consts⟩, indTrie₃.overlay ci, r.cache, r.lc, uc⟩

def checkNativeTableCached {md : Mode} (p : NativeParts md)
    (ctorsA : List (ConstantVal md × Nat)) (sortss : List (List Level))
    (ctx₃ : FinalHEnv md) (limit₃ : Nat) (env₃ : Env md) (indTrie₃ : FinalTrie md)
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md) :
    SilentM md (CachedCheckState md) :=
  match ctorsA with
  | [] => .ok ⟨ctx₃, limit₃, env₃, indTrie₃, cache, lc, uc⟩
  | cA :: restC =>
    match restC with
    | _ :: _ => .ok ⟨ctx₃, limit₃, env₃, indTrie₃, cache, lc, uc⟩
    | [] =>
      match sortss with
      | [] => .ok ⟨ctx₃, limit₃, env₃, indTrie₃, cache, lc, uc⟩
      | sorts :: restS =>
        match restS with
        | _ :: _ => .ok ⟨ctx₃, limit₃, env₃, indTrie₃, cache, lc, uc⟩
        | [] =>
          if Nat.beq p.nIdx 0 then
            checkStructProjTableCached p.cvT.name cA.1.name p.cvT.levelParams p.nP cA.2 p.resSort
              (structProjGuardsDirect cA.1.type p.nP cA.2 sorts) 1 cA.1
              ctx₃ limit₃ env₃ indTrie₃ cache lc uc
          else .ok ⟨ctx₃, limit₃, env₃, indTrie₃, cache, lc, uc⟩

def checkNativeTailCached {md : Mode} (fuel : Nat) (pre : Bool) (limit₀ : Nat)
    (ctx₁ : FinalHEnv md) (limit₁ : Nat) (env₁ : Env md) (indTrie₁ : FinalTrie md)
    (cvTa : ConstantVal md) (p : NativeParts md) (ctorsH : List (CtorCheckedH md))
    (ctorsA : List (ConstantVal md × Nat)) (sortss : List (List Level))
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md) :
    SilentM md (CachedCheckState md) :=
  if p.large && !p.resSort.isNeverZero && decide (2 ≤ p.ctors.length) then .error ()
  else
    match openPisAtFvarsDirect (p.nP + p.nIdx) cvTa.type 0 with
    | none => .error ()
    | some tq =>
      match checkStructFieldSortsICached fuel ctx₁ limit₁ true false p.resSort p.nP
          (tq.1.drop p.nP) [] p.nIdx cache lc with
      | .error _ => .error ()
      | .ok rIdx =>
        let rNF := nativeFieldsOkH ctx₁ limit₀ p.cvT.name p.cvT.levelParams p.nP p.nIdx
          ctorsA p.kinds rIdx.cache rIdx.lc
        if !rNF.ok then .error ()
        else if !nativeRulesOkDirect p.cvR.name (levelParamsToLevels p.cvR.levelParams) .never
            p.nP p.ctors.length ctorsA p.kinds p.rhss p.cvR.type then .error ()
        else
          match installSumCtorsH p.nP ctorsH ctx₁ limit₁ env₁ indTrie₁ with
          | .error _ => .error ()
          | .ok inst =>
            let ctx₂ := inst.ctx
            let limit₂ := inst.limit
            let env₂ := inst.env
            let indTrie₂ := inst.indTrie
            match checkNativeRecCached fuel pre ctx₂ limit₂ p cvTa ctorsA rNF.cache rNF.lc uc with
            | .error _ => .error ()
            | .ok rRec =>
              if !allRecRulePlain rRec.cvRa.type p.majorIdx p.rulePrefix p.nP ctorsA then
                .error ()
              else
                let rules := sumRulesH ctx₂ limit₂ rRec.cvRa.name p.nP p.majorIdx p.rulePrefix
                  rRec.cvRa.type ctorsA rRec.rhss
                let recCi : ConstantInfo md := .recInfo rRec.cvRa p.majorIdx p.rulePrefix rules
                let (hrules, lc3) := hLiftRecRulesMemo rules rRec.lc
                let recHci : HConstInfo md :=
                  .recInfo ⟨rRec.cvRa.name, rRec.cvRa.levelParams, rRec.recTyH⟩
                    p.majorIdx p.rulePrefix hrules
                let limit₃ := limit₂ + 1
                let ctx₃ := (ctx₂.insertSlot (UInt32.ofNat limit₃) recHci).refreshCaps limit₃
                checkNativeTableCached p ctorsA sortss ctx₃ limit₃
                  ⟨recCi :: env₂.consts⟩ (indTrie₂.overlay recCi) rRec.cache lc3 rRec.uc

/-- Cached direct-fixpoint native inductive checker operating over `(FinalHEnv, CheckCache)`:
runs `checkSumIndPreCached`, `checkSumCtorsCached`, `checkStructDomsAtCached`,
`checkStructFieldSortsICached`, `checkNativeRecCached`, and `checkNativeTableCached` with
warm `CheckCache` + `LiftCache` + `UnliftCache`, proving `DeclNativeRunJ` directly! -/
def checkNativeCached {md : Mode} (fuel : Nat) (pre : Bool)
    (st : CachedCheckState md) (p₀ : NativeParts md) : SilentM md (CachedCheckState md) :=
  match st with
  | ⟨ctx, limit, env, indTrie, cache, lc, uc⟩ =>
    if !keysNodupFO (mapCtorNames p₀.ctors) then .error ()
    else if Nat.ble 1073741823 (limit + p₀.ctors.length + 3) then .error ()
    else
      match checkSumIndPreCached fuel pre ctx limit p₀.toInductiveShape cache lc uc with
      | .error _ => .error ()
      | .ok rInd =>
        let p₁ := rInd.p₁
        let pC := p₀.complete p₁
        let isRec0 := nativeRawRecFO p₀
        let caps0 := nativeCapsAtFO p₁ isRec0
        let indCi0 : ConstantInfo md := .indInfo rInd.cvTa caps0
        let indHci0 : HConstInfo md :=
          .indInfo ⟨rInd.cvTa.name, rInd.cvTa.levelParams, rInd.tyH⟩ caps0
        let limit₁ := limit + 1
        let ctx₁ := (ctx.insertSlot (UInt32.ofNat limit₁) indHci0).refreshCaps limit₁
        match openPisAtFvarsDirect pC.nP rInd.cvTa.type 0 with
        | none => .error ()
        | some tq =>
          let tDoms := mapFvarTypeD tq.1
          match checkSumCtorsCached fuel pre ctx₁ limit₁ pC.cvT.name pC.cvT.levelParams
              pC.nP pC.nIdx pC.resSort pC.isProp pC.large tDoms pC.ctors
              rInd.cache rInd.lc rInd.uc with
          | .error _ => .error ()
          | .ok rCt =>
            let ctorsA := mapCtorCheckedToVal rCt.ctorsH
            match classifyFixKindsDirect pC.cvT.name pC.cvT.levelParams pC.nP pC.nIdx ctorsA with
            | .error _ => .error ()
            | .ok kinds =>
              let p := pC.withKinds kinds
              if indCapsEqFO (nativeCapsFO p) caps0 then
                checkNativeTailCached fuel pre limit ctx₁ limit₁
                  ⟨indCi0 :: env.consts⟩ (indTrie.overlay indCi0)
                  rInd.cvTa p rCt.ctorsH ctorsA rCt.sortss rCt.cache rCt.lc rCt.uc
              else
                let isRec1 := nativeIsRecFO kinds
                let caps1 := nativeCapsAtFO p₁ isRec1
                let indCi1 : ConstantInfo md := .indInfo rInd.cvTa caps1
                let indHci1 : HConstInfo md :=
                  .indInfo ⟨rInd.cvTa.name, rInd.cvTa.levelParams, rInd.tyH⟩ caps1
                let ctx₁' := (ctx₁.insertSlot (UInt32.ofNat limit₁) indHci1).refreshCaps limit₁
                let retryCache := CheckCache.empty 512 1024 1024 256
                match checkSumCtorsCached fuel pre ctx₁' limit₁ pC.cvT.name pC.cvT.levelParams
                    pC.nP pC.nIdx pC.resSort pC.isProp pC.large tDoms pC.ctors
                    retryCache rCt.lc rCt.uc with
                | .error _ => .error ()
                | .ok rCt' =>
                  let ctorsA' := mapCtorCheckedToVal rCt'.ctorsH
                  match classifyFixKindsDirect pC.cvT.name pC.cvT.levelParams pC.nP pC.nIdx ctorsA' with
                  | .error _ => .error ()
                  | .ok kinds' =>
                    let p' := pC.withKinds kinds'
                    if indCapsEqFO (nativeCapsFO p') caps1 then
                      checkNativeTailCached fuel pre limit ctx₁' limit₁
                        ⟨indCi1 :: env.consts⟩ (indTrie.overlay indCi1)
                        rInd.cvTa p' rCt'.ctorsH ctorsA' rCt'.sortss rCt'.cache rCt'.lc rCt'.uc
                    else .error ()

/-! ## Cached modeled inductive checker (`checkModeledCached`) over `FinalHEnv` + `CheckCache` -/

structure ModeledMembersRes (md : Mode) where
  ctx     : FinalHEnv md
  limit   : Nat
  env     : Env md
  indTrie : FinalTrie md
  cache   : CheckCache md
  lc      : LiftCache md
  uc      : UnliftCache md

structure ProvisionedRecH (md : Mode) where
  slot  : Nat
  cvA   : ConstantVal md
  typeH : HExpr md
  mI    : Nat
  rP    : Nat
  rules : List (RecRule md)

structure ProvisionRecsRes (md : Mode) where
  ctxSelf   : FinalHEnv md
  limitSelf : Nat
  envSelf   : Env md
  checked   : List (ProvisionedRecH md)
  cache     : CheckCache md
  lc        : LiftCache md
  uc        : UnliftCache md

structure IotaRuleRes (md : Mode) where
  rule  : RecRule md
  cache : CheckCache md
  lc    : LiftCache md
  uc    : UnliftCache md

structure IotaRulesRes (md : Mode) where
  rules : List (RecRule md)
  cache : CheckCache md
  lc    : LiftCache md
  uc    : UnliftCache md

structure IotaFireRes (md : Mode) where
  fire  : RecRuleFire md
  cache : CheckCache md
  lc    : LiftCache md

structure CheckedModeledRecH (md : Mode) where
  slot  : Nat
  cvA   : ConstantVal md
  typeH : HExpr md
  mI    : Nat
  rP    : Nat
  rules : List (RecRule md)

structure CheckedModeledRecsRes (md : Mode) where
  recs  : List (CheckedModeledRecH md)
  lc    : LiftCache md
  uc    : UnliftCache md

structure NestedShapeRes (md : Mode) where
  ok    : Bool
  lvls  : List Level
  pins  : List (Expr md)
  cache : CheckCache md
  lc    : LiftCache md

def hFindCVAt {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (k : Key md) :
    Option (HConstantVal md) :=
  match ctx.indexedFind? limit k with
  | some hci => some hci.toConstantVal
  | none => none

def checkDefEqListCached {md : Mode} (fuel : Nat) (ctx : FinalHEnv md) (limit depth : Nat) :
    List (Expr md) → List (Expr md) → CheckCache md → LiftCache md →
    SilentM md (CacheLcRes md)
  | [], [], cache, lc => .ok ⟨cache, lc⟩
  | a :: as, b :: bs, cache, lc =>
    if exprEqFO a b then checkDefEqListCached fuel ctx limit depth as bs cache lc
    else
      let (aH, lc1, c1) := hLiftExprIC a lc cache
      let (bH, lc2, c2) := hLiftExprIC b lc1 c1
      let ⟨okA, c2a⟩ := hConstsResolveAtC ctx limit aH c2
      if !okA then .error ()
      else
        let ⟨okB, c2b⟩ := hConstsResolveAtC ctx limit bH c2a
        if !okB then .error ()
        else
          match isDefEqCached fuel ctx depth aH bH c2b with
          | .ok true c3 => checkDefEqListCached fuel ctx limit depth as bs c3 lc2
          | .ok false _ => .error ()
          | .err => .error ()
  | _, _, _, _ => .error ()

def checkTypedListCached {md : Mode} (fuel : Nat) (ctx : FinalHEnv md) (limit depth : Nat) :
    List (Expr md) → List (Expr md) → CheckCache md → LiftCache md →
    SilentM md (CacheLcRes md)
  | [], [], cache, lc => .ok ⟨cache, lc⟩
  | a :: as, t :: ts, cache, lc =>
    let (aH, lc1, c1) := hLiftExprIC a lc cache
    let (tH, lc2, c2) := hLiftExprIC t lc1 c1
    let ⟨okA, c2a⟩ := hConstsResolveAtC ctx limit aH c2
    if !okA then .error ()
    else
      let ⟨okT, c2b⟩ := hConstsResolveAtC ctx limit tH c2a
      if !okT then .error ()
      else
        match inferCached fuel ctx depth aH c2b with
        | .err => .error ()
        | .ok tyH c3 =>
          match isDefEqCached fuel ctx depth tyH tH c3 with
          | .ok true c4 => checkTypedListCached fuel ctx limit depth as ts c4 lc2
          | .ok false _ => .error ()
          | .err => .error ()
  | _, _, _, _ => .error ()

def checkAnnotListCached {md : Mode} (fuel : Nat) (ctx : FinalHEnv md) (limit depth : Nat) :
    List (Expr md) → CheckCache md → LiftCache md → SilentM md (CacheLcRes md)
  | [], cache, lc => .ok ⟨cache, lc⟩
  | a :: as, cache, lc =>
    let (aH, lc1, c1) := hLiftExprIC a lc cache
    let ⟨okA, c1a⟩ := hConstsResolveAtC ctx limit aH c1
    if !okA then .error ()
    else
      match annotateCached fuel ctx false depth aH c1a with
      | .err => .error ()
      | .ok aA c2 =>
        if hexprEqFO aA aH then checkAnnotListCached fuel ctx limit depth as c2 lc1
        else .error ()

def checkIotaSidesTyCached {md : Mode} (fuel : Nat) (ctxSelf : FinalHEnv md)
    (limitSelf depth : Nat) (alphaS lhsS rhsS : Expr md)
    (cache : CheckCache md) (lc : LiftCache md) : SilentM md (CacheLcRes md) :=
  let (alphaH, lc1, c1) := hLiftExprIC alphaS lc cache
  let (lhsH, lc2, c2) := hLiftExprIC lhsS lc1 c1
  let (rhsH, lc3, c3) := hLiftExprIC rhsS lc2 c2
  let ⟨okA, c3a⟩ := hConstsResolveAtC ctxSelf limitSelf alphaH c3
  if !okA then .error ()
  else
    let ⟨okL, c3b⟩ := hConstsResolveAtC ctxSelf limitSelf lhsH c3a
    if !okL then .error ()
    else
      let ⟨okR, c3c⟩ := hConstsResolveAtC ctxSelf limitSelf rhsH c3b
      if !okR then .error ()
      else
        match inferCached fuel ctxSelf depth lhsH c3c with
        | .err => .error ()
        | .ok tl c4 =>
          match isDefEqCached fuel ctxSelf depth tl alphaH c4 with
          | .ok true c5 =>
            match inferCached fuel ctxSelf depth rhsH c5 with
            | .err => .error ()
            | .ok tr c6 =>
              match isDefEqCached fuel ctxSelf depth tr alphaH c6 with
              | .ok true c7 => .ok ⟨c7, lc3⟩
              | .ok false _ => .error ()
              | .err => .error ()
          | .ok false _ => .error ()
          | .err => .error ()

def allNestedPinsOkH {md : Mode} (ctxSelf : FinalHEnv md) (limitSelf rP : Nat)
    (lps : List LevelParam) :
    List (Expr md) → CheckCache md → LiftCache md → BoolCacheLcRes md
  | [], cache, lc => ⟨true, cache, lc⟩
  | p :: rest, cache, lc =>
    let (pH, lc1, c1) := hLiftExprIC p lc cache
    if !(!HExpr.hasFvar pH && HExpr.looseBVarsBounded rP pH && hAllLevelParamsDefined lps pH) then
      ⟨false, c1, lc1⟩
    else
      let ⟨okR, c2⟩ := hConstsResolveAtC ctxSelf limitSelf pH c1
      if !okR then ⟨false, c2, lc1⟩
      else allNestedPinsOkH ctxSelf limitSelf rP lps rest c2 lc1

def nestedRuleShapeH {md : Mode} (ctx₂ : FinalHEnv md) (limit₂ : Nat)
    (ctxSelf : FinalHEnv md) (limitSelf : Nat) (cvName : Key md)
    (lps : List LevelParam) (tyA : Expr md) (mI rP cnP j : Nat)
    (cache : CheckCache md) (lc : LiftCache md) : NestedShapeRes md :=
  if ctx₂.hasAt limit₂ (auxKey (auxKey cvName .model) (.iota j)) && decide (rP ≤ mI) then
    match stripPisFO mI tyA with
    | none => ⟨false, [], [], cache, lc⟩
    | some p =>
      match p.2 with
      | .forallE dom _ _ =>
        match dom.getAppFn with
        | .const _D lvls =>
          let args := dom.getAppArgsFast
          let k := mI - rP
          let pins := mapLowerBVars k 0 (args.take cnP)
          if Nat.beq args.length (cnP + k) &&
              exprListEqFO (args.take cnP) (mapLiftLooseBVarsDirect k 0 pins) &&
              exprListEqFO (args.drop cnP) (mkBVarDesc k) &&
              allLevelsParamsDefined lps lvls then
            let rp := allNestedPinsOkH ctxSelf limitSelf rP lps pins cache lc
            if rp.ok then ⟨true, lvls, pins, rp.cache, rp.lc⟩
            else ⟨false, [], [], rp.cache, rp.lc⟩
          else ⟨false, [], [], cache, lc⟩
        | .bvar _ => ⟨false, [], [], cache, lc⟩ | .fvar _ _ => ⟨false, [], [], cache, lc⟩
        | .sort _ => ⟨false, [], [], cache, lc⟩ | .app _ _ => ⟨false, [], [], cache, lc⟩
        | .lam _ _ _ => ⟨false, [], [], cache, lc⟩ | .forallE _ _ _ => ⟨false, [], [], cache, lc⟩
        | .letE _ _ _ _ => ⟨false, [], [], cache, lc⟩ | .lit _ => ⟨false, [], [], cache, lc⟩
        | .proj _ _ _ => ⟨false, [], [], cache, lc⟩
      | .bvar _ => ⟨false, [], [], cache, lc⟩ | .fvar _ _ => ⟨false, [], [], cache, lc⟩
      | .sort _ => ⟨false, [], [], cache, lc⟩ | .const _ _ => ⟨false, [], [], cache, lc⟩
      | .app _ _ => ⟨false, [], [], cache, lc⟩ | .lam _ _ _ => ⟨false, [], [], cache, lc⟩
      | .letE _ _ _ _ => ⟨false, [], [], cache, lc⟩ | .lit _ => ⟨false, [], [], cache, lc⟩
      | .proj _ _ _ => ⟨false, [], [], cache, lc⟩
  else ⟨false, [], [], cache, lc⟩

def checkIotaThmCached {md : Mode} (fuel : Nat) (ctx₂ : FinalHEnv md) (limit₂ : Nat)
    (ctxSelf : FinalHEnv md) (limitSelf : Nat) (blockNames : List (Key md))
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md)
    (mI rP j : Nat) (r : RecRule md) (cvj : ConstantVal md)
    (cnP cnF : Nat) (rhsA : Expr md)
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md) :
    SilentM md (CacheLcRes md × UnliftCache md) :=
  match hFindCVAt ctx₂ limit₂ (auxKey (auxKey cvName .model) (.iota j)) with
  | none => .error ()
  | some cvtH =>
    if !natListEqFO cvtH.levelParams lps then .error ()
    else
      let (cvtTy, uc1) := hToExprMemo cvtH.type uc
      let depth := rP + cnF
      match openPisAtFvarsDirect depth cvtTy 0 with
      | none => .error ()
      | some p0 =>
        let fvs := p0.1
        let tbody := p0.2
        let targs := tbody.getAppArgsFast
        if !(isEqHeadFO tbody.getAppFn && Nat.beq targs.length 3) then .error ()
        else
          let lhsS := targs.getD 1 (.bvar 0)
          let rhsS := targs.getD 2 (.bvar 0)
          let xFvs := fvs.drop rP
          let largs := lhsS.getAppArgsFast
          if !(exprEqFO lhsS.getAppFn
                (Expr.const (renameKeyBlock blockNames cvName) (levelParamsToLevels lps)) &&
              Nat.beq largs.length (mI + 1) &&
              exprListEqFO (largs.take rP) (fvs.take rP) &&
              exprEqFO (largs.getLastD (.bvar 0))
                (Expr.mkAppN
                  (.const (renameKeyBlock blockNames r.ctor) (levelParamsToLevels cvj.levelParams))
                  (fvs.take cnP ++ xFvs)) &&
              ctorTeleOkFO cvj.type (cnP + cnF)) then .error ()
          else
            match instPisAtDirect (fvs.take cnP ++ xFvs) (renameConstsBlock blockNames cvj.type) with
            | none => .error ()
            | some p1 =>
              let cdoms := p1.1
              let cres := p1.2
              if !Nat.beq cres.getAppArgsFast.length (cnP + (mI - rP)) then .error ()
              else
                match checkDefEqListCached fuel ctxSelf limitSelf depth
                    ((largs.drop rP).take (mI - rP)) (cres.getAppArgsFast.drop cnP) cache lc with
                | .error _ => .error ()
                | .ok r1 =>
                  match checkDefEqListCached fuel ctxSelf limitSelf depth
                      (mapFvarTypeD xFvs) (cdoms.drop cnP) r1.cache r1.lc with
                  | .error _ => .error ()
                  | .ok r2 =>
                    match instPisAtDirect (fvs.take rP) (renameConstsBlock blockNames tyA) with
                    | none => .error ()
                    | some p2 =>
                      match checkDefEqListCached fuel ctxSelf limitSelf depth
                          (mapFvarTypeD (fvs.take rP)) p2.1 r2.cache r2.lc with
                      | .error _ => .error ()
                      | .ok r3 =>
                        match openPisAtFvarsDirect rP tyA 0 with
                        | none => .error ()
                        | some p3 =>
                          let fvsP := p3.1
                          match instPisAtDirect (fvsP.take cnP) cvj.type with
                          | none => .error ()
                          | some p4 =>
                            match checkDefEqListCached fuel ctxSelf limitSelf depth
                                (mapFvarTypeD (fvsP.take cnP)) p4.1 r3.cache r3.lc with
                            | .error _ => .error ()
                            | .ok r4 =>
                              match openPisAtFvarsDirect cnF p4.2 rP with
                              | none => .error ()
                              | some p5 =>
                                let xFvsP := p5.1
                                match instLamsAtDirect (fvsP ++ xFvsP) rhsA with
                                | none => .error ()
                                | some p6 =>
                                  match checkDefEqListCached fuel ctxSelf limitSelf depth
                                      (mapFvarTypeD (fvsP ++ xFvsP)) p6.1 r4.cache r4.lc with
                                  | .error _ => .error ()
                                  | .ok r5 =>
                                    let rhsApplied :=
                                      Expr.mkAppN (renameConstsBlock blockNames rhsA) fvs
                                    let (rhsSH, lcA, cA) := hLiftExprIC rhsS r5.lc r5.cache
                                    let (rhsAH, lcB, cB) := hLiftExprIC rhsApplied lcA cA
                                    let ⟨ok1, cB1⟩ := hConstsResolveAtC ctxSelf limitSelf rhsSH cB
                                    if !ok1 then .error ()
                                    else
                                      let ⟨ok2, cB2⟩ := hConstsResolveAtC ctxSelf limitSelf rhsAH cB1
                                      if !ok2 then .error ()
                                      else
                                        match isDefEqCached fuel ctxSelf depth rhsSH rhsAH cB2 with
                                        | .ok true c6 =>
                                          match checkIotaSidesTyCached fuel ctxSelf limitSelf depth
                                              (targs.getD 0 (.bvar 0)) lhsS rhsS c6 lcB with
                                          | .error _ => .error ()
                                          | .ok r7 => .ok (r7, uc1)
                                        | .ok false _ => .error ()
                                        | .err => .error ()

def checkIotaThmNCached {md : Mode} (fuel : Nat) (ctx₂ : FinalHEnv md) (limit₂ : Nat)
    (ctxSelf : FinalHEnv md) (limitSelf : Nat) (blockNames : List (Key md))
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md)
    (mI rP j : Nat) (r : RecRule md) (cvj : ConstantVal md)
    (cnP cnF : Nat) (rhsA : Expr md)
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md) :
    SilentM md (IotaFireRes md × UnliftCache md) :=
  let ns := nestedRuleShapeH ctx₂ limit₂ ctxSelf limitSelf cvName lps tyA mI rP cnP j cache lc
  if !ns.ok then .error ()
  else
    let lvls := ns.lvls
    let pins := ns.pins
    match hFindCVAt ctx₂ limit₂ (auxKey (auxKey cvName .model) (.iota j)) with
    | none => .error ()
    | some cvtH =>
      if !natListEqFO cvtH.levelParams lps then .error ()
      else
        let (cvtTy, uc1) := hToExprMemo cvtH.type uc
        let depth := rP + cnF
        match openPisAtFvarsDirect depth cvtTy 0 with
        | none => .error ()
        | some p0 =>
          let fvs := p0.1
          let tbody := p0.2
          let targs := tbody.getAppArgsFast
          if !(isEqHeadFO tbody.getAppFn && Nat.beq targs.length 3) then .error ()
          else
            let lhsS := targs.getD 1 (.bvar 0)
            let rhsS := targs.getD 2 (.bvar 0)
            let xFvs := fvs.drop rP
            let pinsF := mapInstSpineBlockDirect blockNames (fvs.take rP) (rP - 1) pins
            let largs := lhsS.getAppArgsFast
            if !(exprEqFO lhsS.getAppFn
                  (Expr.const (renameKeyBlock blockNames cvName) (levelParamsToLevels lps)) &&
                Nat.beq largs.length (mI + 1) &&
                exprListEqFO (largs.take rP) (fvs.take rP) &&
                exprEqFO (largs.getLastD (.bvar 0))
                  (Expr.mkAppN (.const (renameKeyBlock blockNames r.ctor) lvls) (pinsF ++ xFvs)) &&
                ctorTeleOkFO cvj.type (cnP + cnF)) then .error ()
            else
              match instPisAtDirect (pinsF ++ xFvs)
                  (renameConstsBlock blockNames
                    (exprInstLevelParamsFO cvj.levelParams lvls cvj.type)) with
              | none => .error ()
              | some p2 =>
                let cdoms := p2.1
                let cres := p2.2
                if !Nat.beq cres.getAppArgsFast.length (cnP + (mI - rP)) then .error ()
                else
                  match checkDefEqListCached fuel ctxSelf limitSelf depth
                      ((largs.drop rP).take (mI - rP)) (cres.getAppArgsFast.drop cnP)
                      ns.cache ns.lc with
                  | .error _ => .error ()
                  | .ok r1 =>
                    match checkDefEqListCached fuel ctxSelf limitSelf depth
                        (mapFvarTypeD xFvs) (cdoms.drop cnP) r1.cache r1.lc with
                    | .error _ => .error ()
                    | .ok r2 =>
                      match instPisAtDirect (fvs.take rP) (renameConstsBlock blockNames tyA) with
                      | none => .error ()
                      | some p3 =>
                        match checkDefEqListCached fuel ctxSelf limitSelf depth
                            (mapFvarTypeD (fvs.take rP)) p3.1 r2.cache r2.lc with
                        | .error _ => .error ()
                        | .ok r3 =>
                          match openPisAtFvarsDirect rP tyA 0 with
                          | none => .error ()
                          | some p4 =>
                            let fvsP := p4.1
                            let pinsP := mapInstSpinePlainDirect (fvsP.take rP) (rP - 1) pins
                            match checkAnnotListCached fuel ctxSelf limitSelf depth
                                pinsP r3.cache r3.lc with
                            | .error _ => .error ()
                            | .ok r3a =>
                              match instPisAtDirect pinsP
                                  (exprInstLevelParamsFO cvj.levelParams lvls cvj.type) with
                              | none => .error ()
                              | some p5 =>
                                match checkTypedListCached fuel ctxSelf limitSelf depth
                                    pinsP p5.1 r3a.cache r3a.lc with
                                | .error _ => .error ()
                                | .ok r4 =>
                                  match openPisAtFvarsDirect cnF p5.2 rP with
                                  | none => .error ()
                                  | some p6 =>
                                    let xFvsP := p6.1
                                    let crest2P := p6.2
                                    if !Nat.beq crest2P.getAppArgsFast.length (cnP + (mI - rP)) then
                                      .error ()
                                    else
                                      match instLamsAtDirect (fvsP ++ xFvsP) rhsA with
                                      | none => .error ()
                                      | some p7 =>
                                        match checkDefEqListCached fuel ctxSelf limitSelf depth
                                            (mapFvarTypeD (fvsP ++ xFvsP)) p7.1 r4.cache r4.lc with
                                        | .error _ => .error ()
                                        | .ok r5 =>
                                          let rhsApplied :=
                                            Expr.mkAppN (renameConstsBlock blockNames rhsA) fvs
                                          let (rhsSH, lcA, cA) := hLiftExprIC rhsS r5.lc r5.cache
                                          let (rhsAH, lcB, cB) := hLiftExprIC rhsApplied lcA cA
                                          let ⟨ok1, cB1⟩ := hConstsResolveAtC ctxSelf limitSelf rhsSH cB
                                          if !ok1 then .error ()
                                          else
                                            let ⟨ok2, cB2⟩ := hConstsResolveAtC ctxSelf limitSelf rhsAH cB1
                                            if !ok2 then .error ()
                                            else
                                              match isDefEqCached fuel ctxSelf depth rhsSH rhsAH cB2 with
                                              | .ok true c6 =>
                                                match checkIotaSidesTyCached fuel ctxSelf limitSelf depth
                                                    (targs.getD 0 (.bvar 0)) lhsS rhsS c6 lcB with
                                                | .error _ => .error ()
                                                | .ok r7 => .ok (⟨.nested lvls pins, r7.cache, r7.lc⟩, uc1)
                                              | .ok false _ => .error ()
                                              | .err => .error ()

def checkIotaRuleCached {md : Mode} (fuel : Nat) (ctx₂ : FinalHEnv md) (limit₂ : Nat)
    (ctxSelf : FinalHEnv md) (limitSelf : Nat) (blockNames : List (Key md))
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md)
    (mI rP j : Nat) (r : RecRule md)
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md) :
    SilentM md (IotaRuleRes md) :=
  match ctx₂.indexedFind? limit₂ r.ctor with
  | none => .error ()
  | some hci =>
    match hci with
    | .ctorInfo cvjH cnP cnF =>
      if !Nat.beq r.nfields cnF then .error ()
      else
        let (rhsH, lc1, c1) := hLiftExprIC r.rhs lc cache
        if !(HExpr.looseBVarsBounded 0 rhsH && !HExpr.hasFvar rhsH) then .error ()
        else
          let ⟨okR0, c1a⟩ := hConstsResolveAtC ctxSelf limitSelf rhsH c1
          if !okR0 then .error ()
          else
            match annotateCached fuel ctxSelf false 0 rhsH c1a with
            | .err => .error ()
            | .ok rhsAH c2 =>
              if !hAllLevelParamsDefined lps rhsAH then .error ()
              else
                let (rhsA, uc1) := hUnliftIfChanged r.rhs rhsH rhsAH uc
                if !(stripLamsFO (rP + cnF) rhsA).isSome then .error ()
                else
                  match inferCached fuel ctxSelf 0 rhsAH c2 with
                  | .err => .error ()
                  | .ok _ c3 =>
                    let (cvjTy, uc2) := hToExprMemo cvjH.type uc1
                    let cvj : ConstantVal md := ⟨cvjH.name, cvjH.levelParams, cvjTy⟩
                    if recRulePlainFO tyA mI rP cnP cvj.levelParams then
                      match checkIotaThmCached fuel ctx₂ limit₂ ctxSelf limitSelf blockNames
                          cvName lps tyA mI rP j r cvj cnP cnF rhsA c3 lc1 uc2 with
                      | .error _ => .error ()
                      | .ok (rThm, uc3) =>
                        .ok ⟨recRuleBitsH ctx₂ limit₂ cvName
                          { r with rhs := rhsA, ctorParams := cnP, fire := .plain,
                                   paramsBlind := false },
                          rThm.cache, rThm.lc, uc3⟩
                    else
                      match checkIotaThmNCached fuel ctx₂ limit₂ ctxSelf limitSelf blockNames
                          cvName lps tyA mI rP j r cvj cnP cnF rhsA c3 lc1 uc2 with
                      | .error _ => .error ()
                      | .ok (rThm, uc3) =>
                        .ok ⟨recRuleBitsH ctx₂ limit₂ cvName
                          { r with rhs := rhsA, ctorParams := cnP, fire := rThm.fire,
                                   paramsBlind := false },
                          rThm.cache, rThm.lc, uc3⟩
    | .axiomInfo _ => .error () | .defnInfo _ _ _ => .error () | .thmInfo _ _ => .error ()
    | .indInfo _ _ => .error () | .recInfo _ _ _ _ => .error () | .projInfo _ => .error ()

def checkIotaRulesCached {md : Mode} (fuel : Nat) (ctx₂ : FinalHEnv md) (limit₂ : Nat)
    (ctxSelf : FinalHEnv md) (limitSelf : Nat) (blockNames : List (Key md))
    (cvName : Key md) (lps : List LevelParam) (tyA : Expr md) (mI rP : Nat) :
    Nat → List (RecRule md) → CheckCache md → LiftCache md → UnliftCache md →
    SilentM md (IotaRulesRes md)
  | _, [], cache, lc, uc => .ok ⟨[], cache, lc, uc⟩
  | j, r :: rest, cache, lc, uc =>
    match checkIotaRuleCached fuel ctx₂ limit₂ ctxSelf limitSelf blockNames
        cvName lps tyA mI rP j r cache lc uc with
    | .error _ => .error ()
    | .ok r1 =>
      match checkIotaRulesCached fuel ctx₂ limit₂ ctxSelf limitSelf blockNames
          cvName lps tyA mI rP (j + 1) rest r1.cache r1.lc r1.uc with
      | .error _ => .error ()
      | .ok r2 => .ok ⟨r1.rule :: r2.rules, r2.cache, r2.lc, r2.uc⟩

def checkMemberValCached {md : Mode} (fuel : Nat) (pre : Bool) (blockNames : List (Key md))
    (ctx : FinalHEnv md) (limit : Nat) (cv : ConstantVal md)
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md) :
    SilentM md (CheckValRes md) :=
  match checkConstantValCached fuel pre ctx limit cv cache lc uc with
  | .error _ => .error ()
  | .ok r0 =>
    if keyIsModelSuffixFO r0.cv.name then .error ()
    else
      match ctx.indexedFind? limit (auxKey r0.cv.name .model) with
      | none => .error ()
      | some hci =>
        match hci with
        | .defnInfo cvmH _ _ =>
          if !natListEqFO cvmH.levelParams r0.cv.levelParams then .error ()
          else
            let renamed := renameConstsBlock blockNames r0.cv.type
            let (renH, lc1, c1) := hLiftExprIC renamed r0.lc r0.cache
            if hexprEqFO renH cvmH.type then
              .ok ⟨r0.cv, r0.typeH, c1, lc1, r0.uc⟩
            else .error ()
        | .axiomInfo _ => .error () | .thmInfo _ _ => .error () | .indInfo _ _ => .error ()
        | .ctorInfo _ _ _ => .error () | .recInfo _ _ _ _ => .error () | .projInfo _ => .error ()

def checkIndMembersCached {md : Mode} (fuel : Nat) (pre : Bool) (blockNames : List (Key md))
    (caps : IndCaps md) :
    FinalHEnv md → Nat → Env md → FinalTrie md → List (ConstantInfo md) →
    CheckCache md → LiftCache md → UnliftCache md → SilentM md (ModeledMembersRes md)
  | ctx, limit, env, indTrie, [], cache, lc, uc =>
    .ok ⟨ctx.refreshCaps limit, limit, env, indTrie, cache, lc, uc⟩
  | ctx, limit, env, indTrie, ci :: rest, cache, lc, uc =>
    match checkMemberValCached fuel pre blockNames ctx limit ci.toConstantVal cache lc uc with
    | .error _ => .error ()
    | .ok r0 =>
      match ci with
      | .indInfo _ _ =>
        let ci' : ConstantInfo md := .indInfo r0.cv caps
        let hci' : HConstInfo md := .indInfo ⟨r0.cv.name, r0.cv.levelParams, r0.typeH⟩ caps
        let limit' := limit + 1
        let ctx' := (ctx.insertSlot (UInt32.ofNat limit') hci').refreshCaps limit'
        checkIndMembersCached fuel pre blockNames caps ctx' limit'
          ⟨ci' :: env.consts⟩ (indTrie.overlay ci') rest r0.cache r0.lc r0.uc
      | .ctorInfo _ nP nF =>
        let ci' : ConstantInfo md := .ctorInfo r0.cv nP nF
        let hci' : HConstInfo md := .ctorInfo ⟨r0.cv.name, r0.cv.levelParams, r0.typeH⟩ nP nF
        let limit' := limit + 1
        let ctx' := (ctx.insertSlot (UInt32.ofNat limit') hci').refreshCaps limit'
        checkIndMembersCached fuel pre blockNames caps ctx' limit'
          ⟨ci' :: env.consts⟩ (indTrie.overlay ci') rest r0.cache r0.lc r0.uc
      | .axiomInfo _ => .error () | .defnInfo _ _ _ => .error () | .thmInfo _ _ => .error ()
      | .recInfo _ _ _ _ => .error () | .projInfo _ => .error ()

def provisionRecsCached {md : Mode} (fuel : Nat) (pre : Bool) (blockNames : List (Key md)) :
    FinalHEnv md → Nat → Env md → List (ConstantInfo md) →
    CheckCache md → LiftCache md → UnliftCache md → SilentM md (ProvisionRecsRes md)
  | ctx, limit, env, [], cache, lc, uc =>
    .ok ⟨ctx.refreshCaps limit, limit, env, [], cache, lc, uc⟩
  | ctx, limit, env, ci :: rest, cache, lc, uc =>
    match ci with
    | .recInfo _ mI rP rules =>
      match checkMemberValCached fuel pre blockNames ctx limit ci.toConstantVal cache lc uc with
      | .error _ => .error ()
      | .ok r0 =>
        let limit' := limit + 1
        let ciEmpty : ConstantInfo md := .recInfo r0.cv mI rP []
        let hciEmpty : HConstInfo md :=
          .recInfo ⟨r0.cv.name, r0.cv.levelParams, r0.typeH⟩ mI rP []
        let ctx' := (ctx.insertSlot (UInt32.ofNat limit') hciEmpty).refreshCaps limit'
        match provisionRecsCached fuel pre blockNames ctx' limit'
            ⟨ciEmpty :: env.consts⟩ rest r0.cache r0.lc r0.uc with
        | .error _ => .error ()
        | .ok rp =>
          .ok ⟨rp.ctxSelf, rp.limitSelf, rp.envSelf,
               ⟨limit', r0.cv, r0.typeH, mI, rP, rules⟩ :: rp.checked,
               rp.cache, rp.lc, rp.uc⟩
    | .axiomInfo _ => .error () | .defnInfo _ _ _ => .error () | .thmInfo _ _ => .error ()
    | .indInfo _ _ => .error () | .ctorInfo _ _ _ => .error () | .projInfo _ => .error ()

def checkModeledRecsLoop {md : Mode} (fuel : Nat) (ctx₂ : FinalHEnv md) (limit₂ : Nat)
    (ctxSelf : FinalHEnv md) (limitSelf : Nat) (blockNames : List (Key md)) :
    List (ProvisionedRecH md) → CheckCache md → LiftCache md → UnliftCache md →
    SilentM md (CheckedModeledRecsRes md)
  | [], _, lc, uc => .ok ⟨[], lc, uc⟩
  | p :: rest, cache, lc, uc =>
    match checkIotaRulesCached fuel ctx₂ limit₂ ctxSelf limitSelf blockNames
        p.cvA.name p.cvA.levelParams p.cvA.type p.mI p.rP 0 p.rules cache lc uc with
    | .error _ => .error ()
    | .ok r1 =>
      match checkModeledRecsLoop fuel ctx₂ limit₂ ctxSelf limitSelf blockNames
          rest r1.cache r1.lc r1.uc with
      | .error _ => .error ()
      | .ok r2 =>
        .ok ⟨⟨p.slot, p.cvA, p.typeH, p.mI, p.rP, r1.rules⟩ :: r2.recs, r2.lc, r2.uc⟩

def finalizeModeledRecsH {md : Mode} :
    FinalHEnv md → Env md → FinalTrie md → LiftCache md → List (CheckedModeledRecH md) →
    FinalHEnv md × Env md × FinalTrie md × LiftCache md
  | ctx, env, indTrie, lc, [] => (ctx, env, indTrie, lc)
  | ctx, env, indTrie, lc, r :: rest =>
    let ci : ConstantInfo md := .recInfo r.cvA r.mI r.rP r.rules
    let (hrules, lc1) := hLiftRecRulesMemo r.rules lc
    let hci : HConstInfo md :=
      .recInfo ⟨r.cvA.name, r.cvA.levelParams, r.typeH⟩ r.mI r.rP hrules
    let ctx1 := ctx.insertSlot (UInt32.ofNat r.slot) hci
    finalizeModeledRecsH ctx1 ⟨ci :: env.consts⟩ (indTrie.overlay ci) lc1 rest

/-- Cached modeled inductive checker operating over `(FinalHEnv, CheckCache)`:
runs `checkIndMembersCached`, `provisionRecsCached`, and `checkIotaRulesCached` directly
in `HExpr` + `CheckCache`, proving `DeclIndRunJ` directly with zero `CoreFinal`/`exprMetaFO`! -/
def checkModeledCached {md : Mode} (fuel : Nat) (pre : Bool)
    (st : CachedCheckState md) (block : List (ConstantInfo md)) :
    SilentM md (CachedCheckState md) :=
  match st with
  | ⟨ctx, limit, env, indTrie, cache, lc, uc⟩ =>
    if Nat.ble 1073741823 (limit + block.length + 1) then .error ()
    else if !recsFormSuffixFO block then .error ()
    else
      let recs := filterRecs block
      let nonrecs := filterNonRecs block
      let blockNames := mapConstNames block
      match checkIndMembersCached fuel pre blockNames {} ctx limit env indTrie nonrecs cache lc uc with
      | .error _ => .error ()
      | .ok rM =>
        match recs with
        | [] => .ok ⟨rM.ctx, rM.limit, rM.env, rM.indTrie, rM.cache, rM.lc, rM.uc⟩
        | _ :: _ =>
          if !hOptIsEqA (rM.ctx.indexedFind? rM.limit eqName) then .error ()
          else
            let recCache := CheckCache.empty 256 512 512 128
            match provisionRecsCached fuel pre blockNames rM.ctx rM.limit rM.env recs
                recCache rM.lc rM.uc with
            | .error _ => .error ()
            | .ok rP =>
              match checkModeledRecsLoop fuel rP.ctxSelf rM.limit rP.ctxSelf rP.limitSelf
                  blockNames rP.checked rP.cache rP.lc rP.uc with
              | .error _ => .error ()
              | .ok rC =>
                let (ctxOut, envOut, indTrieOut, lcOut) :=
                  finalizeModeledRecsH rP.ctxSelf rM.env rM.indTrie rC.lc rC.recs
                .ok ⟨ctxOut.refreshCaps rP.limitSelf, rP.limitSelf, envOut, indTrieOut,
                     rM.cache, lcOut, rC.uc⟩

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
  | ⟨ctx, limit, env, indTrie, cache, lc, uc⟩ =>
    let okQuot := !basisKindIsQuotFO kind || hOptIsEqA (ctx.indexedFind? limit eqName)
    if !okQuot then .error ()
    else
      match seqInstallList ctx limit env indTrie lc kind.declsA with
      | .error _ => .error ()
      | .ok (ctx', limit', env', indTrie', lc') =>
        .ok ⟨ctx', limit', env', indTrie', cache, lc', uc⟩

/-- Sequential incremental declaration checker: checks `d` via `CachedFinal`, inserts the
newly checked `HConstInfo` directly into `st.ctx` (no upfront `planned` list required!),
and preserves `st.cache` warm across declarations (`CacheOk` weakens monotonically by `EnvExt`!). -/
def checkDeclCachedFinalSeq {md : Mode} (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (st : CachedCheckState md) (d : Declaration md) : SilentM md (CachedCheckState md) :=
  if Nat.ble 1073741823 st.limit then .error ()
  else if !declAnchorOkFO d then .error ()
  else
  match st with
  | ⟨ctx, limit, env, indTrie, cache, lc, uc⟩ =>
  let cache := cache.bumpIntern
  match d with
  | .defnDecl cv value hint =>
    if keyIsCompilerTrustFO cv.name then .error ()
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
                  let (jv, uc2) := hUnliftIfChanged value valH jvH uc1
                  let ci : ConstantInfo md := .defnInfo cv' jv hint
                  let hci : HConstInfo md := .defnInfo ⟨cv'.name, cv'.levelParams, tyH'⟩ jvH hint
                  let limit2 := limit + 1
                  let env2 : Env md := ⟨ci :: env.consts⟩
                  let indTrie2 := indTrie.overlay ci
                  -- Fast path for 99.998% of definitions: `ctx` is dead after `insertSlot` (RC=1, zero KeyTable copy!).
                  if !(keyListContainsFO natOpNames cv'.name || keyListContainsFO natDivModNames cv'.name) then
                    let ctx2 := (ctx.insertSlot (UInt32.ofNat limit2) hci).refreshCaps limit2
                    .ok ⟨ctx2, limit2, env2, indTrie2, c4, lc2, uc2⟩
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
                        | .ok c6 => .ok ⟨ctx2, limit2, env2, indTrie2, c6, lc2, uc2⟩
                        | .error _ => .error ()
                      else .ok ⟨ctx2, limit2, env2, indTrie2, c5, lc2, uc2⟩
                | _ => .error ()
  | .thmDecl cv value =>
    if keyIsCompilerTrustFO cv.name then .error ()
    else
      match checkConstantValCached fuel preAnnotated ctx limit cv cache lc uc with
      | .error _ => .error ()
      | .ok ⟨cv', tyH', c1, lc1, uc1⟩ =>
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
                        .ok ⟨ctx', limit', ⟨ci :: env.consts⟩, indTrie.overlay ci, c6, lc2, uc2⟩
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
            | .ok ⟨_, _, c1, lc2, uc1⟩ => .ok ⟨ctx, limit, env, indTrie, c1, lc2, uc1⟩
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
                  .ok ⟨ctx', limit', ⟨ci :: env.consts⟩, indTrie.overlay ci, c4, lc2, uc1⟩
                | _ => .error ()
  | .axiomDecl cv =>
    if keyEqArr cv.name quotSoundName then
      if quotSoundAxiomCanonEqFO cv then .ok ⟨ctx, limit, env, indTrie, cache, lc, uc⟩ else .error ()
    else if keyIsCompilerTrustAxiomFO cv.name then
      if (anchorMismatch?FO cv).isNone then
        if (ctx.indexedFind? limit cv.name).isSome then .error ()
        else if keyIsTrustCompilerFO cv.name then
          match checkConstantValCached fuel preAnnotated ctx limit cv cache lc uc with
          | .ok ⟨_, _, c1, lc1, uc1⟩ => .ok ⟨ctx, limit, env, indTrie, c1, lc1, uc1⟩
          | .error _ => .error ()
        else if !natListNodupFO cv.levelParams then .error ()
        else
          let (tyH, lc1) := hOfExprMemo cv.type lc
          if !HExpr.looseBVarsBounded 0 tyH then .error ()
          else if HExpr.hasFvar tyH then .error ()
          else if !hAllLevelParamsDefined cv.levelParams tyH then .error ()
          else .ok ⟨ctx, limit, env, indTrie, cache, lc1, uc⟩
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
          .ok ⟨ctx', limit', ⟨ci :: env.consts⟩, indTrie.overlay ci, c1, lc1, uc1⟩
        else if keyEqArr cvA.name propextName || keyEqArr cvA.name choiceName then .error ()
        else if keyEqArr cvA.name sorryAxName then .ok ⟨ctx, limit, env, indTrie, c1, lc1, uc1⟩
        else .error ()
  | .basisDecl kind => seqInstallBasis ⟨ctx, limit, env, indTrie, cache, lc, uc⟩ kind
  | .indDecl block nP =>
    let (shapeOk, cache0, lc0) := hIndShapeOkC ctx limit block cache lc
    if !shapeOk then .error ()
    else
      match basisPinHitFO block with
      | some kind => seqInstallBasis ⟨ctx, limit, env, indTrie, cache0, lc0, uc⟩ kind
      | none =>
        if indParamsOkFO nP block then
          match nativeParts?FO nP block with
          | some p =>
            if (ctx.indexedFind? limit (auxKey p.cvT.name .model)).isSome then
              checkModeledCached fuel preAnnotated
                ⟨ctx, limit, env, indTrie, cache0, lc0, uc⟩ block
            else
              checkNativeCached fuel preAnnotated
                ⟨ctx, limit, env, indTrie, cache0, lc0, uc⟩ p
          | none =>
            checkModeledCached fuel preAnnotated
              ⟨ctx, limit, env, indTrie, cache0, lc0, uc⟩ block
        else .error ()
  | .quotDecl k cv =>
    if quotPinHitFO k cv then
      match k with
      | .type => seqInstallBasis ⟨ctx, limit, env, indTrie, cache, lc, uc⟩ .quotK
      | .ctor | .lift | .ind | .sound => .ok ⟨ctx, limit, env, indTrie, cache, lc, uc⟩
    else .error ()

def checkDeclsCachedFinalSeqLoop {md : Mode} (fuel : Nat) (preAnnotated : Bool)
    (ev : Evidences md) :
    CachedCheckState md → List (Declaration md) → SilentM md (CachedCheckState md)
  | st, [] => .ok st
  | st, d :: ds =>
    match checkDeclCachedFinalSeq fuel preAnnotated ev st d with
    | .error _ => .error ()
    | .ok st' => checkDeclsCachedFinalSeqLoop fuel preAnnotated ev st' ds

/-- Full sequential incremental cached checker from `Env.empty` (no `planned` required). -/
def checkDeclsCachedFinalSeq {md : Mode} (fuel : Nat) (preAnnotated : Bool) (ev : Evidences md)
    (ds : List (Declaration md)) : SilentM md (Env md) :=
  let st0 : CachedCheckState md :=
    ⟨FinalHEnv.empty 256 true, 0, Env.empty, KeyTrie.empty, CheckCache.empty,
     LiftCache.empty 65536, UnliftCache.empty 65536⟩
  match checkDeclsCachedFinalSeqLoop fuel preAnnotated ev st0 ds with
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

end Ix.Kernel
