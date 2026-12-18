module

public import IxCK.Kernel.Checker.Silent
public import IxCK.Kernel.Checker.LevelFast
public import IxCK.Kernel.Checker.PrimOps

@[expose] public section

/-!
# Shared non-mutual first-order helpers for `CoreFast` and `CoreFinal` (`CoreHelpers`)

Holds all pure, non-mutual, closure-free first-order destructors, classifiers,
indexed trie predicates, spine/β-peeling utilities, and `Nat` offset/equation
helpers shared by both `IxCK/Kernel/Checker/CoreFast.lean` and
`IxCK/Kernel/Checker/CoreFinal.lean`. Keeping these helpers in their own leaf
module prevents `CoreFinal` (and the `IxVM::verify_claim` circuit closure) from
importing `CoreFast`'s separate indexed mutual recursion block.
-/

namespace Ix.Kernel

/-- Large default fuel (`2^62 - 1`, matching `fastLevelFuel`) for unconditional exact Fuel Erasure
at external non-erased entrypoints. -/
def fastCheckFuel : Nat := fastLevelFuel

/-- Convert a fueled `Option α` into `SilentM md α`. -/
@[inline] def liftOptSilent {α : Type} : Option α → SilentM md α
  | some a => .ok a
  | none => .error ()

/-- Whether `c` is one of the fourteen certified binary `Nat` fast-path ops. -/
@[inline] def isNatBinOp : Key md → Bool
  | .role r =>
    roleEqFO r .natAdd || roleEqFO r .natSub || roleEqFO r .natMul ||
    roleEqFO r .natPow || roleEqFO r .natBeq || roleEqFO r .natBle ||
    roleEqFO r .natDiv || roleEqFO r .natMod || roleEqFO r .natGcd ||
    roleEqFO r .natLand || roleEqFO r .natLor || roleEqFO r .natXor ||
    roleEqFO r .natShiftLeft || roleEqFO r .natShiftRight
  | .id _ => false
  | .aux _ _ => false

/-- Cheap O(1) literal test (zero wildcard join point). -/
@[inline] def exprIsLitFO : Expr md → Bool
  | .lit _ => true
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
  | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
  | .letE _ _ _ _ => false | .proj _ _ _ => false

/-- Cheap O(1) lambda tag test (zero wildcard join point). -/
@[inline] def exprIsLamFO : Expr md → Bool
  | .lam _ _ _ => true
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
  | .app _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- Cheap O(1) test for expressions that `whnfCore` may inspect beyond returning `.ok e`
(`.app`, `.proj`, `.letE`, `.bvar`), avoiding cross-circuit calls on values. -/
@[inline] def exprNeedsWhnfCoreFO : Expr md → Bool
  | .app _ _ => true | .proj _ _ _ => true | .letE _ _ _ _ => true | .bvar _ => true
  | .sort _ => false | .fvar _ _ => false | .forallE _ _ _ => false
  | .lam _ _ _ => false | .const _ _ => false | .lit _ => false

@[inline] def proofFastIsYesFO : ProofFastResult → Bool
  | .yes => true | .no => false | .slow => false

@[inline] def proofFastIsNoFO : ProofFastResult → Bool
  | .no => true | .yes => false | .slow => false

/-- Pure 2-arg check that the first `n` leading `∀` binders of `ty` all carry
`.never` `BinderMeta` (globally memoized by `(ty, n)`). -/
def slotsNeverFO : Expr md → Nat → Bool
  | _, 0 => true
  | .forallE _ body mb, n + 1 => mb.pw.isNever && slotsNeverFO body n
  | .bvar _, _ + 1 => false | .fvar _ _, _ + 1 => false | .sort _, _ + 1 => false
  | .const _ _, _ + 1 => false | .app _ _, _ + 1 => false | .lam _ _ _, _ + 1 => false
  | .letE _ _ _ _, _ + 1 => false | .lit _, _ + 1 => false | .proj _ _ _, _ + 1 => false

/-- Single-pass spine view with arguments in outermost-first (reversed) order. -/
structure AppSpineRev (md : Mode) where
  fn : Expr md
  argsRev : List (Expr md)

/-- 1-argument memoized spine decomposition collecting arguments in last-to-first
order (zero reversal, shared across `classifyStuckFO` and `closedCtorHead*`). -/
def collectAppSpineRev (e : Expr md) : AppSpineRev md :=
  match e with
  | .app f a =>
    let sp := collectAppSpineRev f
    ⟨sp.fn, a :: sp.argsRev⟩
  | .bvar _ => ⟨e, []⟩ | .fvar _ _ => ⟨e, []⟩ | .sort _ => ⟨e, []⟩
  | .const _ _ => ⟨e, []⟩ | .lam _ _ _ => ⟨e, []⟩ | .forallE _ _ _ => ⟨e, []⟩
  | .letE _ _ _ _ => ⟨e, []⟩ | .lit _ => ⟨e, []⟩ | .proj _ _ _ => ⟨e, []⟩

/-- Output of peeling leading `.never`-gated λ binders over closed arguments. -/
structure BetaPeelStep (md : Mode) where
  expr : Expr md
  subsRev : List (Expr md)
  rest : List (Expr md)

/-- Pure 3-arg `.never`-gated λ-spine peeler outside `reduceNatFast._mutual`
(zero `fuel`, zero `ctx`, zero `depth`, zero per-arg `bvarBoundFO`). -/
def peelBetaNeverFO (e : Expr md) (subsRev : List (Expr md))
    (args : List (Expr md)) : BetaPeelStep md :=
  match args with
  | [] => ⟨e, subsRev, []⟩
  | arg :: rest =>
    match e with
    | .lam _ body mb =>
      if mb.pw.isNever then
        let subs' := arg :: subsRev
        match rest with
        | [] => ⟨body, subs', []⟩
        | _ :: _ => peelBetaNeverFO body subs' rest
      else ⟨e, subsRev, args⟩
    | .bvar _ => ⟨e, subsRev, args⟩
    | .fvar _ _ => ⟨e, subsRev, args⟩
    | .sort _ => ⟨e, subsRev, args⟩
    | .const _ _ => ⟨e, subsRev, args⟩
    | .app _ _ => ⟨e, subsRev, args⟩
    | .forallE _ _ _ => ⟨e, subsRev, args⟩
    | .letE _ _ _ _ => ⟨e, subsRev, args⟩
    | .lit _ => ⟨e, subsRev, args⟩
    | .proj _ _ _ => ⟨e, subsRev, args⟩

/-- Dispatch action after `runBetaPeelNeverFO` over closed `args`. -/
inductive BetaPeelAction (md : Mode) where
  | done (e' : Expr md)
  | cont (e' : Expr md)
  | cert (lamFn : Expr md) (subsRev : List (Expr md)) (rest : List (Expr md))

/-- Pure 2-arg `.never`-β fast path: peels all leading `.never` λs, runs ONE bulk
`instantiateListClosedFO` at exit when peeled completely, or returns `.cert` only
upon hitting a rare non-`.never` λ binder. -/
def runBetaPeelNeverFO (fn : Expr md) (args : List (Expr md)) : BetaPeelAction md :=
  let bp := peelBetaNeverFO fn [] args
  match bp.rest with
  | [] =>
    let e' := instantiateListClosedFO bp.expr bp.subsRev 0
    if exprIsLamFO e' then .done e' else .cont e'
  | _ :: _ =>
    if exprIsLamFO bp.expr then .cert bp.expr bp.subsRev bp.rest
    else .cont (Expr.mkAppN (instantiateListClosedFO bp.expr bp.subsRev 0) bp.rest)

/-- Pure 2-arg direct ι-rule reduct builder: when `rhsInst` is a `.lam` and all
`rhsArgs` are bvar-closed, peels leading `.never` λs via `peelBetaNeverFO` and
runs one bulk `instantiateListClosedFO` instead of constructing an intermediate
β-redex spine via `Expr.mkAppN`. -/
def iotaApplyRhsFO (rhsInst : Expr md) (rhsArgs : List (Expr md)) : Expr md :=
  if exprIsLamFO rhsInst && allBVarClosedFO rhsArgs then
    let bp := peelBetaNeverFO rhsInst [] rhsArgs
    let body' := instantiateListClosedFO bp.expr bp.subsRev 0
    match bp.rest with
    | [] => body'
    | _ :: _ => Expr.mkAppN body' bp.rest
  else Expr.mkAppN rhsInst rhsArgs

/-- Cheap O(1) syntactic filter for ALL kernel native ops (`Nat` + 19 non-`Nat` ops):
1-arg or 2-arg `.app` headed by `.const (.role _) []`, OR 3-arg `.app` headed by
`.const (.role .bitVecUlt) []` (role index 86). Zero `ctx` load, zero calls. -/
@[inline] def isNativeRedCandidate : Expr md → Bool
  | .app f _ =>
    match f with
    | .const c us =>
      match us with
      | [] =>
        match c with
        | .role _ => true
        | .id _ => false
        | .aux _ _ => false
      | _ :: _ => false
    | .app f₁ _ =>
      match f₁ with
      | .const c us =>
        match us with
        | [] =>
          match c with
          | .role _ => true
          | .id _ => false
          | .aux _ _ => false
        | _ :: _ => false
      | .app f₂ _ =>
        match f₂ with
        | .const c us =>
          match us with
          | [] =>
            match c with
            | .role r => Nat.beq r.toIdx 86
            | .id _ => false
            | .aux _ _ => false
          | _ :: _ => false
        | .bvar _ => false | .fvar _ _ => false | .sort _ => false
        | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
        | .letE _ _ _ _ => false | .lit _ => false | .proj _ _ _ => false
      | .bvar _ => false | .fvar _ _ => false | .sort _ => false
      | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
      | .lit _ => false | .proj _ _ _ => false
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- Check whether `k` is one of the 7 arity-1 non-`Nat` primitive op role keys. -/
@[inline] def isPrimUn1KeyFO : Key md → Bool
  | .role r =>
    let idx := r.toIdx
    Nat.beq idx 38 || Nat.beq idx 75 || Nat.beq idx 79 ||
      Nat.beq idx 90 || Nat.beq idx 100 || Nat.beq idx 101 || Nat.beq idx 102
  | .id _ => false
  | .aux _ _ => false

/-- Check whether `k` is one of the 11 arity-2 non-`Nat` primitive op role keys. -/
@[inline] def isPrimBin2KeyFO : Key md → Bool
  | .role r =>
    let idx := r.toIdx
    Nat.beq idx 76 || Nat.beq idx 77 || Nat.beq idx 78 ||
      Nat.beq idx 80 || Nat.beq idx 81 || Nat.beq idx 82 ||
      Nat.beq idx 85 || Nat.beq idx 87 || Nat.beq idx 92 ||
      Nat.beq idx 98 || Nat.beq idx 99
  | .id _ => false
  | .aux _ _ => false

/-- Cheap O(1) syntactic filter for the only expression shapes that
`reduceNatFast` can ever reduce (1-arg or 2-arg level-0 `.role` op),
avoiding cross-circuit calls to `reduceNatFast` on non-`Nat` terms. -/
@[inline] def isNatRedCandidate : Expr md → Bool
  | .app f _ =>
    match f with
    | .const c us =>
      match us with
      | [] =>
        match c with
        | .role _ => true
        | .id _ => false
        | .aux _ _ => false
      | _ :: _ => false
    | .app f₁ _ =>
      match f₁ with
      | .const c us =>
        match us with
        | [] =>
          match c with
          | .role _ => true
          | .id _ => false
          | .aux _ _ => false
        | _ :: _ => false
      | .bvar _ => false | .fvar _ _ => false | .sort _ => false
      | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
      | .letE _ _ _ _ => false | .lit _ => false | .proj _ _ _ => false
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- First-order check that every `(idx, ty)` leaf in `xs` occurs in `ys`
(replaces `xs.all (fun l => ys.contains l)` without closures). -/
def fvarLeavesSubset : List (Nat × Expr md) → List (Nat × Expr md) → Bool
  | [], _ => true
  | l :: rest, ys => fvarLeafContainsFO ys l && fvarLeavesSubset rest ys

/-- First-order check that every `.fvar idx ty` occurring in `e` has a
well-scoped type annotation (`ty.wscopedB idx = true`). 1-argument function
memoizable by heap pointer across all depths; skips closed subtrees in O(1). -/
def fvarTypesWscopedFO (e : Expr md) : Bool :=
  if Nat.beq (fvarBoundFO e) 0 then true
  else
    match e with
    | .bvar _ => true
    | .sort _ => true
    | .const _ _ => true
    | .lit _ => true
    | .fvar idx ty => Nat.ble (fvarBoundFO ty) idx && fvarTypesWscopedFO ty
    | .app f a => fvarTypesWscopedFO f && fvarTypesWscopedFO a
    | .lam ty body _ => fvarTypesWscopedFO ty && fvarTypesWscopedFO body
    | .forallE ty body _ => fvarTypesWscopedFO ty && fvarTypesWscopedFO body
    | .letE ty val body _ =>
      fvarTypesWscopedFO ty && fvarTypesWscopedFO val && fvarTypesWscopedFO body
    | .proj _ _ sub => fvarTypesWscopedFO sub

/-- First-order exact `Expr.wscopedB d e`: O(1) shallow range check
(`fvarBoundFO e ≤ d`) followed by 1-argument pointer-memoized
`fvarTypesWscopedFO`. -/
@[inline] def wscopedFO (d : Nat) (e : Expr md) : Bool :=
  Nat.ble (fvarBoundFO e) d && fvarTypesWscopedFO e

/-- First-order `es.all (·.wscopedB d)` without closures. -/
def exprListWscopedFO (d : Nat) : List (Expr md) → Bool
  | [] => true
  | e :: rest => wscopedFO d e && exprListWscopedFO d rest

/-- Direct structural membership `(idx, ty) ∈ e.fvarLeaves` without allocating
`fvarLeaves` lists or calling `List.append`. Prunes subtrees with
`fvarBoundFO e ≤ idx` in O(1) (sound unconditionally, exact on well-scoped
terms) and memoizes globally on `(idx, ty, e)` across DAGs. -/
def exprHasFvarLeafFO (idx : Nat) (ty : Expr md) (e : Expr md) : Bool :=
  if Nat.ble (fvarBoundFO e) idx then false
  else
    match e with
    | .bvar _ => false
    | .sort _ => false
    | .const _ _ => false
    | .lit _ => false
    | .fvar j ty' =>
      (Nat.beq idx j && exprEqFO ty ty') || exprHasFvarLeafFO idx ty ty'
    | .app f a => exprHasFvarLeafFO idx ty f || exprHasFvarLeafFO idx ty a
    | .lam t b _ => exprHasFvarLeafFO idx ty t || exprHasFvarLeafFO idx ty b
    | .forallE t b _ => exprHasFvarLeafFO idx ty t || exprHasFvarLeafFO idx ty b
    | .letE t v b _ =>
      exprHasFvarLeafFO idx ty t || exprHasFvarLeafFO idx ty v || exprHasFvarLeafFO idx ty b
    | .proj _ _ sub => exprHasFvarLeafFO idx ty sub

/-- Direct structural subset check `e.fvarLeaves ⊆ target.fvarLeaves` without
allocating `fvarLeaves` lists or calling `List.append`. Skips closed subtrees
in O(1), uses hereditary closure on `.fvar` leaves (checking `(idx, ty)` once
in `target` without re-walking `ty`), and memoizes on `(target, e)`. -/
def exprFvarLeavesSubFO (target : Expr md) (e : Expr md) : Bool :=
  if Nat.beq (fvarBoundFO e) 0 then true
  else
    match e with
    | .bvar _ => true
    | .sort _ => true
    | .const _ _ => true
    | .lit _ => true
    | .fvar idx ty => exprHasFvarLeafFO idx ty target
    | .app f a => exprFvarLeavesSubFO target f && exprFvarLeavesSubFO target a
    | .lam ty body _ => exprFvarLeavesSubFO target ty && exprFvarLeavesSubFO target body
    | .forallE ty body _ => exprFvarLeavesSubFO target ty && exprFvarLeavesSubFO target body
    | .letE ty val body _ =>
      exprFvarLeavesSubFO target ty && exprFvarLeavesSubFO target val &&
        exprFvarLeavesSubFO target body
    | .proj _ _ sub => exprFvarLeavesSubFO target sub

/-- First-order check that every expression in `es` has all its `fvar` leaves
present in `target` (zero `List.append`, zero `Expr.fvarLeaves`). -/
def exprListFvarLeavesSubFO (target : Expr md) : List (Expr md) → Bool
  | [] => true
  | e :: rest => exprFvarLeavesSubFO target e && exprListFvarLeavesSubFO target rest

/-- First-order lookup of the recursor rule matching constructor key `cj`
(replaces `rules.find? (fun r' => r'.ctor == cj)` without closures). -/
def findRecRuleByCtor (cj : Key md) : List (RecRule md) → Option (RecRule md)
  | [] => none
  | r :: rest => if keyEqFO r.ctor cj then some r else findRecRuleByCtor cj rest

/-- Whether `a` and `b` are both applications headed by the same constant name
or the same free-variable index (cheap O(spine depth) gate for `defeqCoreFast`'s
pre-`propIrrel` / pre-delta spine congruence fast path). -/
def sameAppHeadFast (a b : Expr md) : Bool :=
  match a with
  | .app f₁ _ =>
    match b with
    | .app f₂ _ =>
      match f₁.getAppFn with
      | .const n₁ _ =>
        match f₂.getAppFn with
        | .const n₂ _ => keyEqFO n₁ n₂
        | .bvar _ => false | .fvar _ _ => false | .sort _ => false
        | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
        | .letE _ _ _ _ => false | .lit _ => false | .proj _ _ _ => false
      | .fvar i _ =>
        match f₂.getAppFn with
        | .fvar j _ => Nat.beq i j
        | .bvar _ => false | .sort _ => false | .const _ _ => false
        | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
        | .letE _ _ _ _ => false | .lit _ => false | .proj _ _ _ => false
      | .bvar _ => false | .sort _ => false | .app _ _ => false
      | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
      | .lit _ => false | .proj _ _ _ => false
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-! ## Non-mutual shallow destructors & classifiers (0 closures, 1-level matches) -/

/-- Flattened constant head parts (avoids nested `Prod`). -/
structure ConstHead (md : Mode) where
  name : Key md
  levels : List Level

/-- Flattened binder parts for `exprAsLam?` / `exprAsForall?`. -/
structure BinderParts (md : Mode) where
  ty : Expr md
  body : Expr md
  bmeta : BinderMeta

/-- Flattened matched pair of binders for telescope-batched `defeqTeleFast`. -/
structure BinderPair (md : Mode) where
  ty₁ : Expr md
  body₁ : Expr md
  m₁ : BinderMeta
  ty₂ : Expr md
  body₂ : Expr md
  m₂ : BinderMeta

/-- Flattened projection parts for `exprAsProj?`. -/
structure ProjParts (md : Mode) where
  structName : Key md
  idx : Nat
  sub : Expr md

/-- Flattened constructor info for `ciAsCtorInfo?`. -/
structure CtorParts (md : Mode) where
  cv : ConstantVal md
  nParams : Nat
  nFields : Nat

/-- Flattened inductive info for `ciAsIndInfo?`. -/
structure IndParts (md : Mode) where
  cv : ConstantVal md
  caps : IndCaps md

/-- Flattened recursor info for `ciAsRecInfo?`. -/
structure RecParts (md : Mode) where
  cv : ConstantVal md
  majorIdx : Nat
  ruleParams : Nat
  rules : List (RecRule md)

def exprAsSort? : Expr md → Option Level
  | .sort u => some u
  | .bvar _ => none | .fvar _ _ => none | .const _ _ => none | .app _ _ => none
  | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
  | .lit _ => none | .proj _ _ _ => none

def exprAsFvarIdx? : Expr md → Option Nat
  | .fvar i _ => some i
  | .bvar _ => none | .sort _ => none | .const _ _ => none | .app _ _ => none
  | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
  | .lit _ => none | .proj _ _ _ => none

def exprAsConst? : Expr md → Option (ConstHead md)
  | .const n us => some ⟨n, us⟩
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
  | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
  | .lit _ => none | .proj _ _ _ => none

def exprAsLam? : Expr md → Option (BinderParts md)
  | .lam ty body mb => some ⟨ty, body, mb⟩
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
  | .app _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
  | .lit _ => none | .proj _ _ _ => none

def exprAsForall? : Expr md → Option (BinderParts md)
  | .forallE ty body mb => some ⟨ty, body, mb⟩
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
  | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
  | .lit _ => none | .proj _ _ _ => none

def extractBinderPair (isForall : Bool) (a b : Expr md) : Option (BinderPair md) :=
  if isForall then
    match exprAsForall? a with
    | some p₁ =>
      match exprAsForall? b with
      | some p₂ => some ⟨p₁.ty, p₁.body, p₁.bmeta, p₂.ty, p₂.body, p₂.bmeta⟩
      | none => none
    | none => none
  else
    match exprAsLam? a with
    | some p₁ =>
      match exprAsLam? b with
      | some p₂ => some ⟨p₁.ty, p₁.body, p₁.bmeta, p₂.ty, p₂.body, p₂.bmeta⟩
      | none => none
    | none => none

def exprAsProj? : Expr md → Option (ProjParts md)
  | .proj s i sub => some ⟨s, i, sub⟩
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
  | .app _ _ => none | .lam _ _ _ => none | .forallE _ _ _ => none
  | .letE _ _ _ _ => none | .lit _ => none

def exprAsStrLit? : Expr md → Option String
  | .lit l =>
    match l with
    | .strVal s => some s
    | .natVal _ => none
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
  | .app _ _ => none | .lam _ _ _ => none | .forallE _ _ _ => none
  | .letE _ _ _ _ => none | .proj _ _ _ => none

def ciAsCtorInfo? : ConstantInfo md → Option (CtorParts md)
  | .ctorInfo cv nP nF => some ⟨cv, nP, nF⟩
  | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
  | .indInfo _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none

def ciAsIndInfo? : ConstantInfo md → Option (IndParts md)
  | .indInfo cv caps => some ⟨cv, caps⟩
  | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
  | .ctorInfo _ _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none

def ciAsRecInfo? : ConstantInfo md → Option (RecParts md)
  | .recInfo cv mI rP rules => some ⟨cv, mI, rP, rules⟩
  | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
  | .indInfo _ _ => none | .ctorInfo _ _ _ => none | .projInfo _ => none

/-- Direct constant-head delta unfolding without `getAppFn`/`getAppArgsFast`/`mkAppN`
(used in `whnfFast`'s `.constHead` arm). -/
def unfoldConstHeadIdx (final : FinalTrie md) (limit : Nat) : Expr md → Option (Expr md)
  | .const n us =>
    match indexedFind? final limit n with
    | none => none
    | some ci =>
      match ci with
      | .defnInfo cv value _ =>
        if Nat.beq us.length cv.levelParams.length then
          some (exprInstLevelParamsFO cv.levelParams us value)
        else none
      | .axiomInfo _ => none | .thmInfo _ _ => none | .indInfo _ _ => none
      | .ctorInfo _ _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
  | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
  | .lit _ => none | .proj _ _ _ => none

/-- Check whether `(n, us)` applied to `nArgs` arguments is a saturated (or
over-applied) recursor, returning the exact arity `majorIdx + 1`. -/
def recArityIdx (final : FinalTrie md) (limit : Nat) (n : Key md) (us : List Level)
    (nArgs : Nat) : Option Nat :=
  match indexedFind? final limit n with
  | none => none
  | some ci =>
    match ciAsRecInfo? ci with
    | none => none
    | some rp =>
      let need := rp.majorIdx + 1
      if Nat.ble need nArgs && Nat.beq us.length rp.cv.levelParams.length then
        some need
      else none

/-- Non-mutual dispatch after reducing a `.proj` head in spine `whnfCoreFast`. -/
inductive ProjHeadAction (md : Mode) where
  | beta (lamFn : Expr md) (bArgs : List (Expr md))
  | constSpine (n : Key md) (us : List Level) (cArgs : List (Expr md))
  | stuck

def classifyProjHeadFO (fn' : Expr md) (argsRev : List (Expr md)) : ProjHeadAction md :=
  match fn' with
  | .lam _ _ _ => .beta fn' (listRevFast argsRev)
  | .const n us => .constSpine n us argsRev
  | .app _ _ =>
    let sp := collectAppSpineRev fn'
    match exprAsConst? sp.fn with
    | some hd => .constSpine hd.name hd.levels (argsRev ++ sp.argsRev)
    | none => .stuck
  | .bvar _ => .stuck | .fvar _ _ => .stuck | .sort _ => .stuck
  | .forallE _ _ _ => .stuck | .letE _ _ _ _ => .stuck | .lit _ => .stuck
  | .proj _ _ _ => .stuck

/-- Non-mutual classification of `reduceNatFast` / `reducePrimFast` candidates. -/
inductive NatRedShape (md : Mode) where
  | succ (b : Expr md)
  | pred (b : Expr md)
  | bin (c : Key md) (a b : Expr md)
  | prim
  | none

def classifyNatRedFO : Expr md → NatRedShape md
  | .app f b =>
    match f with
    | .const c us =>
      match us with
      | [] =>
        if keyEqFO c natSuccName then .succ b
        else if keyEqFO c natPredName then .pred b
        else if isPrimUn1KeyFO c then .prim
        else .none
      | _ :: _ => .none
    | .app f₁ a =>
      match f₁ with
      | .const c us =>
        match us with
        | [] =>
          if isNatBinOp c then .bin c a b
          else if isPrimBin2KeyFO c then .prim
          else .none
        | _ :: _ => .none
      | .app f₂ _ =>
        match f₂ with
        | .const c us =>
          match us with
          | [] => if keyEqFO c bitVecUltName then .prim else .none
          | _ :: _ => .none
        | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none | .app _ _ => .none
        | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
        | .lit _ => .none | .proj _ _ _ => .none
      | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none
      | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
      | .lit _ => .none | .proj _ _ _ => .none
    | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none
    | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
    | .lit _ => .none | .proj _ _ _ => .none
  | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none | .const _ _ => .none
  | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
  | .lit _ => .none | .proj _ _ _ => .none

/-- First-order `Rules.natAddLit` (zero `Decidable`). -/
@[inline] def natAddLitFO (b : Expr md) (k : Nat) : Expr md :=
  if Nat.beq k 0 then b else .app (.app (.const natAddName []) b) (.lit (.natVal k))

/-- Match `Nat.add b (.lit (.natVal (k + 1)))` for O(1) `Red.natAddSucc` major peeling. -/
inductive NatAddSuccView (md : Mode) where
  | step (b : Expr md) (k : Nat)
  | none

def matchNatAddSuccFO : Expr md → NatAddSuccView md
  | .app f arg =>
    match arg with
    | .lit l =>
      match l with
      | .natVal n =>
        match n with
        | 0 => .none
        | k + 1 =>
          match f with
          | .app fn b =>
            match fn with
            | .const c _ => if keyEqFO c natAddName then .step b k else .none
            | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none
            | .app _ _ => .none | .lam _ _ _ => .none | .forallE _ _ _ => .none
            | .letE _ _ _ _ => .none | .lit _ => .none | .proj _ _ _ => .none
          | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none | .const _ _ => .none
          | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
          | .lit _ => .none | .proj _ _ _ => .none
      | .strVal _ => .none
    | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none | .const _ _ => .none
    | .app _ _ => .none | .lam _ _ _ => .none | .forallE _ _ _ => .none
    | .letE _ _ _ _ => .none | .proj _ _ _ => .none
  | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none | .const _ _ => .none
  | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
  | .lit _ => .none | .proj _ _ _ => .none

/-- Indexed O(1) `Red.natAddSucc` major step (`Nat.add b (k+1) ↦ Nat.succ (b + k)`). -/
def natAddSuccStepIdx (final : FinalTrie md) (limit : Nat) (e : Expr md) : Option (Expr md) :=
  match matchNatAddSuccFO e with
  | .none => none
  | .step b k =>
    if natLitSupportedIdx final limit && natAddTyOkIdx final limit then
      some (.app (.const natSuccName []) (natAddLitFO b k))
    else none

/-- Flattened syntactic `Nat` offset result `(base, k, usedAdd)` matching
`(Rules.natOffsetOf e, Rules.natOffsetAdd e)` in a single pass. -/
inductive NatOffsetView (md : Mode) where
  | hit (base : Expr md) (k : Nat) (usedAdd : Bool)
  | none

/-- Single-pass first-order twin of `(Rules.natOffsetOf e, Rules.natOffsetAdd e)`. -/
def natOffsetViewFO : Expr md → NatOffsetView md
  | .lit l =>
    match l with
    | .natVal n => .hit (.lit (.natVal 0)) n false
    | .strVal _ => .none
  | .app f arg =>
    match f with
    | .const c _ =>
      if keyEqFO c natSuccName then
        match natOffsetViewFO arg with
        | .hit b k ua => .hit b (k + 1) ua
        | .none => .hit arg 1 false
      else .none
    | .app fn x =>
      match fn with
      | .const c _ =>
        if keyEqFO c natAddName then
          match arg with
          | .lit l =>
            match l with
            | .natVal m =>
              match natOffsetViewFO x with
              | .hit b k _ => .hit b (k + m) true
              | .none => .hit x m true
            | .strVal _ => .none
          | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none
          | .const _ _ => .none | .app _ _ => .none | .lam _ _ _ => .none
          | .forallE _ _ _ => .none | .letE _ _ _ _ => .none | .proj _ _ _ => .none
        else .none
      | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none | .app _ _ => .none
      | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
      | .lit _ => .none | .proj _ _ _ => .none
    | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none
    | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
    | .lit _ => .none | .proj _ _ _ => .none
  | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none | .const _ _ => .none
  | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
  | .proj _ _ _ => .none

/-- Syntactic `Nat` offset comparison action for `defeqCoreFast`/`defeqCoreFinal`. -/
inductive NatOffsetPair (md : Mode) where
  | eq (ba bb : Expr md) (needsAddTy : Bool)
  | zeroL (ba : Expr md)
  | zeroR (bb : Expr md)
  | none

/-- Check whether `a` and `b` share the same syntactic `Nat` offset (`base + k`),
or whether either side is a syntactic `+ 0` chain (`Nat.add b 0`). -/
def matchNatOffsetPairFO (a b : Expr md) : NatOffsetPair md :=
  match natOffsetViewFO a with
  | .hit ba ka uaa =>
    match natOffsetViewFO b with
    | .hit bb kb uab =>
      if Nat.beq ka kb then .eq ba bb (uaa || uab)
      else if Nat.beq ka 0 && uaa then .zeroL ba
      else if Nat.beq kb 0 && uab then .zeroR bb
      else .none
    | .none =>
      if Nat.beq ka 0 && uaa then .zeroL ba else .none
  | .none =>
    match natOffsetViewFO b with
    | .hit bb kb uab =>
      if Nat.beq kb 0 && uab then .zeroR bb else .none
    | .none => .none

/-- Non-mutual literal-major expansion tag for `iotaRecFast`. -/
inductive LitAction where
  | strExpand (s : String)
  | natCtor (n : Nat)
  | keep

def classifyLitFO : Expr md → LitAction
  | .lit l =>
    match l with
    | .strVal s => .strExpand s
    | .natVal n => .natCtor n
  | .bvar _ => .keep | .fvar _ _ => .keep | .sort _ => .keep | .const _ _ => .keep
  | .app _ _ => .keep | .lam _ _ _ => .keep | .forallE _ _ _ => .keep
  | .letE _ _ _ _ => .keep | .proj _ _ _ => .keep

/-- Non-mutual expression classification for `whnfFast`. -/
inductive WhnfKind where
  | val
  | err
  | constHead
  | redex

def classifyWhnfKind : Expr md → WhnfKind
  | .sort _ => .val
  | .fvar _ _ => .val
  | .forallE _ _ _ => .val
  | .lam _ _ _ => .val
  | .lit _ => .val
  | .letE _ _ _ _ => .err
  | .bvar _ => .err
  | .const _ _ => .constHead
  | .app _ _ => .redex
  | .proj _ _ _ => .redex

/-- Non-mutual classification of `majorToCtorFast` rescue dispatch. -/
inductive RescuePlan (md : Mode) where
  | k (rl : RecRule md) (cvj : ConstantVal md) (cnP : Nat) (T : Key md)
  | eta (rl : RecRule md) (cvj : ConstantVal md) (T : Key md)
      (cvT : ConstantVal md) (caps : IndCaps md)
  | andR (rl : RecRule md) (cvj : ConstantVal md) (cnP : Nat)
  | none

def rescuePlanIdx (final : FinalTrie md) (limit : Nat) (rules : List (RecRule md))
    (major : Expr md) : RescuePlan md :=
  if isCtorAppIdx final limit major then .none
  else
    match rules with
    | [] => .none
    | rl :: rest =>
      match rest with
      | _ :: _ => .none
      | [] =>
        match indexedFind? final limit rl.ctor with
        | none => .none
        | some cic =>
          match ciAsCtorInfo? cic with
          | none => .none
          | some cp =>
            match exprAsConst? (cp.cv.type.piResult).getAppFn with
            | none => .none
            | some hd =>
              match indexedFind? final limit hd.name with
              | none => .none
              | some ciT =>
                match ciAsIndInfo? ciT with
                | none => .none
                | some ip =>
                  if rl.k then .k rl cp.cv cp.nParams hd.name
                  else if rl.eta then .eta rl cp.cv hd.name ip.cv ip.caps
                  else if keyEqFO hd.name andName then .andR rl cp.cv cp.nParams
                  else .none

/-- Validated recursor-head lookup for `iotaRecFast`. -/
structure IotaRecHead (md : Mode) where
  recName : Key md
  us : List Level
  cv : ConstantVal md
  majorIdx : Nat
  ruleParams : Nat
  rules : List (RecRule md)
  args : List (Expr md)

def iotaRecHeadIdx (final : FinalTrie md) (limit : Nat) (e : Expr md) :
    Option (IotaRecHead md) :=
  let sp := collectAppSpineAcc e []
  match exprAsConst? sp.fn with
  | none => none
  | some hd =>
    match indexedFind? final limit hd.name with
    | none => none
    | some ci =>
      match ciAsRecInfo? ci with
      | none => none
      | some rp =>
        if Nat.beq sp.args.length (rp.majorIdx + 1) &&
            Nat.beq hd.levels.length rp.cv.levelParams.length then
          some ⟨hd.name, hd.levels, rp.cv, rp.majorIdx, rp.ruleParams, rp.rules, sp.args⟩
        else none

/-- Validated constructor-major rule match for `iotaRecFast`. -/
structure IotaMajorRule (md : Mode) where
  ctorName : Key md
  usj : List Level
  cvj : ConstantVal md
  rule : RecRule md
  margs : List (Expr md)

/-- Paired prepared major and matched recursor rule. -/
structure IotaMajorHit (md : Mode) where
  major : Expr md
  mr : IotaMajorRule md

/-- Single-lookup saturated/over-applied recursor head builder (replaces
separate `recArityIdx` + `Expr.mkAppN` + `iotaRecHeadIdx` double lookup).
Accepts `argsRev` directly from 1-arg `collectAppSpineRev`, reversing only when
the head is a saturated recursor. -/
def recHeadIdx (final : FinalTrie md) (limit : Nat) (n : Key md) (us : List Level)
    (argsRev : List (Expr md)) : Option (IotaRecHead md) :=
  match indexedFind? final limit n with
  | none => none
  | some ci =>
    match ciAsRecInfo? ci with
    | none => none
    | some rp =>
      let need := rp.majorIdx + 1
      if Nat.ble need argsRev.length && Nat.beq us.length rp.cv.levelParams.length then
        let args := listRevFast argsRev
        let recArgs := if Nat.beq argsRev.length need then args else args.take need
        some ⟨n, us, rp.cv, rp.majorIdx, rp.ruleParams, rp.rules, recArgs⟩
      else none

/-- If `e` is a fully applied constructor of a `neverZero && !eta && !unitlike && ≠ Nat`
inductive family, return its constructor key `c` for O(1) closed-ctor shortcut dispatch. -/
def closedCtorHeadIdx (final : FinalTrie md) (limit : Nat) (e : Expr md) : Option (Key md) :=
  match e with
  | .const c us =>
    match ctorShortcutHeadIdx final limit c with
    | none => none
    | some info =>
      if Nat.beq 0 info.arity && Nat.beq us.length info.ctorLevelParamsLen &&
          Nat.beq us.length info.indLevelParams.length &&
          capsNeverZeroFO info.indLevelParams us info.caps then
        some c
      else none
  | .app _ _ =>
    let sp := collectAppSpineRev e
    match sp.fn with
    | .const c us =>
      match ctorShortcutHeadIdx final limit c with
      | none => none
      | some info =>
        if Nat.beq sp.argsRev.length info.arity && Nat.beq us.length info.ctorLevelParamsLen &&
            Nat.beq us.length info.indLevelParams.length &&
            capsNeverZeroFO info.indLevelParams us info.caps then
          some c
        else none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
    | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .lam _ _ _ => none
  | .forallE _ _ _ => none | .letE _ _ _ _ => none | .lit _ => none | .proj _ _ _ => none

/-- Non-mutual classification of a pair `(a, b)` under closed-ctor shortcut. -/
inductive CtorPairAction (md : Mode) where
  | diffCtor
  | sameCtor
  | leftCtor (cA : Key md)
  | rightCtor (cB : Key md)
  | neither

def classifyCtorPairIdx (final : FinalTrie md) (limit : Nat) (a b : Expr md) :
    CtorPairAction md :=
  match closedCtorHeadIdx final limit a with
  | some cA =>
    match closedCtorHeadIdx final limit b with
    | some cB => if keyEqFO cA cB then .sameCtor else .diffCtor
    | none => .leftCtor cA
  | none =>
    match closedCtorHeadIdx final limit b with
    | some cB => .rightCtor cB
    | none => .neither

def iotaMajorRuleIdx (final : FinalTrie md) (limit : Nat) (rules : List (RecRule md))
    (major : Expr md) : Option (IotaMajorRule md) :=
  let sp := collectAppSpineAcc major []
  match exprAsConst? sp.fn with
  | none => none
  | some hd =>
    match indexedFind? final limit hd.name with
    | none => none
    | some cicj =>
      match ciAsCtorInfo? cicj with
      | none => none
      | some cp =>
        match findRecRuleByCtor hd.name rules with
        | none => none
        | some rl =>
          if Nat.beq sp.args.length (rl.ctorParams + rl.nfields) then
            some ⟨hd.name, hd.levels, cp.cv, rl, sp.args⟩
          else none

/-- Validated header check for `structEtaCertWithFast`. -/
structure StructEtaHead (md : Mode) where
  us : List Level
  aArgs : List (Expr md)
  T : Key md
  us' : List Level
  cvT : ConstantVal md
  caps : IndCaps md
  wArgs : List (Expr md)

def structEtaHeadIdx (final : FinalTrie md) (limit : Nat) (a wtb : Expr md) :
    Option (StructEtaHead md) :=
  let spA := collectAppSpineAcc a []
  match exprAsConst? spA.fn with
  | none => none
  | some hda =>
    match indexedFind? final limit hda.name with
    | none => none
    | some cic =>
      match ciAsCtorInfo? cic with
      | none => none
      | some cp =>
        if Nat.beq spA.args.length (cp.nParams + cp.nFields) then
          let spW := collectAppSpineAcc wtb []
          match exprAsConst? spW.fn with
          | none => none
          | some hdw =>
            match indexedFind? final limit hdw.name with
            | none => none
            | some ciT =>
              match ciAsIndInfo? ciT with
              | none => none
              | some ip =>
                if ip.caps.eta && optKeyEqFO ip.caps.etaCtor (some hda.name) &&
                    !keyListContainsFO reservedBasisNames hdw.name &&
                    !keyListContainsFO reservedBasisNames hda.name &&
                    Nat.beq spW.args.length ip.caps.etaParams &&
                    Nat.beq hdw.levels.length ip.cv.levelParams.length &&
                    natListEqFO cp.cv.levelParams ip.cv.levelParams &&
                    (towerSlotsAllIdx final limit hdw.name ip.caps.etaFields ||
                      recSlotsAllIdx final limit hdw.name ip.caps.etaFields) then
                  some ⟨hda.levels, spA.args, hdw.name, hdw.levels, ip.cv, ip.caps, spW.args⟩
                else none
        else none

/-- Validated header check for `structUnitCertFast`. -/
structure StructUnitHead (md : Mode) where
  us' : List Level
  cvT : ConstantVal md
  wArgs : List (Expr md)

def structUnitHeadIdx (final : FinalTrie md) (limit : Nat) (wta : Expr md) :
    Option (StructUnitHead md) :=
  let sp := collectAppSpineRev wta
  match exprAsConst? sp.fn with
  | none => none
  | some hd =>
    match indexedFind? final limit hd.name with
    | none => none
    | some ciT =>
      match ciAsIndInfo? ciT with
      | none => none
      | some ip =>
        if ip.caps.unitlike && !keyListContainsFO reservedBasisNames hd.name &&
            Nat.beq sp.argsRev.length ip.caps.unitParams &&
            Nat.beq hd.levels.length ip.cv.levelParams.length then
          some ⟨hd.levels, ip.cv, listRevFast sp.argsRev⟩
        else none

/-- First-order `ReducibilityHint.sameRegular` (nested single-scrutinee `match`,
zero 2-tuple matcher): `true` iff both hints are `.regular` at the same height. -/
@[inline] def reducibilityHintSameRegularFO (a b : ReducibilityHint) : Bool :=
  match a with
  | .regular h₁ =>
    match b with
    | .regular h₂ => Nat.beq h₁ h₂
    | .opaque => false
    | .abbrev => false
  | .opaque => false
  | .abbrev => false

/-- Non-mutual classification of `defeqCoreFast`'s equal-`regular`-hint same-head spine step. -/
inductive SameHeadAction (md : Mode) where
  | constEq (us us' : List Level) (as bs : List (Expr md))
  | fvarEq (as bs : List (Expr md))
  | none

def sameHeadMatchFO (a' b' : Expr md) : SameHeadAction md :=
  let spA := collectAppSpineRev a'
  let spB := collectAppSpineRev b'
  match spA.fn with
  | .const n us =>
    match exprAsConst? spB.fn with
    | some hd =>
      if keyEqFO n hd.name && Nat.beq spA.argsRev.length spB.argsRev.length then
        .constEq us hd.levels spA.argsRev spB.argsRev
      else .none
    | none => .none
  | .fvar i _ =>
    match exprAsFvarIdx? spB.fn with
    | some j =>
      if Nat.beq i j && Nat.beq spA.argsRev.length spB.argsRev.length then
        .fvarEq spA.argsRev spB.argsRev
      else .none
    | none => .none
  | .bvar _ => .none | .sort _ => .none | .app _ _ => .none
  | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
  | .lit _ => .none | .proj _ _ _ => .none

/-- Is the head of `e`'s application spine a projection?  The spine is read only
when `e` contains a projection node, so on any other term this is one metadata
lookup. -/
@[inline] def projHeadFO (e : Expr md) : Bool :=
  if hasLetProjFO e then
    match (collectAppSpineRev e).fn with
    | .proj _ _ _ => true
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
    | .letE _ _ _ _ => false | .lit _ => false
  else false

/-- The mode in which definitional equality head-normalises `e`: Lean's
`whnf_core(e, cheap_rec = false, cheap_proj = true)` (`true`) when `e` contains a
projection node, the full mode (`false`) otherwise.

The two modes differ only at a projection: the cheap mode reduces its scrutinee
by head normalisation alone, the full mode by `whnf`.  On a term with no
projection node they agree, except where ι exposes a projection inside a field
of a reduced major premise, whose scrutinee the full mode then reduces with
`whnf`.  Routing such terms to the full mode keeps them on the calls the
rest of the checker makes for them (`whnfFast`, inference), so the cheap mode
costs nothing on terms without projections.  The soundness proofs hold for
either mode at every call. -/
@[inline] def defeqCheapFO (e : Expr md) : Bool := hasLetProjFO e

/-- `defeqCheapFO (applyUnfoldInfo info e)`, read from the stored value and
from `e`, whose arguments are the reduct's: level instantiation and the
application spine add no projection node. -/
@[inline] def unfoldCheapFO (info : UnfoldInfo md) (e : Expr md) : Bool :=
  hasLetProjFO info.value || hasLetProjFO e

/-- Non-mutual classification of a stuck `(a', b')` pair for `defeqStuckFast`,
keeping the 10×10 `Expr` dispatch outside `reduceNatFast._mutual`. -/
inductive StuckAction (md : Mode) where
  | okTrue
  | okFalse
  | eqLevel (u v : Level)
  | eqConst (us us' : List Level)
  | defeqPair (x y : Expr md)
  | strLitL (st : String)
  | strLitR (st : String)
  | binders (isForall : Bool) (ty₁ body₁ : Expr md) (m₁ : BinderMeta)
      (ty₂ body₂ : Expr md) (m₂ : BinderMeta)
  | appApp (fn₁ fn₂ : Expr md) (as₁ as₂ : List (Expr md))
  | projSub (e₁ e₂ : Expr md)
  | etaL (ty₁ body₁ : Expr md) (m₁ : BinderMeta)
  | etaR (ty₂ body₂ : Expr md) (m₂ : BinderMeta)
  | irrel

/-- Helper for `classifyStuckFO`: `.etaR` on a right-hand `.lam`, `.irrel` otherwise. -/
def stuckEtaROrIrrel : Expr md → StuckAction md
  | .lam ty₂ body₂ m₂ => .etaR ty₂ body₂ m₂
  | .bvar _ => .irrel | .fvar _ _ => .irrel | .sort _ => .irrel | .const _ _ => .irrel
  | .app _ _ => .irrel | .forallE _ _ _ => .irrel | .letE _ _ _ _ => .irrel
  | .lit _ => .irrel | .proj _ _ _ => .irrel

/-- Expression pair returned by non-mutual defeq step helpers. -/
structure ExprPair (md : Mode) where
  lhs : Expr md
  rhs : Expr md

/-- Result of one-step string-literal constructor expansion for `whnf`/`iota`. -/
inductive StrLitStep (md : Mode) where
  | cont (e' : Expr md)
  | done (e : Expr md)

/-- Match syntactic `String.ofList x` at empty level list. -/
def matchStringOfListFO : Expr md → Option (Expr md)
  | .app f x =>
    match exprAsConst? f with
    | some hd =>
      match hd.levels with
      | [] => if keyEqFO hd.name stringOfListName then some x else none
      | _ :: _ => none
    | none => none
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
  | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
  | .lit _ => none | .proj _ _ _ => none

/-- Helper for `classifyStuckFO`: `.strLitR` on a right-hand string literal,
`.etaR` on a right-hand `.lam`, `.irrel` otherwise. -/
def stuckStrLitROrEtaROrIrrel : Expr md → StuckAction md
  | .lam ty₂ body₂ m₂ => .etaR ty₂ body₂ m₂
  | .lit l₂ =>
    match l₂ with
    | .natVal _ => .irrel
    | .strVal st => .strLitR st
  | .bvar _ => .irrel | .fvar _ _ => .irrel | .sort _ => .irrel | .const _ _ => .irrel
  | .app _ _ => .irrel | .forallE _ _ _ => .irrel | .letE _ _ _ _ => .irrel
  | .proj _ _ _ => .irrel

/-- Helper for `classifyStuckFO` when `a' = .lit l₁`. -/
def classifyStuckLitLFO (l₁ : Literal) (b' : Expr md) : StuckAction md :=
  match l₁ with
  | .strVal st =>
    match b' with
    | .lit l₂ => if litEqFO (.strVal st) l₂ then .okTrue else .okFalse
    | .const _ _ => .strLitL st
    | .app _ _ => .strLitL st
    | .fvar _ _ => .strLitL st
    | .proj _ _ _ => .strLitL st
    | .lam ty₂ body₂ m₂ => .etaR ty₂ body₂ m₂
    | .bvar _ => .irrel | .sort _ => .irrel
    | .forallE _ _ _ => .irrel | .letE _ _ _ _ => .irrel
  | .natVal n =>
    match b' with
    | .lit l₂ => if litEqFO (.natVal n) l₂ then .okTrue else .okFalse
    | .const c us =>
      match us with
      | [] =>
        if keyEqFO c natZeroName then
          if Nat.beq n 0 then .okTrue else .okFalse
        else .irrel
      | _ :: _ => .irrel
    | .app f x =>
      match exprAsConst? f with
      | some hd =>
        match hd.levels with
        | [] =>
          match n with
          | 0 => .irrel
          | k + 1 =>
            if keyEqFO hd.name natSuccName then .defeqPair (.lit (.natVal k)) x
            else .irrel
        | _ :: _ => .irrel
      | none => .irrel
    | .lam ty₂ body₂ m₂ => .etaR ty₂ body₂ m₂
    | .bvar _ => .irrel | .fvar _ _ => .irrel | .sort _ => .irrel
    | .forallE _ _ _ => .irrel | .letE _ _ _ _ => .irrel | .proj _ _ _ => .irrel

/-- Helper for `classifyStuckFO` when `a' = .const n us`. -/
def classifyStuckConstFO (n : Key md) (us : List Level) (b' : Expr md) : StuckAction md :=
  match b' with
  | .lit l₂ =>
    match l₂ with
    | .natVal k =>
      match us with
      | [] =>
        if keyEqFO n natZeroName then
          if Nat.beq k 0 then .okTrue else .okFalse
        else .irrel
      | _ :: _ => .irrel
    | .strVal st => .strLitR st
  | .const n' us' =>
    if keyEqFO n n' then .eqConst us us' else .irrel
  | .lam ty₂ body₂ m₂ => .etaR ty₂ body₂ m₂
  | .bvar _ => .irrel | .fvar _ _ => .irrel | .sort _ => .irrel
  | .app _ _ => .irrel | .forallE _ _ _ => .irrel | .letE _ _ _ _ => .irrel
  | .proj _ _ _ => .irrel

/-- Helper for `classifyStuckFO` when `a' = .app f₁ a₁`. -/
def classifyStuckAppFO (f₁ a₁ b' : Expr md) : StuckAction md :=
  match b' with
  | .lit l₂ =>
    match l₂ with
    | .natVal n =>
      match exprAsConst? f₁ with
      | some hd =>
        match hd.levels with
        | [] =>
          match n with
          | 0 => .irrel
          | k + 1 =>
            if keyEqFO hd.name natSuccName then .defeqPair a₁ (.lit (.natVal k))
            else .irrel
        | _ :: _ => .irrel
      | none => .irrel
    | .strVal st => .strLitR st
  | .app _ _ =>
    let sp1 := collectAppSpineRev f₁
    let args1 := a₁ :: sp1.argsRev
    let sp2 := collectAppSpineRev b'
    if Nat.beq args1.length sp2.argsRev.length then
      .appApp sp1.fn sp2.fn args1 sp2.argsRev
    else .irrel
  | .lam ty₂ body₂ m₂ => .etaR ty₂ body₂ m₂
  | .bvar _ => .irrel | .fvar _ _ => .irrel | .sort _ => .irrel
  | .const _ _ => .irrel | .forallE _ _ _ => .irrel | .letE _ _ _ _ => .irrel
  | .proj _ _ _ => .irrel

/-- Non-mutual first-order classifier for stuck `(a', b')` pairs in `defeqStuckFast`. -/
def classifyStuckFO (a' b' : Expr md) : StuckAction md :=
  match a' with
  | .sort u =>
    match exprAsSort? b' with
    | some v => .eqLevel u v
    | none => stuckEtaROrIrrel b'
  | .lit l₁ => classifyStuckLitLFO l₁ b'
  | .const n us => classifyStuckConstFO n us b'
  | .fvar i _ =>
    match exprAsFvarIdx? b' with
    | some j => if Nat.beq i j then .okTrue else .irrel
    | none => stuckStrLitROrEtaROrIrrel b'
  | .forallE ty₁ body₁ m₁ =>
    match exprAsForall? b' with
    | some p => .binders true ty₁ body₁ m₁ p.ty p.body p.bmeta
    | none => stuckEtaROrIrrel b'
  | .lam ty₁ body₁ m₁ =>
    match exprAsLam? b' with
    | some p => .binders false ty₁ body₁ m₁ p.ty p.body p.bmeta
    | none => .etaL ty₁ body₁ m₁
  | .app f₁ a₁ => classifyStuckAppFO f₁ a₁ b'
  | .proj s₁ i₁ e₁ =>
    match exprAsProj? b' with
    | some p =>
      if keyEqFO s₁ p.structName && Nat.beq i₁ p.idx then .projSub e₁ p.sub
      else .irrel
    | none => stuckStrLitROrEtaROrIrrel b'
  | .bvar _ => stuckEtaROrIrrel b'
  | .letE _ _ _ _ => stuckEtaROrIrrel b'


/-- First-order `hyps.map (Expr.substConst0 c annVal)` (zero `List.map` closure). -/
def substConst0List (c : Key md) (annVal : Expr md) : List (Expr md) → List (Expr md)
  | [] => []
  | h :: rest => exprSubstConst0FO c annVal h :: substConst0List c annVal rest

/-- First-order equation-pair substitution for `natOpEquations` (zero `List.map` closure). -/
def substNatOpEqs (c : Key md) (val : Expr md) :
    List (Expr md × Expr md) → List (Expr md × Expr md)
  | [] => []
  | eq :: rest =>
    (exprSubstConst0FO c val eq.1, exprSubstConst0FO c val eq.2) :: substNatOpEqs c val rest

end Ix.Kernel
