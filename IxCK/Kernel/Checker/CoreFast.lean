module

public import IxCK.Kernel.Checker.Silent
public import IxCK.Kernel.Checker.LevelFast
public import IxCK.Kernel.Checker.PrimOps

@[expose] public section

/-!
# Direct first-order, fuel-erasure-ready indexed kernel core (`3.3`)

Implements the certified `.verified`-mode kernel core directly over:
* `(final : FinalTrie md) (limit : Nat)` — single immutable `KeyTrie` lookup
  with visibility ceiling `limit` (`3.2`);
* `SilentM md` — `Msg`/`String`-erased `Unit`-error monad (`3.5`);
* `Level.*Pure` — `HashMap`-free level comparison with zero-fuel `.succ` peeling;
* `SubstFast` — guarded structurally-recursive `instantiate1FO`,
  `instantiateListClosedFO`, `abstract1FO`, `abstractRangeFO`, and 1-argument
  memoized `bvarBoundFO` / `fvarBoundFO` / `hasFvarFO` / `hasLetProjFO`;
* Spine `whnf`, delayed-substitution `infer`/`inferIO`/`iotaCerts` spines,
  telescope-batched `∀`/`λ` inference and `defeq`, merged single-lookup
  `unfoldInfoIdx` delta dispatch, and O(1) pre-annotated `annotateFast` skip;
* **Closed-subterm `depth := 0` rebasing** via memoized `hasFvarFO`.

**Certified Fuel Erasure and shallow mutual layout:**
* All non-mutual constructor destructors and classifiers live outside `mutual`
  as pure first-order, single-scrutinee functions with zero closures and zero
  multi-constructor wildcards.
* `inferFast` and its full-grade spine/telescope helpers live in their own
  compact 4-function `mutual` block outside `reduceNatFast._mutual`;
  `annotateFast`, `defeqEtaLFast`, `defeqEtaRFast`, and `iotaCertsFast` live
  outside `mutual` as well, keeping `reduceNatFast._mutual` well below the Ixon
  expression depth bound.
* Every fueled function takes `fuel : Nat` as its first parameter, scrutinizes
  `fuel` only at entry (`| 0 => .error () | fuel + 1 => ...`) in `.peel` mode
  (or forwards it verbatim in `.pass` wrappers), and passes `fuel` only to
  fuel-erased callees.

Soundness into `Rules.{Red,Infer,DefEq,Annot}` (under `EnvAgree final limit env`
and `StoreClosed env`) is proved in `IxCK/Kernel/Verify/CoreFast.lean`.
-/

namespace Ix.Kernel

/-- Large default fuel (`2^40 ≥ 2^39`) for unconditional exact Fuel Erasure
at external non-erased entrypoints. -/
def fastCheckFuel : Nat := 1099511627776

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

/-- Cheap O(1) syntactic filter for the only two expression shapes that
`reduceNatFast` can ever reduce (`Nat.succ a` or binary `Nat` op `op a b`),
avoiding cross-circuit calls to `reduceNatFast` on non-`Nat` terms. -/
@[inline] def isNatRedCandidate : Expr md → Bool
  | .app f _ =>
    match f with
    | .const _ us =>
      match us with
      | [] => true
      | _ :: _ => false
    | .app f₁ _ =>
      match f₁ with
      | .const _ us =>
        match us with
        | [] => true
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
`fvarLeaves` lists or calling `List.append`. Skips closed subtrees in O(1) and
memoizes globally on `(idx, ty, e)` across DAGs. -/
def exprHasFvarLeafFO (idx : Nat) (ty : Expr md) (e : Expr md) : Bool :=
  if Nat.beq (fvarBoundFO e) 0 then false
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

def classifyProjHeadFO (fn' : Expr md) (args : List (Expr md)) : ProjHeadAction md :=
  match fn' with
  | .lam ty body mb => .beta (.lam ty body mb) args
  | .const n us => .constSpine n us args
  | .app f a =>
    let sp := collectAppSpineAcc (.app f a) args
    match exprAsConst? sp.fn with
    | some hd => .constSpine hd.name hd.levels sp.args
    | none => .stuck
  | .bvar _ => .stuck | .fvar _ _ => .stuck | .sort _ => .stuck
  | .forallE _ _ _ => .stuck | .letE _ _ _ _ => .stuck | .lit _ => .stuck
  | .proj _ _ _ => .stuck

/-- Non-mutual classification of `reduceNatFast` candidates. -/
inductive NatRedShape (md : Mode) where
  | succ (b : Expr md)
  | bin (c : Key md) (a b : Expr md)
  | none

def classifyNatRedFO : Expr md → NatRedShape md
  | .app f b =>
    match f with
    | .const c us =>
      match us with
      | [] => if keyEqFO c natSuccName then .succ b else .none
      | _ :: _ => .none
    | .app f₁ a =>
      match exprAsConst? f₁ with
      | some hd =>
        match hd.levels with
        | [] => .bin hd.name a b
        | _ :: _ => .none
      | none => .none
    | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none
    | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
    | .lit _ => .none | .proj _ _ _ => .none
  | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none | .const _ _ => .none
  | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
  | .lit _ => .none | .proj _ _ _ => .none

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
  let sp := collectAppSpineAcc wta []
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
            Nat.beq sp.args.length ip.caps.unitParams &&
            Nat.beq hd.levels.length ip.cv.levelParams.length then
          some ⟨hd.levels, ip.cv, sp.args⟩
        else none

/-- Non-mutual classification of `defeqCoreFast`'s pre-`propIrrel` same-head spine step. -/
inductive SameHeadAction (md : Mode) where
  | constEq (us us' : List Level) (as bs : List (Expr md))
  | fvarEq (as bs : List (Expr md))
  | none

def sameHeadMatchFO (a' b' : Expr md) : SameHeadAction md :=
  if sameAppHeadFast a' b' then
    let spA := collectAppSpineAcc a' []
    let spB := collectAppSpineAcc b' []
    match spA.fn with
    | .const n us =>
      match exprAsConst? spB.fn with
      | some hd =>
        if keyEqFO n hd.name && Nat.beq spA.args.length spB.args.length then
          .constEq us hd.levels spA.args spB.args
        else .none
      | none => .none
    | .fvar i _ =>
      match exprAsFvarIdx? spB.fn with
      | some j =>
        if Nat.beq i j && Nat.beq spA.args.length spB.args.length then
          .fvarEq spA.args spB.args
        else .none
      | none => .none
    | .bvar _ => .none | .sort _ => .none | .app _ _ => .none
    | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
    | .lit _ => .none | .proj _ _ _ => .none
  else .none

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

/-- Non-mutual first-order classifier for stuck `(a', b')` pairs in `defeqStuckFast`. -/
def classifyStuckFO (a' b' : Expr md) : StuckAction md :=
  match a' with
  | .sort u =>
    match exprAsSort? b' with
    | some v => .eqLevel u v
    | none => stuckEtaROrIrrel b'
  | .lit l₁ =>
    match b' with
    | .lit l₂ => if litEqFO l₁ l₂ then .okTrue else .okFalse
    | .const c us =>
      match l₁ with
      | .natVal n =>
        match us with
        | [] =>
          if keyEqFO c natZeroName then
            if Nat.beq n 0 then .okTrue else .okFalse
          else .irrel
        | _ :: _ => .irrel
      | .strVal _ => .irrel
    | .app f x =>
      match exprAsConst? f with
      | some hd =>
        match hd.levels with
        | [] =>
          match l₁ with
          | .natVal n =>
            match n with
            | 0 => .irrel
            | k + 1 =>
              if keyEqFO hd.name natSuccName then .defeqPair (.lit (.natVal k)) x
              else .irrel
          | .strVal st =>
            if keyEqFO hd.name stringOfListName then .strLitL st else .irrel
        | _ :: _ => .irrel
      | none => .irrel
    | .lam ty₂ body₂ m₂ => .etaR ty₂ body₂ m₂
    | .bvar _ => .irrel | .fvar _ _ => .irrel | .sort _ => .irrel
    | .forallE _ _ _ => .irrel | .letE _ _ _ _ => .irrel | .proj _ _ _ => .irrel
  | .const n us =>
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
      | .strVal _ => .irrel
    | .const n' us' =>
      if keyEqFO n n' then .eqConst us us' else .irrel
    | .lam ty₂ body₂ m₂ => .etaR ty₂ body₂ m₂
    | .bvar _ => .irrel | .fvar _ _ => .irrel | .sort _ => .irrel
    | .app _ _ => .irrel | .forallE _ _ _ => .irrel | .letE _ _ _ _ => .irrel
    | .proj _ _ _ => .irrel
  | .fvar i _ =>
    match exprAsFvarIdx? b' with
    | some j => if Nat.beq i j then .okTrue else .irrel
    | none => stuckEtaROrIrrel b'
  | .forallE ty₁ body₁ m₁ =>
    match exprAsForall? b' with
    | some p => .binders true ty₁ body₁ m₁ p.ty p.body p.bmeta
    | none => stuckEtaROrIrrel b'
  | .lam ty₁ body₁ m₁ =>
    match exprAsLam? b' with
    | some p => .binders false ty₁ body₁ m₁ p.ty p.body p.bmeta
    | none => .etaL ty₁ body₁ m₁
  | .app f₁ a₁ =>
    match b' with
    | .lit l₂ =>
      match exprAsConst? f₁ with
      | some hd =>
        match hd.levels with
        | [] =>
          match l₂ with
          | .natVal n =>
            match n with
            | 0 => .irrel
            | k + 1 =>
              if keyEqFO hd.name natSuccName then .defeqPair a₁ (.lit (.natVal k))
              else .irrel
          | .strVal st =>
            if keyEqFO hd.name stringOfListName then .strLitR st else .irrel
        | _ :: _ => .irrel
      | none => .irrel
    | .app f₂ a₂ =>
      let app1 := Expr.app f₁ a₁
      let app2 := Expr.app f₂ a₂
      if sameAppHeadFast app1 app2 then .irrel
      else
        let sp1 := collectAppSpineAcc f₁ [a₁]
        let sp2 := collectAppSpineAcc f₂ [a₂]
        if Nat.beq sp1.args.length sp2.args.length then
          .appApp sp1.fn sp2.fn sp1.args sp2.args
        else .irrel
    | .lam ty₂ body₂ m₂ => .etaR ty₂ body₂ m₂
    | .bvar _ => .irrel | .fvar _ _ => .irrel | .sort _ => .irrel
    | .const _ _ => .irrel | .forallE _ _ _ => .irrel | .letE _ _ _ _ => .irrel
    | .proj _ _ _ => .irrel
  | .proj s₁ i₁ e₁ =>
    match exprAsProj? b' with
    | some p =>
      if keyEqFO s₁ p.structName && Nat.beq i₁ p.idx then .projSub e₁ p.sub
      else .irrel
    | none => stuckEtaROrIrrel b'
  | .bvar _ => stuckEtaROrIrrel b'
  | .letE _ _ _ _ => stuckEtaROrIrrel b'

set_option maxHeartbeats 6400000 in
mutual

/-- First-order `reduceNat` over `(final, limit)`. -/
def reduceNatFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Option (Expr md))
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match classifyNatRedFO e with
    | .none => .ok none
    | .succ b =>
      if natLitSupportedIdx final limit then
        match whnfFastP prim fuel final limit depth b with
        | .error _ => .error ()
        | .ok wa =>
          match rawNatLit?FO wa with
          | some n => .ok (some (.lit (.natVal (n + 1))))
          | none => .ok none
      else .ok none
    | .bin c a b =>
      if isNatBinOp c && natOpStoredIdx final limit c then
        match whnfFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok wa =>
          match rawNatLit?FO wa with
          | some n₁ =>
            match whnfFastP prim fuel final limit depth b with
            | .error _ => .error ()
            | .ok wb =>
              match rawNatLit?FO wb with
              | some n₂ => .ok (natOpResultFO c n₁ n₂)
              | none => .ok none
          | none => .ok none
      else if keyListContainsFO natOpWfNames c && natLitSupportedIdx final limit then
        match whnfFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok wa =>
          match rawNatLit?FO wa with
          | some _ =>
            match whnfFastP prim fuel final limit depth b with
            | .error _ => .error ()
            | .ok wb =>
              match rawNatLit?FO wb with
              | some _ => .error ()
              | none => .ok none
          | none => .ok none
      else .ok none

/-- Extract a `Nat` literal (or `Nat.zero`) directly or after `whnfFastP`. -/
def extractNatFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md →
    SilentM md (Option Nat)
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match rawNatLit?FO e with
    | some n => .ok (some n)
    | none =>
      match whnfFastP prim fuel final limit depth e with
      | .error _ => .error ()
      | .ok w => .ok (rawNatLit?FO w)

/-- Extract a signed integer literal (`Int.ofNat n` or `Int.negSucc n`) directly
or after `whnfFastP`, reducing the inner `Nat` via `extractNatFastP`. -/
def extractIntFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md →
    SilentM md (Option SignedNat)
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match matchIntCtorFO e with
    | .ofNat a =>
      match extractNatFastP prim fuel final limit depth a with
      | .error _ => .error ()
      | .ok optN =>
        match optN with
        | some n => .ok (some ⟨false, n⟩)
        | none => .ok none
    | .negSucc a =>
      match extractNatFastP prim fuel final limit depth a with
      | .error _ => .error ()
      | .ok optN =>
        match optN with
        | some n => .ok (some ⟨true, n + 1⟩)
        | none => .ok none
    | .none =>
      match whnfFastP prim fuel final limit depth e with
      | .error _ => .error ()
      | .ok w =>
        match matchIntCtorFO w with
        | .ofNat a =>
          match extractNatFastP prim fuel final limit depth a with
          | .error _ => .error ()
          | .ok optN =>
            match optN with
            | some n => .ok (some ⟨false, n⟩)
            | none => .ok none
        | .negSucc a =>
          match extractNatFastP prim fuel final limit depth a with
          | .error _ => .error ()
          | .ok optN =>
            match optN with
            | some n => .ok (some ⟨true, n + 1⟩)
            | none => .ok none
        | .none => .ok none

/-- Extract the underlying `Nat` value from a `BitVec.ofNat w n` expression
(matching width `w`), using non-delta `whnfCoreFastP` plus guarded delta so
`BitVec.ofNat` itself is never unfolded. -/
def extractBvOfNatFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Nat → Expr md →
    SilentM md (Option Nat)
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, w, e =>
    match matchBvOfNatFO e with
    | some p =>
      match extractNatFastP prim fuel final limit depth p.width with
      | .error _ => .error ()
      | .ok optW =>
        match optW with
        | some vw =>
          if Nat.beq vw w then extractNatFastP prim fuel final limit depth p.val
          else .ok none
        | none => .ok none
    | none =>
      match whnfCoreFastP prim fuel final limit depth e with
      | .error _ => .error ()
      | .ok w1 =>
        match matchBvOfNatFO w1 with
        | some p =>
          match extractNatFastP prim fuel final limit depth p.width with
          | .error _ => .error ()
          | .ok optW =>
            match optW with
            | some vw =>
              if Nat.beq vw w then extractNatFastP prim fuel final limit depth p.val
              else .ok none
            | none => .ok none
        | none =>
          match unfoldDefinitionIdx final limit w1 with
          | some w2 => extractBvOfNatFastP prim fuel final limit depth w w2
          | none => .ok none

/-- Extract a validated Unicode scalar codepoint from a `Char.ofNat n` expression,
using non-delta `whnfCoreFastP` plus guarded prim/delta so `Char.ofNat` itself is
never unfolded. -/
def extractCharFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md →
    SilentM md (Option Nat)
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match matchCharOfNatFO e with
    | some a =>
      match extractNatFastP prim fuel final limit depth a with
      | .error _ => .error ()
      | .ok optCp =>
        match optCp with
        | some cp => if isValidCharScalarFO cp then .ok (some cp) else .ok none
        | none => .ok none
    | none =>
      match whnfCoreFastP prim fuel final limit depth e with
      | .error _ => .error ()
      | .ok w1 =>
        match matchCharOfNatFO w1 with
        | some a =>
          match extractNatFastP prim fuel final limit depth a with
          | .error _ => .error ()
          | .ok optCp =>
            match optCp with
            | some cp => if isValidCharScalarFO cp then .ok (some cp) else .ok none
            | none => .ok none
        | none =>
          if prim.any && isPrimRedCandidate prim w1 then
            match reducePrimFastP prim fuel final limit depth w1 with
            | .error _ => .error ()
            | .ok optR =>
              match optR with
              | some w2 => extractCharFastP prim fuel final limit depth w2
              | none =>
                match unfoldDefinitionIdx final limit w1 with
                | some w2 => extractCharFastP prim fuel final limit depth w2
                | none => .ok none
          else
            match unfoldDefinitionIdx final limit w1 with
            | some w2 => extractCharFastP prim fuel final limit depth w2
            | none => .ok none

/-- Fold a `List Char` expression of `Char.ofNat` literals into a proof-carrying
valid UTF-8 byte buffer (`Utf8Buf`) for `String.ofList` folding. -/
def foldCharListFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md →
    SilentM md (Option Utf8Buf)
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    let step : SilentM md (CharListStep md) :=
      match matchCharListHeadFO e with
      | .nil tyE => .ok (.nil tyE)
      | .cons tyE chE tlE => .ok (.cons tyE chE tlE)
      | .none =>
        match whnfFastP prim fuel final limit depth e with
        | .error _ => .error ()
        | .ok w => .ok (matchCharListHeadFO w)
    match step with
    | .error _ => .error ()
    | .ok st =>
      match st with
      | .none => .ok none
      | .nil tyE =>
        let tyOk : SilentM md Bool :=
          if isCharConstFO tyE then .ok true
          else
            match whnfFastP prim fuel final limit depth tyE with
            | .error _ => .error ()
            | .ok wTy => .ok (isCharConstFO wTy)
        match tyOk with
        | .error _ => .error ()
        | .ok ok =>
          match ok with
          | true => .ok (some Utf8Buf.empty)
          | false => .ok none
      | .cons tyE chE tlE =>
        let tyOk : SilentM md Bool :=
          if isCharConstFO tyE then .ok true
          else
            match whnfFastP prim fuel final limit depth tyE with
            | .error _ => .error ()
            | .ok wTy => .ok (isCharConstFO wTy)
        match tyOk with
        | .error _ => .error ()
        | .ok ok =>
          match ok with
          | false => .ok none
          | true =>
            match extractCharFastP prim fuel final limit depth chE with
            | .error _ => .error ()
            | .ok optCp =>
              match optCp with
              | none => .ok none
              | some cp =>
                match hcp : isValidCharScalarFO cp with
                | false => .ok none
                | true =>
                  match foldCharListFastP prim fuel final limit depth tlE with
                  | .error _ => .error ()
                  | .ok optTl =>
                    match optTl with
                    | none => .ok none
                    | some tlBuf => .ok (some (Utf8Buf.prependChar cp hcp tlBuf))

/-- Arity-1 non-`Nat` primitive reduction (`String.ofList`, `Int.{neg,natAbs}`,
`Char.utf8Size`, `String.{utf8ByteSize,back,toByteArray}`). -/
def reducePrimUn1FastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Role → Expr md →
    SilentM md (Option (Expr md))
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, r, a =>
    if roleEqFO r .stringOfList then
      if strLitSupportedIdx final limit then
        match foldCharListFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok optBuf =>
          match optBuf with
          | some buf => .ok (some (.lit (.strVal buf.toString)))
          | none => .ok none
      else .ok none
    else if roleEqFO r .intNeg then
      if intCtorsSupportedIdx final limit then
        match extractIntFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok optA =>
          match optA with
          | some sa => .ok (some (mkIntExpr (primIntNeg sa)))
          | none => .ok none
      else .ok none
    else if roleEqFO r .intNatAbs then
      if natLitSupportedIdx final limit then
        match extractIntFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok optA =>
          match optA with
          | some sa => .ok (some (.lit (.natVal (primIntNatAbs sa))))
          | none => .ok none
      else .ok none
    else if roleEqFO r .charUtf8Size then
      if natLitSupportedIdx final limit then
        match extractCharFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok optCp =>
          match optCp with
          | some cp => .ok (some (.lit (.natVal (primCharUtf8Size cp))))
          | none => .ok none
      else .ok none
    else if roleEqFO r .stringUtf8ByteSize then
      if natLitSupportedIdx final limit then
        match whnfFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok wa =>
          match exprAsStrLit? wa with
          | some s => .ok (some (.lit (.natVal (primBytesLen s.toByteArray.data.toList))))
          | none => .ok none
      else .ok none
    else if roleEqFO r .stringBack then
      if strLitSupportedIdx final limit then
        match whnfFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok wa =>
          match exprAsStrLit? wa with
          | some s =>
            .ok (some (.app (.const charOfNatName [])
              (.lit (.natVal (primUtf8LastChar s.toByteArray.data.toList)))))
          | none => .ok none
      else .ok none
    else if roleEqFO r .stringToByteArray then
      if strToBASupportedIdx final limit then
        match whnfFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok wa =>
          match exprAsStrLit? wa with
          | some s =>
            if primBytesIsEmpty s.toByteArray.data.toList then
              .ok (some (.const byteArrayEmptyName []))
            else .ok none
          | none => .ok none
      else .ok none
    else .ok none

/-- Arity-2 non-`Nat` primitive reduction (`Int.{add,sub,mul,ediv,emod,pow,bmod,bdiv}`,
`BitVec.toNat`, `String.{decEq,append}`). -/
def reducePrimBin2FastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Role →
    Expr md → Expr md → SilentM md (Option (Expr md))
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, r, a, b =>
    if roleEqFO r .intAdd || roleEqFO r .intSub || roleEqFO r .intMul ||
        roleEqFO r .intEdiv || roleEqFO r .intEmod then
      if intCtorsSupportedIdx final limit then
        match extractIntFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok optA =>
          match optA with
          | none => .ok none
          | some sa =>
            match extractIntFastP prim fuel final limit depth b with
            | .error _ => .error ()
            | .ok optB =>
              match optB with
              | none => .ok none
              | some sb =>
                if roleEqFO r .intAdd then .ok (some (mkIntExpr (primIntAdd sa sb)))
                else if roleEqFO r .intSub then .ok (some (mkIntExpr (primIntSub sa sb)))
                else if roleEqFO r .intMul then .ok (some (mkIntExpr (primIntMul sa sb)))
                else if roleEqFO r .intEdiv then .ok (some (mkIntExpr (primIntEdiv sa sb)))
                else .ok (some (mkIntExpr (primIntEmod sa sb)))
      else .ok none
    else if roleEqFO r .intPow || roleEqFO r .intBmod || roleEqFO r .intBdiv then
      if intCtorsSupportedIdx final limit then
        match extractIntFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok optA =>
          match optA with
          | none => .ok none
          | some sa =>
            match extractNatFastP prim fuel final limit depth b with
            | .error _ => .error ()
            | .ok optN =>
              match optN with
              | none => .ok none
              | some n =>
                if roleEqFO r .intPow then
                  if Nat.ble n primCapMax then .ok (some (mkIntExpr (primIntPow sa n)))
                  else .ok none
                else if roleEqFO r .intBmod then .ok (some (mkIntExpr (primIntBmod sa n)))
                else .ok (some (mkIntExpr (primIntBdiv sa n)))
      else .ok none
    else if roleEqFO r .bitVecToNat then
      if natLitSupportedIdx final limit then
        match extractNatFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok optW =>
          match optW with
          | none => .ok none
          | some w =>
            if Nat.ble w primCapMax then
              match extractBvOfNatFastP prim fuel final limit depth w b with
              | .error _ => .error ()
              | .ok optN =>
                match optN with
                | none => .ok none
                | some n => .ok (some (.lit (.natVal (primBitVecToNat w n))))
            else .ok none
      else .ok none
    else if roleEqFO r .stringDecEq then
      if strDecEqSupportedIdx final limit then
        match whnfFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok wa =>
          match exprAsStrLit? wa with
          | none => .ok none
          | some s₁ =>
            match whnfFastP prim fuel final limit depth b with
            | .error _ => .error ()
            | .ok wb =>
              match exprAsStrLit? wb with
              | none => .ok none
              | some s₂ =>
                if primBytesEq s₁.toByteArray.data.toList s₂.toByteArray.data.toList then
                  .ok (some (mkStrDecEqReflExpr s₁))
                else .ok none
      else .ok none
    else if roleEqFO r .stringAppend then
      if strLitSupportedIdx final limit then
        match whnfFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok wa =>
          match exprAsStrLit? wa with
          | none => .ok none
          | some s₁ =>
            match whnfFastP prim fuel final limit depth b with
            | .error _ => .error ()
            | .ok wb =>
              match exprAsStrLit? wb with
              | none => .ok none
              | some s₂ => .ok (some (.lit (.strVal (primStringAppend s₁ s₂))))
      else .ok none
    else .ok none

/-- Arity-3 non-`Nat` primitive reduction (`BitVec.ult`). -/
def reducePrimTri3FastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Role →
    Expr md → Expr md → Expr md → SilentM md (Option (Expr md))
  | _, 0, _, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, r, a, b, c =>
    if roleEqFO r .bitVecUlt then
      if natLitSupportedIdx final limit && boolCtorsSupportedIdx final limit then
        match extractNatFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok optW =>
          match optW with
          | none => .ok none
          | some w =>
            if Nat.ble w primCapMax then
              match extractBvOfNatFastP prim fuel final limit depth w b with
              | .error _ => .error ()
              | .ok optL =>
                match optL with
                | none => .ok none
                | some l =>
                  match extractBvOfNatFastP prim fuel final limit depth w c with
                  | .error _ => .error ()
                  | .ok optR =>
                    match optR with
                    | none => .ok none
                    | some rVal =>
                      .ok (some (.const (if primBitVecUlt w l rVal then boolTrueName else boolFalseName) []))
            else .ok none
      else .ok none
    else .ok none

/-- Top-level non-`Nat` primitive reduction dispatcher across all 19 ops. -/
def reducePrimFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md →
    SilentM md (Option (Expr md))
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match classifyPrimRedFO prim e with
    | .none => .ok none
    | .un1 r a =>
      if (indexedFind? final limit (.role r)).isSome then
        reducePrimUn1FastP prim fuel final limit depth r a
      else .ok none
    | .bin2 r a b =>
      if (indexedFind? final limit (.role r)).isSome then
        reducePrimBin2FastP prim fuel final limit depth r a b
      else .ok none
    | .tri3 r a b c =>
      if (indexedFind? final limit (.role r)).isSome then
        reducePrimTri3FastP prim fuel final limit depth r a b c
      else .ok none

/-- First-order `iotaRec` (at `.verified`, licensed delayed-subst `iotaCertsSpineFast`). -/
def iotaRecFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Option (Expr md))
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match iotaRecHeadIdx final limit e with
    | none => .ok none
    | some h =>
      let rawMajor := h.args.getD h.majorIdx (.bvar 0)
      let prepMajor : SilentM md (Expr md) :=
        if recRuleKFO h.rules then
          match majorToCtorFastP prim fuel final limit depth h.rules rawMajor with
          | .error _ => .error ()
          | .ok majorK =>
            match whnfFastP prim fuel final limit depth majorK with
            | .error _ => .error ()
            | .ok major₀ =>
              match classifyLitFO major₀ with
              | .strExpand s =>
                if strLitSupportedIdx final limit then
                  whnfFastP prim fuel final limit depth (strLitToConstructorFO s)
                else .ok major₀
              | .natCtor n => .ok (litToCtorIfNatIdx final limit (.lit (.natVal n)))
              | .keep => .ok major₀
        else
          match whnfFastP prim fuel final limit depth rawMajor with
          | .error _ => .error ()
          | .ok major₀ =>
            let litStep : SilentM md (Expr md) :=
              match classifyLitFO major₀ with
              | .strExpand s =>
                if strLitSupportedIdx final limit then
                  whnfFastP prim fuel final limit depth (strLitToConstructorFO s)
                else .ok major₀
              | .natCtor n => .ok (litToCtorIfNatIdx final limit (.lit (.natVal n)))
              | .keep => .ok major₀
            match litStep with
            | .error _ => .error ()
            | .ok major₁ => majorToCtorFastP prim fuel final limit depth h.rules major₁
      match prepMajor with
      | .error _ => .error ()
      | .ok major =>
        match iotaMajorRuleIdx final limit h.rules major with
        | none => .ok none
        | some mr =>
          if recRuleFireIsInertFO mr.rule.fire then .error ()
          else
            let comps := recFireComparandsFO mr.rule h.cv.levelParams h.us
              mr.cvj.levelParams h.args h.ruleParams
            match liftOptSilent (md := md) (Level.isEquivListPure fuel mr.usj comps.1) with
            | .error _ => .error ()
            | .ok oklev =>
              match oklev with
              | false => .ok none
              | true =>
                let paramOk : SilentM md Bool :=
                  if mr.rule.compareParams then
                    defEqListFastP prim fuel final limit depth
                      (mr.margs.take mr.rule.ctorParams) comps.2
                  else .ok true
                match paramOk with
                | .error _ => .error ()
                | .ok okp =>
                  match okp with
                  | false => .ok none
                  | true =>
                    match iotaCertsSpineFastP prim fuel final limit depth true
                        (exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type) []
                        (h.args.take h.majorIdx ++ [major]) with
                    | .error _ => .error ()
                    | .ok ok1 =>
                      match ok1 with
                      | false => .ok none
                      | true =>
                        match iotaCertsSpineFastP prim fuel final limit depth true
                            (exprInstLevelParamsFO mr.cvj.levelParams mr.usj mr.cvj.type) []
                            mr.margs with
                        | .error _ => .error ()
                        | .ok ok2 =>
                          match ok2 with
                          | false => .ok none
                          | true =>
                            let idxOk : SilentM md Bool :=
                              if Nat.beq h.majorIdx h.ruleParams then .ok true
                              else
                                match piResidualFO
                                    (exprInstLevelParamsFO mr.cvj.levelParams mr.usj mr.cvj.type)
                                    mr.margs with
                                | some residual =>
                                  defEqListFastP prim fuel final limit depth
                                    (residual.getAppArgsFast.drop mr.rule.ctorParams)
                                    ((h.args.take h.majorIdx).drop h.ruleParams)
                                | none => .ok false
                            match idxOk with
                            | .error _ => .error ()
                            | .ok oki =>
                              match oki with
                              | false => .ok none
                              | true =>
                                .ok (some (Expr.mkAppN
                                  (exprInstLevelParamsFO h.cv.levelParams h.us mr.rule.rhs)
                                  (h.args.take h.ruleParams ++ mr.margs.drop mr.rule.ctorParams)))

/-- First-order `majorToCtor` (K rescue, structure-η rescue, `And` rescue) with
shared `inferIOFast`/`whnfFast`/`collectAppSpineAcc` header to stay shallow. -/
def majorToCtorFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → List (RecRule md) → Expr md →
    SilentM md (Expr md)
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, rules, major =>
    let plan := rescuePlanIdx final limit rules major
    match plan with
    | .none => .ok major
    | .k rl cvj cnP T =>
      match inferIOFastP prim fuel final limit depth major with
      | .error _ => .error ()
      | .ok tm =>
        match whnfFastP prim fuel final limit depth tm with
        | .error _ => .error ()
        | .ok tmaj =>
          let sp := collectAppSpineAcc tmaj []
          match exprAsConst? sp.fn with
          | none => .ok major
          | some hd =>
            if keyEqFO hd.name T && Nat.beq cvj.levelParams.length hd.levels.length &&
                Nat.ble cnP sp.args.length then
              let kArgs := sp.args.take cnP
              let fab := Expr.mkAppN (.const rl.ctor hd.levels) kArgs
              if exprListWscopedFO depth kArgs && looseBVarsBoundedFO 0 fab &&
                  exprListFvarLeavesSubFO major kArgs then
                match iotaCertsSpineFastP prim fuel final limit depth false
                    (exprInstLevelParamsFO cvj.levelParams hd.levels cvj.type) []
                    kArgs with
                | .error _ => .error ()
                | .ok okic =>
                  match okic with
                  | false => .ok major
                  | true =>
                    match inferIOFastP prim fuel final limit depth fab with
                    | .error _ => .error ()
                    | .ok tf =>
                      match defeqFastP prim fuel final limit depth true tmaj tf with
                      | .error _ => .error ()
                      | .ok okde =>
                        match okde with
                        | false => .ok major
                        | true =>
                          match proofIrrelFastP prim fuel final limit depth fab major with
                          | .error _ => .error ()
                          | .ok okpi =>
                            match okpi with
                            | true => .ok fab
                            | false => .ok major
              else .ok major
            else .ok major
    | .eta rl cvj T cvT caps =>
      match inferIOFastP prim fuel final limit depth major with
      | .error _ => .error ()
      | .ok tm =>
        match whnfFastP prim fuel final limit depth tm with
        | .error _ => .error ()
        | .ok tmaj =>
          let sp := collectAppSpineAcc tmaj []
          match exprAsConst? sp.fn with
          | none => .ok major
          | some hd =>
            if keyEqFO hd.name T && Nat.beq sp.args.length caps.etaParams &&
                Nat.beq hd.levels.length cvT.levelParams.length &&
                capsNeverZeroFO cvT.levelParams hd.levels caps &&
                (towerSlotsAllIdx final limit T caps.etaFields ||
                  recSlotsAllIdx final limit T caps.etaFields) then
              let fabArgs := etaFabArgsEIdx final limit T hd.levels sp.args major caps.etaFields
              let fab := Expr.mkAppN (.const rl.ctor hd.levels) fabArgs
              if (Nat.beq caps.etaFields 0 || wscopedFO depth major) &&
                  exprListWscopedFO depth sp.args && looseBVarsBoundedFO 0 fab &&
                  exprListFvarLeavesSubFO major sp.args then
                match iotaCertsSpineFastP prim fuel final limit depth false
                    (exprInstLevelParamsFO cvj.levelParams hd.levels cvj.type) [] fabArgs with
                | .error _ => .error ()
                | .ok okic =>
                  match okic with
                  | false => .ok major
                  | true =>
                    match structEtaCertWithFastP prim fuel final limit depth fab major tmaj with
                    | .error _ => .error ()
                    | .ok okse =>
                      match okse with
                      | true => .ok fab
                      | false =>
                        if Nat.beq caps.etaFields 0 then
                          match proofIrrelFastP prim fuel final limit depth fab major with
                          | .error _ => .error ()
                          | .ok okpi =>
                            match okpi with
                            | true => .ok fab
                            | false => .ok major
                        else .ok major
              else .ok major
            else .ok major
    | .andR rl cvj cnP =>
      match inferIOFastP prim fuel final limit depth major with
      | .error _ => .error ()
      | .ok tm =>
        match whnfFastP prim fuel final limit depth tm with
        | .error _ => .error ()
        | .ok tmaj =>
          let sp := collectAppSpineAcc tmaj []
          match exprAsConst? sp.fn with
          | none => .ok major
          | some hd =>
            if keyEqFO hd.name andName && Nat.beq sp.args.length cnP &&
                Nat.beq cvj.levelParams.length hd.levels.length &&
                andRescueSlotsPure fuel final limit rl.ctor cnP hd.levels then
              let fabArgs := sp.args ++ [.proj andName 0 major, .proj andName 1 major]
              let fab := Expr.mkAppN (.const rl.ctor hd.levels) fabArgs
              if wscopedFO depth major && exprListWscopedFO depth sp.args &&
                  looseBVarsBoundedFO 0 fab && exprListFvarLeavesSubFO major sp.args then
                match iotaCertsSpineFastP prim fuel final limit depth false
                    (exprInstLevelParamsFO cvj.levelParams hd.levels cvj.type) [] fabArgs with
                | .error _ => .error ()
                | .ok okic =>
                  match okic with
                  | false => .ok major
                  | true =>
                    match inferIOFastP prim fuel final limit depth fab with
                    | .error _ => .error ()
                    | .ok tf =>
                      match defeqFastP prim fuel final limit depth true tmaj tf with
                      | .error _ => .error ()
                      | .ok okde =>
                        match okde with
                        | false => .ok major
                        | true =>
                          match proofIrrelFastP prim fuel final limit depth fab major with
                          | .error _ => .error ()
                          | .ok okpi =>
                            match okpi with
                            | true => .ok fab
                            | false => .ok major
              else .ok major
            else .ok major

/-- First-order `structEtaCertWith` (at `.verified`, where `ttChecks = false`). -/
def structEtaCertWithFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → Expr md →
    SilentM md Bool
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, a, b, wtb =>
    match structEtaHeadIdx final limit a wtb with
    | none => .ok false
    | some h =>
      match liftOptSilent (md := md) (Level.isEquivListPure fuel h.us h.us') with
      | .error _ => .error ()
      | .ok okLev =>
        match okLev with
        | false => .ok false
        | true =>
          match iotaCertsSpineFastP prim fuel final limit depth false
              (exprInstLevelParamsFO h.cvT.levelParams h.us' h.cvT.type) [] h.wArgs with
          | .error _ => .error ()
          | .ok okic =>
            match okic with
            | false => .ok false
            | true =>
              let projOk : SilentM md Bool :=
                if towerSlotsAllIdx final limit h.T h.caps.etaFields then .ok true
                else structEtaProjCertsFastP prim fuel final limit depth h.T h.us' h.wArgs b
                  h.cvT.levelParams (List.range h.caps.etaFields)
              match projOk with
              | .error _ => .error ()
              | .ok okp =>
                match okp with
                | false => .ok false
                | true =>
                  match defEqListFastP prim fuel final limit depth
                      (h.aArgs.take h.caps.etaParams) h.wArgs with
                  | .error _ => .error ()
                  | .ok okd =>
                    match okd with
                    | false => .ok false
                    | true =>
                      defEqListFastP prim fuel final limit depth
                        (h.aArgs.drop h.caps.etaParams)
                        (etaProjsIdx final limit h.T h.us' h.wArgs b h.caps.etaFields)

/-- First-order definitional equality core operating on ALREADY-`whnfCoreFast`'d
`a'` and `b'`, using merged single-lookup `unfoldInfoIdx` + deferred `applyUnfoldInfo`. -/
def defeqCoreFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Bool → Expr md → Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, pi, a', b' =>
    if exprEqFO a' b' then .ok true
    else
      let k := clampDepthPairFO depth a' b'
      if Nat.blt k depth then
        defeqCoreFastP prim fuel final limit k pi a' b'
      else
      let sameHeadStep : SilentM md Bool :=
        match sameHeadMatchFO a' b' with
        | .constEq us us' as bs =>
          match Level.isEquivListPure fuel us us' with
          | some blv =>
            match blv with
            | true => defEqListFastP prim fuel final limit depth as bs
            | false => .ok false
          | none => .ok false
        | .fvarEq as bs => defEqListFastP prim fuel final limit depth as bs
        | .none => .ok false
      match sameHeadStep with
      | .error _ => .error ()
      | .ok bsh =>
        match bsh with
        | true => .ok true
        | false =>
          let propStep : SilentM md Bool :=
            if pi && !exprQuickPairFO a' b' then
              propIrrelFastP prim fuel final limit depth a' b'
            else .ok false
          match propStep with
          | .error _ => .error ()
          | .ok bpr =>
            match bpr with
            | true => .ok true
            | false =>
              let redL : SilentM md (Option (Expr md)) :=
                if Nat.beq depth 0 then
                  if prim.any && isPrimRedCandidate prim a' then
                    reducePrimFastP prim fuel final limit depth a'
                  else if isNatRedCandidate a' then
                    reduceNatFastP prim fuel final limit depth a'
                  else .ok none
                else .ok none
              match redL with
              | .error _ => .error ()
              | .ok resL =>
                match resL with
                | some a₂ =>
                  match whnfCoreFastP prim fuel final limit depth a₂ with
                  | .error _ => .error ()
                  | .ok a₂' => defeqCoreFastP prim fuel final limit depth true a₂' b'
                | none =>
                  let redR : SilentM md (Option (Expr md)) :=
                    if Nat.beq depth 0 then
                      if prim.any && isPrimRedCandidate prim b' then
                        reducePrimFastP prim fuel final limit depth b'
                      else if isNatRedCandidate b' then
                        reduceNatFastP prim fuel final limit depth b'
                      else .ok none
                    else .ok none
                  match redR with
                  | .error _ => .error ()
                  | .ok resR =>
                    match resR with
                    | some b₂ =>
                      match whnfCoreFastP prim fuel final limit depth b₂ with
                      | .error _ => .error ()
                      | .ok b₂' => defeqCoreFastP prim fuel final limit depth true a' b₂'
                    | none =>
                      match unfoldInfoIdx final limit a' with
                      | some infoA =>
                        match unfoldInfoIdx final limit b' with
                        | some infoB =>
                          if reducibilityHintLtFO infoB.hint infoA.hint then
                            match whnfCoreFastP prim fuel final limit depth (applyUnfoldInfo infoA a') with
                            | .error _ => .error ()
                            | .ok a₂' => defeqCoreFastP prim fuel final limit depth false a₂' b'
                          else if reducibilityHintLtFO infoA.hint infoB.hint then
                            match whnfCoreFastP prim fuel final limit depth (applyUnfoldInfo infoB b') with
                            | .error _ => .error ()
                            | .ok b₂' => defeqCoreFastP prim fuel final limit depth false a' b₂'
                          else
                            defeqFastP prim fuel final limit depth false
                              (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b')
                        | none =>
                          match whnfCoreFastP prim fuel final limit depth (applyUnfoldInfo infoA a') with
                          | .error _ => .error ()
                          | .ok a₂' => defeqCoreFastP prim fuel final limit depth false a₂' b'
                      | none =>
                        match unfoldInfoIdx final limit b' with
                        | some infoB =>
                          match whnfCoreFastP prim fuel final limit depth (applyUnfoldInfo infoB b') with
                          | .error _ => .error ()
                          | .ok b₂' => defeqCoreFastP prim fuel final limit depth false a' b₂'
                        | none =>
                          defeqStuckFastP prim fuel final limit depth a' b'

/-- Spine-based `whnfCoreFast`: decomposes application spines once via
`collectAppSpineAcc`, batches multi-λ β-reduction via `whnfBetaSpineFast`,
dispatches saturated/over-applied recursors in one `recArityIdx` check, and
returns stuck applications verbatim with zero re-allocation. -/
def whnfCoreFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md)
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match e with
    | .sort _ => .ok e
    | .fvar _ _ => .ok e
    | .forallE _ _ _ => .ok e
    | .lam _ _ _ => .ok e
    | .const _ _ => .ok e
    | .lit _ => .ok e
    | .letE _ _ _ _ => .error ()
    | .bvar _ => .error ()
    | .app f a =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match whnfCoreFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        let sp := collectAppSpineAcc f [a]
        match sp.fn with
        | .lam _ _ _ => whnfBetaSpineFastP prim fuel final limit depth sp.fn [] sp.args
        | .const n us =>
          match recArityIdx final limit n us sp.args.length with
          | none => .ok e
          | some need =>
            let recApp :=
              if Nat.beq sp.args.length need then e else Expr.mkAppN sp.fn (sp.args.take need)
            match iotaRecFastP prim fuel final limit depth recApp with
            | .error _ => .error ()
            | .ok opt =>
              match opt with
              | none => .ok e
              | some r =>
                if Nat.beq sp.args.length need then
                  whnfCoreFastP prim fuel final limit depth r
                else
                  whnfCoreFastP prim fuel final limit depth (Expr.mkAppN r (sp.args.drop need))
        | .proj _ _ _ =>
          match whnfCoreFastP prim fuel final limit depth sp.fn with
          | .error _ => .error ()
          | .ok fn' =>
            match classifyProjHeadFO fn' sp.args with
            | .beta lamFn bArgs => whnfBetaSpineFastP prim fuel final limit depth lamFn [] bArgs
            | .constSpine n us cArgs =>
              match recArityIdx final limit n us cArgs.length with
              | none => .ok (Expr.mkAppN fn' sp.args)
              | some need =>
                match iotaRecFastP prim fuel final limit depth
                    (Expr.mkAppN (.const n us) (cArgs.take need)) with
                | .error _ => .error ()
                | .ok opt =>
                  match opt with
                  | none => .ok (Expr.mkAppN fn' sp.args)
                  | some r =>
                    whnfCoreFastP prim fuel final limit depth (Expr.mkAppN r (cArgs.drop need))
            | .stuck => .ok (Expr.mkAppN fn' sp.args)
        | .fvar _ _ => .ok e
        | .sort _ => .ok e
        | .forallE _ _ _ => .ok e
        | .lit _ => .ok e
        | .app _ _ => .ok e
        | .letE _ _ _ _ => .error ()
        | .bvar _ => .error ()
    | .proj sn i pe =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match whnfCoreFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match whnfFastP prim fuel final limit depth pe with
        | .error _ => .error ()
        | .ok e₀ =>
          let litStep : SilentM md (Expr md) :=
            match exprAsStrLit? e₀ with
            | some s =>
              if strLitSupportedIdx final limit then
                whnfFastP prim fuel final limit depth (strLitToConstructorFO s)
              else .ok e₀
            | none => .ok e₀
          match litStep with
          | .error _ => .error ()
          | .ok e' =>
            match indexedFindProj? final limit sn i with
            | none => .ok (.proj sn i e₀)
            | some entry =>
              let sp := collectAppSpineAcc e' []
              match exprAsConst? sp.fn with
              | none => .ok (.proj sn i e₀)
              | some hd =>
                if keyEqFO hd.name entry.ctor && i < entry.numFields &&
                    Nat.beq sp.args.length (entry.numParams + entry.numFields) &&
                    Nat.beq hd.levels.length entry.levelParams.length &&
                    entry.fireOkPure fuel hd.levels then
                  match indexedFind? final limit hd.name with
                  | none => .ok (.proj sn i e₀)
                  | some ci =>
                    match ciAsCtorInfo? ci with
                    | none => .ok (.proj sn i e₀)
                    | some cp =>
                      match iotaCertsSpineFastP prim fuel final limit depth true
                          (exprInstLevelParamsFO cp.cv.levelParams hd.levels cp.cv.type) []
                          sp.args with
                      | .error _ => .error ()
                      | .ok okic =>
                        match okic with
                        | true =>
                          whnfCoreFastP prim fuel final limit depth
                            (sp.args.getD (entry.numParams + i) (.bvar 0))
                        | false => .ok (.proj sn i e₀)
                else .ok (.proj sn i e₀)

/-- First-order io-grade type inference (`inferBodyIO` at `.verified`) with
spine-batched `.app`, telescope-batched `.forallE`/`.lam`, guarded `SubstFast`,
and closed-subterm `depth := 0` rebasing. -/
def inferIOFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md)
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match e with
    | .sort u => .ok (.sort (.succ u))
    | .fvar idx ty => if idx < depth then .ok ty else .error ()
    | .const n us =>
      match indexedFind? final limit n with
      | none => .error ()
      | some ci =>
        if ci.isTowerEntry then .error ()
        else
          let cv := ci.toConstantVal
          if Nat.beq us.length cv.levelParams.length then
            .ok (exprInstLevelParamsFO cv.levelParams us cv.type)
          else .error ()
    | .lit l =>
      match l with
      | .natVal _ =>
        if natLitSupportedIdx final limit then .ok (.const natName []) else .error ()
      | .strVal _ =>
        if strLitSupportedIdx final limit then .ok (.const stringName []) else .error ()
    | .letE _ _ _ _ => .error ()
    | .bvar _ => .error ()
    | .forallE ty body mb =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferIOFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match inferIOFastP prim fuel final limit depth ty with
        | .error _ => .error ()
        | .ok sty =>
          match whnfFastP prim fuel final limit depth sty with
          | .error _ => .error ()
          | .ok wty =>
            match exprAsSort? wty with
            | none => .error ()
            | some u =>
              match inferIOForallTeleFastP prim fuel final limit (depth + 1) body [.fvar depth ty] with
              | .error _ => .error ()
              | .ok v =>
                if pwEqFO (Level.zeronessOf v) mb.pw then .ok (.sort (.imax u v))
                else .error ()
    | .lam ty body mb =>
      let me := exprMetaFO e
      let k := clampDepthWithFO depth me.fvarBound e
      if Nat.blt k depth then
        match inferIOFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else if Nat.beq me.bvarBound 0 && Nat.ble me.fvarBound depth then
        inferIOLamTeleFastP prim fuel final limit depth 0 e []
      else
        match inferIOFastP prim fuel final limit (depth + 1) (instantiate1FO body (.fvar depth ty) 0) with
        | .error _ => .error ()
        | .ok bt =>
          match body.lamPw with
          | some pwI =>
            if pwEqFO mb.pw pwI then .ok (.forallE ty (abstract1FO bt depth 0) mb)
            else .error ()
          | none =>
            match inferIOFastP prim fuel final limit (depth + 1) bt with
            | .error _ => .error ()
            | .ok btt =>
              match whnfFastP prim fuel final limit (depth + 1) btt with
              | .error _ => .error ()
              | .ok wb =>
                match exprAsSort? wb with
                | none => .error ()
                | some vb =>
                  if pwEqFO (Level.zeronessOf vb) mb.pw then
                    .ok (.forallE ty (abstract1FO bt depth 0) mb)
                  else .error ()
    | .app f a =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferIOFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        let sp := collectAppSpineAcc f [a]
        match inferIOFastP prim fuel final limit depth sp.fn with
        | .error _ => .error ()
        | .ok tf => inferIOAppSpineFastP prim fuel final limit depth tf [] sp.args
    | .proj sn i pe =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferIOFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match inferIOFastP prim fuel final limit depth pe with
        | .error _ => .error ()
        | .ok tpe =>
          match whnfFastP prim fuel final limit depth tpe with
          | .error _ => .error ()
          | .ok te =>
            let sp := collectAppSpineAcc te []
            match exprAsConst? sp.fn with
            | none => .error ()
            | some hd =>
              match indexedFindProj? final limit hd.name i with
              | some entry =>
                if keyEqFO hd.name sn && Nat.beq sp.args.length entry.numParams &&
                    Nat.beq hd.levels.length entry.levelParams.length &&
                    entry.fireOkPure fuel hd.levels then
                  liftOptSilent (md := md) (projEntryTypeAtClosedFO? entry hd.levels sp.args pe)
                else .error ()
              | none => .error ()

/-- First-order `structUnitCert`. -/
def structUnitCertFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, a, b =>
    match inferIOFastP prim fuel final limit depth a with
    | .error _ => .error ()
    | .ok ta =>
      match whnfFastP prim fuel final limit depth ta with
      | .error _ => .error ()
      | .ok wta =>
        match structUnitHeadIdx final limit wta with
        | none => .ok false
        | some h =>
          match inferIOFastP prim fuel final limit depth b with
          | .error _ => .error ()
          | .ok tb =>
            match whnfFastP prim fuel final limit depth tb with
            | .error _ => .error ()
            | .ok wtb =>
              match defeqFastP prim fuel final limit depth true wta wtb with
              | .error _ => .error ()
              | .ok okd =>
                match okd with
                | false => .ok false
                | true =>
                  iotaCertsSpineFastP prim fuel final limit depth false
                    (exprInstLevelParamsFO h.cvT.levelParams h.us' h.cvT.type) [] h.wArgs

/-- First-order `proofIrrel` (unit-like + `Prop`). -/
def proofIrrelFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, a, b =>
    match inferIOFastP prim fuel final limit depth a with
    | .error _ => .error ()
    | .ok ta =>
      match whnfFastP prim fuel final limit depth ta with
      | .error _ => .error ()
      | .ok wta =>
        if isUnitLikeTyIdx final limit wta then
          match inferIOFastP prim fuel final limit depth b with
          | .error _ => .error ()
          | .ok tb =>
            match whnfFastP prim fuel final limit depth tb with
            | .error _ => .error ()
            | .ok wtb => .ok (isUnitLikeTyIdx final limit wtb)
        else
          match inferIOFastP prim fuel final limit depth ta with
          | .error _ => .error ()
          | .ok tta =>
            match whnfFastP prim fuel final limit depth tta with
            | .error _ => .error ()
            | .ok wa =>
              match exprAsSort? wa with
              | none => .ok false
              | some uT =>
                match liftOptSilent (md := md) (Level.isEquivPure fuel uT .zero) with
                | .error _ => .error ()
                | .ok okA =>
                  match okA with
                  | false => .ok false
                  | true =>
                    match inferIOFastP prim fuel final limit depth b with
                    | .error _ => .error ()
                    | .ok tb =>
                      match inferIOFastP prim fuel final limit depth tb with
                      | .error _ => .error ()
                      | .ok ttb =>
                        match whnfFastP prim fuel final limit depth ttb with
                        | .error _ => .error ()
                        | .ok wb =>
                          match exprAsSort? wb with
                          | none => .ok false
                          | some vT =>
                            liftOptSilent (md := md) (Level.isEquivPure fuel vT .zero)

/-- First-order hoisted `propIrrel` with `notProofIdx` / `isProofIdx` fast arms. -/
def propIrrelFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, a, b =>
    if notProofIdx final limit a || notProofIdx final limit b then
      .ok false
    else if isProofIdx final limit a && isProofIdx final limit b then
      .ok true
    else
      match inferIOFastP prim fuel final limit depth a with
      | .error _ => .error ()
      | .ok ta =>
        match inferIOFastP prim fuel final limit depth ta with
        | .error _ => .error ()
        | .ok tta =>
          match whnfFastP prim fuel final limit depth tta with
          | .error _ => .error ()
          | .ok wa =>
            match exprAsSort? wa with
            | none => .ok false
            | some uT =>
              match liftOptSilent (md := md) (Level.isEquivPure fuel uT .zero) with
              | .error _ => .error ()
              | .ok okA =>
                match okA with
                | false => .ok false
                | true =>
                  match inferIOFastP prim fuel final limit depth b with
                  | .error _ => .error ()
                  | .ok tb =>
                    match inferIOFastP prim fuel final limit depth tb with
                    | .error _ => .error ()
                    | .ok ttb =>
                      match whnfFastP prim fuel final limit depth ttb with
                      | .error _ => .error ()
                      | .ok wb =>
                        match exprAsSort? wb with
                        | none => .ok false
                        | some vT =>
                          liftOptSilent (md := md) (Level.isEquivPure fuel vT .zero)

/-- First-order `stuckIrrel` (structEta both ways, structUnit, proofIrrel). -/
def stuckIrrelFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, a, b =>
    let tryEtaL : SilentM md Bool :=
      if etaCtorShapeIdx final limit a then
        match inferIOFastP prim fuel final limit depth b with
        | .error _ => .error ()
        | .ok tb =>
          match whnfFastP prim fuel final limit depth tb with
          | .error _ => .error ()
          | .ok wtb => structEtaCertWithFastP prim fuel final limit depth a b wtb
      else .ok false
    match tryEtaL with
    | .error _ => .error ()
    | .ok okL =>
      match okL with
      | true => .ok true
      | false =>
        let tryEtaR : SilentM md Bool :=
          if etaCtorShapeIdx final limit b then
            match inferIOFastP prim fuel final limit depth a with
            | .error _ => .error ()
            | .ok ta =>
              match whnfFastP prim fuel final limit depth ta with
              | .error _ => .error ()
              | .ok wta => structEtaCertWithFastP prim fuel final limit depth b a wta
          else .ok false
        match tryEtaR with
        | .error _ => .error ()
        | .ok okR =>
          match okR with
          | true => .ok true
          | false =>
            match structUnitCertFastP prim fuel final limit depth a b with
            | .error _ => .error ()
            | .ok okU =>
              match okU with
              | true => .ok true
              | false => proofIrrelFastP prim fuel final limit depth a b

/-- First-order structural / stuck definitional equality step via non-mutual
`classifyStuckFO` and telescope-batched `defeqTeleFast`. -/
def defeqStuckFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, a', b' =>
    match classifyStuckFO a' b' with
    | .okTrue => .ok true
    | .okFalse => .ok false
    | .eqLevel u v => liftOptSilent (md := md) (Level.isEquivPure fuel u v)
    | .eqConst us us' =>
      match liftOptSilent (md := md) (Level.isEquivListPure fuel us us') with
      | .error _ => .error ()
      | .ok bl =>
        match bl with
        | true => .ok true
        | false => stuckIrrelFastP prim fuel final limit depth a' b'
    | .defeqPair x y => defeqFastP prim fuel final limit depth true x y
    | .strLitL st =>
      if strLitSupportedIdx final limit then
        defeqFastP prim fuel final limit depth true (strLitToConstructorFO st) b'
      else stuckIrrelFastP prim fuel final limit depth a' b'
    | .strLitR st =>
      if strLitSupportedIdx final limit then
        defeqFastP prim fuel final limit depth true a' (strLitToConstructorFO st)
      else stuckIrrelFastP prim fuel final limit depth a' b'
    | .binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
      match defeqFastP prim fuel final limit depth true ty₁ ty₂ with
      | .error _ => .error ()
      | .ok b1 =>
        match b1 with
        | false => .ok false
        | true =>
          match defeqTeleFastP prim fuel final limit (depth + 1) isForall
              body₁ body₂ [.fvar depth ty₂] with
          | .error _ => .error ()
          | .ok b2 =>
            match b2 with
            | false => .ok false
            | true => if pwEqFO m₁.pw m₂.pw then .ok true else .error ()
    | .appApp fn₁ fn₂ as₁ as₂ =>
      match defeqFastP prim fuel final limit depth true fn₁ fn₂ with
      | .error _ => .error ()
      | .ok bfn =>
        match bfn with
        | false => stuckIrrelFastP prim fuel final limit depth a' b'
        | true =>
          match defEqListFastP prim fuel final limit depth as₁ as₂ with
          | .error _ => .error ()
          | .ok bargs =>
            match bargs with
            | true => .ok true
            | false => stuckIrrelFastP prim fuel final limit depth a' b'
    | .projSub e₁ e₂ =>
      match defeqFastP prim fuel final limit depth true e₁ e₂ with
      | .error _ => .error ()
      | .ok be1 =>
        match be1 with
        | true => .ok true
        | false => stuckIrrelFastP prim fuel final limit depth a' b'
    | .etaL ty₁ body₁ m₁ =>
      match etaCertFastP prim fuel final limit depth ty₁ body₁ m₁ b' with
      | .error _ => .error ()
      | .ok be =>
        match be with
        | true => .ok true
        | false => stuckIrrelFastP prim fuel final limit depth a' b'
    | .etaR ty₂ body₂ m₂ =>
      match etaCertFastP prim fuel final limit depth ty₂ body₂ m₂ a' with
      | .error _ => .error ()
      | .ok be =>
        match be with
        | true => .ok true
        | false => stuckIrrelFastP prim fuel final limit depth a' b'
    | .irrel => stuckIrrelFastP prim fuel final limit depth a' b'

/-- First-order `whnf` loop with direct `.constHead` unfolding via
`unfoldConstHeadIdx`, `isNatRedCandidate` filtering, and closed-subterm
`depth := 0` rebasing. -/
def whnfFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md)
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match classifyWhnfKind e with
    | .val => .ok e
    | .err => .error ()
    | .constHead =>
      if !Nat.beq depth 0 then
        match whnfFastP prim fuel final limit 0 e with
        | .ok out => if !hasFvarFO out then .ok out else .error ()
        | .error _ => .error ()
      else
        match unfoldConstHeadIdx final limit e with
        | some e₂ => whnfFastP prim fuel final limit 0 e₂
        | none => .ok e
    | .redex =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match whnfFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match whnfCoreFastP prim fuel final limit depth e with
        | .error _ => .error ()
        | .ok e₁ =>
          let natStep : SilentM md (Option (Expr md)) :=
            if prim.any && isPrimRedCandidate prim e₁ then
              reducePrimFastP prim fuel final limit depth e₁
            else if isNatRedCandidate e₁ then
              reduceNatFastP prim fuel final limit depth e₁
            else .ok none
          match natStep with
          | .error _ => .error ()
          | .ok res =>
            match res with
            | some e₂ => whnfFastP prim fuel final limit depth e₂
            | none =>
              match unfoldDefinitionIdx final limit e₁ with
              | some e₂ => whnfFastP prim fuel final limit depth e₂
              | none => .ok e₁

/-- Delayed-substitution first-order telescope spine certification (`iotaCerts`):
skips all `instantiate1` work on `.never` slots when `lic = true`. -/
def iotaCertsSpineFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Bool → Expr md →
    List (Expr md) → List (Expr md) → SilentM md Bool
  | _, 0, _, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, lic, tySpine, subsRev, args =>
    match args with
    | [] => .ok true
    | arg :: rest =>
      match exprAsForall? tySpine with
      | none => .ok false
      | some p =>
        if Nat.beq (bvarBoundFO arg) 0 then
          if lic && p.bmeta.pw.isNever then
            iotaCertsSpineFastP prim fuel final limit depth lic p.body (arg :: subsRev) rest
          else
            match inferIOFastP prim fuel final limit depth arg with
            | .error _ => .error ()
            | .ok ta =>
              match defeqFastP prim fuel final limit depth true ta
                  (instantiateListClosedFO p.ty subsRev 0) with
              | .error _ => .error ()
              | .ok ok1 =>
                match ok1 with
                | true =>
                  iotaCertsSpineFastP prim fuel final limit depth lic p.body (arg :: subsRev) rest
                | false => .ok false
        else .ok false

/-- First-order `structEtaProjCerts`. -/
def structEtaProjCertsFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Key md → List Level →
    List (Expr md) → Expr md → List LevelParam → List Nat → SilentM md Bool
  | _, 0, _, _, _, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, T, us', targs, b, lpsT, idxs =>
    match idxs with
    | [] => .ok true
    | i :: rest =>
      match indexedFind? final limit (projFnName T i) with
      | none => .ok false
      | some ci =>
        match ciAsRecInfo? ci with
        | none => .ok false
        | some rp =>
          if natListEqFO rp.cv.levelParams lpsT &&
              (stripPisFO (targs.length + 1) rp.cv.type).isSome then
            match iotaCertsSpineFastP prim fuel final limit depth false
                (exprInstLevelParamsFO rp.cv.levelParams us' rp.cv.type) [] (targs ++ [b]) with
            | .error _ => .error ()
            | .ok ok1 =>
              match ok1 with
              | true => structEtaProjCertsFastP prim fuel final limit depth T us' targs b lpsT rest
              | false => .ok false
          else .ok false

/-- First-order `etaCert` (at `.verified`, validating `pwEqFO m₁.pw m₂.pw`). -/
def etaCertFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → BinderMeta →
    Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, ty₁, body₁, m₁, b =>
    match inferIOFastP prim fuel final limit depth b with
    | .error _ => .error ()
    | .ok tb =>
      match whnfFastP prim fuel final limit depth tb with
      | .error _ => .error ()
      | .ok wtb =>
        match exprAsForall? wtb with
        | none => .ok false
        | some p =>
          match defeqFastP prim fuel final limit depth true p.ty ty₁ with
          | .error _ => .error ()
          | .ok ok1 =>
            match ok1 with
            | false => .ok false
            | true =>
              match defeqFastP prim fuel final limit (depth + 1) true
                  (instantiate1FO body₁ (.fvar depth ty₁) 0) (.app b (.fvar depth ty₁)) with
              | .error _ => .error ()
              | .ok ok2 =>
                match ok2 with
                | false => .ok false
                | true =>
                  if pwEqFO m₁.pw p.bmeta.pw then .ok true else .error ()

/-- First-order pairwise definitional equality on expression lists (`defEqList`). -/
def defEqListFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → List (Expr md) → List (Expr md) → SilentM md Bool
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, as, bs =>
    match as with
    | [] =>
      match bs with
      | [] => .ok true
      | _ :: _ => .ok false
    | a :: as' =>
      match bs with
      | [] => .ok false
      | b :: bs' =>
        match defeqFastP prim fuel final limit depth true a b with
        | .error _ => .error ()
        | .ok ok1 =>
          match ok1 with
          | true => defEqListFastP prim fuel final limit depth as' bs'
          | false => .ok false

/-- First-order definitional equality (`defeqBody` at `.verified`) with
closed-subterm `depth := 0` rebasing, delegating to `defeqCoreFast` after
head-normalizing both sides once. -/
def defeqFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Bool → Expr md → Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, pi, a, b =>
    if exprEqFO a b then .ok true
    else
      let k := clampDepthPairFO depth a b
      if Nat.blt k depth then
        defeqFastP prim fuel final limit k pi a b
      else if pi && exprIsBoolTrueFO b && Nat.beq depth 0 then
        match whnfFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok w =>
          if exprIsBoolTrueFO w then .ok true
          else defeqCoreFastP prim fuel final limit depth pi w b
      else
        match whnfCoreFastP prim fuel final limit depth a with
        | .error _ => .error ()
        | .ok a' =>
          match whnfCoreFastP prim fuel final limit depth b with
          | .error _ => .error ()
          | .ok b' => defeqCoreFastP prim fuel final limit depth pi a' b'

/-- Batched multi-λ β-reduction over a spine: accumulates closed arguments into
`subsRev` and performs a single `instantiateListClosedFO` once the λ-prefix ends. -/
def whnfBetaSpineFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md)
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e, subsRev, args =>
    match args with
    | [] =>
      let e' := instantiateListClosedFO e subsRev 0
      match exprAsLam? e' with
      | some _ => .ok e'
      | none => whnfCoreFastP prim fuel final limit depth e'
    | arg :: rest =>
      match exprAsLam? e with
      | none =>
        whnfCoreFastP prim fuel final limit depth
          (Expr.mkAppN (instantiateListClosedFO e subsRev 0) (arg :: rest))
      | some p =>
        if Nat.beq (bvarBoundFO arg) 0 then
          if p.bmeta.pw.isNever then
            whnfBetaSpineFastP prim fuel final limit depth p.body (arg :: subsRev) rest
          else
            match inferIOFastP prim fuel final limit depth arg with
            | .error _ => .error ()
            | .ok ta =>
              match defeqFastP prim fuel final limit depth true ta
                  (instantiateListClosedFO p.ty subsRev 0) with
              | .error _ => .error ()
              | .ok okd =>
                match okd with
                | true =>
                  whnfBetaSpineFastP prim fuel final limit depth p.body (arg :: subsRev) rest
                | false =>
                  .ok (Expr.mkAppN (instantiateListClosedFO e subsRev 0) (arg :: rest))
        else
          .ok (Expr.mkAppN (instantiateListClosedFO e subsRev 0) (arg :: rest))

/-- Delayed-substitution io-grade application spine inference: skips `.never`
binders with zero intermediate `instantiate1` or argument checks. -/
def inferIOAppSpineFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md)
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, tySpine, subsRev, args =>
    match args with
    | [] => .ok (instantiateListClosedFO tySpine subsRev 0)
    | arg :: rest =>
      if Nat.beq (bvarBoundFO arg) 0 then
        match exprAsForall? tySpine with
        | some p =>
          if p.bmeta.pw.isNever then
            inferIOAppSpineFastP prim fuel final limit depth p.body (arg :: subsRev) rest
          else
            match inferIOFastP prim fuel final limit depth arg with
            | .error _ => .error ()
            | .ok ta =>
              match defeqFastP prim fuel final limit depth true ta
                  (instantiateListClosedFO p.ty subsRev 0) with
              | .error _ => .error ()
              | .ok okd =>
                match okd with
                | true =>
                  inferIOAppSpineFastP prim fuel final limit depth p.body (arg :: subsRev) rest
                | false => .error ()
        | none =>
          match whnfFastP prim fuel final limit depth (instantiateListClosedFO tySpine subsRev 0) with
          | .error _ => .error ()
          | .ok wf =>
            match exprAsForall? wf with
            | none => .error ()
            | some p =>
              if p.bmeta.pw.isNever then
                inferIOAppSpineFastP prim fuel final limit depth p.body [arg] rest
              else
                match inferIOFastP prim fuel final limit depth arg with
                | .error _ => .error ()
                | .ok ta =>
                  match defeqFastP prim fuel final limit depth true ta p.ty with
                  | .error _ => .error ()
                  | .ok okd =>
                    match okd with
                    | true =>
                      inferIOAppSpineFastP prim fuel final limit depth p.body [arg] rest
                    | false => .error ()
      else .error ()

/-- Telescope-batched io-grade `∀` sort inference (zero intermediate `instantiate1`). -/
def inferIOForallTeleFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    SilentM md Level
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e, fvsRev =>
    match exprAsForall? e with
    | some p =>
      let ty' := instantiateListClosedFO p.ty fvsRev 0
      match inferIOFastP prim fuel final limit depth ty' with
      | .error _ => .error ()
      | .ok sty =>
        match whnfFastP prim fuel final limit depth sty with
        | .error _ => .error ()
        | .ok wty =>
          match exprAsSort? wty with
          | none => .error ()
          | some u =>
            match inferIOForallTeleFastP prim fuel final limit (depth + 1) p.body
                (.fvar depth ty' :: fvsRev) with
            | .error _ => .error ()
            | .ok v =>
              if pwEqFO (Level.zeronessOf v) p.bmeta.pw then .ok (.imax u v)
              else .error ()
    | none =>
      match inferIOFastP prim fuel final limit depth (instantiateListClosedFO e fvsRev 0) with
      | .error _ => .error ()
      | .ok sb =>
        match whnfFastP prim fuel final limit depth sb with
        | .error _ => .error ()
        | .ok wb =>
          match exprAsSort? wb with
          | none => .error ()
          | some v => .ok v

/-- Telescope-batched io-grade `λ` inference: zero domain `abstract1` calls and
one bulk `abstractRangeFO` on the leaf body type. -/
def inferIOLamTeleFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Nat → Expr md → List (Expr md) →
    SilentM md (Expr md)
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, baseDepth, k, e, fvsRev =>
    match exprAsLam? e with
    | none => .error ()
    | some p =>
      let curDepth := baseDepth + k
      let ty' := instantiateListClosedFO p.ty fvsRev 0
      let fvsRev' := Expr.fvar curDepth ty' :: fvsRev
      match p.body.lamPw with
      | some pwI =>
        if pwEqFO p.bmeta.pw pwI then
          match inferIOLamTeleFastP prim fuel final limit baseDepth (k + 1) p.body fvsRev' with
          | .error _ => .error ()
          | .ok resBody => .ok (.forallE p.ty resBody p.bmeta)
        else .error ()
      | none =>
        match inferIOFastP prim fuel final limit (curDepth + 1)
            (instantiateListClosedFO p.body fvsRev' 0) with
        | .error _ => .error ()
        | .ok bt =>
          match inferIOFastP prim fuel final limit (curDepth + 1) bt with
          | .error _ => .error ()
          | .ok btt =>
            match whnfFastP prim fuel final limit (curDepth + 1) btt with
            | .error _ => .error ()
            | .ok wb =>
              match exprAsSort? wb with
              | none => .error ()
              | some vb =>
                if pwEqFO (Level.zeronessOf vb) p.bmeta.pw then
                  .ok (.forallE p.ty (abstractRangeFO bt baseDepth (k + 1) 0) p.bmeta)
                else .error ()

/-- Telescope-batched definitional equality for consecutive `∀` or `λ` binders
(one bulk `instantiateListClosedFO` per domain and body). -/
def defeqTeleFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Bool → Expr md → Expr md →
    List (Expr md) → SilentM md Bool
  | _, 0, _, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, isForall, a, b, fvsRev =>
    if exprEqFO a b then .ok true
    else
      match extractBinderPair isForall a b with
    | some bp =>
      let ty₁' := instantiateListClosedFO bp.ty₁ fvsRev 0
      let ty₂' := instantiateListClosedFO bp.ty₂ fvsRev 0
      match defeqFastP prim fuel final limit depth true ty₁' ty₂' with
      | .error _ => .error ()
      | .ok b1 =>
        match b1 with
        | false => .ok false
        | true =>
          match defeqTeleFastP prim fuel final limit (depth + 1) isForall
              bp.body₁ bp.body₂ (.fvar depth ty₂' :: fvsRev) with
          | .error _ => .error ()
          | .ok b2 =>
            match b2 with
            | false => .ok false
            | true => if pwEqFO bp.m₁.pw bp.m₂.pw then .ok true else .error ()
    | none =>
      defeqFastP prim fuel final limit depth true
        (instantiateListClosedFO a fvsRev 0)
        (instantiateListClosedFO b fvsRev 0)

end

/-- `.pass` wrapper preserving `iotaCertsFast` signature over `iotaCertsSpineFast`. -/
def iotaCertsFastP (prim : PrimEnable) (fuel : Nat) (final : FinalTrie md) (limit depth : Nat) (lic : Bool)
    (tySpine : Expr md) (args : List (Expr md)) : SilentM md Bool :=
  iotaCertsSpineFastP prim fuel final limit depth lic tySpine [] args

/-- First-order left-lambda η / stuck-irrelevance helper (kept outside
`reduceNatFast._mutual`). -/
def defeqEtaLFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → BinderMeta →
    Expr md → SilentM md Bool
  | _, 0, _, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, ty₁, body₁, m₁, b =>
    match etaCertFastP prim fuel final limit depth ty₁ body₁ m₁ b with
    | .error _ => .error ()
    | .ok be =>
      match be with
      | true => .ok true
      | false => stuckIrrelFastP prim fuel final limit depth (.lam ty₁ body₁ m₁) b

/-- First-order right-lambda η / stuck-irrelevance helper (kept outside
`reduceNatFast._mutual`). -/
def defeqEtaRFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → Expr md →
    BinderMeta → SilentM md Bool
  | _, 0, _, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, a, ty₂, body₂, m₂ =>
    match etaCertFastP prim fuel final limit depth ty₂ body₂ m₂ a with
    | .error _ => .error ()
    | .ok be =>
      match be with
      | true => .ok true
      | false => stuckIrrelFastP prim fuel final limit depth a (.lam ty₂ body₂ m₂)

set_option maxHeartbeats 3200000 in
mutual

/-- First-order full-grade type inference (`inferBody` at `.verified`) with
spine-batched `.app`, telescope-batched `.forallE`/`.lam`, guarded `SubstFast`,
and closed-subterm `depth := 0` rebasing. Lives in its own compact 4-function
`mutual` block outside `reduceNatFast._mutual`. -/
def inferFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md)
  | _, 0, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e =>
    match e with
    | .sort u => .ok (.sort (.succ u))
    | .fvar idx ty => if idx < depth then .ok ty else .error ()
    | .const n us =>
      match indexedFind? final limit n with
      | none => .error ()
      | some ci =>
        if ci.isTowerEntry then .error ()
        else
          let cv := ci.toConstantVal
          if Nat.beq us.length cv.levelParams.length then
            .ok (exprInstLevelParamsFO cv.levelParams us cv.type)
          else .error ()
    | .lit l =>
      match l with
      | .natVal _ =>
        if natLitSupportedIdx final limit then .ok (.const natName []) else .error ()
      | .strVal _ =>
        if strLitSupportedIdx final limit then .ok (.const stringName []) else .error ()
    | .letE _ _ _ _ => .error ()
    | .bvar _ => .error ()
    | .forallE ty body mb =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match inferFastP prim fuel final limit depth ty with
        | .error _ => .error ()
        | .ok sty =>
          match whnfFastP prim fuel final limit depth sty with
          | .error _ => .error ()
          | .ok wty =>
            match exprAsSort? wty with
            | none => .error ()
            | some u =>
              match inferForallTeleFastP prim fuel final limit (depth + 1) body [.fvar depth ty] with
              | .error _ => .error ()
              | .ok v =>
                if pwEqFO (Level.zeronessOf v) mb.pw then .ok (.sort (.imax u v))
                else .error ()
    | .lam ty body mb =>
      let me := exprMetaFO e
      let k := clampDepthWithFO depth me.fvarBound e
      if Nat.blt k depth then
        match inferFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else if Nat.beq me.bvarBound 0 && Nat.ble me.fvarBound depth then
        inferLamTeleFastP prim fuel final limit depth 0 e []
      else
        match inferFastP prim fuel final limit depth ty with
        | .error _ => .error ()
        | .ok sty =>
          match whnfFastP prim fuel final limit depth sty with
          | .error _ => .error ()
          | .ok wty =>
            match exprAsSort? wty with
            | none => .error ()
            | some _ =>
              match inferFastP prim fuel final limit (depth + 1) (instantiate1FO body (.fvar depth ty) 0) with
              | .error _ => .error ()
              | .ok bt =>
                match body.lamPw with
                | some pwI =>
                  if pwEqFO mb.pw pwI then .ok (.forallE ty (abstract1FO bt depth 0) mb)
                  else .error ()
                | none =>
                  match inferIOFastP prim fuel final limit (depth + 1) bt with
                  | .error _ => .error ()
                  | .ok btt =>
                    match whnfFastP prim fuel final limit (depth + 1) btt with
                    | .error _ => .error ()
                    | .ok wb =>
                      match exprAsSort? wb with
                      | none => .error ()
                      | some vb =>
                        if pwEqFO (Level.zeronessOf vb) mb.pw then
                          .ok (.forallE ty (abstract1FO bt depth 0) mb)
                        else .error ()
    | .app f a =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        let sp := collectAppSpineAcc f [a]
        match inferFastP prim fuel final limit depth sp.fn with
        | .error _ => .error ()
        | .ok tf => inferAppSpineFastP prim fuel final limit depth tf [] sp.args
    | .proj sn i pe =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferFastP prim fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match inferFastP prim fuel final limit depth pe with
        | .error _ => .error ()
        | .ok tpe =>
          match whnfFastP prim fuel final limit depth tpe with
          | .error _ => .error ()
          | .ok te =>
            let sp := collectAppSpineAcc te []
            match exprAsConst? sp.fn with
            | none => .error ()
            | some hd =>
              match indexedFindProj? final limit hd.name i with
              | some entry =>
                if keyEqFO hd.name sn && Nat.beq sp.args.length entry.numParams &&
                    Nat.beq hd.levels.length entry.levelParams.length &&
                    entry.fireOkPure fuel hd.levels then
                  liftOptSilent (md := md) (projEntryTypeAtClosedFO? entry hd.levels sp.args pe)
                else .error ()
              | none => .error ()

/-- Delayed-substitution full-grade application spine inference. -/
def inferAppSpineFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md)
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, tySpine, subsRev, args =>
    match args with
    | [] => .ok (instantiateListClosedFO tySpine subsRev 0)
    | arg :: rest =>
      if Nat.beq (bvarBoundFO arg) 0 then
        match exprAsForall? tySpine with
        | some p =>
          match inferFastP prim fuel final limit depth arg with
          | .error _ => .error ()
          | .ok ta =>
            match defeqFastP prim fuel final limit depth true ta
                (instantiateListClosedFO p.ty subsRev 0) with
            | .error _ => .error ()
            | .ok okd =>
              match okd with
              | true => inferAppSpineFastP prim fuel final limit depth p.body (arg :: subsRev) rest
              | false => .error ()
        | none =>
          match whnfFastP prim fuel final limit depth (instantiateListClosedFO tySpine subsRev 0) with
          | .error _ => .error ()
          | .ok wf =>
            match exprAsForall? wf with
            | none => .error ()
            | some p =>
              match inferFastP prim fuel final limit depth arg with
              | .error _ => .error ()
              | .ok ta =>
                match defeqFastP prim fuel final limit depth true ta p.ty with
                | .error _ => .error ()
                | .ok okd =>
                  match okd with
                  | true => inferAppSpineFastP prim fuel final limit depth p.body [arg] rest
                  | false => .error ()
      else .error ()

/-- Telescope-batched full-grade `∀` sort inference. -/
def inferForallTeleFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    SilentM md Level
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, depth, e, fvsRev =>
    match exprAsForall? e with
    | some p =>
      let ty' := instantiateListClosedFO p.ty fvsRev 0
      match inferFastP prim fuel final limit depth ty' with
      | .error _ => .error ()
      | .ok sty =>
        match whnfFastP prim fuel final limit depth sty with
        | .error _ => .error ()
        | .ok wty =>
          match exprAsSort? wty with
          | none => .error ()
          | some u =>
            match inferForallTeleFastP prim fuel final limit (depth + 1) p.body
                (.fvar depth ty' :: fvsRev) with
            | .error _ => .error ()
            | .ok v =>
              if pwEqFO (Level.zeronessOf v) p.bmeta.pw then .ok (.imax u v)
              else .error ()
    | none =>
      match inferFastP prim fuel final limit depth (instantiateListClosedFO e fvsRev 0) with
      | .error _ => .error ()
      | .ok sb =>
        match whnfFastP prim fuel final limit depth sb with
        | .error _ => .error ()
        | .ok wb =>
          match exprAsSort? wb with
          | none => .error ()
          | some v => .ok v

/-- Telescope-batched full-grade `λ` inference: validates every domain sort,
performs zero domain `abstract1` calls, and runs one bulk `abstractRangeFO` on
the leaf body type. -/
def inferLamTeleFastP : PrimEnable → Nat → FinalTrie md → Nat → Nat → Nat → Expr md → List (Expr md) →
    SilentM md (Expr md)
  | _, 0, _, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, baseDepth, k, e, fvsRev =>
    match exprAsLam? e with
    | none => .error ()
    | some p =>
      let curDepth := baseDepth + k
      let ty' := instantiateListClosedFO p.ty fvsRev 0
      match inferFastP prim fuel final limit curDepth ty' with
      | .error _ => .error ()
      | .ok sty =>
        match whnfFastP prim fuel final limit curDepth sty with
        | .error _ => .error ()
        | .ok wty =>
          match exprAsSort? wty with
          | none => .error ()
          | some _ =>
            let fvsRev' := Expr.fvar curDepth ty' :: fvsRev
            match p.body.lamPw with
            | some pwI =>
              if pwEqFO p.bmeta.pw pwI then
                match inferLamTeleFastP prim fuel final limit baseDepth (k + 1) p.body fvsRev' with
                | .error _ => .error ()
                | .ok resBody => .ok (.forallE p.ty resBody p.bmeta)
              else .error ()
            | none =>
              match inferFastP prim fuel final limit (curDepth + 1)
                  (instantiateListClosedFO p.body fvsRev' 0) with
              | .error _ => .error ()
              | .ok bt =>
                match inferIOFastP prim fuel final limit (curDepth + 1) bt with
                | .error _ => .error ()
                | .ok btt =>
                  match whnfFastP prim fuel final limit (curDepth + 1) btt with
                  | .error _ => .error ()
                  | .ok wb =>
                    match exprAsSort? wb with
                    | none => .error ()
                    | some vb =>
                      if pwEqFO (Level.zeronessOf vb) p.bmeta.pw then
                        .ok (.forallE p.ty (abstractRangeFO bt baseDepth (k + 1) 0) p.bmeta)
                      else .error ()

end

/-- First-order annotation pass with O(1) pre-annotated let/proj-free zero-walk
skip, guarded `SubstFast`, and closed-subterm `depth := 0` rebasing. Standalone
`.peel` recursion outside `reduceNatFast._mutual`. -/
def annotateFastP : PrimEnable → Nat → FinalTrie md → Nat → Bool → Nat → Expr md → SilentM md (Expr md)
  | _, 0, _, _, _, _, _ => .error ()
  | prim, fuel + 1, final, limit, preAnnotated, depth, e =>
    match e with
    | .bvar _ => .ok e
    | .sort _ => .ok e
    | .const _ _ => .ok e
    | .fvar idx _ => if idx < depth then .ok e else .error ()
    | .lit l =>
      match l with
      | .natVal _ =>
        if natLitSupportedIdx final limit then .ok e else .error ()
      | .strVal _ =>
        if strLitSupportedIdx final limit then .ok e else .error ()
    | .app f a =>
      let me := exprMetaFO e
      if preAnnotated && !me.hasLetProj && Nat.beq me.bvarBound 0 &&
          Nat.ble me.fvarBound depth then
        .ok e
      else
        let k := clampDepthWithFO depth me.fvarBound e
        if Nat.blt k depth then
          match annotateFastP prim fuel final limit preAnnotated k e with
          | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
          | .error _ => .error ()
        else
          match annotateFastP prim fuel final limit preAnnotated depth f with
          | .error _ => .error ()
          | .ok f' =>
            match annotateFastP prim fuel final limit preAnnotated depth a with
            | .error _ => .error ()
            | .ok a' => .ok (.app f' a')
    | .forallE ty body mb =>
      let me := exprMetaFO e
      if preAnnotated && !me.hasLetProj && Nat.beq me.bvarBound 0 &&
          Nat.ble me.fvarBound depth then
        .ok e
      else
        let k := clampDepthWithFO depth me.fvarBound e
        if Nat.blt k depth then
          match annotateFastP prim fuel final limit preAnnotated k e with
          | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
          | .error _ => .error ()
        else
          match annotateFastP prim fuel final limit preAnnotated depth ty with
          | .error _ => .error ()
          | .ok ty' =>
            match annotateFastP prim fuel final limit preAnnotated (depth + 1)
                (instantiate1FO body (.fvar depth ty') 0) with
            | .error _ => .error ()
            | .ok body' =>
              let pwM : SilentM md PropWhen :=
                if preAnnotated || pwWritten mb.pw then .ok mb.pw
                else
                  match typeSortPWIdx final limit body' with
                  | some pw => .ok pw
                  | none =>
                    match inferIOFastP prim fuel final limit (depth + 1) body' with
                    | .error _ => .error ()
                    | .ok sb =>
                      match whnfFastP prim fuel final limit (depth + 1) sb with
                      | .error _ => .error ()
                      | .ok wb =>
                        match exprAsSort? wb with
                        | none => .error ()
                        | some v => .ok (Level.zeronessOf v)
              match pwM with
              | .error _ => .error ()
              | .ok pw => .ok (.forallE ty' (abstract1FO body' depth 0) { mb with pw })
    | .lam ty body mb =>
      let me := exprMetaFO e
      if preAnnotated && !me.hasLetProj && Nat.beq me.bvarBound 0 &&
          Nat.ble me.fvarBound depth then
        .ok e
      else
        let k := clampDepthWithFO depth me.fvarBound e
        if Nat.blt k depth then
          match annotateFastP prim fuel final limit preAnnotated k e with
          | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
          | .error _ => .error ()
        else
          match annotateFastP prim fuel final limit preAnnotated depth ty with
          | .error _ => .error ()
          | .ok ty' =>
            match annotateFastP prim fuel final limit preAnnotated (depth + 1)
                (instantiate1FO body (.fvar depth ty') 0) with
            | .error _ => .error ()
            | .ok body' =>
              let pwM : SilentM md PropWhen :=
                if preAnnotated || pwWritten mb.pw then .ok mb.pw
                else
                  match proofPWIdx final limit body' with
                  | some pw => .ok pw
                  | none =>
                    match inferIOFastP prim fuel final limit (depth + 1) body' with
                    | .error _ => .error ()
                    | .ok bt =>
                      match inferIOFastP prim fuel final limit (depth + 1) bt with
                      | .error _ => .error ()
                      | .ok btt =>
                        match whnfFastP prim fuel final limit (depth + 1) btt with
                        | .error _ => .error ()
                        | .ok wb =>
                          match exprAsSort? wb with
                          | none => .error ()
                          | some vb => .ok (Level.zeronessOf vb)
              match pwM with
              | .error _ => .error ()
              | .ok pw => .ok (.lam ty' (abstract1FO body' depth 0) { mb with pw })
    | .letE ty v b _ =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match annotateFastP prim fuel final limit preAnnotated k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match annotateFastP prim fuel final limit preAnnotated depth ty with
        | .error _ => .error ()
        | .ok ty' =>
          match inferFastP prim fuel final limit depth ty' with
          | .error _ => .error ()
          | .ok sty =>
            match whnfFastP prim fuel final limit depth sty with
            | .error _ => .error ()
            | .ok w =>
              match exprAsSort? w with
              | none => .error ()
              | some _ =>
                match annotateFastP prim fuel final limit preAnnotated depth v with
                | .error _ => .error ()
                | .ok v' =>
                  match inferFastP prim fuel final limit depth v' with
                  | .error _ => .error ()
                  | .ok tv =>
                    match defeqFastP prim fuel final limit depth true tv ty' with
                    | .error _ => .error ()
                    | .ok bde =>
                      match bde with
                      | true =>
                        annotateFastP prim fuel final limit preAnnotated depth (instantiate1FO b v 0)
                      | false => .error ()
    | .proj sn i pe =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match annotateFastP prim fuel final limit preAnnotated k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match annotateFastP prim fuel final limit preAnnotated depth pe with
        | .error _ => .error ()
        | .ok pe' =>
          match inferIOFastP prim fuel final limit depth pe' with
          | .error _ => .error ()
          | .ok tpe =>
            match whnfFastP prim fuel final limit depth tpe with
            | .error _ => .error ()
            | .ok te =>
              let sp := collectAppSpineAcc te []
              match exprAsConst? sp.fn with
              | none => .error ()
              | some hd =>
                match indexedFindProj? final limit hd.name i with
                | some entry =>
                  if keyEqFO hd.name sn && Nat.beq sp.args.length entry.numParams then
                    .ok (.proj hd.name i pe')
                  else .error ()
                | none => .error ()

/-- `.pass` wrapper: ensure `e` head-normalizes to a sort. -/
def ensureSortFastP (prim : PrimEnable) (fuel : Nat) (final : FinalTrie md) (limit depth : Nat)
    (e : Expr md) : SilentM md Level :=
  match whnfFastP prim fuel final limit depth e with
  | .error _ => .error ()
  | .ok w =>
    match exprAsSort? w with
    | some u => .ok u
    | none => .error ()

/-- `.pass` wrapper: top-level definitional equality (`pi := true`). -/
def isDefEqFastP (prim : PrimEnable) (fuel : Nat) (final : FinalTrie md) (limit depth : Nat)
    (a b : Expr md) : SilentM md Bool :=
  defeqFastP prim fuel final limit depth true a b

/-! ## Unparameterized (`PrimEnable.none`) aliases preserving all existing entrypoints -/

abbrev reduceNatFast : Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Option (Expr md)) :=
  reduceNatFastP PrimEnable.none
abbrev iotaRecFast : Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Option (Expr md)) :=
  iotaRecFastP PrimEnable.none
abbrev majorToCtorFast : Nat → FinalTrie md → Nat → Nat → List (RecRule md) → Expr md → SilentM md (Expr md) :=
  majorToCtorFastP PrimEnable.none
abbrev structEtaCertWithFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → Expr md → SilentM md Bool :=
  structEtaCertWithFastP PrimEnable.none
abbrev defeqCoreFast : Nat → FinalTrie md → Nat → Nat → Bool → Expr md → Expr md → SilentM md Bool :=
  defeqCoreFastP PrimEnable.none
abbrev whnfCoreFast : Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md) :=
  whnfCoreFastP PrimEnable.none
abbrev inferIOFast : Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md) :=
  inferIOFastP PrimEnable.none
abbrev structUnitCertFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool :=
  structUnitCertFastP PrimEnable.none
abbrev proofIrrelFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool :=
  proofIrrelFastP PrimEnable.none
abbrev propIrrelFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool :=
  propIrrelFastP PrimEnable.none
abbrev stuckIrrelFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool :=
  stuckIrrelFastP PrimEnable.none
abbrev defeqStuckFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool :=
  defeqStuckFastP PrimEnable.none
abbrev whnfFast : Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md) :=
  whnfFastP PrimEnable.none
abbrev iotaCertsSpineFast : Nat → FinalTrie md → Nat → Nat → Bool → Expr md →
    List (Expr md) → List (Expr md) → SilentM md Bool :=
  iotaCertsSpineFastP PrimEnable.none
abbrev structEtaProjCertsFast : Nat → FinalTrie md → Nat → Nat → Key md → List Level →
    List (Expr md) → Expr md → List LevelParam → List Nat → SilentM md Bool :=
  structEtaProjCertsFastP PrimEnable.none
abbrev etaCertFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → BinderMeta →
    Expr md → SilentM md Bool :=
  etaCertFastP PrimEnable.none
abbrev defEqListFast : Nat → FinalTrie md → Nat → Nat → List (Expr md) → List (Expr md) → SilentM md Bool :=
  defEqListFastP PrimEnable.none
abbrev defeqFast : Nat → FinalTrie md → Nat → Nat → Bool → Expr md → Expr md → SilentM md Bool :=
  defeqFastP PrimEnable.none
abbrev whnfBetaSpineFast : Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md) :=
  whnfBetaSpineFastP PrimEnable.none
abbrev inferIOAppSpineFast : Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md) :=
  inferIOAppSpineFastP PrimEnable.none
abbrev inferIOForallTeleFast : Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) → SilentM md Level :=
  inferIOForallTeleFastP PrimEnable.none
abbrev inferIOLamTeleFast : Nat → FinalTrie md → Nat → Nat → Nat → Expr md → List (Expr md) → SilentM md (Expr md) :=
  inferIOLamTeleFastP PrimEnable.none
abbrev defeqTeleFast : Nat → FinalTrie md → Nat → Nat → Bool → Expr md → Expr md →
    List (Expr md) → SilentM md Bool :=
  defeqTeleFastP PrimEnable.none
abbrev iotaCertsFast (fuel : Nat) (final : FinalTrie md) (limit depth : Nat) (lic : Bool)
    (tySpine : Expr md) (args : List (Expr md)) : SilentM md Bool :=
  iotaCertsFastP PrimEnable.none fuel final limit depth lic tySpine args
abbrev defeqEtaLFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → BinderMeta →
    Expr md → SilentM md Bool :=
  defeqEtaLFastP PrimEnable.none
abbrev defeqEtaRFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → Expr md →
    BinderMeta → SilentM md Bool :=
  defeqEtaRFastP PrimEnable.none
abbrev inferFast : Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md) :=
  inferFastP PrimEnable.none
abbrev inferAppSpineFast : Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md) :=
  inferAppSpineFastP PrimEnable.none
abbrev inferForallTeleFast : Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) → SilentM md Level :=
  inferForallTeleFastP PrimEnable.none
abbrev inferLamTeleFast : Nat → FinalTrie md → Nat → Nat → Nat → Expr md → List (Expr md) → SilentM md (Expr md) :=
  inferLamTeleFastP PrimEnable.none
abbrev annotateFast : Nat → FinalTrie md → Nat → Bool → Nat → Expr md → SilentM md (Expr md) :=
  annotateFastP PrimEnable.none
abbrev ensureSortFast (fuel : Nat) (final : FinalTrie md) (limit depth : Nat)
    (e : Expr md) : SilentM md Level :=
  ensureSortFastP PrimEnable.none fuel final limit depth e
abbrev isDefEqFast (fuel : Nat) (final : FinalTrie md) (limit depth : Nat)
    (a b : Expr md) : SilentM md Bool :=
  isDefEqFastP PrimEnable.none fuel final limit depth a b

end Ix.Kernel
