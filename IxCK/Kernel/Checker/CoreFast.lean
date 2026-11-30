module

public import IxCK.Kernel.Checker.Silent
public import IxCK.Kernel.Checker.LevelFast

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
def reduceNatFast : Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Option (Expr md))
  | 0, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, e =>
    match classifyNatRedFO e with
    | .none => .ok none
    | .succ b =>
      if natLitSupportedIdx final limit then
        match whnfFast fuel final limit depth b with
        | .error _ => .error ()
        | .ok wa =>
          match rawNatLit?FO wa with
          | some n => .ok (some (.lit (.natVal (n + 1))))
          | none => .ok none
      else .ok none
    | .bin c a b =>
      if isNatBinOp c && natOpStoredIdx final limit c then
        match whnfFast fuel final limit depth a with
        | .error _ => .error ()
        | .ok wa =>
          match rawNatLit?FO wa with
          | some n₁ =>
            match whnfFast fuel final limit depth b with
            | .error _ => .error ()
            | .ok wb =>
              match rawNatLit?FO wb with
              | some n₂ => .ok (natOpResultFO c n₁ n₂)
              | none => .ok none
          | none => .ok none
      else if keyListContainsFO natOpWfNames c && natLitSupportedIdx final limit then
        match whnfFast fuel final limit depth a with
        | .error _ => .error ()
        | .ok wa =>
          match rawNatLit?FO wa with
          | some _ =>
            match whnfFast fuel final limit depth b with
            | .error _ => .error ()
            | .ok wb =>
              match rawNatLit?FO wb with
              | some _ => .error ()
              | none => .ok none
          | none => .ok none
      else .ok none

/-- First-order `iotaRec` (at `.verified`, licensed delayed-subst `iotaCertsSpineFast`). -/
def iotaRecFast : Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Option (Expr md))
  | 0, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, e =>
    match iotaRecHeadIdx final limit e with
    | none => .ok none
    | some h =>
      let rawMajor := h.args.getD h.majorIdx (.bvar 0)
      let prepMajor : SilentM md (Expr md) :=
        if recRuleKFO h.rules then
          match majorToCtorFast fuel final limit depth h.rules rawMajor with
          | .error _ => .error ()
          | .ok majorK =>
            match whnfFast fuel final limit depth majorK with
            | .error _ => .error ()
            | .ok major₀ =>
              match classifyLitFO major₀ with
              | .strExpand s =>
                if strLitSupportedIdx final limit then
                  whnfFast fuel final limit depth (strLitToConstructorFO s)
                else .ok major₀
              | .natCtor n => .ok (litToCtorIfNatIdx final limit (.lit (.natVal n)))
              | .keep => .ok major₀
        else
          match whnfFast fuel final limit depth rawMajor with
          | .error _ => .error ()
          | .ok major₀ =>
            let litStep : SilentM md (Expr md) :=
              match classifyLitFO major₀ with
              | .strExpand s =>
                if strLitSupportedIdx final limit then
                  whnfFast fuel final limit depth (strLitToConstructorFO s)
                else .ok major₀
              | .natCtor n => .ok (litToCtorIfNatIdx final limit (.lit (.natVal n)))
              | .keep => .ok major₀
            match litStep with
            | .error _ => .error ()
            | .ok major₁ => majorToCtorFast fuel final limit depth h.rules major₁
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
                    defEqListFast fuel final limit depth
                      (mr.margs.take mr.rule.ctorParams) comps.2
                  else .ok true
                match paramOk with
                | .error _ => .error ()
                | .ok okp =>
                  match okp with
                  | false => .ok none
                  | true =>
                    match iotaCertsSpineFast fuel final limit depth true
                        (exprInstLevelParamsFO h.cv.levelParams h.us h.cv.type) []
                        (h.args.take h.majorIdx ++ [major]) with
                    | .error _ => .error ()
                    | .ok ok1 =>
                      match ok1 with
                      | false => .ok none
                      | true =>
                        match iotaCertsSpineFast fuel final limit depth true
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
                                  defEqListFast fuel final limit depth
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
def majorToCtorFast : Nat → FinalTrie md → Nat → Nat → List (RecRule md) → Expr md →
    SilentM md (Expr md)
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, rules, major =>
    let plan := rescuePlanIdx final limit rules major
    match plan with
    | .none => .ok major
    | .k rl cvj cnP T =>
      match inferIOFast fuel final limit depth major with
      | .error _ => .error ()
      | .ok tm =>
        match whnfFast fuel final limit depth tm with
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
                match iotaCertsSpineFast fuel final limit depth false
                    (exprInstLevelParamsFO cvj.levelParams hd.levels cvj.type) []
                    kArgs with
                | .error _ => .error ()
                | .ok okic =>
                  match okic with
                  | false => .ok major
                  | true =>
                    match inferIOFast fuel final limit depth fab with
                    | .error _ => .error ()
                    | .ok tf =>
                      match defeqFast fuel final limit depth true tmaj tf with
                      | .error _ => .error ()
                      | .ok okde =>
                        match okde with
                        | false => .ok major
                        | true =>
                          match proofIrrelFast fuel final limit depth fab major with
                          | .error _ => .error ()
                          | .ok okpi =>
                            match okpi with
                            | true => .ok fab
                            | false => .ok major
              else .ok major
            else .ok major
    | .eta rl cvj T cvT caps =>
      match inferIOFast fuel final limit depth major with
      | .error _ => .error ()
      | .ok tm =>
        match whnfFast fuel final limit depth tm with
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
                match iotaCertsSpineFast fuel final limit depth false
                    (exprInstLevelParamsFO cvj.levelParams hd.levels cvj.type) [] fabArgs with
                | .error _ => .error ()
                | .ok okic =>
                  match okic with
                  | false => .ok major
                  | true =>
                    match structEtaCertWithFast fuel final limit depth fab major tmaj with
                    | .error _ => .error ()
                    | .ok okse =>
                      match okse with
                      | true => .ok fab
                      | false =>
                        if Nat.beq caps.etaFields 0 then
                          match proofIrrelFast fuel final limit depth fab major with
                          | .error _ => .error ()
                          | .ok okpi =>
                            match okpi with
                            | true => .ok fab
                            | false => .ok major
                        else .ok major
              else .ok major
            else .ok major
    | .andR rl cvj cnP =>
      match inferIOFast fuel final limit depth major with
      | .error _ => .error ()
      | .ok tm =>
        match whnfFast fuel final limit depth tm with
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
                match iotaCertsSpineFast fuel final limit depth false
                    (exprInstLevelParamsFO cvj.levelParams hd.levels cvj.type) [] fabArgs with
                | .error _ => .error ()
                | .ok okic =>
                  match okic with
                  | false => .ok major
                  | true =>
                    match inferIOFast fuel final limit depth fab with
                    | .error _ => .error ()
                    | .ok tf =>
                      match defeqFast fuel final limit depth true tmaj tf with
                      | .error _ => .error ()
                      | .ok okde =>
                        match okde with
                        | false => .ok major
                        | true =>
                          match proofIrrelFast fuel final limit depth fab major with
                          | .error _ => .error ()
                          | .ok okpi =>
                            match okpi with
                            | true => .ok fab
                            | false => .ok major
              else .ok major
            else .ok major

/-- First-order `structEtaCertWith` (at `.verified`, where `ttChecks = false`). -/
def structEtaCertWithFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → Expr md →
    SilentM md Bool
  | 0, _, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, a, b, wtb =>
    match structEtaHeadIdx final limit a wtb with
    | none => .ok false
    | some h =>
      match liftOptSilent (md := md) (Level.isEquivListPure fuel h.us h.us') with
      | .error _ => .error ()
      | .ok okLev =>
        match okLev with
        | false => .ok false
        | true =>
          match iotaCertsSpineFast fuel final limit depth false
              (exprInstLevelParamsFO h.cvT.levelParams h.us' h.cvT.type) [] h.wArgs with
          | .error _ => .error ()
          | .ok okic =>
            match okic with
            | false => .ok false
            | true =>
              let projOk : SilentM md Bool :=
                if towerSlotsAllIdx final limit h.T h.caps.etaFields then .ok true
                else structEtaProjCertsFast fuel final limit depth h.T h.us' h.wArgs b
                  h.cvT.levelParams (List.range h.caps.etaFields)
              match projOk with
              | .error _ => .error ()
              | .ok okp =>
                match okp with
                | false => .ok false
                | true =>
                  match defEqListFast fuel final limit depth
                      (h.aArgs.take h.caps.etaParams) h.wArgs with
                  | .error _ => .error ()
                  | .ok okd =>
                    match okd with
                    | false => .ok false
                    | true =>
                      defEqListFast fuel final limit depth
                        (h.aArgs.drop h.caps.etaParams)
                        (etaProjsIdx final limit h.T h.us' h.wArgs b h.caps.etaFields)

/-- First-order definitional equality core operating on ALREADY-`whnfCoreFast`'d
`a'` and `b'`, using merged single-lookup `unfoldInfoIdx` + deferred `applyUnfoldInfo`. -/
def defeqCoreFast : Nat → FinalTrie md → Nat → Nat → Bool → Expr md → Expr md → SilentM md Bool
  | 0, _, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, pi, a', b' =>
    if exprEqFO a' b' then .ok true
    else
      let k := clampDepthPairFO depth a' b'
      if Nat.blt k depth then
        defeqCoreFast fuel final limit k pi a' b'
      else
      let sameHeadStep : SilentM md Bool :=
        match sameHeadMatchFO a' b' with
        | .constEq us us' as bs =>
          match Level.isEquivListPure fuel us us' with
          | some blv =>
            match blv with
            | true => defEqListFast fuel final limit depth as bs
            | false => .ok false
          | none => .ok false
        | .fvarEq as bs => defEqListFast fuel final limit depth as bs
        | .none => .ok false
      match sameHeadStep with
      | .error _ => .error ()
      | .ok bsh =>
        match bsh with
        | true => .ok true
        | false =>
          let propStep : SilentM md Bool :=
            if pi && !exprQuickPairFO a' b' then
              propIrrelFast fuel final limit depth a' b'
            else .ok false
          match propStep with
          | .error _ => .error ()
          | .ok bpr =>
            match bpr with
            | true => .ok true
            | false =>
              let redL : SilentM md (Option (Expr md)) :=
                if Nat.beq depth 0 && isNatRedCandidate a' then
                  reduceNatFast fuel final limit depth a'
                else .ok none
              match redL with
              | .error _ => .error ()
              | .ok resL =>
                match resL with
                | some a₂ =>
                  match whnfCoreFast fuel final limit depth a₂ with
                  | .error _ => .error ()
                  | .ok a₂' => defeqCoreFast fuel final limit depth true a₂' b'
                | none =>
                  let redR : SilentM md (Option (Expr md)) :=
                    if Nat.beq depth 0 && isNatRedCandidate b' then
                      reduceNatFast fuel final limit depth b'
                    else .ok none
                  match redR with
                  | .error _ => .error ()
                  | .ok resR =>
                    match resR with
                    | some b₂ =>
                      match whnfCoreFast fuel final limit depth b₂ with
                      | .error _ => .error ()
                      | .ok b₂' => defeqCoreFast fuel final limit depth true a' b₂'
                    | none =>
                      match unfoldInfoIdx final limit a' with
                      | some infoA =>
                        match unfoldInfoIdx final limit b' with
                        | some infoB =>
                          if reducibilityHintLtFO infoB.hint infoA.hint then
                            match whnfCoreFast fuel final limit depth (applyUnfoldInfo infoA a') with
                            | .error _ => .error ()
                            | .ok a₂' => defeqCoreFast fuel final limit depth false a₂' b'
                          else if reducibilityHintLtFO infoA.hint infoB.hint then
                            match whnfCoreFast fuel final limit depth (applyUnfoldInfo infoB b') with
                            | .error _ => .error ()
                            | .ok b₂' => defeqCoreFast fuel final limit depth false a' b₂'
                          else
                            defeqFast fuel final limit depth false
                              (applyUnfoldInfo infoA a') (applyUnfoldInfo infoB b')
                        | none =>
                          match whnfCoreFast fuel final limit depth (applyUnfoldInfo infoA a') with
                          | .error _ => .error ()
                          | .ok a₂' => defeqCoreFast fuel final limit depth false a₂' b'
                      | none =>
                        match unfoldInfoIdx final limit b' with
                        | some infoB =>
                          match whnfCoreFast fuel final limit depth (applyUnfoldInfo infoB b') with
                          | .error _ => .error ()
                          | .ok b₂' => defeqCoreFast fuel final limit depth false a' b₂'
                        | none =>
                          defeqStuckFast fuel final limit depth a' b'

/-- Spine-based `whnfCoreFast`: decomposes application spines once via
`collectAppSpineAcc`, batches multi-λ β-reduction via `whnfBetaSpineFast`,
dispatches saturated/over-applied recursors in one `recArityIdx` check, and
returns stuck applications verbatim with zero re-allocation. -/
def whnfCoreFast : Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md)
  | 0, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, e =>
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
        match whnfCoreFast fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        let sp := collectAppSpineAcc f [a]
        match sp.fn with
        | .lam _ _ _ => whnfBetaSpineFast fuel final limit depth sp.fn [] sp.args
        | .const n us =>
          match recArityIdx final limit n us sp.args.length with
          | none => .ok e
          | some need =>
            let recApp :=
              if Nat.beq sp.args.length need then e else Expr.mkAppN sp.fn (sp.args.take need)
            match iotaRecFast fuel final limit depth recApp with
            | .error _ => .error ()
            | .ok opt =>
              match opt with
              | none => .ok e
              | some r =>
                if Nat.beq sp.args.length need then
                  whnfCoreFast fuel final limit depth r
                else
                  whnfCoreFast fuel final limit depth (Expr.mkAppN r (sp.args.drop need))
        | .proj _ _ _ =>
          match whnfCoreFast fuel final limit depth sp.fn with
          | .error _ => .error ()
          | .ok fn' =>
            match classifyProjHeadFO fn' sp.args with
            | .beta lamFn bArgs => whnfBetaSpineFast fuel final limit depth lamFn [] bArgs
            | .constSpine n us cArgs =>
              match recArityIdx final limit n us cArgs.length with
              | none => .ok (Expr.mkAppN fn' sp.args)
              | some need =>
                match iotaRecFast fuel final limit depth
                    (Expr.mkAppN (.const n us) (cArgs.take need)) with
                | .error _ => .error ()
                | .ok opt =>
                  match opt with
                  | none => .ok (Expr.mkAppN fn' sp.args)
                  | some r =>
                    whnfCoreFast fuel final limit depth (Expr.mkAppN r (cArgs.drop need))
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
        match whnfCoreFast fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match whnfFast fuel final limit depth pe with
        | .error _ => .error ()
        | .ok e₀ =>
          let litStep : SilentM md (Expr md) :=
            match exprAsStrLit? e₀ with
            | some s =>
              if strLitSupportedIdx final limit then
                whnfFast fuel final limit depth (strLitToConstructorFO s)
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
                      match iotaCertsSpineFast fuel final limit depth true
                          (exprInstLevelParamsFO cp.cv.levelParams hd.levels cp.cv.type) []
                          sp.args with
                      | .error _ => .error ()
                      | .ok okic =>
                        match okic with
                        | true =>
                          whnfCoreFast fuel final limit depth
                            (sp.args.getD (entry.numParams + i) (.bvar 0))
                        | false => .ok (.proj sn i e₀)
                else .ok (.proj sn i e₀)

/-- First-order io-grade type inference (`inferBodyIO` at `.verified`) with
spine-batched `.app`, telescope-batched `.forallE`/`.lam`, guarded `SubstFast`,
and closed-subterm `depth := 0` rebasing. -/
def inferIOFast : Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md)
  | 0, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, e =>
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
        match inferIOFast fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match inferIOFast fuel final limit depth ty with
        | .error _ => .error ()
        | .ok sty =>
          match whnfFast fuel final limit depth sty with
          | .error _ => .error ()
          | .ok wty =>
            match exprAsSort? wty with
            | none => .error ()
            | some u =>
              match inferIOForallTeleFast fuel final limit (depth + 1) body [.fvar depth ty] with
              | .error _ => .error ()
              | .ok v =>
                if pwEqFO (Level.zeronessOf v) mb.pw then .ok (.sort (.imax u v))
                else .error ()
    | .lam ty body mb =>
      let me := exprMetaFO e
      let k := clampDepthWithFO depth me.fvarBound e
      if Nat.blt k depth then
        match inferIOFast fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else if Nat.beq me.bvarBound 0 && Nat.ble me.fvarBound depth then
        inferIOLamTeleFast fuel final limit depth 0 e []
      else
        match inferIOFast fuel final limit (depth + 1) (instantiate1FO body (.fvar depth ty) 0) with
        | .error _ => .error ()
        | .ok bt =>
          match body.lamPw with
          | some pwI =>
            if pwEqFO mb.pw pwI then .ok (.forallE ty (abstract1FO bt depth 0) mb)
            else .error ()
          | none =>
            match inferIOFast fuel final limit (depth + 1) bt with
            | .error _ => .error ()
            | .ok btt =>
              match whnfFast fuel final limit (depth + 1) btt with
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
        match inferIOFast fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        let sp := collectAppSpineAcc f [a]
        match inferIOFast fuel final limit depth sp.fn with
        | .error _ => .error ()
        | .ok tf => inferIOAppSpineFast fuel final limit depth tf [] sp.args
    | .proj sn i pe =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferIOFast fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match inferIOFast fuel final limit depth pe with
        | .error _ => .error ()
        | .ok tpe =>
          match whnfFast fuel final limit depth tpe with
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
def structUnitCertFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, a, b =>
    match inferIOFast fuel final limit depth a with
    | .error _ => .error ()
    | .ok ta =>
      match whnfFast fuel final limit depth ta with
      | .error _ => .error ()
      | .ok wta =>
        match structUnitHeadIdx final limit wta with
        | none => .ok false
        | some h =>
          match inferIOFast fuel final limit depth b with
          | .error _ => .error ()
          | .ok tb =>
            match whnfFast fuel final limit depth tb with
            | .error _ => .error ()
            | .ok wtb =>
              match defeqFast fuel final limit depth true wta wtb with
              | .error _ => .error ()
              | .ok okd =>
                match okd with
                | false => .ok false
                | true =>
                  iotaCertsSpineFast fuel final limit depth false
                    (exprInstLevelParamsFO h.cvT.levelParams h.us' h.cvT.type) [] h.wArgs

/-- First-order `proofIrrel` (unit-like + `Prop`). -/
def proofIrrelFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, a, b =>
    match inferIOFast fuel final limit depth a with
    | .error _ => .error ()
    | .ok ta =>
      match whnfFast fuel final limit depth ta with
      | .error _ => .error ()
      | .ok wta =>
        if isUnitLikeTyIdx final limit wta then
          match inferIOFast fuel final limit depth b with
          | .error _ => .error ()
          | .ok tb =>
            match whnfFast fuel final limit depth tb with
            | .error _ => .error ()
            | .ok wtb => .ok (isUnitLikeTyIdx final limit wtb)
        else
          match inferIOFast fuel final limit depth ta with
          | .error _ => .error ()
          | .ok tta =>
            match whnfFast fuel final limit depth tta with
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
                    match inferIOFast fuel final limit depth b with
                    | .error _ => .error ()
                    | .ok tb =>
                      match inferIOFast fuel final limit depth tb with
                      | .error _ => .error ()
                      | .ok ttb =>
                        match whnfFast fuel final limit depth ttb with
                        | .error _ => .error ()
                        | .ok wb =>
                          match exprAsSort? wb with
                          | none => .ok false
                          | some vT =>
                            liftOptSilent (md := md) (Level.isEquivPure fuel vT .zero)

/-- First-order hoisted `propIrrel` with `notProofIdx` / `isProofIdx` fast arms. -/
def propIrrelFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, a, b =>
    if notProofIdx final limit a || notProofIdx final limit b then
      .ok false
    else if isProofIdx final limit a && isProofIdx final limit b then
      .ok true
    else
      match inferIOFast fuel final limit depth a with
      | .error _ => .error ()
      | .ok ta =>
        match inferIOFast fuel final limit depth ta with
        | .error _ => .error ()
        | .ok tta =>
          match whnfFast fuel final limit depth tta with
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
                  match inferIOFast fuel final limit depth b with
                  | .error _ => .error ()
                  | .ok tb =>
                    match inferIOFast fuel final limit depth tb with
                    | .error _ => .error ()
                    | .ok ttb =>
                      match whnfFast fuel final limit depth ttb with
                      | .error _ => .error ()
                      | .ok wb =>
                        match exprAsSort? wb with
                        | none => .ok false
                        | some vT =>
                          liftOptSilent (md := md) (Level.isEquivPure fuel vT .zero)

/-- First-order `stuckIrrel` (structEta both ways, structUnit, proofIrrel). -/
def stuckIrrelFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, a, b =>
    let tryEtaL : SilentM md Bool :=
      if etaCtorShapeIdx final limit a then
        match inferIOFast fuel final limit depth b with
        | .error _ => .error ()
        | .ok tb =>
          match whnfFast fuel final limit depth tb with
          | .error _ => .error ()
          | .ok wtb => structEtaCertWithFast fuel final limit depth a b wtb
      else .ok false
    match tryEtaL with
    | .error _ => .error ()
    | .ok okL =>
      match okL with
      | true => .ok true
      | false =>
        let tryEtaR : SilentM md Bool :=
          if etaCtorShapeIdx final limit b then
            match inferIOFast fuel final limit depth a with
            | .error _ => .error ()
            | .ok ta =>
              match whnfFast fuel final limit depth ta with
              | .error _ => .error ()
              | .ok wta => structEtaCertWithFast fuel final limit depth b a wta
          else .ok false
        match tryEtaR with
        | .error _ => .error ()
        | .ok okR =>
          match okR with
          | true => .ok true
          | false =>
            match structUnitCertFast fuel final limit depth a b with
            | .error _ => .error ()
            | .ok okU =>
              match okU with
              | true => .ok true
              | false => proofIrrelFast fuel final limit depth a b

/-- First-order structural / stuck definitional equality step via non-mutual
`classifyStuckFO` and telescope-batched `defeqTeleFast`. -/
def defeqStuckFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → SilentM md Bool
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, a', b' =>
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
        | false => stuckIrrelFast fuel final limit depth a' b'
    | .defeqPair x y => defeqFast fuel final limit depth true x y
    | .strLitL st =>
      if strLitSupportedIdx final limit then
        defeqFast fuel final limit depth true (strLitToConstructorFO st) b'
      else stuckIrrelFast fuel final limit depth a' b'
    | .strLitR st =>
      if strLitSupportedIdx final limit then
        defeqFast fuel final limit depth true a' (strLitToConstructorFO st)
      else stuckIrrelFast fuel final limit depth a' b'
    | .binders isForall ty₁ body₁ m₁ ty₂ body₂ m₂ =>
      match defeqFast fuel final limit depth true ty₁ ty₂ with
      | .error _ => .error ()
      | .ok b1 =>
        match b1 with
        | false => .ok false
        | true =>
          match defeqTeleFast fuel final limit (depth + 1) isForall
              body₁ body₂ [.fvar depth ty₂] with
          | .error _ => .error ()
          | .ok b2 =>
            match b2 with
            | false => .ok false
            | true => if pwEqFO m₁.pw m₂.pw then .ok true else .error ()
    | .appApp fn₁ fn₂ as₁ as₂ =>
      match defeqFast fuel final limit depth true fn₁ fn₂ with
      | .error _ => .error ()
      | .ok bfn =>
        match bfn with
        | false => stuckIrrelFast fuel final limit depth a' b'
        | true =>
          match defEqListFast fuel final limit depth as₁ as₂ with
          | .error _ => .error ()
          | .ok bargs =>
            match bargs with
            | true => .ok true
            | false => stuckIrrelFast fuel final limit depth a' b'
    | .projSub e₁ e₂ =>
      match defeqFast fuel final limit depth true e₁ e₂ with
      | .error _ => .error ()
      | .ok be1 =>
        match be1 with
        | true => .ok true
        | false => stuckIrrelFast fuel final limit depth a' b'
    | .etaL ty₁ body₁ m₁ =>
      match etaCertFast fuel final limit depth ty₁ body₁ m₁ b' with
      | .error _ => .error ()
      | .ok be =>
        match be with
        | true => .ok true
        | false => stuckIrrelFast fuel final limit depth a' b'
    | .etaR ty₂ body₂ m₂ =>
      match etaCertFast fuel final limit depth ty₂ body₂ m₂ a' with
      | .error _ => .error ()
      | .ok be =>
        match be with
        | true => .ok true
        | false => stuckIrrelFast fuel final limit depth a' b'
    | .irrel => stuckIrrelFast fuel final limit depth a' b'

/-- First-order `whnf` loop with direct `.constHead` unfolding via
`unfoldConstHeadIdx`, `isNatRedCandidate` filtering, and closed-subterm
`depth := 0` rebasing. -/
def whnfFast : Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md)
  | 0, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, e =>
    match classifyWhnfKind e with
    | .val => .ok e
    | .err => .error ()
    | .constHead =>
      if !Nat.beq depth 0 then
        match whnfFast fuel final limit 0 e with
        | .ok out => if !hasFvarFO out then .ok out else .error ()
        | .error _ => .error ()
      else
        match unfoldConstHeadIdx final limit e with
        | some e₂ => whnfFast fuel final limit 0 e₂
        | none => .ok e
    | .redex =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match whnfFast fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match whnfCoreFast fuel final limit depth e with
        | .error _ => .error ()
        | .ok e₁ =>
          let natStep : SilentM md (Option (Expr md)) :=
            if isNatRedCandidate e₁ then reduceNatFast fuel final limit depth e₁
            else .ok none
          match natStep with
          | .error _ => .error ()
          | .ok res =>
            match res with
            | some e₂ => whnfFast fuel final limit depth e₂
            | none =>
              match unfoldDefinitionIdx final limit e₁ with
              | some e₂ => whnfFast fuel final limit depth e₂
              | none => .ok e₁

/-- Delayed-substitution first-order telescope spine certification (`iotaCerts`):
skips all `instantiate1` work on `.never` slots when `lic = true`. -/
def iotaCertsSpineFast : Nat → FinalTrie md → Nat → Nat → Bool → Expr md →
    List (Expr md) → List (Expr md) → SilentM md Bool
  | 0, _, _, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, lic, tySpine, subsRev, args =>
    match args with
    | [] => .ok true
    | arg :: rest =>
      match exprAsForall? tySpine with
      | none => .ok false
      | some p =>
        if Nat.beq (bvarBoundFO arg) 0 then
          if lic && p.bmeta.pw.isNever then
            iotaCertsSpineFast fuel final limit depth lic p.body (arg :: subsRev) rest
          else
            match inferIOFast fuel final limit depth arg with
            | .error _ => .error ()
            | .ok ta =>
              match defeqFast fuel final limit depth true ta
                  (instantiateListClosedFO p.ty subsRev 0) with
              | .error _ => .error ()
              | .ok ok1 =>
                match ok1 with
                | true =>
                  iotaCertsSpineFast fuel final limit depth lic p.body (arg :: subsRev) rest
                | false => .ok false
        else .ok false

/-- First-order `structEtaProjCerts`. -/
def structEtaProjCertsFast : Nat → FinalTrie md → Nat → Nat → Key md → List Level →
    List (Expr md) → Expr md → List LevelParam → List Nat → SilentM md Bool
  | 0, _, _, _, _, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, T, us', targs, b, lpsT, idxs =>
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
            match iotaCertsSpineFast fuel final limit depth false
                (exprInstLevelParamsFO rp.cv.levelParams us' rp.cv.type) [] (targs ++ [b]) with
            | .error _ => .error ()
            | .ok ok1 =>
              match ok1 with
              | true => structEtaProjCertsFast fuel final limit depth T us' targs b lpsT rest
              | false => .ok false
          else .ok false

/-- First-order `etaCert` (at `.verified`, validating `pwEqFO m₁.pw m₂.pw`). -/
def etaCertFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → BinderMeta →
    Expr md → SilentM md Bool
  | 0, _, _, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, ty₁, body₁, m₁, b =>
    match inferIOFast fuel final limit depth b with
    | .error _ => .error ()
    | .ok tb =>
      match whnfFast fuel final limit depth tb with
      | .error _ => .error ()
      | .ok wtb =>
        match exprAsForall? wtb with
        | none => .ok false
        | some p =>
          match defeqFast fuel final limit depth true p.ty ty₁ with
          | .error _ => .error ()
          | .ok ok1 =>
            match ok1 with
            | false => .ok false
            | true =>
              match defeqFast fuel final limit (depth + 1) true
                  (instantiate1FO body₁ (.fvar depth ty₁) 0) (.app b (.fvar depth ty₁)) with
              | .error _ => .error ()
              | .ok ok2 =>
                match ok2 with
                | false => .ok false
                | true =>
                  if pwEqFO m₁.pw p.bmeta.pw then .ok true else .error ()

/-- First-order pairwise definitional equality on expression lists (`defEqList`). -/
def defEqListFast : Nat → FinalTrie md → Nat → Nat → List (Expr md) → List (Expr md) → SilentM md Bool
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, as, bs =>
    match as with
    | [] =>
      match bs with
      | [] => .ok true
      | _ :: _ => .ok false
    | a :: as' =>
      match bs with
      | [] => .ok false
      | b :: bs' =>
        match defeqFast fuel final limit depth true a b with
        | .error _ => .error ()
        | .ok ok1 =>
          match ok1 with
          | true => defEqListFast fuel final limit depth as' bs'
          | false => .ok false

/-- First-order definitional equality (`defeqBody` at `.verified`) with
closed-subterm `depth := 0` rebasing, delegating to `defeqCoreFast` after
head-normalizing both sides once. -/
def defeqFast : Nat → FinalTrie md → Nat → Nat → Bool → Expr md → Expr md → SilentM md Bool
  | 0, _, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, pi, a, b =>
    if exprEqFO a b then .ok true
    else
      let k := clampDepthPairFO depth a b
      if Nat.blt k depth then
        defeqFast fuel final limit k pi a b
      else if pi && exprIsBoolTrueFO b && Nat.beq depth 0 then
        match whnfFast fuel final limit depth a with
        | .error _ => .error ()
        | .ok w =>
          if exprIsBoolTrueFO w then .ok true
          else defeqCoreFast fuel final limit depth pi w b
      else
        match whnfCoreFast fuel final limit depth a with
        | .error _ => .error ()
        | .ok a' =>
          match whnfCoreFast fuel final limit depth b with
          | .error _ => .error ()
          | .ok b' => defeqCoreFast fuel final limit depth pi a' b'

/-- Batched multi-λ β-reduction over a spine: accumulates closed arguments into
`subsRev` and performs a single `instantiateListClosedFO` once the λ-prefix ends. -/
def whnfBetaSpineFast : Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md)
  | 0, _, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, e, subsRev, args =>
    match args with
    | [] =>
      let e' := instantiateListClosedFO e subsRev 0
      match exprAsLam? e' with
      | some _ => .ok e'
      | none => whnfCoreFast fuel final limit depth e'
    | arg :: rest =>
      match exprAsLam? e with
      | none =>
        whnfCoreFast fuel final limit depth
          (Expr.mkAppN (instantiateListClosedFO e subsRev 0) (arg :: rest))
      | some p =>
        if Nat.beq (bvarBoundFO arg) 0 then
          if p.bmeta.pw.isNever then
            whnfBetaSpineFast fuel final limit depth p.body (arg :: subsRev) rest
          else
            match inferIOFast fuel final limit depth arg with
            | .error _ => .error ()
            | .ok ta =>
              match defeqFast fuel final limit depth true ta
                  (instantiateListClosedFO p.ty subsRev 0) with
              | .error _ => .error ()
              | .ok okd =>
                match okd with
                | true =>
                  whnfBetaSpineFast fuel final limit depth p.body (arg :: subsRev) rest
                | false =>
                  .ok (Expr.mkAppN (instantiateListClosedFO e subsRev 0) (arg :: rest))
        else
          .ok (Expr.mkAppN (instantiateListClosedFO e subsRev 0) (arg :: rest))

/-- Delayed-substitution io-grade application spine inference: skips `.never`
binders with zero intermediate `instantiate1` or argument checks. -/
def inferIOAppSpineFast : Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md)
  | 0, _, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, tySpine, subsRev, args =>
    match args with
    | [] => .ok (instantiateListClosedFO tySpine subsRev 0)
    | arg :: rest =>
      if Nat.beq (bvarBoundFO arg) 0 then
        match exprAsForall? tySpine with
        | some p =>
          if p.bmeta.pw.isNever then
            inferIOAppSpineFast fuel final limit depth p.body (arg :: subsRev) rest
          else
            match inferIOFast fuel final limit depth arg with
            | .error _ => .error ()
            | .ok ta =>
              match defeqFast fuel final limit depth true ta
                  (instantiateListClosedFO p.ty subsRev 0) with
              | .error _ => .error ()
              | .ok okd =>
                match okd with
                | true =>
                  inferIOAppSpineFast fuel final limit depth p.body (arg :: subsRev) rest
                | false => .error ()
        | none =>
          match whnfFast fuel final limit depth (instantiateListClosedFO tySpine subsRev 0) with
          | .error _ => .error ()
          | .ok wf =>
            match exprAsForall? wf with
            | none => .error ()
            | some p =>
              if p.bmeta.pw.isNever then
                inferIOAppSpineFast fuel final limit depth p.body [arg] rest
              else
                match inferIOFast fuel final limit depth arg with
                | .error _ => .error ()
                | .ok ta =>
                  match defeqFast fuel final limit depth true ta p.ty with
                  | .error _ => .error ()
                  | .ok okd =>
                    match okd with
                    | true =>
                      inferIOAppSpineFast fuel final limit depth p.body [arg] rest
                    | false => .error ()
      else .error ()

/-- Telescope-batched io-grade `∀` sort inference (zero intermediate `instantiate1`). -/
def inferIOForallTeleFast : Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    SilentM md Level
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, e, fvsRev =>
    match exprAsForall? e with
    | some p =>
      let ty' := instantiateListClosedFO p.ty fvsRev 0
      match inferIOFast fuel final limit depth ty' with
      | .error _ => .error ()
      | .ok sty =>
        match whnfFast fuel final limit depth sty with
        | .error _ => .error ()
        | .ok wty =>
          match exprAsSort? wty with
          | none => .error ()
          | some u =>
            match inferIOForallTeleFast fuel final limit (depth + 1) p.body
                (.fvar depth ty' :: fvsRev) with
            | .error _ => .error ()
            | .ok v =>
              if pwEqFO (Level.zeronessOf v) p.bmeta.pw then .ok (.imax u v)
              else .error ()
    | none =>
      match inferIOFast fuel final limit depth (instantiateListClosedFO e fvsRev 0) with
      | .error _ => .error ()
      | .ok sb =>
        match whnfFast fuel final limit depth sb with
        | .error _ => .error ()
        | .ok wb =>
          match exprAsSort? wb with
          | none => .error ()
          | some v => .ok v

/-- Telescope-batched io-grade `λ` inference: zero domain `abstract1` calls and
one bulk `abstractRangeFO` on the leaf body type. -/
def inferIOLamTeleFast : Nat → FinalTrie md → Nat → Nat → Nat → Expr md → List (Expr md) →
    SilentM md (Expr md)
  | 0, _, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, baseDepth, k, e, fvsRev =>
    match exprAsLam? e with
    | none => .error ()
    | some p =>
      let curDepth := baseDepth + k
      let ty' := instantiateListClosedFO p.ty fvsRev 0
      let fvsRev' := Expr.fvar curDepth ty' :: fvsRev
      match p.body.lamPw with
      | some pwI =>
        if pwEqFO p.bmeta.pw pwI then
          match inferIOLamTeleFast fuel final limit baseDepth (k + 1) p.body fvsRev' with
          | .error _ => .error ()
          | .ok resBody => .ok (.forallE p.ty resBody p.bmeta)
        else .error ()
      | none =>
        match inferIOFast fuel final limit (curDepth + 1)
            (instantiateListClosedFO p.body fvsRev' 0) with
        | .error _ => .error ()
        | .ok bt =>
          match inferIOFast fuel final limit (curDepth + 1) bt with
          | .error _ => .error ()
          | .ok btt =>
            match whnfFast fuel final limit (curDepth + 1) btt with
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
def defeqTeleFast : Nat → FinalTrie md → Nat → Nat → Bool → Expr md → Expr md →
    List (Expr md) → SilentM md Bool
  | 0, _, _, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, isForall, a, b, fvsRev =>
    if exprEqFO a b then .ok true
    else
      match extractBinderPair isForall a b with
    | some bp =>
      let ty₁' := instantiateListClosedFO bp.ty₁ fvsRev 0
      let ty₂' := instantiateListClosedFO bp.ty₂ fvsRev 0
      match defeqFast fuel final limit depth true ty₁' ty₂' with
      | .error _ => .error ()
      | .ok b1 =>
        match b1 with
        | false => .ok false
        | true =>
          match defeqTeleFast fuel final limit (depth + 1) isForall
              bp.body₁ bp.body₂ (.fvar depth ty₂' :: fvsRev) with
          | .error _ => .error ()
          | .ok b2 =>
            match b2 with
            | false => .ok false
            | true => if pwEqFO bp.m₁.pw bp.m₂.pw then .ok true else .error ()
    | none =>
      defeqFast fuel final limit depth true
        (instantiateListClosedFO a fvsRev 0)
        (instantiateListClosedFO b fvsRev 0)

end

/-- `.pass` wrapper preserving `iotaCertsFast` signature over `iotaCertsSpineFast`. -/
def iotaCertsFast (fuel : Nat) (final : FinalTrie md) (limit depth : Nat) (lic : Bool)
    (tySpine : Expr md) (args : List (Expr md)) : SilentM md Bool :=
  iotaCertsSpineFast fuel final limit depth lic tySpine [] args

/-- First-order left-lambda η / stuck-irrelevance helper (kept outside
`reduceNatFast._mutual`). -/
def defeqEtaLFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → BinderMeta →
    Expr md → SilentM md Bool
  | 0, _, _, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, ty₁, body₁, m₁, b =>
    match etaCertFast fuel final limit depth ty₁ body₁ m₁ b with
    | .error _ => .error ()
    | .ok be =>
      match be with
      | true => .ok true
      | false => stuckIrrelFast fuel final limit depth (.lam ty₁ body₁ m₁) b

/-- First-order right-lambda η / stuck-irrelevance helper (kept outside
`reduceNatFast._mutual`). -/
def defeqEtaRFast : Nat → FinalTrie md → Nat → Nat → Expr md → Expr md → Expr md →
    BinderMeta → SilentM md Bool
  | 0, _, _, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, a, ty₂, body₂, m₂ =>
    match etaCertFast fuel final limit depth ty₂ body₂ m₂ a with
    | .error _ => .error ()
    | .ok be =>
      match be with
      | true => .ok true
      | false => stuckIrrelFast fuel final limit depth a (.lam ty₂ body₂ m₂)

set_option maxHeartbeats 3200000 in
mutual

/-- First-order full-grade type inference (`inferBody` at `.verified`) with
spine-batched `.app`, telescope-batched `.forallE`/`.lam`, guarded `SubstFast`,
and closed-subterm `depth := 0` rebasing. Lives in its own compact 4-function
`mutual` block outside `reduceNatFast._mutual`. -/
def inferFast : Nat → FinalTrie md → Nat → Nat → Expr md → SilentM md (Expr md)
  | 0, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, e =>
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
        match inferFast fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match inferFast fuel final limit depth ty with
        | .error _ => .error ()
        | .ok sty =>
          match whnfFast fuel final limit depth sty with
          | .error _ => .error ()
          | .ok wty =>
            match exprAsSort? wty with
            | none => .error ()
            | some u =>
              match inferForallTeleFast fuel final limit (depth + 1) body [.fvar depth ty] with
              | .error _ => .error ()
              | .ok v =>
                if pwEqFO (Level.zeronessOf v) mb.pw then .ok (.sort (.imax u v))
                else .error ()
    | .lam ty body mb =>
      let me := exprMetaFO e
      let k := clampDepthWithFO depth me.fvarBound e
      if Nat.blt k depth then
        match inferFast fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else if Nat.beq me.bvarBound 0 && Nat.ble me.fvarBound depth then
        inferLamTeleFast fuel final limit depth 0 e []
      else
        match inferFast fuel final limit depth ty with
        | .error _ => .error ()
        | .ok sty =>
          match whnfFast fuel final limit depth sty with
          | .error _ => .error ()
          | .ok wty =>
            match exprAsSort? wty with
            | none => .error ()
            | some _ =>
              match inferFast fuel final limit (depth + 1) (instantiate1FO body (.fvar depth ty) 0) with
              | .error _ => .error ()
              | .ok bt =>
                match body.lamPw with
                | some pwI =>
                  if pwEqFO mb.pw pwI then .ok (.forallE ty (abstract1FO bt depth 0) mb)
                  else .error ()
                | none =>
                  match inferIOFast fuel final limit (depth + 1) bt with
                  | .error _ => .error ()
                  | .ok btt =>
                    match whnfFast fuel final limit (depth + 1) btt with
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
        match inferFast fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        let sp := collectAppSpineAcc f [a]
        match inferFast fuel final limit depth sp.fn with
        | .error _ => .error ()
        | .ok tf => inferAppSpineFast fuel final limit depth tf [] sp.args
    | .proj sn i pe =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match inferFast fuel final limit k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match inferFast fuel final limit depth pe with
        | .error _ => .error ()
        | .ok tpe =>
          match whnfFast fuel final limit depth tpe with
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
def inferAppSpineFast : Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    List (Expr md) → SilentM md (Expr md)
  | 0, _, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, tySpine, subsRev, args =>
    match args with
    | [] => .ok (instantiateListClosedFO tySpine subsRev 0)
    | arg :: rest =>
      if Nat.beq (bvarBoundFO arg) 0 then
        match exprAsForall? tySpine with
        | some p =>
          match inferFast fuel final limit depth arg with
          | .error _ => .error ()
          | .ok ta =>
            match defeqFast fuel final limit depth true ta
                (instantiateListClosedFO p.ty subsRev 0) with
            | .error _ => .error ()
            | .ok okd =>
              match okd with
              | true => inferAppSpineFast fuel final limit depth p.body (arg :: subsRev) rest
              | false => .error ()
        | none =>
          match whnfFast fuel final limit depth (instantiateListClosedFO tySpine subsRev 0) with
          | .error _ => .error ()
          | .ok wf =>
            match exprAsForall? wf with
            | none => .error ()
            | some p =>
              match inferFast fuel final limit depth arg with
              | .error _ => .error ()
              | .ok ta =>
                match defeqFast fuel final limit depth true ta p.ty with
                | .error _ => .error ()
                | .ok okd =>
                  match okd with
                  | true => inferAppSpineFast fuel final limit depth p.body [arg] rest
                  | false => .error ()
      else .error ()

/-- Telescope-batched full-grade `∀` sort inference. -/
def inferForallTeleFast : Nat → FinalTrie md → Nat → Nat → Expr md → List (Expr md) →
    SilentM md Level
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, depth, e, fvsRev =>
    match exprAsForall? e with
    | some p =>
      let ty' := instantiateListClosedFO p.ty fvsRev 0
      match inferFast fuel final limit depth ty' with
      | .error _ => .error ()
      | .ok sty =>
        match whnfFast fuel final limit depth sty with
        | .error _ => .error ()
        | .ok wty =>
          match exprAsSort? wty with
          | none => .error ()
          | some u =>
            match inferForallTeleFast fuel final limit (depth + 1) p.body
                (.fvar depth ty' :: fvsRev) with
            | .error _ => .error ()
            | .ok v =>
              if pwEqFO (Level.zeronessOf v) p.bmeta.pw then .ok (.imax u v)
              else .error ()
    | none =>
      match inferFast fuel final limit depth (instantiateListClosedFO e fvsRev 0) with
      | .error _ => .error ()
      | .ok sb =>
        match whnfFast fuel final limit depth sb with
        | .error _ => .error ()
        | .ok wb =>
          match exprAsSort? wb with
          | none => .error ()
          | some v => .ok v

/-- Telescope-batched full-grade `λ` inference: validates every domain sort,
performs zero domain `abstract1` calls, and runs one bulk `abstractRangeFO` on
the leaf body type. -/
def inferLamTeleFast : Nat → FinalTrie md → Nat → Nat → Nat → Expr md → List (Expr md) →
    SilentM md (Expr md)
  | 0, _, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, baseDepth, k, e, fvsRev =>
    match exprAsLam? e with
    | none => .error ()
    | some p =>
      let curDepth := baseDepth + k
      let ty' := instantiateListClosedFO p.ty fvsRev 0
      match inferFast fuel final limit curDepth ty' with
      | .error _ => .error ()
      | .ok sty =>
        match whnfFast fuel final limit curDepth sty with
        | .error _ => .error ()
        | .ok wty =>
          match exprAsSort? wty with
          | none => .error ()
          | some _ =>
            let fvsRev' := Expr.fvar curDepth ty' :: fvsRev
            match p.body.lamPw with
            | some pwI =>
              if pwEqFO p.bmeta.pw pwI then
                match inferLamTeleFast fuel final limit baseDepth (k + 1) p.body fvsRev' with
                | .error _ => .error ()
                | .ok resBody => .ok (.forallE p.ty resBody p.bmeta)
              else .error ()
            | none =>
              match inferFast fuel final limit (curDepth + 1)
                  (instantiateListClosedFO p.body fvsRev' 0) with
              | .error _ => .error ()
              | .ok bt =>
                match inferIOFast fuel final limit (curDepth + 1) bt with
                | .error _ => .error ()
                | .ok btt =>
                  match whnfFast fuel final limit (curDepth + 1) btt with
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
def annotateFast : Nat → FinalTrie md → Nat → Bool → Nat → Expr md → SilentM md (Expr md)
  | 0, _, _, _, _, _ => .error ()
  | fuel + 1, final, limit, preAnnotated, depth, e =>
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
          match annotateFast fuel final limit preAnnotated k e with
          | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
          | .error _ => .error ()
        else
          match annotateFast fuel final limit preAnnotated depth f with
          | .error _ => .error ()
          | .ok f' =>
            match annotateFast fuel final limit preAnnotated depth a with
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
          match annotateFast fuel final limit preAnnotated k e with
          | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
          | .error _ => .error ()
        else
          match annotateFast fuel final limit preAnnotated depth ty with
          | .error _ => .error ()
          | .ok ty' =>
            match annotateFast fuel final limit preAnnotated (depth + 1)
                (instantiate1FO body (.fvar depth ty') 0) with
            | .error _ => .error ()
            | .ok body' =>
              let pwM : SilentM md PropWhen :=
                if preAnnotated || pwWritten mb.pw then .ok mb.pw
                else
                  match typeSortPWIdx final limit body' with
                  | some pw => .ok pw
                  | none =>
                    match inferIOFast fuel final limit (depth + 1) body' with
                    | .error _ => .error ()
                    | .ok sb =>
                      match whnfFast fuel final limit (depth + 1) sb with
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
          match annotateFast fuel final limit preAnnotated k e with
          | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
          | .error _ => .error ()
        else
          match annotateFast fuel final limit preAnnotated depth ty with
          | .error _ => .error ()
          | .ok ty' =>
            match annotateFast fuel final limit preAnnotated (depth + 1)
                (instantiate1FO body (.fvar depth ty') 0) with
            | .error _ => .error ()
            | .ok body' =>
              let pwM : SilentM md PropWhen :=
                if preAnnotated || pwWritten mb.pw then .ok mb.pw
                else
                  match proofPWIdx final limit body' with
                  | some pw => .ok pw
                  | none =>
                    match inferIOFast fuel final limit (depth + 1) body' with
                    | .error _ => .error ()
                    | .ok bt =>
                      match inferIOFast fuel final limit (depth + 1) bt with
                      | .error _ => .error ()
                      | .ok btt =>
                        match whnfFast fuel final limit (depth + 1) btt with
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
        match annotateFast fuel final limit preAnnotated k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match annotateFast fuel final limit preAnnotated depth ty with
        | .error _ => .error ()
        | .ok ty' =>
          match inferFast fuel final limit depth ty' with
          | .error _ => .error ()
          | .ok sty =>
            match whnfFast fuel final limit depth sty with
            | .error _ => .error ()
            | .ok w =>
              match exprAsSort? w with
              | none => .error ()
              | some _ =>
                match annotateFast fuel final limit preAnnotated depth v with
                | .error _ => .error ()
                | .ok v' =>
                  match inferFast fuel final limit depth v' with
                  | .error _ => .error ()
                  | .ok tv =>
                    match defeqFast fuel final limit depth true tv ty' with
                    | .error _ => .error ()
                    | .ok bde =>
                      match bde with
                      | true =>
                        annotateFast fuel final limit preAnnotated depth (instantiate1FO b v 0)
                      | false => .error ()
    | .proj sn i pe =>
      let k := clampDepthFO depth e
      if Nat.blt k depth then
        match annotateFast fuel final limit preAnnotated k e with
        | .ok out => if fvarBoundDeepLeFO k out then .ok out else .error ()
        | .error _ => .error ()
      else
        match annotateFast fuel final limit preAnnotated depth pe with
        | .error _ => .error ()
        | .ok pe' =>
          match inferIOFast fuel final limit depth pe' with
          | .error _ => .error ()
          | .ok tpe =>
            match whnfFast fuel final limit depth tpe with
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
def ensureSortFast (fuel : Nat) (final : FinalTrie md) (limit depth : Nat)
    (e : Expr md) : SilentM md Level :=
  match whnfFast fuel final limit depth e with
  | .error _ => .error ()
  | .ok w =>
    match exprAsSort? w with
    | some u => .ok u
    | none => .error ()

/-- `.pass` wrapper: top-level definitional equality (`pi := true`). -/
def isDefEqFast (fuel : Nat) (final : FinalTrie md) (limit depth : Nat)
    (a b : Expr md) : SilentM md Bool :=
  defeqFast fuel final limit depth true a b

end Ix.Kernel
