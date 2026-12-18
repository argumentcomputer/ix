module

public import IxCK.Kernel.Checker.NativeFast
public import IxCK.Kernel.Inductives.BlockTail

@[expose] public section

/-!
# First-order concrete `SilentM` uniform inductive installer (`blockParts?FO` & `checkBlockFast`)

Provides a 100% first-order, closure-free, `HashMap`-free, `Array`-free `SilentM md`
twin of the uniform checked inductive installer (`BlockParts.blockParts?` and
`BlockTail.checkBlock` — covering `Positivity`, `BlockParts`, `BlockRec`,
`ClassRead`, `NestedAux`, `RecCheck`, `GenRec`, `StreamRecs`, `BlockInstall`,
`BlockTail`):

* ZERO `[Monad m]` / `[MonadExcept]` / `CheckerOps` / `ShadowOps` / `FEnv`;
* ZERO `Std.HashMap` / `Array` (plain `List` throughout; `*Memo` walks replaced by
  pure first-order structural walks equal to their pure specifications);
* ZERO `List.map` / `List.all` / `List.any` / `List.filter` / `List.filterMap` /
  `List.foldl` / `List.mapM` / `List.find?` / `List.findIdx?` / `List.findSome?` /
  `Option.bind` / `Option.map` / `DecidableEq` / `BEq` / `List.beq` / `List.contains` /
  multi-scrutinee tuple matches / wildcard join points;
* Uses `CoreFinal` (`whnfFinal`, `inferFinal`, `isDefEqFinal`, `ensureSortFinal`,
  `annotateFinal`) at `fastCheckFuel` with `mkFinalEnvAt0With natOps trie`,
  `Level.leqPure fastCheckFuel` for `ops.leqLevel`, `indexedFind? trie 0` for
  environment lookup, and `constsResolveIdx trie 0` for constant resolution;
* ZERO `@[csimp]`, ZERO `partial` / `unsafe` / `extern` / `opaque`.

Exact functional equivalence with `blockParts?` and
`checkBlock (fastOpsSilentNat natOps fastCheckFuel false)` is proved in
`IxCK/Kernel/Verify/UniformFast.lean`.
-/

namespace Ix.Kernel

/-! ## Section 1: Pure first-order `Level`, `Expr`, and `List` utilities -/

mutual

/-- First-order `Level.byCases` (zero `Option.bind`, zero `HashMap`, zero `DecidableEq`). -/
def levelLeqByCasesFO (fuel : Nat) (p : LevelParam) (l r : Level) (diff : Int) : Option Bool :=
  let l0 := levelSimplifyFO (levelSubstFO [p] [.zero] l)
  let r0 := levelSimplifyFO (levelSubstFO [p] [.zero] r)
  match levelLeqCoreFO fuel l0 r0 diff with
  | none => none
  | some b =>
    if b then
      let ls := levelSimplifyFO (levelSubstFO [p] [.succ (.param p)] l)
      let rs := levelSimplifyFO (levelSubstFO [p] [.succ (.param p)] r)
      levelLeqCoreFO fuel ls rs diff
    else some false
termination_by (fuel, 1)

/-- First-order `Level.imaxRules` when `l` is not an active `imax` and `r = .imax x y`. -/
def levelLeqRightImaxFO (fuel : Nat) (l x y : Level) (diff : Int) : Option Bool :=
  match y with
  | .param p => levelLeqByCasesFO fuel p l (.imax x (.param p)) diff
  | .imax j k => levelLeqCoreFO fuel l (.max (.imax x k) (.imax j k)) diff
  | .max j k => levelLeqCoreFO fuel l (levelSimplifyFO (.max (.imax x j) (.imax x k))) diff
  | .zero => none
  | .succ _ => none
termination_by (fuel, 2)

/-- First-order `Level.imaxRules` when `l = .imax a b` and `r` is not an `imax`. -/
def levelLeqLeftImaxFO (fuel : Nat) (a b r : Level) (diff : Int) : Option Bool :=
  match b with
  | .param p => levelLeqByCasesFO fuel p (.imax a (.param p)) r diff
  | .imax x y => levelLeqCoreFO fuel (.max (.imax a y) (.imax x y)) r diff
  | .max x y => levelLeqCoreFO fuel (levelSimplifyFO (.max (.imax a x) (.imax a y))) r diff
  | .zero => none
  | .succ _ => none
termination_by (fuel, 2)

/-- First-order `Level.imaxRules` for `(.imax a b, .imax x y)`. -/
def levelLeqImaxPairFO (fuel : Nat) (a b x y : Level) (diff : Int) : Option Bool :=
  match b with
  | .param p => levelLeqByCasesFO fuel p (.imax a (.param p)) (.imax x y) diff
  | .imax x₁ y₁ =>
    match y with
    | .param p => levelLeqByCasesFO fuel p (.imax a (.imax x₁ y₁)) (.imax x (.param p)) diff
    | .zero => levelLeqCoreFO fuel (.max (.imax a y₁) (.imax x₁ y₁)) (.imax x y) diff
    | .succ _ => levelLeqCoreFO fuel (.max (.imax a y₁) (.imax x₁ y₁)) (.imax x y) diff
    | .max _ _ => levelLeqCoreFO fuel (.max (.imax a y₁) (.imax x₁ y₁)) (.imax x y) diff
    | .imax _ _ => levelLeqCoreFO fuel (.max (.imax a y₁) (.imax x₁ y₁)) (.imax x y) diff
  | .max x₁ y₁ =>
    match y with
    | .param p => levelLeqByCasesFO fuel p (.imax a (.max x₁ y₁)) (.imax x (.param p)) diff
    | .zero =>
      levelLeqCoreFO fuel (levelSimplifyFO (.max (.imax a x₁) (.imax a y₁))) (.imax x y) diff
    | .succ _ =>
      levelLeqCoreFO fuel (levelSimplifyFO (.max (.imax a x₁) (.imax a y₁))) (.imax x y) diff
    | .max _ _ =>
      levelLeqCoreFO fuel (levelSimplifyFO (.max (.imax a x₁) (.imax a y₁))) (.imax x y) diff
    | .imax _ _ =>
      levelLeqCoreFO fuel (levelSimplifyFO (.max (.imax a x₁) (.imax a y₁))) (.imax x y) diff
  | .zero => levelLeqRightImaxFO fuel (.imax a .zero) x y diff
  | .succ s => levelLeqRightImaxFO fuel (.imax a (.succ s)) x y diff
termination_by (fuel, 3)

/-- Exact first-order twin of `Level.leqCore` (nested single-scrutinee `match`,
zero `HashMap`, zero `DecidableEq`, zero `Option.bind`). -/
def levelLeqCoreFO (fuel : Nat) (l r : Level) (diff : Int) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if levelIsZeroLitFO l && decide (diff ≥ 0) then some true
    else if levelIsZeroLitFO r && decide (diff < 0) then some false
    else
      match l with
      | .zero =>
        match r with
        | .param _ => some (decide (diff ≥ 0))
        | .succ s => levelLeqCoreFO fuel .zero s (diff + 1)
        | .max x y =>
          match levelLeqCoreFO fuel .zero x diff with
          | none => none
          | some bx => if bx then some true else levelLeqCoreFO fuel .zero y diff
        | .imax x y => levelLeqRightImaxFO fuel .zero x y diff
        | .zero => none
      | .succ s => levelLeqCoreFO fuel s r (diff - 1)
      | .param a =>
        match r with
        | .param x => some (Nat.beq a x && decide (diff ≥ 0))
        | .zero => some false
        | .succ s => levelLeqCoreFO fuel (.param a) s (diff + 1)
        | .max x y =>
          match levelLeqCoreFO fuel (.param a) x diff with
          | none => none
          | some bx =>
            if bx then some true
            else
              match levelLeqCoreFO fuel (.param a) y diff with
              | none => none
              | some by_ =>
                if by_ then some true
                else some (if Level.Geran.withinBudget (.param a) (.max x y)
                           then Level.geranLeqFO (.param a) (.max x y) diff else false)
        | .imax x y => levelLeqRightImaxFO fuel (.param a) x y diff
      | .max a b =>
        match r with
        | .succ s => levelLeqCoreFO fuel (.max a b) s (diff + 1)
        | .zero =>
          match levelLeqCoreFO fuel a .zero diff with
          | none => none
          | some ba => if ba then levelLeqCoreFO fuel b .zero diff else some false
        | .param _ =>
          match levelLeqCoreFO fuel a r diff with
          | none => none
          | some ba => if ba then levelLeqCoreFO fuel b r diff else some false
        | .max _ _ =>
          match levelLeqCoreFO fuel a r diff with
          | none => none
          | some ba => if ba then levelLeqCoreFO fuel b r diff else some false
        | .imax _ _ =>
          match levelLeqCoreFO fuel a r diff with
          | none => none
          | some ba => if ba then levelLeqCoreFO fuel b r diff else some false
      | .imax a b =>
        match r with
        | .succ s => levelLeqCoreFO fuel (.imax a b) s (diff + 1)
        | .imax x y =>
          if levelEqFO a x && levelEqFO b y && decide (diff ≥ 0) then some true
          else levelLeqImaxPairFO fuel a b x y diff
        | .zero => levelLeqLeftImaxFO fuel a b .zero diff
        | .param p => levelLeqLeftImaxFO fuel a b (.param p) diff
        | .max x y => levelLeqLeftImaxFO fuel a b (.max x y) diff
termination_by (fuel, 0)

end

/-- Exact first-order twin of `Level.isEquiv` (zero `HashMap`, zero `Option.bind`). -/
def levelIsEquivFO (l r : Level) : Option Bool :=
  if levelEqFO l r then some true
  else
    let sl := levelSimplifyFO l
    let sr := levelSimplifyFO r
    if levelEqFO sl sr then some true
    else
      match levelLeqCoreFO Level.defaultFuel sl sr 0 with
      | some true => levelLeqCoreFO Level.defaultFuel sr sl 0
      | some false => some false
      | none => none

/-- First-order `Level.isEquiv l r == some true`. -/
@[inline] def levelIsEquivTrueFO (l r : Level) : Bool :=
  match levelIsEquivFO l r with
  | some b => b
  | none => false

/-- First-order `Expr.fvarRange` (exact twin of `Expr.fvarB`, not descending into
`.fvar` type annotations, zero `HashMap`, zero `Max` typeclass). -/
def fvarRangeFO : Expr md → Nat
  | .bvar _ => 0
  | .fvar idx _ => idx + 1
  | .sort _ => 0
  | .const _ _ => 0
  | .lit _ => 0
  | .app f a => natMaxFO (fvarRangeFO f) (fvarRangeFO a)
  | .lam ty body _ => natMaxFO (fvarRangeFO ty) (fvarRangeFO body)
  | .forallE ty body _ => natMaxFO (fvarRangeFO ty) (fvarRangeFO body)
  | .letE ty val body _ =>
    natMaxFO (natMaxFO (fvarRangeFO ty) (fvarRangeFO val)) (fvarRangeFO body)
  | .proj _ _ sub => fvarRangeFO sub

/-- First-order `Expr.depth` (`fvar` annotations not descended, zero `Std.HashMap`). -/
def exprDepthFO : Expr md → Nat
  | .bvar _ => 1
  | .fvar _ _ => 1
  | .sort _ => 1
  | .const _ _ => 1
  | .lit _ => 1
  | .app f a => natMaxFO (exprDepthFO f) (exprDepthFO a) + 1
  | .lam ty body _ => natMaxFO (exprDepthFO ty) (exprDepthFO body) + 1
  | .forallE ty body _ => natMaxFO (exprDepthFO ty) (exprDepthFO body) + 1
  | .letE ty val body _ =>
    natMaxFO (natMaxFO (exprDepthFO ty) (exprDepthFO val)) (exprDepthFO body) + 1
  | .proj _ _ x => exprDepthFO x + 1

/-- First-order `whnfWalkFuel`. -/
@[inline] def whnfWalkFuelFO (e : Expr md) : Nat :=
  exprDepthFO e + fuelSlack

/-- First-order `Expr.piBinders` (explicit 10-ctor match, zero wildcard join point). -/
def piBindersFO : Expr md → List (Expr md × BinderMeta) × Expr md
  | .forallE ty b m =>
    let r := piBindersFO b
    ((ty, m) :: r.1, r.2)
  | e@(.bvar _) => ([], e)
  | e@(.fvar _ _) => ([], e)
  | e@(.sort _) => ([], e)
  | e@(.const _ _) => ([], e)
  | e@(.app _ _) => ([], e)
  | e@(.lam _ _ _) => ([], e)
  | e@(.letE _ _ _ _) => ([], e)
  | e@(.lit _) => ([], e)
  | e@(.proj _ _ _) => ([], e)

/-- First-order `Expr.piResult` (explicit 10-ctor match, zero wildcard join point). -/
def piResultFO : Expr md → Expr md
  | .forallE _ b _ => piResultFO b
  | e@(.bvar _) => e
  | e@(.fvar _ _) => e
  | e@(.sort _) => e
  | e@(.const _ _) => e
  | e@(.app _ _) => e
  | e@(.lam _ _ _) => e
  | e@(.letE _ _ _ _) => e
  | e@(.lit _) => e
  | e@(.proj _ _ _) => e

/-- First-order `Expr.fvarTypeD` (explicit 10-ctor match, zero wildcard join point). -/
@[inline] def fvarTypeDFO : Expr md → Expr md
  | .fvar _ ty => ty
  | e@(.bvar _) => e
  | e@(.sort _) => e
  | e@(.const _ _) => e
  | e@(.app _ _) => e
  | e@(.lam _ _ _) => e
  | e@(.forallE _ _ _) => e
  | e@(.letE _ _ _ _) => e
  | e@(.lit _) => e
  | e@(.proj _ _ _) => e

/-- First-order `Expr.eraseFvarTypes` (zero `@[csimp]`, zero `Std.HashMap`). -/
def eraseFvarTypesFO : Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar i _ => .fvar i (.sort .zero)
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (eraseFvarTypesFO f) (eraseFvarTypesFO a)
  | .lam ty b m => .lam (eraseFvarTypesFO ty) (eraseFvarTypesFO b) m
  | .forallE ty b m => .forallE (eraseFvarTypesFO ty) (eraseFvarTypesFO b) m
  | .letE ty v b m => .letE (eraseFvarTypesFO ty) (eraseFvarTypesFO v) (eraseFvarTypesFO b) m
  | .lit l => .lit l
  | .proj s i e => .proj s i (eraseFvarTypesFO e)

/-- First-order `Expr.lowerBVars` (zero `@[csimp]`, zero `Std.HashMap`). -/
def lowerBVarsFO (amount : Nat) : Nat → Expr md → Expr md
  | cutoff, .bvar i => if Nat.ble (cutoff + amount) i then .bvar (i - amount) else .bvar i
  | _, .fvar idx ty => .fvar idx ty
  | _, .sort u => .sort u
  | _, .const n us => .const n us
  | cutoff, .app f a => .app (lowerBVarsFO amount cutoff f) (lowerBVarsFO amount cutoff a)
  | cutoff, .lam ty body bm =>
    .lam (lowerBVarsFO amount cutoff ty) (lowerBVarsFO amount (cutoff + 1) body) bm
  | cutoff, .forallE ty body bm =>
    .forallE (lowerBVarsFO amount cutoff ty) (lowerBVarsFO amount (cutoff + 1) body) bm
  | cutoff, .letE ty val body lm =>
    .letE (lowerBVarsFO amount cutoff ty) (lowerBVarsFO amount cutoff val)
      (lowerBVarsFO amount (cutoff + 1) body) lm
  | _, .lit l => .lit l
  | cutoff, .proj s i e => .proj s i (lowerBVarsFO amount cutoff e)

/-- First-order `es.map (Expr.lowerBVars amount cutoff)` using `lowerBVarsFO`. -/
def mapLowerBVarsFO (amount cutoff : Nat) : List (Expr md) → List (Expr md)
  | [] => []
  | e :: rest => lowerBVarsFO amount cutoff e :: mapLowerBVarsFO amount cutoff rest

/-- First-order `closeTelescope` using `abstract1FO`. -/
def closeTelescopeFO : List (Expr md × BinderMeta) → Nat → Expr md → Expr md
  | [], _, body => body
  | (dom, bm) :: bs, i, body =>
    .forallE dom (abstract1FO (closeTelescopeFO bs (i + 1) body) i 0) bm

/-- First-order `closeLams` using `abstract1FO`. -/
def closeLamsFO : List (Expr md × BinderMeta) → Nat → Expr md → Expr md
  | [], _, body => body
  | (dom, bm) :: bs, i, body =>
    .lam dom (abstract1FO (closeLamsFO bs (i + 1) body) i 0) bm

/-- First-order `instPisWith` (single-scrutinee `List` then 10-ctor `Expr`, using `instantiate1FO`). -/
def instPisWithFO : List (Expr md) → Expr md → Option (Expr md)
  | [], e => some e
  | a :: as, e =>
    match e with
    | .forallE _ body _ => instPisWithFO as (instantiate1FO body a 0)
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

/-- First-order `Expr.memberFree` (explicit 10 ctors, uses `keyListContainsFO`). -/
def memberFreeFO (names : List (Key md)) : Expr md → Bool
  | .bvar _ => true
  | .sort _ => true
  | .fvar _ _ => true
  | .lit _ => true
  | .const n _ => !keyListContainsFO names n
  | .app f a => memberFreeFO names f && memberFreeFO names a
  | .lam ty b _ => memberFreeFO names ty && memberFreeFO names b
  | .forallE ty b _ => memberFreeFO names ty && memberFreeFO names b
  | .letE ty v b _ => memberFreeFO names ty && memberFreeFO names v && memberFreeFO names b
  | .proj sn _ e => !keyListContainsFO names sn && memberFreeFO names e

/-- First-order `Expr.mentionsAnyConst` (= `mentionsAnyConstMemo`, zero `HashMap`). -/
def mentionsAnyConstFO (names : List (Key md)) : Expr md → Bool
  | .bvar _ => false
  | .sort _ => false
  | .lit _ => false
  | .const n _ => keyListContainsFO names n
  | .fvar _ ty => mentionsAnyConstFO names ty
  | .app f a => mentionsAnyConstFO names f || mentionsAnyConstFO names a
  | .lam ty b _ => mentionsAnyConstFO names ty || mentionsAnyConstFO names b
  | .forallE ty b _ => mentionsAnyConstFO names ty || mentionsAnyConstFO names b
  | .letE ty v b _ =>
    mentionsAnyConstFO names ty || mentionsAnyConstFO names v || mentionsAnyConstFO names b
  | .proj s _ e => keyListContainsFO names s || mentionsAnyConstFO names e

/-- First-order `Expr.nestOcc` (= `nestOccMemo`, zero `HashMap`). -/
def nestOccFO (names : List (Key md)) (lo hi : Nat) : Expr md → Bool
  | .bvar _ => false
  | .sort _ => false
  | .lit _ => false
  | .const n _ => keyListContainsFO names n
  | .fvar i _ => Nat.ble lo i && Nat.blt i hi
  | .app f a => nestOccFO names lo hi f || nestOccFO names lo hi a
  | .lam t b _ => nestOccFO names lo hi t || nestOccFO names lo hi b
  | .forallE t b _ => nestOccFO names lo hi t || nestOccFO names lo hi b
  | .letE t v b _ =>
    nestOccFO names lo hi t || nestOccFO names lo hi v || nestOccFO names lo hi b
  | .proj s _ e => keyListContainsFO names s || nestOccFO names lo hi e

/-- First-order `Expr.piDomsOcc` (single-scrutinee `Nat` then 10-ctor `Expr`). -/
def piDomsOccFO (names : List (Key md)) (lo hi : Nat) : Nat → Expr md → Bool
  | 0, _ => false
  | n + 1, e =>
    match e with
    | .forallE d b _ => nestOccFO names lo hi d || piDomsOccFO names lo hi n b
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false

/-- First-order `Expr.piDomsMentionAny` (explicit 10-ctor `Expr`). -/
def piDomsMentionAnyFO (names : List (Key md)) : Expr md → Bool
  | .forallE ty b _ => mentionsAnyConstFO names ty || piDomsMentionAnyFO names b
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
  | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- First-order `names.findIdx? (· == target)` starting at `idx`. -/
def keyListFindIdxFO (target : Key md) : Nat → List (Key md) → Option Nat
  | _, [] => none
  | idx, n :: rest => if keyEqFO n target then some idx else keyListFindIdxFO target (idx + 1) rest

/-- First-order `ns.findIdx? (· == target)` starting at `idx`. -/
def natListFindIdxFO (target : Nat) : Nat → List Nat → Option Nat
  | _, [] => none
  | idx, n :: rest => if Nat.beq n target then some idx else natListFindIdxFO target (idx + 1) rest

/-- First-order `Option Nat` equality. -/
def optNatEqFO : Option Nat → Option Nat → Bool
  | none, b =>
    match b with
    | none => true
    | some _ => false
  | some a, b =>
    match b with
    | none => false
    | some x => Nat.beq a x

/-- First-order `List.eraseDups` loop on `List (Key md)`. -/
def keyListEraseDupsLoopFO : List (Key md) → List (Key md) → List (Key md)
  | [], acc => acc.reverse
  | a :: as, acc =>
    if keyListContainsFO acc a then keyListEraseDupsLoopFO as acc
    else keyListEraseDupsLoopFO as (a :: acc)

/-- First-order `List.eraseDups` on `List (Key md)`. -/
@[inline] def keyListEraseDupsFO (xs : List (Key md)) : List (Key md) :=
  keyListEraseDupsLoopFO xs []

/-- First-order `xs.filter (· != C)` on `List (Key md)`. -/
def keyListFilterNeFO (C : Key md) : List (Key md) → List (Key md)
  | [] => []
  | a :: as => if !keyEqFO a C then a :: keyListFilterNeFO C as else keyListFilterNeFO C as

/-- First-order `List.getLast?` on `List (Expr md)`. -/
def exprListGetLast?FO : List (Expr md) → Option (Expr md)
  | [] => none
  | x :: rest =>
    match rest with
    | [] => some x
    | _ :: _ => exprListGetLast?FO rest

/-- First-order `List.getLast?` on `List (Expr md × BinderMeta)`. -/
def binderListGetLast?FO : List (Expr md × BinderMeta) → Option (Expr md × BinderMeta)
  | [] => none
  | x :: rest =>
    match rest with
    | [] => some x
    | _ :: _ => binderListGetLast?FO rest

/-- Unified first-order `Expr.replaceFVars` backed by a `List (Expr md)` table at offset `base`:
replaces `.fvar i ty` (for `base ≤ i`) with `tbl[i - base]?` if present. -/
def replaceFVarsTableFO (base : Nat) (tbl : List (Expr md)) : Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar i ty =>
    if Nat.ble base i then
      match tbl[i - base]? with
      | some r => r
      | none => .fvar i ty
    else .fvar i ty
  | .sort u => .sort u
  | .const n us => .const n us
  | .app a b => .app (replaceFVarsTableFO base tbl a) (replaceFVarsTableFO base tbl b)
  | .lam ty body m =>
    .lam (replaceFVarsTableFO base tbl ty) (replaceFVarsTableFO base tbl body) m
  | .forallE ty body m =>
    .forallE (replaceFVarsTableFO base tbl ty) (replaceFVarsTableFO base tbl body) m
  | .letE ty v body lm =>
    .letE (replaceFVarsTableFO base tbl ty) (replaceFVarsTableFO base tbl v)
      (replaceFVarsTableFO base tbl body) lm
  | .lit l => .lit l
  | .proj s i e => .proj s i (replaceFVarsTableFO base tbl e)

/-- First-order `es.map (replaceFVarsTableFO base tbl)`. -/
def mapReplaceFVarsTableFO (base : Nat) (tbl : List (Expr md)) : List (Expr md) → List (Expr md)
  | [] => []
  | e :: rest => replaceFVarsTableFO base tbl e :: mapReplaceFVarsTableFO base tbl rest

/-- First-order `Expr.phApp?` (single-scrutinee `Nat` then 10-ctor `Expr`). -/
def phApp?FO (b : Nat) : Nat → Expr md → Option (Key md × List Level)
  | 0, e =>
    match e with
    | .const c us => some (c, us)
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
    | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none
  | n + 1, e =>
    match e with
    | .app f a =>
      match a with
      | .fvar j _ => if Nat.beq j (b + n) then phApp?FO b n f else none
      | .bvar _ => none | .sort _ => none | .const _ _ => none | .app _ _ => none
      | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
      | .lit _ => none | .proj _ _ _ => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

/-- First-order `Expr.appHole? (nestCanonSub names us n) 0 n`. -/
def appHoleCanon?FO (names : List (Key md)) (us : List Level) (n : Nat) (e : Expr md) :
    Option (Expr md) :=
  match phApp?FO 0 n e with
  | none => none
  | some (c, v) =>
    if levelListEqFO v us then
      match keyListFindIdxFO c 0 names with
      | some m => some (.fvar (n + m) (.sort .zero))
      | none => none
    else none

/-- First-order `Expr.replaceApps (nestCanonSub names us n) 0 n` (zero `HashMap`, zero closures). -/
def replaceAppsCanonFO (names : List (Key md)) (us : List Level) (n : Nat) : Expr md → Expr md
  | .app a x =>
    match appHoleCanon?FO names us n (.app a x) with
    | some h => h
    | none => .app (replaceAppsCanonFO names us n a) (replaceAppsCanonFO names us n x)
  | .const c us' =>
    match appHoleCanon?FO names us n (.const c us') with
    | some h => h
    | none => .const c us'
  | .lam t body m =>
    .lam (replaceAppsCanonFO names us n t) (replaceAppsCanonFO names us n body) m
  | .forallE t body m =>
    .forallE (replaceAppsCanonFO names us n t) (replaceAppsCanonFO names us n body) m
  | .letE t v body lm =>
    .letE (replaceAppsCanonFO names us n t) (replaceAppsCanonFO names us n v)
      (replaceAppsCanonFO names us n body) lm
  | .proj s i x => .proj s i (replaceAppsCanonFO names us n x)
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i ty
  | .sort u => .sort u
  | .lit l => .lit l

/-! ## Section 2: First-order `BlockParts` (`blockParts?FO`) -/

/-- First-order `blockSplit` (explicit 7-ctor `ConstantInfo` match, zero `Option.bind`). -/
def blockSplitFO :
    List (ConstantInfo md) →
      Option (List (ConstantVal md) × List (ConstantVal md × Nat × Nat) ×
        List (ConstantVal md × Nat × Nat × List (RecRule md)))
  | [] => some ([], [], [])
  | ci :: rest =>
    match ci with
    | .indInfo cv _ =>
      match blockSplitFO rest with
      | none => none
      | some (ts, cs, rs) => some (cv :: ts, cs, rs)
    | .ctorInfo cv nP nF =>
      match blockSplitFO rest with
      | none => none
      | some (ts, cs, rs) => some (ts, (cv, nP, nF) :: cs, rs)
    | .recInfo cv mI rP rules =>
      match blockSplitFO rest with
      | none => none
      | some (ts, cs, rs) => some (ts, cs, (cv, mI, rP, rules) :: rs)
    | .axiomInfo _ => none
    | .defnInfo _ _ _ => none
    | .thmInfo _ _ => none
    | .projInfo _ => none

/-- First-order `recTargetOf`. -/
def recTargetOfFO (names : List (Key md)) (mI : Nat) (ty : Expr md) : Nat :=
  match stripPisFO mI ty with
  | none => names.length
  | some p =>
    match p.2 with
    | .forallE dom _ _ =>
      match dom.getAppFn with
      | .const n _ =>
        match keyListFindIdxFO n 0 names with
        | some idx => idx
        | none => names.length
      | .bvar _ => names.length | .fvar _ _ => names.length | .sort _ => names.length
      | .app _ _ => names.length | .lam _ _ _ => names.length | .forallE _ _ _ => names.length
      | .letE _ _ _ _ => names.length | .lit _ => names.length | .proj _ _ _ => names.length
    | .bvar _ => names.length | .fvar _ _ => names.length | .sort _ => names.length
    | .const _ _ => names.length | .app _ _ => names.length | .lam _ _ _ => names.length
    | .letE _ _ _ _ => names.length | .lit _ => names.length | .proj _ _ _ => names.length

/-- Fallback helper for `blockCounts?FO` (avoids wildcard join point). -/
@[inline] def blockCountsFallbackFO (nPd k nC nR : Nat) (r : Option (Nat × Nat)) :
    Option (Nat × Nat) :=
  match r with
  | none => none
  | some (mI, rP) =>
    if Nat.blt rP (nC + k) || Nat.blt mI rP then none
    else if Nat.beq (rP - (nC + k)) nPd then some (nPd, mI - rP)
    else if Nat.blt k nR && Nat.ble (nPd + nR + nC) rP then some (nPd, mI - rP)
    else none

/-- First-order `blockCounts?` (explicit 10-ctor `Expr` match). -/
def blockCounts?FO (nPd k nC nR : Nat) (cvT : ConstantVal md) (r : Option (Nat × Nat)) :
    Option (Nat × Nat) :=
  match stripPisFO nPd cvT.type with
  | none => none
  | some _ =>
    let pb := piBindersFO cvT.type
    match pb.2 with
    | .sort _ => if Nat.ble nPd pb.1.length then some (nPd, pb.1.length - nPd) else none
    | .bvar _ => blockCountsFallbackFO nPd k nC nR r
    | .fvar _ _ => blockCountsFallbackFO nPd k nC nR r
    | .const _ _ => blockCountsFallbackFO nPd k nC nR r
    | .app _ _ => blockCountsFallbackFO nPd k nC nR r
    | .lam _ _ _ => blockCountsFallbackFO nPd k nC nR r
    | .forallE _ _ _ => blockCountsFallbackFO nPd k nC nR r
    | .letE _ _ _ _ => blockCountsFallbackFO nPd k nC nR r
    | .lit _ => blockCountsFallbackFO nPd k nC nR r
    | .proj _ _ _ => blockCountsFallbackFO nPd k nC nR r

/-- First-order `memberIdxAt?` (explicit 10-ctor `Expr` match). -/
def memberIdxAt?FO (names : List (Key md)) (lvls : List Level) : Expr md → Option Nat
  | .const n us => if levelListEqFO us lvls then keyListFindIdxFO n 0 names else none
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
  | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
  | .lit _ => none | .proj _ _ _ => none

/-- First-order `ctorMember?`. -/
def ctorMember?FO (names : List (Key md)) (lps : List LevelParam) (nP : Nat)
    (c : ConstantVal md × Nat) : Option Nat :=
  match stripPisFO (nP + c.2) c.1.type with
  | some p => memberIdxAt?FO names (levelParamsToLevels lps) p.2.getAppFn
  | none => none

/-- First-order `cs.filter fun c => ctorMember? names lps nP c == some m`. -/
def filterCtorMemberFO (names : List (Key md)) (lps : List LevelParam) (nP m : Nat) :
    List (ConstantVal md × Nat) → List (ConstantVal md × Nat)
  | [] => []
  | c :: rest =>
    if optNatEqFO (ctorMember?FO names lps nP c) (some m) then
      c :: filterCtorMemberFO names lps nP m rest
    else filterCtorMemberFO names lps nP m rest

/-- First-order accumulator for `blockGroups`. -/
def blockGroupsAcc (names : List (Key md)) (lps : List LevelParam) (nP : Nat)
    (cs : List (ConstantVal md × Nat)) :
    Nat → List (List (ConstantVal md × Nat)) → List (List (ConstantVal md × Nat))
  | 0, acc => acc
  | m + 1, acc =>
    blockGroupsAcc names lps nP cs m (filterCtorMemberFO names lps nP m cs :: acc)

/-- First-order `blockGroups`. -/
def blockGroupsFO (names : List (Key md)) (lps : List LevelParam) (nP k : Nat)
    (cs : List (ConstantVal md × Nat)) : List (List (ConstantVal md × Nat)) :=
  if Nat.beq k 1 then [cs]
  else blockGroupsAcc names lps nP cs k []

/-- First-order `(rs.find? fun q => recTargetOf names q.2.1 q.1.type == m).map ...`. -/
def findRecTargetFO (names : List (Key md)) (m : Nat) :
    List (ConstantVal md × Nat × Nat × List (RecRule md)) → Option (Nat × Nat)
  | [] => none
  | q :: rest =>
    if Nat.beq (recTargetOfFO names q.2.1 q.1.type) m then some (q.2.1, q.2.2.1)
    else findRecTargetFO names m rest

/-- First-order `blockMemberCounts?`. -/
def blockMemberCounts?FO (nPd k nC : Nat) (names : List (Key md))
    (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))) :
    Nat → List (ConstantVal md) → Option (List Nat)
  | _, [] => some []
  | m, cvT :: ts =>
    let r := findRecTargetFO names m rs
    match blockCounts?FO nPd k nC rs.length cvT r with
    | none => none
    | some c =>
      match blockMemberCounts?FO nPd k nC names rs (m + 1) ts with
      | none => none
      | some ns => some (c.2 :: ns)

/-- First-order `cvTs.map (·.name)`. -/
def mapCVNamesFO : List (ConstantVal md) → List (Key md)
  | [] => []
  | cv :: rest => cv.name :: mapCVNamesFO rest

/-- First-order `cvTs.all fun c => reservedBasisNames.contains c.name == false`. -/
def allCVNotReservedFO : List (ConstantVal md) → Bool
  | [] => true
  | c :: rest => !keyListContainsFO reservedBasisNames c.name && allCVNotReservedFO rest

/-- First-order `rs.all fun r => reservedBasisNames.contains r.1.name == false`. -/
def allRecNotReservedFO : List (ConstantVal md × Nat × Nat × List (RecRule md)) → Bool
  | [] => true
  | r :: rest => !keyListContainsFO reservedBasisNames r.1.name && allRecNotReservedFO rest

/-- First-order `cvTs.all fun c => c.levelParams == lps`. -/
def allCVLpsEqFO (lps : List LevelParam) : List (ConstantVal md) → Bool
  | [] => true
  | c :: rest => natListEqFO c.levelParams lps && allCVLpsEqFO lps rest

/-- First-order `((cvTs.zip nIdxs).zip groups).map ...`. -/
def zipBlockMembersFO : List (ConstantVal md) → List Nat → List (List (ConstantVal md × Nat)) →
    List (MemberShape md)
  | [], _, _ => []
  | cv :: cvs, nIdxs, groups =>
    match nIdxs with
    | [] => []
    | nIdx :: ns =>
      match groups with
      | [] => []
      | g :: gs => ⟨cv, nIdx, g⟩ :: zipBlockMembersFO cvs ns gs

/-- First-order `rs.map fun r => ⟨r.1, r.2.2.1, r.2.1, recTargetOf names r.2.1 r.1.type, r.2.2.2⟩`. -/
def mapBlockRecsFO (names : List (Key md)) :
    List (ConstantVal md × Nat × Nat × List (RecRule md)) → List (RecShape md)
  | [] => []
  | r :: rest =>
    ⟨r.1, r.2.2.1, r.2.1, recTargetOfFO names r.2.1 r.1.type, r.2.2.2⟩ :: mapBlockRecsFO names rest

/-- First-order `blockShape?` (zero closures, zero `HashMap`, single-scrutinee matches). -/
def blockShape?FO (nPd : Nat) (block : List (ConstantInfo md)) : Option (BlockShape md) :=
  match blockSplitFO block with
  | none => none
  | some (cvTs, cs, rs) =>
    match cvTs with
    | [] => none
    | cvT0 :: _ =>
      match rs with
      | [] => none
      | (cvR0, _, _, _) :: _ =>
        let lps := cvT0.levelParams
        let names := mapCVNamesFO cvTs
        let k := cvTs.length
        match blockMemberCounts?FO nPd k cs.length names rs 0 cvTs with
        | none => none
        | some nIdxs =>
          let nP := nPd
          if allCVNotReservedFO cvTs &&
              allRecNotReservedFO rs &&
              allCVLpsEqFO lps cvTs &&
              allShapeCtorsOk nP lps cs then
            let nIdx0 := match nIdxs with | [] => 0 | n :: _ => n
            let s : Level :=
              match stripPisFO (nP + nIdx0) cvT0.type with
              | none => .zero
              | some p =>
                match p.2 with
                | .sort s => s
                | .bvar _ => .zero | .fvar _ _ => .zero | .const _ _ => .zero
                | .app _ _ => .zero | .lam _ _ _ => .zero | .forallE _ _ _ => .zero
                | .letE _ _ _ _ => .zero | .lit _ => .zero | .proj _ _ _ => .zero
            let isProp := levelIsZeroFO s
            let ctors := mapShapeCtors cs
            let groups := blockGroupsFO names lps nP k ctors
            let members := zipBlockMembersFO cvTs nIdxs groups
            let recsL := mapBlockRecsFO names rs
            let large? : Option LevelParam :=
              match cvR0.levelParams with
              | elim :: relps =>
                if natListEqFO relps lps && !natListContainsFO lps elim then some elim else none
              | [] => none
            match large? with
            | some elim => some ⟨members, recsL, nP, elim, s, true, isProp⟩
            | none => some ⟨members, recsL, nP, 0, s, false, isProp⟩
          else none

/-- **First-order `blockParts?`**: zero closures, zero `HashMap`, zero `DecidableEq`. -/
def blockParts?FO (nPd : Nat) (block : List (ConstantInfo md)) : Option (BlockParts md) :=
  match blockShape?FO nPd block with
  | some p => some ⟨p⟩
  | none => none

/-- First-order `BlockShape.memberNames`. -/
def blockMemberNamesFO : List (MemberShape md) → List (Key md)
  | [] => []
  | ms :: rest => ms.cvT.name :: blockMemberNamesFO rest

/-- First-order `BlockShape.nIdxs`. -/
def blockNIdxsFO : List (MemberShape md) → List Nat
  | [] => []
  | ms :: rest => ms.nIdx :: blockNIdxsFO rest

/-- First-order `BlockShape.lps`. -/
@[inline] def blockLpsFO (p : BlockShape md) : List LevelParam :=
  match p.members with
  | [] => []
  | ms :: _ => ms.cvT.levelParams

/-- First-order `BlockShape.allCtors`. -/
def blockAllCtorsFO : List (MemberShape md) → List (ConstantVal md × Nat)
  | [] => []
  | ms :: rest => ms.ctors ++ blockAllCtorsFO rest

/-- First-order `BlockShape.withSort`. -/
@[inline] def blockWithSortFO (p : BlockShape md) (s : Level) : BlockShape md :=
  { p with resSort := s, isProp := levelIsZeroFO s }

/-- First-order `blockRecLpsOk` loop. -/
def blockRecLpsOkGoFO (large : Bool) (elim : LevelParam) (lps : List LevelParam) :
    List (RecShape md) → Bool
  | [] => true
  | rc :: rest =>
    (if large then natListEqFO rc.cvR.levelParams (elim :: lps)
     else natListEqFO rc.cvR.levelParams lps) &&
    blockRecLpsOkGoFO large elim lps rest

/-- First-order `blockRecLpsOk`. -/
@[inline] def blockRecLpsOkFO (p : BlockShape md) : Bool :=
  blockRecLpsOkGoFO p.large p.elim (blockLpsFO p) p.recs

/-- First-order `reservedRecKey`. -/
def reservedRecKeyFO (k : Key md) : Bool :=
  keyListContainsFO reservedBasisNames k ||
  keyListContainsFO natOpNames k ||
  keyListContainsFO natDivModNames k ||
  keyEqFO k boolName || keyEqFO k boolTrueName || keyEqFO k boolFalseName ||
  keyEqFO k stringName || keyEqFO k stringOfListName ||
  keyEqFO k listName || keyEqFO k listNilName || keyEqFO k listConsName ||
  keyEqFO k charName || keyEqFO k charOfNatName

/-- First-order `blockRecNamesUnreserved` loop. -/
def blockRecNamesUnreservedGoFO : List (RecShape md) → Bool
  | [] => true
  | rc :: rest => !reservedRecKeyFO rc.cvR.name && blockRecNamesUnreservedGoFO rest

/-- First-order `blockRecNamesUnreserved`. -/
@[inline] def blockRecNamesUnreservedFO (p : BlockShape md) : Bool :=
  blockRecNamesUnreservedGoFO p.recs

/-! ## Section 3: First-order `BlockRec` -/

/-- First-order `blockElimOnlyAtZero`. -/
def blockElimOnlyAtZeroFO (p : BlockShape md) (auxCount : Nat) (nested : Bool)
    (singleCtorSubsingleton : Bool) : Bool :=
  if p.resSort.isNeverZero then false
  else if !Nat.beq (p.members.length + auxCount) 1 || nested then true
  else if Nat.beq (numCtorsOf p.members) 0 then false
  else if Nat.beq (numCtorsOf p.members) 1 then !singleCtorSubsingleton
  else true

/-- First-order `recKExpected` (single-scrutinee nested matches). -/
def recKExpectedFO (p : BlockShape md) (auxCount : Nat) (member? : Option Nat) : Bool :=
  match member? with
  | none => false
  | some m =>
    if !Nat.beq m 0 then false
    else
      Nat.beq (p.members.length + auxCount) 1 && p.isProp &&
      match p.members with
      | [] => false
      | ms :: restM =>
        match restM with
        | _ :: _ => false
        | [] =>
          match ms.ctors with
          | [] => false
          | c :: restC =>
            match restC with
            | _ :: _ => false
            | [] => Nat.beq c.2 0

/-! ## Section 4: First-order `ClassRead` -/

/-- First-order `ClassRead.classes`. -/
def classReadClassesFO : List (ClassSlot md) → List (ClassKey md)
  | [] => []
  | sl :: rest =>
    match sl with
    | .motive k => k :: classReadClassesFO rest
    | .minor _ _ _ => classReadClassesFO rest

/-- First-order `ClassRead.motiveSlot` helper (returns the index of the `c`-th motive slot). -/
def classReadMotiveSlotGoFO : Nat → List (ClassSlot md) → Nat → Option Nat
  | _, [], _ => none
  | idx, sl :: rest, c =>
    match sl with
    | .motive _ =>
      match c with
      | 0 => some idx
      | c' + 1 => classReadMotiveSlotGoFO (idx + 1) rest c'
    | .minor _ _ _ => classReadMotiveSlotGoFO (idx + 1) rest c

/-- First-order `classOfMotiveVar`. -/
@[inline] def classOfMotiveVarFO (nP : Nat) (motPos : List Nat) (p : Nat) : Option Nat :=
  if Nat.ble nP p then natListFindIdxFO (p - nP) 0 motPos else none

/-- First-order IH-list extraction in `classReadMinor`. -/
def classReadMinorIhsFO (nP : Nat) (motPos : List Nat) (d : Nat) :
    List (Expr md) → List (Nat × Nat)
  | [] => []
  | fv :: rest =>
    let res := piResultFO (fvarTypeDFO fv)
    match res.getAppFn with
    | .fvar p' _ =>
      match classOfMotiveVarFO nP motPos p' with
      | none => classReadMinorIhsFO nP motPos d rest
      | some t =>
        match exprListGetLast?FO res.getAppArgsFast with
        | none => classReadMinorIhsFO nP motPos d rest
        | some a =>
          match a.getAppFn with
          | .fvar f _ =>
            if Nat.ble d f then (f - d, t) :: classReadMinorIhsFO nP motPos d rest
            else classReadMinorIhsFO nP motPos d rest
          | .bvar _ => classReadMinorIhsFO nP motPos d rest
          | .sort _ => classReadMinorIhsFO nP motPos d rest
          | .const _ _ => classReadMinorIhsFO nP motPos d rest
          | .app _ _ => classReadMinorIhsFO nP motPos d rest
          | .lam _ _ _ => classReadMinorIhsFO nP motPos d rest
          | .forallE _ _ _ => classReadMinorIhsFO nP motPos d rest
          | .letE _ _ _ _ => classReadMinorIhsFO nP motPos d rest
          | .lit _ => classReadMinorIhsFO nP motPos d rest
          | .proj _ _ _ => classReadMinorIhsFO nP motPos d rest
    | .bvar _ => classReadMinorIhsFO nP motPos d rest
    | .sort _ => classReadMinorIhsFO nP motPos d rest
    | .const _ _ => classReadMinorIhsFO nP motPos d rest
    | .app _ _ => classReadMinorIhsFO nP motPos d rest
    | .lam _ _ _ => classReadMinorIhsFO nP motPos d rest
    | .forallE _ _ _ => classReadMinorIhsFO nP motPos d rest
    | .letE _ _ _ _ => classReadMinorIhsFO nP motPos d rest
    | .lit _ => classReadMinorIhsFO nP motPos d rest
    | .proj _ _ _ => classReadMinorIhsFO nP motPos d rest

/-- First-order `classReadMinor`. -/
def classReadMinorFO (nP : Nat) (motPos : List Nat) (d : Nat) (dom : Expr md) :
    Option (ClassSlot md) :=
  let n := (piBindersFO dom).1.length
  match openPisAtFvarsFO n dom d with
  | none => none
  | some (fvs, concl) =>
    match concl.getAppFn with
    | .fvar p _ =>
      match classOfMotiveVarFO nP motPos p with
      | none => none
      | some c =>
        match exprListGetLast?FO concl.getAppArgsFast with
        | none => none
        | some lastArg =>
          match lastArg.getAppFn with
          | .const C _ => some (.minor c C (classReadMinorIhsFO nP motPos d fvs))
          | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
          | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
          | .lit _ => none | .proj _ _ _ => none
    | .bvar _ => none | .sort _ => none | .const _ _ => none | .app _ _ => none
    | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

/-- First-order `classNPcOf` over `FinalTrie`. -/
def classNPcOfIdx (memberNames : List (Key md)) (nP : Nat) (trie : FinalTrie md)
    (I : Key md) : Nat :=
  if keyListContainsFO memberNames I then nP
  else
    match indexedFind? trie 0 I with
    | none => 0
    | some ci =>
      match ci with
      | .indInfo _ caps => caps.nparams
      | .axiomInfo _ => 0 | .defnInfo _ _ _ => 0 | .thmInfo _ _ => 0
      | .ctorInfo _ _ _ => 0 | .recInfo _ _ _ _ => 0 | .projInfo _ => 0

/-- First-order motive-slot reader helper (when `piResultFO dom` is `.sort _`). -/
def classReadMotiveSlotFO (memberNames : List (Key md)) (nP : Nat) (trie : FinalTrie md)
    (dom : Expr md) : Option (ClassSlot md) :=
  let pb := piBindersFO dom
  match binderListGetLast?FO pb.1 with
  | none => none
  | some (mdom, _) =>
    match mdom.getAppFn with
    | .const I us =>
      some (.motive ⟨I, us, mdom.getAppArgsFast.take (classNPcOfIdx memberNames nP trie I)⟩)
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
    | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

/-- First-order `classReadSlots` specialized to `classNPcOfIdx` (zero function parameters). -/
def classReadSlotsIdx (memberNames : List (Key md)) (nP : Nat) (trie : FinalTrie md) :
    Nat → List Nat → Nat → Expr md → Option (List (ClassSlot md))
  | 0, _, _, _ => some []
  | n + 1, motPos, d, e =>
    match e with
    | .forallE dom body _ =>
      let slot? : Option (ClassSlot md) :=
        match piResultFO dom with
        | .sort _ => classReadMotiveSlotFO memberNames nP trie dom
        | .bvar _ => classReadMinorFO nP motPos d dom
        | .fvar _ _ => classReadMinorFO nP motPos d dom
        | .const _ _ => classReadMinorFO nP motPos d dom
        | .app _ _ => classReadMinorFO nP motPos d dom
        | .lam _ _ _ => classReadMinorFO nP motPos d dom
        | .forallE _ _ _ => classReadMinorFO nP motPos d dom
        | .letE _ _ _ _ => classReadMinorFO nP motPos d dom
        | .lit _ => classReadMinorFO nP motPos d dom
        | .proj _ _ _ => classReadMinorFO nP motPos d dom
      match slot? with
      | none => none
      | some slot =>
        let motPos' :=
          match slot with
          | .motive _ => motPos ++ [d - nP]
          | .minor _ _ _ => motPos
        match classReadSlotsIdx memberNames nP trie n motPos' (d + 1)
            (instantiate1FO body (.fvar d dom) 0) with
        | none => none
        | some rest => some (slot :: rest)
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

/-- First-order `motPos` extraction in `classRead`. -/
def classReadMotPosFO : Nat → List (ClassSlot md) → List Nat
  | _, [] => []
  | s, sl :: rest =>
    match sl with
    | .motive _ => s :: classReadMotPosFO (s + 1) rest
    | .minor _ _ _ => classReadMotPosFO (s + 1) rest

/-- First-order `classReadRecCls`. -/
def classReadRecClsFO (nP : Nat) (motPos : List Nat) (rc : RecShape md) : Option Nat :=
  match openPisAtFvarsFO (rc.mI + 1) rc.cvR.type 0 with
  | none => none
  | some (_, concl) =>
    match concl.getAppFn with
    | .fvar p _ => classOfMotiveVarFO nP motPos p
    | .bvar _ => none | .sort _ => none | .const _ _ => none | .app _ _ => none
    | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

/-- First-order `recs.mapM (classReadRecCls nP motPos)`. -/
def classReadRecClssFO (nP : Nat) (motPos : List Nat) : List (RecShape md) → Option (List Nat)
  | [] => some []
  | rc :: rest =>
    match classReadRecClsFO nP motPos rc with
    | none => none
    | some c =>
      match classReadRecClssFO nP motPos rest with
      | none => none
      | some cs => some (c :: cs)

/-- First-order `classRead` over `FinalTrie`. -/
def classReadIdx (memberNames : List (Key md)) (nP : Nat) (trie : FinalTrie md)
    (recs : List (RecShape md)) : Option (ClassRead md) :=
  match recs with
  | [] => none
  | rc0 :: _ =>
    if Nat.blt rc0.rP nP then none
    else
      match openPisAtFvarsFO nP rc0.cvR.type 0 with
      | none => none
      | some (_, body) =>
        match classReadSlotsIdx memberNames nP trie (rc0.rP - nP) [] nP body with
        | none => none
        | some slots =>
          let motPos := classReadMotPosFO 0 slots
          match classReadRecClssFO nP motPos recs with
          | none => none
          | some recCls => some ⟨slots, recCls⟩

/-! ## Section 5: First-order `NestedAux` -/

/-- First-order `levelListEquiv`. -/
def levelListEquivFO : List Level → List Level → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | l₁ :: ls₁, ys =>
    match ys with
    | [] => false
    | l₂ :: ls₂ => levelIsEquivTrueFO l₁ l₂ && levelListEquivFO ls₁ ls₂

/-- First-order `exprEqGeran` (nested single-scrutinee 10×10 `Expr` match). -/
def exprEqGeranFO : Expr md → Expr md → Bool
  | .bvar i, b =>
    match b with
    | .bvar j => Nat.beq i j
    | .fvar _ _ => false | .sort _ => false | .const _ _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .fvar i _, b =>
    match b with
    | .fvar j _ => Nat.beq i j
    | .bvar _ => false | .sort _ => false | .const _ _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .sort u, b =>
    match b with
    | .sort v => levelIsEquivTrueFO u v
    | .bvar _ => false | .fvar _ _ => false | .const _ _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .const n₁ us₁, b =>
    match b with
    | .const n₂ us₂ => keyEqFO n₁ n₂ && levelListEquivFO us₁ us₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .app f₁ a₁, b =>
    match b with
    | .app f₂ a₂ => exprEqGeranFO f₁ f₂ && exprEqGeranFO a₁ a₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .lam t₁ b₁ _, b =>
    match b with
    | .lam t₂ b₂ _ => exprEqGeranFO t₁ t₂ && exprEqGeranFO b₁ b₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .forallE t₁ b₁ _, b =>
    match b with
    | .forallE t₂ b₂ _ => exprEqGeranFO t₁ t₂ && exprEqGeranFO b₁ b₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .letE t₁ v₁ b₁ _, b =>
    match b with
    | .letE t₂ v₂ b₂ _ =>
      exprEqGeranFO t₁ t₂ && exprEqGeranFO v₁ v₂ && exprEqGeranFO b₁ b₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .lit l₁, b =>
    match b with
    | .lit l₂ => litEqFO l₁ l₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
    | .letE _ _ _ _ => false | .proj _ _ _ => false
  | .proj s₁ i₁ e₁, b =>
    match b with
    | .proj s₂ i₂ e₂ => keyEqFO s₁ s₂ && Nat.beq i₁ i₂ && exprEqGeranFO e₁ e₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
    | .letE _ _ _ _ => false | .lit _ => false

/-- First-order `exprEqPW` (nested single-scrutinee 10×10 `Expr` match). -/
def exprEqPWFO : Expr md → Expr md → Bool
  | .bvar i, b =>
    match b with
    | .bvar j => Nat.beq i j
    | .fvar _ _ => false | .sort _ => false | .const _ _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .fvar i _, b =>
    match b with
    | .fvar j _ => Nat.beq i j
    | .bvar _ => false | .sort _ => false | .const _ _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .sort u, b =>
    match b with
    | .sort v => levelIsEquivTrueFO u v
    | .bvar _ => false | .fvar _ _ => false | .const _ _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .const n₁ us₁, b =>
    match b with
    | .const n₂ us₂ => keyEqFO n₁ n₂ && levelListEquivFO us₁ us₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .app f₁ a₁, b =>
    match b with
    | .app f₂ a₂ => exprEqPWFO f₁ f₂ && exprEqPWFO a₁ a₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .lam t₁ b₁ m₁, b =>
    match b with
    | .lam t₂ b₂ m₂ => pwEqFO m₁.pw m₂.pw && exprEqPWFO t₁ t₂ && exprEqPWFO b₁ b₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .forallE t₁ b₁ m₁, b =>
    match b with
    | .forallE t₂ b₂ m₂ => pwEqFO m₁.pw m₂.pw && exprEqPWFO t₁ t₂ && exprEqPWFO b₁ b₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .letE t₁ v₁ b₁ _, b =>
    match b with
    | .letE t₂ v₂ b₂ _ =>
      exprEqPWFO t₁ t₂ && exprEqPWFO v₁ v₂ && exprEqPWFO b₁ b₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .lit l₁, b =>
    match b with
    | .lit l₂ => litEqFO l₁ l₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
    | .letE _ _ _ _ => false | .proj _ _ _ => false
  | .proj s₁ i₁ e₁, b =>
    match b with
    | .proj s₂ i₂ e₂ => keyEqFO s₁ s₂ && Nat.beq i₁ i₂ && exprEqPWFO e₁ e₂
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
    | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
    | .letE _ _ _ _ => false | .lit _ => false

/-- First-order `exprListEqGeran`. -/
def exprListEqGeranFO : List (Expr md) → List (Expr md) → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: ys' => exprEqGeranFO x y && exprListEqGeranFO xs ys'

/-- First-order `AuxClassEntry.equiv`. -/
@[inline] def auxClassEntryEquivFO (a b : AuxClassEntry md) : Bool :=
  keyEqFO a.ind b.ind && levelListEquivFO a.lvls b.lvls && exprListEqGeranFO a.ds b.ds

/-- First-order `args.any (fun x => x.mentionsAnyConst blockNames)`. -/
def anyMentionsAnyConstFO (blockNames : List (Key md)) : List (Expr md) → Bool
  | [] => false
  | x :: rest => mentionsAnyConstFO blockNames x || anyMentionsAnyConstFO blockNames rest

/-- First-order `auxNestedOcc?` over `FinalTrie`. -/
def auxNestedOcc?Idx (trie : FinalTrie md) (blockNames : List (Key md)) (e : Expr md) :
    Option (List Level × List (Expr md) × List (Key md)) :=
  match e.getAppFn with
  | .const I us =>
    if keyListContainsFO blockNames I || keyEqFO I quotName then none
    else
      match indexedFind? trie 0 I with
      | none => none
      | some ci =>
        match ci with
        | .indInfo _ caps =>
          let args := e.getAppArgsFast
          if !caps.all.isEmpty && Nat.beq args.length caps.nparams &&
              anyMentionsAnyConstFO blockNames args then
            some (us, args, caps.all)
          else none
        | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
        | .ctorInfo _ _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
  | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
  | .lit _ => none | .proj _ _ _ => none

/-- First-order `acc.any (AuxClassEntry.equiv entry)`. -/
def anyAuxEntryEquivFO (entry : AuxClassEntry md) : List (AuxClassEntry md) → Bool
  | [] => false
  | e :: rest => auxClassEntryEquivFO entry e || anyAuxEntryEquivFO entry rest

/-- First-order `auxAddMembers`. -/
def auxAddMembersFO (ps : List (Expr md)) (us : List Level) :
    List (Key md) → List (AuxClassEntry md) → List (AuxClassEntry md)
  | [], acc => acc
  | I :: rest, acc =>
    let entry : AuxClassEntry md := ⟨I, us, ps⟩
    let acc' := if anyAuxEntryEquivFO entry acc then acc else acc ++ [entry]
    auxAddMembersFO ps us rest acc'

/-- First-order `ps.all (·.looseBVarsBounded 0)`. -/
def allLooseBVarsZeroFO : List (Expr md) → Bool
  | [] => true
  | x :: rest => looseBVarsBoundedFO 0 x && allLooseBVarsZeroFO rest

/-- First-order `auxNestedScan` over `FinalTrie`. -/
def auxNestedScanIdx (trie : FinalTrie md) (blockNames : List (Key md)) :
    Expr md → Option (List (AuxClassEntry md)) → Option (List (AuxClassEntry md))
  | e, o =>
    match o with
    | none => none
    | some acc =>
      match e with
      | .app g a =>
        if mentionsAnyConstFO blockNames (.app g a) then
          match auxNestedOcc?Idx trie blockNames (.app g a) with
          | some (us, ps, allMembers) =>
            if allLooseBVarsZeroFO ps then some (auxAddMembersFO ps us allMembers acc)
            else none
          | none =>
            auxNestedScanIdx trie blockNames a (auxNestedScanIdx trie blockNames g (some acc))
        else some acc
      | .lam t b _ =>
        if mentionsAnyConstFO blockNames (.lam t b default) then
          auxNestedScanIdx trie blockNames b (auxNestedScanIdx trie blockNames t (some acc))
        else some acc
      | .forallE t b _ =>
        if mentionsAnyConstFO blockNames (.forallE t b default) then
          auxNestedScanIdx trie blockNames b (auxNestedScanIdx trie blockNames t (some acc))
        else some acc
      | .letE t v b _ =>
        if mentionsAnyConstFO blockNames (.letE t v b default) then
          auxNestedScanIdx trie blockNames b
            (auxNestedScanIdx trie blockNames v (auxNestedScanIdx trie blockNames t (some acc)))
        else some acc
      | .proj s i x =>
        if mentionsAnyConstFO blockNames (.proj s i x) then
          auxNestedScanIdx trie blockNames x (some acc)
        else some acc
      | .bvar _ => some acc
      | .fvar _ _ => some acc
      | .sort _ => some acc
      | .const _ _ => some acc
      | .lit _ => some acc

/-- First-order `auxNestedScanList` over `FinalTrie`. -/
def auxNestedScanListIdx (trie : FinalTrie md) (blockNames : List (Key md)) :
    List (Expr md) → Option (List (AuxClassEntry md)) → Option (List (AuxClassEntry md))
  | [], o => o
  | x :: xs, o => auxNestedScanListIdx trie blockNames xs (auxNestedScanIdx trie blockNames x o)

/-- First-order `caps.ctors.mapM ...` inside `auxEntryCtorBodies`. -/
def auxEntryCtorBodiesGoIdx (trie : FinalTrie md) (cvILps : List LevelParam)
    (lvls : List Level) (ds : List (Expr md)) : List (Key md) → Option (List (Expr md))
  | [] => some []
  | cn :: rest =>
    match indexedFind? trie 0 cn with
    | none => none
    | some ci =>
      match ci with
      | .ctorInfo cvC _ _ =>
        match instPisWithFO ds (exprInstLevelParamsFO cvILps lvls cvC.type) with
        | none => none
        | some b =>
          match auxEntryCtorBodiesGoIdx trie cvILps lvls ds rest with
          | none => none
          | some bs => some (b :: bs)
      | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
      | .indInfo _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none

/-- First-order `auxEntryCtorBodies` over `FinalTrie`. -/
def auxEntryCtorBodiesIdx (trie : FinalTrie md) (e : AuxClassEntry md) : Option (List (Expr md)) :=
  match indexedFind? trie 0 e.ind with
  | none => none
  | some ci =>
    match ci with
    | .indInfo cvI caps => auxEntryCtorBodiesGoIdx trie cvI.levelParams e.lvls e.ds caps.ctors
    | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
    | .ctorInfo _ _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none

/-- First-order `auxNestedWalk` over `FinalTrie`. -/
def auxNestedWalkIdx (trie : FinalTrie md) (blockNames : List (Key md)) :
    Nat → Nat → List (AuxClassEntry md) → Option (List (AuxClassEntry md))
  | 0, _, _ => none
  | fuel + 1, i, acc =>
    match acc[i]? with
    | none => some acc
    | some e =>
      match auxEntryCtorBodiesIdx trie e with
      | none => none
      | some bodies =>
        match auxNestedScanListIdx trie blockNames bodies (some acc) with
        | none => none
        | some acc' => auxNestedWalkIdx trie blockNames fuel (i + 1) acc'

/-- First-order `rawCtors.mapM fun c => instPisWith params c.1.type`. -/
def instCtorsWithParamsFO (params : List (Expr md)) :
    List (ConstantVal md × Nat) → Option (List (Expr md))
  | [] => some []
  | c :: rest =>
    match instPisWithFO params c.1.type with
    | none => none
    | some b =>
      match instCtorsWithParamsFO params rest with
      | none => none
      | some bs => some (b :: bs)

/-- Concrete first-order `computeAuxClasses` over `FinalTrie`. -/
def computeAuxClassesIdx (trie : FinalTrie md) (blockNames : List (Key md))
    (nP : Nat) (params : List (Expr md)) (rawCtors : List (ConstantVal md × Nat))
    (maxEntries : Nat) : SilentM md (List (AuxClassEntry md)) :=
  if !Nat.beq params.length nP then .error ()
  else
    match instCtorsWithParamsFO params rawCtors with
    | none => .error ()
    | some bodies =>
      match auxNestedScanListIdx trie blockNames bodies (some []) with
      | none => .error ()
      | some seed =>
        match auxNestedWalkIdx trie blockNames (maxEntries + 1) 0 seed with
        | none => .error ()
        | some res => .ok res

/-- First-order `auxList.findIdx? ...` inside `auxTargetClassIdx?`. -/
def auxListFindIdxFO (I : Key md) (us : List Level) (args : List (Expr md)) :
    Nat → List (AuxClassEntry md) → Option Nat
  | _, [] => none
  | idx, e :: rest =>
    if keyEqFO e.ind I && levelListEquivFO us e.lvls &&
        exprListEqGeranFO (args.take e.ds.length) e.ds then
      some idx
    else auxListFindIdxFO I us args (idx + 1) rest

/-- First-order `auxTargetClassIdx?`. -/
def auxTargetClassIdx?FO (memberNames : List (Key md)) (blockLvls : List Level)
    (nP : Nat) (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (I : Key md) (us : List Level) (args : List (Expr md)) : Option Nat :=
  match keyListFindIdxFO I 0 memberNames with
  | some t =>
    if levelListEquivFO us blockLvls && exprListEqGeranFO (args.take nP) params then some t
    else none
  | none =>
    match auxListFindIdxFO I us args 0 auxList with
    | some j => some (memberNames.length + j)
    | none => none

/-- First-order pairwise `AuxClassEntry.equiv` with equal length. -/
def auxListPairEquivFO : List (AuxClassEntry md) → List (AuxClassEntry md) → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: ys' => auxClassEntryEquivFO x y && auxListPairEquivFO xs ys'

/-- Concrete first-order `checkAuxClassesMatch` at `SilentM md`. -/
def checkAuxClassesMatchFO (derived got : List (AuxClassEntry md)) : SilentM md Unit :=
  if auxListPairEquivFO derived got then .ok () else .error ()

/-! ## Section 6: First-order `Positivity` (list-backed, zero closures, zero `Array`) -/

/-- Closure-free positivity walk context (holds `FinalTrie` instead of `find?` closure). -/
structure NestCtxFO (md : Mode) where
  names : List (Key md)
  lps : List LevelParam
  nP : Nat
  nIdxs : List Nat
  params : List (Expr md)
  sort : Level
  trie : FinalTrie md

@[inline] def NestCtxFO.hiAt (ctx : NestCtxFO md) (nf : Nat) : Nat :=
  ctx.nP + ctx.names.length + nf

/-- List-backed positivity walk state (replaces `NestState`'s `Array` fields with plain `List`;
`ctorNfsRev` is stored reversed so push is O(1) and `ctorNfsRev.reverse = st.ctorNfs.toList`). -/
structure NestStateFO (md : Mode) where
  keys : List (NestKey md) := []
  active : List (NestKey md) := []
  ctorNfsRev : List (NestCtorNf md) := []

/-- First-order `NestKey` equality. -/
@[inline] def nestKeyEqFO (a b : NestKey md) : Bool :=
  keyEqFO a.cname b.cname && levelListEqFO a.lvls b.lvls && exprListEqFO a.ds b.ds

/-- First-order membership in `List (NestKey md)`. -/
def nestKeyListContainsFO : List (NestKey md) → NestKey md → Bool
  | [], _ => false
  | x :: xs, k => nestKeyEqFO x k || nestKeyListContainsFO xs k

/-- First-order `NestFieldKind.flat` (explicit 5 ctors). -/
@[inline] def nestFieldKindFlatFO : NestFieldKind → Bool
  | .ordinary => true
  | .recursive _ => true
  | .reflexive _ => true
  | .inProgress => false
  | .nested _ => false

/-- First-order `NestFieldKind == .ordinary` (explicit 5 ctors). -/
@[inline] def nestFieldKindIsOrdinaryFO : NestFieldKind → Bool
  | .ordinary => true
  | .recursive _ => false
  | .reflexive _ => false
  | .inProgress => false
  | .nested _ => false

/-- First-order `ks.all NestFieldKind.flat`. -/
def allNestKindsFlat1FO : List NestFieldKind → Bool
  | [] => true
  | k :: rest => nestFieldKindFlatFO k && allNestKindsFlat1FO rest

/-- First-order `kss.all (·.all NestFieldKind.flat)`. -/
def allNestKindsFlat2FO : List (List NestFieldKind) → Bool
  | [] => true
  | ks :: rest => allNestKindsFlat1FO ks && allNestKindsFlat2FO rest

/-- First-order `nestKindsFlat`. -/
def nestKindsFlatFO : List (List (List NestFieldKind)) → Bool
  | [] => true
  | kss :: rest => allNestKindsFlat2FO kss && nestKindsFlatFO rest

/-- First-order `nestCtorEntry` (explicit 7-ctor `ConstantInfo` and 10-ctor `Expr` matches). -/
def nestCtorEntryFO (C : Key md) : ConstantInfo md → Option (ConstantVal md × Nat × Nat)
  | .ctorInfo cv nPc nF =>
    match stripPisFO (nPc + nF) cv.type with
    | none => none
    | some (_, body) =>
      match body.getAppFn with
      | .const n _ => if keyEqFO n C then some (cv, nPc, nF) else none
      | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
      | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
      | .lit _ => none | .proj _ _ _ => none
  | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
  | .indInfo _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none

/-- First-order `caps.ctors.mapM fun n => (find? n).bind (nestCtorEntry C)`. -/
def collectContainerCtorsIdx (trie : FinalTrie md) (C : Key md) :
    List (Key md) → Option (List (ConstantVal md × Nat × Nat))
  | [] => some []
  | n :: rest =>
    match indexedFind? trie 0 n with
    | none => none
    | some ci =>
      match nestCtorEntryFO C ci with
      | none => none
      | some entry =>
        match collectContainerCtorsIdx trie C rest with
        | none => none
        | some rest' => some (entry :: rest')

/-- First-order `nestContainer` / `targetCtorsOf` over `FinalTrie`. -/
def nestContainerIdx (trie : FinalTrie md) (C : Key md) :
    Option (Nat × List (ConstantVal md × Nat)) :=
  match indexedFind? trie 0 C with
  | none => none
  | some ci =>
    match ci with
    | .indInfo _ caps =>
      match collectContainerCtorsIdx trie C caps.ctors with
      | none => none
      | some cs =>
        match cs with
        | [] => some (caps.nparams, [])
        | c0 :: rest => some (c0.2.1, mapShapeCtors (c0 :: rest))
    | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
    | .ctorInfo _ _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none

/-- First-order `NestCtx.rootHoles` helper. -/
def nestRootHolesGoFO (lvls : List Level) (params : List (Expr md)) (nP : Nat) :
    List (Key md) → List (NestHole md)
  | [] => []
  | n :: rest => ⟨⟨n, lvls, params⟩, nP⟩ :: nestRootHolesGoFO lvls params nP rest

/-- First-order `NestCtx.rootHoles`. -/
@[inline] def nestRootHolesFO (ctx : NestCtxFO md) : List (NestHole md) :=
  nestRootHolesGoFO (levelParamsToLevels ctx.lps) ctx.params ctx.nP ctx.names

/-- First-order `nestHoleAt`. -/
@[inline] def nestHoleAtFO (ctx : NestCtxFO md) (prog : List (NestHole md)) (i : Nat) :
    Option (NestHole md) :=
  if Nat.ble ctx.nP i then (nestRootHolesFO ctx ++ prog.reverse)[i - ctx.nP]? else none

/-- Root hole image expressions `[I_0.{lps} params, ..., I_{k-1}.{lps} params]`. -/
def nestHoleImgRootFO (lvls : List Level) (params : List (Expr md)) :
    List (Key md) → List (Expr md)
  | [] => []
  | n :: rest => Expr.mkAppN (.const n lvls) params :: nestHoleImgRootFO lvls params rest

/-- Precomputed table of `nestHoleImg ctx prog` values at offset `ctx.nP`:
`tbl[i - ctx.nP]? = nestHoleImg ctx prog i` for `ctx.nP ≤ i`. -/
def nestHoleImgTableFO (ctx : NestCtxFO md) : List (NestHole md) → List (Expr md)
  | [] => nestHoleImgRootFO (levelParamsToLevels ctx.lps) ctx.params ctx.names
  | h :: prog =>
    let tbl := nestHoleImgTableFO ctx prog
    let img := Expr.mkAppN (.const h.key.cname h.key.lvls)
      (mapReplaceFVarsTableFO ctx.nP tbl h.key.ds)
    tbl ++ [img]

/-- First-order accumulator for `nestPhs`. -/
def nestPhsAccFO : Nat → List (Expr md) → List (Expr md)
  | 0, acc => acc
  | n + 1, acc => nestPhsAccFO n (.fvar n (.sort .zero) :: acc)

/-- First-order `nestPhs`. -/
@[inline] def nestPhsFO (n : Nat) : List (Expr md) :=
  nestPhsAccFO n []

/-- First-order `nestCanonCrest`. -/
def nestCanonCrestFO (names : List (Key md)) (us : List Level) (n : Nat) (cty : Expr md) :
    Option (Expr md) :=
  match instPisWithFO (nestPhsFO n) cty with
  | none => none
  | some e => some (replaceAppsCanonFO names us n e)

/-- First-order `nestCrest` (uses `replaceFVarsTableFO 0 (ds ++ holes)`). -/
def nestCrestFO (names : List (Key md)) (us : List Level) (ds holes : List (Expr md))
    (cty : Expr md) : Option (Expr md) :=
  match nestCanonCrestFO names us ds.length cty with
  | none => none
  | some e => some (replaceFVarsTableFO 0 (ds ++ holes) e)

/-- First-order `nestRootCanon`. -/
def nestRootCanonFO (ctx : NestCtxFO md) (cv : ConstantVal md) : Option (Expr md) :=
  let lvls := levelParamsToLevels ctx.lps
  nestCanonCrestFO ctx.names lvls ctx.nP (exprInstLevelParamsFO cv.levelParams lvls cv.type)

/-- First-order `nestUniformOk`. -/
def nestUniformOkFO (ctx : NestCtxFO md) (cv : ConstantVal md) : Bool :=
  !piDomsOccFO ctx.names ctx.nP (ctx.hiAt 0) ctx.nP cv.type &&
  match nestRootCanonFO ctx cv with
  | some crest => !nestOccFO ctx.names 0 0 crest
  | none => false

/-- First-order member constructor loop of `nestUniform`. -/
def nestUniformMemberFO (ctx : NestCtxFO md) : List (ConstantVal md × Nat) → SilentM md Unit
  | [] => .ok ()
  | c :: cs =>
    if !nestUniformOkFO ctx c.1 then .error ()
    else nestUniformMemberFO ctx cs

/-- Concrete first-order `nestUniform`. -/
def nestUniformFO (ctx : NestCtxFO md) : List (List (ConstantVal md × Nat)) → SilentM md Unit
  | [] => .ok ()
  | cs :: css =>
    match nestUniformMemberFO ctx cs with
    | .error _ => .error ()
    | .ok _ => nestUniformFO ctx css

/-- First-order `bs.any (fun b => b.1.nestOcc names lo hi)`. -/
def anyBinderNestOccFO (names : List (Key md)) (lo hi : Nat) :
    List (Expr md × BinderMeta) → Bool
  | [] => false
  | b :: rest => nestOccFO names lo hi b.1 || anyBinderNestOccFO names lo hi rest

/-- Concrete first-order `nestInstType`. -/
def nestInstTypeFO (ctx : NestCtxFO md) (hi : Nat) (key : NestKey md) :
    SilentM md (Nat × Expr md) :=
  match indexedFind? ctx.trie 0 key.cname with
  | none => .error ()
  | some ci =>
    match ci with
    | .indInfo cvC _ =>
      if !Nat.beq key.lvls.length cvC.levelParams.length then .error ()
      else if (stripPisFO key.ds.length cvC.type).isNone then .error ()
      else
        match instPisWithFO key.ds (exprInstLevelParamsFO cvC.levelParams key.lvls cvC.type) with
        | none => .error ()
        | some ty =>
          let pb := piBindersFO ty
          match pb.2 with
          | .sort s =>
            if anyBinderNestOccFO ctx.names ctx.nP hi pb.1 then .error ()
            else
              match levelIsEquivFO s ctx.sort with
              | none => .error ()
              | some ok => if ok then .ok (pb.1.length, ty) else .error ()
          | .bvar _ => .error () | .fvar _ _ => .error () | .const _ _ => .error ()
          | .app _ _ => .error () | .lam _ _ _ => .error () | .forallE _ _ _ => .error ()
          | .letE _ _ _ _ => .error () | .lit _ => .error () | .proj _ _ _ => .error ()
    | .axiomInfo _ => .error () | .defnInfo _ _ _ => .error () | .thmInfo _ _ => .error ()
    | .ctorInfo _ _ _ => .error () | .recInfo _ _ _ _ => .error () | .projInfo _ => .error ()

/-- First-order `nestResHead` (explicit 10-ctor `Expr` match). -/
@[inline] def nestResHeadFO (e : Expr md) : Bool :=
  match e.getAppFn with
  | .fvar _ _ => true
  | .bvar _ => false | .sort _ => false | .const _ _ => false | .app _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- First-order `nestCtorNf` (takes precomputed `nf = closeTelescopeFO nds hi cur`). -/
def nestCtorNfFO (ctx : NestCtxFO md) (prog : List (NestHole md)) (us : List Level)
    (ds : List (Expr md)) (cv : ConstantVal md) (nf : Expr md) : NestCtorNf md :=
  let tbl := nestHoleImgTableFO ctx prog
  ⟨cv.name, us, mapReplaceFVarsTableFO ctx.nP tbl ds, replaceFVarsTableFO ctx.nP tbl nf⟩

/-- First-order `nestGroupCtors`. -/
def nestGroupCtorsFO (ctx : NestCtxFO md) (nPc : Nat) :
    List (Key md) → SilentM md (List (ConstantVal md × Nat))
  | [] => .ok []
  | c :: cs =>
    match nestContainerIdx ctx.trie c with
    | none => .error ()
    | some (nPc', ctors) =>
      if !(Nat.beq nPc' nPc || ctors.isEmpty) then .error ()
      else
        match nestGroupCtorsFO ctx nPc cs with
        | .error _ => .error ()
        | .ok rest => .ok (ctors ++ rest)

/-- First-order `nestBlockOf`. -/
def nestBlockOfFO (ctx : NestCtxFO md) (C : Key md) : List (Key md) :=
  match indexedFind? ctx.trie 0 C with
  | none => []
  | some ci =>
    match ci with
    | .indInfo _ caps => caps.all
    | .axiomInfo _ => [] | .defnInfo _ _ _ => [] | .thmInfo _ _ => []
    | .ctorInfo _ _ _ => [] | .recInfo _ _ _ _ => [] | .projInfo _ => []

/-- First-order `nestFrameMates`. -/
@[inline] def nestFrameMatesFO (ctx : NestCtxFO md) (C : Key md) : List (Key md) :=
  keyListFilterNeFO C (keyListEraseDupsFO (nestBlockOfFO ctx C))

/-- First-order `nestArity`. -/
def nestArityFO (ctx : NestCtxFO md) (C : Key md) : Nat :=
  match indexedFind? ctx.trie 0 C with
  | none => 0
  | some ci =>
    match ci with
    | .indInfo cv _ => (piBindersFO cv.type).1.length
    | .axiomInfo _ => 0 | .defnInfo _ _ _ => 0 | .thmInfo _ _ => 0
    | .ctorInfo _ _ _ => 0 | .recInfo _ _ _ _ => 0 | .projInfo _ => 0

/-- First-order `nestGrowGroup`. -/
def nestGrowGroupFO (ctx : NestCtxFO md) (hi : Nat) (us : List Level) (ds : List (Expr md)) :
    List (Key md) → List (Key md × Expr md) → SilentM md (List (Key md × Expr md))
  | [], grp => .ok grp
  | c :: cs, grp =>
    match nestInstTypeFO ctx hi ⟨c, us, ds⟩ with
    | .error _ => .error ()
    | .ok (_, cty) => nestGrowGroupFO ctx hi us ds cs (grp ++ [(c, cty)])

/-- First-order list-backed `nestAcceptGroup`. -/
def nestAcceptGroupFO (us : List Level) (ds : List (Expr md)) :
    List (Key md × Expr md) → List (NestKey md) → List (NestKey md)
  | [], keys => keys
  | (c, _) :: rest, keys =>
    let k : NestKey md := ⟨c, us, ds⟩
    let keys' := if nestKeyListContainsFO keys k then keys else k :: keys
    nestAcceptGroupFO us ds rest keys'

/-- First-order `ds.all (fun x => x.fvarB ≤ bound)`. -/
def allFvarLeFO (bound : Nat) : List (Expr md) → Bool
  | [] => true
  | x :: rest => Nat.ble (fvarRangeFO x) bound && allFvarLeFO bound rest

/-- First-order `ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ bound)`. -/
def allBvarZeroFvarLeFO (bound : Nat) : List (Expr md) → Bool
  | [] => true
  | x :: rest =>
    Nat.beq (bvarBoundFO x) 0 && Nat.ble (fvarRangeFO x) bound && allBvarZeroFvarLeFO bound rest

/-- First-order `nestWalkStack`. -/
@[inline] def nestWalkStackFO (ctx : NestCtxFO md) (prog : List (NestHole md))
    (ds : List (Expr md)) : List (NestHole md) :=
  if allFvarLeFO (ctx.hiAt 0) ds then [] else prog

/-- First-order `(grp.map fun (c, _) => ⟨⟨c, us, ds⟩, hi⟩).reverse ++ prog`. -/
def nestFrameProgFO (us : List Level) (ds : List (Expr md)) (hi : Nat) :
    List (Key md × Expr md) → List (NestHole md) → List (NestHole md)
  | [], acc => acc
  | (c, _) :: rest, acc => nestFrameProgFO us ds hi rest (⟨⟨c, us, ds⟩, hi⟩ :: acc)

/-- First-order `grp.map (·.1)`. -/
def mapPairFstKeyFO : List (Key md × Expr md) → List (Key md)
  | [] => []
  | p :: rest => p.1 :: mapPairFstKeyFO rest

/-- First-order `grp.mapIdx fun i (_, ty) => Expr.fvar (hi + i) ty`. -/
def nestFrameHolesFO (hi : Nat) : Nat → List (Key md × Expr md) → List (Expr md)
  | _, [] => []
  | i, (_, ty) :: rest => .fvar (hi + i) ty :: nestFrameHolesFO hi (i + 1) rest

/-- First-order `grp.map (fun p => ⟨p.1, us, ds⟩) ++ act`. -/
def prependGroupKeysFO (us : List Level) (ds : List (Expr md)) :
    List (Key md × Expr md) → List (NestKey md) → List (NestKey md)
  | [], act => act
  | p :: rest, act => ⟨p.1, us, ds⟩ :: prependGroupKeysFO us ds rest act

/-- First-order `(List.range nF).any (fun i => ks.getD i .ordinary != .ordinary && structUsedLater nf 0 i)`. -/
def anyRecFieldUsedLaterFO (nf : Expr md) (ks : List NestFieldKind) : Nat → Bool
  | 0 => false
  | i + 1 =>
    anyRecFieldUsedLaterFO nf ks i ||
    (!nestFieldKindIsOrdinaryFO (ks.getD i .ordinary) && structUsedLaterFO nf 0 i)

/-- First-order `es.all (fun x => !x.nestOcc names lo hi)`. -/
def allNoNestOccFO (names : List (Key md)) (lo hi : Nat) : List (Expr md) → Bool
  | [] => true
  | x :: rest => !nestOccFO names lo hi x && allNoNestOccFO names lo hi rest

/-- First-order `nds.all (fun b => b.1.memberFree names)`. -/
def allBindersMemberFreeFO (names : List (Key md)) : List (Expr md × BinderMeta) → Bool
  | [] => true
  | b :: rest => memberFreeFO names b.1 && allBindersMemberFreeFO names rest

/-- First-order `es.all (fun x => x.memberFree names)`. -/
def allExprsMemberFreeFO (names : List (Key md)) : List (Expr md) → Bool
  | [] => true
  | x :: rest => memberFreeFO names x && allExprsMemberFreeFO names rest

mutual

/-- First-order `nestPos` (zero closures, exact fuel semantics). -/
def nestPosFO (ctx : NestCtxFO md) (natOps : Bool) (fuel : Nat)
    (prog : List (NestHole md)) (dep kb : Nat) (e : Expr md) (st : NestStateFO md) :
    SilentM md (NestFieldKind × Expr md × NestStateFO md) :=
  match fuel with
  | 0 => .error ()
  | fuel + 1 =>
    let hi := ctx.hiAt prog.length
    match whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps ctx.trie) dep e with
    | .error _ => .error ()
    | .ok w =>
      if !nestOccFO ctx.names ctx.nP hi w then
        .ok (.ordinary, (if nestOccFO ctx.names ctx.nP hi e then w else e), st)
      else
        match w with
        | .forallE a b bm =>
          if nestOccFO ctx.names ctx.nP hi a then .error ()
          else
            match nestPosFO ctx natOps fuel prog (dep + 1) (kb + 1)
                (instantiate1FO b (.fvar dep a) 0) st with
            | .error _ => .error ()
            | .ok (k, nb, st') => .ok (k, .forallE a (abstract1FO nb dep 0) bm, st')
        | .bvar _ => nestPosAppFO ctx natOps fuel prog hi kb w st
        | .fvar _ _ => nestPosAppFO ctx natOps fuel prog hi kb w st
        | .sort _ => nestPosAppFO ctx natOps fuel prog hi kb w st
        | .const _ _ => nestPosAppFO ctx natOps fuel prog hi kb w st
        | .app _ _ => nestPosAppFO ctx natOps fuel prog hi kb w st
        | .lam _ _ _ => nestPosAppFO ctx natOps fuel prog hi kb w st
        | .letE _ _ _ _ => nestPosAppFO ctx natOps fuel prog hi kb w st
        | .lit _ => nestPosAppFO ctx natOps fuel prog hi kb w st
        | .proj _ _ _ => nestPosAppFO ctx natOps fuel prog hi kb w st
termination_by (fuel, 0, 0)

/-- Non-`∀` leaf arm of `nestPosFO` (avoids 9-way wildcard join point). -/
def nestPosAppFO (ctx : NestCtxFO md) (natOps : Bool) (fuel : Nat)
    (prog : List (NestHole md)) (hi kb : Nat) (w : Expr md) (st : NestStateFO md) :
    SilentM md (NestFieldKind × Expr md × NestStateFO md) :=
  let args := w.getAppArgsFast
  match w.getAppFn with
  | .fvar i _ =>
    match nestHoleAtFO ctx prog i with
    | none => .error ()
    | some h =>
      if allNoNestOccFO ctx.names ctx.nP hi args &&
          Nat.beq (args.length + h.key.ds.length) (nestArityFO ctx h.key.cname) then
        let k :=
          if Nat.blt i (ctx.hiAt 0) then
            if Nat.beq kb 0 then NestFieldKind.recursive (i - ctx.nP)
            else NestFieldKind.reflexive (i - ctx.nP)
          else NestFieldKind.inProgress
        .ok (k, w, st)
      else .error ()
  | .const n us =>
    if keyListContainsFO ctx.names n then .error ()
    else
      match nestContFO ctx natOps fuel prog kb n us args st with
      | .error _ => .error ()
      | .ok (k, st') => .ok (k, w, st')
  | .bvar _ => .error () | .sort _ => .error () | .app _ _ => .error ()
  | .lam _ _ _ => .error () | .forallE _ _ _ => .error () | .letE _ _ _ _ => .error ()
  | .lit _ => .error () | .proj _ _ _ => .error ()
termination_by (fuel, 7, 0)

/-- First-order `nestCont` (specialized to `nestPosFO` at `fuel`). -/
def nestContFO (ctx : NestCtxFO md) (natOps : Bool) (fuel : Nat)
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level)
    (args : List (Expr md)) (st : NestStateFO md) :
    SilentM md (NestFieldKind × NestStateFO md) :=
  match nestContainerIdx ctx.trie n with
  | none => .error ()
  | some q =>
    if Nat.blt args.length q.1 ||
        !allNoNestOccFO ctx.names ctx.nP (ctx.hiAt prog.length) (args.drop q.1) then
      .error ()
    else if keyEqFO n quotName then .error ()
    else if !allBvarZeroFvarLeFO (ctx.hiAt prog.length) (args.take q.1) then .error ()
    else
      match nestInstTypeFO ctx (ctx.hiAt prog.length) ⟨n, us, args.take q.1⟩ with
      | .error _ => .error ()
      | .ok ni =>
        if !Nat.beq args.length (q.1 + ni.1) then .error ()
        else nestContKeyFO ctx natOps fuel prog kb n us (args.take q.1) q.1 ni.2 st
termination_by (fuel, 6, 0)

/-- First-order `nestContKey` (list-backed `keys` and `active`). -/
def nestContKeyFO (ctx : NestCtxFO md) (natOps : Bool) (fuel : Nat)
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level)
    (ds : List (Expr md)) (nPc : Nat) (cty : Expr md) (st : NestStateFO md) :
    SilentM md (NestFieldKind × NestStateFO md) :=
  let key : NestKey md := ⟨n, us, ds⟩
  if nestKeyListContainsFO st.active key then .error ()
  else if allFvarLeFO (ctx.hiAt 0) ds && nestKeyListContainsFO st.keys key then
    .ok (.nested (!Nat.beq kb 0), st)
  else nestContNewFO ctx natOps fuel prog kb n us ds nPc cty st
termination_by (fuel, 5, 0)

/-- First-order `nestContNew`. -/
def nestContNewFO (ctx : NestCtxFO md) (natOps : Bool) (fuel : Nat)
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level)
    (ds : List (Expr md)) (nPc : Nat) (cty : Expr md) (st : NestStateFO md) :
    SilentM md (NestFieldKind × NestStateFO md) :=
  let wp := nestWalkStackFO ctx prog ds
  match nestGrowGroupFO ctx (ctx.hiAt wp.length) us ds (nestFrameMatesFO ctx n) [(n, cty)] with
  | .error _ => .error ()
  | .ok grp =>
    let act := st.active
    let st1 := { st with active := prependGroupKeysFO us ds grp act }
    match nestFrameFO ctx natOps fuel wp (ctx.hiAt wp.length) us ds nPc grp st1 with
    | .error _ => .error ()
    | .ok st2 =>
      let keys' :=
        if allFvarLeFO (ctx.hiAt 0) ds then nestAcceptGroupFO us ds grp st2.keys
        else st2.keys
      .ok (.nested (!Nat.beq kb 0), { st2 with active := act, keys := keys' })
termination_by (fuel, 4, 0)

/-- First-order `nestFrame`. -/
def nestFrameFO (ctx : NestCtxFO md) (natOps : Bool) (fuel : Nat)
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (grp : List (Key md × Expr md)) (st : NestStateFO md) :
    SilentM md (NestStateFO md) :=
  let hdKey : Key md := match grp with | [] => default | g :: _ => g.1
  match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps ctx.trie) hi
      (Expr.mkAppN (.const hdKey us) ds) with
  | .error _ => .error ()
  | .ok _ =>
    let prog' := nestFrameProgFO us ds hi grp prog
    let grpNames := mapPairFstKeyFO grp
    match nestGroupCtorsFO ctx nPc grpNames with
    | .error _ => .error ()
    | .ok ctors =>
      match nestCtorsFO ctx natOps fuel prog' (hi + grp.length) us ds grpNames
          (nestFrameHolesFO hi 0 grp) ctors st with
      | .error _ => .error ()
      | .ok (_, st') => .ok st'
termination_by (fuel, 3, 0)

/-- First-order `nestCtors` for container frames (constant `fuel`). -/
def nestCtorsFO (ctx : NestCtxFO md) (natOps : Bool) (fuel : Nat)
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md))
    (names : List (Key md)) (holes : List (Expr md))
    (cs : List (ConstantVal md × Nat)) (st : NestStateFO md) :
    SilentM md (List (List NestFieldKind × Expr md) × NestStateFO md) :=
  match cs with
  | [] => .ok ([], st)
  | (cv, nF) :: rest =>
    match nestCrestFO names us ds holes (exprInstLevelParamsFO cv.levelParams us cv.type) with
    | none => .error ()
    | some crest =>
      match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps ctx.trie) hi crest with
      | .error _ => .error ()
      | .ok ty =>
        match ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps ctx.trie) hi ty with
        | .error _ => .error ()
        | .ok _ =>
          match nestFieldsFO ctx natOps fuel prog hi nF 0 crest st with
          | .error _ => .error ()
          | .ok (ks, nds, cur, st1) =>
            let nf := closeTelescopeFO nds hi cur
            if anyRecFieldUsedLaterFO nf ks nF then .error ()
            else
              let curArgs := cur.getAppArgsFast
              if !(nestResHeadFO cur && allNoNestOccFO ctx.names ctx.nP hi curArgs) then .error ()
              else if !(allBindersMemberFreeFO ctx.names nds &&
                  allExprsMemberFreeFO ctx.names curArgs) then .error ()
              else
                let st2 := { st1 with ctorNfsRev := nestCtorNfFO ctx prog us ds cv nf :: st1.ctorNfsRev }
                match nestCtorsFO ctx natOps fuel prog hi us ds names holes rest st2 with
                | .error _ => .error ()
                | .ok (os, st3) => .ok ((ks, nf) :: os, st3)
termination_by (fuel, 2, cs.length)

/-- First-order `nestFields` (specialized to `nestPosFO` at `fuel`). -/
def nestFieldsFO (ctx : NestCtxFO md) (natOps : Bool) (fuel : Nat)
    (prog : List (NestHole md)) (base : Nat) (nF j : Nat) (cur : Expr md)
    (st : NestStateFO md) :
    SilentM md (List NestFieldKind × List (Expr md × BinderMeta) × Expr md × NestStateFO md) :=
  match nF with
  | 0 => .ok ([], [], cur, st)
  | nF' + 1 =>
    match cur with
    | .forallE a b bm =>
      match nestPosFO ctx natOps fuel prog (base + j) 0 a st with
      | .error _ => .error ()
      | .ok (k, nd, st1) =>
        match nestFieldsFO ctx natOps fuel prog base nF' (j + 1)
            (instantiate1FO b (.fvar (base + j) a) 0) st1 with
        | .error _ => .error ()
        | .ok (ks, nds, res, st2) => .ok (k :: ks, (nd, bm) :: nds, res, st2)
    | .bvar _ => .error () | .fvar _ _ => .error () | .sort _ => .error ()
    | .const _ _ => .error () | .app _ _ => .error () | .lam _ _ _ => .error ()
    | .letE _ _ _ _ => .error () | .lit _ => .error () | .proj _ _ _ => .error ()
termination_by (fuel, 1, nF)

end

/-- First-order `nestHoles` loop. -/
def nestHolesGoFO (ctx : NestCtxFO md) : Nat → List (Key md) → Option (List (Expr md))
  | _, [] => some []
  | mm, name :: rest =>
    match indexedFind? ctx.trie 0 name with
    | none => none
    | some ci =>
      match ci with
      | .indInfo cv _ =>
        match instPisWithFO ctx.params cv.type with
        | none => none
        | some ty =>
          match nestHolesGoFO ctx (mm + 1) rest with
          | none => none
          | some hs => some (.fvar (ctx.nP + mm) ty :: hs)
      | .axiomInfo _ => none | .defnInfo _ _ _ => none | .thmInfo _ _ => none
      | .ctorInfo _ _ _ => none | .recInfo _ _ _ _ => none | .projInfo _ => none

/-- First-order `nestHoles`. -/
@[inline] def nestHolesFO (ctx : NestCtxFO md) : Option (List (Expr md)) :=
  nestHolesGoFO ctx 0 ctx.names

/-- First-order `nestCtors` at the root frame (uses per-constructor `whnfWalkFuelFO crest`). -/
def nestCtorsRootFO (ctx : NestCtxFO md) (natOps : Bool) (lvls : List Level)
    (holes : List (Expr md)) :
    List (ConstantVal md × Nat) → NestStateFO md →
      SilentM md (List (List NestFieldKind × Expr md) × NestStateFO md)
  | [], st => .ok ([], st)
  | (cv, nF) :: rest, st =>
    let hi := ctx.hiAt 0
    match nestCrestFO ctx.names lvls ctx.params holes
        (exprInstLevelParamsFO cv.levelParams lvls cv.type) with
    | none => .error ()
    | some crest =>
      match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps ctx.trie) hi crest with
      | .error _ => .error ()
      | .ok ty =>
        match ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps ctx.trie) hi ty with
        | .error _ => .error ()
        | .ok _ =>
          match nestFieldsFO ctx natOps (whnfWalkFuelFO crest) [] hi nF 0 crest st with
          | .error _ => .error ()
          | .ok (ks, nds, cur, st1) =>
            let nf := closeTelescopeFO nds hi cur
            if anyRecFieldUsedLaterFO nf ks nF then .error ()
            else
              let curArgs := cur.getAppArgsFast
              if !(nestResHeadFO cur && allNoNestOccFO ctx.names ctx.nP hi curArgs) then .error ()
              else if !(allBindersMemberFreeFO ctx.names nds &&
                  allExprsMemberFreeFO ctx.names curArgs) then .error ()
              else
                let st2 := { st1 with ctorNfsRev := nestCtorNfFO ctx [] lvls ctx.params cv nf :: st1.ctorNfsRev }
                match nestCtorsRootFO ctx natOps lvls holes rest st2 with
                | .error _ => .error ()
                | .ok (os, st3) => .ok ((ks, nf) :: os, st3)

/-- First-order `nestRoot`. -/
def nestRootFO (ctx : NestCtxFO md) (natOps : Bool) (holes : List (Expr md)) :
    List (List (ConstantVal md × Nat)) → NestStateFO md →
      SilentM md (List (List (List NestFieldKind × Expr md)) × NestStateFO md)
  | [], st => .ok ([], st)
  | cs :: css, st =>
    match nestCtorsRootFO ctx natOps (levelParamsToLevels ctx.lps) holes cs st with
    | .error _ => .error ()
    | .ok (o, st1) =>
      match nestRootFO ctx natOps holes css st1 with
      | .error _ => .error ()
      | .ok (os, st2) => .ok (o :: os, st2)

/-- First-order `ds.map fun x => ...` in `nestSeedOf`. -/
def mapNestSeedDsFO (names : List (Key md)) (lvls : List Level) (nP : Nat)
    (tbl : List (Expr md)) : List (Expr md) → List (Expr md)
  | [] => []
  | x :: rest =>
    replaceFVarsTableFO 0 tbl (replaceAppsCanonFO names lvls nP x) ::
      mapNestSeedDsFO names lvls nP tbl rest

/-- First-order `nestSeedOf`. -/
def nestSeedOfFO (ctx : NestCtxFO md) (holes : List (Expr md)) (I : Key md) (us : List Level)
    (ds : List (Expr md)) (nPc : Nat) : NestKey md × Nat :=
  (⟨I, us, mapNestSeedDsFO ctx.names (levelParamsToLevels ctx.lps) ctx.nP (ctx.params ++ holes) ds⟩,
   nPc)

/-- First-order `key.ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack`. -/
def foldMaxWalkFuelFO : List (Expr md) → Nat → Nat
  | [], acc => acc
  | d :: ds, acc => foldMaxWalkFuelFO ds (natMaxFO acc (whnfWalkFuelFO d))

/-- First-order `nestSeeds`. -/
def nestSeedsFO (ctx : NestCtxFO md) (natOps : Bool) :
    List (NestKey md × Nat) → NestStateFO md → SilentM md (NestStateFO md)
  | [], st => .ok st
  | (key, nPc) :: ks, st =>
    if !(allBvarZeroFvarLeFO (ctx.hiAt 0) key.ds && allExprsMemberFreeFO ctx.names key.ds) then
      .error ()
    else
      let F := foldMaxWalkFuelFO key.ds fuelSlack
      match nestInstTypeFO ctx (ctx.hiAt 0) key with
      | .error _ => .error ()
      | .ok (_, cty) =>
        match nestContKeyFO ctx natOps F [] 0 key.cname key.lvls key.ds nPc cty st with
        | .error _ => .error ()
        | .ok (_, st1) => nestSeedsFO ctx natOps ks st1

/-! ## Section 7: First-order `BlockInstall` -/

/-- First-order `blockCapsAt`. -/
def blockCapsAtFO (p : BlockShape md) (mi : Nat) (isRec : Bool) : IndCaps md :=
  let ms := p.members.getD mi default
  let names := blockMemberNamesFO p.members
  match ms.ctors with
  | [] => { all := names, nparams := p.nP, ctors := [] }
  | c :: rest =>
    match rest with
    | [] =>
      { eta := Nat.beq ms.nIdx 0 && !p.isProp && !isRec
        etaCtor := some c.1.name
        etaParams := p.nP
        etaFields := c.2
        unitlike := Nat.beq ms.nIdx 0 && Nat.beq c.2 0 && !isRec
        unitParams := p.nP
        ruleK := Nat.beq p.members.length 1 && Nat.beq c.2 0 && p.isProp
        sortZ := Level.zeronessOf p.resSort
        all := names
        nparams := p.nP
        ctors := [c.1.name] }
    | _ :: _ =>
      { all := names, nparams := p.nP, ctors := ctorNamesFO (c :: rest) }

/-- First-order `ms.ctors.any fun c => c.1.type.piDomsMentionAny names`. -/
def anyCtorRawRecFO (names : List (Key md)) : List (ConstantVal md × Nat) → Bool
  | [] => false
  | c :: rest => piDomsMentionAnyFO names c.1.type || anyCtorRawRecFO names rest

/-- First-order `members.any fun ms => ...` in `blockRawRec`. -/
def anyMemberRawRecFO (names : List (Key md)) : List (MemberShape md) → Bool
  | [] => false
  | ms :: rest => anyCtorRawRecFO names ms.ctors || anyMemberRawRecFO names rest

/-- First-order `blockRawRec`. -/
@[inline] def blockRawRecFO (p : BlockParts md) : Bool :=
  anyMemberRawRecFO (blockMemberNamesFO p.members) p.members

/-- Concrete first-order `checkBlockTele` over `trie`. -/
def checkBlockTeleFast (trie : FinalTrie md) (nP : Nat) (ms : MemberShape md)
    (natOps : Bool := true) : SilentM md (ConstantVal md × Level) :=
  match checkConstantValFast trie ms.cvT natOps with
  | .error _ => .error ()
  | .ok cvTa₀ =>
    match checkSumTeleFast trie ms.cvT (nP + ms.nIdx) cvTa₀ natOps with
    | .error _ => .error ()
    | .ok (cvTa, s) =>
      match stripPisFO (nP + ms.nIdx) cvTa.type with
      | none => .error ()
      | some (_, tbody) =>
        if exprEqFO tbody (.sort s) then .ok (cvTa, s) else .error ()

/-- Concrete first-order `checkBlockTeles` over `trie`. -/
def checkBlockTelesFast (trie : FinalTrie md) (nP : Nat) (natOps : Bool := true) :
    List (MemberShape md) → SilentM md (List (ConstantVal md × Level))
  | [] => .ok []
  | ms :: rest =>
    match checkBlockTeleFast trie nP ms natOps with
    | .error _ => .error ()
    | .ok r =>
      match checkBlockTelesFast trie nP natOps rest with
      | .error _ => .error ()
      | .ok rs => .ok (r :: rs)

/-- Concrete first-order `checkBlockAgree` over `trie`. -/
def checkBlockAgreeFast (trie : FinalTrie md) (nP : Nat) (cvTa0 : ConstantVal md) (s0 : Level)
    (natOps : Bool := true) : List (ConstantVal md × Level) → SilentM md Unit
  | [] => .ok ()
  | (cvTa, s) :: rest =>
    match openPisAtFvarsFO nP cvTa0.type 0 with
    | none => .error ()
    | some tq0 =>
      match openPisAtFvarsFO nP cvTa.type 0 with
      | none => .error ()
      | some tq =>
        if !Nat.beq tq.1.length tq0.1.length then .error ()
        else
          match checkStructDomsAtFast trie 0 tq.1 (mapFvarTypeD tq0.1) natOps nP with
          | .error _ => .error ()
          | .ok _ =>
            match levelIsEquivFO s s0 with
            | none => .error ()
            | some ok =>
              if ok then checkBlockAgreeFast trie nP cvTa0 s0 natOps rest
              else .error ()

/-- First-order `consBlockInds` using `blockCapsAtFO`. -/
def consBlockIndsFO (p₁ : BlockShape md) (isRec : Bool) :
    List (ConstantVal md) → Nat → Env md → Env md
  | [], _, env => env
  | cvTa :: rest, i, env =>
    consBlockIndsFO p₁ isRec rest (i + 1) ⟨.indInfo cvTa (blockCapsAtFO p₁ i isRec) :: env.consts⟩

/-- First-order `cvs.map (·.1)` on `List (ConstantVal md × Level)`. -/
def mapCVPairFstFO : List (ConstantVal md × Level) → List (ConstantVal md)
  | [] => []
  | p :: rest => p.1 :: mapCVPairFstFO rest

/-- Concrete first-order `checkBlockInds`. -/
def checkBlockIndsFast (env : Env md) (trie : FinalTrie md) (p : BlockParts md) (isRec : Bool)
    (natOps : Bool := true) :
    SilentM md (Env md × List (ConstantVal md) × BlockShape md) :=
  match p.members with
  | [] => .error ()
  | ms0 :: rest =>
    match checkBlockTeleFast trie p.nP ms0 natOps with
    | .error _ => .error ()
    | .ok (cvTa0, s0) =>
      match checkBlockTelesFast trie p.nP natOps rest with
      | .error _ => .error ()
      | .ok cvs =>
        match checkBlockAgreeFast trie p.nP cvTa0 s0 natOps cvs with
        | .error _ => .error ()
        | .ok _ =>
          let p₁ := blockWithSortFO p.toBlockShape s0
          let cvTas := cvTa0 :: mapCVPairFstFO cvs
          .ok (consBlockIndsFO p₁ isRec cvTas 0 env, cvTas, p₁)

/-- Concrete first-order `checkBlockFieldSorts` over `trie`. -/
def checkBlockFieldSortsFast (trie : FinalTrie md) (isProp : Bool) (s : Level) (nP : Nat)
    (fvs idxArgs : List (Expr md)) (natOps : Bool := true) :
    Nat → SilentM md (List Level × Bool)
  | 0 => .ok ([], true)
  | j + 1 =>
    match fvs[j]? with
    | none => .error ()
    | some fv =>
      match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) (nP + j) (fvarTypeDFO fv) with
      | .error _ => .error ()
      | .ok ty =>
        match ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) (nP + j) ty with
        | .error _ => .error ()
        | .ok u =>
          if !isProp then
            match Level.leqPure fastCheckFuel u s with
            | none => .error ()
            | some ok =>
              if !ok then .error ()
              else
                let subHere := levelIsZeroFO u || exprListContainsFO idxArgs fv
                match checkBlockFieldSortsFast trie isProp s nP fvs idxArgs natOps j with
                | .error _ => .error ()
                | .ok (rest, restSub) => .ok (rest ++ [u], restSub && subHere)
          else
            let subHere := levelIsZeroFO u || exprListContainsFO idxArgs fv
            match checkBlockFieldSortsFast trie isProp s nP fvs idxArgs natOps j with
            | .error _ => .error ()
            | .ok (rest, restSub) => .ok (rest ++ [u], restSub && subHere)

/-- First-order `idxArgs.all (fun e => e.constsResolve env₀ && e.memberFree memberNames)` via `trie₀`. -/
def allIdxArgsOkIdx (trie₀ : FinalTrie md) (memberNames : List (Key md)) :
    List (Expr md) → Bool
  | [] => true
  | e :: rest =>
    constsResolveIdx trie₀ 0 e && memberFreeFO memberNames e &&
    allIdxArgsOkIdx trie₀ memberNames rest

/-- Concrete first-order `checkBlockCtor` over `(trie₀, trie₁)`. -/
def checkBlockCtorFast (trie₀ trie₁ : FinalTrie md) (p : BlockShape md)
    (ms : MemberShape md) (cvTa cvC : ConstantVal md) (nF : Nat) (natOps : Bool := true) :
    SilentM md (ConstantVal md × List Level × Bool) :=
  let lps := blockLpsFO p
  let memberNames := blockMemberNamesFO p.members
  match checkConstantValFast trie₁ cvC natOps with
  | .error _ => .error ()
  | .ok cvCa =>
    match stripPisFO (p.nP + nF) cvCa.type with
    | none => .error ()
    | some (_, cbody) =>
      if !structCtorResidOkFO ms.cvT.name lps p.nP nF ms.nIdx cbody then .error ()
      else
        match openPisAtFvarsFO p.nP cvCa.type 0 with
        | none => .error ()
        | some cq =>
          match openPisAtFvarsFO p.nP cvTa.type 0 with
          | none => .error ()
          | some tq =>
            match checkStructDomsAtFast trie₁ 0 cq.1 (mapFvarTypeD tq.1) natOps p.nP with
            | .error _ => .error ()
            | .ok _ =>
              match openPisAtFvarsFO nF cq.2 p.nP with
              | none => .error ()
              | some xq =>
                let rArgs := xq.2.getAppArgsFast
                if !(exprEqFO xq.2.getAppFn (.const ms.cvT.name (levelParamsToLevels lps)) &&
                    exprListEqFO (rArgs.take p.nP) cq.1 &&
                    Nat.beq rArgs.length (p.nP + ms.nIdx)) then .error ()
                else if !allFvarTypeDResolveIdx trie₁ xq.1 then .error ()
                else
                  let idxArgs := rArgs.drop p.nP
                  if !allIdxArgsOkIdx trie₀ memberNames idxArgs then .error ()
                  else
                    match checkBlockFieldSortsFast trie₁ p.isProp p.resSort p.nP
                        xq.1 idxArgs natOps nF with
                    | .error _ => .error ()
                    | .ok (sorts, ctorSub) => .ok (cvCa, sorts, ctorSub)

/-- Concrete first-order `checkBlockMemberCtors`. -/
def checkBlockMemberCtorsFast (trie₀ trie₁ : FinalTrie md) (p : BlockShape md)
    (ms : MemberShape md) (cvTa : ConstantVal md) (natOps : Bool := true) :
    List (ConstantVal md × Nat) →
      SilentM md (List (ConstantVal md × Nat) × List (List Level) × Bool)
  | [] => .ok ([], [], true)
  | c :: cs =>
    match checkBlockCtorFast trie₀ trie₁ p ms cvTa c.1 c.2 natOps with
    | .error _ => .error ()
    | .ok (cvCa, sorts, sub) =>
      match checkBlockMemberCtorsFast trie₀ trie₁ p ms cvTa natOps cs with
      | .error _ => .error ()
      | .ok (rest, srest, subRest) =>
        .ok ((cvCa, c.2) :: rest, sorts :: srest, sub && subRest)

/-- Concrete first-order `checkBlockCtors` (walks `members` and `cvTas` directly, no `.zip`). -/
def checkBlockCtorsFast (trie₀ trie₁ : FinalTrie md) (p : BlockShape md)
    (natOps : Bool := true) :
    List (MemberShape md) → List (ConstantVal md) →
      SilentM md (List (List (ConstantVal md × Nat)) × List (List (List Level)) × Bool)
  | [], _ => .ok ([], [], true)
  | ms :: restM, cvTas =>
    match cvTas with
    | [] => .ok ([], [], true)
    | cvTa :: restC =>
      match checkBlockMemberCtorsFast trie₀ trie₁ p ms cvTa natOps ms.ctors with
      | .error _ => .error ()
      | .ok (ctorsA, sortss, sub) =>
        match checkBlockCtorsFast trie₀ trie₁ p natOps restM restC with
        | .error _ => .error ()
        | .ok (restCtors, restSorts, restSub) =>
          .ok (ctorsA :: restCtors, sortss :: restSorts, sub && restSub)

/-- Concrete first-order `checkAbsCtorSorts`. -/
def checkAbsCtorSortsFast (ctx : NestCtxFO md) (natOps : Bool := true) :
    List (ConstantVal md × Nat) → List (List NestFieldKind × Expr md) → SilentM md Unit
  | [], _ => .ok ()
  | c :: cs, os =>
    match os with
    | [] => .ok ()
    | o :: os' =>
      if !exprAllLevelParamsDefinedFO ctx.lps o.2 then .error ()
      else
        match openPisAtFvarsFO c.2 o.2 (ctx.hiAt 0) with
        | none => .error ()
        | some xq =>
          match checkStructFieldSortsIFast ctx.trie (levelIsZeroFO ctx.sort) false
              ctx.sort (ctx.hiAt 0) xq.1 [] natOps c.2 with
          | .error _ => .error ()
          | .ok _ => checkAbsCtorSortsFast ctx natOps cs os'

/-- Concrete first-order `checkAbsCtorSortsAll`. -/
def checkAbsCtorSortsAllFast (ctx : NestCtxFO md) (natOps : Bool := true) :
    List (List (ConstantVal md × Nat)) → List (List (List NestFieldKind × Expr md)) → SilentM md Unit
  | [], _ => .ok ()
  | cs :: css, oss =>
    match oss with
    | [] => .ok ()
    | os :: oss' =>
      match checkAbsCtorSortsFast ctx natOps cs os with
      | .error _ => .error ()
      | .ok _ => checkAbsCtorSortsAllFast ctx natOps css oss'

/-- Concrete first-order `blockNestCtx` over `FinalTrie`. -/
def blockNestCtxFO (p : BlockShape md) (cvTas : List (ConstantVal md)) (trie : FinalTrie md) :
    SilentM md (NestCtxFO md × List (Expr md)) :=
  match cvTas with
  | [] => .error ()
  | cvTa0 :: _ =>
    match openPisAtFvarsFO p.nP cvTa0.type 0 with
    | none => .error ()
    | some pq =>
      let ctx : NestCtxFO md :=
        ⟨blockMemberNamesFO p.members, blockLpsFO p, p.nP, blockNIdxsFO p.members,
         pq.1, p.resSort, trie⟩
      match nestHolesFO ctx with
      | none => .error ()
      | some holes => .ok (ctx, holes)

/-- First-order `p.members.map (·.ctors)`. -/
def mapMemberCtorsFO : List (MemberShape md) → List (List (ConstantVal md × Nat))
  | [] => []
  | ms :: rest => ms.ctors :: mapMemberCtorsFO rest

/-- First-order `os.map (·.1)` for positivity outputs. -/
def mapOutKinds1FO : List (List NestFieldKind × Expr md) → List (List NestFieldKind)
  | [] => []
  | o :: rest => o.1 :: mapOutKinds1FO rest

/-- First-order `outs.map (·.map (·.1))`. -/
def mapOutKindsFO : List (List (List NestFieldKind × Expr md)) → List (List (List NestFieldKind))
  | [] => []
  | os :: rest => mapOutKinds1FO os :: mapOutKindsFO rest

/-- First-order `os.map (·.2)` for positivity outputs. -/
def mapOutNfs1FO : List (List NestFieldKind × Expr md) → List (Expr md)
  | [] => []
  | o :: rest => o.2 :: mapOutNfs1FO rest

/-- First-order `outs.map (·.map (·.2))`. -/
def mapOutNfsFO : List (List (List NestFieldKind × Expr md)) → List (List (Expr md))
  | [] => []
  | os :: rest => mapOutNfs1FO os :: mapOutNfsFO rest

/-- Concrete first-order `checkBlockPositivity`. -/
def checkBlockPositivityFast (trie₁ : FinalTrie md) (p : BlockParts md)
    (cvTas : List (ConstantVal md)) (ctorsAs : List (List (ConstantVal md × Nat)))
    (natOps : Bool := true) :
    SilentM md (List (List (List NestFieldKind)) × List (List (Expr md)) × NestStateFO md) :=
  match blockNestCtxFO p.toBlockShape cvTas trie₁ with
  | .error _ => .error ()
  | .ok (ctx, holes) =>
    match nestUniformFO ctx (mapMemberCtorsFO p.members) with
    | .error _ => .error ()
    | .ok _ =>
      match nestUniformFO ctx ctorsAs with
      | .error _ => .error ()
      | .ok _ =>
        match nestRootFO ctx natOps holes ctorsAs {} with
        | .error _ => .error ()
        | .ok (outs, st) =>
          match checkAbsCtorSortsAllFast ctx natOps ctorsAs outs with
          | .error _ => .error ()
          | .ok _ => .ok (mapOutKindsFO outs, mapOutNfsFO outs, st)

/-- Concrete first-order `checkBlockIdxSorts` (walks `members` and `cvTas` directly). -/
def checkBlockIdxSortsFast (trie₁ : FinalTrie md) (p : BlockShape md)
    (natOps : Bool := true) :
    List (MemberShape md) → List (ConstantVal md) → SilentM md (List (List Level))
  | [], _ => .ok []
  | ms :: restM, cvTas =>
    match cvTas with
    | [] => .ok []
    | cvTa :: restC =>
      match openPisAtFvarsFO (p.nP + ms.nIdx) cvTa.type 0 with
      | none => .error ()
      | some tq =>
        match checkStructFieldSortsIFast trie₁ true false p.resSort p.nP (tq.1.drop p.nP) []
            natOps ms.nIdx with
        | .error _ => .error ()
        | .ok isorts =>
          match checkBlockIdxSortsFast trie₁ p natOps restM restC with
          | .error _ => .error ()
          | .ok rest => .ok (isorts :: rest)

/-! ## Section 8: First-order `RecCheck` -/

/-- First-order `targetAbs` (= `targetAbsMemo`, zero `HashMap`). -/
def targetAbsFO (names : List (Key md)) (lvls : List Level) (holes : List (Expr md)) :
    Expr md → Expr md
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i ty
  | .sort u => .sort u
  | .lit l => .lit l
  | .const n us =>
    let e : Expr md := .const n us
    if levelListEqFO us lvls then
      match keyListFindIdxFO n 0 names with
      | some t => holes.getD t e
      | none => e
    else e
  | .app a b => .app (targetAbsFO names lvls holes a) (targetAbsFO names lvls holes b)
  | .lam ty body bm =>
    .lam (targetAbsFO names lvls holes ty) (targetAbsFO names lvls holes body) bm
  | .forallE ty body bm =>
    .forallE (targetAbsFO names lvls holes ty) (targetAbsFO names lvls holes body) bm
  | .letE ty v body lm =>
    .letE (targetAbsFO names lvls holes ty) (targetAbsFO names lvls holes v)
      (targetAbsFO names lvls holes body) lm
  | .proj s i sub => .proj s i (targetAbsFO names lvls holes sub)

/-- First-order `targetHoles`. -/
def targetHolesGoFO (base : Nat) : Nat → List (Expr md) → List (Expr md)
  | _, [] => []
  | t, ty :: rest => .fvar (base + t) ty :: targetHolesGoFO base (t + 1) rest

/-- First-order `targetCanonParams` (via `replaceFVarsTableFO 0 params`). -/
@[inline] def targetCanonParamsFO (params : List (Expr md)) (e : Expr md) : Expr md :=
  replaceFVarsTableFO 0 params e

/-- Concrete first-order `targetLevelsEquiv` (returning `Option Bool`; `none` = fuel error). -/
def targetLevelsEquivFO : List Level → List Level → Option Bool
  | [], ys =>
    match ys with
    | [] => some true
    | _ :: _ => some false
  | u :: us, ys =>
    match ys with
    | [] => some false
    | v :: vs =>
      match levelIsEquivFO u v with
      | none => none
      | some b => if b then targetLevelsEquivFO us vs else some false

/-- Concrete first-order `targetParamsDefEq`. -/
def targetParamsDefEqFast (trie : FinalTrie md) (memberNames : List (Key md))
    (blockLvls : List Level) (k : Nat) (formerTys : List (Expr md)) (dep : Nat)
    (natOps : Bool := true) : List (Expr md) → List (Expr md) → SilentM md Bool
  | [], ys =>
    match ys with
    | [] => .ok true
    | _ :: _ => .ok false
  | x :: xs, ys =>
    match ys with
    | [] => .ok false
    | y :: ys' =>
      let holes := targetHolesGoFO dep 0 formerTys
      let ax := targetAbsFO memberNames blockLvls holes x
      let ay := targetAbsFO memberNames blockLvls holes y
      match isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) (dep + k) ax ay with
      | .error _ => .error ()
      | .ok ok =>
        if ok then targetParamsDefEqFast trie memberNames blockLvls k formerTys dep natOps xs ys'
        else .ok false

/-- Concrete first-order `targetClassMatch`. -/
def targetClassMatchFast (trie : FinalTrie md) (memberNames : List (Key md))
    (blockLvls : List Level) (k : Nat) (formerTys pfvs : List (Expr md))
    (lvls₁ : List Level) (ds₁ : List (Expr md)) (lvls₂ : List Level) (ds₂ : List (Expr md))
    (natOps : Bool := true) : SilentM md Bool :=
  match targetLevelsEquivFO lvls₁ lvls₂ with
  | none => .error ()
  | some ok =>
    if ok then
      targetParamsDefEqFast trie memberNames blockLvls k formerTys pfvs.length natOps
        ds₁ (mapReplaceFVarsTableFO 0 pfvs ds₂)
    else .ok false

/-- First-order `ctors.any (·.1.name == target)`. -/
def anyCtorNameEqFO (target : Key md) : List (ConstantVal md × Nat) → Bool
  | [] => false
  | c :: rest => keyEqFO c.1.name target || anyCtorNameEqFO target rest

/-- Concrete first-order `targetMajorNfs`. -/
def targetMajorNfsFast (trie : FinalTrie md) (memberNames : List (Key md))
    (blockLvls : List Level) (k : Nat) (formerTys pfvs : List (Expr md))
    (lvls : List Level) (ds : List (Expr md)) (ctors : List (ConstantVal md × Nat))
    (natOps : Bool := true) : List (NestCtorNf md) → SilentM md (List (NestCtorNf md))
  | [] => .ok []
  | e :: es =>
    if anyCtorNameEqFO e.ctor ctors then
      match targetClassMatchFast trie memberNames blockLvls k formerTys pfvs
          lvls ds e.lvls e.ds natOps with
      | .error _ => .error ()
      | .ok hit =>
        match targetMajorNfsFast trie memberNames blockLvls k formerTys pfvs
            lvls ds ctors natOps es with
        | .error _ => .error ()
        | .ok rest => .ok (if hit then e :: rest else rest)
    else
      targetMajorNfsFast trie memberNames blockLvls k formerTys pfvs lvls ds ctors natOps es

/-- Concrete first-order `targetOutsideInst` over `FinalTrie`. -/
def targetOutsideInstIdx (trie : FinalTrie md) (I : Key md) (us : List Level)
    (ds : List (Expr md)) : SilentM md (Nat × Level) :=
  match indexedFind? trie 0 I with
  | none => .error ()
  | some ci =>
    match ci with
    | .indInfo cvI _ =>
      if !Nat.beq us.length cvI.levelParams.length then .error ()
      else if (stripPisFO ds.length cvI.type).isNone then .error ()
      else
        match instPisWithFO ds (exprInstLevelParamsFO cvI.levelParams us cvI.type) with
        | none => .error ()
        | some ty =>
          let pb := piBindersFO ty
          match pb.2 with
          | .sort s => .ok (pb.1.length, s)
          | .bvar _ => .error () | .fvar _ _ => .error () | .const _ _ => .error ()
          | .app _ _ => .error () | .lam _ _ _ => .error () | .forallE _ _ _ => .error ()
          | .letE _ _ _ _ => .error () | .lit _ => .error () | .proj _ _ _ => .error ()
    | .axiomInfo _ => .error () | .defnInfo _ _ _ => .error () | .thmInfo _ _ => .error ()
    | .ctorInfo _ _ _ => .error () | .recInfo _ _ _ _ => .error () | .projInfo _ => .error ()

/-- First-order `ds.any (fun x => x.nestOcc names 0 0)`. -/
def anyNestOccZeroFO (names : List (Key md)) : List (Expr md) → Bool
  | [] => false
  | x :: rest => nestOccFO names 0 0 x || anyNestOccZeroFO names rest

/-- Concrete first-order `targetMajorOf` over `FinalTrie`. -/
def targetMajorOfIdx (trie : FinalTrie md) (p : BlockShape md)
    (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs fvs : List (Expr md))
    (mty : Expr md) : SilentM md (TargetMajor md) :=
  let args := mty.getAppArgsFast
  let memberNames := blockMemberNamesFO p.members
  match mty.getAppFn with
  | .const I us =>
    match keyListFindIdxFO I 0 memberNames with
    | some t =>
      match p.members[t]? with
      | none => .error ()
      | some ms =>
        match ctorsAs[t]? with
        | none => .error ()
        | some ctorsA =>
          if levelListEqFO us (levelParamsToLevels (blockLpsFO p)) &&
              exprListEqFO (args.take p.nP) (fvs.take p.nP) then
            .ok { ind := I, lvls := us, ds := fvs.take p.nP, nPc := p.nP, nIdx := ms.nIdx,
                  ctors := ctorsA, member := some t, pfvs := pfvs }
          else .error ()
    | none =>
      if keyEqFO I quotName then .error ()
      else
        match nestContainerIdx trie I with
        | none => .error ()
        | some (nPc, ctors) =>
          let ds := args.take nPc
          if !(Nat.beq ds.length nPc && allBvarZeroFvarLeFO p.nP ds) then .error ()
          else if !anyNestOccZeroFO memberNames ds then .error ()
          else
            match targetOutsideInstIdx trie I us ds with
            | .error _ => .error ()
            | .ok (nIdx, sI) =>
              match levelIsEquivFO sI p.resSort with
              | none => .error ()
              | some ok =>
                if ok then
                  .ok { ind := I, lvls := us, ds := ds, nPc := nPc, nIdx := nIdx, ctors := ctors,
                        member := none, pfvs := pfvs }
                else .error ()
  | .bvar _ => .error () | .fvar _ _ => .error () | .sort _ => .error () | .app _ _ => .error ()
  | .lam _ _ _ => .error () | .forallE _ _ _ => .error () | .letE _ _ _ _ => .error ()
  | .lit _ => .error () | .proj _ _ _ => .error ()

/-- Concrete first-order `targetPinTys`. -/
def targetPinTysFast (trie : FinalTrie md) (d : Nat) (natOps : Bool := true) :
    List (Expr md) → SilentM md Unit
  | [] => .ok ()
  | x :: xs =>
    match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) d x with
    | .error _ => .error ()
    | .ok _ => targetPinTysFast trie d natOps xs

/-- Concrete first-order `targetMajorPins`. -/
def targetMajorPinsFast (trie : FinalTrie md) (rP : Nat) (M : TargetMajor md)
    (natOps : Bool := true) : SilentM md Unit :=
  match M.member with
  | some _ => .ok ()
  | none =>
    match targetPinTysFast trie rP natOps M.ds with
    | .error _ => .error ()
    | .ok _ =>
      match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) rP
          (Expr.mkAppN (.const M.ind M.lvls) M.ds) with
      | .error _ => .error ()
      | .ok _ => .ok ()

/-- First-order `recs.map (·.cvR.name)`. -/
def mapRecNamesFO : List (RecShape md) → List (Key md)
  | [] => []
  | rc :: rest => rc.cvR.name :: mapRecNamesFO rest

/-- First-order `cs.map (·.1.name)` on `List (ConstantVal md × Nat × Nat)`. -/
def mapRawCtorNamesFO : List (ConstantVal md × Nat × Nat) → List (Key md)
  | [] => []
  | c :: rest => c.1.name :: mapRawCtorNamesFO rest

/-- Concrete first-order `targetRecPins`. -/
def targetRecPinsFO (p : BlockShape md) (block : List (ConstantInfo md)) : SilentM md Unit :=
  if !blockRecLpsOkFO p then .error ()
  else if !blockRecNamesUnreservedFO p then .error ()
  else if !keysNodupFO (mapRecNamesFO p.recs) then .error ()
  else
    match blockSplitFO block with
    | none => .error ()
    | some (cvTs, cs, rs) =>
      if Nat.beq cvTs.length p.members.length &&
          Nat.beq rs.length p.recs.length &&
          keyListEqFO (mapCtorNames (blockAllCtorsFO p.members)) (mapRawCtorNamesFO cs) then
        .ok ()
      else .error ()

/-- First-order `targetCtorAt`. -/
def targetCtorAtFO (M : TargetMajor md) (c : ConstantVal md) : Expr md :=
  match M.member with
  | some _ => c.type
  | none => exprInstLevelParamsFO c.levelParams M.lvls c.type

/-- First-order pairwise equality of binder telescopes after `eraseFvarTypesFO`. -/
def binderListEraseEqFO : List (Expr md × BinderMeta) → List (Expr md × BinderMeta) → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: ys' =>
      exprEqFO (eraseFvarTypesFO x.1) (eraseFvarTypesFO y.1) &&
      binderMetaEqFO x.2 y.2 &&
      binderListEraseEqFO xs ys'

/-- First-order pairwise equality of expression lists after `eraseFvarTypesFO`. -/
def exprListEraseEqFO : List (Expr md) → List (Expr md) → Bool
  | [], ys =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xs, ys =>
    match ys with
    | [] => false
    | y :: ys' =>
      exprEqFO (eraseFvarTypesFO x) (eraseFvarTypesFO y) && exprListEraseEqFO xs ys'

/-- Concrete first-order `targetK53`. -/
def targetK53Fast (trie : FinalTrie md) (memberNames : List (Key md))
    (blockLvls : List Level) (k : Nat) (formerTys : List (Expr md)) (Mc : TargetMajor md)
    (tele : List (Expr md × BinderMeta)) (majDom f : Expr md) (natOps : Bool := true) :
    SilentM md Bool :=
  match stripPisFO tele.length f with
  | none => .ok false
  | some (teleW, leafW) =>
    if !binderListEraseEqFO teleW tele then .ok false
    else
      match leafW.getAppFn with
      | .const I' us' =>
        match majDom.getAppFn with
        | .const I _ =>
          let lwArgs := leafW.getAppArgsFast
          let mdArgs := majDom.getAppArgsFast
          if keyEqFO I' I && Nat.beq lwArgs.length mdArgs.length &&
              exprListEraseEqFO (lwArgs.drop Mc.nPc) (mdArgs.drop Mc.nPc) &&
              nestOccFO memberNames 0 0 (Expr.mkAppN (.const I' us') (lwArgs.take Mc.nPc)) then
            targetClassMatchFast trie memberNames blockLvls k formerTys Mc.pfvs
              Mc.lvls Mc.ds us' (lwArgs.take Mc.nPc) natOps
          else .ok false
        | .bvar _ => .ok false | .fvar _ _ => .ok false | .sort _ => .ok false
        | .app _ _ => .ok false | .lam _ _ _ => .ok false | .forallE _ _ _ => .ok false
        | .letE _ _ _ _ => .ok false | .lit _ => .ok false | .proj _ _ _ => .ok false
      | .bvar _ => .ok false | .fvar _ _ => .ok false | .sort _ => .ok false
      | .app _ _ => .ok false | .lam _ _ _ => .ok false | .forallE _ _ _ => .ok false
      | .letE _ _ _ _ => .ok false | .lit _ => .ok false | .proj _ _ _ => .ok false

/-- First-order `targetPiDomsWith` (single-scrutinee `List` then 10-ctor `Expr`). -/
def targetPiDomsWithFO : List (Expr md) → Expr md → Option (List (Expr md))
  | [], _ => some []
  | x :: xs, e =>
    match e with
    | .forallE d b _ =>
      match targetPiDomsWithFO xs (instantiate1FO b x 0) with
      | none => none
      | some ds => some (d :: ds)
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none

/-- First-order `nestedRuleSyn` over `FinalTrie`. -/
def nestedRuleSynIdx (trie : FinalTrie md) (lps : List LevelParam) (tyA : Expr md)
    (mI rP cnP : Nat) : Option (List Level × List (Expr md)) :=
  if Nat.ble rP mI then
    match stripPisFO mI tyA with
    | none => none
    | some p =>
      match p.2 with
      | .forallE dom _ _ =>
        match dom.getAppFn with
        | .const _D lvls =>
          let args := dom.getAppArgsFast
          let k := mI - rP
          let pins := mapLowerBVarsFO k 0 (args.take cnP)
          if Nat.beq args.length (cnP + k) &&
              exprListEqFO (args.take cnP) (mapLiftLooseBVars k 0 pins) &&
              exprListEqFO (args.drop cnP) (mkBVarDesc k) &&
              allNestedPinsOkIdx trie rP lps pins &&
              allLevelsParamsDefined lps lvls then
            some (lvls, pins)
          else none
        | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
        | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
        | .lit _ => none | .proj _ _ _ => none
      | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
      | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none
      | .lit _ => none | .proj _ _ _ => none
  else none

/-- First-order `auxRuleFireR` over `FinalTrie`. -/
def auxRuleFireRIdx (trie : FinalTrie md) (cv : ConstantVal md) (mI rP nPc : Nat) :
    RecRuleFire md :=
  match nestedRuleSynIdx trie cv.levelParams cv.type mI rP nPc with
  | some (lvls, pins) => .nested lvls pins
  | none => .inert

/-- First-order `rules.map fun rl => { rl with fire := fire, k := false }`. -/
def mapAuxRecRulesFO (fire : RecRuleFire md) : List (RecRule md) → List (RecRule md)
  | [] => []
  | rl :: rest => { rl with fire := fire, k := false } :: mapAuxRecRulesFO fire rest

/-- First-order `tgtStoredRules` over `FinalTrie`. -/
def tgtStoredRulesIdx (trie : FinalTrie md) (cv : ConstantVal md) (mI rP : Nat)
    (M : TargetMajor md) (rhss : List (Expr md)) : List (RecRule md) :=
  let rules := sumRulesIdx trie cv.name M.nPc mI rP cv.type M.ctors rhss
  match M.member with
  | none => mapAuxRecRulesFO (auxRuleFireRIdx trie cv mI rP M.nPc) rules
  | some _ => rules

/-- First-order `p.recs.any (fun rc => !(rc.tgt < k))`. -/
def anyRecOutsideFO (k : Nat) : List (RecShape md) → Bool
  | [] => false
  | rc :: rest => !Nat.blt rc.tgt k || anyRecOutsideFO k rest

/-- First-order `blockNestedBit`. -/
@[inline] def blockNestedBitFO (p : BlockShape md) (kinds : List (List (List NestFieldKind))) : Bool :=
  !nestKindsFlatFO kinds || anyRecOutsideFO p.members.length p.recs

/-- First-order bare-recursor overlay onto `FinalTrie` (mirrors `classFeR`'s `cvGs.zip recCls`). -/
def consBlockRecsBareTrieFO (p : BlockShape md) :
    Nat → List (ConstantVal md) → List Nat → FinalTrie md → FinalTrie md
  | _, [], _, trie => trie
  | m, cvRa :: restC, recCls, trie =>
    match recCls with
    | [] => trie
    | _ :: restR =>
      consBlockRecsBareTrieFO p (m + 1) restC restR
        (trie.overlay (.recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m) []))

/-- First-order `consBlockRecsT` over `FinalTrie`. -/
def consBlockRecsTIdx (trie : FinalTrie md) (p : BlockShape md) :
    Nat → List (ConstantVal md × TargetMajor md × List (Expr md)) → Env md → Env md
  | _, [], env => env
  | m, (cv, M, rhss) :: rest, env =>
    consBlockRecsTIdx trie p (m + 1) rest
      ⟨.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
        (tgtStoredRulesIdx trie cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss) :: env.consts⟩

/-! ## Section 9: First-order `GenRec` (including all 4 audit fixes) -/

/-- First-order `xs.map classBinder`. -/
def mapClassBinderFO : List (Expr md) → List (Expr md × BinderMeta)
  | [] => []
  | x :: rest => (fvarTypeDFO x, default) :: mapClassBinderFO rest

/-- First-order `xs.map (fun x => (x.fvarTypeD, bm))`. -/
def mapGenBinderFO (bm : BinderMeta) : List (Expr md) → List (Expr md × BinderMeta)
  | [] => []
  | x :: rest => (fvarTypeDFO x, bm) :: mapGenBinderFO bm rest

/-- First-order `ClassGen.bm`. -/
@[inline] def classGenBmFO (g : ClassGen md) : BinderMeta :=
  { pw := Level.zeronessOf g.elim }

/-- First-order `ClassGen.slotVar`. -/
@[inline] def classGenSlotVarFO (g : ClassGen md) (s : Nat) : Expr md :=
  .fvar (g.nP + s) (.sort .zero)

/-- First-order `ClassGen.motVar`. -/
@[inline] def classGenMotVarFO (g : ClassGen md) (c : Nat) : Expr md :=
  classGenSlotVarFO g (match classReadMotiveSlotGoFO 0 g.slots c with | some s => s | none => 0)

/-- First-order `ClassGen.major`. -/
def classGenMajorFO (g : ClassGen md) (c d : Nat) : Option (List (Expr md) × Expr md) :=
  let ci := g.cls.getD c default
  match instPisWithFO ci.ds (g.formerTys.getD c default) with
  | none => none
  | some ty =>
    match openPisAtFvarsFO ci.nIdx ty d with
    | none => none
    | some (ifs, _) => some (ifs, Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))

/-- First-order `ClassGen.motiveTy`. -/
def classGenMotiveTyFO (g : ClassGen md) (c d : Nat) : Option (Expr md) :=
  match classGenMajorFO g c d with
  | none => none
  | some (ifs, maj) =>
    some (closeTelescopeFO (mapClassBinderFO ifs) d (.forallE maj (.sort g.elim) default))

/-- First-order `ClassGen.ihParts`. -/
def classGenIhPartsFO (g : ClassGen md) (t tele : Nat) (w : Expr md) (d : Nat) :
    Option (List (Expr md) × List (Expr md)) :=
  match openPisAtFvarsFO tele w d with
  | none => none
  | some (xs, leaf) => some (xs, leaf.getAppArgsFast.drop (g.cls.getD t default).nPc)

/-- First-order accumulator for `recs` in `ClassGen.minorTy`. -/
def classGenMinorRecsAcc (kinds : List ClassField) :
    Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | 0, acc => acc
  | i + 1, acc =>
    match kinds.getD i .ordinary with
    | .recursive t tele => classGenMinorRecsAcc kinds i ((i, t, tele) :: acc)
    | .ordinary => classGenMinorRecsAcc kinds i acc

/-- First-order IH loop of `ClassGen.minorTy`. -/
def classGenMinorIhsFO (g : ClassGen md) (fvs ws : List (Expr md)) (d nF : Nat)
    (bm : BinderMeta) : Nat → List (Nat × Nat × Nat) → Option (List (Expr md × BinderMeta))
  | _, [] => some []
  | l, (i, t, tele) :: rest =>
    let e := d + nF + l
    match classGenIhPartsFO g t tele (ws.getD i default) e with
    | none => none
    | some (xs, idx) =>
      let ihTy := closeTelescopeFO (mapGenBinderFO bm xs) e
        (Expr.mkAppN (classGenMotVarFO g t) (idx ++ [Expr.mkAppN (fvs.getD i default) xs]))
      match classGenMinorIhsFO g fvs ws d nF bm (l + 1) rest with
      | none => none
      | some more => some ((ihTy, bm) :: more)

/-- First-order `ClassGen.minorTy`. -/
def classGenMinorTyFO (g : ClassGen md) (c : Nat) (x : ClassCtor md) (d : Nat) :
    Option (Expr md) :=
  let ci := g.cls.getD c default
  let bm := classGenBmFO g
  match openPisAtFvarsFO x.nF x.tyD d with
  | none => none
  | some (fvs, res) =>
    match targetPiDomsWithFO fvs x.tyN with
    | none => none
    | some ws =>
      let recs := classGenMinorRecsAcc x.kinds x.nF []
      match classGenMinorIhsFO g fvs ws d x.nF bm 0 recs with
      | none => none
      | some ihs =>
        let concl := Expr.mkAppN (classGenMotVarFO g c)
          (res.getAppArgsFast.drop ci.nPc ++
            [Expr.mkAppN (.const x.cv.name ci.lvls) (ci.ds ++ fvs)])
        some (closeTelescopeFO (mapGenBinderFO bm fvs ++ ihs) d concl)

/-- First-order `(g.ctors.getD c []).find? (·.cv.name == C)`. -/
def findClassCtorFO (C : Key md) : List (ClassCtor md) → Option (ClassCtor md)
  | [] => none
  | x :: rest => if keyEqFO x.cv.name C then some x else findClassCtorFO C rest

/-- First-order single-pass `slotBs` loop of `ClassGen.prefixBinders`. -/
def classGenPrefixSlotsFO (g : ClassGen md) (bm : BinderMeta) :
    Nat → Nat → List (ClassSlot md) → Option (List (Expr md × BinderMeta))
  | _, _, [] => some []
  | s, motCount, sl :: rest =>
    let d := g.nP + s
    match sl with
    | .motive _ =>
      match classGenMotiveTyFO g motCount d with
      | none => none
      | some mty =>
        match classGenPrefixSlotsFO g bm (s + 1) (motCount + 1) rest with
        | none => none
        | some more => some ((mty, bm) :: more)
    | .minor c C _ =>
      match findClassCtorFO C (g.ctors.getD c []) with
      | none => none
      | some x =>
        match classGenMinorTyFO g c x d with
        | none => none
        | some mty =>
          match classGenPrefixSlotsFO g bm (s + 1) motCount rest with
          | none => none
          | some more => some ((mty, bm) :: more)

/-- First-order `ClassGen.prefixBinders`. -/
def classGenPrefixBindersFO (g : ClassGen md) : Option (List (Expr md × BinderMeta)) :=
  let bm := classGenBmFO g
  match classGenPrefixSlotsFO g bm 0 0 g.slots with
  | none => none
  | some slotBs => some (mapGenBinderFO bm g.params ++ slotBs)

/-- First-order `classGenRecTy`. -/
def classGenRecTyFO (g : ClassGen md) (c : Nat) : Option (Expr md) :=
  let pre := g.pre
  let rP := pre.length
  let bm := classGenBmFO g
  match classGenMajorFO g c rP with
  | none => none
  | some (ifs, maj) =>
    let t : Expr md := .fvar (rP + ifs.length) maj
    some (closeTelescopeFO (pre ++ mapGenBinderFO bm ifs ++ [(maj, bm)]) 0
      (Expr.mkAppN (classGenMotVarFO g c) (ifs ++ [t])))

/-- First-order minor-slot lookup in `classGenRule`. -/
def findMinorSlotIdxFO (c : Nat) (C : Key md) : Nat → List (ClassSlot md) → Option Nat
  | _, [] => none
  | s, sl :: rest =>
    match sl with
    | .minor c' C' _ =>
      if Nat.beq c' c && keyEqFO C' C then some s else findMinorSlotIdxFO c C (s + 1) rest
    | .motive _ => findMinorSlotIdxFO c C (s + 1) rest

/-- First-order accumulator for `pvars` in `classGenRule`. -/
def mkClassPvarsAcc (g : ClassGen md) : Nat → List (Expr md) → List (Expr md)
  | 0, acc => acc
  | i + 1, acc =>
    let v := if Nat.blt i g.nP then g.params.getD i default else classGenSlotVarFO g (i - g.nP)
    mkClassPvarsAcc g i (v :: acc)

/-- First-order `classRecOf` loop. -/
def classRecOfGoFO (recCls : List Nat) (cvGs : List (ConstantVal md)) (t : Nat) :
    Nat → Nat → Option (Key md)
  | 0, _ => none
  | rem + 1, r =>
    if Nat.beq (recCls.getD r 0) t then some (cvGs.getD r default).name
    else classRecOfGoFO recCls cvGs t rem (r + 1)

/-- First-order `classRecOf`. -/
@[inline] def classRecOfFO (recCls : List Nat) (cvGs : List (ConstantVal md)) (t : Nat) :
    Option (Key md) :=
  classRecOfGoFO recCls cvGs t cvGs.length 0

/-- First-order `ihs` loop of `classGenRule`. -/
def classGenRuleIhsFO (g : ClassGen md) (recCls : List Nat) (cvGs : List (ConstantVal md))
    (rlvls : List Level) (rP nF : Nat) (bm : BinderMeta)
    (fvs ws pvars : List (Expr md)) (kinds : List ClassField) :
    Nat → Nat → Option (List (Expr md))
  | 0, _ => some []
  | rem + 1, i =>
    match kinds.getD i .ordinary with
    | .ordinary => classGenRuleIhsFO g recCls cvGs rlvls rP nF bm fvs ws pvars kinds rem (i + 1)
    | .recursive t tele =>
      let f := fvs.getD i default
      match classGenIhPartsFO g t tele (ws.getD i default) (rP + nF) with
      | none => none
      | some (xs, idx) =>
        match classRecOfFO recCls cvGs t with
        | none => none
        | some r =>
          let ih := closeLamsFO (mapGenBinderFO bm xs) (rP + nF)
            (Expr.mkAppN (.const r rlvls) (pvars ++ idx ++ [Expr.mkAppN f xs]))
          match classGenRuleIhsFO g recCls cvGs rlvls rP nF bm fvs ws pvars kinds rem (i + 1) with
          | none => none
          | some more => some (ih :: more)

/-- First-order `classGenRule` (specialized to `classRecOfFO`, zero function parameters). -/
def classGenRuleFO (g : ClassGen md) (recCls : List Nat) (cvGs : List (ConstantVal md))
    (rlvls : List Level) (c : Nat) (x : ClassCtor md) : Option (Expr md) :=
  let pre := g.pre
  let rP := pre.length
  let bm := classGenBmFO g
  match findMinorSlotIdxFO c x.cv.name 0 g.slots with
  | none => none
  | some s =>
    match openPisAtFvarsFO x.nF x.tyD rP with
    | none => none
    | some (fvs, _) =>
      match targetPiDomsWithFO fvs x.tyN with
      | none => none
      | some ws =>
        let pvars := mkClassPvarsAcc g rP []
        match classGenRuleIhsFO g recCls cvGs rlvls rP x.nF bm fvs ws pvars x.kinds x.nF 0 with
        | none => none
        | some ihs =>
          some (closeLamsFO (pre ++ mapGenBinderFO bm fvs) 0
            (Expr.mkAppN (classGenSlotVarFO g s) (fvs ++ ihs)))

/-- First-order hit collector for `classMinorSlot` (Audit Fix 2: unique minor slot). -/
def classMinorSlotHitsFO (c : Nat) (C : Key md) :
    Nat → List (ClassSlot md) → List (Nat × List (Nat × Nat))
  | _, [] => []
  | s, sl :: rest =>
    match sl with
    | .minor c' C' ihs =>
      if Nat.beq c' c && keyEqFO C' C then (s, ihs) :: classMinorSlotHitsFO c C (s + 1) rest
      else classMinorSlotHitsFO c C (s + 1) rest
    | .motive _ => classMinorSlotHitsFO c C (s + 1) rest

/-- Concrete first-order `classMinorSlot` (Audit Fix 2). -/
def classMinorSlotFO (rd : ClassRead md) (c : Nat) (C : Key md) :
    SilentM md (Nat × List (Nat × Nat)) :=
  match classMinorSlotHitsFO c C 0 rd.slots with
  | [] => .error ()
  | x :: rest =>
    match rest with
    | [] => .ok x
    | _ :: _ => .error ()

/-- First-order `ihs.filter (·.1 == i)`. -/
def filterIhsByFieldFO (i : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | q :: rest => if Nat.beq q.1 i then q :: filterIhsByFieldFO i rest else filterIhsByFieldFO i rest

/-- First-order `hits == [(i, t)]` (Audit Fix 3). -/
def isSingleIhHitFO (hits : List (Nat × Nat)) (i t : Nat) : Bool :=
  match hits with
  | [] => false
  | q :: rest =>
    match rest with
    | [] => Nat.beq q.1 i && Nat.beq q.2 t
    | _ :: _ => false

/-- Concrete first-order `classFieldsOf` (Audit Fix 3 + Gate G4). -/
def classFieldsOfFO (memberNames : List (Key md)) (blockLvls : List Level) (nP : Nat)
    (params : List (Expr md)) (auxList : List (AuxClassEntry md)) (ihs : List (Nat × Nat)) :
    Nat → List (Expr md) → SilentM md (List ClassField)
  | _, [] => .ok []
  | i, fv :: fvs =>
    let dom := fvarTypeDFO fv
    let pb := piBindersFO dom
    let tele := pb.1
    let leaf := pb.2
    let hits := filterIhsByFieldFO i ihs
    if !nestOccFO memberNames 0 0 dom then
      if !hits.isEmpty then .error ()
      else
        match classFieldsOfFO memberNames blockLvls nP params auxList ihs (i + 1) fvs with
        | .error _ => .error ()
        | .ok rest => .ok (.ordinary :: rest)
    else
      match leaf.getAppFn with
      | .const I us =>
        match auxTargetClassIdx?FO memberNames blockLvls nP params auxList I us
            leaf.getAppArgsFast with
        | none => .error ()
        | some t =>
          if !isSingleIhHitFO hits i t then .error ()
          else
            match classFieldsOfFO memberNames blockLvls nP params auxList ihs (i + 1) fvs with
            | .error _ => .error ()
            | .ok rest => .ok (.recursive t tele.length :: rest)
      | .bvar _ => .error () | .fvar _ _ => .error () | .sort _ => .error ()
      | .app _ _ => .error () | .lam _ _ _ => .error () | .forallE _ _ _ => .error ()
      | .letE _ _ _ _ => .error () | .lit _ => .error () | .proj _ _ _ => .error ()

/-- First-order `classLeafAt` (Audit Fix 3, explicit 10-ctor `Expr` match). -/
@[inline] def classLeafAtFO (M : TargetMajor md) (leaf : Expr md) : Bool :=
  match leaf.getAppFn with
  | .const I _ => keyEqFO I M.ind
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- Concrete first-order `for e in E do ...` loop inside `classFieldsAgree`. -/
def classFieldAgreeEntriesFast (trie : FinalTrie md) (memberNames : List (Key md))
    (blockLvls : List Level) (k : Nat) (formerTys : List (Expr md)) (Mc : TargetMajor md)
    (fvs : List (Expr md)) (tele : List (Expr md × BinderMeta)) (majDom : Expr md)
    (i : Nat) (natOps : Bool := true) : List (NestCtorNf md) → SilentM md Unit
  | [] => .ok ()
  | e :: es =>
    match targetPiDomsWithFO fvs e.ty with
    | none => .error ()
    | some ws =>
      match targetK53Fast trie memberNames blockLvls k formerTys Mc tele majDom
          (ws.getD i default) natOps with
      | .error _ => .error ()
      | .ok ok =>
        if ok then
          classFieldAgreeEntriesFast trie memberNames blockLvls k formerTys Mc fvs tele majDom
            i natOps es
        else .error ()

/-- Concrete first-order `classFieldsAgree` (Audit Fix 3). -/
def classFieldsAgreeFast (trie : FinalTrie md) (memberNames : List (Key md))
    (blockLvls : List Level) (k : Nat) (formerTys : List (Expr md)) (Ms : List (TargetMajor md))
    (fvs : List (Expr md)) (E : List (NestCtorNf md)) (natOps : Bool := true) :
    Nat → List ClassField → SilentM md Unit
  | _, [] => .ok ()
  | i, kf :: ks =>
    match kf with
    | .ordinary =>
      classFieldsAgreeFast trie memberNames blockLvls k formerTys Ms fvs E natOps (i + 1) ks
    | .recursive t _ =>
      let fv := fvs.getD i default
      let pb := piBindersFO (fvarTypeDFO fv)
      let Mc := Ms.getD t default
      if !classLeafAtFO Mc pb.2 then .error ()
      else
        match classFieldAgreeEntriesFast trie memberNames blockLvls k formerTys Mc fvs
            pb.1 pb.2 i natOps E with
        | .error _ => .error ()
        | .ok _ =>
          classFieldsAgreeFast trie memberNames blockLvls k formerTys Ms fvs E natOps (i + 1) ks

/-- First-order `nfs.filter (·.ctor == C)`. -/
def filterNfsByCtorFO (C : Key md) : List (NestCtorNf md) → List (NestCtorNf md)
  | [] => []
  | e :: rest => if keyEqFO e.ctor C then e :: filterNfsByCtorFO C rest else filterNfsByCtorFO C rest

/-- First-order `(kinds.filter fun | .recursive .. => true | .ordinary => false).length`. -/
def countRecFieldsFO : List ClassField → Nat
  | [] => 0
  | kf :: rest =>
    match kf with
    | .recursive _ _ => countRecFieldsFO rest + 1
    | .ordinary => countRecFieldsFO rest

/-- Concrete first-order `classCtorOf` (Audit Fix 1: opens `e0.ty` at `p.nP + p.k`,
Audit Fix 2: unique `classMinorSlotFO`, Audit Fix 3: `classFieldsOfFO` & `classFieldsAgreeFast`). -/
def classCtorOfFast (trie : FinalTrie md) (p : BlockShape md) (memberNames : List (Key md))
    (blockLvls : List Level) (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (c : Nat) (cA : ConstantVal md × Nat) (natOps : Bool := true) :
    SilentM md (ClassCtor md) :=
  match classMinorSlotFO rd c cA.1.name with
  | .error _ => .error ()
  | .ok (_, ihs) =>
    let M := Ms.getD c default
    let E := filterNfsByCtorFO cA.1.name M.nfs
    match E with
    | [] => .error ()
    | e0 :: _ =>
      match openPisAtFvarsFO cA.2 e0.ty (p.nP + p.members.length) with
      | none => .error ()
      | some (fvs, _) =>
        match classFieldsOfFO memberNames blockLvls p.nP params auxList ihs 0 fvs with
        | .error _ => .error ()
        | .ok kinds =>
          if !Nat.beq ihs.length (countRecFieldsFO kinds) then .error ()
          else
            match classFieldsAgreeFast trie memberNames blockLvls p.members.length formerTys
                Ms fvs E natOps 0 kinds with
            | .error _ => .error ()
            | .ok _ =>
              match instPisWithFO M.ds (targetCtorAtFO M cA.1) with
              | none => .error ()
              | some tyD => .ok ⟨cA.1, cA.2, kinds, tyD, e0.ty⟩

/-- Concrete first-order `classCtorsOf`. -/
def classCtorsOfFast (trie : FinalTrie md) (p : BlockShape md) (memberNames : List (Key md))
    (blockLvls : List Level) (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (c : Nat) (natOps : Bool := true) :
    List (ConstantVal md × Nat) → SilentM md (List (ClassCtor md))
  | [] => .ok []
  | cA :: cs =>
    match classCtorOfFast trie p memberNames blockLvls params auxList formerTys rd Ms c cA natOps with
    | .error _ => .error ()
    | .ok x =>
      match classCtorsOfFast trie p memberNames blockLvls params auxList formerTys rd Ms c natOps cs with
      | .error _ => .error ()
      | .ok xs => .ok (x :: xs)

/-- Concrete first-order `classesCtors`. -/
def classesCtorsFast (trie : FinalTrie md) (p : BlockShape md) (memberNames : List (Key md))
    (blockLvls : List Level) (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (natOps : Bool := true) :
    Nat → List (TargetMajor md) → SilentM md (List (List (ClassCtor md)))
  | _, [] => .ok []
  | c, M :: rest =>
    match classCtorsOfFast trie p memberNames blockLvls params auxList formerTys rd Ms c natOps
        M.ctors with
    | .error _ => .error ()
    | .ok xs =>
      match classesCtorsFast trie p memberNames blockLvls params auxList formerTys rd Ms natOps
          (c + 1) rest with
      | .error _ => .error ()
      | .ok xss => .ok (xs :: xss)

/-- Concrete first-order `classMajors`. -/
def classMajorsFast (trie : FinalTrie md) (p : BlockShape md)
    (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs : List (Expr md))
    (natOps : Bool := true) : List (ClassKey md) → SilentM md (List (TargetMajor md))
  | [] => .ok []
  | key :: keys =>
    match targetMajorOfIdx trie p ctorsAs pfvs pfvs (Expr.mkAppN (.const key.ind key.lvls) key.ds) with
    | .error _ => .error ()
    | .ok M =>
      match targetMajorPinsFast trie p.nP M natOps with
      | .error _ => .error ()
      | .ok _ =>
        match classMajorsFast trie p ctorsAs pfvs natOps keys with
        | .error _ => .error ()
        | .ok Ms => .ok (M :: Ms)

/-- Concrete first-order `classesNfs`. -/
def classesNfsFast (trie : FinalTrie md) (memberNames : List (Key md)) (blockLvls : List Level)
    (k : Nat) (formerTys : List (Expr md)) (tbl : List (NestCtorNf md))
    (natOps : Bool := true) : List (TargetMajor md) → SilentM md (List (TargetMajor md))
  | [] => .ok []
  | M :: Ms =>
    match targetMajorNfsFast trie memberNames blockLvls k formerTys M.pfvs
        M.lvls M.ds M.ctors natOps tbl with
    | .error _ => .error ()
    | .ok es =>
      match classesNfsFast trie memberNames blockLvls k formerTys tbl natOps Ms with
      | .error _ => .error ()
      | .ok rest => .ok ({ M with nfs := es } :: rest)

/-- Concrete first-order `classFormerTy` over `FinalTrie`. -/
def classFormerTyIdx (trie : FinalTrie md) (cvTas : List (ConstantVal md))
    (M : TargetMajor md) : SilentM md (Expr md) :=
  match M.member with
  | some t => .ok (cvTas.getD t default).type
  | none =>
    match indexedFind? trie 0 M.ind with
    | none => .error ()
    | some ci =>
      match ci with
      | .indInfo cv _ => .ok (exprInstLevelParamsFO cv.levelParams M.lvls cv.type)
      | .axiomInfo _ => .error () | .defnInfo _ _ _ => .error () | .thmInfo _ _ => .error ()
      | .ctorInfo _ _ _ => .error () | .recInfo _ _ _ _ => .error () | .projInfo _ => .error ()

/-- Concrete first-order `Ms.mapM (classFormerTy fe cvTas)`. -/
def classFormerTysIdx (trie : FinalTrie md) (cvTas : List (ConstantVal md)) :
    List (TargetMajor md) → SilentM md (List (Expr md))
  | [] => .ok []
  | M :: rest =>
    match classFormerTyIdx trie cvTas M with
    | .error _ => .error ()
    | .ok ty =>
      match classFormerTysIdx trie cvTas rest with
      | .error _ => .error ()
      | .ok tys => .ok (ty :: tys)

/-- Concrete first-order `classRecTyOk` (Audit Fix 4: calls `checkConstantValFast`). -/
def classRecTyOkFast (trie : FinalTrie md) (g : ClassGen md) (k : Nat)
    (rc : RecShape md) (cvRi : ConstantVal md) (c : Nat) (natOps : Bool := true) :
    SilentM md (ConstantVal md) :=
  let ci := g.cls.getD c default
  let memVal := match ci.member with | some m => m | none => k
  if !Nat.beq rc.tgt memVal then .error ()
  else if !(Nat.beq rc.rP (g.nP + g.slots.length) && Nat.beq rc.mI (rc.rP + ci.nIdx)) then .error ()
  else
    match classGenRecTyFO g c with
    | none => .error ()
    | some gty =>
      match checkConstantValFast trie { rc.cvR with type := gty } natOps with
      | .error _ => .error ()
      | .ok cvG =>
        if !(exprEqFO cvG.type gty || exprEqPWFO gty cvG.type) then .error ()
        else
          match isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 cvRi.type cvG.type with
          | .error _ => .error ()
          | .ok ok => if ok then .ok cvG else .error ()

/-- Concrete first-order `classRecTysOk` (single-scrutinee nested list matches). -/
def classRecTysOkFast (trie : FinalTrie md) (g : ClassGen md) (k : Nat) (natOps : Bool := true) :
    List (RecShape md) → List (ConstantVal md) → List Nat → SilentM md (List (ConstantVal md))
  | [], cvs, cs =>
    match cvs with
    | [] =>
      match cs with
      | [] => .ok []
      | _ :: _ => .error ()
    | _ :: _ => .error ()
  | rc :: rcs, cvs, cs =>
    match cvs with
    | [] => .error ()
    | cvRi :: cvs' =>
      match cs with
      | [] => .error ()
      | c :: cs' =>
        match classRecTyOkFast trie g k rc cvRi c natOps with
        | .error _ => .error ()
        | .ok x =>
          match classRecTysOkFast trie g k natOps rcs cvs' cs' with
          | .error _ => .error ()
          | .ok xs => .ok (x :: xs)

/-- First-order `rbs.all (fun b => constsResolveIdx trieT 0 b.1)`. -/
def allBindersResolveIdx (trieT : FinalTrie md) : List (Expr md × BinderMeta) → Bool
  | [] => true
  | b :: rest => constsResolveIdx trieT 0 b.1 && allBindersResolveIdx trieT rest

/-- First-order `rbs.all (fun b => b.2.pw == pw)`. -/
def allBindersPwEqFO (pw : PropWhen) : List (Expr md × BinderMeta) → Bool
  | [] => true
  | b :: rest => pwEqFO b.2.pw pw && allBindersPwEqFO pw rest

/-- Concrete first-order `classRuleOk` (Audit Fix 4: runs `annotateFinal` on `gen`). -/
def classRuleOkFast (trieT trieR : FinalTrie md) (cvR : ConstantVal md) (pw : PropWhen)
    (n : Nat) (gen : Expr md) (natOps : Bool := true) : SilentM md (Expr md) :=
  if !(looseBVarsBoundedFO 0 gen && !hasFvarFO gen) then .error ()
  else
    match annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps trieR) false 0 gen with
    | .error _ => .error ()
    | .ok genA =>
      if !exprAllLevelParamsDefinedFO cvR.levelParams genA then .error ()
      else if !constsResolveIdx trieR 0 genA then .error ()
      else
        match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trieR) 0 genA with
        | .error _ => .error ()
        | .ok _ =>
          match stripLamsFO n genA with
          | none => .error ()
          | some (rbs, _) =>
            if !allBindersResolveIdx trieT rbs then .error ()
            else if !allBindersPwEqFO pw rbs then .error ()
            else if !(exprEqFO genA gen || exprEqPWFO gen genA) then .error ()
            else .ok genA

/-- Concrete first-order `classRulesOk`. -/
def classRulesOkFast (trieT trieR : FinalTrie md) (g : ClassGen md)
    (recCls : List Nat) (cvGs : List (ConstantVal md)) (cvR : ConstantVal md)
    (pw : PropWhen) (c : Nat) (natOps : Bool := true) :
    List (ClassCtor md) → SilentM md (List (Expr md))
  | [] => .ok []
  | x :: xs =>
    match classGenRuleFO g recCls cvGs (levelParamsToLevels cvR.levelParams) c x with
    | none => .error ()
    | some gen =>
      match classRuleOkFast trieT trieR cvR pw (g.nP + g.slots.length + x.nF) gen natOps with
      | .error _ => .error ()
      | .ok r =>
        match classRulesOkFast trieT trieR g recCls cvGs cvR pw c natOps xs with
        | .error _ => .error ()
        | .ok rs => .ok (r :: rs)

/-- Concrete first-order `classRecsRulesOk`. -/
def classRecsRulesOkFast (trieT trieR : FinalTrie md) (g : ClassGen md)
    (recCls : List Nat) (cvGsAll : List (ConstantVal md)) (pw : PropWhen)
    (natOps : Bool := true) :
    List (ConstantVal md) → List Nat →
      SilentM md (List (ConstantVal md × TargetMajor md × List (Expr md)))
  | [], _ => .ok []
  | cvG :: cvs, cs =>
    match cs with
    | [] => .ok []
    | c :: cs' =>
      match classRulesOkFast trieT trieR g recCls cvGsAll cvG pw c natOps (g.ctors.getD c []) with
      | .error _ => .error ()
      | .ok rhss =>
        match classRecsRulesOkFast trieT trieR g recCls cvGsAll pw natOps cvs cs' with
        | .error _ => .error ()
        | .ok xs => .ok ((cvG, g.cls.getD c default, rhss) :: xs)

/-- Concrete first-order `classStreamRecs`. -/
def classStreamRecsFast (trie : FinalTrie md) (natOps : Bool := true) :
    List (RecShape md) → SilentM md (List (ConstantVal md))
  | [] => .ok []
  | rc :: rcs =>
    match checkConstantValFast trie rc.cvR natOps with
    | .error _ => .error ()
    | .ok cv =>
      match classStreamRecsFast trie natOps rcs with
      | .error _ => .error ()
      | .ok cvs => .ok (cv :: cvs)

/-- First-order `classKeyCanon`. -/
@[inline] def classKeyCanonFO (params : List (Expr md)) (k : ClassKey md) : ClassKey md :=
  { k with ds := mapReplaceFVarsTableFO 0 params k.ds }

/-- First-order `classSeeds`. -/
def classSeedsFO (ctx : NestCtxFO md) (holes : List (Expr md)) :
    List (TargetMajor md) → List (NestKey md × Nat)
  | [] => []
  | M :: rest =>
    match M.member with
    | none => nestSeedOfFO ctx holes M.ind M.lvls M.ds M.nPc :: classSeedsFO ctx holes rest
    | some _ => classSeedsFO ctx holes rest

/-- Concrete first-order `ds.mapM (ops.annotate env nP)`. -/
def annotateListFast (trie : FinalTrie md) (d : Nat) (natOps : Bool := true) :
    List (Expr md) → SilentM md (List (Expr md))
  | [] => .ok []
  | x :: xs =>
    match annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) false d x with
    | .error _ => .error ()
    | .ok x' =>
      match annotateListFast trie d natOps xs with
      | .error _ => .error ()
      | .ok xs' => .ok (x' :: xs')

/-- Concrete first-order `classKeyOf`. -/
def classKeyOfFast (trie : FinalTrie md) (nP : Nat) (params : List (Expr md))
    (k : ClassKey md) (natOps : Bool := true) : SilentM md (ClassKey md) :=
  let k := classKeyCanonFO params k
  if !allBvarZeroFvarLeFO nP k.ds then .error ()
  else
    match annotateListFast trie nP natOps k.ds with
    | .error _ => .error ()
    | .ok ds => .ok { k with ds := ds }

/-- Concrete first-order `keys.mapM (classKeyOf ops env nP params)`. -/
def mapClassKeysOfFast (trie : FinalTrie md) (nP : Nat) (params : List (Expr md))
    (natOps : Bool := true) : List (ClassKey md) → SilentM md (List (ClassKey md))
  | [] => .ok []
  | k :: ks =>
    match classKeyOfFast trie nP params k natOps with
    | .error _ => .error ()
    | .ok k' =>
      match mapClassKeysOfFast trie nP params natOps ks with
      | .error _ => .error ()
      | .ok ks' => .ok (k' :: ks')

/-- First-order check that `(Ms.take k).map (·.member) == (List.range k).map some`. -/
def checkFirstKMembersFO : Nat → Nat → List (TargetMajor md) → Bool
  | _, 0, _ => true
  | i, rem + 1, Ms =>
    match Ms with
    | [] => false
    | M :: rest => optNatEqFO M.member (some i) && checkFirstKMembersFO (i + 1) rem rest

/-- First-order `outMs.all (·.member.isNone)`. -/
def allMembersNoneFO : List (TargetMajor md) → Bool
  | [] => true
  | M :: rest =>
    match M.member with
    | none => allMembersNoneFO rest
    | some _ => false

/-- First-order `outMs.map fun M => ⟨M.ind, M.lvls, M.ds⟩`. -/
def mapTargetMajorsToAuxFO : List (TargetMajor md) → List (AuxClassEntry md)
  | [] => []
  | M :: rest => ⟨M.ind, M.lvls, M.ds⟩ :: mapTargetMajorsToAuxFO rest

/-- First-order check that `xs == [start, start + 1, ..., start + len - 1]`. -/
def isRangeNatListFO : Nat → Nat → List Nat → Bool
  | _, 0, xs =>
    match xs with
    | [] => true
    | _ :: _ => false
  | start, len + 1, xs =>
    match xs with
    | [] => false
    | x :: rest => Nat.beq x start && isRangeNatListFO (start + 1) len rest

/-- Concrete first-order `checkBlockClasses` over `FinalTrie`. -/
def zipAuxPairsFO : List (AuxClassEntry md) → List (AuxClassEntry md) →
    List (AuxClassEntry md × AuxClassEntry md)
  | [], _ => []
  | a :: as, bs =>
    match bs with
    | [] => []
    | b :: bs' => (a, b) :: zipAuxPairsFO as bs'

def auxMatesAgreeInnerFO (p1 : AuxClassEntry md × AuxClassEntry md) :
    List (AuxClassEntry md × AuxClassEntry md) → Bool
  | [] => true
  | p2 :: rest =>
    let ok := !(levelListEqFO p1.1.lvls p2.1.lvls && exprListEqFO p1.1.ds p2.1.ds) ||
      (levelListEqFO p1.2.lvls p2.2.lvls && exprListEqFO p1.2.ds p2.2.ds)
    ok && auxMatesAgreeInnerFO p1 rest

def auxMatesAgreeOuterFO (all : List (AuxClassEntry md × AuxClassEntry md)) :
    List (AuxClassEntry md × AuxClassEntry md) → Bool
  | [] => true
  | p1 :: rest => auxMatesAgreeInnerFO p1 all && auxMatesAgreeOuterFO all rest

def auxMatesAgreeFO (auxList gotAux : List (AuxClassEntry md)) : Bool :=
  let pairs := zipAuxPairsFO auxList gotAux
  auxMatesAgreeOuterFO pairs pairs

def checkBlockClassesFast (trie₁ : FinalTrie md) (p : BlockShape md)
    (params : List (Expr md)) (ctorsAs : List (List (ConstantVal md × Nat)))
    (natOps : Bool := true) :
    SilentM md (ClassRead md × List (TargetMajor md) × List (AuxClassEntry md)) :=
  let memberNames := blockMemberNamesFO p.members
  match classReadIdx memberNames p.nP trie₁ p.recs with
  | none => .error ()
  | some rd =>
    match mapClassKeysOfFast trie₁ p.nP params natOps (classReadClassesFO rd.slots) with
    | .error _ => .error ()
    | .ok keys =>
      match classMajorsFast trie₁ p ctorsAs params natOps keys with
      | .error _ => .error ()
      | .ok Ms =>
        let k := p.members.length
        if !checkFirstKMembersFO 0 k Ms then .error ()
        else
          let outMs := Ms.drop k
          if !allMembersNoneFO outMs then .error ()
          else
            match computeAuxClassesIdx trie₁ memberNames p.nP params
                (blockAllCtorsFO p.members) p.recs.length with
            | .error _ => .error ()
            | .ok auxList =>
              let gotAux := mapTargetMajorsToAuxFO outMs
              match checkAuxClassesMatchFO auxList gotAux with
              | .error _ => .error ()
              | .ok _ =>
                if !auxMatesAgreeFO auxList gotAux then .error ()
                else if Nat.beq p.recs.length Ms.length && isRangeNatListFO 0 Ms.length rd.recCls then
                  .ok (rd, Ms, auxList)
                else .error ()

/-- First-order `(slots.filter ClassSlot.isMinor).length`. -/
def countMinorSlotsFO : List (ClassSlot md) → Nat
  | [] => 0
  | sl :: rest =>
    match sl with
    | .minor _ _ _ => countMinorSlotsFO rest + 1
    | .motive _ => countMinorSlotsFO rest

/-- First-order `(ctors.map List.length).sum`. -/
def sumClassCtorLensFO : List (List (ClassCtor md)) → Nat
  | [] => 0
  | cs :: rest => cs.length + sumClassCtorLensFO rest

/-- First-order `cvTas.map (·.type)`. -/
def mapCVTypesFO : List (ConstantVal md) → List (Expr md)
  | [] => []
  | cv :: rest => cv.type :: mapCVTypesFO rest

/-- Concrete first-order `genRecCheck` (at `ShadowOps.ofOps`, zero `FEnv`, returns `trieR`). -/
def genRecCheckFast (trie₂ : FinalTrie md) (p : BlockShape md) (nestedBit : Bool)
    (singleCtorSubsingleton : Bool) (params : List (Expr md)) (tbl : List (NestCtorNf md))
    (rd : ClassRead md) (Ms : List (TargetMajor md)) (auxList : List (AuxClassEntry md))
    (cvTas : List (ConstantVal md)) (block : List (ConstantInfo md))
    (natOps : Bool := true) :
    SilentM md (List (ConstantVal md × TargetMajor md × List (Expr md)) ×
      FinalTrie md × List (ConstantVal md)) :=
  match targetRecPinsFO p block with
  | .error _ => .error ()
  | .ok _ =>
    match classStreamRecsFast trie₂ natOps p.recs with
    | .error _ => .error ()
    | .ok cvRis =>
      let k := p.members.length
      if !Nat.blt 0 k then .error ()
      else
        let elimZero := blockElimOnlyAtZeroFO p auxList.length (nestedBit || !auxList.isEmpty)
          singleCtorSubsingleton
        if !boolEqFO p.large (!elimZero) then .error ()
        else
          let memberNames := blockMemberNamesFO p.members
          let blockLvls := levelParamsToLevels (blockLpsFO p)
          let formerTys := mapCVTypesFO cvTas
          match classesNfsFast trie₂ memberNames blockLvls k formerTys tbl natOps Ms with
          | .error _ => .error ()
          | .ok Ms1 =>
            match classesCtorsFast trie₂ p memberNames blockLvls params auxList formerTys
                rd Ms1 natOps 0 Ms1 with
            | .error _ => .error ()
            | .ok ctors =>
              if !Nat.beq (countMinorSlotsFO rd.slots) (sumClassCtorLensFO ctors) then .error ()
              else
                match classFormerTysIdx trie₂ cvTas Ms1 with
                | .error _ => .error ()
                | .ok formerTysC =>
                  let elim := structElimLevel p.elim p.large
                  let g0 : ClassGen md :=
                    ⟨p.nP, params, Ms1, formerTysC, rd.slots, ctors, elim, []⟩
                  match classGenPrefixBindersFO g0 with
                  | none => .error ()
                  | some pre =>
                    let g := { g0 with pre := pre }
                    match classRecTysOkFast trie₂ g k natOps p.recs cvRis rd.recCls with
                    | .error _ => .error ()
                    | .ok cvGs =>
                      let trieR := consBlockRecsBareTrieFO p 0 cvGs rd.recCls trie₂
                      match classRecsRulesOkFast trie₂ trieR g rd.recCls cvGs
                          (Level.zeronessOf elim) natOps cvGs rd.recCls with
                      | .error _ => .error ()
                      | .ok out => .ok (out, trieR, cvRis)

/-! ## Section 10: First-order `StreamRecs` and `BlockTail` (`checkBlockFast`) -/

/-- Concrete first-order `streamRulesShape`. -/
def streamRulesShapeFO : List (RecRule md) → List (ConstantVal md × Nat) → SilentM md Unit
  | [], cs =>
    match cs with
    | [] => .ok ()
    | _ :: _ => .error ()
  | r :: rs, cs =>
    match cs with
    | [] => .error ()
    | c :: cs' =>
      if keyEqFO r.ctor c.1.name && Nat.beq r.nfields c.2 then
        streamRulesShapeFO rs cs'
      else .error ()

/-- Concrete first-order `streamRuleBinds`. -/
@[inline] def streamRuleBindsFO (rP : Nat) (r : RecRule md) : SilentM md Unit :=
  if (stripLamsFO (rP + r.nfields) r.rhs).isSome then .ok () else .error ()

/-- Concrete first-order `streamRuleAgree` over bare-rec `trieR`. -/
def streamRuleAgreeFast (trieR : FinalTrie md) (lps : List LevelParam) (s g : Expr md)
    (natOps : Bool := true) : SilentM md Unit :=
  if exprEqGeranFO s g then .ok ()
  else if !(looseBVarsBoundedFO 0 s && !hasFvarFO s) then .error ()
  else if !exprAllLevelParamsDefinedFO lps s then .error ()
  else
    match annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps trieR) false 0 s with
    | .error _ => .error ()
    | .ok sA =>
      if !exprAllLevelParamsDefinedFO lps sA then .error ()
      else if !constsResolveIdx trieR 0 sA then .error ()
      else
        match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trieR) 0 sA with
        | .error _ => .error ()
        | .ok st =>
          match inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trieR) 0 g with
          | .error _ => .error ()
          | .ok gt =>
            match isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps trieR) 0 st gt with
            | .error _ => .error ()
            | .ok ok1 =>
              if !ok1 then .error ()
              else
                match isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps trieR) 0 sA g with
                | .error _ => .error ()
                | .ok ok2 => if ok2 then .ok () else .error ()

/-- Concrete first-order `streamRulesCheck`. -/
def streamRulesCheckFast (trieR : FinalTrie md) (lps : List LevelParam) (rP : Nat)
    (natOps : Bool := true) : List (RecRule md) → List (Expr md) → SilentM md Unit
  | [], gs =>
    match gs with
    | [] => .ok ()
    | _ :: _ => .error ()
  | r :: rs, gs =>
    match gs with
    | [] => .error ()
    | g :: gs' =>
      match streamRuleBindsFO rP r with
      | .error _ => .error ()
      | .ok _ =>
        match streamRuleAgreeFast trieR lps r.rhs g natOps with
        | .error _ => .error ()
        | .ok _ => streamRulesCheckFast trieR lps rP natOps rs gs'

/-- Concrete first-order rule K-flag loop of `streamRecKCheck`. -/
def streamRecKCheckRulesFO (expectedK : Bool) : List (RecRule md) → SilentM md Unit
  | [] => .ok ()
  | rl :: rest =>
    if rl.k && !expectedK then .error ()
    else streamRecKCheckRulesFO expectedK rest

/-- Concrete first-order `streamRecKCheck`. -/
@[inline] def streamRecKCheckFO (p : BlockShape md) (auxCount : Nat) (rc : RecShape md)
    (M : TargetMajor md) : SilentM md Unit :=
  streamRecKCheckRulesFO (recKExpectedFO p auxCount M.member) rc.rules

/-- Concrete first-order `streamRecCheck`. -/
def streamRecCheckFast (trieR : FinalTrie md) (p : BlockShape md) (auxCount : Nat)
    (rc : RecShape md) (g : ConstantVal md × TargetMajor md × List (Expr md))
    (natOps : Bool := true) : SilentM md Unit :=
  match streamRulesShapeFO rc.rules g.2.1.ctors with
  | .error _ => .error ()
  | .ok _ =>
    match streamRecKCheckFO p auxCount rc g.2.1 with
    | .error _ => .error ()
    | .ok _ => streamRulesCheckFast trieR g.1.levelParams rc.rP natOps rc.rules g.2.2

/-- Concrete first-order `streamRecsCheck`. -/
def streamRecsCheckFast (trieR : FinalTrie md) (p : BlockShape md) (auxCount : Nat)
    (natOps : Bool := true) :
    List (RecShape md) → List (ConstantVal md × TargetMajor md × List (Expr md)) → SilentM md Unit
  | [], gs =>
    match gs with
    | [] => .ok ()
    | _ :: _ => .error ()
  | rc :: rcs, gs =>
    match gs with
    | [] => .error ()
    | g :: gs' =>
      match streamRecCheckFast trieR p auxCount rc g natOps with
      | .error _ => .error ()
      | .ok _ => streamRecsCheckFast trieR p auxCount natOps rcs gs'

/-- First-order list-backed output of `checkBlockPassFast` (zero `Array`). -/
structure BlockPassFO (md : Mode) where
  env₁ : Env md
  trie₁ : FinalTrie md
  cvTas : List (ConstantVal md)
  p : BlockParts md
  ctorsAs : List (List (ConstantVal md × Nat))
  sortsss : List (List (List Level))
  singleCtorSub : Bool
  kinds : List (List (List NestFieldKind))
  nfs : List (List (Expr md))
  params : List (Expr md)
  rd : ClassRead md
  cls : List (TargetMajor md)
  auxList : List (AuxClassEntry md)
  tbl : List (NestCtorNf md)

/-- Concrete first-order `checkBlockPass`. -/
def checkBlockPassFast (env : Env md) (p₀ : BlockParts md) (isRec : Bool)
    (natOps : Bool := true) : SilentM md (BlockPassFO md) :=
  let trie₀ := mkTrieOfEnv env
  match checkBlockIndsFast env trie₀ p₀ isRec natOps with
  | .error _ => .error ()
  | .ok (env₁, cvTas, p₁) =>
    let pC := p₀.complete p₁
    let trie₁ := mkTrieOfEnv env₁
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
          | .ok (kinds, nfs, pos) =>
            match nestSeedsFO ctx natOps (classSeedsFO ctx holes Ms) pos with
            | .error _ => .error ()
            | .ok st =>
              .ok ⟨env₁, trie₁, cvTas, pC, ctorsAs, sortsss, singleCtorSub, kinds, nfs,
                   ctx.params, rd, Ms, auxList, st.ctorNfsRev.reverse⟩

/-- Concrete first-order `checkBlockTables` (walks three lists directly, no `.zip`). -/
def checkBlockTablesFast (p : BlockShape md) (lps : List LevelParam) :
    List (MemberShape md) → List (List (ConstantVal md × Nat)) → List (List (List Level)) →
      Env md → SilentM md (Env md)
  | [], _, _, env => .ok env
  | ms :: restM, ctorsAss, sortsss, env =>
    match ctorsAss with
    | [] => .ok env
    | ctorsA :: restC =>
      match sortsss with
      | [] => .ok env
      | sortss :: restS =>
        match ctorsA with
        | [] => checkBlockTablesFast p lps restM restC restS env
        | cA :: restCA =>
          match restCA with
          | _ :: _ => checkBlockTablesFast p lps restM restC restS env
          | [] =>
            match sortss with
            | [] => checkBlockTablesFast p lps restM restC restS env
            | sorts :: restSO =>
              match restSO with
              | _ :: _ => checkBlockTablesFast p lps restM restC restS env
              | [] =>
                if Nat.beq ms.nIdx 0 then
                  match checkStructProjTableFast ms.cvT.name cA.1.name lps p.nP cA.2 p.resSort
                      (structProjGuardsFO cA.1.type p.nP cA.2 sorts) 1 cA.1 env with
                  | .error _ => .error ()
                  | .ok env' => checkBlockTablesFast p lps restM restC restS env'
                else checkBlockTablesFast p lps restM restC restS env

/-- Concrete first-order `checkBlockTail`. -/
def checkBlockTailFast (block : List (ConstantInfo md)) (q : BlockPassFO md)
    (natOps : Bool := true) : SilentM md (Env md) :=
  let p := q.p
  match checkBlockIdxSortsFast q.trie₁ p.toBlockShape natOps p.members q.cvTas with
  | .error _ => .error ()
  | .ok _ =>
    let env₂ := consBlockCtors p.nP q.ctorsAs q.env₁
    let trie₂ := mkTrieOfEnv env₂
    match genRecCheckFast trie₂ p.toBlockShape (blockNestedBitFO p.toBlockShape q.kinds)
        q.singleCtorSub q.params q.tbl q.rd q.cls q.auxList q.cvTas block natOps with
    | .error _ => .error ()
    | .ok (out, trieR, _) =>
      match streamRecsCheckFast trieR p.toBlockShape q.auxList.length natOps p.recs out with
      | .error _ => .error ()
      | .ok _ =>
        let env₃ := consBlockRecsTIdx trie₂ p.toBlockShape 0 out env₂
        checkBlockTablesFast p.toBlockShape (blockLpsFO p.toBlockShape)
          p.members q.ctorsAs q.sortsss env₃

/-- **Concrete first-order `checkBlock`**: zero `[Monad m]`, zero `CheckerOps`,
zero `ShadowOps`, zero `FEnv`, zero `Std.HashMap`, zero `Array`, zero closure dispatch,
literal `fastCheckFuel` into `CoreFinal` / `Level.leqPure`. -/
def checkBlockFast (env : Env md) (block : List (ConstantInfo md)) (p₀ : BlockParts md)
    (natOps : Bool := true) : SilentM md (Env md) :=
  let memberNames := blockMemberNamesFO p₀.members
  let allCtorNames := mapCtorNames (blockAllCtorsFO p₀.members)
  if !(keysNodupFO allCtorNames && keysNodupFO memberNames) then .error ()
  else if keyListContainsFO memberNames boolTrueName ||
      keyListContainsFO memberNames boolFalseName then .error ()
  else
    match checkBlockPassFast env p₀ (blockRawRecFO p₀) natOps with
    | .error _ => .error ()
    | .ok q => checkBlockTailFast block q natOps

end Ix.Kernel
