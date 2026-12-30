module

public import IxCK.Kernel.FEnv
public import IxCK.Kernel.Cached.ExprOpsC
import all Std.Data.HashMap.Basic
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.AssocList.Basic

@[expose] public section

/-!
# The cached checker state and its operation wrappers

The per-declaration state: the memo caches for the five entry points,
the lazy caches for level-instantiated stored constants, the
level-operation memos and the bulk-instantiation memo, with the
linear-update discipline (detach a component from the state record
before mutating it) each of them is written in.  Every step of the
declaration fold starts from the empty state (`resetC`),
so nothing in it crosses a declaration.

The last of the arena's shape is gone from this module: the
unit `CStore` and its twenty forwarding "methods", and the `withStore`
wrapper that ran a query against it.  The environment-index guards
below (`isUnitLikeTyC`, `isCtorAppC`, `headHintC`, `unfoldableHeadC`,
`sameConstHeadsC`, `rawNatLitC?`, `etaCtorShapeC`) are what the core
calls directly.

## Memo key discipline

Pointer identity is not available as a *key*, so the memo maps are
keyed on `Expr` values with:

* `Hashable Expr` = the cached hash field (`O(1)`, no traversal);
* `BEq Expr` = pointer identity, then the cached hashes, then
  structural descent.  Bucket comparisons therefore cost `O(1)` on
  the overwhelmingly common shared-subterm case (instantiation and
  abstraction return unchanged subterms *by reference*), and a hash
  mismatch rejects the rest without descending.

A hash-cons table is deliberately **not** used: it would reintroduce
the deleted arena's central data structure.  The `Level`-keyed and
`Name`-keyed caches (`lsimpC`, `eqvC`, `constTyAt`, …) are the one
place where structural hashing survives.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

/-! ## The environment-index guards -/

/-- `isUnitLikeTy` through the index, on a (whnf'd) `Expr`. -/
@[specialize md] def isUnitLikeTyC (fe : FEnv md) (e : Expr md) : Bool :=
  match e with
  | .const cn _ .. =>
    -- the pinned-name test (see `isUnitLikeTy`)
    cn == punitName &&
    (match fe.find? punitName with
      | some (.indInfo _ _) => true
      | _ => false) &&
    (match fe.find? punitRecName with
      | some (.recInfo _ mI rP [r]) => mI == rP && r.nfields == 0
      | _ => false)
  | _ => false

/-- `isCtorApp` through the index. -/
@[specialize md] def isCtorAppC (fe : FEnv md) (e : Expr md) : Bool :=
  match Expr.getAppFn e with
  | .const cn _ .. =>
    match fe.find? cn with
    | some (.ctorInfo _ _ _) => true
    | _ => false
  | _ => false

/-- `headHint` through the index. -/
@[specialize md] def headHintC (fe : FEnv md) (e : Expr md) : ReducibilityHint :=
  match Expr.getAppFn e with
  | .const nm _ .. =>
    match fe.find? nm with
    | some (.defnInfo _ _ hint) => hint
    | _ => .opaque
  | _ => .opaque

/-- `unfoldableHead` through the index (the lazy-delta decision). -/
@[specialize md] def unfoldableHeadC (fe : FEnv md) (e : Expr md) : Bool :=
  match Expr.getAppFn e with
  | .const nm us .. =>
    match fe.find? nm with
    | some (.defnInfo cv _ _) => us.length == cv.levelParams.length
    | _ => false
  | _ => false

/-- The cached `sameConstHeads`. -/
@[specialize md] def sameConstHeadsC (a b : Expr md) : Bool :=
  match a, b with
  | .app f₁ _ .., .app f₂ _ .. =>
    match Expr.getAppFn f₁, Expr.getAppFn f₂ with
    | .const n₁ _ .., .const n₂ _ .. => n₁ == n₂
    | _, _ => false
  | _, _ => false

/-- `rawNatLit?` on an `Expr`. -/
@[specialize md] def rawNatLitC? (e : Expr md) : Option Nat :=
  match e with
  | .lit (.natVal n) .. => some n
  | .const c [] .. => if c == natZeroName then some 0 else none
  | _ => none

/-- Twin of `etaCtorShape` (constructor-shape pre-check; `Expr = Expr`). -/
@[specialize md] def etaCtorShapeC (fe : FEnv md) (e : Expr md) : Bool :=
  match Expr.getAppFn e with
  | .const c _ =>
    match fe.find? c with
    | some (.ctorInfo _ cnP cnF) => (Expr.getAppArgs e).length == cnP + cnF
    | _ => false
  | _ => false

/-- The fourteen certified binary `Nat` operations, dispatched in one `Role`
tag match (`NatBinOp.ofKey?`, task #556 P-N) instead of 14+ equality checks
and a list scan of `natOpWfNames`. -/
inductive NatBinOp where
  | add | sub | mul | pow | beq | ble
  | div | mod | gcd | land | lor | xor | shiftLeft | shiftRight
  deriving DecidableEq

/-- The `Key` of a `NatBinOp`. -/
@[inline] def NatBinOp.key : NatBinOp → Key md
  | .add => natAddName
  | .sub => natSubName
  | .mul => natMulName
  | .pow => natPowName
  | .beq => natBeqName
  | .ble => natBleName
  | .div => natDivName
  | .mod => natModName
  | .gcd => natGcdName
  | .land => natLandName
  | .lor => natLorName
  | .xor => natXorName
  | .shiftLeft => natShiftLeftName
  | .shiftRight => natShiftRightName

/-- O(1) dispatch from `Key` to `NatBinOp`: a single tag check on `Key.role`
rejects every `.id`, `.aux`, and non-Nat `.role` key immediately. -/
@[inline] def NatBinOp.ofKey? : Key md → Option NatBinOp
  | .role .natAdd => some .add
  | .role .natSub => some .sub
  | .role .natMul => some .mul
  | .role .natPow => some .pow
  | .role .natBeq => some .beq
  | .role .natBle => some .ble
  | .role .natDiv => some .div
  | .role .natMod => some .mod
  | .role .natGcd => some .gcd
  | .role .natLand => some .land
  | .role .natLor => some .lor
  | .role .natXor => some .xor
  | .role .natShiftLeft => some .shiftLeft
  | .role .natShiftRight => some .shiftRight
  | _ => none

/-- Whether a `NatBinOp` is one of the pin-certified WF-recursive operations
(`natOpWfNames`). -/
@[inline] def NatBinOp.isWf : NatBinOp → Bool
  | .div | .mod | .gcd | .land | .lor | .xor | .shiftLeft | .shiftRight => true
  | _ => false

/-- Direct execution of a `NatBinOp`, matching `natOpResultExec op.key a b`
without re-dispatching on the key name. -/
@[inline] def NatBinOp.resultExec (op : NatBinOp) (a b : Nat) : Option (Expr md) :=
  match op with
  | .add => some (.lit (.natVal (a + b)))
  | .sub => some (.lit (.natVal (a - b)))
  | .mul => some (.lit (.natVal (a * b)))
  | .pow =>
    if b > 16777216 || (a > 2 && b > 1 && Nat.shiftRight a (16777216 / b) > 0) then none
    else some (.lit (.natVal (a ^ b)))
  | .beq => some (.const (if a == b then boolTrueName else boolFalseName) [])
  | .ble => some (.const (if a ≤ b then boolTrueName else boolFalseName) [])
  | .div => some (.lit (.natVal (a / b)))
  | .mod => some (.lit (.natVal (a % b)))
  | .gcd => some (.lit (.natVal (Nat.gcd a b)))
  | .land => some (.lit (.natVal (Nat.land a b)))
  | .lor => some (.lit (.natVal (Nat.lor a b)))
  | .xor => some (.lit (.natVal (Nat.xor a b)))
  | .shiftLeft =>
    if b > 16777216 then none
    else some (.lit (.natVal (Nat.shiftLeft a b)))
  | .shiftRight => some (.lit (.natVal (Nat.shiftRight a b)))

/-! ## The state -/

/-- Per-declaration configuration of the cached core: settings a caller
may raise or lower (`Admission.Limits`), carried on `CState` and preserved
across `resetC` and `flushC`. Future configurable core bounds (such as
`checkFuel`) join this record. -/
structure CoreConfig where
  levelBudget : Nat := Level.defaultLevelBudget
  deriving Repr, DecidableEq, Inhabited

/-- Per-declaration state: the memo caches for the five entry points,
the lazy caches for level-instantiated stored constants, the
level-operation memos, the bulk-instantiation memo, the
hash-consing table of the ∀ rule's levels, and the core configuration.
Each step of the declaration fold starts from a reset state (`resetC`,
which preserves `core`), and phase B starts every record from `{ core }`,
so the memo caches live for one declaration.

(The converted-constant cache `ienv` and the
never-filled `Level.isNonZero` memo `lnzC` were deleted with the reset.
Every `ienv` entry mapped a constant to the very object it was given, so
a hit returned what a miss returned.) -/
structure CState (md : Mode) where
  constTyAt : Std.HashMap (Key md × List Level) (Expr md) := {}
  constValAt : Std.HashMap (Key md × List Level) (Expr md) := {}
  ruleRhsAt : Std.HashMap (Key md × Key md × List Level) (Expr md) := {}
  /-- Folded rule body memo (B12 / con-leche #670): stores `foldPrefixC c us rP
  ((lamBodyN (rP + rl.nfields) rl.rhs).instantiateLevelParams cv.levelParams us) rl.nfields`. -/
  ruleBodyAt : Std.HashMap (Key md × Key md × List Level) (Expr md) := {}
  whnfCoreC : Std.HashMap (Expr md) (Expr md) := {}
  /-- The cheap-projection head normalization's memo (`whnfCore` at
  `cheap_proj`, `whnfCoreBody`): a separate map, since the two modes'
  results differ on a stuck projection. -/
  whnfCoreCheapC : Std.HashMap (Expr md) (Expr md) := {}
  whnfC : Std.HashMap (Expr md) (Expr md) := {}
  inferC : Std.HashMap (Expr md) (Expr md) := {}
  /-- **The io-grade inference memo**: results of
  the knot's `inferIO` slot at `mode.ioGate` (both modes), kept apart
  from `inferC` per the task-#170 memo
  ruling — *"since caching has no access to semantic reasoning (yet)
  we need two memos, one with and one without the flag"* — because an
  io entry witnesses fewer checks than the full-infer claims consume.
  Its invariant is the io claims' weaker (premise-form) one
  (`CSOK.inferIOC`, `Verify/Cached/DiscC1.lean`).  Official's own
  layout: the C++ kernel keys its infer cache by `infer_only`.  At
  `ioGate = false` (no mode any more) the slot shares `inferC` and
  this map stays empty. -/
  inferIOC : Std.HashMap (Expr md) (Expr md) := {}
  defeqC : Std.HashMap (Expr md × Expr md) Bool := {}
  annotC : Std.HashMap (Expr md) (Expr md) := {}
  lsimpC : Std.HashMap Level Level := {}
  eqvC : Std.HashMap (Level × Level) Bool := {}
  instC : Std.HashMap (Expr md × List (Expr md) × Nat) (Expr md) := {}
  /-- **The ∀ rule's levels, hash-consed** (`internLM`): each level the
  rule has built, mapped to itself. No invariant is kept or needed: a hit
  is used only after `==` has confirmed it equal to the query. -/
  lvlIntern : Std.HashMap Level Level := {}
  /-- Configurable core bounds (`levelBudget`, future `checkFuel`),
  preserved across `resetC` and `flushC`. -/
  core : CoreConfig := {}

instance : Inhabited (CState md) := ⟨{}⟩

/-- Entry bound for the persistent bulk-instantiation memo (the
`instCCap` of the retired interned checker, reused unchanged). -/
def instCCapC : Nat := 32000000

/-- The cached checker's monad: the per-declaration memo state over
`CheckM`. -/
abbrev CheckCM (md : Mode) := StateT (CState md) (CheckM md)

/-- **`x`, run under the binder chain at the head of `e`, opened from depth
`d`** (display only): `x` itself; at run time (`withChainImpl`), outside
`.anon`, a failure of `x` gets the chain's binders on its display
(`CheckError.underChain`), so that a renderer can name the free variables of
the terms it shows. -/
@[reducible] def withChain {α : Type} (_d : Nat) (_e : Expr md) (x : (CheckCM md) α) :
    (CheckCM md) α := x

/-- The run-time `withChain`. -/
@[inline] def withChainImpl {α : Type} (d : Nat) (e : Expr md) (x : (CheckCM md) α) :
    (CheckCM md) α :=
  match md with
  | .anon => x
  | .meta | .source => fun s =>
    match x s with
    | .error err => .error (err.underChain d e)
    | .ok r => .ok r

@[csimp] theorem withChain_eq_impl : @withChain = @withChainImpl := by
  funext md α d e x
  cases md <;> try rfl
  all_goals
    funext s
    show x s = (match x s with
      | .error err => .error (err.underChain d e)
      | .ok r => .ok r)
    cases x s <;> simp only [CheckError.underChain, CheckError.mapDisplay_eq]

/-- Peel fuel of the binder-telescope loops.  A constant beyond any
real binder chain; the fuel is *semantically transparent*: on
exhaustion the leaf phase hands the residual chain back to the knot,
which is exactly the chained specification's next step. -/
def peelFuel : Nat := 16777216

@[inline] def peelFuelM : (CheckCM md) Nat := pure peelFuel

/-- How far a binder-telescope loop peels: the binders of `t`'s spine
(`∀` binders when `pi`, else `λ` binders) before the first residual that
is closed (`bvarB = 0`: it mentions no binder peeled so far) and is a key
of `memo`, at most `n`. Matches the binder constructor first so non-binder
leaves never perform a wasted `HashMap.contains` probe. -/
@[specialize md] def peelFuelTo (pi : Bool) (memo : @& Std.HashMap (Expr md) (Expr md))
    (n : Nat) (t : @& Expr md) (acc : Nat) : Nat :=
  match n with
  | 0 => acc
  | n + 1 =>
    match pi, t with
    | true, .forallE _ b _ =>
      if t.bvarB == 0 && !memo.isEmpty && memo.contains t then acc
      else peelFuelTo pi memo n b (acc + 1)
    | false, .lam _ b _ =>
      if t.bvarB == 0 && !memo.isEmpty && memo.contains t then acc
      else peelFuelTo pi memo n b (acc + 1)
    | _, _ => acc

/-- The peel fuel of a telescope loop over the body `t` of its first
binder: `peelFuelTo` against the memo its leaf consults (`sel`). It reads
the state and changes nothing (`peelFuelToM_eff`). -/
@[inline] def peelFuelToM (pi : Bool) (sel : CState md → Std.HashMap (Expr md) (Expr md))
    (t : Expr md) : (CheckCM md) Nat := do
  let s ← get
  pure (peelFuelTo pi (sel s) peelFuel t 0)

/-- The per-node loose-bvar bound — an `O(1)` field read. -/
@[inline] def bvarBoundM (e : Expr md) : (CheckCM md) Nat := pure e.bvarB

/-! ## Syntactic operations (the `*M` wrappers) -/

/-- `Expr.instantiate1`; the identity — the same node, by reference —
when the target has no loose bvar at or above the cursor. -/
@[inline] def inst1M (e v : Expr md) (d : Nat := 0) : (CheckCM md) (Expr md) :=
  pure (Expr.instantiate1C e v d)

/-- Bulk instantiation with the persistent result memo,
keyed by the whole argument tuple. -/
@[specialize md] def instListM (e : Expr md) (vs : List (Expr md)) (d : Nat := 0) : (CheckCM md) (Expr md) :=
  modifyGet fun s =>
    if e.bvarB ≤ d then (e, s)
    else
      match s.instC[(e, vs, d)]? with
      | some r => (r, s)
      | none =>
        let mp := s.instC
        let s := { s with instC := {} }
        let mp := if mp.size < instCCapC then mp else {}
        let r := Expr.instantiateListC e vs d
        (r, { s with instC := mp.insert (e, vs, d) r })

/-- Bulk instantiation on a reversed accumulator array (deliberately
not memoized). -/
@[inline] def instListRevM (e : Expr md) (vs : Array (Expr md)) (d : Nat := 0) :
    (CheckCM md) (Expr md) :=
  pure (Expr.instantiateRev e vs d)

@[inline] def abstract1M (e : Expr md) (d : Nat) : (CheckCM md) (Expr md) :=
  pure (Expr.abstract1C e d)

@[inline] def abstractRangeM (e : Expr md) (d k : Nat) : (CheckCM md) (Expr md) :=
  pure (Expr.abstractRangeC e d k)

@[inline] def mkAppNM (f : Expr md) (args : List (Expr md)) : (CheckCM md) (Expr md) :=
  pure (Expr.mkAppN f args)

@[inline] def instSpineM (args : List (Expr md)) (t : Nat) (e : Expr md) :
    (CheckCM md) (Expr md) :=
  pure (Expr.instSpineC args t e)

@[inline] def piResidualM (e : Expr md) (args : List (Expr md)) :
    (CheckCM md) (Option (Expr md)) :=
  pure (Expr.piResidual e args)

@[inline] def instLevelParamsM (ks : List LevelParam) (us : List Level)
    (e : Expr md) : (CheckCM md) (Expr md) :=
  pure (Expr.instLevelParams ks us e)

/-! ## Level operations

Levels are plain trees here (there is no level arena), so the level
memos are keyed structurally — the one place a non-`O(1)` hash is
paid.  The *results* are cached (`lsimpC`, `eqvC`), so a decided
comparison is never recomputed within a declaration. -/

@[inline] def substLevelTreesM (ks : List LevelParam) (us : List Level)
    (ls : List Level) : (CheckCM md) (List Level) :=
  pure (ls.map (Level.subst ks us))

/-- `simplify` through the state's memo `mp` (`lsimpC`): a hit; else a
small level by the plain walk, recorded at its root; else the memoised
walk `Level.simplifyGo` seeded with `mp`, which keeps every node it
simplifies. -/
def simplifyMemoC (mp : Std.HashMap Level Level) (u : Level) :
    Level × Std.HashMap Level Level :=
  match mp[u]? with
  | some x => (x, mp)
  | none =>
    if Level.sizeLeft Level.smallWalk u != 0 then
      let x := Level.simplify u; (x, mp.insert u x)
    else Level.simplifyGo mp u

/-- Structured prose prefix of a level-budget decline message, matched by
`Ix.Kernel.Host.limitOfCheckError` / `limitOfText` without string formatting
inside the fold's runtime closure. -/
def levelBudgetPrefix : String := "level comparison exceeded budget ("

/-- Structured message thrown on level-budget exhaustion (`.internal`). -/
def levelBudgetMsg (budget : Nat) : Msg md :=
  [.text levelBudgetPrefix, .nat budget, .text ")"]

/-! ## Zero-allocation borrowed `Std.HashMap` probes

Probe pair-keyed and triple-keyed memo maps without allocating intermediate
`Prod` keys or `Option Bool` wrappers on cache hits. Every probe is proved
propositionally equal to `mp[k]?`. -/

/-- Direct borrowed bucket probe for `defeqC` (`0` = miss, `1` = `some false`, `2` = `some true`). -/
@[specialize md] def findBucketDefeq (a b : @& Expr md) :
    @& Std.DHashMap.Internal.AssocList (Expr md × Expr md) (fun _ => Bool) → UInt8
  | .nil => 0
  | .cons k v t =>
    if k.1 == a && k.2 == b then (if v then 2 else 1)
    else findBucketDefeq a b t

/-- Zero-allocation borrowed probe of `CState.defeqC`: avoids allocating `(a, b)`
and `Option Bool` on cache hits (`0` = miss, `1` = `some false`, `2` = `some true`). -/
@[inline, specialize md] def getDefeqC (mp : @& Std.HashMap (Expr md × Expr md) Bool)
    (a b : @& Expr md) : UInt8 :=
  if mp.isEmpty then 0
  else
    let buckets := mp.inner.inner.buckets
    let h := mixHash (hash a) (hash b)
    let idx := Std.DHashMap.Internal.mkIdx buckets.size mp.inner.wf.size_buckets_pos h
    findBucketDefeq a b buckets[idx.1]

private theorem findBucketDefeq_eq (a b : Expr md)
    (bkt : Std.DHashMap.Internal.AssocList (Expr md × Expr md) (fun _ => Bool)) :
    (match findBucketDefeq a b bkt with | 2 => some true | 1 => some false | _ => none) =
      bkt.get? (a, b) := by
  induction bkt with
  | nil => rfl
  | cons k v t ih =>
    unfold findBucketDefeq Std.DHashMap.Internal.AssocList.get?
    have hbeq : (k == (a, b)) = (k.1 == a && k.2 == b) := rfl
    rw [hbeq]
    cases k.1 == a && k.2 == b
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · cases v <;> rfl

theorem getDefeqC_eq (mp : Std.HashMap (Expr md × Expr md) Bool) (a b : Expr md) :
    (match getDefeqC mp a b with | 2 => some true | 1 => some false | _ => none) =
      mp[(a, b)]? := by
  unfold getDefeqC
  by_cases hemp : mp.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    rw [Std.HashMap.getElem?_eq_none (Std.HashMap.isEmpty_iff_forall_not_mem.mp hemp (a, b))]
    rfl
  · simp only [hemp]
    rcases mp with ⟨⟨raw, wf⟩⟩
    exact findBucketDefeq_eq a b _

/-- Direct borrowed bucket probe for `eqvC` (`0` = miss, `1` = `some false`, `2` = `some true`). -/
def findBucketEqv (l r : @& Level) :
    @& Std.DHashMap.Internal.AssocList (Level × Level) (fun _ => Bool) → UInt8
  | .nil => 0
  | .cons k v t =>
    if k.1 == l && k.2 == r then (if v then 2 else 1)
    else findBucketEqv l r t

/-- Zero-allocation borrowed probe of `CState.eqvC`. -/
@[inline] def getEqvC (mp : @& Std.HashMap (Level × Level) Bool) (l r : @& Level) : UInt8 :=
  if mp.isEmpty then 0
  else
    let buckets := mp.inner.inner.buckets
    let h := mixHash (hash l) (hash r)
    let idx := Std.DHashMap.Internal.mkIdx buckets.size mp.inner.wf.size_buckets_pos h
    findBucketEqv l r buckets[idx.1]

private theorem findBucketEqv_eq (l r : Level)
    (bkt : Std.DHashMap.Internal.AssocList (Level × Level) (fun _ => Bool)) :
    (match findBucketEqv l r bkt with | 2 => some true | 1 => some false | _ => none) =
      bkt.get? (l, r) := by
  induction bkt with
  | nil => rfl
  | cons k v t ih =>
    unfold findBucketEqv Std.DHashMap.Internal.AssocList.get?
    have hbeq : (k == (l, r)) = (k.1 == l && k.2 == r) := rfl
    rw [hbeq]
    cases k.1 == l && k.2 == r
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · cases v <;> rfl

theorem getEqvC_eq (mp : Std.HashMap (Level × Level) Bool) (l r : Level) :
    (match getEqvC mp l r with | 2 => some true | 1 => some false | _ => none) =
      mp[(l, r)]? := by
  unfold getEqvC
  by_cases hemp : mp.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    rw [Std.HashMap.getElem?_eq_none (Std.HashMap.isEmpty_iff_forall_not_mem.mp hemp (l, r))]
    rfl
  · simp only [hemp]
    rcases mp with ⟨⟨raw, wf⟩⟩
    exact findBucketEqv_eq l r _

/-- Direct borrowed bucket probe for `constTyAt` / `constValAt`. -/
@[specialize md] def findBucketPairExpr (n : @& Key md) (us : @& List Level) :
    @& Std.DHashMap.Internal.AssocList (Key md × List Level) (fun _ => Expr md) → Option (Expr md)
  | .nil => none
  | .cons k v t =>
    if k.1 == n && k.2 == us then some v
    else findBucketPairExpr n us t

/-- Zero-allocation borrowed probe of `(Key md × List Level)` memo maps. -/
@[inline, specialize md] def getPairExprC (mp : @& Std.HashMap (Key md × List Level) (Expr md))
    (n : @& Key md) (us : @& List Level) : Option (Expr md) :=
  if mp.isEmpty then none
  else
    let buckets := mp.inner.inner.buckets
    let h := mixHash (hash n) (hash us)
    let idx := Std.DHashMap.Internal.mkIdx buckets.size mp.inner.wf.size_buckets_pos h
    findBucketPairExpr n us buckets[idx.1]

private theorem findBucketPairExpr_eq (n : Key md) (us : List Level)
    (bkt : Std.DHashMap.Internal.AssocList (Key md × List Level) (fun _ => Expr md)) :
    findBucketPairExpr n us bkt = bkt.get? (n, us) := by
  induction bkt with
  | nil => rfl
  | cons k v t ih =>
    unfold findBucketPairExpr Std.DHashMap.Internal.AssocList.get?
    have hbeq : (k == (n, us)) = (k.1 == n && k.2 == us) := rfl
    rw [hbeq]
    cases k.1 == n && k.2 == us
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · rfl

theorem getPairExprC_eq (mp : Std.HashMap (Key md × List Level) (Expr md))
    (n : Key md) (us : List Level) :
    getPairExprC mp n us = mp[(n, us)]? := by
  unfold getPairExprC
  by_cases hemp : mp.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    rw [Std.HashMap.getElem?_eq_none (Std.HashMap.isEmpty_iff_forall_not_mem.mp hemp (n, us))]
  · simp only [hemp]
    rcases mp with ⟨⟨raw, wf⟩⟩
    exact findBucketPairExpr_eq n us _

/-- Direct borrowed bucket probe for `ruleRhsAt` / `ruleBodyAt`. -/
@[specialize md] def findBucketTripleExpr (c j : @& Key md) (us : @& List Level) :
    @& Std.DHashMap.Internal.AssocList (Key md × Key md × List Level) (fun _ => Expr md) →
    Option (Expr md)
  | .nil => none
  | .cons k v t =>
    if k.1 == c && (k.2.1 == j && k.2.2 == us) then some v
    else findBucketTripleExpr c j us t

/-- Zero-allocation borrowed probe of `(Key md × Key md × List Level)` memo maps. -/
@[inline, specialize md] def getTripleExprC
    (mp : @& Std.HashMap (Key md × Key md × List Level) (Expr md))
    (c j : @& Key md) (us : @& List Level) : Option (Expr md) :=
  if mp.isEmpty then none
  else
    let buckets := mp.inner.inner.buckets
    let h := mixHash (hash c) (mixHash (hash j) (hash us))
    let idx := Std.DHashMap.Internal.mkIdx buckets.size mp.inner.wf.size_buckets_pos h
    findBucketTripleExpr c j us buckets[idx.1]

private theorem findBucketTripleExpr_eq (c j : Key md) (us : List Level)
    (bkt : Std.DHashMap.Internal.AssocList (Key md × Key md × List Level) (fun _ => Expr md)) :
    findBucketTripleExpr c j us bkt = bkt.get? (c, j, us) := by
  induction bkt with
  | nil => rfl
  | cons k v t ih =>
    unfold findBucketTripleExpr Std.DHashMap.Internal.AssocList.get?
    have hbeq : (k == (c, j, us)) = (k.1 == c && (k.2.1 == j && k.2.2 == us)) := rfl
    rw [hbeq]
    cases k.1 == c && (k.2.1 == j && k.2.2 == us)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · rfl

theorem getTripleExprC_eq (mp : Std.HashMap (Key md × Key md × List Level) (Expr md))
    (c j : Key md) (us : List Level) :
    getTripleExprC mp c j us = mp[(c, j, us)]? := by
  unfold getTripleExprC
  by_cases hemp : mp.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    rw [Std.HashMap.getElem?_eq_none (Std.HashMap.isEmpty_iff_forall_not_mem.mp hemp (c, j, us))]
  · simp only [hemp]
    rcases mp with ⟨⟨raw, wf⟩⟩
    exact findBucketTripleExpr_eq c j us _

/-- Level equivalence with a persistent result cache and per-direction
work budget (`s.core.levelBudget`): simplify both sides, compare, then
run `Level.leqCoreB` independently in each direction (short-circuiting on
`false`, throwing `.internal (levelBudgetMsg b)` on budget exhaustion).

The `l == r` head test is official's `is_equivalent` disjunct
(`level.cpp:518`) and costs one pointer compare on shared levels.
`isEquivLM` deliberately stays faithful to `Level.isEquiv` on every `.ok`
return (no `.zero` short-circuit via `isZero` here, so `isEquivLM_eff`
and all `DiscC` proofs remain verbatim). -/
@[specialize md] def isEquivLM (l r : Level) : (CheckCM md) (Option Bool) := do
  if l == r then pure (some true) else
  let s ← get
  match (match getEqvC s.eqvC l r with | 2 => some true | 1 => some false | _ => none) with
  | some b => pure (some b)
  | none =>
    let mp := s.lsimpC
    let ec := s.eqvC
    let budget := s.core.levelBudget
    let s := { s with lsimpC := {}, eqvC := {} }
    let (ls, mp) := simplifyMemoC mp l
    let (rs, mp) := simplifyMemoC mp r
    if ls == rs then
      set { s with lsimpC := mp, eqvC := ec.insert (l, r) true }
      pure (some true)
    else
      match Level.leqCoreB budget Level.defaultFuel ls rs 0 with
      | none => throw (.internal (levelBudgetMsg budget))
      | some (some false) =>
        set { s with lsimpC := mp, eqvC := ec.insert (l, r) false }
        pure (some false)
      | some (some true) =>
        match Level.leqCoreB budget Level.defaultFuel rs ls 0 with
        | none => throw (.internal (levelBudgetMsg budget))
        | some (some b) =>
          set { s with lsimpC := mp, eqvC := ec.insert (l, r) b }
          pure (some b)
        | some none =>
          set { s with lsimpC := mp, eqvC := ec }
          pure none
      | some none =>
        set { s with lsimpC := mp, eqvC := ec }
        pure none

/-- Budgeted one-directional level comparison (`l ≤ r`), for inductive
field-universe checks outside `isEquivLM` (`SumInstallF`, `Tier/Ind`).
Throws `.internal (levelBudgetMsg b)` on budget exhaustion and
`.internal "fuel exhausted: level comparison"` on `defaultFuel` exhaustion. -/
@[specialize md] def isLeqLM (l r : Level) : (CheckCM md) Bool := do
  let s ← get
  let mp := s.lsimpC
  let budget := s.core.levelBudget
  let s := { s with lsimpC := {} }
  let (ls, mp) := simplifyMemoC mp l
  let (rs, mp) := simplifyMemoC mp r
  match Level.leqCoreB budget Level.defaultFuel ls rs 0 with
  | none => throw (.internal (levelBudgetMsg budget))
  | some none =>
    set { s with lsimpC := mp }
    throw (.internal "fuel exhausted: level comparison")
  | some (some b) =>
    set { s with lsimpC := mp }
    pure b

/-- Pointwise `isEquivLM`. -/
@[specialize md] def isEquivListLM : List Level → List Level → (CheckCM md) (Option Bool)
  | [], [] => pure (some true)
  | l :: ls, r :: rs => do
    match ← isEquivLM l r with
    | none => pure none
    | some false => pure (some false)
    | some true => isEquivListLM ls rs
  | _, _ => pure (some false)

/-- **The level `l`, hash-consed**: the object of the table equal to `l`
when there is one, else `l`, now recorded. In the logic it is `l` on
every branch (a hit is returned only after `==`, which is lawful, has
confirmed it), so no statement sees it (`internLM_eff`). -/
@[inline] def internLM (l : Level) : (CheckCM md) Level :=
  modifyGet fun s =>
    match s.lvlIntern[l]? with
    | some l' => if l' == l then (l', s) else (l, s)
    | none => (l, { s with lvlIntern := s.lvlIntern.insert l l })

/-! ## Lazy stored-constant instantiations -/

/-- Decide whether substituting `ks ↦ us` is the identity on every level
parameter (including `us = []`, `ks = []`, and polymorphic identity calls
`[0, 1, ...] ↦ [.param 0, .param 1, ...]`). -/
@[inline] def isIdLevelSubstS : List LevelParam → List Level → Bool
  | _, [] => true
  | [], _ => true
  | k :: ks, .param k' :: us => k == k' && isIdLevelSubstS ks us
  | _ :: _, _ :: _ => false

theorem level_subst_go_of_isIdLevelSubstS :
    ∀ (ks : List LevelParam) (us : List Level) (n : LevelParam),
      isIdLevelSubstS ks us = true → Level.subst.go ks us n = .param n
  | [], [], _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | k :: ks, .param k' :: us, n, h => by
    simp only [isIdLevelSubstS, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Level.subst.go]
    split
    · next heq => rw [← h.1, heq]
    · exact level_subst_go_of_isIdLevelSubstS ks us n h.2
  | _ :: _, .zero :: _, _, h | _ :: _, .succ _ :: _, _, h
  | _ :: _, .max _ _ :: _, _, h | _ :: _, .imax _ _ :: _, _, h => by
    simp [isIdLevelSubstS] at h

theorem level_subst_of_isIdLevelSubstS {ks : List LevelParam} {us : List Level}
    (h : isIdLevelSubstS ks us = true) : ∀ l : Level, Level.subst ks us l = l
  | .zero => rfl
  | .param n => level_subst_go_of_isIdLevelSubstS ks us n h
  | .succ l => by simp only [Level.subst, level_subst_of_isIdLevelSubstS h l]
  | .max a b => by
    simp only [Level.subst, level_subst_of_isIdLevelSubstS h a, level_subst_of_isIdLevelSubstS h b]
  | .imax a b => by
    simp only [Level.subst, level_subst_of_isIdLevelSubstS h a, level_subst_of_isIdLevelSubstS h b]

theorem level_substPW_of_isIdLevelSubstS {ks : List LevelParam} {us : List Level}
    (h : isIdLevelSubstS ks us = true) (pw : PropWhen) :
    Level.substPW ks us pw = pw := by
  unfold Level.substPW
  have hfn : (fun n => Level.zeronessOf (Level.subst.go ks us n)) = (fun n => .ifAllZero [n]) :=
    funext fun n => by rw [level_subst_go_of_isIdLevelSubstS ks us n h]; rfl
  rw [hfn]
  exact PropWhen.bindZ_unit pw

theorem instantiateLevelParams_of_isIdLevelSubstS {ks : List LevelParam} {us : List Level}
    (h : isIdLevelSubstS ks us = true) : ∀ (e : Expr md), e.instantiateLevelParams ks us = e
  | .bvar _ => rfl
  | .fvar _ ty => by
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_isIdLevelSubstS h ty]
  | .sort u => by simp only [Expr.instantiateLevelParams, level_subst_of_isIdLevelSubstS h u]
  | .const _ vs => by
    simp only [Expr.instantiateLevelParams]
    congr 1
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.map_cons, level_subst_of_isIdLevelSubstS h v, ih]
  | .app f a => by
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_isIdLevelSubstS h f,
      instantiateLevelParams_of_isIdLevelSubstS h a]
  | .lam ty body m => by
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_isIdLevelSubstS h ty,
      instantiateLevelParams_of_isIdLevelSubstS h body, level_substPW_of_isIdLevelSubstS h m.pw]
  | .forallE ty body m => by
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_isIdLevelSubstS h ty,
      instantiateLevelParams_of_isIdLevelSubstS h body, level_substPW_of_isIdLevelSubstS h m.pw]
  | .letE ty val body _ => by
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_isIdLevelSubstS h ty,
      instantiateLevelParams_of_isIdLevelSubstS h val,
      instantiateLevelParams_of_isIdLevelSubstS h body]
  | .lit _ => rfl
  | .proj _ _ sub => by
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_isIdLevelSubstS h sub]

theorem level_subst_of_not_hasParam {ks : List LevelParam} {us : List Level} :
    ∀ {u : Level}, levelHasParam u = false → Level.subst ks us u = u
  | .zero, _ => rfl
  | .param _, h => by simp [levelHasParam] at h
  | .succ l, h => by
    simp only [levelHasParam] at h
    simp only [Level.subst, level_subst_of_not_hasParam h]
  | .max a b, h => by
    simp only [levelHasParam, Bool.or_eq_false_iff] at h
    simp only [Level.subst, level_subst_of_not_hasParam h.1, level_subst_of_not_hasParam h.2]
  | .imax a b, h => by
    simp only [levelHasParam, Bool.or_eq_false_iff] at h
    simp only [Level.subst, level_subst_of_not_hasParam h.1, level_subst_of_not_hasParam h.2]

theorem instantiateLevelParams_of_not_hasLP {ks : List LevelParam} {us : List Level} :
    ∀ {e : Expr md}, e.hasLP = false → e.instantiateLevelParams ks us = e
  | .bvar _, _ => rfl
  | .lit _, _ => rfl
  | .fvar _ ty, h => by
    simp only [Expr.hasLP_fvar] at h
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_not_hasLP h]
  | .sort u, h => by
    simp only [Expr.hasLP_sort] at h
    simp only [Expr.instantiateLevelParams, level_subst_of_not_hasParam h]
  | .const _ vs, h => by
    simp only [Expr.hasLP_const] at h
    simp only [Expr.instantiateLevelParams]
    congr 1
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [levelsHaveParam, Bool.or_eq_false_iff] at h
      simp only [List.map_cons, level_subst_of_not_hasParam h.1, ih h.2]
  | .app f a, h => by
    simp only [Expr.hasLP_app, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_not_hasLP h.1,
      instantiateLevelParams_of_not_hasLP h.2]
  | .lam ty body m, h => by
    simp only [Expr.hasLP_lam, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_not_hasLP h.1.1,
      instantiateLevelParams_of_not_hasLP h.1.2, Level.substPW_eq_self h.2]
  | .forallE ty body m, h => by
    simp only [Expr.hasLP_forallE, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_not_hasLP h.1.1,
      instantiateLevelParams_of_not_hasLP h.1.2, Level.substPW_eq_self h.2]
  | .letE ty val body _, h => by
    simp only [Expr.hasLP_letE, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_not_hasLP h.1.1,
      instantiateLevelParams_of_not_hasLP h.1.2, instantiateLevelParams_of_not_hasLP h.2]
  | .proj _ _ sub, h => by
    simp only [Expr.hasLP_proj] at h
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_not_hasLP h]

theorem instantiateLevelParams_of_skip {ks : List LevelParam} {us : List Level} {e : Expr md}
    (h : (isIdLevelSubstS ks us || !e.hasLP) = true) :
    e.instantiateLevelParams ks us = e := by
  rcases Bool.or_eq_true_iff.mp h with hid | hlp
  · exact instantiateLevelParams_of_isIdLevelSubstS hid e
  · exact instantiateLevelParams_of_not_hasLP (Bool.not_eq_true' _ ▸ hlp)

/-- The level-instantiated *type* of an already-looked-up stored constant `n`,
short-circuiting identity level substitutions and LP-free types directly by
pointer (zero `(n, us)` tuple allocation, zero `constTyAt` probe/insert, zero
`instLevelParamsXP`). -/
@[specialize md] def constTyAtWithM (n : Key md) (cv : ConstantVal md) (us : List Level) :
    (CheckCM md) (Expr md) :=
  if isIdLevelSubstS cv.levelParams us || !cv.type.hasLP then pure cv.type
  else do
    let hit? ← modifyGet fun s => (getPairExprC s.constTyAt n us, s)
    match hit? with
    | some i => pure i
    | none =>
      let i ← instLevelParamsM cv.levelParams us cv.type
      modify fun s =>
        let mp := s.constTyAt
        let s := { s with constTyAt := ∅ }
        { s with constTyAt := mp.insert (n, us) i }
      pure i

/-- The level-instantiated *type* of the stored constant `n`.
Short-circuits `us = []` directly through `fe.find?` + O(1) `!hasLP` cutoff
(zero `(n, [])` tuple allocation, zero `constTyAt` HashMap probe/insert). -/
@[specialize md] def constTyAtM (fe : FEnv md) (_nI : Key md) (n : Key md) (us : List Level) :
    (CheckCM md) (Expr md) :=
  match us with
  | [] =>
    match fe.find? n with
    | some ci =>
      let cv := ci.toConstantVal
      instLevelParamsM cv.levelParams [] cv.type
    | none => throw (.internal "constTyAtM: unknown constant")
  | _ :: _ => do
    let hit? ← modifyGet fun s => (s.constTyAt[(n, us)]?, s)
    match hit? with
    | some i => pure i
    | none =>
      match fe.find? n with
      | some ci =>
        let cv := ci.toConstantVal
        let i ← instLevelParamsM cv.levelParams us cv.type
        modify fun s =>
          let mp := s.constTyAt
          let s := { s with constTyAt := ∅ }
          { s with constTyAt := mp.insert (n, us) i }
        pure i
      | none => throw (.internal "constTyAtM: unknown constant")

/-- The level-instantiated *value* of an already-looked-up stored definition `n`,
short-circuiting identity level substitutions and LP-free values directly by
pointer (zero `(n, us)` tuple allocation, zero `constValAt` probe/insert, zero
`instLevelParamsXP`). -/
@[specialize md] def constValAtWithM (n : Key md) (cv : ConstantVal md) (v : Expr md)
    (us : List Level) : (CheckCM md) (Expr md) :=
  if isIdLevelSubstS cv.levelParams us || !v.hasLP then pure v
  else do
    let hit? ← modifyGet fun s => (getPairExprC s.constValAt n us, s)
    match hit? with
    | some i => pure i
    | none =>
      let i ← instLevelParamsM cv.levelParams us v
      modify fun s =>
        let mp := s.constValAt
        let s := { s with constValAt := ∅ }
        { s with constValAt := mp.insert (n, us) i }
      pure i

/-- The level-instantiated *value* of the stored definition `n`.
Short-circuits `us = []` directly through `fe.find?` + O(1) `!hasLP` cutoff. -/
@[specialize md] def constValAtM (fe : FEnv md) (_nI : Key md) (n : Key md) (us : List Level) :
    (CheckCM md) (Expr md) :=
  match us with
  | [] =>
    match fe.find? n with
    | some (.defnInfo cv v _) => instLevelParamsM cv.levelParams [] v
    | _ => throw (.internal "constValAtM: not a stored definition")
  | _ :: _ => do
    let hit? ← modifyGet fun s => (s.constValAt[(n, us)]?, s)
    match hit? with
    | some i => pure i
    | none =>
      match fe.find? n with
      | some (.defnInfo cv v _) =>
        let i ← instLevelParamsM cv.levelParams us v
        modify fun s =>
          let mp := s.constValAt
          let s := { s with constValAt := ∅ }
          { s with constValAt := mp.insert (n, us) i }
        pure i
      | _ => throw (.internal "constValAtM: not a stored definition")

/-- The level-instantiated right-hand side of an already-looked-up recursor rule
`rl` for constructor `j` of stored recursor `c`, short-circuiting identity level
substitutions and LP-free right-hand sides directly by pointer. -/
@[specialize md] def ruleRhsAtWithM (c j : Key md) (cv : ConstantVal md) (rl : RecRule md)
    (us : List Level) : (CheckCM md) (Expr md) :=
  if isIdLevelSubstS cv.levelParams us || !rl.rhs.hasLP then pure rl.rhs
  else do
    let hit? ← modifyGet fun s => (getTripleExprC s.ruleRhsAt c j us, s)
    match hit? with
    | some i => pure i
    | none =>
      let i ← instLevelParamsM cv.levelParams us rl.rhs
      modify fun s =>
        let mp := s.ruleRhsAt
        let s := { s with ruleRhsAt := ∅ }
        { s with ruleRhsAt := mp.insert (c, j, us) i }
      pure i

/-- The level-instantiated right-hand side of the rule for constructor
`j` of the stored recursor `c`. -/
@[specialize md] def ruleRhsAtM (fe : FEnv md) (_cI _jI : Key md) (c j : Key md) (us : List Level) :
    (CheckCM md) (Expr md) :=
  match us with
  | [] =>
    match fe.find? c with
    | some (.recInfo cv _ _ rules) =>
      match rules.find? (fun r' => r'.ctor == j) with
      | some rl => instLevelParamsM cv.levelParams [] rl.rhs
      | none => throw (.internal "ruleRhsAtM: no rule for constructor")
    | _ => throw (.internal "ruleRhsAtM: not a stored recursor")
  | _ :: _ => do
    let hit? ← modifyGet fun s => (s.ruleRhsAt[(c, j, us)]?, s)
    match hit? with
    | some i => pure i
    | none =>
      match fe.find? c with
      | some (.recInfo cv _ _ rules) =>
        match rules.find? (fun r' => r'.ctor == j) with
        | some rl =>
          let i ← instLevelParamsM cv.levelParams us rl.rhs
          modify fun s =>
            let mp := s.ruleRhsAt
            let s := { s with ruleRhsAt := ∅ }
            { s with ruleRhsAt := mp.insert (c, j, us) i }
          pure i
        | none => throw (.internal "ruleRhsAtM: no rule for constructor")
      | _ => throw (.internal "ruleRhsAtM: not a stored recursor")

/-! ## B12: Recursor rule-body prefix folding and direct ι-β helpers -/

/-- Drop the last `k` arguments of an application spine by pointer (zero allocation). -/
def dropArgsC : Nat → Expr md → Expr md
  | k + 1, .app f _ .. => dropArgsC k f
  | _, e => e

/-- Peel `k` leading `λ`-binders by pointer (zero allocation). -/
def lamBodyN : Nat → Expr md → Expr md
  | k + 1, .lam _ body _ .. => lamBodyN k body
  | _, e => e

/-- Check whether `e` has `k` leading `λ`-binders whose substituted `PropWhen`
all satisfy `mode.betaSkip`. Short-circuits `.trusted` without touching levels
and `.never` without allocating `Level.substPW`. -/
@[specialize mode md] def allLamBetaSkip (mode : CheckMode)
    (lps : @& List LevelParam) (us : @& List Level) : Nat → @& Expr md → Bool
  | 0, _ => true
  | k + 1, .lam _ body mb .. =>
    (match mode with
     | .trusted => true
     | .verified => mb.pw.isNever || (Level.substPW lps us mb.pw).isNever) &&
    allLamBetaSkip mode lps us k body
  | _ + 1, _ => false

theorem substPW_never (lps : List LevelParam) (us : List Level) :
    Level.substPW lps us .never = .never := by
  unfold Level.substPW
  exact PropWhen.bindZ_never _

theorem verified_betaSkip_short (lps : List LevelParam) (us : List Level) (pw : PropWhen) :
    (pw.isNever || (Level.substPW lps us pw).isNever) = (Level.substPW lps us pw).isNever := by
  cases h : pw.isNever with
  | false => rfl
  | true =>
    have hp : pw = .never := PropWhen.isNever_iff.mp h
    rw [hp, substPW_never, PropWhen.isNever_never]
    rfl

/-- Fast level-parameter substitution for plain recursor rules' constructor
level parameters (`(params.map Level.param).map (Level.subst ks us)`),
eliminating intermediate `List Level` allocations for 0/1-parameter constructors. -/
@[inline] def substLevelParamsC (ks : @& List LevelParam) (us : @& List Level) :
    List LevelParam → List Level
  | [] => []
  | [p] =>
    match ks, us with
    | k₀ :: _, [_] => if p == k₀ then us else [Level.subst.go ks us p]
    | k₀ :: k₁ :: _, _ :: uTail =>
      match uTail with
      | [_] =>
        if p == k₀ then [Level.subst.go ks us p]
        else if p == k₁ then uTail
        else [Level.subst.go ks us p]
      | _ => [Level.subst.go ks us p]
    | _, _ => [Level.subst.go ks us p]
  | params => params.map (Level.subst.go ks us)

theorem substLevelParamsC_eq (ks : List LevelParam) (us : List Level)
    (params : List LevelParam) :
    substLevelParamsC ks us params = (params.map Level.param).map (Level.subst ks us) := by
  rw [List.map_map]
  have hcomp : Level.subst ks us ∘ Level.param = Level.subst.go ks us := rfl
  rw [hcomp]
  cases params with
  | nil => rfl
  | cons p ps =>
    cases ps with
    | nil =>
      unfold substLevelParamsC
      cases ks with
      | nil => rfl
      | cons k₀ ks' =>
        cases us with
        | nil => rfl
        | cons u₀ us' =>
          cases us' with
          | nil =>
            dsimp only
            by_cases h : p = k₀
            · subst h; simp [Level.subst.go]
            · simp [h]
          | cons u₁ us'' =>
            cases ks' with
            | nil => rfl
            | cons k₁ ks'' =>
              cases us'' with
              | nil =>
                dsimp only
                by_cases h0 : p = k₀
                · subst h0; simp
                · by_cases h1 : p = k₁
                  · subst h1
                    simp [h0, Ne.symm h0, Level.subst.go]
                  · simp [h0, h1]
              | cons _ _ => rfl
    | cons _ _ => rfl

/-- The prefix node `r.{us} #(k + m - 1) … #k` (`m` arguments, the last `bvar k`). -/
def prefixNode (r : Key md) (us : List Level) : Nat → Nat → Expr md
  | 0, _ => .const r us
  | m + 1, k => .app (prefixNode r us m (k + 1)) (.bvar k)

/-- Decide whether `e` is the prefix node `prefixNode r us m k`. -/
@[specialize md] def prefixNodeB (r : @& Key md) (us : @& List Level) :
    Nat → Nat → @& Expr md → Bool
  | 0, _, .const n vs .. => n == r && vs == us
  | m + 1, k, .app f (.bvar i ..) .. => i == k && prefixNodeB r us m (k + 1) f
  | _, _, _ => false

/-- The plain descent of `foldPrefixC` (B12 / con-leche #670): replaces every
hypothesis prefix `r.{us} #(k + rP - 1) … #k` by `bvar (k + rP)`. -/
def foldPrefixP (r : Key md) (us : List Level) (rP : Nat) (e : Expr md) (k : Nat) : Expr md :=
  if e.bvarB ≤ k then e else
  match e with
  | .bvar .. | .fvar .. | .sort .. | .const .. | .lit .. => e
  | .app f a .. =>
    if prefixNodeB r us rP k (.app f a) then Expr.mkBvar (k + rP)
    else Expr.mkApp (foldPrefixP r us rP f k) (foldPrefixP r us rP a k)
  | .lam ty body m .. =>
    Expr.mkLam (foldPrefixP r us rP ty k) (foldPrefixP r us rP body (k + 1)) m
  | .forallE ty body m .. =>
    Expr.mkForallE (foldPrefixP r us rP ty k) (foldPrefixP r us rP body (k + 1)) m
  | .letE ty val body l .. =>
    Expr.mkLetE (foldPrefixP r us rP ty k) (foldPrefixP r us rP val k)
      (foldPrefixP r us rP body (k + 1)) l
  | .proj sn i sub .. => Expr.mkProj sn i (foldPrefixP r us rP sub k)

theorem foldPrefixP_cut {r : Key md} {us : List Level} {rP : Nat} {e : Expr md} {k : Nat}
    (h : e.bvarB ≤ k) : foldPrefixP r us rP e k = e := by
  rw [foldPrefixP.eq_def]; simp [h]

/-- Child step of `foldPrefixXP`: cutoff, compound test, exclusivity read. -/
@[inline] def enterFP (r : @& Key md) (us : @& List Level) (rP : Nat) (e : @& Expr md) (k : Nat)
    (memo : Expr.MemoXP (foldPrefixP r us rP))
    (rec : (hcut : ¬ e.bvarB ≤ k) → Squash (Expr.ResXP (foldPrefixP r us rP) e k)) :
    Squash (Expr.ResXP (foldPrefixP r us rP) e k) :=
  if hcut : e.bvarB ≤ k then Squash.mk (⟨e, (foldPrefixP_cut hcut).symm⟩, memo)
  else if !Expr.isCompound e then rec hcut
  else withExcl e fun excl =>
    if excl then rec hcut else memo.shared e k fun _ => rec hcut

/-- Memoized DAG walk for `foldPrefixC`. -/
@[specialize md] def foldPrefixXP (r : @& Key md) (us : @& List Level) (rP : Nat)
    (memo : Expr.MemoXP (foldPrefixP r us rP))
    (e : @& Expr md) (k : Nat) (hcut : ¬ e.bvarB ≤ k) :
    Squash (Expr.ResXP (foldPrefixP r us rP) e k) :=
  match hm : e with
  | .bvar i .. => Squash.mk (⟨.bvar i, by rw [foldPrefixP]; simp [hcut]⟩, memo)
  | .fvar idx ty .. => Squash.mk (⟨.fvar idx ty, by rw [foldPrefixP]; simp [hcut]⟩, memo)
  | .sort u .. => Squash.mk (⟨.sort u, by rw [foldPrefixP]; simp [hcut]⟩, memo)
  | .const n us' .. => Squash.mk (⟨.const n us', by rw [foldPrefixP]; simp [hcut]⟩, memo)
  | .lit l .. => Squash.mk (⟨.lit l, by rw [foldPrefixP]; simp [hcut]⟩, memo)
  | .app f a .. =>
    if hp : prefixNodeB r us rP k e then
      Squash.mk (⟨Expr.mkBvar (k + rP), by rw [hm] at hp; rw [foldPrefixP]; simp [hcut, hp]⟩, memo)
    else
    enterFP r us rP f k memo (fun h => foldPrefixXP r us rP memo f k h) |>.lift fun (⟨f', hf⟩, memo) =>
    enterFP r us rP a k memo (fun h => foldPrefixXP r us rP memo a k h) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨Expr.mkApp f' a', by rw [hm] at hp; rw [foldPrefixP]; simp [hcut, hp, hf, ha, Expr.mkApp]⟩, memo)
  | .lam ty body m .. =>
    enterFP r us rP ty k memo (fun h => foldPrefixXP r us rP memo ty k h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterFP r us rP body (k + 1) memo (fun h => foldPrefixXP r us rP memo body (k + 1) h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨Expr.mkLam ty' b' m, by rw [foldPrefixP]; simp [hcut, ht, hb, Expr.mkLam]⟩, memo)
  | .forallE ty body m .. =>
    enterFP r us rP ty k memo (fun h => foldPrefixXP r us rP memo ty k h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterFP r us rP body (k + 1) memo (fun h => foldPrefixXP r us rP memo body (k + 1) h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨Expr.mkForallE ty' b' m, by rw [foldPrefixP]; simp [hcut, ht, hb, Expr.mkForallE]⟩, memo)
  | .letE ty val body l .. =>
    enterFP r us rP ty k memo (fun h => foldPrefixXP r us rP memo ty k h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterFP r us rP val k memo (fun h => foldPrefixXP r us rP memo val k h) |>.lift fun (⟨v', hv⟩, memo) =>
    enterFP r us rP body (k + 1) memo (fun h => foldPrefixXP r us rP memo body (k + 1) h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨Expr.mkLetE ty' v' b' l, by rw [foldPrefixP]; simp [hcut, ht, hv, hb, Expr.mkLetE]⟩, memo)
  | .proj sn i sub .. =>
    enterFP r us rP sub k memo (fun h => foldPrefixXP r us rP memo sub k h) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨Expr.mkProj sn i s', by rw [foldPrefixP]; simp [hcut, hs, Expr.mkProj]⟩, memo)

/-- Fold every induction-hypothesis prefix `r.{us} #(k + rP - 1) … #k` inside `e`
into `bvar (k + rP)` in one memoized DAG walk. -/
@[specialize md] def foldPrefixC (r : Key md) (us : List Level) (rP : Nat)
    (e : @& Expr md) (k : Nat) : Expr md :=
  if hcut : e.bvarB ≤ k then e else
  Expr.resTerm (foldPrefixXP r us rP none e k hcut)

theorem foldPrefixC_eqP (r : Key md) (us : List Level) (rP : Nat) (e : Expr md) (k : Nat) :
    foldPrefixC r us rP e k = foldPrefixP r us rP e k := by
  rw [foldPrefixC]
  split
  · rename_i hcut; exact (foldPrefixP_cut hcut).symm
  · exact Expr.resTerm_eq _

/-- Canonical folded rule body (specification value cached by `ruleBodyAtWithM`). -/
def foldedRuleBody (c : Key md) (lps : List LevelParam) (us : List Level)
    (rP : Nat) (rl : RecRule md) : Expr md :=
  foldPrefixP c us rP
    ((lamBodyN (rP + rl.nfields) rl.rhs).instantiateLevelParams lps us) rl.nfields

/-- The level-instantiated, prefix-folded body of recursor rule `rl` under its
`rP + rl.nfields` outer `λ`-binders (B12 / con-leche #670). Short-circuits
non-recursive rules with identity/LP-free bodies directly by pointer without
touching `ruleBodyAt`. -/
@[specialize md] def ruleBodyAtWithM (c j : Key md) (cv : ConstantVal md) (rl : RecRule md)
    (rP : Nat) (us : List Level) : (CheckCM md) (Expr md) :=
  let rawBody := lamBodyN (rP + rl.nfields) rl.rhs
  let skipInst := isIdLevelSubstS cv.levelParams us || !rawBody.hasLP
  if rawBody.bvarB ≤ rl.nfields && skipInst then pure rawBody
  else do
    let hit? ← modifyGet fun s => (getTripleExprC s.ruleBodyAt c j us, s)
    match hit? with
    | some i => pure i
    | none =>
      let b := if skipInst then rawBody else Expr.instLevelParams cv.levelParams us rawBody
      let i := foldPrefixC c us rP b rl.nfields
      modify fun s =>
        let mp := s.ruleBodyAt
        let s := { s with ruleBodyAt := ∅ }
        { s with ruleBodyAt := mp.insert (c, j, us) i }
      pure i

/-- Drop the environment-dependent caches (an environment transition
inside a declaration).  The environment-independent components — the
level-operation memos, whose entries are exact — survive. -/
@[inline] def CState.flushed (s : CState md) : CState md :=
  { s with
      constTyAt := {}, constValAt := {}, ruleRhsAt := {}, ruleBodyAt := {},
      whnfCoreC := {}, whnfCoreCheapC := {}, whnfC := {}, inferC := {}, inferIOC := {},
      defeqC := {}, annotC := {}, instC := {} }

@[inline] def flushC : (CheckCM md) Unit := modify (·.flushed)

/-- Drop every memo cache while keeping `core`. -/
@[inline] def CState.reset (s : CState md) : CState md := { core := s.core }

/-- Start a declaration from a fresh memo state (preserving `core`): the step
of the declaration fold then reads no memo from the state it is given
(`annotDeclStep_state_irrel`), and phase A's results depend only on the
declaration, the index, and `core`.  The flushes inside a block (an environment
transition) keep the level memos. -/
@[inline] def resetC : (CheckCM md) Unit := modify (·.reset)


/-! ## The parsed-index driver's syntactic guards

`Expr.constsResolveF` as a memoized `Expr` DAG walk (the counterpart
of `constsResolveFIGo`): the tree-walking `Expr` version is what makes
the `Expr`-typed driver quadratic — or worse — on shared declarations.

The walk is the substitution walks' design over a `Bool`
(`IxCK/Kernel/Cached/ExprOpsC.lean`, "The `Bool`-valued walks"): a plain
descent `constsResolveFP`, a child step that reads `withExclusive`
(`IxCK/Kernel/Exclusive.lean`) on the BORROWED node, and a walk
carrying its own proof against the plain descent, memoising only what
the read reports shared, under the node's address as key.  There is no
cutoff — no cached field decides whether a constant resolves — so the
structural per-call `Std.HashMap` this replaced recorded
EVERY node it met, leaves included; this walk decides `bvar`, `sort`,
`lit` and `const` directly, never records them, and probes only a
compound node (`fvar` included: its annotation is descended) that
`withExclusive` reports shared.  `fe` is read-only and borrowed. -/

/-- The plain descent of `constsResolveFC`: the reference the walk is
verified against (`constsResolveFP_spec`,
`IxCK/Kernel/Verify/Cached/GuardsC.lean`, is the equation to
`Expr.constsResolveF`). -/
def constsResolveFP (fe : FEnv md) (e : Expr md) : Bool :=
  match e with
  | .bvar .. | .sort .. => true
  | .lit (.natVal _) .. =>
    (fe.find? natName).isSome && (fe.find? natZeroName).isSome &&
      (fe.find? natSuccName).isSome
  | .lit (.strVal _) .. =>
    (fe.find? natName).isSome && (fe.find? natZeroName).isSome &&
      (fe.find? natSuccName).isSome && (fe.find? stringName).isSome &&
      (fe.find? stringOfListName).isSome &&
      (fe.find? listName).isSome && (fe.find? listNilName).isSome &&
      (fe.find? listConsName).isSome && (fe.find? charName).isSome &&
      (fe.find? charOfNatName).isSome
  | .const nm _ .. => (fe.find? nm).isSome
  | .fvar _ ty .. => constsResolveFP fe ty
  | .app f a .. => constsResolveFP fe f && constsResolveFP fe a
  | .lam ty body _ .. | .forallE ty body _ .. =>
    constsResolveFP fe ty && constsResolveFP fe body
  | .letE ty val body .. =>
    constsResolveFP fe ty && constsResolveFP fe val && constsResolveFP fe body
  | .proj sn _ sub .. => (fe.find? sn).isSome && constsResolveFP fe sub

/-- Non-compound child of `constsResolveFXP` handled inline without pair allocation. -/
@[inline] def leafCRF (fe : @& (FEnv md)) (e : @& (Expr md))
    (hc : (!Expr.isCompoundF e) = true) :
    { r : Bool // r = constsResolveFP fe e } :=
  match e with
  | .bvar .. | .sort .. => ⟨true, by rw [constsResolveFP]⟩
  | .lit (.natVal _) .. =>
    ⟨(fe.find? natName).isSome && (fe.find? natZeroName).isSome &&
      (fe.find? natSuccName).isSome, by rw [constsResolveFP]⟩
  | .lit (.strVal _) .. =>
    ⟨(fe.find? natName).isSome && (fe.find? natZeroName).isSome &&
      (fe.find? natSuccName).isSome && (fe.find? stringName).isSome &&
      (fe.find? stringOfListName).isSome &&
      (fe.find? listName).isSome && (fe.find? listNilName).isSome &&
      (fe.find? listConsName).isSome && (fe.find? charName).isSome &&
      (fe.find? charOfNatName).isSome, by rw [constsResolveFP]⟩
  | .const nm _ .. => ⟨(fe.find? nm).isSome, by rw [constsResolveFP]⟩
  | .fvar .. | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. =>
    absurd hc (by simp [Expr.isCompoundF])

/-- The child step of `constsResolveFXP`: the compound test, then the
exclusivity read (there is no cutoff). -/
@[inline] def enterCRF (fe : @& (FEnv md)) (e : @& (Expr md))
    (memo : Expr.MemoB0 (constsResolveFP fe))
    (rec : Unit → Squash (Expr.ResB0 (constsResolveFP fe) e)) :
    Squash (Expr.ResB0 (constsResolveFP fe) e) :=
  if hc : !Expr.isCompoundF e then Squash.mk (leafCRF fe e hc, memo) else
  withExcl e fun excl =>
    if excl then rec () else memo.shared e fun _ => rec ()

/-- The walk of `constsResolveFC`. -/
@[specialize md] def constsResolveFXP (fe : @& (FEnv md)) (memo : Expr.MemoB0 (constsResolveFP fe))
    (e : @& (Expr md)) : Squash (Expr.ResB0 (constsResolveFP fe) e) :=
  match e with
  | .fvar _ ty .. =>
    enterCRF fe ty memo (fun _ => constsResolveFXP fe memo ty) |>.lift fun (⟨rt, ht⟩, memo) =>
    Squash.mk (⟨rt, by rw [constsResolveFP, ← ht]⟩, memo)
  | .app f a .. =>
    enterCRF fe f memo (fun _ => constsResolveFXP fe memo f) |>.lift fun (⟨rf, hf⟩, memo) =>
    match rf, hf with
    | true, hf =>
      enterCRF fe a memo (fun _ => constsResolveFXP fe memo a) |>.lift fun (⟨ra, ha⟩, memo) =>
      Squash.mk (⟨ra, by rw [constsResolveFP, ← hf, ← ha, Bool.true_and]⟩, memo)
    | false, hf =>
      Squash.mk (⟨false, by rw [constsResolveFP, ← hf, Bool.false_and]⟩, memo)
  | .lam ty body _ .. | .forallE ty body _ .. =>
    enterCRF fe ty memo (fun _ => constsResolveFXP fe memo ty) |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterCRF fe body memo (fun _ => constsResolveFXP fe memo body) |>.lift
        fun (⟨rb, hb⟩, memo) =>
      Squash.mk (⟨rb, by rw [constsResolveFP, ← ht, ← hb, Bool.true_and]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [constsResolveFP, ← ht, Bool.false_and]⟩, memo)
  | .letE ty val body .. =>
    enterCRF fe ty memo (fun _ => constsResolveFXP fe memo ty) |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterCRF fe val memo (fun _ => constsResolveFXP fe memo val) |>.lift
        fun (⟨rv, hv⟩, memo) =>
      match rv, hv with
      | true, hv =>
        enterCRF fe body memo (fun _ => constsResolveFXP fe memo body) |>.lift
          fun (⟨rb, hb⟩, memo) =>
        Squash.mk (⟨rb, by rw [constsResolveFP, ← ht, ← hv, ← hb]; simp⟩, memo)
      | false, hv =>
        Squash.mk (⟨false, by rw [constsResolveFP, ← ht, ← hv]; simp⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [constsResolveFP, ← ht]; simp⟩, memo)
  | .proj sn _ sub .. =>
    if hfind : (fe.find? sn).isSome = true then
      enterCRF fe sub memo (fun _ => constsResolveFXP fe memo sub) |>.lift
        fun (⟨rs, hs⟩, memo) =>
      Squash.mk (⟨rs, by rw [constsResolveFP, ← hs, hfind, Bool.true_and]⟩, memo)
    else
      Squash.mk (⟨false, by rw [constsResolveFP]; simp [hfind]⟩, memo)
  | .bvar i => Squash.mk (leafCRF fe (.bvar i) rfl, memo)
  | .sort u => Squash.mk (leafCRF fe (.sort u) rfl, memo)
  | .lit l => Squash.mk (leafCRF fe (.lit l) rfl, memo)
  | .const nm us => Squash.mk (leafCRF fe (.const nm us) rfl, memo)

/-- The cached `Expr.constsResolveF fe` (one memoized DAG walk). -/
@[specialize md] def constsResolveFC (fe : FEnv md) (e : Expr md) : Bool :=
  Expr.resBool (constsResolveFXP fe none e)

/-- Count remaining compound-node budget for `constsResolveFCFast`: returns `> 0`
when `e` has strictly fewer than `rem` compound nodes. -/
@[specialize md] def crfSizeLeft (e : @& Expr md) (rem : Nat) : Nat :=
  match rem with
  | 0 => 0
  | n + 1 =>
    match e with
    | .bvar .. | .sort .. | .lit .. | .const .. => n + 1
    | .fvar _ ty => crfSizeLeft ty n
    | .app f a =>
      let n' := crfSizeLeft f n
      if n' == 0 then 0 else crfSizeLeft a n'
    | .lam ty body _ | .forallE ty body _ =>
      let n' := crfSizeLeft ty n
      if n' == 0 then 0 else crfSizeLeft body n'
    | .letE ty val body _ =>
      let n' := crfSizeLeft ty n
      if n' == 0 then 0 else
        let n'' := crfSizeLeft val n'
        if n'' == 0 then 0 else crfSizeLeft body n''
    | .proj _ _ sub => crfSizeLeft sub n

/-- Direct bare-`Bool` constant-resolution walk for small expressions: zero
`HashMap`, zero `Prod`, zero `Squash`, zero `withExclusive` overhead. -/
@[specialize md] def constsResolveFDirect (fe : @& FEnv md) (e : @& Expr md) : Bool :=
  match e with
  | .bvar .. | .sort .. => true
  | .lit (.natVal _) .. =>
    (fe.find? natName).isSome && (fe.find? natZeroName).isSome &&
      (fe.find? natSuccName).isSome
  | .lit (.strVal _) .. =>
    (fe.find? natName).isSome && (fe.find? natZeroName).isSome &&
      (fe.find? natSuccName).isSome && (fe.find? stringName).isSome &&
      (fe.find? stringOfListName).isSome &&
      (fe.find? listName).isSome && (fe.find? listNilName).isSome &&
      (fe.find? listConsName).isSome && (fe.find? charName).isSome &&
      (fe.find? charOfNatName).isSome
  | .const nm _ .. => (fe.find? nm).isSome
  | .fvar _ ty .. => constsResolveFDirect fe ty
  | .app f a .. => constsResolveFDirect fe f && constsResolveFDirect fe a
  | .lam ty body _ .. | .forallE ty body _ .. =>
    constsResolveFDirect fe ty && constsResolveFDirect fe body
  | .letE ty val body .. =>
    constsResolveFDirect fe ty && constsResolveFDirect fe val && constsResolveFDirect fe body
  | .proj sn _ sub .. => (fe.find? sn).isSome && constsResolveFDirect fe sub

private theorem constsResolveFDirect_eq (fe : FEnv md) :
    ∀ e : Expr md, constsResolveFDirect fe e = constsResolveFP fe e
  | .bvar _ => rfl
  | .sort _ => rfl
  | .lit (.natVal _) => rfl
  | .lit (.strVal _) => rfl
  | .const _ _ => rfl
  | .fvar _ ty => constsResolveFDirect_eq fe ty
  | .app f a => by
    rw [constsResolveFDirect, constsResolveFP, constsResolveFDirect_eq fe f,
      constsResolveFDirect_eq fe a]
  | .lam ty body _ => by
    rw [constsResolveFDirect, constsResolveFP, constsResolveFDirect_eq fe ty,
      constsResolveFDirect_eq fe body]
  | .forallE ty body _ => by
    rw [constsResolveFDirect, constsResolveFP, constsResolveFDirect_eq fe ty,
      constsResolveFDirect_eq fe body]
  | .letE ty val body _ => by
    rw [constsResolveFDirect, constsResolveFP, constsResolveFDirect_eq fe ty,
      constsResolveFDirect_eq fe val, constsResolveFDirect_eq fe body]
  | .proj _ _ sub => by
    rw [constsResolveFDirect, constsResolveFP, constsResolveFDirect_eq fe sub]

/-- Executed `constsResolveFC`: skips memoization on expressions with fewer than
24 compound nodes (`constsResolveFDirect`), falling back to the pointer-keyed
memoized DAG walk otherwise. -/
@[specialize md] def constsResolveFCFast (fe : FEnv md) (e : Expr md) : Bool :=
  if crfSizeLeft e 24 != 0 then constsResolveFDirect fe e
  else Expr.resBool (constsResolveFXP fe none e)

@[csimp] theorem constsResolveFC_eq_fast : @constsResolveFC = @constsResolveFCFast := by
  funext md fe e
  unfold constsResolveFC constsResolveFCFast
  split
  · rw [Expr.resBool_eq, constsResolveFDirect_eq]
  · rfl

end Ix.Kernel.Cached
