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
def fastCheckFuel : Nat := sorry

/-- Convert a fueled `Option α` into `SilentM md α`. -/
@[inline] def liftOptSilent {α : Type} : Option α → SilentM md α := sorry

/-- Whether `c` is one of the fourteen certified binary `Nat` fast-path ops. -/
@[inline] def isNatBinOp : Key md → Bool := sorry

/-- Cheap O(1) literal test (zero wildcard join point). -/
@[inline] def exprIsLitFO : Expr md → Bool := sorry

/-- Cheap O(1) lambda tag test (zero wildcard join point). -/
@[inline] def exprIsLamFO : Expr md → Bool := sorry

/-- Cheap O(1) test for expressions that `whnfCore` may inspect beyond returning `.ok e`
(`.app`, `.proj`, `.letE`, `.bvar`), avoiding cross-circuit calls on values. -/
@[inline] def exprNeedsWhnfCoreFO : Expr md → Bool := sorry

@[inline] def proofFastIsYesFO : ProofFastResult → Bool := sorry

@[inline] def proofFastIsNoFO : ProofFastResult → Bool := sorry

/-- Pure 2-arg check that the first `n` leading `∀` binders of `ty` all carry
`.never` `BinderMeta` (globally memoized by `(ty, n)`). -/
def slotsNeverFO : Expr md → Nat → Bool := sorry

/-- Single-pass spine view with arguments in outermost-first (reversed) order. -/
structure AppSpineRev (md : Mode) where
  fn : Expr md
  argsRev : List (Expr md)

/-- 1-argument memoized spine decomposition collecting arguments in last-to-first
order (zero reversal, shared across `classifyStuckFO` and `closedCtorHead*`). -/
def collectAppSpineRev (e : Expr md) : AppSpineRev md := sorry

/-- Output of peeling leading `.never`-gated λ binders over closed arguments. -/
structure BetaPeelStep (md : Mode) where
  expr : Expr md
  subsRev : List (Expr md)
  rest : List (Expr md)

/-- Pure 3-arg `.never`-gated λ-spine peeler outside `reduceNatFast._mutual`
(zero `fuel`, zero `ctx`, zero `depth`, zero per-arg `bvarBoundFO`). -/
def peelBetaNeverFO (e : Expr md) (subsRev : List (Expr md))
    (args : List (Expr md)) : BetaPeelStep md := sorry

/-- Dispatch action after `runBetaPeelNeverFO` over closed `args`. -/
inductive BetaPeelAction (md : Mode) where
  | done (e' : Expr md)
  | cont (e' : Expr md)
  | cert (lamFn : Expr md) (subsRev : List (Expr md)) (rest : List (Expr md))

/-- Pure 2-arg `.never`-β fast path: peels all leading `.never` λs, runs ONE bulk
`instantiateListClosedFO` at exit when peeled completely, or returns `.cert` only
upon hitting a rare non-`.never` λ binder. -/
def runBetaPeelNeverFO (fn : Expr md) (args : List (Expr md)) : BetaPeelAction md := sorry

/-- Pure 2-arg direct ι-rule reduct builder: when `rhsInst` is a `.lam` and all
`rhsArgs` are bvar-closed, peels leading `.never` λs via `peelBetaNeverFO` and
runs one bulk `instantiateListClosedFO` instead of constructing an intermediate
β-redex spine via `Expr.mkAppN`. -/
def iotaApplyRhsFO (rhsInst : Expr md) (rhsArgs : List (Expr md)) : Expr md := sorry

/-- Cheap O(1) syntactic filter for ALL kernel native ops (`Nat` + 19 non-`Nat` ops):
1-arg or 2-arg `.app` headed by `.const (.role _) []`, OR 3-arg `.app` headed by
`.const (.role .bitVecUlt) []` (role index 86). Zero `ctx` load, zero calls. -/
@[inline] def isNativeRedCandidate : Expr md → Bool := sorry

/-- Check whether `k` is one of the 7 arity-1 non-`Nat` primitive op role keys. -/
@[inline] def isPrimUn1KeyFO : Key md → Bool := sorry

/-- Check whether `k` is one of the 11 arity-2 non-`Nat` primitive op role keys. -/
@[inline] def isPrimBin2KeyFO : Key md → Bool := sorry

/-- Cheap O(1) syntactic filter for the only expression shapes that
`reduceNatFast` can ever reduce (1-arg or 2-arg level-0 `.role` op),
avoiding cross-circuit calls to `reduceNatFast` on non-`Nat` terms. -/
@[inline] def isNatRedCandidate : Expr md → Bool := sorry

/-- First-order check that every `(idx, ty)` leaf in `xs` occurs in `ys`
(replaces `xs.all (fun l => ys.contains l)` without closures). -/
def fvarLeavesSubset : List (Nat × Expr md) → List (Nat × Expr md) → Bool := sorry

/-- First-order check that every `.fvar idx ty` occurring in `e` has a
well-scoped type annotation (`ty.wscopedB idx = true`). 1-argument function
memoizable by heap pointer across all depths; skips closed subtrees in O(1). -/
def fvarTypesWscopedFO (e : Expr md) : Bool := sorry

/-- First-order exact `Expr.wscopedB d e`: O(1) shallow range check
(`fvarBoundFO e ≤ d`) followed by 1-argument pointer-memoized
`fvarTypesWscopedFO`. -/
@[inline] def wscopedFO (d : Nat) (e : Expr md) : Bool := sorry

/-- First-order `es.all (·.wscopedB d)` without closures. -/
def exprListWscopedFO (d : Nat) : List (Expr md) → Bool := sorry

/-- Direct structural membership `(idx, ty) ∈ e.fvarLeaves` without allocating
`fvarLeaves` lists or calling `List.append`. Prunes subtrees with
`fvarBoundFO e ≤ idx` in O(1) (sound unconditionally, exact on well-scoped
terms) and memoizes globally on `(idx, ty, e)` across DAGs. -/
def exprHasFvarLeafFO (idx : Nat) (ty : Expr md) (e : Expr md) : Bool := sorry

/-- Direct structural subset check `e.fvarLeaves ⊆ target.fvarLeaves` without
allocating `fvarLeaves` lists or calling `List.append`. Skips closed subtrees
in O(1), uses hereditary closure on `.fvar` leaves (checking `(idx, ty)` once
in `target` without re-walking `ty`), and memoizes on `(target, e)`. -/
def exprFvarLeavesSubFO (target : Expr md) (e : Expr md) : Bool := sorry

/-- First-order check that every expression in `es` has all its `fvar` leaves
present in `target` (zero `List.append`, zero `Expr.fvarLeaves`). -/
def exprListFvarLeavesSubFO (target : Expr md) : List (Expr md) → Bool := sorry

/-- First-order lookup of the recursor rule matching constructor key `cj`
(replaces `rules.find? (fun r' => r'.ctor == cj)` without closures). -/
def findRecRuleByCtor (cj : Key md) : List (RecRule md) → Option (RecRule md) := sorry

/-- Whether `a` and `b` are both applications headed by the same constant name
or the same free-variable index (cheap O(spine depth) gate for `defeqCoreFast`'s
pre-`propIrrel` / pre-delta spine congruence fast path). -/
def sameAppHeadFast (a b : Expr md) : Bool := sorry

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

def exprAsSort? : Expr md → Option Level := sorry

def exprAsFvarIdx? : Expr md → Option Nat := sorry

def exprAsConst? : Expr md → Option (ConstHead md) := sorry

def exprAsLam? : Expr md → Option (BinderParts md) := sorry

def exprAsForall? : Expr md → Option (BinderParts md) := sorry

def extractBinderPair (isForall : Bool) (a b : Expr md) : Option (BinderPair md) := sorry

def exprAsProj? : Expr md → Option (ProjParts md) := sorry

def exprAsStrLit? : Expr md → Option String := sorry

def ciAsCtorInfo? : ConstantInfo md → Option (CtorParts md) := sorry

def ciAsIndInfo? : ConstantInfo md → Option (IndParts md) := sorry

def ciAsRecInfo? : ConstantInfo md → Option (RecParts md) := sorry

/-- Direct constant-head delta unfolding without `getAppFn`/`getAppArgsFast`/`mkAppN`
(used in `whnfFast`'s `.constHead` arm). -/
def unfoldConstHeadIdx (final : FinalTrie md) (limit : Nat) : Expr md → Option (Expr md) := sorry

/-- Check whether `(n, us)` applied to `nArgs` arguments is a saturated (or
over-applied) recursor, returning the exact arity `majorIdx + 1`. -/
def recArityIdx (final : FinalTrie md) (limit : Nat) (n : Key md) (us : List Level)
    (nArgs : Nat) : Option Nat := sorry

/-- Non-mutual dispatch after reducing a `.proj` head in spine `whnfCoreFast`. -/
inductive ProjHeadAction (md : Mode) where
  | beta (lamFn : Expr md) (bArgs : List (Expr md))
  | constSpine (n : Key md) (us : List Level) (cArgs : List (Expr md))
  | stuck

def classifyProjHeadFO (fn' : Expr md) (argsRev : List (Expr md)) : ProjHeadAction md := sorry

/-- Non-mutual classification of `reduceNatFast` / `reducePrimFast` candidates. -/
inductive NatRedShape (md : Mode) where
  | succ (b : Expr md)
  | pred (b : Expr md)
  | bin (c : Key md) (a b : Expr md)
  | prim
  | none

def classifyNatRedFO : Expr md → NatRedShape md := sorry

/-- First-order `Rules.natAddLit` (zero `Decidable`). -/
@[inline] def natAddLitFO (b : Expr md) (k : Nat) : Expr md := sorry

/-- Match `Nat.add b (.lit (.natVal (k + 1)))` for O(1) `Red.natAddSucc` major peeling. -/
inductive NatAddSuccView (md : Mode) where
  | step (b : Expr md) (k : Nat)
  | none

def matchNatAddSuccFO : Expr md → NatAddSuccView md := sorry

/-- Indexed O(1) `Red.natAddSucc` major step (`Nat.add b (k+1) ↦ Nat.succ (b + k)`). -/
def natAddSuccStepIdx (final : FinalTrie md) (limit : Nat) (e : Expr md) : Option (Expr md) := sorry

/-- Flattened syntactic `Nat` offset result `(base, k, usedAdd)` matching
`(Rules.natOffsetOf e, Rules.natOffsetAdd e)` in a single pass. -/
inductive NatOffsetView (md : Mode) where
  | hit (base : Expr md) (k : Nat) (usedAdd : Bool)
  | none

/-- Single-pass first-order twin of `(Rules.natOffsetOf e, Rules.natOffsetAdd e)`. -/
def natOffsetViewFO : Expr md → NatOffsetView md := sorry

/-- Syntactic `Nat` offset comparison action for `defeqCoreFast`/`defeqCoreFinal`. -/
inductive NatOffsetPair (md : Mode) where
  | eq (ba bb : Expr md) (needsAddTy : Bool)
  | zeroL (ba : Expr md)
  | zeroR (bb : Expr md)
  | none

/-- Check whether `a` and `b` share the same syntactic `Nat` offset (`base + k`),
or whether either side is a syntactic `+ 0` chain (`Nat.add b 0`). -/
def matchNatOffsetPairFO (a b : Expr md) : NatOffsetPair md := sorry

/-- Non-mutual literal-major expansion tag for `iotaRecFast`. -/
inductive LitAction where
  | strExpand (s : String)
  | natCtor (n : Nat)
  | keep

def classifyLitFO : Expr md → LitAction := sorry

/-- Non-mutual expression classification for `whnfFast`. -/
inductive WhnfKind where
  | val
  | err
  | constHead
  | redex

def classifyWhnfKind : Expr md → WhnfKind := sorry

/-- Non-mutual classification of `majorToCtorFast` rescue dispatch. -/
inductive RescuePlan (md : Mode) where
  | k (rl : RecRule md) (cvj : ConstantVal md) (cnP : Nat) (T : Key md)
  | eta (rl : RecRule md) (cvj : ConstantVal md) (T : Key md)
      (cvT : ConstantVal md) (caps : IndCaps md)
  | andR (rl : RecRule md) (cvj : ConstantVal md) (cnP : Nat)
  | none

def rescuePlanIdx (final : FinalTrie md) (limit : Nat) (rules : List (RecRule md))
    (major : Expr md) : RescuePlan md := sorry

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
    Option (IotaRecHead md) := sorry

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
    (argsRev : List (Expr md)) : Option (IotaRecHead md) := sorry

/-- If `e` is a fully applied constructor of a `neverZero && !eta && !unitlike && ≠ Nat`
inductive family, return its constructor key `c` for O(1) closed-ctor shortcut dispatch. -/
def closedCtorHeadIdx (final : FinalTrie md) (limit : Nat) (e : Expr md) : Option (Key md) := sorry

/-- Non-mutual classification of a pair `(a, b)` under closed-ctor shortcut. -/
inductive CtorPairAction (md : Mode) where
  | diffCtor
  | sameCtor
  | leftCtor (cA : Key md)
  | rightCtor (cB : Key md)
  | neither

def classifyCtorPairIdx (final : FinalTrie md) (limit : Nat) (a b : Expr md) :
    CtorPairAction md := sorry

def iotaMajorRuleIdx (final : FinalTrie md) (limit : Nat) (rules : List (RecRule md))
    (major : Expr md) : Option (IotaMajorRule md) := sorry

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
    Option (StructEtaHead md) := sorry

/-- Validated header check for `structUnitCertFast`. -/
structure StructUnitHead (md : Mode) where
  us' : List Level
  cvT : ConstantVal md
  wArgs : List (Expr md)

def structUnitHeadIdx (final : FinalTrie md) (limit : Nat) (wta : Expr md) :
    Option (StructUnitHead md) := sorry

/-- First-order `ReducibilityHint.sameRegular` (nested single-scrutinee `match`,
zero 2-tuple matcher): `true` iff both hints are `.regular` at the same height. -/
@[inline] def reducibilityHintSameRegularFO (a b : ReducibilityHint) : Bool := sorry

/-- Non-mutual classification of `defeqCoreFast`'s equal-`regular`-hint same-head spine step. -/
inductive SameHeadAction (md : Mode) where
  | constEq (us us' : List Level) (as bs : List (Expr md))
  | fvarEq (as bs : List (Expr md))
  | none

def sameHeadMatchFO (a' b' : Expr md) : SameHeadAction md := sorry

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
def stuckEtaROrIrrel : Expr md → StuckAction md := sorry

/-- Expression pair returned by non-mutual defeq step helpers. -/
structure ExprPair (md : Mode) where
  lhs : Expr md
  rhs : Expr md

/-- Result of one-step string-literal constructor expansion for `whnf`/`iota`. -/
inductive StrLitStep (md : Mode) where
  | cont (e' : Expr md)
  | done (e : Expr md)

/-- Match syntactic `String.ofList x` at empty level list. -/
def matchStringOfListFO : Expr md → Option (Expr md) := sorry

/-- Helper for `classifyStuckFO`: `.strLitR` on a right-hand string literal,
`.etaR` on a right-hand `.lam`, `.irrel` otherwise. -/
def stuckStrLitROrEtaROrIrrel : Expr md → StuckAction md := sorry

/-- Helper for `classifyStuckFO` when `a' = .lit l₁`. -/
def classifyStuckLitLFO (l₁ : Literal) (b' : Expr md) : StuckAction md := sorry

/-- Helper for `classifyStuckFO` when `a' = .const n us`. -/
def classifyStuckConstFO (n : Key md) (us : List Level) (b' : Expr md) : StuckAction md := sorry

/-- Helper for `classifyStuckFO` when `a' = .app f₁ a₁`. -/
def classifyStuckAppFO (f₁ a₁ b' : Expr md) : StuckAction md := sorry

/-- Non-mutual first-order classifier for stuck `(a', b')` pairs in `defeqStuckFast`. -/
def classifyStuckFO (a' b' : Expr md) : StuckAction md := sorry

/-- First-order `hyps.map (Expr.substConst0 c annVal)` (zero `List.map` closure). -/
def substConst0List (c : Key md) (annVal : Expr md) : List (Expr md) → List (Expr md) := sorry

/-- First-order equation-pair substitution for `natOpEquations` (zero `List.map` closure). -/
def substNatOpEqs (c : Key md) (val : Expr md) :
    List (Expr md × Expr md) → List (Expr md × Expr md) := sorry

end Ix.Kernel
