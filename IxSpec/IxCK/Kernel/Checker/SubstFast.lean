module

public import IxCK.Kernel.ExprOps
public import IxCK.Kernel.CoreDefs

@[expose] public section

/-!
# Guarded first-order `Expr` metadata, substitution, and abstraction operations

Provides zero-closure, single-scrutinee, structurally-recursive first-order
implementations of `bvarBound`, `fvarRange`, `hasFvar`, `looseBVarsBounded`,
`hasLevelParam`, `hasLetProj`, `hasLet`, `instantiate1`, `instantiateList` (closed
replacement list, zero `WellFounded.fix`), `liftLooseBVars`, `instantiate1Lift`,
`instSpine`, `abstract1`, `abstractRange`, and single-pass `collectAppSpineAcc`.

Design for Formal Aiur global trace memoization:
* A single 1-argument structural metadata pass (`exprMetaFO : Expr md → ExprMeta`,
  unboxed 1-constructor scalar struct) fuses `bvarBoundFO`, `fvarBoundFO`, and
  `hasLetProjFO`/`hasLetFO` into ONE DAG walk memoized by heap pointer in Formal Aiur.
* Every substitution / abstraction walk (`instantiate1GoFO`,
  `instantiateListClosedGoFO`, `liftLooseBVarsGoFO`, `instantiate1LiftGoFO`,
  `abstract1GoFO`, `abstractRangeGoFO`) uses a single top-of-function
  `bvarBoundFO`/`fvarBoundFO` short-circuit with flat 1-level recursion (zero
  nested `if`s, zero 2-jump LCNF join points, minimal chip width, and O(1)
  short-circuit on closed subtrees including `.letE` children).
* `instantiateListClosedFO` dispatches `[v]` directly to `instantiate1GoFO` and
  uses `listNthOrBvar` (eliminating `vs.length` and `Option` allocation);
  `abstractRangeFO` dispatches `k = 1` directly to `abstract1GoFO`.

Exact equivalence proofs with `IxCK/Kernel/ExprOps.lean` and telescope-closing
theorems live in `IxCK/Kernel/Verify/SubstFast.lean`.
-/

namespace Ix.Kernel

/-! ## First-order `Nat` max and 1-argument memoized `Expr` metadata queries -/

/-- First-order `max` on `Nat` (zero `Max` typeclass dispatch). -/
@[inline] def natMaxFO (a b : Nat) : Nat := sorry

/-- Combined first-order structural metadata for an `Expr`: loose-`bvar` upper
bound (`Expr.bvarBound`), hereditary `fvar` index upper bound (descending into
`.fvar` type annotations, eliminating any second walk in `fvarBoundDeepFO`),
presence of `.letE`/`.proj` nodes (`hasLetProjFO`), and presence of `.letE` nodes
(`hasLetFO`).

Unboxed 1-constructor scalar structure (`dataIsPtr = false`, zero heap
allocation, zero bit-packing `divmod_56`). -/
structure ExprMeta where
  bvarBound : Nat
  fvarBound : Nat
  hasLetProj : Bool
  hasLet : Bool

/-- Cold `.letE` combiner retained for compatibility. -/
def exprMetaMergeLetEFO (mt mv mb : ExprMeta) : ExprMeta := sorry

/-- Binary `ExprMeta` combiner outlined from `exprMetaFO` so hot `.app`/`.lam`/`.forallE`
arms carry one tail-call send instead of two `sub_borrow_56` calls and two `Bool.or`
branches, while global trace memoization deduplicates the small set of distinct
`ExprMeta` pairs. -/
def exprMetaMergeBinFO (m1 m2 : ExprMeta) : ExprMeta := sorry

/-- Single-pass 1-argument `Expr` structural metadata query, memoizable by heap
pointer in Formal Aiur. Fuses `bvarBoundFO`, hereditary `fvarBoundFO`, `hasLetProjFO`,
and `hasLetFO` into a single DAG walk. Uses outlined `exprMetaMergeBinFO` on
`.app`/`.lam`/`.forallE` and inline `.letE` so `@[circuit_split_fastpath]` outlines
the cold 3-call `.letE` arm out of the hot chip. -/
def exprMetaFO : Expr md → ExprMeta := sorry

/-- Pure 1-argument loose-`bvar` upper bound (`Expr.bvarBound`), backed by
single-pass pointer-memoized `exprMetaFO`. -/
@[inline] def bvarBoundFO (e : Expr md) : Nat := sorry

/-- First-order `Expr.looseBVarsBounded` backed by memoized `bvarBoundFO`
(zero-`sub_borrow_56` `Nat.beq _ 0` fast path when `k = 0`). -/
@[inline] def looseBVarsBoundedFO (k : Nat) (e : Expr md) : Bool := sorry

/-- Guarded first-order `Expr.hasLooseBVar` (O(1) subtree skip whenever
`bvarBoundFO e ≤ i`, zero `Std.HashMap`, zero `DecidableEq`). -/
def hasLooseBVarFO (i : Nat) (e : Expr md) : Bool := sorry

/-- Pure 1-argument hereditary `fvar` index upper bound (descending into `.fvar`
type annotations), backed by single-pass pointer-memoized `exprMetaFO`. -/
@[inline] def fvarBoundFO (e : Expr md) : Nat := sorry

/-- First-order `Expr.hasFvar` backed by memoized `fvarBoundFO`. -/
@[inline] def hasFvarFO (e : Expr md) : Bool := sorry

/-- First-order check that every expression in a replacement list has zero loose
bound variables (`bvarBoundFO v = 0`). -/
def allBVarClosedFO : List (Expr md) → Bool := sorry

/-- Pure 1-argument `Level.hasParam` (explicit single-level match). -/
def levelHasParamFO : Level → Bool := sorry

/-- First-order `List.any Level.hasParam` (zero closure). -/
def levelListHasParamFO : List Level → Bool := sorry

/-- Pure 1-argument upper bound on `Level` parameter indices (`0` if param-free,
otherwise `1 + max p` over all `.param p` occurring in `u`). Memoizable by heap
pointer in Formal Aiur. -/
def levelMaxParamFO : Level → Nat := sorry

/-- Pure 1-argument upper bound on `Level` parameter indices over a `List Level`. -/
def levelListMaxParamFO : List Level → Nat := sorry

/-- Pure 1-argument upper bound `max (p + 1)` over a `List LevelParam`. -/
def natListMaxSuccFO : List LevelParam → Nat := sorry

/-- First-order upper bound `max (p + 1)` on level parameters mentioned in `pw`. -/
@[inline] def pwMaxParamFO (pw : PropWhen) : Nat := sorry

/-- Pure 1-argument upper bound on `Expr` level-parameter indices (`0` iff
`!e.hasLevelParam`, otherwise `1 + max p` over all level parameters in `e`).
Globally memoized by heap pointer across all declarations and shared between
`exprHasLevelParamFO`, `exprInstLevelParamsFO`, and `exprAllLevelParamsDefinedFO`. -/
def exprMaxLevelParamFO : Expr md → Nat := sorry

/-- Pure 1-argument `Expr.hasLevelParam`, backed by single-pass pointer-memoized
`exprMaxLevelParamFO`. -/
def exprHasLevelParamFO (e : Expr md) : Bool := sorry

/-- Pure 1-argument query: whether `e` contains any `.letE` or `.proj` node,
backed by single-pass pointer-memoized `exprMetaFO`. -/
@[inline] def hasLetProjFO (e : Expr md) : Bool := sorry

/-- Pure 1-argument query: whether `e` contains any `.letE` node (`fvar` type
annotations not descended), backed by single-pass pointer-memoized `exprMetaFO`. -/
@[inline] def hasLetFO (e : Expr md) : Bool := sorry

/-- Legacy alias for `(exprMetaFO e).fvarBound` (retained for downstream schedule
attribute compatibility; `exprMetaFO` now computes the hereditary `fvar` bound
directly in a single pointer-memoized pass). -/
def fvarBoundDeepFO (e : Expr md) : Nat := sorry

/-- Compute a sound clamped depth `k ≤ depth` using an already-fetched hereditary
`k0 = fvarBoundFO e`:
* If `depth = 0`, returns `0` immediately without calling `sub_borrow_56`.
* If `k0 < depth`, returns `k0` directly (already hereditary via `exprMetaFO`).
* Otherwise returns `depth`. -/
@[inline] def clampDepthWithFO (depth k0 : Nat) (_e : Expr md) : Nat := sorry

/-- Compute a sound clamped depth `k ≤ depth` for `e` (skips `exprMetaFO e` and
`sub_borrow_56` entirely whenever `depth = 0`). -/
@[inline] def clampDepthFO (depth : Nat) (e : Expr md) : Nat := sorry

/-- Compute a sound clamped depth `k ≤ depth` for a pair `(a, b)` (skips both
`exprMetaFO` calls entirely when `depth = 0`). -/
@[inline] def clampDepthPairFO (depth : Nat) (a b : Expr md) : Nat := sorry

/-- Sound hereditary check `fvarBoundFO e ≤ k` with O(1) `Nat.beq _ 0` fast path
for closed expressions. -/
@[inline] def fvarBoundDeepLeFO (k : Nat) (e : Expr md) : Bool := sorry

/-! ## Guarded structurally-recursive substitution & lifting -/

/-- Cold `.bvar` constructor outlined from hot `listNthOrBvar0` / `instantiate1Go0FO`
so rare out-of-range bvar fallbacks never widen hot lookup/dispatch chips with an `Expr`
heap store. -/
def mkBvarCold (i : Nat) : Expr md := sorry

/-- Cold `.bvar (d + rem)` constructor outlined from `listNthOrBvar` so normal in-range
lookups never pay for `check_u56` (`d + rem`) or an `Expr` heap store. -/
def mkBvarAddCold (d rem : Nat) : Expr md := sorry

/-- Guarded first-order `Expr.instantiate1` at depth `d ≥ 1`: single top-of-function
`bvarBoundFO` short-circuit with flat 1-level structural recursion (narrow chip,
single `exprMetaFO` lookup, zero nested `if`s, zero 2-jump join points), with cold
`.letE` outlined by `@[circuit_split_fastpath]`. -/
def instantiate1GoFO (v : Expr md) (d : Nat) (e : Expr md) : Expr md := sorry

/-- Specialized `d = 0` guarded first-order `Expr.instantiate1`: zero `d` parameter,
zero `sub_borrow_56`, single top-of-function `bvarBoundFO` short-circuit with flat
1-level structural recursion, with cold `.letE` outlined by `@[circuit_split_fastpath]`. -/
def instantiate1Go0FO (v : Expr md) (e : Expr md) : Expr md := sorry

/-- Guarded first-order `Expr.instantiate1` (O(1) short-circuit whenever
`bvarBoundFO e ≤ d`, dispatching `d = 0` directly to `instantiate1Go0FO` with
zero `sub_borrow_56`). -/
@[inline] def instantiate1FO (e v : Expr md) (d : Nat := 0) : Expr md := sorry

/-- First-order list indexing (`vs[i]?` without `Fin` / proof obligations). -/
def listNthExpr? : List (Expr md) → Nat → Option (Expr md) := sorry

/-- Unboxed 2-word result of unified 2-arg `listNthOpt`: either `.hit r` (in-range
element `vs[i]`) or `.miss rem` (past-the-end offset `i - vs.length`). -/
inductive ListNthRes (md : Mode) where
  | hit (e : Expr md)
  | miss (rem : Nat)

/-- Unified 2-arg first-order list lookup shared across `instantiateListClosedGo0FO`
(`d = 0`) and `instantiateListClosedGoFO` (`d ≥ 1`): zero `d` parameter (100%
cross-depth memoization on `(vs, i)`), 2-step unrolled for `0`/`1` index fast paths,
zero `Option`/`.bvar` heap allocation. -/
def listNthOpt : List (Expr md) → Nat → ListNthRes md := sorry

/-- Specialized `d = 0` first-order list lookup delegating to unified `listNthOpt`. -/
def listNthOrBvar0 (vs : List (Expr md)) (i : Nat) : Expr md := sorry

/-- First-order list lookup returning `.bvar (d + rem)` past the end of `vs`,
delegating to unified 2-arg `listNthOpt`. -/
def listNthOrBvar (d : Nat) (vs : List (Expr md)) (i : Nat) : Expr md := sorry

/-- Guarded structurally-recursive bulk instantiation for a `bvar`-closed
replacement list `vs` at depth `d ≥ 1`: single top-of-function `bvarBoundFO`
short-circuit with flat 1-level structural recursion (narrow chip, single
`exprMetaFO` lookup, unified 2-arg `listNthOpt`, zero nested `if`s, zero 2-jump
join points), with cold `.letE` outlined by `@[circuit_split_fastpath]`. -/
def instantiateListClosedGoFO (vs : List (Expr md)) (d : Nat)
    (e : Expr md) : Expr md := sorry

/-- Specialized `d = 0` guarded structurally-recursive bulk instantiation for a
`bvar`-closed replacement list `vs`: zero `d` parameter, zero `sub_borrow_56`,
single top-of-function `bvarBoundFO` short-circuit with flat 1-level structural
recursion, sharing 2-arg `listNthOpt` memoization with `instantiateListClosedGoFO`,
with cold `.letE` outlined by `@[circuit_split_fastpath]`. -/
def instantiateListClosedGo0FO (vs : List (Expr md)) (e : Expr md) : Expr md := sorry

/-- Guarded bulk instantiation for a `bvar`-closed replacement list `vs`:
O(1) short-circuit on `vs = []` or `bvarBoundFO e ≤ d`, dispatching `d = 0`
directly to zero-`sub_borrow_56` `instantiate1Go0FO` / `instantiateListClosedGo0FO`. -/
@[inline] def instantiateListClosedFO (e : Expr md) (vs : List (Expr md))
    (d : Nat := 0) : Expr md := sorry

/-- Guarded first-order `Expr.liftLooseBVars`: single top-of-function `bvarBoundFO`
short-circuit with flat 1-level structural recursion. -/
def liftLooseBVarsGoFO (amount : Nat) (c : Nat) (e : Expr md) : Expr md := sorry

/-- Guarded first-order `Expr.liftLooseBVars` (O(1) short-circuit on
`amount = 0` or `bvarBoundFO e ≤ c`). -/
@[inline] def liftLooseBVarsFO (amount c : Nat) (e : Expr md) : Expr md := sorry

/-- Guarded first-order `Expr.instantiate1Lift`: single top-of-function `bvarBoundFO`
short-circuit with flat 1-level structural recursion. -/
def instantiate1LiftGoFO (v : Expr md) (d : Nat) (e : Expr md) : Expr md := sorry

/-- Guarded first-order `Expr.instantiate1Lift` (O(1) short-circuit whenever
`bvarBoundFO e ≤ d`). -/
@[inline] def instantiate1LiftFO (e v : Expr md) (d : Nat := 0) : Expr md := sorry

/-- Guarded first-order `Expr.instSpine` (uses `instantiate1FO`). -/
def instSpineFO : List (Expr md) → Nat → Expr md → Expr md := sorry

/-! ## Guarded structurally-recursive abstraction -/

/-- Guarded first-order `Expr.abstract1`: single top-of-function `fvarBoundFO`
short-circuit with flat 1-level structural recursion. -/
def abstract1GoFO (d : Nat) (k : Nat) (e : Expr md) : Expr md := sorry

/-- Guarded first-order `Expr.abstract1` (O(1) short-circuit whenever
`fvarBoundFO e ≤ d`). -/
@[inline] def abstract1FO (e : Expr md) (d : Nat) (k : Nat := 0) : Expr md := sorry

/-- Guarded first-order `Expr.abstractRange` (with precomputed `hi = d + k`):
single top-of-function `fvarBoundFO` short-circuit with flat 1-level structural
recursion. -/
def abstractRangeGoFO (d hi : Nat) (c : Nat) (e : Expr md) : Expr md := sorry

/-- Guarded first-order `Expr.abstractRange` (O(1) short-circuit on `k = 0` or
`fvarBoundFO e ≤ d`, dispatching `k = 1` directly to `abstract1GoFO`). -/
@[inline] def abstractRangeFO (e : Expr md) (d k : Nat) (c : Nat := 0) : Expr md := sorry

/-! ## Single-pass application spine decomposition -/

/-- Flattened application spine result (zero `Prod` nesting). -/
structure AppSpine (md : Mode) where
  fn : Expr md
  args : List (Expr md)

/-- Single-pass O(k) application spine extractor accumulating `args` onto `acc`
(returns the existing head `Expr` pointer without reallocating). -/
def collectAppSpineAcc (e : Expr md) (acc : List (Expr md)) : AppSpine md := sorry

/-- Fast zero-allocation list reversal for 0- and 1-element spines, falling back
to `List.reverse` for multi-argument spines. -/
@[inline] def listRevFast (xs : List (Expr md)) : List (Expr md) := sorry

end Ix.Kernel
