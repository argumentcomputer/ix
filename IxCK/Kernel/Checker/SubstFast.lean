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
@[inline] def natMaxFO (a b : Nat) : Nat :=
  if Nat.ble a b then b else a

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
def exprMetaMergeLetEFO (mt mv mb : ExprMeta) : ExprMeta :=
  ⟨natMaxFO (natMaxFO mt.bvarBound mv.bvarBound) (mb.bvarBound - 1),
    natMaxFO (natMaxFO mt.fvarBound mv.fvarBound) mb.fvarBound, true, true⟩

/-- Binary `ExprMeta` combiner outlined from `exprMetaFO` so hot `.app`/`.lam`/`.forallE`
arms carry one tail-call send instead of two `sub_borrow_56` calls and two `Bool.or`
branches, while global trace memoization deduplicates the small set of distinct
`ExprMeta` pairs. -/
def exprMetaMergeBinFO (m1 m2 : ExprMeta) : ExprMeta :=
  ⟨natMaxFO m1.bvarBound m2.bvarBound, natMaxFO m1.fvarBound m2.fvarBound,
    m1.hasLetProj || m2.hasLetProj, m1.hasLet || m2.hasLet⟩

/-- Single-pass 1-argument `Expr` structural metadata query, memoizable by heap
pointer in Formal Aiur. Fuses `bvarBoundFO`, hereditary `fvarBoundFO`, `hasLetProjFO`,
and `hasLetFO` into a single DAG walk. Uses outlined `exprMetaMergeBinFO` on
`.app`/`.lam`/`.forallE` and inline `.letE` so `@[circuit_split_fastpath]` outlines
the cold 3-call `.letE` arm out of the hot chip. -/
def exprMetaFO : Expr md → ExprMeta
  | .bvar i => ⟨i + 1, 0, false, false⟩
  | .fvar idx ty => ⟨0, natMaxFO (idx + 1) (exprMetaFO ty).fvarBound, false, false⟩
  | .sort _ => ⟨0, 0, false, false⟩
  | .const _ _ => ⟨0, 0, false, false⟩
  | .lit _ => ⟨0, 0, false, false⟩
  | .app f a =>
    exprMetaMergeBinFO (exprMetaFO f) (exprMetaFO a)
  | .lam ty body _ =>
    let mt := exprMetaFO ty
    let mb := exprMetaFO body
    exprMetaMergeBinFO mt ⟨mb.bvarBound - 1, mb.fvarBound, mb.hasLetProj, mb.hasLet⟩
  | .forallE ty body _ =>
    let mt := exprMetaFO ty
    let mb := exprMetaFO body
    exprMetaMergeBinFO mt ⟨mb.bvarBound - 1, mb.fvarBound, mb.hasLetProj, mb.hasLet⟩
  | .letE ty val body _ =>
    let mt := exprMetaFO ty
    let mv := exprMetaFO val
    let mb := exprMetaFO body
    let bb1 := if Nat.ble mt.bvarBound mv.bvarBound then mv.bvarBound else mt.bvarBound
    let mb1 := mb.bvarBound - 1
    let bb := if Nat.ble bb1 mb1 then mb1 else bb1
    let fb1 := if Nat.ble mt.fvarBound mv.fvarBound then mv.fvarBound else mt.fvarBound
    let fb := if Nat.ble fb1 mb.fvarBound then mb.fvarBound else fb1
    ⟨bb, fb, true, true⟩
  | .proj _ _ sub =>
    let ms := exprMetaFO sub
    ⟨ms.bvarBound, ms.fvarBound, true, ms.hasLet⟩

/-- Pure 1-argument loose-`bvar` upper bound (`Expr.bvarBound`), memoizable by
heap pointer in Formal Aiur. Returns `0` in O(1) on `.fvar` without descending
into the type annotation. -/
def bvarBoundFO : Expr md → Nat
  | .bvar i => i + 1
  | .fvar _ _ => 0
  | .sort _ => 0
  | .const _ _ => 0
  | .lit _ => 0
  | .app f a => natMaxFO (bvarBoundFO f) (bvarBoundFO a)
  | .lam ty body _ => natMaxFO (bvarBoundFO ty) (bvarBoundFO body - 1)
  | .forallE ty body _ => natMaxFO (bvarBoundFO ty) (bvarBoundFO body - 1)
  | .letE ty val body _ =>
    natMaxFO (natMaxFO (bvarBoundFO ty) (bvarBoundFO val)) (bvarBoundFO body - 1)
  | .proj _ _ sub => bvarBoundFO sub

/-- First-order `Expr.looseBVarsBounded` backed by memoized `bvarBoundFO`
(zero-`sub_borrow_56` `Nat.beq _ 0` fast path when `k = 0`). -/
@[inline] def looseBVarsBoundedFO (k : Nat) (e : Expr md) : Bool :=
  match k with
  | 0 => Nat.beq (bvarBoundFO e) 0
  | _ => Nat.ble (bvarBoundFO e) k

/-- Guarded first-order `Expr.hasLooseBVar` (O(1) subtree skip whenever
`bvarBoundFO e ≤ i`, zero `Std.HashMap`, zero `DecidableEq`). -/
def hasLooseBVarFO (i : Nat) (e : Expr md) : Bool :=
  if Nat.ble (bvarBoundFO e) i then false
  else
    match e with
    | .bvar j => Nat.beq i j
    | .fvar _ _ => false
    | .sort _ => false
    | .const _ _ => false
    | .lit _ => false
    | .app f a => hasLooseBVarFO i f || hasLooseBVarFO i a
    | .lam ty body _ => hasLooseBVarFO i ty || hasLooseBVarFO (i + 1) body
    | .forallE ty body _ => hasLooseBVarFO i ty || hasLooseBVarFO (i + 1) body
    | .letE ty val body _ =>
      hasLooseBVarFO i ty || hasLooseBVarFO i val || hasLooseBVarFO (i + 1) body
    | .proj _ _ sub => hasLooseBVarFO i sub

/-- Pure 1-argument hereditary `fvar` index upper bound (descending into `.fvar`
type annotations), backed by single-pass pointer-memoized `exprMetaFO`. -/
@[inline] def fvarBoundFO (e : Expr md) : Nat :=
  (exprMetaFO e).fvarBound

/-- Guarded first-order query: whether `e` contains `.fvar d _` (not descending
into `.fvar` type annotations, matching `Expr.abstract1`). O(1) skip whenever
`fvarBoundFO e ≤ d`. -/
def hasFVarExactFO (d : Nat) (e : Expr md) : Bool :=
  if Nat.ble (fvarBoundFO e) d then false
  else
    match e with
    | .bvar _ => false
    | .fvar idx _ => Nat.beq idx d
    | .sort _ => false
    | .const _ _ => false
    | .lit _ => false
    | .app f a => hasFVarExactFO d f || hasFVarExactFO d a
    | .lam ty body _ => hasFVarExactFO d ty || hasFVarExactFO d body
    | .forallE ty body _ => hasFVarExactFO d ty || hasFVarExactFO d body
    | .letE ty val body _ =>
      hasFVarExactFO d ty || hasFVarExactFO d val || hasFVarExactFO d body
    | .proj _ _ sub => hasFVarExactFO d sub

/-- First-order `Expr.hasFvar` backed by memoized `fvarBoundFO`. -/
@[inline] def hasFvarFO (e : Expr md) : Bool :=
  !Nat.beq (fvarBoundFO e) 0

/-- First-order check that every expression in a replacement list has zero loose
bound variables (`bvarBoundFO v = 0`). -/
def allBVarClosedFO : List (Expr md) → Bool
  | [] => true
  | v :: vs => Nat.beq (bvarBoundFO v) 0 && allBVarClosedFO vs

/-- Pure 1-argument `Level.hasParam` (explicit single-level match). -/
def levelHasParamFO : Level → Bool
  | .zero => false
  | .succ u => levelHasParamFO u
  | .max u v => levelHasParamFO u || levelHasParamFO v
  | .imax u v => levelHasParamFO u || levelHasParamFO v
  | .param _ => true

/-- First-order `List.any Level.hasParam` (zero closure). -/
def levelListHasParamFO : List Level → Bool
  | [] => false
  | u :: us => levelHasParamFO u || levelListHasParamFO us

/-- Pure 1-argument upper bound on `Level` parameter indices (`0` if param-free,
otherwise `1 + max p` over all `.param p` occurring in `u`). Memoizable by heap
pointer in Formal Aiur. -/
def levelMaxParamFO : Level → Nat
  | .zero => 0
  | .succ u => levelMaxParamFO u
  | .max u v => natMaxFO (levelMaxParamFO u) (levelMaxParamFO v)
  | .imax u v => natMaxFO (levelMaxParamFO u) (levelMaxParamFO v)
  | .param p => p + 1

/-- Pure 1-argument upper bound on `Level` parameter indices over a `List Level`. -/
def levelListMaxParamFO : List Level → Nat
  | [] => 0
  | u :: us => natMaxFO (levelMaxParamFO u) (levelListMaxParamFO us)

/-- Pure 1-argument upper bound `max (p + 1)` over a `List LevelParam`. -/
def natListMaxSuccFO : List LevelParam → Nat
  | [] => 0
  | p :: ps => natMaxFO (p + 1) (natListMaxSuccFO ps)

/-- First-order upper bound `max (p + 1)` on level parameters mentioned in `pw`. -/
@[inline] def pwMaxParamFO (pw : PropWhen) : Nat :=
  match pw.toList? with
  | none => 0
  | some ps =>
    match ps with
    | [] => 0
    | p :: rest =>
      match rest with
      | [] => p + 1
      | _ :: _ => natMaxFO (p + 1) (natListMaxSuccFO rest)

/-- Pure 1-argument upper bound on `Expr` level-parameter indices (`0` iff
`!e.hasLevelParam`, otherwise `1 + max p` over all level parameters in `e`).
Globally memoized by heap pointer across all declarations and shared between
`exprHasLevelParamFO`, `exprInstLevelParamsFO`, and `exprAllLevelParamsDefinedFO`. -/
def exprMaxLevelParamFO : Expr md → Nat
  | .bvar _ => 0
  | .lit _ => 0
  | .sort u => levelMaxParamFO u
  | .const _ us =>
    match us with
    | [] => 0
    | u :: rest =>
      match rest with
      | [] => levelMaxParamFO u
      | _ :: _ => natMaxFO (levelMaxParamFO u) (levelListMaxParamFO rest)
  | .fvar _ ty => exprMaxLevelParamFO ty
  | .app f a => natMaxFO (exprMaxLevelParamFO f) (exprMaxLevelParamFO a)
  | .lam ty body m =>
    let m0 := natMaxFO (exprMaxLevelParamFO ty) (exprMaxLevelParamFO body)
    if m.pw.hasParams then natMaxFO (pwMaxParamFO m.pw) m0 else m0
  | .forallE ty body m =>
    let m0 := natMaxFO (exprMaxLevelParamFO ty) (exprMaxLevelParamFO body)
    if m.pw.hasParams then natMaxFO (pwMaxParamFO m.pw) m0 else m0
  | .letE ty val body _ =>
    natMaxFO (natMaxFO (exprMaxLevelParamFO ty) (exprMaxLevelParamFO val))
      (exprMaxLevelParamFO body)
  | .proj _ _ sub => exprMaxLevelParamFO sub

/-- Pure 1-argument `Expr.hasLevelParam`, backed by single-pass pointer-memoized
`exprMaxLevelParamFO`. -/
def exprHasLevelParamFO (e : Expr md) : Bool :=
  !Nat.beq (exprMaxLevelParamFO e) 0

/-- Pure 1-argument query: whether `e` contains any `.letE` or `.proj` node,
backed by single-pass pointer-memoized `exprMetaFO`. -/
@[inline] def hasLetProjFO (e : Expr md) : Bool :=
  (exprMetaFO e).hasLetProj

/-- Pure 1-argument query: whether `e` contains any `.letE` node (`fvar` type
annotations not descended), backed by single-pass pointer-memoized `exprMetaFO`. -/
@[inline] def hasLetFO (e : Expr md) : Bool :=
  (exprMetaFO e).hasLet

/-- Legacy alias for `(exprMetaFO e).fvarBound` (retained for downstream schedule
attribute compatibility; `exprMetaFO` now computes the hereditary `fvar` bound
directly in a single pointer-memoized pass). -/
def fvarBoundDeepFO (e : Expr md) : Nat :=
  (exprMetaFO e).fvarBound

/-- Compute a sound clamped depth `k ≤ depth` using an already-fetched hereditary
`k0 = fvarBoundFO e`:
* If `depth = 0`, returns `0` immediately without calling `sub_borrow_56`.
* If `k0 < depth`, returns `k0` directly (already hereditary via `exprMetaFO`).
* Otherwise returns `depth`. -/
@[inline] def clampDepthWithFO (depth k0 : Nat) (_e : Expr md) : Nat :=
  if Nat.beq depth 0 then 0
  else if Nat.blt k0 depth then k0
  else depth

/-- Compute a sound clamped depth `k ≤ depth` for `e` (skips `exprMetaFO e` and
`sub_borrow_56` entirely whenever `depth = 0`). -/
@[inline] def clampDepthFO (depth : Nat) (e : Expr md) : Nat :=
  if Nat.beq depth 0 then 0
  else
    let k0 := fvarBoundFO e
    if Nat.blt k0 depth then k0 else depth

/-- Compute a sound clamped depth `k ≤ depth` for a pair `(a, b)` (skips both
`exprMetaFO` calls entirely when `depth = 0`). -/
@[inline] def clampDepthPairFO (depth : Nat) (a b : Expr md) : Nat :=
  if Nat.beq depth 0 then 0
  else
    let k0 := natMaxFO (fvarBoundFO a) (fvarBoundFO b)
    if Nat.blt k0 depth then k0 else depth

/-- Sound hereditary check `fvarBoundFO e ≤ k` with O(1) `Nat.beq _ 0` fast path
for closed expressions. -/
@[inline] def fvarBoundDeepLeFO (k : Nat) (e : Expr md) : Bool :=
  let k0 := fvarBoundFO e
  if Nat.beq k0 0 then true
  else Nat.ble k0 k

/-! ## Guarded structurally-recursive substitution & lifting -/

/-- Cold `.bvar` constructor outlined from hot `listNthOrBvar0` / `instantiate1Go0FO`
so rare out-of-range bvar fallbacks never widen hot lookup/dispatch chips with an `Expr`
heap store. -/
def mkBvarCold (i : Nat) : Expr md := .bvar i

/-- Cold `.bvar (d + rem)` constructor outlined from `listNthOrBvar` so normal in-range
lookups never pay for `check_u56` (`d + rem`) or an `Expr` heap store. -/
def mkBvarAddCold (d rem : Nat) : Expr md := .bvar (d + rem)

/-- Lower every loose `bvar i` with `i ≥ c` by `1` (pure 2-arg `(c, e)` walk,
independent of any replacement term for cross-call memoization). -/
def lowerLooseBVars1GoFO (c : Nat) (e : Expr md) : Expr md :=
  if Nat.ble (bvarBoundFO e) c then e
  else
    match e with
    | .bvar i => mkBvarCold (i - 1)
    | .fvar _ _ => e
    | .sort _ => e
    | .const _ _ => e
    | .app f a =>
      .app (lowerLooseBVars1GoFO c f) (lowerLooseBVars1GoFO c a)
    | .lam ty body m =>
      let c1 := c + 1
      .lam (lowerLooseBVars1GoFO c ty) (lowerLooseBVars1GoFO c1 body) m
    | .forallE ty body m =>
      let c1 := c + 1
      .forallE (lowerLooseBVars1GoFO c ty) (lowerLooseBVars1GoFO c1 body) m
    | .letE ty val body lmeta =>
      let c1 := c + 1
      .letE (lowerLooseBVars1GoFO c ty) (lowerLooseBVars1GoFO c val)
        (lowerLooseBVars1GoFO c1 body) lmeta
    | .lit _ => e
    | .proj s i sub => .proj s i (lowerLooseBVars1GoFO c sub)

/-- Guarded first-order `Expr.instantiate1` at depth `d ≥ 1`: single top-of-function
`bvarBoundFO` short-circuit, `v`-independent `lowerLooseBVars1GoFO` dispatch when
`d` does not occur loosely, and flat 1-level structural recursion, with cold `.letE`
outlined by `@[circuit_split_fastpath]`. -/
def instantiate1GoFO (v : Expr md) (d : Nat) (e : Expr md) : Expr md :=
  let bb := bvarBoundFO e
  if Nat.ble bb d then e
  else if Nat.blt (d + 1) bb && !hasLooseBVarFO d e then
    lowerLooseBVars1GoFO (d + 1) e
  else
    match e with
    | .bvar i => if Nat.beq i d then v else mkBvarCold (i - 1)
    | .fvar _ _ => e
    | .sort _ => e
    | .const _ _ => e
    | .app f a =>
      .app (instantiate1GoFO v d f) (instantiate1GoFO v d a)
    | .lam ty body m =>
      let d1 := d + 1
      .lam (instantiate1GoFO v d ty) (instantiate1GoFO v d1 body) m
    | .forallE ty body m =>
      let d1 := d + 1
      .forallE (instantiate1GoFO v d ty) (instantiate1GoFO v d1 body) m
    | .letE ty val body lmeta =>
      let d1 := d + 1
      .letE (instantiate1GoFO v d ty) (instantiate1GoFO v d val)
        (instantiate1GoFO v d1 body) lmeta
    | .lit _ => e
    | .proj s i sub => .proj s i (instantiate1GoFO v d sub)

/-- Specialized `d = 0` guarded first-order `Expr.instantiate1`: zero `d` parameter,
`bvarBoundFO` short-circuit, `v`-independent `lowerLooseBVars1GoFO` dispatch when
`bvar 0` does not occur loosely, and flat 1-level structural recursion, with cold
`.letE` outlined by `@[circuit_split_fastpath]`. -/
def instantiate1Go0FO (v : Expr md) (e : Expr md) : Expr md :=
  let bb := bvarBoundFO e
  if Nat.beq bb 0 then e
  else if Nat.blt 1 bb && !hasLooseBVarFO 0 e then
    lowerLooseBVars1GoFO 1 e
  else
    match e with
    | .bvar i => if Nat.beq i 0 then v else mkBvarCold (i - 1)
    | .fvar _ _ => e
    | .sort _ => e
    | .const _ _ => e
    | .app f a =>
      .app (instantiate1Go0FO v f) (instantiate1Go0FO v a)
    | .lam ty body m =>
      .lam (instantiate1Go0FO v ty) (instantiate1GoFO v 1 body) m
    | .forallE ty body m =>
      .forallE (instantiate1Go0FO v ty) (instantiate1GoFO v 1 body) m
    | .letE ty val body lmeta =>
      .letE (instantiate1Go0FO v ty) (instantiate1Go0FO v val)
        (instantiate1GoFO v 1 body) lmeta
    | .lit _ => e
    | .proj s i sub => .proj s i (instantiate1Go0FO v sub)

/-- Guarded first-order `Expr.instantiate1` (O(1) short-circuit whenever
`bvarBoundFO e ≤ d`, dispatching `d = 0` directly to `instantiate1Go0FO` with
zero `sub_borrow_56`). -/
@[inline] def instantiate1FO (e v : Expr md) (d : Nat := 0) : Expr md :=
  match d with
  | 0 =>
    if Nat.beq (bvarBoundFO e) 0 then e
    else instantiate1Go0FO v e
  | _ =>
    if Nat.ble (bvarBoundFO e) d then e
    else instantiate1GoFO v d e

/-- First-order list indexing (`vs[i]?` without `Fin` / proof obligations). -/
def listNthExpr? : List (Expr md) → Nat → Option (Expr md)
  | [], _ => none
  | x :: xs, i =>
    match i with
    | 0 => some x
    | k + 1 => listNthExpr? xs k

/-- Unboxed 2-word result of unified 2-arg `listNthOpt`: either `.hit r` (in-range
element `vs[i]`) or `.miss rem` (past-the-end offset `i - vs.length`). -/
inductive ListNthRes (md : Mode) where
  | hit (e : Expr md)
  | miss (rem : Nat)

/-- Unified 2-arg first-order list lookup shared across `instantiateListClosedGo0FO`
(`d = 0`) and `instantiateListClosedGoFO` (`d ≥ 1`): zero `d` parameter (100%
cross-depth memoization on `(vs, i)`), 2-step unrolled for `0`/`1` index fast paths,
zero `Option`/`.bvar` heap allocation. -/
def listNthOpt : List (Expr md) → Nat → ListNthRes md
  | [], rem => .miss rem
  | x0 :: xs0, i =>
    match i with
    | 0 => .hit x0
    | k1 + 1 =>
      match xs0 with
      | [] => .miss k1
      | x1 :: xs1 =>
        match k1 with
        | 0 => .hit x1
        | k2 + 1 => listNthOpt xs1 k2

/-- Specialized `d = 0` first-order list lookup delegating to unified `listNthOpt`. -/
def listNthOrBvar0 (vs : List (Expr md)) (i : Nat) : Expr md :=
  match listNthOpt vs i with
  | .hit r => r
  | .miss rem => mkBvarCold rem

/-- First-order list lookup returning `.bvar (d + rem)` past the end of `vs`,
delegating to unified 2-arg `listNthOpt`. -/
def listNthOrBvar (d : Nat) (vs : List (Expr md)) (i : Nat) : Expr md :=
  match listNthOpt vs i with
  | .hit r => r
  | .miss rem => mkBvarAddCold d rem

/-- Guarded structurally-recursive bulk instantiation for a `bvar`-closed
replacement list `vs` at depth `d ≥ 1`: single top-of-function `bvarBoundFO`
short-circuit with flat 1-level structural recursion (narrow chip, single
`exprMetaFO` lookup, unified 2-arg `listNthOpt`, zero nested `if`s, zero 2-jump
join points), with cold `.letE` outlined by `@[circuit_split_fastpath]`. -/
def instantiateListClosedGoFO (vs : List (Expr md)) (d : Nat)
    (e : Expr md) : Expr md :=
  if Nat.ble (bvarBoundFO e) d then e
  else
    match e with
    | .bvar i =>
      match listNthOpt vs (i - d) with
      | .hit r => r
      | .miss rem => mkBvarAddCold d rem
    | .fvar _ _ => e
    | .sort _ => e
    | .const _ _ => e
    | .app f a =>
      .app (instantiateListClosedGoFO vs d f) (instantiateListClosedGoFO vs d a)
    | .lam ty body m =>
      let d1 := d + 1
      .lam (instantiateListClosedGoFO vs d ty) (instantiateListClosedGoFO vs d1 body) m
    | .forallE ty body m =>
      let d1 := d + 1
      .forallE (instantiateListClosedGoFO vs d ty) (instantiateListClosedGoFO vs d1 body) m
    | .letE ty val body lmeta =>
      let d1 := d + 1
      .letE (instantiateListClosedGoFO vs d ty) (instantiateListClosedGoFO vs d val)
        (instantiateListClosedGoFO vs d1 body) lmeta
    | .lit _ => e
    | .proj s i sub => .proj s i (instantiateListClosedGoFO vs d sub)

/-- Specialized `d = 0` guarded structurally-recursive bulk instantiation for a
`bvar`-closed replacement list `vs`: zero `d` parameter, zero `sub_borrow_56`,
single top-of-function `bvarBoundFO` short-circuit with flat 1-level structural
recursion, sharing 2-arg `listNthOpt` memoization with `instantiateListClosedGoFO`,
with cold `.letE` outlined by `@[circuit_split_fastpath]`. -/
def instantiateListClosedGo0FO (vs : List (Expr md)) (e : Expr md) : Expr md :=
  if Nat.beq (bvarBoundFO e) 0 then e
  else
    match e with
    | .bvar i =>
      match listNthOpt vs i with
      | .hit r => r
      | .miss rem => mkBvarCold rem
    | .fvar _ _ => e
    | .sort _ => e
    | .const _ _ => e
    | .app f a =>
      .app (instantiateListClosedGo0FO vs f) (instantiateListClosedGo0FO vs a)
    | .lam ty body m =>
      .lam (instantiateListClosedGo0FO vs ty) (instantiateListClosedGoFO vs 1 body) m
    | .forallE ty body m =>
      .forallE (instantiateListClosedGo0FO vs ty) (instantiateListClosedGoFO vs 1 body) m
    | .letE ty val body lmeta =>
      .letE (instantiateListClosedGo0FO vs ty) (instantiateListClosedGo0FO vs val)
        (instantiateListClosedGoFO vs 1 body) lmeta
    | .lit _ => e
    | .proj s i sub => .proj s i (instantiateListClosedGo0FO vs sub)

/-- Guarded bulk instantiation for a `bvar`-closed replacement list `vs`:
O(1) short-circuit on `vs = []` or `bvarBoundFO e ≤ d`, dispatching `d = 0`
directly to zero-`sub_borrow_56` `instantiate1Go0FO` / `instantiateListClosedGo0FO`. -/
@[inline] def instantiateListClosedFO (e : Expr md) (vs : List (Expr md))
    (d : Nat := 0) : Expr md :=
  match vs with
  | [] => e
  | v :: rest =>
    match d with
    | 0 =>
      if Nat.beq (bvarBoundFO e) 0 then e
      else
        match rest with
        | [] => instantiate1Go0FO v e
        | _ :: _ => instantiateListClosedGo0FO vs e
    | _ =>
      if Nat.ble (bvarBoundFO e) d then e
      else
        match rest with
        | [] => instantiate1GoFO v d e
        | _ :: _ => instantiateListClosedGoFO vs d e

/-- Guarded first-order `Expr.liftLooseBVars`: single top-of-function `bvarBoundFO`
short-circuit with flat 1-level structural recursion. -/
def liftLooseBVarsGoFO (amount : Nat) (c : Nat) (e : Expr md) : Expr md :=
  if Nat.ble (bvarBoundFO e) c then e
  else
    match e with
    | .bvar i => .bvar (i + amount)
    | .fvar _ _ => e
    | .sort _ => e
    | .const _ _ => e
    | .app f a =>
      .app (liftLooseBVarsGoFO amount c f) (liftLooseBVarsGoFO amount c a)
    | .lam ty body m =>
      .lam (liftLooseBVarsGoFO amount c ty) (liftLooseBVarsGoFO amount (c + 1) body) m
    | .forallE ty body m =>
      .forallE (liftLooseBVarsGoFO amount c ty) (liftLooseBVarsGoFO amount (c + 1) body) m
    | .letE ty val body lmeta =>
      .letE (liftLooseBVarsGoFO amount c ty) (liftLooseBVarsGoFO amount c val)
        (liftLooseBVarsGoFO amount (c + 1) body) lmeta
    | .lit _ => e
    | .proj s i sub => .proj s i (liftLooseBVarsGoFO amount c sub)

/-- Guarded first-order `Expr.liftLooseBVars` (O(1) short-circuit on
`amount = 0` or `bvarBoundFO e ≤ c`). -/
@[inline] def liftLooseBVarsFO (amount c : Nat) (e : Expr md) : Expr md :=
  if Nat.beq amount 0 then e
  else if Nat.ble (bvarBoundFO e) c then e
  else liftLooseBVarsGoFO amount c e

/-- Guarded first-order `Expr.instantiate1Lift`: single top-of-function `bvarBoundFO`
short-circuit with flat 1-level structural recursion. -/
def instantiate1LiftGoFO (v : Expr md) (d : Nat) (e : Expr md) : Expr md :=
  if Nat.ble (bvarBoundFO e) d then e
  else
    match e with
    | .bvar i => if Nat.beq i d then liftLooseBVarsFO d 0 v else .bvar (i - 1)
    | .fvar _ _ => e
    | .sort _ => e
    | .const _ _ => e
    | .app f a =>
      .app (instantiate1LiftGoFO v d f) (instantiate1LiftGoFO v d a)
    | .lam ty body m =>
      .lam (instantiate1LiftGoFO v d ty) (instantiate1LiftGoFO v (d + 1) body) m
    | .forallE ty body m =>
      .forallE (instantiate1LiftGoFO v d ty) (instantiate1LiftGoFO v (d + 1) body) m
    | .letE ty val body lmeta =>
      .letE (instantiate1LiftGoFO v d ty) (instantiate1LiftGoFO v d val)
        (instantiate1LiftGoFO v (d + 1) body) lmeta
    | .lit _ => e
    | .proj s i sub => .proj s i (instantiate1LiftGoFO v d sub)

/-- Guarded first-order `Expr.instantiate1Lift` (O(1) short-circuit whenever
`bvarBoundFO e ≤ d`). -/
@[inline] def instantiate1LiftFO (e v : Expr md) (d : Nat := 0) : Expr md :=
  if Nat.ble (bvarBoundFO e) d then e
  else instantiate1LiftGoFO v d e

/-- Guarded first-order `Expr.instSpine` (uses `instantiate1FO`). -/
def instSpineFO : List (Expr md) → Nat → Expr md → Expr md
  | [], _, e => e
  | a :: as, t, e => instSpineFO as (t - 1) (instantiate1FO e a t)

/-! ## Guarded structurally-recursive abstraction -/

/-- Guarded first-order `Expr.abstract1`: top-of-function `fvarBoundFO` short-circuit,
exact-`fvar` skip via `hasFVarExactFO` when `fvarBoundFO e > d + 1`, and flat 1-level
structural recursion. -/
def abstract1GoFO (d : Nat) (k : Nat) (e : Expr md) : Expr md :=
  let fb := fvarBoundFO e
  if Nat.ble fb d then e
  else if Nat.blt (d + 1) fb && !hasFVarExactFO d e then e
  else
    match e with
    | .bvar _ => e
    | .fvar idx _ => if Nat.beq idx d then .bvar k else e
    | .sort _ => e
    | .const _ _ => e
    | .app f a =>
      .app (abstract1GoFO d k f) (abstract1GoFO d k a)
    | .lam ty body m =>
      .lam (abstract1GoFO d k ty) (abstract1GoFO d (k + 1) body) m
    | .forallE ty body m =>
      .forallE (abstract1GoFO d k ty) (abstract1GoFO d (k + 1) body) m
    | .letE ty val body lmeta =>
      .letE (abstract1GoFO d k ty) (abstract1GoFO d k val)
        (abstract1GoFO d (k + 1) body) lmeta
    | .lit _ => e
    | .proj s i sub => .proj s i (abstract1GoFO d k sub)

/-- Guarded first-order `Expr.abstract1` (O(1) short-circuit whenever
`fvarBoundFO e ≤ d`). -/
@[inline] def abstract1FO (e : Expr md) (d : Nat) (k : Nat := 0) : Expr md :=
  if Nat.ble (fvarBoundFO e) d then e
  else abstract1GoFO d k e

/-- Guarded first-order `Expr.abstractRange` (with precomputed `hi = d + k`):
single top-of-function `fvarBoundFO` short-circuit with flat 1-level structural
recursion. -/
def abstractRangeGoFO (d hi : Nat) (c : Nat) (e : Expr md) : Expr md :=
  if Nat.ble (fvarBoundFO e) d then e
  else
    match e with
    | .bvar _ => e
    | .fvar idx _ =>
      if Nat.ble d idx && Nat.blt idx hi then .bvar (c + (hi - 1 - idx)) else e
    | .sort _ => e
    | .const _ _ => e
    | .app f a =>
      .app (abstractRangeGoFO d hi c f) (abstractRangeGoFO d hi c a)
    | .lam ty body m =>
      .lam (abstractRangeGoFO d hi c ty) (abstractRangeGoFO d hi (c + 1) body) m
    | .forallE ty body m =>
      .forallE (abstractRangeGoFO d hi c ty) (abstractRangeGoFO d hi (c + 1) body) m
    | .letE ty val body lmeta =>
      .letE (abstractRangeGoFO d hi c ty) (abstractRangeGoFO d hi c val)
        (abstractRangeGoFO d hi (c + 1) body) lmeta
    | .lit _ => e
    | .proj s i sub => .proj s i (abstractRangeGoFO d hi c sub)

/-- Guarded first-order `Expr.abstractRange` (O(1) short-circuit on `k = 0` or
`fvarBoundFO e ≤ d`, dispatching `k = 1` directly to `abstract1GoFO`). -/
@[inline] def abstractRangeFO (e : Expr md) (d k : Nat) (c : Nat := 0) : Expr md :=
  if Nat.beq k 0 then e
  else if Nat.ble (fvarBoundFO e) d then e
  else if Nat.beq k 1 then abstract1GoFO d c e
  else abstractRangeGoFO d (d + k) c e

/-! ## Single-pass application spine decomposition -/

/-- Flattened application spine result (zero `Prod` nesting). -/
structure AppSpine (md : Mode) where
  fn : Expr md
  args : List (Expr md)

/-- Single-pass O(k) application spine extractor accumulating `args` onto `acc`
(returns the existing head `Expr` pointer without reallocating). -/
def collectAppSpineAcc (e : Expr md) (acc : List (Expr md)) : AppSpine md :=
  match e with
  | .app f a => collectAppSpineAcc f (a :: acc)
  | .bvar _ => ⟨e, acc⟩
  | .fvar _ _ => ⟨e, acc⟩
  | .sort _ => ⟨e, acc⟩
  | .const _ _ => ⟨e, acc⟩
  | .lam _ _ _ => ⟨e, acc⟩
  | .forallE _ _ _ => ⟨e, acc⟩
  | .letE _ _ _ _ => ⟨e, acc⟩
  | .lit _ => ⟨e, acc⟩
  | .proj _ _ _ => ⟨e, acc⟩

/-- Fast zero-allocation list reversal for 0- and 1-element spines, falling back
to `List.reverse` for multi-argument spines. -/
@[inline] def listRevFast (xs : List (Expr md)) : List (Expr md) :=
  match xs with
  | [] => []
  | _ :: rest =>
    match rest with
    | [] => xs
    | _ :: _ => xs.reverse

end Ix.Kernel
