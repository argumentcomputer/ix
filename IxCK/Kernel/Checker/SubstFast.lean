module

public import IxCK.Kernel.ExprOps
public import IxCK.Kernel.CoreDefs

@[expose] public section

/-!
# Guarded first-order `Expr` metadata, substitution, and abstraction operations

Provides zero-closure, single-scrutinee, structurally-recursive first-order
implementations of `bvarBound`, `fvarRange`, `hasFvar`, `looseBVarsBounded`,
`hasLevelParam`, `hasLetProj`, `instantiate1`, `instantiateList` (closed
replacement list, zero `WellFounded.fix`), `liftLooseBVars`, `instantiate1Lift`,
`instSpine`, `abstract1`, `abstractRange`, and single-pass `collectAppSpineAcc`.

Design for Formal Aiur global trace memoization:
* Every 1-argument structural metadata query (`bvarBoundFO`, `fvarBoundFO`,
  `exprHasLevelParamFO`, `hasLetProjFO`) depends ONLY on the `Expr` pointer,
  so Formal Aiur memoizes each query in O(1) across shared DAG subterms.
* Every substitution / abstraction walk (`instantiate1GoFO`,
  `instantiateListClosedGoFO`, `liftLooseBVarsGoFO`, `instantiate1LiftGoFO`,
  `abstract1GoFO`, `abstractRangeGoFO`) guards recursion at every node with its
  corresponding memoized bound (`bvarBoundFO e ≤ d` or `fvarBoundFO e ≤ d`),
  returning `e` in O(1) without rebuilding unchanged subtrees.

Exact equivalence proofs with `IxCK/Kernel/ExprOps.lean` and telescope-closing
theorems live in `IxCK/Kernel/Verify/SubstFast.lean`.
-/

namespace Ix.Kernel

/-! ## First-order `Nat` max and 1-argument memoized `Expr` metadata queries -/

/-- First-order `max` on `Nat` (zero `Max` typeclass dispatch). -/
@[inline] def natMaxFO (a b : Nat) : Nat :=
  if Nat.ble a b then b else a

/-- Pure 1-argument loose-`bvar` upper bound (`Expr.bvarBound`), memoizable by
heap pointer in Formal Aiur. -/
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

/-- First-order `Expr.looseBVarsBounded` backed by memoized `bvarBoundFO`. -/
@[inline] def looseBVarsBoundedFO (k : Nat) (e : Expr md) : Bool :=
  Nat.ble (bvarBoundFO e) k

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

/-- Pure 1-argument `fvar` index upper bound (`Expr.fvarRange`, annotations not
descended), memoizable by heap pointer in Formal Aiur. -/
def fvarBoundFO : Expr md → Nat
  | .fvar idx _ => idx + 1
  | .bvar _ => 0
  | .sort _ => 0
  | .const _ _ => 0
  | .lit _ => 0
  | .app f a => natMaxFO (fvarBoundFO f) (fvarBoundFO a)
  | .lam ty body _ => natMaxFO (fvarBoundFO ty) (fvarBoundFO body)
  | .forallE ty body _ => natMaxFO (fvarBoundFO ty) (fvarBoundFO body)
  | .letE ty val body _ =>
    natMaxFO (natMaxFO (fvarBoundFO ty) (fvarBoundFO val)) (fvarBoundFO body)
  | .proj _ _ sub => fvarBoundFO sub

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

/-- Pure 1-argument `Expr.hasLevelParam` (memoizable by heap pointer in Formal Aiur). -/
def exprHasLevelParamFO : Expr md → Bool
  | .bvar _ => false
  | .lit _ => false
  | .sort u => levelHasParamFO u
  | .const _ us => levelListHasParamFO us
  | .fvar _ ty => exprHasLevelParamFO ty
  | .app f a => exprHasLevelParamFO f || exprHasLevelParamFO a
  | .lam ty body m =>
    exprHasLevelParamFO ty || exprHasLevelParamFO body || m.pw.hasParams
  | .forallE ty body m =>
    exprHasLevelParamFO ty || exprHasLevelParamFO body || m.pw.hasParams
  | .letE ty val body _ =>
    exprHasLevelParamFO ty || exprHasLevelParamFO val || exprHasLevelParamFO body
  | .proj _ _ sub => exprHasLevelParamFO sub

/-- Pure 1-argument query: whether `e` contains any `.letE` or `.proj` node
(used to skip `annotateFast` in O(1) on pre-annotated let/proj-free terms). -/
def hasLetProjFO : Expr md → Bool
  | .bvar _ => false
  | .fvar _ _ => false
  | .sort _ => false
  | .const _ _ => false
  | .lit _ => false
  | .app f a => hasLetProjFO f || hasLetProjFO a
  | .lam ty body _ => hasLetProjFO ty || hasLetProjFO body
  | .forallE ty body _ => hasLetProjFO ty || hasLetProjFO body
  | .letE _ _ _ _ => true
  | .proj _ _ _ => true

/-! ## Guarded structurally-recursive substitution & lifting -/

/-- Guarded first-order `Expr.instantiate1`: skips any subtree with
`bvarBoundFO e ≤ d` in O(1) without allocation. -/
def instantiate1GoFO (v : Expr md) (d : Nat) (e : Expr md) : Expr md :=
  if Nat.ble (bvarBoundFO e) d then e
  else
    match e with
    | .bvar i => if Nat.beq i d then v else .bvar (i - 1)
    | .fvar idx ty => .fvar idx ty
    | .sort u => .sort u
    | .const n us => .const n us
    | .app f a => .app (instantiate1GoFO v d f) (instantiate1GoFO v d a)
    | .lam ty body m =>
      .lam (instantiate1GoFO v d ty) (instantiate1GoFO v (d + 1) body) m
    | .forallE ty body m =>
      .forallE (instantiate1GoFO v d ty) (instantiate1GoFO v (d + 1) body) m
    | .letE ty val body lmeta =>
      .letE (instantiate1GoFO v d ty) (instantiate1GoFO v d val)
        (instantiate1GoFO v (d + 1) body) lmeta
    | .lit l => .lit l
    | .proj s i sub => .proj s i (instantiate1GoFO v d sub)

/-- Guarded first-order `Expr.instantiate1` (matching `e.instantiate1 v d` argument order). -/
@[inline] def instantiate1FO (e v : Expr md) (d : Nat := 0) : Expr md :=
  instantiate1GoFO v d e

/-- First-order list indexing (`vs[i]?` without `Fin` / proof obligations). -/
def listNthExpr? : List (Expr md) → Nat → Option (Expr md)
  | [], _ => none
  | x :: xs, i =>
    match i with
    | 0 => some x
    | k + 1 => listNthExpr? xs k

/-- Guarded structurally-recursive bulk instantiation for a `bvar`-closed
replacement list `vs` of length `len` (zero `WellFounded.fix`, zero `List.take`,
O(1) subtree skip whenever `bvarBoundFO e ≤ d`). -/
def instantiateListClosedGoFO (vs : List (Expr md)) (len : Nat) (d : Nat)
    (e : Expr md) : Expr md :=
  if Nat.ble (bvarBoundFO e) d then e
  else
    match e with
    | .bvar i =>
      match listNthExpr? vs (i - d) with
      | some r => r
      | none => .bvar (i - len)
    | .fvar idx ty => .fvar idx ty
    | .sort u => .sort u
    | .const n us => .const n us
    | .app f a =>
      .app (instantiateListClosedGoFO vs len d f) (instantiateListClosedGoFO vs len d a)
    | .lam ty body m =>
      .lam (instantiateListClosedGoFO vs len d ty)
        (instantiateListClosedGoFO vs len (d + 1) body) m
    | .forallE ty body m =>
      .forallE (instantiateListClosedGoFO vs len d ty)
        (instantiateListClosedGoFO vs len (d + 1) body) m
    | .letE ty val body lmeta =>
      .letE (instantiateListClosedGoFO vs len d ty)
        (instantiateListClosedGoFO vs len d val)
        (instantiateListClosedGoFO vs len (d + 1) body) lmeta
    | .lit l => .lit l
    | .proj s i sub => .proj s i (instantiateListClosedGoFO vs len d sub)

/-- Guarded bulk instantiation for a `bvar`-closed replacement list `vs`
(O(1) short-circuit on `vs = []` or `bvarBoundFO e ≤ d`). -/
@[inline] def instantiateListClosedFO (e : Expr md) (vs : List (Expr md))
    (d : Nat := 0) : Expr md :=
  match vs with
  | [] => e
  | _ :: _ =>
    if Nat.ble (bvarBoundFO e) d then e
    else instantiateListClosedGoFO vs vs.length d e

/-- Guarded first-order `Expr.liftLooseBVars` (O(1) subtree skip whenever
`bvarBoundFO e ≤ c`). -/
def liftLooseBVarsGoFO (amount : Nat) (c : Nat) (e : Expr md) : Expr md :=
  if Nat.ble (bvarBoundFO e) c then e
  else
    match e with
    | .bvar i => .bvar (i + amount)
    | .fvar idx ty => .fvar idx ty
    | .sort u => .sort u
    | .const n us => .const n us
    | .app f a => .app (liftLooseBVarsGoFO amount c f) (liftLooseBVarsGoFO amount c a)
    | .lam ty body m =>
      .lam (liftLooseBVarsGoFO amount c ty) (liftLooseBVarsGoFO amount (c + 1) body) m
    | .forallE ty body m =>
      .forallE (liftLooseBVarsGoFO amount c ty) (liftLooseBVarsGoFO amount (c + 1) body) m
    | .letE ty val body lmeta =>
      .letE (liftLooseBVarsGoFO amount c ty) (liftLooseBVarsGoFO amount c val)
        (liftLooseBVarsGoFO amount (c + 1) body) lmeta
    | .lit l => .lit l
    | .proj s i sub => .proj s i (liftLooseBVarsGoFO amount c sub)

/-- Guarded first-order `Expr.liftLooseBVars` (O(1) short-circuit on `amount = 0`). -/
@[inline] def liftLooseBVarsFO (amount c : Nat) (e : Expr md) : Expr md :=
  if Nat.beq amount 0 then e else liftLooseBVarsGoFO amount c e

/-- Guarded first-order `Expr.instantiate1Lift` (O(1) subtree skip whenever
`bvarBoundFO e ≤ d`). -/
def instantiate1LiftGoFO (v : Expr md) (d : Nat) (e : Expr md) : Expr md :=
  if Nat.ble (bvarBoundFO e) d then e
  else
    match e with
    | .bvar i => if Nat.beq i d then liftLooseBVarsFO d 0 v else .bvar (i - 1)
    | .fvar idx ty => .fvar idx ty
    | .sort u => .sort u
    | .const n us => .const n us
    | .app f a => .app (instantiate1LiftGoFO v d f) (instantiate1LiftGoFO v d a)
    | .lam ty body m =>
      .lam (instantiate1LiftGoFO v d ty) (instantiate1LiftGoFO v (d + 1) body) m
    | .forallE ty body m =>
      .forallE (instantiate1LiftGoFO v d ty) (instantiate1LiftGoFO v (d + 1) body) m
    | .letE ty val body lmeta =>
      .letE (instantiate1LiftGoFO v d ty) (instantiate1LiftGoFO v d val)
        (instantiate1LiftGoFO v (d + 1) body) lmeta
    | .lit l => .lit l
    | .proj s i sub => .proj s i (instantiate1LiftGoFO v d sub)

/-- Guarded first-order `Expr.instantiate1Lift`. -/
@[inline] def instantiate1LiftFO (e v : Expr md) (d : Nat := 0) : Expr md :=
  instantiate1LiftGoFO v d e

/-- Guarded first-order `Expr.instSpine` (uses `instantiate1FO`). -/
def instSpineFO : List (Expr md) → Nat → Expr md → Expr md
  | [], _, e => e
  | a :: as, t, e => instSpineFO as (t - 1) (instantiate1FO e a t)

/-! ## Guarded structurally-recursive abstraction -/

/-- Guarded first-order `Expr.abstract1`: skips any subtree with
`fvarBoundFO e ≤ d` in O(1) without allocation. -/
def abstract1GoFO (d : Nat) (k : Nat) (e : Expr md) : Expr md :=
  if Nat.ble (fvarBoundFO e) d then e
  else
    match e with
    | .bvar i => .bvar i
    | .fvar idx ty => if Nat.beq idx d then .bvar k else .fvar idx ty
    | .sort u => .sort u
    | .const n us => .const n us
    | .app f a => .app (abstract1GoFO d k f) (abstract1GoFO d k a)
    | .lam ty body m =>
      .lam (abstract1GoFO d k ty) (abstract1GoFO d (k + 1) body) m
    | .forallE ty body m =>
      .forallE (abstract1GoFO d k ty) (abstract1GoFO d (k + 1) body) m
    | .letE ty val body lmeta =>
      .letE (abstract1GoFO d k ty) (abstract1GoFO d k val)
        (abstract1GoFO d (k + 1) body) lmeta
    | .lit l => .lit l
    | .proj s i sub => .proj s i (abstract1GoFO d k sub)

/-- Guarded first-order `Expr.abstract1`. -/
@[inline] def abstract1FO (e : Expr md) (d : Nat) (k : Nat := 0) : Expr md :=
  abstract1GoFO d k e

/-- Guarded first-order `Expr.abstractRange` (with precomputed `hi = d + k`):
skips any subtree with `fvarBoundFO e ≤ d` in O(1) without allocation. -/
def abstractRangeGoFO (d hi : Nat) (c : Nat) (e : Expr md) : Expr md :=
  if Nat.ble (fvarBoundFO e) d then e
  else
    match e with
    | .bvar i => .bvar i
    | .fvar idx ty =>
      if Nat.ble d idx && Nat.blt idx hi then .bvar (c + (hi - 1 - idx))
      else .fvar idx ty
    | .sort u => .sort u
    | .const n us => .const n us
    | .app f a => .app (abstractRangeGoFO d hi c f) (abstractRangeGoFO d hi c a)
    | .lam ty body m =>
      .lam (abstractRangeGoFO d hi c ty) (abstractRangeGoFO d hi (c + 1) body) m
    | .forallE ty body m =>
      .forallE (abstractRangeGoFO d hi c ty) (abstractRangeGoFO d hi (c + 1) body) m
    | .letE ty val body lmeta =>
      .letE (abstractRangeGoFO d hi c ty) (abstractRangeGoFO d hi c val)
        (abstractRangeGoFO d hi (c + 1) body) lmeta
    | .lit l => .lit l
    | .proj s i sub => .proj s i (abstractRangeGoFO d hi c sub)

/-- Guarded first-order `Expr.abstractRange` (O(1) short-circuit on `k = 0` or
`fvarBoundFO e ≤ d`). -/
@[inline] def abstractRangeFO (e : Expr md) (d k : Nat) (c : Nat := 0) : Expr md :=
  if Nat.beq k 0 then e
  else if Nat.ble (fvarBoundFO e) d then e
  else abstractRangeGoFO d (d + k) c e

/-! ## Single-pass application spine decomposition -/

/-- Flattened application spine result (zero `Prod` nesting). -/
structure AppSpine (md : Mode) where
  fn : Expr md
  args : List (Expr md)

/-- Single-pass O(k) application spine extractor accumulating `args` onto `acc`. -/
def collectAppSpineAcc : Expr md → List (Expr md) → AppSpine md
  | .app f a, acc => collectAppSpineAcc f (a :: acc)
  | .bvar i, acc => ⟨.bvar i, acc⟩
  | .fvar i ty, acc => ⟨.fvar i ty, acc⟩
  | .sort u, acc => ⟨.sort u, acc⟩
  | .const n us, acc => ⟨.const n us, acc⟩
  | .lam ty b m, acc => ⟨.lam ty b m, acc⟩
  | .forallE ty b m, acc => ⟨.forallE ty b m, acc⟩
  | .letE ty v b l, acc => ⟨.letE ty v b l, acc⟩
  | .lit l, acc => ⟨.lit l, acc⟩
  | .proj s i e, acc => ⟨.proj s i e, acc⟩

end Ix.Kernel
