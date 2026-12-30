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

/-- Pure 1-argument loose-`bvar` upper bound (`Expr.bvarBound`), backed by
single-pass pointer-memoized `exprMetaFO` (O(1) `@[csimp]` via `Expr.bvarBRaw` in Lean C). -/
def bvarBoundFO (e : Expr md) : Nat :=
  (exprMetaFO e).bvarBound

private theorem natMaxFO_eq_max_sf (a b : Nat) : natMaxFO a b = max a b := by
  unfold natMaxFO
  cases h : Nat.ble a b with
  | true =>
    have hle : a ≤ b := Nat.le_of_ble_eq_true h
    simp [Nat.max_eq_right hle]
  | false =>
    have hgt : ¬ (a ≤ b) := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h
    simp [Nat.max_eq_left (Nat.le_of_not_le hgt)]

private theorem bvarBRaw_eq_meta_of_lt : ∀ {md : Mode} (e : Expr md),
    e.bvarBRaw < satRange → e.bvarBRaw = (exprMetaFO e).bvarBound
  | _, .bvar i, h => by
    simp only [Expr.bvarBRaw_bvar, exprMetaFO] at h ⊢
    omega
  | _, .fvar _ _, _ => by simp [Expr.bvarBRaw_fvar, exprMetaFO]
  | _, .sort _, _ => by simp [Expr.bvarBRaw_sort, exprMetaFO]
  | _, .const _ _, _ => by simp [Expr.bvarBRaw_const, exprMetaFO]
  | _, .lit _, _ => by simp [Expr.bvarBRaw_lit, exprMetaFO]
  | _, .app f a, h => by
    simp only [Expr.bvarBRaw_app, exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at h ⊢
    have hf := bvarBRaw_eq_meta_of_lt f (by omega)
    have ha := bvarBRaw_eq_meta_of_lt a (by omega)
    rw [hf, ha]
  | _, .lam ty b m, h => by
    simp only [Expr.bvarBRaw_lam, exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at h ⊢
    have hty := bvarBRaw_eq_meta_of_lt ty (by omega)
    have hblt : b.bvarBRaw < satRange := by
      by_cases hs : b.bvarBRaw = satRange
      · simp [hs] at h; omega
      · have := b.bvarBRaw_lt; simp only [satRange] at hs ⊢; omega
    have hb := bvarBRaw_eq_meta_of_lt b hblt
    have hne : b.bvarBRaw ≠ satRange := Nat.ne_of_lt hblt
    simp only [hne, ↓reduceIte]; rw [hty, hb]
  | _, .forallE ty b m, h => by
    simp only [Expr.bvarBRaw_forallE, exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at h ⊢
    have hty := bvarBRaw_eq_meta_of_lt ty (by omega)
    have hblt : b.bvarBRaw < satRange := by
      by_cases hs : b.bvarBRaw = satRange
      · simp [hs] at h; omega
      · have := b.bvarBRaw_lt; simp only [satRange] at hs ⊢; omega
    have hb := bvarBRaw_eq_meta_of_lt b hblt
    have hne : b.bvarBRaw ≠ satRange := Nat.ne_of_lt hblt
    simp only [hne, ↓reduceIte]; rw [hty, hb]
  | _, .letE ty v b l, h => by
    simp only [Expr.bvarBRaw_letE, exprMetaFO] at h ⊢
    have hty := bvarBRaw_eq_meta_of_lt ty (by omega)
    have hv := bvarBRaw_eq_meta_of_lt v (by omega)
    have hblt : b.bvarBRaw < satRange := by
      by_cases hs : b.bvarBRaw = satRange
      · simp [hs] at h; omega
      · have := b.bvarBRaw_lt; simp only [satRange] at hs ⊢; omega
    have hb := bvarBRaw_eq_meta_of_lt b hblt
    have hne : b.bvarBRaw ≠ satRange := Nat.ne_of_lt hblt
    simp only [hne, ↓reduceIte]
    have hm1 : (if Nat.ble (exprMetaFO ty).bvarBound (exprMetaFO v).bvarBound then (exprMetaFO v).bvarBound else (exprMetaFO ty).bvarBound) = max (exprMetaFO ty).bvarBound (exprMetaFO v).bvarBound := natMaxFO_eq_max_sf _ _
    rw [hm1]
    have hm2 : (if Nat.ble (max (exprMetaFO ty).bvarBound (exprMetaFO v).bvarBound) ((exprMetaFO b).bvarBound - 1) then (exprMetaFO b).bvarBound - 1 else max (exprMetaFO ty).bvarBound (exprMetaFO v).bvarBound) = max (max (exprMetaFO ty).bvarBound (exprMetaFO v).bvarBound) ((exprMetaFO b).bvarBound - 1) := natMaxFO_eq_max_sf _ _
    rw [hm2, hty, hv, hb]
  | _, .proj _ _ sub, h => by
    simp only [Expr.bvarBRaw_proj, exprMetaFO] at h ⊢
    exact bvarBRaw_eq_meta_of_lt sub h

@[inline] def bvarBoundFOFast {md : Mode} (e : Expr md) : Nat :=
  let r := e.bvarBRaw
  if r < satRange then r else (exprMetaFO e).bvarBound

@[csimp] theorem bvarBoundFO_eq_fast : @bvarBoundFO = @bvarBoundFOFast := by
  funext md e
  unfold bvarBoundFO bvarBoundFOFast
  by_cases h : e.bvarBRaw < satRange
  · simp only [h, ↓reduceIte]; exact (bvarBRaw_eq_meta_of_lt e h).symm
  · simp only [h, ↓reduceIte]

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
def fvarBoundFO (e : Expr md) : Nat :=
  (exprMetaFO e).fvarBound

private theorem fvarBRaw_eq_zero_iff_meta : ∀ {md : Mode} (e : Expr md),
    e.fvarBRaw = 0 ↔ (exprMetaFO e).fvarBound = 0
  | _, .bvar _ => by simp [Expr.fvarBRaw_bvar, exprMetaFO]
  | _, .fvar idx ty => by
    simp only [Expr.fvarBRaw_fvar, exprMetaFO, natMaxFO_eq_max_sf, satRange]
    omega
  | _, .sort _ => by simp [Expr.fvarBRaw_sort, exprMetaFO]
  | _, .const _ _ => by simp [Expr.fvarBRaw_const, exprMetaFO]
  | _, .lit _ => by simp [Expr.fvarBRaw_lit, exprMetaFO]
  | _, .app f a => by
    simp only [Expr.fvarBRaw_app, exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf,
      Nat.max_eq_zero_iff, fvarBRaw_eq_zero_iff_meta f, fvarBRaw_eq_zero_iff_meta a]
  | _, .lam ty b _ => by
    simp only [Expr.fvarBRaw_lam, exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf,
      Nat.max_eq_zero_iff, fvarBRaw_eq_zero_iff_meta ty, fvarBRaw_eq_zero_iff_meta b]
  | _, .forallE ty b _ => by
    simp only [Expr.fvarBRaw_forallE, exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf,
      Nat.max_eq_zero_iff, fvarBRaw_eq_zero_iff_meta ty, fvarBRaw_eq_zero_iff_meta b]
  | _, .letE ty v b _ => by
    simp only [Expr.fvarBRaw_letE, exprMetaFO]
    have hm1 : (if Nat.ble (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound then (exprMetaFO v).fvarBound else (exprMetaFO ty).fvarBound) = max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound := natMaxFO_eq_max_sf _ _
    rw [hm1]
    have hm2 : (if Nat.ble (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound then (exprMetaFO b).fvarBound else max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) = max (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound := natMaxFO_eq_max_sf _ _
    rw [hm2]
    simp only [Nat.max_eq_zero_iff, fvarBRaw_eq_zero_iff_meta ty, fvarBRaw_eq_zero_iff_meta v,
      fvarBRaw_eq_zero_iff_meta b]
  | _, .proj _ _ sub => by
    simp only [Expr.fvarBRaw_proj, exprMetaFO, fvarBRaw_eq_zero_iff_meta sub]

/-- O(1)-pruned hereditary `fvarBoundFO` (short-circuits every closed subtree via `Expr.fvarBRaw == 0`). -/
def fvarBoundFOFast {md : Mode} (e : Expr md) : Nat :=
  if e.fvarBRaw == 0 then 0
  else match e with
    | .fvar idx ty => max (idx + 1) (fvarBoundFOFast ty)
    | .app f a => max (fvarBoundFOFast f) (fvarBoundFOFast a)
    | .lam ty b _ => max (fvarBoundFOFast ty) (fvarBoundFOFast b)
    | .forallE ty b _ => max (fvarBoundFOFast ty) (fvarBoundFOFast b)
    | .letE ty v b _ => max (max (fvarBoundFOFast ty) (fvarBoundFOFast v)) (fvarBoundFOFast b)
    | .proj _ _ sub => fvarBoundFOFast sub
    | .bvar _ | .sort _ | .const _ _ | .lit _ => 0

private theorem fvarBoundFOFast_eq : ∀ {md : Mode} (e : Expr md),
    (exprMetaFO e).fvarBound = fvarBoundFOFast e
  | _, e => by
    unfold fvarBoundFOFast
    by_cases hz : e.fvarBRaw = 0
    · simp [hz, (fvarBRaw_eq_zero_iff_meta e).mp hz]
    · have hbeq : (e.fvarBRaw == 0) = false := beq_false_of_ne hz
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      cases e with
      | bvar _ => simp [Expr.fvarBRaw_bvar] at hz
      | sort _ => simp [Expr.fvarBRaw_sort] at hz
      | const _ _ => simp [Expr.fvarBRaw_const] at hz
      | lit _ => simp [Expr.fvarBRaw_lit] at hz
      | fvar idx ty =>
        simp only [exprMetaFO, natMaxFO_eq_max_sf, fvarBoundFOFast_eq ty]
      | app f a =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf,
          fvarBoundFOFast_eq f, fvarBoundFOFast_eq a]
      | lam ty b _ =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf,
          fvarBoundFOFast_eq ty, fvarBoundFOFast_eq b]
      | forallE ty b _ =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf,
          fvarBoundFOFast_eq ty, fvarBoundFOFast_eq b]
      | letE ty v b _ =>
        simp only [exprMetaFO]
        have hm1 : (if Nat.ble (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound then (exprMetaFO v).fvarBound else (exprMetaFO ty).fvarBound) = max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound := natMaxFO_eq_max_sf _ _
        rw [hm1]
        have hm2 : (if Nat.ble (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound then (exprMetaFO b).fvarBound else max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) = max (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound := natMaxFO_eq_max_sf _ _
        rw [hm2, fvarBoundFOFast_eq ty, fvarBoundFOFast_eq v, fvarBoundFOFast_eq b]
      | proj _ _ sub =>
        simp only [exprMetaFO, fvarBoundFOFast_eq sub]

@[csimp] theorem fvarBoundFO_eq_fast : @fvarBoundFO = @fvarBoundFOFast := by
  funext md e
  exact fvarBoundFOFast_eq e

/-- First-order `Expr.hasFvar` backed by memoized `fvarBoundFO` (O(1) `@[csimp]` via `Expr.fvarBRaw`). -/
def hasFvarFO (e : Expr md) : Bool :=
  !Nat.beq (fvarBoundFO e) 0

@[inline] def hasFvarFOFast {md : Mode} (e : Expr md) : Bool :=
  e.fvarBRaw != 0

@[csimp] theorem hasFvarFO_eq_fast : @hasFvarFO = @hasFvarFOFast := by
  funext md e
  unfold hasFvarFO fvarBoundFO hasFvarFOFast
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', bne_iff_ne, ne_eq]
  constructor
  · intro h hz
    have h0 := (fvarBRaw_eq_zero_iff_meta e).mp hz
    rw [h0] at h; cases h
  · intro hne
    cases h : Nat.beq (exprMetaFO e).fvarBound 0 with
    | false => rfl
    | true => exact absurd ((fvarBRaw_eq_zero_iff_meta e).mpr (Nat.eq_of_beq_eq_true h)) hne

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

private theorem levelMaxParamFO_ne_zero : ∀ (u : Level),
    (levelMaxParamFO u != 0) = levelHasParam u
  | .zero => rfl
  | .succ u => levelMaxParamFO_ne_zero u
  | .param _ => rfl
  | .max u v => by
    simp only [levelMaxParamFO, levelHasParam, natMaxFO_eq_max_sf,
      ← levelMaxParamFO_ne_zero u, ← levelMaxParamFO_ne_zero v]
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, Bool.or_eq_true]; omega
  | .imax u v => by
    simp only [levelMaxParamFO, levelHasParam, natMaxFO_eq_max_sf,
      ← levelMaxParamFO_ne_zero u, ← levelMaxParamFO_ne_zero v]
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, Bool.or_eq_true]; omega

private theorem levelListMaxParamFO_ne_zero : ∀ (us : List Level),
    (levelListMaxParamFO us != 0) = levelsHaveParam us
  | [] => rfl
  | u :: us => by
    simp only [levelListMaxParamFO, levelsHaveParam, natMaxFO_eq_max_sf,
      ← levelMaxParamFO_ne_zero u, ← levelListMaxParamFO_ne_zero us]
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, Bool.or_eq_true]; omega

private theorem not_natBeq_zero_eq_bne_sf (n : Nat) : (!Nat.beq n 0) = (n != 0) := by
  cases n <;> rfl

private theorem pwMaxParamFO_pos_of_hasParams (pw : PropWhen) (h : pw.hasParams = true) :
    pwMaxParamFO pw ≠ 0 := by
  unfold pwMaxParamFO
  cases pw with
  | never => simp at h
  | ifAllZero ps =>
    simp only [PropWhen.hasParams_ifAllZero] at h
    rw [PropWhen.toList?_ifAllZero]
    have hne : PropWhen.canon ps ≠ [] := by
      intro hz
      have hi : (PropWhen.canon ps).isEmpty = true := by rw [hz]; rfl
      rw [PropWhen.isEmpty_canon] at hi
      rw [hi] at h; cases h
    cases hc : PropWhen.canon ps with
    | nil => exact absurd hc hne
    | cons p rest =>
      cases rest with
      | nil => simp
      | cons q qs => simp only [natMaxFO_eq_max_sf]; omega

private theorem exprMaxLevelParamFO_ne_zero : ∀ {md : Mode} (e : Expr md),
    (!Nat.beq (exprMaxLevelParamFO e) 0) = e.hasLP
  | _, .bvar _ => by simp [exprMaxLevelParamFO, Expr.hasLP_bvar]
  | _, .lit _ => by simp [exprMaxLevelParamFO, Expr.hasLP_lit]
  | _, .sort u => by
    simp only [exprMaxLevelParamFO, Expr.hasLP_sort, not_natBeq_zero_eq_bne_sf, levelMaxParamFO_ne_zero u]
  | _, .const n us => by
    simp only [exprMaxLevelParamFO, Expr.hasLP_const]
    cases us with
    | nil => rfl
    | cons u rest =>
      cases rest with
      | nil =>
        simp only [levelsHaveParam, Bool.or_false, not_natBeq_zero_eq_bne_sf, levelMaxParamFO_ne_zero u]
      | cons u2 us2 =>
        have h1 := levelMaxParamFO_ne_zero u
        have h2 := levelListMaxParamFO_ne_zero (u2 :: us2)
        simp only [levelsHaveParam] at h2 ⊢
        simp only [not_natBeq_zero_eq_bne_sf, natMaxFO_eq_max_sf, ← h1, ← h2]
        rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, Bool.or_eq_true]; omega
  | _, .fvar _ ty => by
    simp only [exprMaxLevelParamFO, Expr.hasLP_fvar, exprMaxLevelParamFO_ne_zero ty]
  | _, .app f a => by
    have hf := exprMaxLevelParamFO_ne_zero f
    have ha := exprMaxLevelParamFO_ne_zero a
    simp only [exprMaxLevelParamFO, Expr.hasLP_app, not_natBeq_zero_eq_bne_sf, natMaxFO_eq_max_sf, ← hf, ← ha]
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, Bool.or_eq_true]; omega
  | _, .lam ty body m => by
    have hty := exprMaxLevelParamFO_ne_zero ty
    have hb := exprMaxLevelParamFO_ne_zero body
    simp only [exprMaxLevelParamFO, Expr.hasLP_lam, not_natBeq_zero_eq_bne_sf, natMaxFO_eq_max_sf, ← hty, ← hb]
    cases hp : m.pw.hasParams with
    | true =>
      have hpos := pwMaxParamFO_pos_of_hasParams m.pw hp
      simp only [↓reduceIte, Bool.or_true, bne_iff_ne]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false]
      rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, Bool.or_eq_true]; omega
  | _, .forallE ty body m => by
    have hty := exprMaxLevelParamFO_ne_zero ty
    have hb := exprMaxLevelParamFO_ne_zero body
    simp only [exprMaxLevelParamFO, Expr.hasLP_forallE, not_natBeq_zero_eq_bne_sf, natMaxFO_eq_max_sf, ← hty, ← hb]
    cases hp : m.pw.hasParams with
    | true =>
      have hpos := pwMaxParamFO_pos_of_hasParams m.pw hp
      simp only [↓reduceIte, Bool.or_true, bne_iff_ne]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false]
      rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, Bool.or_eq_true]; omega
  | _, .letE ty val body _ => by
    have hty := exprMaxLevelParamFO_ne_zero ty
    have hv := exprMaxLevelParamFO_ne_zero val
    have hb := exprMaxLevelParamFO_ne_zero body
    simp only [exprMaxLevelParamFO, Expr.hasLP_letE, not_natBeq_zero_eq_bne_sf, natMaxFO_eq_max_sf, ← hty, ← hv, ← hb]
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, Bool.or_eq_true]; omega
  | _, .proj _ _ sub => by
    simp only [exprMaxLevelParamFO, Expr.hasLP_proj, exprMaxLevelParamFO_ne_zero sub]

/-- Pure 1-argument `Expr.hasLevelParam`, backed by single-pass pointer-memoized
`exprMaxLevelParamFO` (O(1) `@[csimp]` via `Expr.hasLP` in Lean C). -/
def exprHasLevelParamFO (e : Expr md) : Bool :=
  !Nat.beq (exprMaxLevelParamFO e) 0

@[inline] def exprHasLevelParamFOFast {md : Mode} (e : Expr md) : Bool :=
  e.hasLP

@[csimp] theorem exprHasLevelParamFO_eq_fast :
    @exprHasLevelParamFO = @exprHasLevelParamFOFast := by
  funext md e
  exact exprMaxLevelParamFO_ne_zero e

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

@[csimp] theorem fvarBoundDeepFO_eq_fast : @fvarBoundDeepFO = @fvarBoundFOFast := by
  funext md e
  exact fvarBoundFOFast_eq e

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

/-- Guarded first-order `Expr.instantiate1` at depth `d ≥ 1`: single top-of-function
`bvarBoundFO` short-circuit with flat 1-level structural recursion (narrow chip,
single `exprMetaFO` lookup, zero nested `if`s, zero 2-jump join points), with cold
`.letE` outlined by `@[circuit_split_fastpath]`. -/
def instantiate1GoFO (v : Expr md) (d : Nat) (e : Expr md) : Expr md :=
  if Nat.ble (bvarBoundFO e) d then e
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
zero `sub_borrow_56`, single top-of-function `bvarBoundFO` short-circuit with flat
1-level structural recursion, with cold `.letE` outlined by `@[circuit_split_fastpath]`. -/
def instantiate1Go0FO (v : Expr md) (e : Expr md) : Expr md :=
  if Nat.beq (bvarBoundFO e) 0 then e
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

/-! ## Okasaki skew-binary random-access list (`SkewRAL` / `SubstRAL`)

Pure, total, structurally-recursive / tail-recursive skew-binary random-access
list supporting:
* `empty`, `cons`, `head?`, `tail`: `O(1)` worst-case;
* `lookup?`, `lookupRes`, `lookupOrBvar`, `lookupOrBvar0`: `O(log L)` time and
  `O(1)` stack depth (tail-recursive spine and tree descent, zero stack overflow
  even at binder depth `L = 2^24`);
* `drop` / `shift`: `O(log L)` worst-case (skips complete `2^(h+1) - 1` trees in
  one step);
* `ofListRev` / `ofList`: `O(n)` tail-recursive (`O(1)` stack depth).

Exact equivalence theorems with `List` / `Expr.instantiateList` live in
`IxCK/Kernel/Verify/SubstFast.lean`. -/

/-- Complete binary leaf-value tree used in `SkewRAL` (`w = 2^(h+1) - 1`). -/
inductive SkewTree (α : Type u) where
  | leaf (x : α)
  | node (x : α) (l r : SkewTree α)
  deriving Inhabited

namespace SkewTree

/-- Preorder list representation of a `SkewTree`. -/
def toList : SkewTree α → List α
  | .leaf x => [x]
  | .node x l r => x :: (l.toList ++ r.toList)

/-- Node count of a `SkewTree`. -/
def count : SkewTree α → Nat
  | .leaf _ => 1
  | .node _ l r => 1 + l.count + r.count

/-- Height (max depth in edges from root to leaf; `0` for `leaf`). -/
def height : SkewTree α → Nat
  | .leaf _ => 0
  | .node _ l r => 1 + natMaxFO l.height r.height

/-- Tail-recursive `O(log w)` lookup inside a complete binary tree of weight `w`
(`O(1)` stack depth). -/
def lookup? (w : Nat) : SkewTree α → Nat → Option α
  | .leaf x, i => if Nat.beq i 0 then some x else none
  | .node x l r, i =>
    match i with
    | 0 => some x
    | i' + 1 =>
      let half := w / 2
      if Nat.blt i' half then lookup? half l i'
      else lookup? half r (i' - half)

/-- Persistent `O(log w)` point update inside a complete binary tree of weight `w`. -/
def update? (w : Nat) : SkewTree α → Nat → α → Option (SkewTree α)
  | .leaf _, i, v => if Nat.beq i 0 then some (.leaf v) else none
  | .node x l r, i, v =>
    match i with
    | 0 => some (.node v l r)
    | i' + 1 =>
      let half := w / 2
      if Nat.blt i' half then
        match update? half l i' v with
        | some l' => some (.node x l' r)
        | none => none
      else
        match update? half r (i' - half) v with
        | some r' => some (.node x l r')
        | none => none

end SkewTree

/-- Okasaki skew-binary random-access list: spine of `(weight, tree)` digits where
weights follow the skew-binary number system (`w = 2^k - 1`, at most the front
two weights equal, strictly increasing thereafter). -/
inductive SkewRAL (α : Type u) where
  | nil
  | digit (w : Nat) (t : SkewTree α) (rest : SkewRAL α)
  deriving Inhabited

namespace SkewRAL

/-- Empty skew-binary RAL (`O(1)`). -/
@[inline] def empty : SkewRAL α := .nil

/-- Exact list representation of a `SkewRAL` (head at index `0`). -/
def toList : SkewRAL α → List α
  | .nil => []
  | .digit _ t rest => t.toList ++ rest.toList

/-- Number of digits (trees) along the spine (`≤ log₂(L + 1)`). -/
def spineLen : SkewRAL α → Nat
  | .nil => 0
  | .digit _ _ rest => 1 + rest.spineLen

/-- Maximum tree height across all digits (`≤ log₂(L + 1) - 1`). -/
def maxTreeHeight : SkewRAL α → Nat
  | .nil => 0
  | .digit _ t rest => natMaxFO t.height rest.maxTreeHeight

/-- Total weight sum stored on the spine (`O(log L)`). -/
def totalWeight : SkewRAL α → Nat
  | .nil => 0
  | .digit w _ rest => w + rest.totalWeight

/-- `O(1)` worst-case prepend (`cons`). -/
@[inline] def cons (x : α) : SkewRAL α → SkewRAL α
  | .digit w1 t1 (.digit w2 t2 rest) =>
    if Nat.beq w1 w2 then .digit (1 + w1 + w2) (.node x t1 t2) rest
    else .digit 1 (.leaf x) (.digit w1 t1 (.digit w2 t2 rest))
  | s => .digit 1 (.leaf x) s

/-- `O(1)` worst-case head lookup. -/
@[inline] def head? : SkewRAL α → Option α
  | .nil => none
  | .digit _ (.leaf x) _ => some x
  | .digit _ (.node x _ _) _ => some x

/-- `O(1)` worst-case tail. -/
@[inline] def tail : SkewRAL α → SkewRAL α
  | .nil => .nil
  | .digit _ (.leaf _) rest => rest
  | .digit w (.node _ l r) rest =>
    let half := w / 2
    .digit half l (.digit half r rest)

/-- Tail-recursive `O(log L)` lookup (`O(1)` stack depth). -/
def lookup? : SkewRAL α → Nat → Option α
  | .nil, _ => none
  | .digit w t rest, i =>
    if Nat.blt i w then SkewTree.lookup? w t i
    else lookup? rest (i - w)

/-- Persistent `O(log L)` point update. -/
def update? : SkewRAL α → Nat → α → Option (SkewRAL α)
  | .nil, _, _ => none
  | .digit w t rest, i, v =>
    if Nat.blt i w then
      match SkewTree.update? w t i v with
      | some t' => some (.digit w t' rest)
      | none => none
    else
      match update? rest (i - w) v with
      | some rest' => some (.digit w t rest')
      | none => none

/-- Tail-recursive `O(log w)` drop inside one `SkewTree`, prepending surviving
right-hand subtrees onto `rest` (`O(1)` stack depth). -/
def dropTree (k w : Nat) : SkewTree α → SkewRAL α → SkewRAL α
  | .leaf x, rest => if Nat.beq k 0 then .digit w (.leaf x) rest else rest
  | .node x l r, rest =>
    match k with
    | 0 => .digit w (.node x l r) rest
    | k' + 1 =>
      let half := w / 2
      if Nat.blt k' half then dropTree k' half l (.digit half r rest)
      else dropTree (k' - half) half r rest

/-- `O(log L)` drop of the first `k` bindings (`shift`), skipping complete trees
and whole left subtrees in one step each (`O(1)` stack depth). -/
def drop (k : Nat) : SkewRAL α → SkewRAL α
  | .nil => .nil
  | .digit w t rest =>
    if Nat.beq k 0 then .digit w t rest
    else if Nat.ble w k then drop (k - w) rest
    else dropTree k w t rest

/-- Tail-recursive `O(n)` builder from a reversed list (`ofListRev xs acc`
represents `xs.reverse ++ acc.toList`, `O(1)` stack depth). -/
def ofListRev : List α → SkewRAL α → SkewRAL α
  | [], acc => acc
  | x :: xs, acc => ofListRev xs (acc.cons x)

/-- `O(n)` tail-recursive builder preserving list order (`(ofList xs).toList = xs`). -/
@[inline] def ofList (xs : List α) : SkewRAL α :=
  ofListRev xs.reverse .nil

/-- Measure `(spineSteps, treeSteps)` for looking up `i` (diagnostic / test helper). -/
def lookupStepsTree (w : Nat) : SkewTree α → Nat → Nat → Nat
  | .leaf _, _, acc => acc + 1
  | .node _ l r, i, acc =>
    match i with
    | 0 => acc + 1
    | i' + 1 =>
      let half := w / 2
      if Nat.blt i' half then lookupStepsTree half l i' (acc + 1)
      else lookupStepsTree half r (i' - half) (acc + 1)

def lookupSteps : SkewRAL α → Nat → Nat → Nat
  | .nil, _, acc => acc
  | .digit w t rest, i, acc =>
    if Nat.blt i w then lookupStepsTree w t i (acc + 1)
    else lookupSteps rest (i - w) (acc + 1)

end SkewRAL

/-- Okasaki skew-binary random-access substitution environment with cached `O(1)`
length (for `O(1)` past-the-end de Bruijn index offset and `O(log L)` lookup/shift). -/
structure SubstRAL (α : Type u) where
  len  : Nat
  data : SkewRAL α
  deriving Inhabited

namespace SubstRAL

@[inline] def empty : SubstRAL α := ⟨0, .nil⟩

@[inline] def isEmpty (s : SubstRAL α) : Bool := Nat.beq s.len 0

@[inline] def toList (s : SubstRAL α) : List α := s.data.toList

@[inline] def cons (x : α) (s : SubstRAL α) : SubstRAL α :=
  ⟨s.len + 1, s.data.cons x⟩

@[inline] def head? (s : SubstRAL α) : Option α := s.data.head?

@[inline] def tail (s : SubstRAL α) : SubstRAL α :=
  ⟨s.len - 1, s.data.tail⟩

/-- `O(log L)` lookup returning `Option α` (`O(1)` stack depth). -/
@[inline] def lookup? (s : SubstRAL α) (i : Nat) : Option α :=
  s.data.lookup? i

/-- `O(log L)` shift dropping the first `k` bindings (`O(1)` stack depth). -/
@[inline] def shift (k : Nat) (s : SubstRAL α) : SubstRAL α :=
  if Nat.beq k 0 then s
  else if Nat.ble s.len k then empty
  else ⟨s.len - k, s.data.drop k⟩

/-- Persistent `O(log L)` update. -/
@[inline] def update? (s : SubstRAL α) (i : Nat) (v : α) : Option (SubstRAL α) :=
  match s.data.update? i v with
  | some d' => some ⟨s.len, d'⟩
  | none => none

/-- Tail-recursive builder from a reversed list (`ofListRev xs acc` prepends
`xs.reverse` onto `acc`, `O(1)` stack depth). -/
def ofListRevGo : List α → Nat → SkewRAL α → SubstRAL α
  | [], n, acc => ⟨n, acc⟩
  | x :: xs, n, acc => ofListRevGo xs (n + 1) (acc.cons x)

@[inline] def ofListRev (xs : List α) (acc : SubstRAL α := empty) : SubstRAL α :=
  ofListRevGo xs acc.len acc.data

/-- `O(n)` tail-recursive builder preserving list order (`(ofList xs).toList = xs`). -/
@[inline] def ofList (xs : List α) : SubstRAL α :=
  ofListRev xs.reverse empty

/-- `O(log L)` lookup returning `.hit v` or `.miss (i - s.len)` (zero `Option` alloc). -/
@[inline] def lookupOpt (s : SubstRAL (Expr md)) (i : Nat) : ListNthRes md :=
  match s.data.lookup? i with
  | some r => .hit r
  | none => .miss (i - s.len)

/-- `O(log L)` lookup returning `.bvar (i - s.len)` past the end of `s`. -/
@[inline] def lookupOrBvar0 (s : SubstRAL (Expr md)) (i : Nat) : Expr md :=
  match s.data.lookup? i with
  | some r => r
  | none => mkBvarCold (i - s.len)

/-- `O(log L)` lookup returning `.bvar (d + (i - s.len))` past the end of `s`. -/
@[inline] def lookupOrBvar (d : Nat) (s : SubstRAL (Expr md)) (i : Nat) : Expr md :=
  match s.data.lookup? i with
  | some r => r
  | none => mkBvarAddCold d (i - s.len)

/-- Guarded structurally-recursive bulk instantiation for a `bvar`-closed `SubstRAL`
at depth `d ≥ 1` (`O(1)` closed skip + `O(log L)` `bvar` lookup). -/
def instClosedGo (vs : SubstRAL (Expr md)) (d : Nat) (e : Expr md) : Expr md :=
  if Nat.ble (bvarBoundFO e) d then e
  else
    match e with
    | .bvar i =>
      match vs.data.lookup? (i - d) with
      | some r => r
      | none => mkBvarAddCold d (i - d - vs.len)
    | .fvar _ _ => e
    | .sort _ => e
    | .const _ _ => e
    | .app f a => .app (instClosedGo vs d f) (instClosedGo vs d a)
    | .lam ty body m => .lam (instClosedGo vs d ty) (instClosedGo vs (d + 1) body) m
    | .forallE ty body m => .forallE (instClosedGo vs d ty) (instClosedGo vs (d + 1) body) m
    | .letE ty val body lmeta =>
      .letE (instClosedGo vs d ty) (instClosedGo vs d val) (instClosedGo vs (d + 1) body) lmeta
    | .lit _ => e
    | .proj s i sub => .proj s i (instClosedGo vs d sub)

/-- Specialized `d = 0` guarded bulk instantiation for a `bvar`-closed `SubstRAL`. -/
def instClosedGo0 (vs : SubstRAL (Expr md)) (e : Expr md) : Expr md :=
  if Nat.beq (bvarBoundFO e) 0 then e
  else
    match e with
    | .bvar i =>
      match vs.data.lookup? i with
      | some r => r
      | none => mkBvarCold (i - vs.len)
    | .fvar _ _ => e
    | .sort _ => e
    | .const _ _ => e
    | .app f a => .app (instClosedGo0 vs f) (instClosedGo0 vs a)
    | .lam ty body m => .lam (instClosedGo0 vs ty) (instClosedGo vs 1 body) m
    | .forallE ty body m => .forallE (instClosedGo0 vs ty) (instClosedGo vs 1 body) m
    | .letE ty val body lmeta =>
      .letE (instClosedGo0 vs ty) (instClosedGo0 vs val) (instClosedGo vs 1 body) lmeta
    | .lit _ => e
    | .proj s i sub => .proj s i (instClosedGo0 vs sub)

/-- Guarded bulk instantiation over a `bvar`-closed `SubstRAL` substitution. -/
@[inline] def instClosed (e : Expr md) (vs : SubstRAL (Expr md)) (d : Nat := 0) : Expr md :=
  if Nat.beq vs.len 0 then e
  else match d with
    | 0 => if Nat.beq (bvarBoundFO e) 0 then e else instClosedGo0 vs e
    | _ => if Nat.ble (bvarBoundFO e) d then e else instClosedGo vs d e

end SubstRAL

/-- `O(1)`-bounded check that `xs.length > rem` (zero full-list scan). -/
def listLongerThanFO {α : Type u} : Nat → List α → Bool
  | _, [] => false
  | 0, _ :: _ => true
  | rem + 1, _ :: rest => listLongerThanFO rem rest

/-- Guarded bulk instantiation for a `bvar`-closed replacement list `vs`:
O(1) short-circuit on `vs = []` or `bvarBoundFO e ≤ d`, dispatching `d = 0`
directly to zero-`sub_borrow_56` `instantiate1Go0FO` / `instantiateListClosedGo0FO`,
and promoting deep replacement spines (`vs.length > 16`) to an Okasaki skew-binary
`SubstRAL` (`O(log L)` lookup, `O(1)` stack depth). -/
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
        | _ :: _ =>
          if listLongerThanFO 16 rest then SubstRAL.instClosedGo0 (SubstRAL.ofList vs) e
          else instantiateListClosedGo0FO vs e
    | _ =>
      if Nat.ble (bvarBoundFO e) d then e
      else
        match rest with
        | [] => instantiate1GoFO v d e
        | _ :: _ =>
          if listLongerThanFO 16 rest then SubstRAL.instClosedGo (SubstRAL.ofList vs) d e
          else instantiateListClosedGoFO vs d e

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

/-- Guarded first-order `Expr.abstract1`: single top-of-function `fvarBoundFO`
short-circuit with flat 1-level structural recursion. -/
def abstract1GoFO (d : Nat) (k : Nat) (e : Expr md) : Expr md :=
  if Nat.ble (fvarBoundFO e) d then e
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

/-- O(1)-guarded `abstract1GoFO` for Lean C (`@[csimp]`): uses `Expr.fvarBRaw`
directly without ever walking `.fvar` type annotations (`fvarBoundFO`). -/
def abstract1GoFOFast {md : Mode} (d : Nat) (k : Nat) (e : Expr md) : Expr md :=
  let r := e.fvarBRaw
  if r < satRange && Nat.ble r d then e
  else
    match e with
    | .bvar _ => e
    | .fvar idx _ => if Nat.beq idx d then .bvar k else e
    | .sort _ => e
    | .const _ _ => e
    | .app f a =>
      .app (abstract1GoFOFast d k f) (abstract1GoFOFast d k a)
    | .lam ty body m =>
      .lam (abstract1GoFOFast d k ty) (abstract1GoFOFast d (k + 1) body) m
    | .forallE ty body m =>
      .forallE (abstract1GoFOFast d k ty) (abstract1GoFOFast d (k + 1) body) m
    | .letE ty val body lmeta =>
      .letE (abstract1GoFOFast d k ty) (abstract1GoFOFast d k val)
        (abstract1GoFOFast d (k + 1) body) lmeta
    | .lit _ => e
    | .proj s i sub => .proj s i (abstract1GoFOFast d k sub)

private theorem abstract1GoFO_self_of_fvarBRaw_le : ∀ {md : Mode} (d k : Nat) (e : Expr md),
    e.fvarBRaw < satRange → e.fvarBRaw ≤ d → abstract1GoFO d k e = e
  | _, d, k, e, hlt, hle => by
    unfold abstract1GoFO
    split
    · rfl
    · cases e with
      | bvar _ | sort _ | const _ _ | lit _ => rfl
      | fvar idx ty =>
        simp only [Expr.fvarBRaw_fvar] at hlt hle
        have hne : Nat.beq idx d = false := by
          cases hb : Nat.beq idx d with
          | false => rfl
          | true => have := Nat.eq_of_beq_eq_true hb; omega
        simp [hne]
      | app f a =>
        simp only [Expr.fvarBRaw_app] at hlt hle
        dsimp only
        rw [abstract1GoFO_self_of_fvarBRaw_le d k f (by omega) (by omega),
            abstract1GoFO_self_of_fvarBRaw_le d k a (by omega) (by omega)]
      | lam ty b m =>
        simp only [Expr.fvarBRaw_lam] at hlt hle
        dsimp only
        rw [abstract1GoFO_self_of_fvarBRaw_le d k ty (by omega) (by omega),
            abstract1GoFO_self_of_fvarBRaw_le d (k + 1) b (by omega) (by omega)]
      | forallE ty b m =>
        simp only [Expr.fvarBRaw_forallE] at hlt hle
        dsimp only
        rw [abstract1GoFO_self_of_fvarBRaw_le d k ty (by omega) (by omega),
            abstract1GoFO_self_of_fvarBRaw_le d (k + 1) b (by omega) (by omega)]
      | letE ty v b l =>
        simp only [Expr.fvarBRaw_letE] at hlt hle
        dsimp only
        rw [abstract1GoFO_self_of_fvarBRaw_le d k ty (by omega) (by omega),
            abstract1GoFO_self_of_fvarBRaw_le d k v (by omega) (by omega),
            abstract1GoFO_self_of_fvarBRaw_le d (k + 1) b (by omega) (by omega)]
      | proj s i sub =>
        simp only [Expr.fvarBRaw_proj] at hlt hle
        dsimp only
        rw [abstract1GoFO_self_of_fvarBRaw_le d k sub hlt hle]

private theorem abstract1GoFOFast_self_of_fvarBound_le : ∀ {md : Mode} (d k : Nat) (e : Expr md),
    (exprMetaFO e).fvarBound ≤ d → abstract1GoFOFast d k e = e
  | _, d, k, e, hle => by
    unfold abstract1GoFOFast
    dsimp only
    split
    · rfl
    · cases e with
      | bvar _ | sort _ | const _ _ | lit _ => rfl
      | fvar idx ty =>
        simp only [exprMetaFO, natMaxFO_eq_max_sf] at hle
        have hne : Nat.beq idx d = false := by
          cases hb : Nat.beq idx d with
          | false => rfl
          | true => have := Nat.eq_of_beq_eq_true hb; omega
        simp [hne]
      | app f a =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at hle
        dsimp only
        rw [abstract1GoFOFast_self_of_fvarBound_le d k f (by omega),
            abstract1GoFOFast_self_of_fvarBound_le d k a (by omega)]
      | lam ty b m =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at hle
        dsimp only
        rw [abstract1GoFOFast_self_of_fvarBound_le d k ty (by omega),
            abstract1GoFOFast_self_of_fvarBound_le d (k + 1) b (by omega)]
      | forallE ty b m =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at hle
        dsimp only
        rw [abstract1GoFOFast_self_of_fvarBound_le d k ty (by omega),
            abstract1GoFOFast_self_of_fvarBound_le d (k + 1) b (by omega)]
      | letE ty v b l =>
        simp only [exprMetaFO] at hle
        have hm1 : (if Nat.ble (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound then (exprMetaFO v).fvarBound else (exprMetaFO ty).fvarBound) = max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound := natMaxFO_eq_max_sf _ _
        rw [hm1] at hle
        have hm2 : (if Nat.ble (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound then (exprMetaFO b).fvarBound else max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) = max (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound := natMaxFO_eq_max_sf _ _
        rw [hm2] at hle
        dsimp only
        rw [abstract1GoFOFast_self_of_fvarBound_le d k ty (by omega),
            abstract1GoFOFast_self_of_fvarBound_le d k v (by omega),
            abstract1GoFOFast_self_of_fvarBound_le d (k + 1) b (by omega)]
      | proj s i sub =>
        simp only [exprMetaFO] at hle
        dsimp only
        rw [abstract1GoFOFast_self_of_fvarBound_le d k sub hle]

private theorem abstract1GoFO_eq_fast_aux : ∀ {md : Mode} (d k : Nat) (e : Expr md),
    abstract1GoFO d k e = abstract1GoFOFast d k e
  | _, d, k, e => by
    by_cases h1 : Nat.ble (fvarBoundFO e) d = true
    · have hle : (exprMetaFO e).fvarBound ≤ d := Nat.le_of_ble_eq_true h1
      rw [show abstract1GoFO d k e = e by unfold abstract1GoFO; simp [h1]]
      exact (abstract1GoFOFast_self_of_fvarBound_le d k e hle).symm
    · by_cases h2 : (decide (e.fvarBRaw < satRange) && Nat.ble e.fvarBRaw d) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        rw [abstract1GoFO_self_of_fvarBRaw_le d k e h2.1 (Nat.le_of_ble_eq_true h2.2)]
        unfold abstract1GoFOFast
        simp [h2.1, h2.2]
      · unfold abstract1GoFO abstract1GoFOFast
        dsimp only
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        cases e with
        | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => rfl
        | app f a => dsimp only; rw [abstract1GoFO_eq_fast_aux d k f, abstract1GoFO_eq_fast_aux d k a]
        | lam ty b m => dsimp only; rw [abstract1GoFO_eq_fast_aux d k ty, abstract1GoFO_eq_fast_aux d (k + 1) b]
        | forallE ty b m => dsimp only; rw [abstract1GoFO_eq_fast_aux d k ty, abstract1GoFO_eq_fast_aux d (k + 1) b]
        | letE ty v b l =>
          dsimp only
          rw [abstract1GoFO_eq_fast_aux d k ty, abstract1GoFO_eq_fast_aux d k v,
              abstract1GoFO_eq_fast_aux d (k + 1) b]
        | proj s i sub => dsimp only; rw [abstract1GoFO_eq_fast_aux d k sub]

@[csimp] theorem abstract1GoFO_eq_fast : @abstract1GoFO = @abstract1GoFOFast := by
  funext md d k e
  exact abstract1GoFO_eq_fast_aux d k e

/-- Guarded first-order `Expr.abstract1` (O(1) short-circuit whenever
`fvarBoundFO e ≤ d`, backed by O(1) `e.fvarBRaw` `@[csimp]` in Lean C). -/
def abstract1FO (e : Expr md) (d : Nat) (k : Nat := 0) : Expr md :=
  if Nat.ble (fvarBoundFO e) d then e
  else abstract1GoFO d k e

@[inline] def abstract1FOFast {md : Mode} (e : Expr md) (d : Nat) (k : Nat := 0) : Expr md :=
  abstract1GoFOFast d k e

@[csimp] theorem abstract1FO_eq_fast : @abstract1FO = @abstract1FOFast := by
  funext md e d k
  unfold abstract1FO abstract1FOFast
  rw [← abstract1GoFO_eq_fast_aux d k e]
  unfold abstract1GoFO
  by_cases h : Nat.ble (fvarBoundFO e) d = true <;> simp [h]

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

/-- O(1)-guarded `abstractRangeGoFO` for Lean C (`@[csimp]`). -/
def abstractRangeGoFOFast {md : Mode} (d hi : Nat) (c : Nat) (e : Expr md) : Expr md :=
  let r := e.fvarBRaw
  if r < satRange && Nat.ble r d then e
  else
    match e with
    | .bvar _ => e
    | .fvar idx _ =>
      if Nat.ble d idx && Nat.blt idx hi then .bvar (c + (hi - 1 - idx)) else e
    | .sort _ => e
    | .const _ _ => e
    | .app f a =>
      .app (abstractRangeGoFOFast d hi c f) (abstractRangeGoFOFast d hi c a)
    | .lam ty body m =>
      .lam (abstractRangeGoFOFast d hi c ty) (abstractRangeGoFOFast d hi (c + 1) body) m
    | .forallE ty body m =>
      .forallE (abstractRangeGoFOFast d hi c ty) (abstractRangeGoFOFast d hi (c + 1) body) m
    | .letE ty val body lmeta =>
      .letE (abstractRangeGoFOFast d hi c ty) (abstractRangeGoFOFast d hi c val)
        (abstractRangeGoFOFast d hi (c + 1) body) lmeta
    | .lit _ => e
    | .proj s i sub => .proj s i (abstractRangeGoFOFast d hi c sub)

private theorem abstractRangeGoFO_self_of_fvarBRaw_le : ∀ {md : Mode} (d hi c : Nat) (e : Expr md),
    e.fvarBRaw < satRange → e.fvarBRaw ≤ d → abstractRangeGoFO d hi c e = e
  | _, d, hi, c, e, hlt, hle => by
    unfold abstractRangeGoFO
    split
    · rfl
    · cases e with
      | bvar _ | sort _ | const _ _ | lit _ => rfl
      | fvar idx ty =>
        simp only [Expr.fvarBRaw_fvar] at hlt hle
        have hnb : Nat.ble d idx = false := by
          cases hb : Nat.ble d idx with
          | false => rfl
          | true => have := Nat.le_of_ble_eq_true hb; omega
        simp [hnb]
      | app f a =>
        simp only [Expr.fvarBRaw_app] at hlt hle
        dsimp only
        rw [abstractRangeGoFO_self_of_fvarBRaw_le d hi c f (by omega) (by omega),
            abstractRangeGoFO_self_of_fvarBRaw_le d hi c a (by omega) (by omega)]
      | lam ty b m =>
        simp only [Expr.fvarBRaw_lam] at hlt hle
        dsimp only
        rw [abstractRangeGoFO_self_of_fvarBRaw_le d hi c ty (by omega) (by omega),
            abstractRangeGoFO_self_of_fvarBRaw_le d hi (c + 1) b (by omega) (by omega)]
      | forallE ty b m =>
        simp only [Expr.fvarBRaw_forallE] at hlt hle
        dsimp only
        rw [abstractRangeGoFO_self_of_fvarBRaw_le d hi c ty (by omega) (by omega),
            abstractRangeGoFO_self_of_fvarBRaw_le d hi (c + 1) b (by omega) (by omega)]
      | letE ty v b l =>
        simp only [Expr.fvarBRaw_letE] at hlt hle
        dsimp only
        rw [abstractRangeGoFO_self_of_fvarBRaw_le d hi c ty (by omega) (by omega),
            abstractRangeGoFO_self_of_fvarBRaw_le d hi c v (by omega) (by omega),
            abstractRangeGoFO_self_of_fvarBRaw_le d hi (c + 1) b (by omega) (by omega)]
      | proj s i sub =>
        simp only [Expr.fvarBRaw_proj] at hlt hle
        dsimp only
        rw [abstractRangeGoFO_self_of_fvarBRaw_le d hi c sub hlt hle]

private theorem abstractRangeGoFOFast_self_of_fvarBound_le : ∀ {md : Mode} (d hi c : Nat) (e : Expr md),
    (exprMetaFO e).fvarBound ≤ d → abstractRangeGoFOFast d hi c e = e
  | _, d, hi, c, e, hle => by
    unfold abstractRangeGoFOFast
    dsimp only
    split
    · rfl
    · cases e with
      | bvar _ | sort _ | const _ _ | lit _ => rfl
      | fvar idx ty =>
        simp only [exprMetaFO, natMaxFO_eq_max_sf] at hle
        have hnb : Nat.ble d idx = false := by
          cases hb : Nat.ble d idx with
          | false => rfl
          | true => have := Nat.le_of_ble_eq_true hb; omega
        simp [hnb]
      | app f a =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at hle
        dsimp only
        rw [abstractRangeGoFOFast_self_of_fvarBound_le d hi c f (by omega),
            abstractRangeGoFOFast_self_of_fvarBound_le d hi c a (by omega)]
      | lam ty b m =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at hle
        dsimp only
        rw [abstractRangeGoFOFast_self_of_fvarBound_le d hi c ty (by omega),
            abstractRangeGoFOFast_self_of_fvarBound_le d hi (c + 1) b (by omega)]
      | forallE ty b m =>
        simp only [exprMetaFO, exprMetaMergeBinFO, natMaxFO_eq_max_sf] at hle
        dsimp only
        rw [abstractRangeGoFOFast_self_of_fvarBound_le d hi c ty (by omega),
            abstractRangeGoFOFast_self_of_fvarBound_le d hi (c + 1) b (by omega)]
      | letE ty v b l =>
        simp only [exprMetaFO] at hle
        have hm1 : (if Nat.ble (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound then (exprMetaFO v).fvarBound else (exprMetaFO ty).fvarBound) = max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound := natMaxFO_eq_max_sf _ _
        rw [hm1] at hle
        have hm2 : (if Nat.ble (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound then (exprMetaFO b).fvarBound else max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) = max (max (exprMetaFO ty).fvarBound (exprMetaFO v).fvarBound) (exprMetaFO b).fvarBound := natMaxFO_eq_max_sf _ _
        rw [hm2] at hle
        dsimp only
        rw [abstractRangeGoFOFast_self_of_fvarBound_le d hi c ty (by omega),
            abstractRangeGoFOFast_self_of_fvarBound_le d hi c v (by omega),
            abstractRangeGoFOFast_self_of_fvarBound_le d hi (c + 1) b (by omega)]
      | proj s i sub =>
        simp only [exprMetaFO] at hle
        dsimp only
        rw [abstractRangeGoFOFast_self_of_fvarBound_le d hi c sub hle]

private theorem abstractRangeGoFO_eq_fast_aux : ∀ {md : Mode} (d hi c : Nat) (e : Expr md),
    abstractRangeGoFO d hi c e = abstractRangeGoFOFast d hi c e
  | _, d, hi, c, e => by
    by_cases h1 : Nat.ble (fvarBoundFO e) d = true
    · have hle : (exprMetaFO e).fvarBound ≤ d := Nat.le_of_ble_eq_true h1
      rw [show abstractRangeGoFO d hi c e = e by unfold abstractRangeGoFO; simp [h1]]
      exact (abstractRangeGoFOFast_self_of_fvarBound_le d hi c e hle).symm
    · by_cases h2 : (decide (e.fvarBRaw < satRange) && Nat.ble e.fvarBRaw d) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        rw [abstractRangeGoFO_self_of_fvarBRaw_le d hi c e h2.1 (Nat.le_of_ble_eq_true h2.2)]
        unfold abstractRangeGoFOFast
        simp [h2.1, h2.2]
      · unfold abstractRangeGoFO abstractRangeGoFOFast
        dsimp only
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        cases e with
        | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => rfl
        | app f a => dsimp only; rw [abstractRangeGoFO_eq_fast_aux d hi c f, abstractRangeGoFO_eq_fast_aux d hi c a]
        | lam ty b m => dsimp only; rw [abstractRangeGoFO_eq_fast_aux d hi c ty, abstractRangeGoFO_eq_fast_aux d hi (c + 1) b]
        | forallE ty b m => dsimp only; rw [abstractRangeGoFO_eq_fast_aux d hi c ty, abstractRangeGoFO_eq_fast_aux d hi (c + 1) b]
        | letE ty v b l =>
          dsimp only
          rw [abstractRangeGoFO_eq_fast_aux d hi c ty, abstractRangeGoFO_eq_fast_aux d hi c v,
              abstractRangeGoFO_eq_fast_aux d hi (c + 1) b]
        | proj s i sub => dsimp only; rw [abstractRangeGoFO_eq_fast_aux d hi c sub]

@[csimp] theorem abstractRangeGoFO_eq_fast : @abstractRangeGoFO = @abstractRangeGoFOFast := by
  funext md d hi c e
  exact abstractRangeGoFO_eq_fast_aux d hi c e

/-- Guarded first-order `Expr.abstractRange` (O(1) short-circuit on `k = 0` or
`fvarBoundFO e ≤ d`, dispatching `k = 1` directly to `abstract1GoFO`). -/
def abstractRangeFO (e : Expr md) (d k : Nat) (c : Nat := 0) : Expr md :=
  if Nat.beq k 0 then e
  else if Nat.ble (fvarBoundFO e) d then e
  else if Nat.beq k 1 then abstract1GoFO d c e
  else abstractRangeGoFO d (d + k) c e

@[inline] def abstractRangeFOFast {md : Mode} (e : Expr md) (d k : Nat) (c : Nat := 0) : Expr md :=
  if Nat.beq k 0 then e
  else if Nat.beq k 1 then abstract1GoFOFast d c e
  else abstractRangeGoFOFast d (d + k) c e

@[csimp] theorem abstractRangeFO_eq_fast : @abstractRangeFO = @abstractRangeFOFast := by
  funext md e d k c
  unfold abstractRangeFO abstractRangeFOFast
  by_cases hk0 : Nat.beq k 0 = true
  · simp [hk0]
  · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
    rw [← abstract1GoFO_eq_fast_aux d c e, ← abstractRangeGoFO_eq_fast_aux d (d + k) c e]
    by_cases hfb : Nat.ble (fvarBoundFO e) d = true
    · simp only [hfb, ↓reduceIte]
      by_cases hk1 : Nat.beq k 1 = true
      · simp only [hk1, ↓reduceIte]; unfold abstract1GoFO; simp [hfb]
      · simp only [hk1, Bool.false_eq_true, ↓reduceIte]; unfold abstractRangeGoFO; simp [hfb]
    · simp [hfb]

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
