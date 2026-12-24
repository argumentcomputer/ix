import Aiur.Tiling.Poly
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-! # Sparse polynomials read through a ring homomorphism, with a sorting normal form

`Aiur.Tiling.Poly` (`Aiur/Aiur/Tiling/Poly.lean`) evaluates a polynomial in its own coefficient
ring. The key-against-circuit comparison of `Tiling2Check` needs the value of a polynomial over
`F` in an arbitrary commutative ring `R`, its coefficients read through `φ : F →+* R`
(`TilingCircuitSem` quantifies over every such ring). This file has that evaluation (`evalH`) and
a normal form (`fnorm`) that sorts the terms by monomial with `List.mergeSort` and then merges
equal monomials in one pass, so a polynomial of `n` terms is normalized in `O(n log n)` monomial
comparisons (`Poly.norm` inserts term by term, `O(n²)`).

Only soundness is proved: every operation preserves `evalH`. Whether `fnorm` is canonical is not
proved and not needed; a non-canonical result can only make a comparison fail.

The last section computes the same normal forms within a budget (`exprPolyF`): a product of sums
can be large, and a checker should stop with no answer rather than run on.

Everything here is generic in the rings; nothing is about a key or a circuit.
-/

namespace Ix.Cert.ProgramBridge.Tiling2Check

open Aiur.Tiling (Mono Poly)
open Aiur.Scalar.Circuit (ArithExpr)

section Eval

variable {F R : Type} [CommRing F] [CommRing R] (φ : F →+* R) (a : ℕ → R)

/-- The value in `R` of a polynomial over `F` under the valuation `a`, coefficients read through
`φ`. -/
def evalH (p : Poly F) : R := (p.map fun t => φ t.2 * Mono.eval a t.1).sum

@[simp] theorem evalH_nil : evalH φ a ([] : Poly F) = 0 := rfl

@[simp] theorem evalH_cons (t : Mono × F) (p : Poly F) :
    evalH φ a (t :: p) = φ t.2 * Mono.eval a t.1 + evalH φ a p := by
  simp [evalH]

@[simp] theorem evalH_append (p q : Poly F) :
    evalH φ a (p ++ q) = evalH φ a p + evalH φ a q := by
  simp [evalH]

/-- The value does not depend on the order of the terms. -/
theorem evalH_perm {p q : Poly F} (h : p.Perm q) : evalH φ a p = evalH φ a q :=
  (h.map _).sum_eq

theorem evalH_neg (p : Poly F) : evalH φ a (Poly.neg p) = -evalH φ a p := by
  induction p with
  | nil => simp [Poly.neg]
  | cons t p ih =>
    simp only [Poly.neg, List.map_cons, evalH_cons] at ih ⊢
    rw [ih, map_neg]
    ring

theorem evalH_mulTerm (t : Mono × F) (q : Poly F) :
    evalH φ a (q.map fun u => (Mono.mul t.1 u.1, t.2 * u.2)) =
      φ t.2 * Mono.eval a t.1 * evalH φ a q := by
  induction q with
  | nil => simp
  | cons u q ih =>
    simp only [List.map_cons, evalH_cons, Mono.eval_mul, ih, map_mul]
    ring

theorem evalH_mul (p q : Poly F) : evalH φ a (Poly.mul p q) = evalH φ a p * evalH φ a q := by
  induction p with
  | nil => simp [Poly.mul]
  | cons t p ih =>
    simp only [Poly.mul, List.flatMap_cons, evalH_append, evalH_cons] at ih ⊢
    rw [evalH_mulTerm, ih]
    ring

/-- The value of an expression in `R`: constants through `φ`, variables through `a`. -/
def exprVal : ArithExpr F → R
  | .const c => φ c
  | .var x => a x
  | .add l r => exprVal l + exprVal r
  | .sub l r => exprVal l - exprVal r
  | .mul l r => exprVal l * exprVal r

end Eval

section Norm

variable {F : Type} [CommRing F] [DecidableEq F]

/-- Put one term in front of a polynomial: merged with the head term when the monomials agree,
dropped when its coefficient is zero. -/
def pushTerm (t : Mono × F) : Poly F → Poly F
  | [] => if t.2 = 0 then [] else [t]
  | u :: p =>
    if t.1 = u.1 then
      if t.2 + u.2 = 0 then p else (u.1, t.2 + u.2) :: p
    else if t.2 = 0 then u :: p else t :: u :: p

/-- Merge adjacent terms with equal monomials and drop zero terms. -/
def combine (p : Poly F) : Poly F := p.foldr pushTerm []

/-- The order the terms are sorted by: lexicographic on monomials. -/
def termLe (t u : Mono × F) : Bool := !Mono.lt u.1 t.1

/-- Sort the terms by monomial, merge equal monomials, drop zero terms. -/
def fnorm (p : Poly F) : Poly F := combine (p.mergeSort termLe)

/-- The constant polynomial, with no term for zero. -/
def pconst (c : F) : Poly F := if c = 0 then [] else [([], c)]

/-- The polynomial of one variable. -/
def pvar (x : ℕ) : Poly F := [([x], 1)]

def padd (p q : Poly F) : Poly F := fnorm (p ++ q)

def psub (p q : Poly F) : Poly F := fnorm (p ++ Poly.neg q)

def pneg (p : Poly F) : Poly F := Poly.neg p

def pmul (p q : Poly F) : Poly F := fnorm (Poly.mul p q)

/-- The normal form of an expression, normalized at every operation. -/
def exprPoly : ArithExpr F → Poly F
  | .const c => pconst c
  | .var x => pvar x
  | .add l r => padd (exprPoly l) (exprPoly r)
  | .sub l r => psub (exprPoly l) (exprPoly r)
  | .mul l r => pmul (exprPoly l) (exprPoly r)

variable {R : Type} [CommRing R] (φ : F →+* R) (a : ℕ → R)

theorem evalH_pushTerm (t : Mono × F) (p : Poly F) :
    evalH φ a (pushTerm t p) = φ t.2 * Mono.eval a t.1 + evalH φ a p := by
  cases p with
  | nil =>
    show evalH φ a (if t.2 = 0 then [] else [t]) = _
    split
    · simp [*]
    · simp
  | cons u p =>
    unfold pushTerm
    by_cases same : t.1 = u.1
    · simp only [same, ↓reduceIte]
      split
      · rename_i zero
        simp only [evalH_cons]
        have hz : φ t.2 * Mono.eval a u.1 + φ u.2 * Mono.eval a u.1 = 0 := by
          rw [← add_mul, ← map_add, zero, map_zero, zero_mul]
        linear_combination -hz
      · simp only [evalH_cons, map_add]
        ring
    · simp only [same, ↓reduceIte]
      split
      · rename_i zero
        simp [zero]
      · simp

theorem evalH_combine (p : Poly F) : evalH φ a (combine p) = evalH φ a p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [combine, List.foldr_cons] at ih ⊢
    rw [evalH_pushTerm, ih, evalH_cons]

/-- **The normal form preserves the value.** -/
theorem evalH_fnorm (p : Poly F) : evalH φ a (fnorm p) = evalH φ a p := by
  unfold fnorm
  rw [evalH_combine]
  exact evalH_perm φ a (List.mergeSort_perm p termLe)

theorem evalH_pconst (c : F) : evalH φ a (pconst c) = φ c := by
  unfold pconst
  split
  · simp [*]
  · simp

omit [DecidableEq F] in
theorem evalH_pvar (x : ℕ) : evalH φ a (pvar x : Poly F) = a x := by
  simp [pvar]

theorem evalH_padd (p q : Poly F) : evalH φ a (padd p q) = evalH φ a p + evalH φ a q := by
  rw [padd, evalH_fnorm, evalH_append]

theorem evalH_psub (p q : Poly F) : evalH φ a (psub p q) = evalH φ a p - evalH φ a q := by
  rw [psub, evalH_fnorm, evalH_append, evalH_neg, sub_eq_add_neg]

omit [DecidableEq F] in
theorem evalH_pneg (p : Poly F) : evalH φ a (pneg p) = -evalH φ a p :=
  evalH_neg φ a p

theorem evalH_pmul (p q : Poly F) : evalH φ a (pmul p q) = evalH φ a p * evalH φ a q := by
  rw [pmul, evalH_fnorm, evalH_mul]

/-- **The normal form of an expression has the expression's value**, in every ring. -/
theorem evalH_exprPoly (e : ArithExpr F) : evalH φ a (exprPoly e) = exprVal φ a e := by
  induction e with
  | const c => simp only [exprPoly, exprVal, evalH_pconst]
  | var x => simp only [exprPoly, exprVal, evalH_pvar]
  | add l r hl hr => simp only [exprPoly, exprVal, evalH_padd, hl, hr]
  | sub l r hl hr => simp only [exprPoly, exprVal, evalH_psub, hl, hr]
  | mul l r hl hr => simp only [exprPoly, exprVal, evalH_pmul, hl, hr]

end Norm

/-! ## Normal forms within a budget

A normal form can be large: a product of sums has as many terms as the product of their term
counts before equal monomials merge. The functions below compute the same normal forms and stop,
returning `none`, when the work would pass a bound; nothing is proved about the bound itself, only
that a result, when there is one, is the unbounded normal form. -/

section Budget

variable {F : Type}

/-- The size of a polynomial: one unit for each term and one for each variable of its
monomials. -/
def psize (p : Poly F) : ℕ := p.foldl (fun n t => n + 1 + t.1.length) 0

/-- A bound on the work of computing normal forms, in size units (`psize`). -/
structure Budget where
  /-- The most one sum or product may cost. -/
  node : ℕ
  /-- The most one pass (over a key graph, or over a list of expressions) may cost. -/
  total : ℕ
  deriving Repr

/-- The budget of `tilingCircuitSemB`: `2 ^ 22` units for one operation, `2 ^ 26` for a pass. -/
def Budget.standard : Budget := ⟨2 ^ 22, 2 ^ 26⟩

/-- Pay `c` units from the fuel `f`, if one operation may cost `c` and the fuel covers it. -/
def payFuel (cap c f : ℕ) : Option ℕ := if c ≤ cap ∧ c ≤ f then some (f - c) else none

/-- A binary operation on two fuelled results, paying `cost` for the operation. -/
def binF (cap : ℕ) (cost : Poly F → Poly F → ℕ) (op : Poly F → Poly F → Poly F)
    (x : Option (Poly F × ℕ)) (k : ℕ → Option (Poly F × ℕ)) : Option (Poly F × ℕ) :=
  match x with
  | none => none
  | some (p, f1) =>
    match k f1 with
    | none => none
    | some (q, f2) =>
      match payFuel cap (cost p q) f2 with
      | none => none
      | some f3 => some (op p q, f3)

theorem binF_some {cap : ℕ} {cost : Poly F → Poly F → ℕ} {op : Poly F → Poly F → Poly F}
    {x : Option (Poly F × ℕ)} {k : ℕ → Option (Poly F × ℕ)} {r : Poly F} {f' : ℕ}
    (h : binF cap cost op x k = some (r, f')) :
    ∃ p f1 q f2, x = some (p, f1) ∧ k f1 = some (q, f2) ∧ r = op p q := by
  cases x with
  | none => simp [binF] at h
  | some pf =>
    obtain ⟨p, f1⟩ := pf
    cases hk : k f1 with
    | none => simp [binF, hk] at h
    | some qf =>
      obtain ⟨q, f2⟩ := qf
      cases hpay : payFuel cap (cost p q) f2 with
      | none => simp [binF, hk, hpay] at h
      | some f3 =>
        simp only [binF, hk, hpay, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨p, f1, q, f2, rfl, hk, h.1.symm⟩

variable [CommRing F] [DecidableEq F]

/-- The normal form of an expression with fuel: the polynomial and the fuel left, or `none` when
an operation is over the cap or the fuel runs out. A sum costs the sizes of its operands, a
product the product of their sizes. -/
def exprPolyF (cap : ℕ) : ArithExpr F → ℕ → Option (Poly F × ℕ)
  | .const c, f => some (pconst c, f)
  | .var x, f => some (pvar x, f)
  | .add l r, f =>
    binF cap (fun p q => psize p + psize q) padd (exprPolyF cap l f) fun f1 => exprPolyF cap r f1
  | .sub l r, f =>
    binF cap (fun p q => psize p + psize q) psub (exprPolyF cap l f) fun f1 => exprPolyF cap r f1
  | .mul l r, f =>
    binF cap (fun p q => psize p * psize q) pmul (exprPolyF cap l f) fun f1 => exprPolyF cap r f1

/-- A fuelled normal form is the normal form. -/
theorem exprPolyF_eq (cap : ℕ) : ∀ (e : ArithExpr F) (f : ℕ) (p : Poly F) (f' : ℕ),
    exprPolyF cap e f = some (p, f') → p = exprPoly e
  | .const c, f, p, f', h => by
    simp only [exprPolyF, Option.some.injEq, Prod.mk.injEq] at h
    have hp := h.1
    subst hp
    simp only [exprPoly]
  | .var x, f, p, f', h => by
    simp only [exprPolyF, Option.some.injEq, Prod.mk.injEq] at h
    have hp := h.1
    subst hp
    simp only [exprPoly]
  | .add l r, f, p, f', h => by
    simp only [exprPolyF] at h
    obtain ⟨p1, f1, q1, f2, h1, h2, rfl⟩ := binF_some h
    have e1 := exprPolyF_eq cap l f p1 f1 h1
    have e2 := exprPolyF_eq cap r f1 q1 f2 h2
    subst e1 e2
    simp only [exprPoly]
  | .sub l r, f, p, f', h => by
    simp only [exprPolyF] at h
    obtain ⟨p1, f1, q1, f2, h1, h2, rfl⟩ := binF_some h
    have e1 := exprPolyF_eq cap l f p1 f1 h1
    have e2 := exprPolyF_eq cap r f1 q1 f2 h2
    subst e1 e2
    simp only [exprPoly]
  | .mul l r, f, p, f', h => by
    simp only [exprPolyF] at h
    obtain ⟨p1, f1, q1, f2, h1, h2, rfl⟩ := binF_some h
    have e1 := exprPolyF_eq cap l f p1 f1 h1
    have e2 := exprPolyF_eq cap r f1 q1 f2 h2
    subst e1 e2
    simp only [exprPoly]

/-- The normal forms of a list of expressions, on one supply of fuel. -/
def exprPolysF (cap : ℕ) : List (ArithExpr F) → ℕ → Option (List (Poly F) × ℕ)
  | [], f => some ([], f)
  | e :: es, f =>
    match exprPolyF cap e f with
    | none => none
    | some (p, f1) =>
      match exprPolysF cap es f1 with
      | none => none
      | some (ps, f2) => some (p :: ps, f2)

theorem exprPolysF_eq (cap : ℕ) : ∀ (es : List (ArithExpr F)) (f : ℕ) (ps : List (Poly F))
    (f' : ℕ), exprPolysF cap es f = some (ps, f') → ps = es.map exprPoly
  | [], f, ps, f', h => by
    simp only [exprPolysF, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  | e :: es, f, ps, f', h => by
    cases h1 : exprPolyF cap e f with
    | none => simp [exprPolysF, h1] at h
    | some pf =>
      obtain ⟨p, f1⟩ := pf
      cases h2 : exprPolysF cap es f1 with
      | none => simp [exprPolysF, h1, h2] at h
      | some rf =>
        obtain ⟨r, f2⟩ := rf
        simp only [exprPolysF, h1, h2, Option.some.injEq, Prod.mk.injEq] at h
        have e1 := exprPolyF_eq cap e f p f1 h1
        have e2 := exprPolysF_eq cap es f1 r f2 h2
        subst e1 e2
        exact h.1.symm

end Budget

end Ix.Cert.ProgramBridge.Tiling2Check
