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

end Ix.Cert.ProgramBridge.Tiling2Check
