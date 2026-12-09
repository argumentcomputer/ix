import IxCC.Ground.Syntax

/-!
# Strict `let`s (`IxCC.Ground.StrictLets`)

SrcEval evaluates a `let`'s value strictly. Two `let` shapes of the stored ζ-reduct relate that
value to nothing the kernel checks in the `let`'s own context:

* a dead `let` (`zcopy b e = none`): the stored term has no copy of the value;
* a closure-capture `let` (`cloSite?`): the copy occurs only under the λ, so the value is related
  only in the λ's context, which is empty when the λ's domain is.

Strict mode accepts a dead `let` that may be relevant only when its value is inert (`deadInertB`:
a sort, a Π, a λ or a literal, each of which evaluates in one step without forcing, calling or
projecting anything), and a closure-capture `let` that may be relevant only when the λ's domain
is the stored type of a stored constant (so it has a member in every environment).
`strictDeads` and `strictCloDoms` list what those conditions are asked of, walked as `witDoms`
walks (at every level); a `let` irrelevant at every instance is never evaluated and is skipped.
-/

namespace IxCC.Grounding

open Ix.Kernel
open IxCC.Src (Term)

/-- A term whose evaluation forces, calls and projects nothing. -/
def deadInertB : Term → Bool
  | .sort _ | .pi .. | .lam .. | .natLit _ | .strLit _ => true
  | _ => false

/-- The values of the dead `let`s that may be relevant, walked as `witDoms` walks. -/
def strictDeads : Term → KExpr → List Term
  | .app f a _ _, .app f' a' => strictDeads f f' ++ strictDeads a a'
  | .lam _ _ body, .lam _ body' _ => strictDeads body body'
  | .proj _ _ x, .proj _ _ x' => strictDeads x x'
  | .letE _ _ r _ v b, e =>
    (match zcopy b e with
      | some v' => if subAt0B v' e then strictDeads v v' else []
      | none => if r.alwaysIrr then [] else [v]) ++
    ((match cloSite? b e with
      | some (_, cp) => strictDeads v cp
      | none => []) ++
    ((match witSite? b e with
      | some (_, cp) => strictDeads v cp
      | none => []) ++ strictDeads b e))
  | _, _ => []

/-- The λ domains of the closure-capture `let`s that may be relevant, walked as `witDoms` walks. -/
def strictCloDoms : Term → KExpr → List KExpr
  | .app f a _ _, .app f' a' => strictCloDoms f f' ++ strictCloDoms a a'
  | .lam _ _ body, .lam _ body' _ => strictCloDoms body body'
  | .proj _ _ x, .proj _ _ x' => strictCloDoms x x'
  | .letE _ _ r _ v b, e =>
    (match zcopy b e with
      | some v' => if subAt0B v' e then strictCloDoms v v' else []
      | none => []) ++
    ((match cloSite? b e with
      | some (A, cp) => (if r.alwaysIrr then [] else [A]) ++ strictCloDoms v cp
      | none => []) ++
    ((match witSite? b e with
      | some (_, cp) => strictCloDoms v cp
      | none => []) ++ strictCloDoms b e))
  | _, _ => []

/-- A `let` irrelevant at every instance is irrelevant at each. -/
theorem irrAt_of_alwaysIrr {r : IxCC.Src.Rel} {ls : IxCC.Src.Levels} (h : r.alwaysIrr = true) :
    r.irrAt ls = true := by
  cases r with
  | rel => exact absurd h (by decide)
  | type => rfl
  | proof w =>
    cases w with
    | never => exact absurd h (by decide)
    | allZero ps =>
      cases ps with
      | nil => rfl
      | cons q qs =>
        first
          | cases h
          | (revert h; simp [IxCC.Src.Rel.alwaysIrr, IxCC.Src.Rel.irrWhen, IxCC.Src.PropWhen.always,
              BEq.beq])

/-- A `let`-free correspondence (`TermCorr`, the recursor rules') has no strict `let`. -/
theorem strictDeads_of_termCorr {κ : IxCC.Src.CId → KKey} {lps : List Nat} {t : Term} {e : KExpr}
    (h : TermCorr κ lps t e) : strictDeads t e = [] := by
  induction h with
  | app _ _ ihf iha => simp [strictDeads, ihf, iha]
  | lam _ _ _ ihb => simp [strictDeads, ihb]
  | proj _ ih => simp [strictDeads, ih]
  | _ => simp [strictDeads]

theorem strictCloDoms_of_termCorr {κ : IxCC.Src.CId → KKey} {lps : List Nat} {t : Term} {e : KExpr}
    (h : TermCorr κ lps t e) : strictCloDoms t e = [] := by
  induction h with
  | app _ _ ihf iha => simp [strictCloDoms, ihf, iha]
  | lam _ _ _ ihb => simp [strictCloDoms, ihb]
  | proj _ ih => simp [strictCloDoms, ih]
  | _ => simp [strictCloDoms]

end IxCC.Grounding
