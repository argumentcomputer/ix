module

public import IxCK.Kernel.Model.Annot.BitLevels

public section

/-!
# The level footprint the reading reads (`lpDefF`)

`denoteMeta_params_ext` asks `allLevelParamsDefined` of the read term,
and that predicate looks INSIDE an `fvar`'s type annotation — which
`denoteMeta` never reads (an opener reads as its de Bruijn slot).
`lpDefF` is the same footprint with the `fvar` types ignored: an
opening at fvars keeps it, and the reading is ψ-congruent under it
(`denoteMeta_params_extF`).  The uniform block's datum and the
recursor rules' parameter reading both read their fields under it.
-/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open SetTheory
open Ix.Kernel.Term Ix.Kernel.Verify
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (CheckMode Env Expr Level ConstantVal ConstantInfo LevelParam Mode)

variable {V : Type w} [SetTheory V]

/-! ## 1. `lpDefF` — the level footprint `denoteMeta` reads -/

section LpDefF

/-- Are the level parameters `denoteMeta` can read among `ps`?
`Expr.allLevelParamsDefined` with the `fvar` type annotations
IGNORED (an `fvar` reads as its de Bruijn slot). -/
@[expose] def lpDefF (ps : List LevelParam) : Expr md → Bool
  | .bvar _ => true
  | .fvar _ _ => true
  | .sort u => u.allParamsDefined ps
  | .const _ us => us.all (Level.allParamsDefined ps)
  | .app f a => lpDefF ps f && lpDefF ps a
  | .lam t b m => lpDefF ps t && lpDefF ps b && m.pw.paramsDefined ps
  | .forallE t b m => lpDefF ps t && lpDefF ps b && m.pw.paramsDefined ps
  | .letE t v b _ => lpDefF ps t && lpDefF ps v && lpDefF ps b
  | .lit _ => true
  | .proj _ _ e => lpDefF ps e

variable {ps : List LevelParam}

omit [SetTheory V] in
theorem lpDefF_of_allLevelParamsDefined :
    ∀ (e : Expr md), e.allLevelParamsDefined ps = true → lpDefF ps e = true := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [lpDefF, ihf h.1, iha h.2, Bool.and_self]
  | lam t b m iht ihb =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [lpDefF, iht h.1.1, ihb h.1.2, h.2, Bool.and_self]
  | forallE t b m iht ihb =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [lpDefF, iht h.1.1, ihb h.1.2, h.2, Bool.and_self]
  | letE t v b _ iht ihv ihb =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [lpDefF, iht h.1.1, ihv h.1.2, ihb h.2, Bool.and_self]
  | proj s i e ihe =>
    intro h
    simp only [Expr.allLevelParamsDefined] at h
    simp only [lpDefF, ihe h]
  | bvar => intro _; rfl
  | fvar => intro _; rfl
  | lit => intro _; rfl
  | sort u => intro h; simpa [lpDefF, Expr.allLevelParamsDefined] using h
  | const n us => intro h; simpa [lpDefF, Expr.allLevelParamsDefined] using h

omit [SetTheory V] in
theorem lpDefF_instantiate1 {v : Expr md} (hv : lpDefF ps v = true) :
    ∀ (e : Expr md) (k : Nat), lpDefF ps e = true → lpDefF ps (e.instantiate1 v k) = true := by
  intro e
  induction e <;> intro k h <;> simp_all [Expr.instantiate1, lpDefF]
  case bvar i =>
    split
    · exact hv
    · split <;> rfl

end LpDefF

/-! ## 2. The reading is ψ-congruent at the `lpDefF` footprint

`denoteMeta_params_ext` (`Model/Annot/BitLevels.lean`) with the one
difference in the binder cases: the body is opened at an `fvar`, and
`lpDefF` of an opened body needs nothing of the fvar's annotation. -/

section Ext

variable {env : Env md}

theorem denoteMeta_params_extF (m : EnvModel V env)
    {ps : List LevelParam} {φ₁ φ₂ : LevelParam → Nat}
    (hφ : ∀ p ∈ ps, φ₁ p = φ₂ p) :
    ∀ (d : Nat) (e : Expr md), lpDefF ps e = true →
      denoteMeta m.acval env φ₁ d e = denoteMeta m.acval env φ₂ d e := by
  intro d e
  induction d, e using denoteMeta.induct (env := env) with
  | case1 d u =>
    intro hd
    rw [denoteMeta, denoteMeta,
      Level.eval_ext (by simpa [lpDefF] using hd) hφ]
  | case2 d idx ty => intro _; rw [denoteMeta, denoteMeta]
  | case3 d n us ci h1 h2 =>
    intro hd
    rw [denoteMeta, denoteMeta, h1]
    dsimp only
    rw [if_pos h2, if_pos h2]
    refine congrArg _ (m.acval_params n ci h1 _ _ fun p hpm => ?_)
    refine Level.substFn_ext hφ ?_ h2 p hpm
    intro u hu
    simp only [lpDefF, List.all_eq_true] at hd
    exact hd u hu
  | case4 d n us ci h1 h2 =>
    intro _
    rw [denoteMeta, denoteMeta, h1]
    dsimp only
    rw [if_neg h2, if_neg h2]
  | case5 d n us h1 => intro _; rw [denoteMeta, denoteMeta, h1]
  | case6 d ty body mb ihty ihbody =>
    intro hd
    simp only [lpDefF, Bool.and_eq_true] at hd
    have hpw : pwBit φ₁ mb.pw = pwBit φ₂ mb.pw := by
      unfold pwBit
      rw [Ix.Kernel.PropWhen.holds_ext hd.2 hφ]
    rw [denoteMeta, denoteMeta, ← ihty hd.1.1,
      ← ihbody (lpDefF_instantiate1 rfl _ 0 hd.1.2)]
    simp only [hpw]
  | case7 d ty body mb ihty ihbody =>
    intro hd
    simp only [lpDefF, Bool.and_eq_true] at hd
    have hpw : pwBit φ₁ mb.pw = pwBit φ₂ mb.pw := by
      unfold pwBit
      rw [Ix.Kernel.PropWhen.holds_ext hd.2 hφ]
    rw [denoteMeta, denoteMeta, ← ihty hd.1.1,
      ← ihbody (lpDefF_instantiate1 rfl _ 0 hd.1.2)]
    simp only [hpw]
  | case8 d fe a ihf iha =>
    intro hd
    simp only [lpDefF, Bool.and_eq_true] at hd
    rw [denoteMeta, denoteMeta, ← ihf hd.1, ← iha hd.2]
  | case9 d ty val body =>
    intro _
    rw [denoteMeta, denoteMeta]
  | case10 d sn i e ihe =>
    intro hd
    rw [denoteMeta, denoteMeta, ← ihe (by simpa [lpDefF] using hd)]
  | case11 d k hsup =>
    intro _
    rw [denoteMeta, denoteMeta, if_pos hsup, if_pos hsup]
    obtain ⟨ez, es⟩ := acval_natPair m hsup
      (Level.substFn φ₁ [] []) (Level.substFn φ₂ [] [])
    rw [ez, es]
  | case12 d k hsup =>
    intro _
    rw [denoteMeta, denoteMeta, if_neg hsup, if_neg hsup]
  | case13 d s hsup =>
    intro _
    rw [denoteMeta, denoteMeta, if_pos hsup, if_pos hsup]
    have hg := hsup
    simp only [Ix.Kernel.strLitSupported, Bool.and_eq_true] at hg
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, -⟩, h2⟩, -⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hg
    obtain ⟨ez, es⟩ := acval_natPair m h0
      (Level.substFn φ₁ [] []) (Level.substFn φ₂ [] [])
    have esol := acval_scalar m stringOfListName stringOfListTyOk h2 rfl
      (by intro ci hh
          simp only [stringOfListTyOk, Bool.and_eq_true] at hh
          exact hh.1)
      (Level.substFn φ₁ [] []) (Level.substFn φ₂ [] [])
    have echar := acval_scalar m charName charTyOk h6 rfl
      (by intro ci hh
          simp only [charTyOk, Bool.and_eq_true] at hh
          exact hh.1)
      (Level.substFn φ₁ [] []) (Level.substFn φ₂ [] [])
    have eofn := acval_scalar m charOfNatName charOfNatTyOk h7 rfl
      (by intro ci hh
          simp only [charOfNatTyOk, Bool.and_eq_true] at hh
          exact hh.1)
      (Level.substFn φ₁ [] []) (Level.substFn φ₂ [] [])
    have enil := acval_one m listNilName listNilTyOk h4 rfl
      (by intro ci hh
          simp only [listNilTyOk] at hh
          split at hh
          · next p hpe => simp [hpe]
          · exact nomatch hh)
      φ₁ φ₂
    have econs := acval_one m listConsName listConsTyOk h5 rfl
      (by intro ci hh
          simp only [listConsTyOk] at hh
          split at hh
          · next p hpe => simp [hpe]
          · exact nomatch hh)
      φ₁ φ₂
    rw [ez, es, esol, echar, eofn, enil, econs]
  | case14 d s hsup =>
    intro _
    rw [denoteMeta, denoteMeta, if_neg hsup, if_neg hsup]
  | case15 d x hxs hfv hc hpi hlam happ hlet hproj hnat hstr =>
    intro _
    cases x with
    | bvar i => rw [denoteMeta.eq_def, denoteMeta.eq_def]
    | sort u => exact absurd rfl (hxs u)
    | fvar i ty => exact absurd rfl (hfv i ty)
    | const n vs => exact absurd rfl (hc n vs)
    | forallE ty b mb => exact absurd rfl (hpi ty b mb)
    | lam ty b mb => exact absurd rfl (hlam ty b mb)
    | app fe a => exact absurd rfl (happ fe a)
    | letE ty v b _ => exact absurd rfl (hlet ty v b _)
    | proj sn i e => exact absurd rfl (hproj sn i e)
    | lit l =>
      cases l with
      | natVal k => exact absurd rfl (hnat k)
      | strVal s => exact absurd rfl (hstr s)

end Ext

end Ix.Kernel.Model
