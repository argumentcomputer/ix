module

public import IxCK.Kernel.Checker.SubstFast
public import IxCK.Kernel.Verify.KeyTrie
public import IxCK.Kernel.Verify.InstList
public import IxCK.Kernel.Verify.AbstractRange
public import IxCK.Kernel.Rules.Annot

set_option linter.unusedSimpArgs false

public section

/-!
# Exact equivalence and telescope theorems for `IxCK/Kernel/Checker/SubstFast.lean`

Proves:
* Exact equality of every guarded first-order metadata, substitution, lifting,
  abstraction, and spine helper in `SubstFast.lean` with its specification in
  `IxCK/Kernel/ExprOps.lean`.
* `IsFvarChain`, `abstractRange_instantiateList_fvarChain`, and
  `lamPw_instantiateList_fvarChain` for zero-domain-abstraction telescope
  inference in `CoreFast.lean`.
* `annot_self_of_noLetProj` for the O(1) zero-walk pre-annotated skip in
  `annotateFast`.
-/

namespace Ix.Kernel

/-! ## `Nat` max and 1-argument `Expr` metadata queries -/

@[simp] theorem natMaxFO_eq (a b : Nat) : natMaxFO a b = max a b := by
  unfold natMaxFO
  by_cases h : Nat.ble a b = true
  · rw [if_pos h]
    have hle : a ≤ b := Nat.le_of_ble_eq_true h
    omega
  · rw [if_neg h]
    have hgt : ¬ (a ≤ b) := fun hle => h (Nat.ble_eq_true_of_le hle)
    omega

private theorem ite_natBle_eq_max (a b : Nat) :
    (if Nat.ble a b then b else a) = max a b :=
  natMaxFO_eq a b

theorem exprMetaFO_bvarBound : ∀ (e : Expr md), (exprMetaFO e).bvarBound = e.bvarBound
  | .bvar _ => rfl
  | .fvar _ _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .lit _ => rfl
  | .app f a => by
    dsimp only [exprMetaFO, exprMetaMergeBinFO, Expr.bvarBound]
    rw [natMaxFO_eq, exprMetaFO_bvarBound f, exprMetaFO_bvarBound a]
  | .lam ty body _ => by
    dsimp only [exprMetaFO, exprMetaMergeBinFO, Expr.bvarBound]
    rw [natMaxFO_eq, exprMetaFO_bvarBound ty, exprMetaFO_bvarBound body]
  | .forallE ty body _ => by
    dsimp only [exprMetaFO, exprMetaMergeBinFO, Expr.bvarBound]
    rw [natMaxFO_eq, exprMetaFO_bvarBound ty, exprMetaFO_bvarBound body]
  | .letE ty val body _ => by
    simp only [exprMetaFO, Expr.bvarBound, ite_natBle_eq_max, exprMetaFO_bvarBound ty,
      exprMetaFO_bvarBound val, exprMetaFO_bvarBound body]
  | .proj _ _ sub => exprMetaFO_bvarBound sub

@[simp] theorem bvarBoundFO_eq (e : Expr md) : bvarBoundFO e = e.bvarBound :=
  exprMetaFO_bvarBound e

@[simp] theorem looseBVarsBoundedFO_eq (k : Nat) (e : Expr md) :
    looseBVarsBoundedFO k e = e.looseBVarsBounded k := by
  unfold looseBVarsBoundedFO
  cases k with
  | zero =>
    rw [bvarBoundFO_eq, Bool.eq_iff_iff, Expr.looseBVarsBounded_iff]
    exact ⟨fun h => Nat.le_of_eq (Nat.eq_of_beq_eq_true h), fun h => by
      have hz : e.bvarBound = 0 := by omega
      rw [hz]
      exact Nat.beq_refl 0⟩
  | succ _ =>
    rw [bvarBoundFO_eq, Bool.eq_iff_iff, Expr.looseBVarsBounded_iff]
    exact ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

/-- Structural specification of the hereditary `fvar` index upper bound
(descending into `.fvar` type annotations), computed in a single pass by `exprMetaFO`. -/
@[expose] def fvarBoundDeep : Expr md → Nat
  | .bvar _ | .sort _ | .const _ _ | .lit _ => 0
  | .fvar idx ty => max (idx + 1) (fvarBoundDeep ty)
  | .app f a => max (fvarBoundDeep f) (fvarBoundDeep a)
  | .lam ty body _ | .forallE ty body _ => max (fvarBoundDeep ty) (fvarBoundDeep body)
  | .letE ty val body _ => max (max (fvarBoundDeep ty) (fvarBoundDeep val)) (fvarBoundDeep body)
  | .proj _ _ sub => fvarBoundDeep sub

theorem fvarRange_le_fvarBoundDeep : ∀ (e : Expr md), e.fvarRange ≤ fvarBoundDeep e
  | .bvar _ | .sort _ | .const _ _ | .lit _ => Nat.le_refl 0
  | .fvar idx ty => Nat.le_max_left (idx + 1) (fvarBoundDeep ty)
  | .app f a =>
    Nat.max_le.mpr
      ⟨Nat.le_trans (fvarRange_le_fvarBoundDeep f) (Nat.le_max_left _ _),
       Nat.le_trans (fvarRange_le_fvarBoundDeep a) (Nat.le_max_right _ _)⟩
  | .lam ty body _ =>
    Nat.max_le.mpr
      ⟨Nat.le_trans (fvarRange_le_fvarBoundDeep ty) (Nat.le_max_left _ _),
       Nat.le_trans (fvarRange_le_fvarBoundDeep body) (Nat.le_max_right _ _)⟩
  | .forallE ty body _ =>
    Nat.max_le.mpr
      ⟨Nat.le_trans (fvarRange_le_fvarBoundDeep ty) (Nat.le_max_left _ _),
       Nat.le_trans (fvarRange_le_fvarBoundDeep body) (Nat.le_max_right _ _)⟩
  | .letE ty val body _ => by
    have ht := fvarRange_le_fvarBoundDeep ty
    have hv := fvarRange_le_fvarBoundDeep val
    have hb := fvarRange_le_fvarBoundDeep body
    dsimp only [Expr.fvarRange, fvarBoundDeep]
    omega
  | .proj _ _ sub => fvarRange_le_fvarBoundDeep sub

theorem fvarBoundDeep_eq_zero_iff : ∀ (e : Expr md), fvarBoundDeep e = 0 ↔ e.fvarRange = 0
  | .bvar _ | .sort _ | .const _ _ | .lit _ => Iff.rfl
  | .fvar idx ty => by
    simp only [fvarBoundDeep, Expr.fvarRange, Nat.max_eq_zero_iff]
    omega
  | .app f a => by
    simp only [fvarBoundDeep, Expr.fvarRange, Nat.max_eq_zero_iff,
      fvarBoundDeep_eq_zero_iff f, fvarBoundDeep_eq_zero_iff a]
  | .lam ty body _ => by
    simp only [fvarBoundDeep, Expr.fvarRange, Nat.max_eq_zero_iff,
      fvarBoundDeep_eq_zero_iff ty, fvarBoundDeep_eq_zero_iff body]
  | .forallE ty body _ => by
    simp only [fvarBoundDeep, Expr.fvarRange, Nat.max_eq_zero_iff,
      fvarBoundDeep_eq_zero_iff ty, fvarBoundDeep_eq_zero_iff body]
  | .letE ty val body _ => by
    simp only [fvarBoundDeep, Expr.fvarRange, Nat.max_eq_zero_iff,
      fvarBoundDeep_eq_zero_iff ty, fvarBoundDeep_eq_zero_iff val, fvarBoundDeep_eq_zero_iff body]
  | .proj _ _ sub => fvarBoundDeep_eq_zero_iff sub

theorem exprMetaFO_fvarBound : ∀ (e : Expr md), (exprMetaFO e).fvarBound = fvarBoundDeep e
  | .fvar idx ty => by
    dsimp only [exprMetaFO, fvarBoundDeep]
    rw [natMaxFO_eq, exprMetaFO_fvarBound ty]
  | .bvar _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .lit _ => rfl
  | .app f a => by
    dsimp only [exprMetaFO, exprMetaMergeBinFO, fvarBoundDeep]
    rw [natMaxFO_eq, exprMetaFO_fvarBound f, exprMetaFO_fvarBound a]
  | .lam ty body _ => by
    dsimp only [exprMetaFO, exprMetaMergeBinFO, fvarBoundDeep]
    rw [natMaxFO_eq, exprMetaFO_fvarBound ty, exprMetaFO_fvarBound body]
  | .forallE ty body _ => by
    dsimp only [exprMetaFO, exprMetaMergeBinFO, fvarBoundDeep]
    rw [natMaxFO_eq, exprMetaFO_fvarBound ty, exprMetaFO_fvarBound body]
  | .letE ty val body _ => by
    simp only [exprMetaFO, fvarBoundDeep, ite_natBle_eq_max, exprMetaFO_fvarBound ty,
      exprMetaFO_fvarBound val, exprMetaFO_fvarBound body]
  | .proj _ _ sub => exprMetaFO_fvarBound sub

@[simp] theorem fvarBoundFO_eq (e : Expr md) : fvarBoundFO e = fvarBoundDeep e :=
  exprMetaFO_fvarBound e

@[simp] theorem fvarBoundDeepFO_eq (e : Expr md) : fvarBoundDeepFO e = fvarBoundDeep e :=
  exprMetaFO_fvarBound e

@[simp] theorem hasFvarFO_eq (e : Expr md) : hasFvarFO e = e.hasFvar := by
  unfold hasFvarFO
  rw [fvarBoundFO_eq, natBeq_eq_beq, ← Expr.fvarRange_bne_zero]
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', bne_iff_ne, beq_iff_eq, beq_eq_false_iff_ne]
  exact not_congr (fvarBoundDeep_eq_zero_iff e)

/-! ## Hereditary `fvar` bound (`fvarBoundDeep`) and open-term depth clamping -/

/-- Every `fvar` index occurring anywhere in `e` (including hereditarily inside
`.fvar` type annotations) is strictly less than `k`. -/
@[expose] def FvarsLtDeep (k : Nat) : Expr md → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar idx ty => idx < k ∧ FvarsLtDeep k ty
  | .app f a => FvarsLtDeep k f ∧ FvarsLtDeep k a
  | .lam ty body _ | .forallE ty body _ => FvarsLtDeep k ty ∧ FvarsLtDeep k body
  | .letE ty val body _ => FvarsLtDeep k ty ∧ FvarsLtDeep k val ∧ FvarsLtDeep k body
  | .proj _ _ sub => FvarsLtDeep k sub

theorem fvarBoundDeepFO_eq_zero_of_fvarRange_zero {e : Expr md} (h : e.fvarRange = 0) :
    fvarBoundDeepFO e = 0 := by
  rw [fvarBoundDeepFO_eq, fvarBoundDeep_eq_zero_iff]; exact h

theorem fvarsLtDeep_of_fvarBoundDeep_le :
    ∀ {e : Expr md} {k : Nat}, fvarBoundDeep e ≤ k → FvarsLtDeep k e := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _; trivial
  | fvar idx ty ih =>
    intro k h
    simp only [fvarBoundDeep, Nat.max_le] at h
    exact ⟨by omega, ih h.2⟩
  | app f a ihf iha =>
    intro k h
    simp only [fvarBoundDeep, Nat.max_le] at h
    exact ⟨ihf h.1, iha h.2⟩
  | lam ty body _ iht ihb =>
    intro k h
    simp only [fvarBoundDeep, Nat.max_le] at h
    exact ⟨iht h.1, ihb h.2⟩
  | forallE ty body _ iht ihb =>
    intro k h
    simp only [fvarBoundDeep, Nat.max_le] at h
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty val body _ iht ihv ihb =>
    intro k h
    simp only [fvarBoundDeep, Nat.max_le] at h
    exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | proj _ _ sub ih =>
    intro k h
    exact ih h

theorem fvarsLtDeep_of_fvarBoundDeepFO_le {e : Expr md} {k : Nat}
    (h : fvarBoundDeepFO e ≤ k) : FvarsLtDeep k e :=
  fvarsLtDeep_of_fvarBoundDeep_le (fvarBoundDeepFO_eq e ▸ h)

theorem fvarsLtDeep_of_fvarRange_zero {e : Expr md} (h : e.fvarRange = 0) :
    FvarsLtDeep 0 e :=
  fvarsLtDeep_of_fvarBoundDeep_le (Nat.le_of_eq ((fvarBoundDeep_eq_zero_iff e).mpr h))

theorem clampDepthWithFO_fvarRange (d : Nat) (e : Expr md) :
    clampDepthWithFO d (fvarBoundDeep e) e = clampDepthFO d e := by
  unfold clampDepthWithFO clampDepthFO
  simp only [fvarBoundFO_eq]

theorem clampDepthFO_lt {depth : Nat} {e : Expr md}
    (h : Nat.blt (clampDepthFO depth e) depth = true) :
    clampDepthFO depth e < depth ∧ FvarsLtDeep (clampDepthFO depth e) e := by
  have hlt : clampDepthFO depth e < depth := Nat.le_of_ble_eq_true h
  refine ⟨hlt, ?_⟩
  unfold clampDepthFO at hlt ⊢
  by_cases hd : Nat.beq depth 0 = true
  · rw [if_pos hd] at hlt
    have hd0 : depth = 0 := Nat.eq_of_beq_eq_true hd
    omega
  · rw [if_neg hd] at hlt ⊢
    dsimp only at hlt ⊢
    by_cases h0 : Nat.blt (fvarBoundFO e) depth = true
    · rw [if_pos h0]
      exact fvarsLtDeep_of_fvarBoundDeep_le (by rw [← fvarBoundFO_eq]; exact Nat.le_refl _)
    · rw [if_neg h0] at hlt; omega

theorem clampDepthPairFO_lt {depth : Nat} {a b : Expr md}
    (h : Nat.blt (clampDepthPairFO depth a b) depth = true) :
    clampDepthPairFO depth a b < depth ∧
    FvarsLtDeep (clampDepthPairFO depth a b) a ∧
    FvarsLtDeep (clampDepthPairFO depth a b) b := by
  have hlt : clampDepthPairFO depth a b < depth := Nat.le_of_ble_eq_true h
  refine ⟨hlt, ?_⟩
  unfold clampDepthPairFO at hlt ⊢
  by_cases hd : Nat.beq depth 0 = true
  · rw [if_pos hd] at hlt
    have hd0 : depth = 0 := Nat.eq_of_beq_eq_true hd
    omega
  · rw [if_neg hd] at hlt ⊢
    dsimp only at hlt ⊢
    by_cases h0 : Nat.blt (natMaxFO (fvarBoundFO a) (fvarBoundFO b)) depth = true
    · rw [if_pos h0, natMaxFO_eq, fvarBoundFO_eq, fvarBoundFO_eq]
      exact ⟨fvarsLtDeep_of_fvarBoundDeep_le (Nat.le_max_left _ _),
        fvarsLtDeep_of_fvarBoundDeep_le (Nat.le_max_right _ _)⟩
    · rw [if_neg h0] at hlt; omega

theorem fvarsLtDeep_of_fvarBoundDeepLeFO {k : Nat} {e : Expr md}
    (h : fvarBoundDeepLeFO k e = true) : FvarsLtDeep k e := by
  unfold fvarBoundDeepLeFO at h
  dsimp only at h
  by_cases h0 : Nat.beq (fvarBoundFO e) 0 = true
  · have hd0 : fvarBoundDeep e = 0 := by rw [← fvarBoundFO_eq]; exact Nat.eq_of_beq_eq_true h0
    exact fvarsLtDeep_of_fvarBoundDeep_le (by rw [hd0]; exact Nat.zero_le k)
  · rw [if_neg h0] at h
    rw [fvarBoundFO_eq] at h
    exact fvarsLtDeep_of_fvarBoundDeep_le (Nat.le_of_ble_eq_true h)

theorem allBVarClosedFO_iff :
    ∀ (vs : List (Expr md)), allBVarClosedFO vs = true ↔ ∀ v ∈ vs, v.bvarBound = 0
  | [] => by simp [allBVarClosedFO]
  | v :: vs => by
    simp only [allBVarClosedFO, Bool.and_eq_true, natBeq_eq_true, bvarBoundFO_eq,
      allBVarClosedFO_iff vs, List.mem_cons, forall_eq_or_imp]

theorem allBVarClosedFO_append (xs ys : List (Expr md)) :
    allBVarClosedFO (xs ++ ys) = (allBVarClosedFO xs && allBVarClosedFO ys) := by
  induction xs with
  | nil => simp [allBVarClosedFO]
  | cons x xs ih => simp [allBVarClosedFO, ih, Bool.and_assoc]

theorem allBVarClosedFO_reverse (xs : List (Expr md)) :
    allBVarClosedFO xs.reverse = allBVarClosedFO xs := by
  rw [Bool.eq_iff_iff, allBVarClosedFO_iff, allBVarClosedFO_iff]
  simp only [List.mem_reverse]

@[simp] theorem levelHasParamFO_eq : ∀ (u : Level), levelHasParamFO u = u.hasParam
  | .zero => rfl
  | .succ u => levelHasParamFO_eq u
  | .max u v => by simp only [levelHasParamFO, Level.hasParam, levelHasParamFO_eq u, levelHasParamFO_eq v]
  | .imax u v => by simp only [levelHasParamFO, Level.hasParam, levelHasParamFO_eq u, levelHasParamFO_eq v]
  | .param _ => rfl

@[simp] theorem levelListHasParamFO_eq :
    ∀ (us : List Level), levelListHasParamFO us = us.any Level.hasParam
  | [] => rfl
  | u :: us => by
    simp only [levelListHasParamFO, List.any_cons, levelHasParamFO_eq, levelListHasParamFO_eq us]

theorem levelMaxParamFO_eq_zero_iff :
    ∀ (u : Level), levelMaxParamFO u = 0 ↔ u.hasParam = false
  | .zero => by simp [levelMaxParamFO, Level.hasParam]
  | .succ u => levelMaxParamFO_eq_zero_iff u
  | .max u v => by
    simp only [levelMaxParamFO, Level.hasParam, natMaxFO_eq, Nat.max_eq_zero_iff,
      Bool.or_eq_false_iff, levelMaxParamFO_eq_zero_iff u, levelMaxParamFO_eq_zero_iff v]
  | .imax u v => by
    simp only [levelMaxParamFO, Level.hasParam, natMaxFO_eq, Nat.max_eq_zero_iff,
      Bool.or_eq_false_iff, levelMaxParamFO_eq_zero_iff u, levelMaxParamFO_eq_zero_iff v]
  | .param p => by simp [levelMaxParamFO, Level.hasParam]

theorem levelListMaxParamFO_eq_zero_iff :
    ∀ (us : List Level), levelListMaxParamFO us = 0 ↔ us.any Level.hasParam = false
  | [] => by simp [levelListMaxParamFO]
  | u :: us => by
    simp only [levelListMaxParamFO, List.any_cons, natMaxFO_eq, Nat.max_eq_zero_iff,
      Bool.or_eq_false_iff, levelMaxParamFO_eq_zero_iff u, levelListMaxParamFO_eq_zero_iff us]

private theorem natListMaxSuccFO_le_iff (n : Nat) :
    ∀ (ps : List LevelParam), natListMaxSuccFO ps ≤ n ↔ ∀ p ∈ ps, p < n
  | [] => by simp [natListMaxSuccFO]
  | p :: ps => by
    simp only [natListMaxSuccFO, natMaxFO_eq, Nat.max_le, List.mem_cons, forall_eq_or_imp,
      natListMaxSuccFO_le_iff n ps, Nat.succ_le_iff]

theorem pwMaxParamFO_eq_zero_iff (pw : PropWhen) :
    pwMaxParamFO pw = 0 ↔ pw.hasParams = false := by
  cases pw with
  | never =>
    simp [pwMaxParamFO, PropWhen.toList?_never, PropWhen.hasParams_never]
  | ifAllZero ps =>
    simp only [pwMaxParamFO, PropWhen.toList?_ifAllZero, PropWhen.hasParams_ifAllZero]
    cases hcs : PropWhen.canon ps with
    | nil =>
      have hps : ps = [] := by
        cases ps with
        | nil => rfl
        | cons x xs =>
          have hmem : x ∈ PropWhen.canon (x :: xs) := PropWhen.mem_canon.mpr List.mem_cons_self
          rw [hcs] at hmem; exact nomatch hmem
      subst hps; simp
    | cons p rest =>
      have hne : ps ≠ [] := by
        intro hnil; subst hnil
        have hmem : p ∈ PropWhen.canon [] := by rw [hcs]; exact List.mem_cons_self
        have := PropWhen.mem_canon.mp hmem
        exact nomatch this
      have hneB : (!ps.isEmpty) = true := by
        cases ps with
        | nil => exact absurd rfl hne
        | cons _ _ => rfl
      rw [hneB]
      cases rest with
      | nil => simp
      | cons _ _ => simp [natMaxFO_eq]

theorem levelMaxParamFO_le_iff {params : List LevelParam} {n : Nat}
    (hr : ∀ p, p ∈ params ↔ p < n) :
    ∀ (u : Level), levelMaxParamFO u ≤ n ↔ u.allParamsDefined params = true
  | .zero => by simp [levelMaxParamFO, Level.allParamsDefined]
  | .succ u => levelMaxParamFO_le_iff hr u
  | .max u v => by
    simp only [levelMaxParamFO, Level.allParamsDefined, natMaxFO_eq, Nat.max_le, Bool.and_eq_true,
      levelMaxParamFO_le_iff hr u, levelMaxParamFO_le_iff hr v]
  | .imax u v => by
    simp only [levelMaxParamFO, Level.allParamsDefined, natMaxFO_eq, Nat.max_le, Bool.and_eq_true,
      levelMaxParamFO_le_iff hr u, levelMaxParamFO_le_iff hr v]
  | .param p => by
    simp only [levelMaxParamFO, Level.allParamsDefined, List.contains_eq_mem, decide_eq_true_eq,
      hr p, Nat.succ_le_iff]

theorem levelListMaxParamFO_le_iff {params : List LevelParam} {n : Nat}
    (hr : ∀ p, p ∈ params ↔ p < n) :
    ∀ (us : List Level), levelListMaxParamFO us ≤ n ↔ us.all (Level.allParamsDefined params) = true
  | [] => by simp [levelListMaxParamFO]
  | u :: us => by
    simp only [levelListMaxParamFO, List.all_cons, natMaxFO_eq, Nat.max_le, Bool.and_eq_true,
      levelMaxParamFO_le_iff hr u, levelListMaxParamFO_le_iff hr us]

theorem pwMaxParamFO_le_iff {params : List LevelParam} {n : Nat}
    (hr : ∀ p, p ∈ params ↔ p < n) (pw : PropWhen) :
    pwMaxParamFO pw ≤ n ↔ pw.paramsDefined params = true := by
  cases pw with
  | never =>
    simp [pwMaxParamFO, PropWhen.toList?_never, PropWhen.paramsDefined_never]
  | ifAllZero ps =>
    have hcanon : pwMaxParamFO (.ifAllZero ps) = natListMaxSuccFO (PropWhen.canon ps) := by
      simp only [pwMaxParamFO, PropWhen.toList?_ifAllZero]
      cases hcs : PropWhen.canon ps with
      | nil => rfl
      | cons p rest =>
        cases rest with
        | nil => simp [natListMaxSuccFO, natMaxFO_eq]
        | cons _ _ => rfl
    rw [hcanon, natListMaxSuccFO_le_iff, PropWhen.paramsDefined_ifAllZero, List.all_eq_true]
    constructor
    · intro h p hp
      simp only [List.contains_eq_mem, decide_eq_true_eq, hr]
      exact h p (PropWhen.mem_canon.mpr hp)
    · intro h p hp
      have hp' := PropWhen.mem_canon.mp hp
      have hc := h p hp'
      simp only [List.contains_eq_mem, decide_eq_true_eq, hr] at hc
      exact hc

theorem exprMaxLevelParamFO_eq_zero_iff :
    ∀ (e : Expr md), exprMaxLevelParamFO e = 0 ↔ e.hasLevelParam = false
  | .bvar _ => by simp [exprMaxLevelParamFO, Expr.hasLevelParam]
  | .lit _ => by simp [exprMaxLevelParamFO, Expr.hasLevelParam]
  | .sort u => levelMaxParamFO_eq_zero_iff u
  | .const _ us => by
    cases us with
    | nil => simp [exprMaxLevelParamFO, Expr.hasLevelParam]
    | cons u rest =>
      cases rest with
      | nil =>
        simp only [exprMaxLevelParamFO, Expr.hasLevelParam, List.any_cons, List.any_nil,
          Bool.or_false, levelMaxParamFO_eq_zero_iff u]
      | cons v vs =>
        simp only [exprMaxLevelParamFO, Expr.hasLevelParam, List.any_cons, natMaxFO_eq,
          Nat.max_eq_zero_iff, Bool.or_eq_false_iff, levelMaxParamFO_eq_zero_iff u,
          levelListMaxParamFO_eq_zero_iff (v :: vs)]
  | .fvar _ ty => exprMaxLevelParamFO_eq_zero_iff ty
  | .app f a => by
    simp only [exprMaxLevelParamFO, Expr.hasLevelParam, natMaxFO_eq, Nat.max_eq_zero_iff,
      Bool.or_eq_false_iff, exprMaxLevelParamFO_eq_zero_iff f, exprMaxLevelParamFO_eq_zero_iff a]
  | .lam ty body m => by
    dsimp only [exprMaxLevelParamFO, Expr.hasLevelParam]
    by_cases hp : m.pw.hasParams = true
    · rw [if_pos hp]
      have hpw : pwMaxParamFO m.pw ≠ 0 := fun hz => by
        have := (pwMaxParamFO_eq_zero_iff m.pw).mp hz; rw [hp] at this; exact nomatch this
      simp only [natMaxFO_eq, Nat.max_eq_zero_iff, hp, Bool.or_true, Bool.true_eq_false, iff_false]
      intro h; exact hpw h.1
    · rw [if_neg hp]
      have hpf : m.pw.hasParams = false := by
        cases h1 : m.pw.hasParams with
        | false => rfl
        | true => exact absurd h1 hp
      simp only [natMaxFO_eq, Nat.max_eq_zero_iff, hpf, Bool.or_false, Bool.or_eq_false_iff,
        exprMaxLevelParamFO_eq_zero_iff ty, exprMaxLevelParamFO_eq_zero_iff body]
  | .forallE ty body m => by
    dsimp only [exprMaxLevelParamFO, Expr.hasLevelParam]
    by_cases hp : m.pw.hasParams = true
    · rw [if_pos hp]
      have hpw : pwMaxParamFO m.pw ≠ 0 := fun hz => by
        have := (pwMaxParamFO_eq_zero_iff m.pw).mp hz; rw [hp] at this; exact nomatch this
      simp only [natMaxFO_eq, Nat.max_eq_zero_iff, hp, Bool.or_true, Bool.true_eq_false, iff_false]
      intro h; exact hpw h.1
    · rw [if_neg hp]
      have hpf : m.pw.hasParams = false := by
        cases h1 : m.pw.hasParams with
        | false => rfl
        | true => exact absurd h1 hp
      simp only [natMaxFO_eq, Nat.max_eq_zero_iff, hpf, Bool.or_false, Bool.or_eq_false_iff,
        exprMaxLevelParamFO_eq_zero_iff ty, exprMaxLevelParamFO_eq_zero_iff body]
  | .letE ty val body _ => by
    simp only [exprMaxLevelParamFO, Expr.hasLevelParam, natMaxFO_eq, Nat.max_eq_zero_iff,
      Bool.or_eq_false_iff, exprMaxLevelParamFO_eq_zero_iff ty,
      exprMaxLevelParamFO_eq_zero_iff val, exprMaxLevelParamFO_eq_zero_iff body]
  | .proj _ _ sub => exprMaxLevelParamFO_eq_zero_iff sub

theorem exprMaxLevelParamFO_le_iff {params : List LevelParam} {n : Nat}
    (hr : ∀ p, p ∈ params ↔ p < n) :
    ∀ (e : Expr md), exprMaxLevelParamFO e ≤ n ↔ e.allLevelParamsDefined params = true
  | .bvar _ => by simp [exprMaxLevelParamFO, Expr.allLevelParamsDefined]
  | .lit _ => by simp [exprMaxLevelParamFO, Expr.allLevelParamsDefined]
  | .sort u => levelMaxParamFO_le_iff hr u
  | .const _ us => by
    cases us with
    | nil => simp [exprMaxLevelParamFO, Expr.allLevelParamsDefined]
    | cons u rest =>
      cases rest with
      | nil =>
        simp only [exprMaxLevelParamFO, Expr.allLevelParamsDefined, List.all_cons, List.all_nil,
          Bool.and_true, levelMaxParamFO_le_iff hr u]
      | cons v vs =>
        simp only [exprMaxLevelParamFO, Expr.allLevelParamsDefined, List.all_cons, natMaxFO_eq,
          Nat.max_le, Bool.and_eq_true, levelMaxParamFO_le_iff hr u,
          levelListMaxParamFO_le_iff hr (v :: vs)]
  | .fvar _ ty => exprMaxLevelParamFO_le_iff hr ty
  | .app f a => by
    simp only [exprMaxLevelParamFO, Expr.allLevelParamsDefined, natMaxFO_eq, Nat.max_le,
      Bool.and_eq_true, exprMaxLevelParamFO_le_iff hr f, exprMaxLevelParamFO_le_iff hr a]
  | .lam ty body m => by
    dsimp only [exprMaxLevelParamFO, Expr.allLevelParamsDefined]
    by_cases hp : m.pw.hasParams = true
    · rw [if_pos hp]
      simp only [natMaxFO_eq, Nat.max_le, Bool.and_eq_true, pwMaxParamFO_le_iff hr m.pw,
        exprMaxLevelParamFO_le_iff hr ty, exprMaxLevelParamFO_le_iff hr body]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩⟩
    · rw [if_neg hp]
      have hpf : m.pw.hasParams = false := by
        cases h1 : m.pw.hasParams with
        | false => rfl
        | true => exact absurd h1 hp
      simp only [natMaxFO_eq, Nat.max_le, Bool.and_eq_true,
        PropWhen.paramsDefined_of_not_hasParams hpf, Bool.and_true,
        exprMaxLevelParamFO_le_iff hr ty, exprMaxLevelParamFO_le_iff hr body]
  | .forallE ty body m => by
    dsimp only [exprMaxLevelParamFO, Expr.allLevelParamsDefined]
    by_cases hp : m.pw.hasParams = true
    · rw [if_pos hp]
      simp only [natMaxFO_eq, Nat.max_le, Bool.and_eq_true, pwMaxParamFO_le_iff hr m.pw,
        exprMaxLevelParamFO_le_iff hr ty, exprMaxLevelParamFO_le_iff hr body]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩⟩
    · rw [if_neg hp]
      have hpf : m.pw.hasParams = false := by
        cases h1 : m.pw.hasParams with
        | false => rfl
        | true => exact absurd h1 hp
      simp only [natMaxFO_eq, Nat.max_le, Bool.and_eq_true,
        PropWhen.paramsDefined_of_not_hasParams hpf, Bool.and_true,
        exprMaxLevelParamFO_le_iff hr ty, exprMaxLevelParamFO_le_iff hr body]
  | .letE ty val body _ => by
    simp only [exprMaxLevelParamFO, Expr.allLevelParamsDefined, natMaxFO_eq, Nat.max_le,
      Bool.and_eq_true, exprMaxLevelParamFO_le_iff hr ty,
      exprMaxLevelParamFO_le_iff hr val, exprMaxLevelParamFO_le_iff hr body]
  | .proj _ _ sub => exprMaxLevelParamFO_le_iff hr sub

@[simp] theorem exprHasLevelParamFO_eq (e : Expr md) :
    exprHasLevelParamFO e = e.hasLevelParam := by
  unfold exprHasLevelParamFO
  rw [Bool.eq_iff_iff, Bool.not_eq_true', natBeq_eq_beq, beq_eq_false_iff_ne]
  have h := exprMaxLevelParamFO_eq_zero_iff e
  cases hl : e.hasLevelParam with
  | false => simp [h.mpr hl]
  | true =>
    simp only [iff_true]
    intro hz
    have := h.mp hz; rw [hl] at this; exact nomatch this

/-! ## Level-param nil short-circuit helper -/

private theorem levelSubst_nil (us : List Level) :
    ∀ (u : Level), Level.subst [] us u = u
  | .zero => rfl
  | .succ u => congrArg Level.succ (levelSubst_nil us u)
  | .max u v => by simp only [Level.subst, levelSubst_nil us u, levelSubst_nil us v]
  | .imax u v => by simp only [Level.subst, levelSubst_nil us u, levelSubst_nil us v]
  | .param _ => rfl

private theorem substPW_nil (us : List Level) (pw : PropWhen) :
    Level.substPW [] us pw = pw := by
  cases pw with
  | never => simp [Level.substPW]
  | ifAllZero ps =>
    simp only [Level.substPW, PropWhen.bindZ_ifAllZero]
    apply PropWhen.eq_of_holds
    intro φ
    rw [PropWhen.holds_bindZ_go, PropWhen.holds_ifAllZero]
    have h1 : ∀ p : LevelParam,
        (Level.zeronessOf (Level.subst.go [] us p)).holds φ = (φ p == 0) := by
      intro p
      simp [Level.subst.go, Level.zeronessOf, PropWhen.holds_ifAllZero]
    simp only [h1]

/-- Instantiating an empty level-parameter list is the identity on any expression. -/
theorem exprInstLevelParams_nil (us : List Level) :
    ∀ (e : Expr md), e.instantiateLevelParams [] us = e
  | .bvar _ => rfl
  | .fvar idx ty => congrArg (Expr.fvar idx) (exprInstLevelParams_nil us ty)
  | .sort u => congrArg Expr.sort (levelSubst_nil us u)
  | .const n vs => by
    simp only [Expr.instantiateLevelParams]
    congr 1
    induction vs with
    | nil => rfl
    | cons v rest ih => simp only [List.map_cons, levelSubst_nil us v, ih]
  | .app f a => by
    simp only [Expr.instantiateLevelParams, exprInstLevelParams_nil us f,
      exprInstLevelParams_nil us a]
  | .lam ty body m => by
    simp only [Expr.instantiateLevelParams, exprInstLevelParams_nil us ty,
      exprInstLevelParams_nil us body, substPW_nil us m.pw]
  | .forallE ty body m => by
    simp only [Expr.instantiateLevelParams, exprInstLevelParams_nil us ty,
      exprInstLevelParams_nil us body, substPW_nil us m.pw]
  | .letE ty val body lmeta => by
    simp only [Expr.instantiateLevelParams, exprInstLevelParams_nil us ty,
      exprInstLevelParams_nil us val, exprInstLevelParams_nil us body]
  | .lit _ => rfl
  | .proj s i sub => congrArg (Expr.proj s i) (exprInstLevelParams_nil us sub)

/-! ## Guarded substitution, lifting, and abstraction equivalences -/

private theorem gt_of_not_natBle {a b : Nat} (h : ¬(Nat.ble a b = true)) : b < a := by
  rcases Nat.lt_or_ge b a with hlt | hle
  · exact hlt
  · exact absurd (Nat.ble_eq_true_of_le hle) h

@[simp] theorem instantiate1GoFO_eq (v : Expr md) :
    ∀ (e : Expr md) (d : Nat), instantiate1GoFO v d e = e.instantiate1 v d := by
  intro e
  induction e with
  | bvar i =>
    intro d
    unfold instantiate1GoFO
    by_cases hle : Nat.ble (bvarBoundFO (.bvar i : Expr md)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1_of_bvarBound_le (.bvar i : Expr md) v d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only [Expr.instantiate1, mkBvarCold]
      have hlt := gt_of_not_natBle hle
      rw [bvarBoundFO_eq] at hlt
      simp only [Expr.bvarBound] at hlt
      by_cases heq : Nat.beq i d = true
      · rw [if_pos heq, if_pos (Nat.eq_of_beq_eq_true heq)]
      · have hne : i ≠ d := fun h => heq (by subst h; exact Nat.beq_refl _)
        rw [if_neg heq, if_neg hne, if_pos (by omega)]
  | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro d; unfold instantiate1GoFO; split <;> rfl
  | app f a ihf iha =>
    intro d
    unfold instantiate1GoFO
    by_cases hle : Nat.ble (bvarBoundFO (.app f a)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1_of_bvarBound_le (.app f a) v d (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.instantiate1, ihf d, iha d]
  | lam ty body m iht ihb =>
    intro d
    unfold instantiate1GoFO
    by_cases hle : Nat.ble (bvarBoundFO (.lam ty body m)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1_of_bvarBound_le (.lam ty body m) v d (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.instantiate1, iht d, ihb (d + 1)]
  | forallE ty body m iht ihb =>
    intro d
    unfold instantiate1GoFO
    by_cases hle : Nat.ble (bvarBoundFO (.forallE ty body m)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1_of_bvarBound_le (.forallE ty body m) v d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.instantiate1, iht d, ihb (d + 1)]
  | letE ty val body lmeta iht ihv ihb =>
    intro d
    unfold instantiate1GoFO
    by_cases hle : Nat.ble (bvarBoundFO (.letE ty val body lmeta)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1_of_bvarBound_le (.letE ty val body lmeta) v d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.instantiate1, iht d, ihv d, ihb (d + 1)]
  | proj s i sub ihs =>
    intro d
    unfold instantiate1GoFO
    by_cases hle : Nat.ble (bvarBoundFO (.proj s i sub)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1_of_bvarBound_le (.proj s i sub) v d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.instantiate1, ihs d]

@[simp] theorem instantiate1Go0FO_eq (v : Expr md) :
    ∀ (e : Expr md), instantiate1Go0FO v e = e.instantiate1 v 0 := by
  intro e
  induction e with
  | bvar i =>
    unfold instantiate1Go0FO
    by_cases hz : Nat.beq (bvarBoundFO (.bvar i : Expr md)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiate1_of_bvarBound_le (.bvar i : Expr md) v 0
        (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only [Expr.instantiate1, mkBvarCold]
      by_cases heq : Nat.beq i 0 = true
      · rw [if_pos heq, if_pos (Nat.eq_of_beq_eq_true heq)]
      · have hne : i ≠ 0 := fun h => heq (by subst h; exact Nat.beq_refl _)
        rw [if_neg heq, if_neg hne, if_pos (by omega)]
  | fvar _ _ | sort _ | const _ _ | lit _ =>
    unfold instantiate1Go0FO; split <;> rfl
  | app f a ihf iha =>
    unfold instantiate1Go0FO
    by_cases hz : Nat.beq (bvarBoundFO (.app f a)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiate1_of_bvarBound_le (.app f a) v 0
        (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only; simp only [Expr.instantiate1, ihf, iha]
  | lam ty body m iht _ =>
    unfold instantiate1Go0FO
    by_cases hz : Nat.beq (bvarBoundFO (.lam ty body m)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiate1_of_bvarBound_le (.lam ty body m) v 0
        (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only
      simp only [Expr.instantiate1, Nat.zero_add, iht, instantiate1GoFO_eq]
  | forallE ty body m iht _ =>
    unfold instantiate1Go0FO
    by_cases hz : Nat.beq (bvarBoundFO (.forallE ty body m)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiate1_of_bvarBound_le (.forallE ty body m) v 0
        (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only
      simp only [Expr.instantiate1, Nat.zero_add, iht, instantiate1GoFO_eq]
  | letE ty val body lmeta iht ihv _ =>
    unfold instantiate1Go0FO
    by_cases hz : Nat.beq (bvarBoundFO (.letE ty val body lmeta)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiate1_of_bvarBound_le (.letE ty val body lmeta) v 0
        (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only
      simp only [Expr.instantiate1, Nat.zero_add, iht, ihv, instantiate1GoFO_eq]
  | proj s i sub ihs =>
    unfold instantiate1Go0FO
    by_cases hz : Nat.beq (bvarBoundFO (.proj s i sub)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiate1_of_bvarBound_le (.proj s i sub) v 0
        (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only; simp only [Expr.instantiate1, ihs]

@[simp] theorem instantiate1FO_eq (e v : Expr md) (d : Nat) :
    instantiate1FO e v d = e.instantiate1 v d := by
  unfold instantiate1FO
  cases d with
  | zero =>
    by_cases hz : Nat.beq (bvarBoundFO e) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiate1_of_bvarBound_le e v 0 (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]
      exact instantiate1Go0FO_eq v e
  | succ d' =>
    by_cases hle : Nat.ble (bvarBoundFO e) (d' + 1) = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1_of_bvarBound_le e v (d' + 1) (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]
      exact instantiate1GoFO_eq v e (d' + 1)

theorem listNthExpr?_eq_getElem? :
    ∀ (vs : List (Expr md)) (i : Nat), listNthExpr? vs i = vs[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => listNthExpr?_eq_getElem? xs k

theorem listNthOpt_eq :
    ∀ (vs : List (Expr md)) (k : Nat),
      listNthOpt vs k =
        match vs[k]? with
        | some r => .hit r
        | none => .miss (k - vs.length)
  | [], _ => by simp [listNthOpt]
  | _ :: _, 0 => by simp [listNthOpt]
  | _ :: [], k1 + 1 => by
    simp only [listNthOpt, List.getElem?_cons_succ, List.getElem?_nil,
      List.length_cons, List.length_nil]
    congr 1
  | _ :: _ :: _, 1 => by simp [listNthOpt]
  | _ :: _ :: xs1, k2 + 2 => by
    simp only [listNthOpt, List.getElem?_cons_succ, List.length_cons]
    have hsub : k2 + 2 - (xs1.length + 1 + 1) = k2 - xs1.length := by omega
    rw [hsub]
    exact listNthOpt_eq xs1 k2

theorem listNthOrBvar0_eq (vs : List (Expr md)) (k : Nat) :
    listNthOrBvar0 vs k =
      match vs[k]? with
      | some r => r
      | none => .bvar (k - vs.length) := by
  unfold listNthOrBvar0
  rw [listNthOpt_eq]
  cases vs[k]? <;> rfl

theorem listNthOrBvar_eq (d : Nat) (vs : List (Expr md)) (k : Nat) :
    listNthOrBvar d vs k =
      match vs[k]? with
      | some r => r
      | none => .bvar (d + (k - vs.length)) := by
  unfold listNthOrBvar
  rw [listNthOpt_eq]
  cases vs[k]? <;> rfl

theorem instantiateListClosedGoFO_eq {vs : List (Expr md)}
    (hvs : ∀ v ∈ vs, v.bvarBound = 0) :
    ∀ (e : Expr md) (d : Nat),
      instantiateListClosedGoFO vs d e = e.instantiateList vs d := by
  intro e
  induction e with
  | bvar i =>
    intro d
    unfold instantiateListClosedGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.bvar i : Expr md)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le (.bvar i : Expr md) vs d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only
      have hlt := gt_of_not_natBle hle
      rw [bvarBoundFO_eq] at hlt
      simp only [Expr.bvarBound] at hlt
      rw [listNthOpt_eq, Expr.instantiateList, if_neg (by omega)]
      by_cases hlen : i - d < vs.length
      · rw [dif_pos hlen, List.getElem?_eq_getElem hlen]
        have hmem : vs[i - d] ∈ vs := List.getElem_mem hlen
        have hbb : vs[i - d].bvarBound ≤ d := by rw [hvs _ hmem]; omega
        exact (Expr.instantiateList_of_bvarBound_le vs[i - d] (vs.take (i - d)) d hbb).symm
      · rw [dif_neg hlen, List.getElem?_eq_none (by omega)]
        dsimp only [mkBvarAddCold]
        congr 1; omega
  | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro d; unfold instantiateListClosedGoFO; split <;> (rw [Expr.instantiateList])
  | app f a ihf iha =>
    intro d
    unfold instantiateListClosedGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.app f a)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le (.app f a) vs d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; rw [Expr.instantiateList, ihf d, iha d]
  | lam ty body m iht ihb =>
    intro d
    unfold instantiateListClosedGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.lam ty body m)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le (.lam ty body m) vs d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; rw [Expr.instantiateList, iht d, ihb (d + 1)]
  | forallE ty body m iht ihb =>
    intro d
    unfold instantiateListClosedGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.forallE ty body m)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le (.forallE ty body m) vs d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; rw [Expr.instantiateList, iht d, ihb (d + 1)]
  | letE ty val body lmeta iht ihv ihb =>
    intro d
    unfold instantiateListClosedGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.letE ty val body lmeta)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le (.letE ty val body lmeta) vs d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; rw [Expr.instantiateList, iht d, ihv d, ihb (d + 1)]
  | proj s i sub ihs =>
    intro d
    unfold instantiateListClosedGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.proj s i sub)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le (.proj s i sub) vs d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; rw [Expr.instantiateList, ihs d]

theorem instantiateListClosedGo0FO_eq {vs : List (Expr md)}
    (hvs : ∀ v ∈ vs, v.bvarBound = 0) :
    ∀ (e : Expr md),
      instantiateListClosedGo0FO vs e = e.instantiateList vs 0 := by
  intro e
  induction e with
  | bvar i =>
    unfold instantiateListClosedGo0FO
    by_cases hz : Nat.beq (bvarBoundFO (.bvar i : Expr md)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiateList_of_bvarBound_le (.bvar i : Expr md) vs 0
        (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only
      rw [listNthOpt_eq, Expr.instantiateList, if_neg (Nat.not_lt_zero i)]
      simp only [Nat.sub_zero]
      by_cases hlen : i < vs.length
      · rw [dif_pos hlen, List.getElem?_eq_getElem hlen]
        have hmem : vs[i] ∈ vs := List.getElem_mem hlen
        have hbb : vs[i].bvarBound ≤ 0 := by rw [hvs _ hmem]; omega
        exact (Expr.instantiateList_of_bvarBound_le vs[i] (vs.take i) 0 hbb).symm
      · rw [dif_neg hlen, List.getElem?_eq_none (by omega)]
        rfl
  | fvar _ _ | sort _ | const _ _ | lit _ =>
    unfold instantiateListClosedGo0FO; split <;> (rw [Expr.instantiateList])
  | app f a ihf iha =>
    unfold instantiateListClosedGo0FO
    by_cases hz : Nat.beq (bvarBoundFO (.app f a)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiateList_of_bvarBound_le (.app f a) vs 0
        (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only; rw [Expr.instantiateList, ihf, iha]
  | lam ty body m iht _ =>
    unfold instantiateListClosedGo0FO
    by_cases hz : Nat.beq (bvarBoundFO (.lam ty body m)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiateList_of_bvarBound_le (.lam ty body m) vs 0
        (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only
      rw [Expr.instantiateList, Nat.zero_add, iht, instantiateListClosedGoFO_eq hvs]
  | forallE ty body m iht _ =>
    unfold instantiateListClosedGo0FO
    by_cases hz : Nat.beq (bvarBoundFO (.forallE ty body m)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiateList_of_bvarBound_le (.forallE ty body m) vs 0
        (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only
      rw [Expr.instantiateList, Nat.zero_add, iht, instantiateListClosedGoFO_eq hvs]
  | letE ty val body lmeta iht ihv _ =>
    unfold instantiateListClosedGo0FO
    by_cases hz : Nat.beq (bvarBoundFO (.letE ty val body lmeta)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiateList_of_bvarBound_le (.letE ty val body lmeta) vs 0
        (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only
      rw [Expr.instantiateList, Nat.zero_add, iht, ihv, instantiateListClosedGoFO_eq hvs]
  | proj s i sub ihs =>
    unfold instantiateListClosedGo0FO
    by_cases hz : Nat.beq (bvarBoundFO (.proj s i sub)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiateList_of_bvarBound_le (.proj s i sub) vs 0
        (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only; rw [Expr.instantiateList, ihs]

/-! ## Okasaki skew-binary random-access list (`SkewRAL` / `SubstRAL`) proofs -/

private theorem nat_ge_of_blt_false' {a b : Nat} (h : ¬ Nat.blt a b = true) : b ≤ a := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact absurd (Nat.ble_eq_true_of_le (Nat.succ_le_of_lt hlt)) h
  | inr hge => exact hge

private theorem nat_lt_of_blt_true' {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem nat_pow2_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  cases Nat.lt_trichotomy a b with
  | inl hlt =>
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    omega
  | inr hr =>
    cases hr with
    | inl heq => exact heq
    | inr hgt =>
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt
      omega

private theorem list_drop_append_of_le {α : Type u} (l₁ l₂ : List α) {k : Nat}
    (hle : l₁.length ≤ k) : (l₁ ++ l₂).drop k = l₂.drop (k - l₁.length) := by
  rw [List.drop_append]
  have h1 : l₁.drop k = [] := List.drop_eq_nil_of_le hle
  simp [h1]

private theorem list_set_append_left' {α : Type u} (l₁ l₂ : List α) {i : Nat} (v : α)
    (hi : i < l₁.length) : (l₁ ++ l₂).set i v = l₁.set i v ++ l₂ := by
  induction l₁ generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.cons_append, List.set_cons_succ, List.length_cons] at hi ⊢
      rw [ih (Nat.lt_of_succ_lt_succ hi)]

private theorem list_set_append_right' {α : Type u} (l₁ l₂ : List α) {i : Nat} (v : α)
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).set i v = l₁ ++ l₂.set (i - l₁.length) v := by
  induction l₁ generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ k =>
      simp only [List.cons_append, List.set_cons_succ, List.length_cons] at hi ⊢
      have hk : xs.length ≤ k := Nat.le_of_succ_le_succ hi
      rw [ih hk]
      have hsub : k + 1 - (xs.length + 1) = k - xs.length := by omega
      rw [hsub]

/-- Well-formedness of a complete binary tree of weight `w = 2^(h+1) - 1`. -/
def SkewTree.Wf : Nat → SkewTree α → Prop
  | w, .leaf _ => w = 1
  | w, .node _ l r => ∃ m, w = 2 * m + 1 ∧ l.Wf m ∧ r.Wf m

theorem SkewTree.wf_toList_length : ∀ {w : Nat} {t : SkewTree α}, t.Wf w → t.toList.length = w
  | _, .leaf _, hw => by simp only [SkewTree.toList, List.length_singleton]; exact hw.symm
  | _, .node _ l r, ⟨m, hw, hl, hr⟩ => by
    simp only [SkewTree.toList, List.length_cons, List.length_append,
      SkewTree.wf_toList_length hl, SkewTree.wf_toList_length hr]
    omega

theorem SkewTree.wf_pow2 :
    ∀ {w : Nat} {t : SkewTree α}, t.Wf w → w = 2 ^ (t.height + 1) - 1 ∧ 0 < w
  | _, .leaf _, hw => by
    change _ = 1 at hw
    rw [hw]; exact ⟨rfl, Nat.zero_lt_one⟩
  | _, .node x l r, ⟨m, hw, hl, hr⟩ => by
    obtain ⟨hpl, _⟩ := SkewTree.wf_pow2 hl
    obtain ⟨hpr, _⟩ := SkewTree.wf_pow2 hr
    have hh : l.height = r.height := by
      have heq : 2 ^ (l.height + 1) - 1 = 2 ^ (r.height + 1) - 1 := hpl.symm.trans hpr
      have h1 : 1 ≤ 2 ^ (l.height + 1) := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ (r.height + 1) := Nat.one_le_pow _ _ (by decide)
      have heq2 : 2 ^ (l.height + 1) = 2 ^ (r.height + 1) := by omega
      have := nat_pow2_inj heq2
      omega
    have hmax : (SkewTree.node x l r).height = l.height + 1 := by
      simp [SkewTree.height, natMaxFO_eq, hh]; omega
    constructor
    · rw [hmax, hw, hpl]
      have h1 : 1 ≤ 2 ^ (l.height + 1) := Nat.one_le_pow _ _ (by decide)
      have hp : 2 ^ (l.height + 1 + 1) = 2 ^ (l.height + 1) * 2 := Nat.pow_succ 2 (l.height + 1)
      omega
    · omega

theorem SkewTree.lookup?_eq_getElem? :
    ∀ {w : Nat} {t : SkewTree α}, t.Wf w → ∀ (i : Nat), t.lookup? w i = t.toList[i]?
  | _, .leaf x, _, i => by
    cases i with
    | zero => simp [SkewTree.lookup?, SkewTree.toList]
    | succ k => simp [SkewTree.lookup?, SkewTree.toList]
  | _, .node x l r, ⟨m, hw, hl, hr⟩, i => by
    have hhalf : (2 * m + 1) / 2 = m := by omega
    have hllen : l.toList.length = m := SkewTree.wf_toList_length hl
    cases i with
    | zero => simp [SkewTree.lookup?, SkewTree.toList]
    | succ i' =>
      simp only [SkewTree.lookup?, hw, hhalf, SkewTree.toList, List.getElem?_cons_succ]
      by_cases hlt : Nat.blt i' m = true
      · rw [if_pos hlt]
        have hi : i' < m := nat_lt_of_blt_true' hlt
        rw [List.getElem?_append_left (by omega)]
        exact SkewTree.lookup?_eq_getElem? hl i'
      · rw [if_neg hlt]
        have hge : m ≤ i' := nat_ge_of_blt_false' hlt
        rw [List.getElem?_append_right (by omega), hllen]
        exact SkewTree.lookup?_eq_getElem? hr (i' - m)

theorem SkewTree.update?_spec :
    ∀ {w : Nat} {t : SkewTree α}, t.Wf w → ∀ (i : Nat) (v : α),
      match t.update? w i v with
      | some t' => t'.Wf w ∧ t'.toList = t.toList.set i v ∧ i < w
      | none => w ≤ i
  | _, .leaf x, hw, i, v => by
    subst hw
    cases i with
    | zero => simp [SkewTree.update?, SkewTree.Wf, SkewTree.toList]
    | succ k => simp [SkewTree.update?]
  | _, .node x l r, ⟨m, hw, hl, hr⟩, i, v => by
    have hhalf : (2 * m + 1) / 2 = m := by omega
    have hllen : l.toList.length = m := SkewTree.wf_toList_length hl
    cases i with
    | zero =>
      simp only [SkewTree.update?, SkewTree.toList, List.set_cons_zero]
      exact ⟨⟨m, hw, hl, hr⟩, trivial, by omega⟩
    | succ i' =>
      simp only [SkewTree.update?, hw, hhalf, SkewTree.toList]
      by_cases hlt : Nat.blt i' m = true
      · rw [if_pos hlt]
        have hi : i' < m := nat_lt_of_blt_true' hlt
        have ih := SkewTree.update?_spec hl i' v
        cases hu : l.update? m i' v with
        | none => rw [hu] at ih; omega
        | some l' =>
          rw [hu] at ih
          obtain ⟨hwl', htl', _⟩ := ih
          refine ⟨⟨m, rfl, hwl', hr⟩, ?_, by omega⟩
          simp only [SkewTree.toList, List.set_cons_succ,
            list_set_append_left' l.toList r.toList v (by omega : i' < l.toList.length), htl']
      · rw [if_neg hlt]
        have hge : m ≤ i' := nat_ge_of_blt_false' hlt
        have ih := SkewTree.update?_spec hr (i' - m) v
        cases hu : r.update? m (i' - m) v with
        | none => rw [hu] at ih; omega
        | some r' =>
          rw [hu] at ih
          obtain ⟨hwr', htr', hltR⟩ := ih
          refine ⟨⟨m, rfl, hl, hwr'⟩, ?_, by omega⟩
          simp only [SkewTree.toList, List.set_cons_succ,
            list_set_append_right' l.toList r.toList v (by omega : l.toList.length ≤ i'), hllen, htr']

/-- Strictly increasing digit weights strictly greater than `minW`. -/
def SkewRAL.StrictFrom : Nat → SkewRAL α → Prop
  | _, .nil => True
  | minW, .digit w t rest => minW < w ∧ t.Wf w ∧ rest.StrictFrom w

/-- Okasaki skew-binary RAL invariant: every digit is a complete tree of weight
`2^(h+1) - 1`, at most the front two weights are equal, and all remaining weights
strictly increase. -/
def SkewRAL.Wf : SkewRAL α → Prop
  | .nil => True
  | .digit w t .nil => t.Wf w
  | .digit w1 t1 (.digit w2 t2 rest) =>
    t1.Wf w1 ∧ t2.Wf w2 ∧ w1 ≤ w2 ∧ rest.StrictFrom w2

theorem SkewRAL.strictFrom_mono {m₁ m₂ : Nat} (hle : m₁ ≤ m₂) :
    ∀ {s : SkewRAL α}, s.StrictFrom m₂ → s.StrictFrom m₁
  | .nil, _ => trivial
  | .digit _ _ _, ⟨h1, ht, hr⟩ => ⟨Nat.lt_of_le_of_lt hle h1, ht, hr⟩

theorem SkewRAL.strictFrom_wf : ∀ {m : Nat} {s : SkewRAL α}, s.StrictFrom m → s.Wf
  | _, .nil, _ => trivial
  | _, .digit _ _ .nil, ⟨_, ht, _⟩ => ht
  | _, .digit _ _ (.digit _ _ _), ⟨_, ht1, hlt, ht2, hr⟩ => ⟨ht1, ht2, Nat.le_of_lt hlt, hr⟩

theorem SkewRAL.wf_empty : (SkewRAL.empty (α := α)).Wf := trivial

theorem SkewRAL.toList_empty : (SkewRAL.empty (α := α)).toList = [] := rfl

theorem SkewRAL.toList_cons (x : α) (s : SkewRAL α) : (s.cons x).toList = x :: s.toList := by
  cases s with
  | nil => simp [SkewRAL.cons, SkewRAL.toList, SkewTree.toList]
  | digit w1 t1 rest =>
    cases rest with
    | nil => simp [SkewRAL.cons, SkewRAL.toList, SkewTree.toList]
    | digit w2 t2 r2 =>
      unfold SkewRAL.cons
      by_cases h : Nat.beq w1 w2 = true
      · rw [if_pos h]; simp [SkewRAL.toList, SkewTree.toList, List.append_assoc]
      · rw [if_neg h]; simp [SkewRAL.toList, SkewTree.toList]

theorem SkewRAL.wf_cons (x : α) : ∀ {s : SkewRAL α}, s.Wf → (s.cons x).Wf
  | .nil, _ => rfl
  | .digit w1 t1 .nil, ht1 => ⟨rfl, ht1, (SkewTree.wf_pow2 ht1).2, trivial⟩
  | .digit w1 t1 (.digit w2 t2 rest), ⟨ht1, ht2, hle, hrest⟩ => by
    unfold SkewRAL.cons
    dsimp only
    by_cases h : Nat.beq w1 w2 = true
    · rw [if_pos h]
      have heq : w1 = w2 := Nat.eq_of_beq_eq_true h
      subst heq
      have ht' : (SkewTree.node x t1 t2).Wf (1 + w1 + w1) := ⟨w1, by omega, ht1, ht2⟩
      cases rest with
      | nil => exact ht'
      | digit w3 t3 r3 =>
        obtain ⟨h23, ht3, hr3⟩ := hrest
        obtain ⟨hp1, _⟩ := SkewTree.wf_pow2 ht1
        obtain ⟨hp3, _⟩ := SkewTree.wf_pow2 ht3
        have hltH : t1.height < t3.height := by
          cases Nat.lt_or_ge t1.height t3.height with
          | inl hlt => exact hlt
          | inr hge =>
            have hpow : 2 ^ (t3.height + 1) ≤ 2 ^ (t1.height + 1) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            omega
        have hpowLe : 2 ^ (t1.height + 2) ≤ 2 ^ (t3.height + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h1w : 1 + w1 + w1 = 2 ^ (t1.height + 2) - 1 := by
          have h1 : 1 ≤ 2 ^ (t1.height + 1) := Nat.one_le_pow (t1.height + 1) 2 (by decide)
          have hp : 2 ^ (t1.height + 2) = 2 ^ (t1.height + 1) * 2 := by
            rw [show t1.height + 2 = (t1.height + 1) + 1 from rfl]
            exact Nat.pow_succ 2 (t1.height + 1)
          rw [hp1, hp]; omega
        have hleW : 1 + w1 + w1 ≤ w3 := by
          rw [h1w, hp3]
          exact Nat.sub_le_sub_right hpowLe 1
        exact ⟨ht', ht3, hleW, hr3⟩
    · rw [if_neg h]
      have hlt : w1 < w2 := by
        have hne : w1 ≠ w2 := fun heq => h (heq ▸ Nat.beq_refl w1)
        omega
      exact ⟨rfl, ht1, (SkewTree.wf_pow2 ht1).2, hlt, ht2, hrest⟩

theorem SkewRAL.toList_head? (s : SkewRAL α) : s.head? = s.toList.head? := by
  cases s with
  | nil => rfl
  | digit _ t _ => cases t <;> rfl

theorem SkewRAL.toList_tail (s : SkewRAL α) : s.tail.toList = s.toList.tail := by
  cases s with
  | nil => rfl
  | digit _ t rest =>
    cases t <;> simp [SkewRAL.tail, SkewRAL.toList, SkewTree.toList, List.append_assoc]

theorem SkewRAL.wf_tail : ∀ {s : SkewRAL α}, s.Wf → s.tail.Wf
  | .nil, _ => trivial
  | .digit _ (.leaf _) .nil, _ => trivial
  | .digit _ (.leaf _) (.digit _ _ .nil), ⟨_, ht2, _, _⟩ => ht2
  | .digit _ (.leaf _) (.digit _ _ (.digit _ _ _)), ⟨_, ht2, _, hlt, ht3, hr3⟩ =>
    ⟨ht2, ht3, Nat.le_of_lt hlt, hr3⟩
  | .digit w (.node _ l r) .nil, ⟨m, hw, hl, hr⟩ => by
    have hhalf : w / 2 = m := by omega
    simp only [SkewRAL.tail, hhalf]
    exact ⟨hl, hr, Nat.le_refl m, trivial⟩
  | .digit w (.node _ l r) (.digit w2 t2 rest), ⟨⟨m, hw, hl, hr⟩, ht2, hle, hrest⟩ => by
    have hhalf : w / 2 = m := by omega
    simp only [SkewRAL.tail, hhalf]
    have hlt : m < w2 := by omega
    exact ⟨hl, hr, Nat.le_refl m, hlt, ht2, hrest⟩

theorem SkewRAL.totalWeight_eq_length : ∀ {s : SkewRAL α}, s.Wf → s.totalWeight = s.toList.length
  | .nil, _ => rfl
  | .digit _ t .nil, ht => by
    simp [SkewRAL.totalWeight, SkewRAL.toList, SkewTree.wf_toList_length ht]
  | .digit _ t1 (.digit w2 t2 rest), ⟨ht1, ht2, _, hrest⟩ => by
    have hwf' : (SkewRAL.digit w2 t2 rest).Wf :=
      SkewRAL.strictFrom_wf ⟨(SkewTree.wf_pow2 ht2).2, ht2, hrest⟩
    have ih := SkewRAL.totalWeight_eq_length hwf'
    simp only [SkewRAL.totalWeight, SkewRAL.toList, List.length_append,
      SkewTree.wf_toList_length ht1] at ih ⊢
    omega

theorem SkewRAL.wf_rest : ∀ {w : Nat} {t : SkewTree α} {rest : SkewRAL α},
    (SkewRAL.digit w t rest).Wf → t.Wf w ∧ rest.Wf
  | _, _, .nil, ht => ⟨ht, trivial⟩
  | _, _, .digit _ _ _, ⟨ht, ht2, _, hrest⟩ =>
    ⟨ht, SkewRAL.strictFrom_wf ⟨(SkewTree.wf_pow2 ht2).2, ht2, hrest⟩⟩

theorem SkewRAL.lookup?_eq_getElem? :
    ∀ {s : SkewRAL α}, s.Wf → ∀ (i : Nat), s.lookup? i = s.toList[i]?
  | .nil, _, _ => rfl
  | .digit w t rest, hwf, i => by
    obtain ⟨ht, hrest⟩ := SkewRAL.wf_rest hwf
    have htlen : t.toList.length = w := SkewTree.wf_toList_length ht
    unfold SkewRAL.lookup? SkewRAL.toList
    by_cases hlt : Nat.blt i w = true
    · rw [if_pos hlt]
      have hi : i < w := nat_lt_of_blt_true' hlt
      rw [List.getElem?_append_left (by omega)]
      exact SkewTree.lookup?_eq_getElem? ht i
    · rw [if_neg hlt]
      have hge : w ≤ i := nat_ge_of_blt_false' hlt
      rw [List.getElem?_append_right (by omega), htlen]
      exact SkewRAL.lookup?_eq_getElem? hrest (i - w)

theorem SkewRAL.update?_spec :
    ∀ {s : SkewRAL α}, s.Wf → ∀ (i : Nat) (v : α),
      match s.update? i v with
      | some s' => s'.Wf ∧ s'.toList = s.toList.set i v ∧ i < s.toList.length
      | none => s.toList.length ≤ i
  | .nil, _, _, _ => Nat.zero_le _
  | .digit w t rest, hwf, i, v => by
    obtain ⟨ht, hrest⟩ := SkewRAL.wf_rest hwf
    have htlen : t.toList.length = w := SkewTree.wf_toList_length ht
    unfold SkewRAL.update?
    by_cases hlt : Nat.blt i w = true
    · rw [if_pos hlt]
      have hi : i < w := nat_lt_of_blt_true' hlt
      have ihT := SkewTree.update?_spec ht i v
      cases hu : t.update? w i v with
      | none => rw [hu] at ihT; omega
      | some t' =>
        rw [hu] at ihT
        obtain ⟨ht', htl', _⟩ := ihT
        have hwf' : (SkewRAL.digit w t' rest).Wf := by
          cases rest with
          | nil => exact ht'
          | digit _ _ _ => exact ⟨ht', hwf.2.1, hwf.2.2.1, hwf.2.2.2⟩
        refine ⟨hwf', ?_, by simp [SkewRAL.toList, htlen]; omega⟩
        simp only [SkewRAL.toList,
          list_set_append_left' t.toList rest.toList v (by omega : i < t.toList.length), htl']
    · rw [if_neg hlt]
      have hge : w ≤ i := nat_ge_of_blt_false' hlt
      have ihR := SkewRAL.update?_spec hrest (i - w) v
      cases hu : rest.update? (i - w) v with
      | none =>
        rw [hu] at ihR
        simp only [SkewRAL.toList, List.length_append, htlen]; omega
      | some rest' =>
        rw [hu] at ihR
        obtain ⟨hwr', hrl', hltR⟩ := ihR
        have hwf' : (SkewRAL.digit w t rest').Wf := by
          cases rest with
          | nil => simp [SkewRAL.update?] at hu
          | digit w2 t2 r2 =>
            obtain ⟨ht1, ht2, hle, hr2⟩ := hwf
            unfold SkewRAL.update? at hu
            by_cases h2 : Nat.blt (i - w) w2 = true
            · rw [if_pos h2] at hu
              cases hu2 : t2.update? w2 (i - w) v with
              | none => rw [hu2] at hu; exact nomatch hu
              | some t2' =>
                rw [hu2] at hu; obtain rfl := Option.some.inj hu
                have ht2' := SkewTree.update?_spec ht2 (i - w) v
                rw [hu2] at ht2'
                exact ⟨ht1, ht2'.1, hle, hr2⟩
            · rw [if_neg h2] at hu
              cases hu2 : r2.update? (i - w - w2) v with
              | none => rw [hu2] at hu; exact nomatch hu
              | some r2' =>
                rw [hu2] at hu; obtain rfl := Option.some.inj hu
                have hr2' : r2'.StrictFrom w2 := by
                  have hupd : ∀ {a b : SkewRAL α} {m j : Nat},
                      a.StrictFrom m → a.update? j v = some b → b.StrictFrom m := by
                    intro a
                    induction a with
                    | nil => intro b m j _ h; exact nomatch h
                    | digit wa ta ra ihA =>
                      intro b m j ⟨hm, hta, hra⟩ h
                      unfold SkewRAL.update? at h
                      by_cases hj : Nat.blt j wa = true
                      · rw [if_pos hj] at h
                        cases hut : ta.update? wa j v with
                        | none => rw [hut] at h; exact nomatch h
                        | some ta' =>
                          rw [hut] at h; obtain rfl := Option.some.inj h
                          have hta' := SkewTree.update?_spec hta j v
                          rw [hut] at hta'
                          exact ⟨hm, hta'.1, hra⟩
                      · rw [if_neg hj] at h
                        cases hur : ra.update? (j - wa) v with
                        | none => rw [hur] at h; exact nomatch h
                        | some ra' =>
                          rw [hur] at h; obtain rfl := Option.some.inj h
                          exact ⟨hm, hta, ihA hra hur⟩
                  exact hupd hr2 hu2
                exact ⟨ht1, ht2, hle, hr2'⟩
        refine ⟨hwf', ?_, by simp [SkewRAL.toList, htlen]; omega⟩
        simp only [SkewRAL.toList,
          list_set_append_right' t.toList rest.toList v (by omega : t.toList.length ≤ i), htlen, hrl']

theorem SkewRAL.dropTree_spec :
    ∀ {k w : Nat} {t : SkewTree α} {rest : SkewRAL α},
      t.Wf w → rest.StrictFrom (w - 1) → k < w →
      (SkewRAL.dropTree k w t rest).Wf ∧
      (SkewRAL.dropTree k w t rest).toList = (t.toList ++ rest.toList).drop k
  | k, _, .leaf x, rest, hw, hrest, hk => by
    subst hw
    have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨?_, by simp [SkewRAL.dropTree, SkewRAL.toList, SkewTree.toList]⟩
    cases rest with
    | nil => exact rfl
    | digit w2 t2 r2 =>
      exact ⟨rfl, hrest.2.1, by have := hrest.1; omega, hrest.2.2⟩
  | k, _, .node x l r, rest, ⟨m, hw, hl, hr⟩, hrest, hk => by
    subst hw
    have hhalf : (2 * m + 1) / 2 = m := by omega
    have hllen : l.toList.length = m := SkewTree.wf_toList_length hl
    have hmpos : 0 < m := (SkewTree.wf_pow2 hl).2
    cases k with
    | zero =>
      refine ⟨?_, by simp [SkewRAL.dropTree, SkewRAL.toList, SkewTree.toList]⟩
      simp only [SkewRAL.dropTree]
      cases rest with
      | nil => exact ⟨m, rfl, hl, hr⟩
      | digit w2 t2 r2 =>
        have hw' : (SkewTree.node x l r).Wf (2 * m + 1) := ⟨m, rfl, hl, hr⟩
        exact ⟨hw', hrest.2.1, by have := hrest.1; omega, hrest.2.2⟩
    | succ k' =>
      simp only [SkewRAL.dropTree, hhalf, SkewTree.toList, List.cons_append, List.drop_succ_cons]
      by_cases hlt : Nat.blt k' m = true
      · rw [if_pos hlt]
        have hk' : k' < m := nat_lt_of_blt_true' hlt
        have hrest' : (SkewRAL.digit m r rest).StrictFrom (m - 1) :=
          ⟨by omega, hr, SkewRAL.strictFrom_mono (by omega : m ≤ 2 * m + 1 - 1) hrest⟩
        have ih := SkewRAL.dropTree_spec hl hrest' hk'
        simpa [SkewRAL.toList, List.append_assoc] using ih
      · rw [if_neg hlt]
        have hge : m ≤ k' := nat_ge_of_blt_false' hlt
        have hrest' : rest.StrictFrom (m - 1) :=
          SkewRAL.strictFrom_mono (by omega : m - 1 ≤ 2 * m + 1 - 1) hrest
        have ih := SkewRAL.dropTree_spec (k := k' - m) hr hrest' (by omega)
        refine ⟨ih.1, ?_⟩
        have hdrop := list_drop_append_of_le l.toList (r.toList ++ rest.toList)
          (by rw [hllen]; exact hge)
        rw [hllen] at hdrop
        rw [ih.2, List.append_assoc, hdrop]

theorem SkewRAL.drop_spec :
    ∀ {s : SkewRAL α}, s.Wf → ∀ (k : Nat),
      (s.drop k).Wf ∧ (s.drop k).toList = s.toList.drop k
  | .nil, _, _ => ⟨trivial, by simp [SkewRAL.drop, SkewRAL.toList]⟩
  | .digit w t rest, hwf, k => by
    obtain ⟨ht, hrest⟩ := SkewRAL.wf_rest hwf
    have htlen : t.toList.length = w := SkewTree.wf_toList_length ht
    have hwpos : 0 < w := (SkewTree.wf_pow2 ht).2
    unfold SkewRAL.drop
    by_cases hk0 : Nat.beq k 0 = true
    · rw [if_pos hk0]
      have hkEq : k = 0 := Nat.eq_of_beq_eq_true hk0
      subst hkEq; exact ⟨hwf, rfl⟩
    · rw [if_neg hk0]
      by_cases hwk : Nat.ble w k = true
      · rw [if_pos hwk]
        have hle : w ≤ k := Nat.le_of_ble_eq_true hwk
        obtain ⟨hwf', htl'⟩ := SkewRAL.drop_spec hrest (k - w)
        refine ⟨hwf', ?_⟩
        rw [htl', SkewRAL.toList,
          list_drop_append_of_le t.toList rest.toList (by omega), htlen]
      · rw [if_neg hwk]
        have hlt : k < w := nat_lt_of_blt_true' (by
          cases Nat.lt_or_ge k w with
          | inl h => exact Nat.ble_eq_true_of_le (Nat.succ_le_of_lt h)
          | inr h => exact absurd (Nat.ble_eq_true_of_le h) hwk)
        have hsf : rest.StrictFrom (w - 1) := by
          cases rest with
          | nil => trivial
          | digit w2 t2 r2 => exact ⟨by have := hwf.2.2.1; omega, hwf.2.1, hwf.2.2.2⟩
        exact SkewRAL.dropTree_spec ht hsf hlt

/-- Tail-recursive `ofListRev` preserves `toList` and `Wf`. -/
theorem SkewRAL.ofListRev_spec :
    ∀ (xs : List α) {acc : SkewRAL α}, acc.Wf →
      (SkewRAL.ofListRev xs acc).Wf ∧ (SkewRAL.ofListRev xs acc).toList = xs.reverse ++ acc.toList
  | [], acc, hwf => ⟨hwf, by simp [SkewRAL.ofListRev]⟩
  | x :: xs, acc, hwf => by
    obtain ⟨hwf', htl'⟩ := SkewRAL.ofListRev_spec xs (SkewRAL.wf_cons x hwf)
    exact ⟨hwf', by simpa [SkewRAL.ofListRev, SkewRAL.toList_cons, List.reverse_cons, List.append_assoc] using htl'⟩

theorem SkewRAL.ofList_spec (xs : List α) :
    (SkewRAL.ofList xs).Wf ∧ (SkewRAL.ofList xs).toList = xs := by
  obtain ⟨hwf, htl⟩ := SkewRAL.ofListRev_spec xs.reverse (acc := .nil) trivial
  exact ⟨hwf, by simpa [SkewRAL.ofList, SkewRAL.toList] using htl⟩

/-- Logarithmic tree height bound: every tree in a `Wf` `SkewRAL` has
`2 ^ s.maxTreeHeight ≤ s.toList.length + 1` (and `2^(h+1) ≤ w + 1`). -/
theorem SkewRAL.pow2_maxTreeHeight_le :
    ∀ {s : SkewRAL α}, s.Wf → 2 ^ s.maxTreeHeight ≤ s.toList.length + 1
  | .nil, _ => by simp [SkewRAL.maxTreeHeight, SkewRAL.toList]
  | .digit w t rest, hwf => by
    obtain ⟨ht, hrest⟩ := SkewRAL.wf_rest hwf
    obtain ⟨hpt, _⟩ := SkewTree.wf_pow2 ht
    have htlen : t.toList.length = w := SkewTree.wf_toList_length ht
    have ih := SkewRAL.pow2_maxTreeHeight_le hrest
    simp only [SkewRAL.maxTreeHeight, natMaxFO_eq, SkewRAL.toList, List.length_append, htlen]
    cases Nat.lt_or_ge rest.maxTreeHeight t.height with
    | inl h =>
      rw [Nat.max_eq_left (Nat.le_of_lt h)]
      have hp : 2 ^ (t.height + 1) = 2 ^ t.height * 2 := Nat.pow_succ 2 t.height
      omega
    | inr h =>
      rw [Nat.max_eq_right h]; omega

/-- Strict logarithmic spine-length bound for strictly increasing skew digits. -/
theorem SkewRAL.pow2_strictFrom_le :
    ∀ {k : Nat} {s : SkewRAL α}, s.StrictFrom (2 ^ k - 1) →
      2 ^ (k + s.spineLen) ≤ s.toList.length + s.spineLen + 2 ^ k
  | k, .nil, _ => by simp [SkewRAL.spineLen, SkewRAL.toList]
  | k, .digit w t rest, ⟨hgt, ht, hrest⟩ => by
    obtain ⟨hpt, _⟩ := SkewTree.wf_pow2 ht
    have htlen : t.toList.length = w := SkewTree.wf_toList_length ht
    have hgeK : k + 1 ≤ t.height + 1 := by
      cases Nat.lt_or_ge k (t.height + 1) with
      | inl hlt => exact Nat.succ_le_of_lt hlt
      | inr hge =>
        have hpow : 2 ^ (t.height + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
        omega
    have ih := SkewRAL.pow2_strictFrom_le (k := t.height + 1) (hpt ▸ hrest)
    have hpowLe : 2 ^ (k + (1 + rest.spineLen)) ≤ 2 ^ (t.height + 1 + rest.spineLen) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1 ≤ 2 ^ (t.height + 1) := Nat.one_le_pow _ _ (by decide)
    have h1k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    simp only [SkewRAL.spineLen, SkewRAL.toList, List.length_append, htlen]
    have h1a : 2 ^ (k + (1 + rest.spineLen)) ≤ rest.toList.length + rest.spineLen + 2 ^ (t.height + 1) :=
      Nat.le_trans hpowLe ih
    have h1b : 2 ^ (t.height + 1) = w + 1 := by omega
    omega

/-- Logarithmic spine-length bound for any well-formed Okasaki skew-binary RAL:
`2 ^ (s.spineLen - 1) ≤ s.toList.length + s.spineLen + 1`. -/
theorem SkewRAL.pow2_spineLen_le :
    ∀ {s : SkewRAL α}, s.Wf → 2 ^ (s.spineLen - 1) ≤ s.toList.length + s.spineLen + 1
  | .nil, _ => by simp [SkewRAL.spineLen, SkewRAL.toList]
  | .digit w t .nil, ht => by
    have hlen := SkewTree.wf_toList_length ht
    simp only [SkewRAL.spineLen, SkewRAL.toList, List.append_nil, hlen]
    omega
  | .digit w1 t1 (.digit w2 t2 rest), ⟨ht1, ht2, _, hrest⟩ => by
    obtain ⟨hpt2, _⟩ := SkewTree.wf_pow2 ht2
    have h1len := SkewTree.wf_toList_length ht1
    have h2len := SkewTree.wf_toList_length ht2
    have h1pos := (SkewTree.wf_pow2 ht1).2
    have ih := SkewRAL.pow2_strictFrom_le (k := t2.height + 1) (hpt2 ▸ hrest)
    have h2pos := Nat.one_le_pow (t2.height + 1) 2 (by decide)
    have hstep : 2 ^ (1 + rest.spineLen) ≤ 2 ^ (t2.height + 1 + rest.spineLen) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    simp only [SkewRAL.spineLen, SkewRAL.toList, List.length_append, h1len, h2len]
    have heq : 1 + (1 + rest.spineLen) - 1 = 1 + rest.spineLen := by omega
    rw [heq]; omega

/-! ### `SubstRAL` invariants & exact equivalence proofs -/

structure SubstRAL.Wf (s : SubstRAL α) : Prop where
  data_wf   : s.data.Wf
  length_eq : s.toList.length = s.len

theorem SubstRAL.wf_empty : (SubstRAL.empty (α := α)).Wf := ⟨trivial, rfl⟩

theorem SubstRAL.toList_empty : (SubstRAL.empty (α := α)).toList = [] := rfl

theorem SubstRAL.wf_cons (x : α) {s : SubstRAL α} (hwf : s.Wf) : (s.cons x).Wf :=
  ⟨SkewRAL.wf_cons x hwf.data_wf, by
    show (s.data.cons x).toList.length = s.len + 1
    rw [SkewRAL.toList_cons, List.length_cons, show s.data.toList.length = s.len from hwf.length_eq]⟩

theorem SubstRAL.toList_cons (x : α) (s : SubstRAL α) : (s.cons x).toList = x :: s.toList :=
  SkewRAL.toList_cons x s.data

theorem SubstRAL.toList_head? (s : SubstRAL α) : s.head? = s.toList.head? :=
  SkewRAL.toList_head? s.data

theorem SubstRAL.wf_tail {s : SubstRAL α} (hwf : s.Wf) : s.tail.Wf :=
  ⟨SkewRAL.wf_tail hwf.data_wf, by
    show s.data.tail.toList.length = s.len - 1
    rw [SkewRAL.toList_tail, List.length_tail, show s.data.toList.length = s.len from hwf.length_eq]⟩

theorem SubstRAL.toList_tail (s : SubstRAL α) : s.tail.toList = s.toList.tail :=
  SkewRAL.toList_tail s.data

theorem SubstRAL.shift_spec {s : SubstRAL α} (hwf : s.Wf) (k : Nat) :
    (s.shift k).Wf ∧ (s.shift k).toList = s.toList.drop k := by
  unfold SubstRAL.shift
  by_cases hk0 : Nat.beq k 0 = true
  · rw [if_pos hk0]
    have : k = 0 := Nat.eq_of_beq_eq_true hk0
    subst this; exact ⟨hwf, rfl⟩
  · rw [if_neg hk0]
    by_cases hle : Nat.ble s.len k = true
    · rw [if_pos hle]
      have : s.toList.length ≤ k := hwf.length_eq.symm ▸ Nat.le_of_ble_eq_true hle
      exact ⟨SubstRAL.wf_empty, (List.drop_eq_nil_of_le this).symm⟩
    · rw [if_neg hle]
      obtain ⟨hdwf, hdtl⟩ := SkewRAL.drop_spec hwf.data_wf k
      refine ⟨⟨hdwf, ?_⟩, hdtl⟩
      show (s.data.drop k).toList.length = s.len - k
      rw [hdtl, List.length_drop, show s.data.toList.length = s.len from hwf.length_eq]

theorem SubstRAL.Wf.lookup?_eq_getElem? {s : SubstRAL α} (hwf : s.Wf) (i : Nat) :
    s.lookup? i = s.toList[i]? :=
  SkewRAL.lookup?_eq_getElem? hwf.data_wf i

theorem SubstRAL.ofListRevGo_spec :
    ∀ (xs : List α) {n : Nat} {acc : SkewRAL α}, acc.Wf → acc.toList.length = n →
      (SubstRAL.ofListRevGo xs n acc).Wf ∧
      (SubstRAL.ofListRevGo xs n acc).toList = xs.reverse ++ acc.toList
  | [], _, acc, hwf, hlen => ⟨⟨hwf, hlen⟩, by simp [SubstRAL.ofListRevGo, SubstRAL.toList]⟩
  | x :: xs, n, acc, hwf, hlen => by
    have hlen' : (acc.cons x).toList.length = n + 1 := by
      simp [SkewRAL.toList_cons, hlen]
    obtain ⟨hwf', htl'⟩ := SubstRAL.ofListRevGo_spec xs (SkewRAL.wf_cons x hwf) hlen'
    exact ⟨hwf', by simpa [SubstRAL.ofListRevGo, SkewRAL.toList_cons, List.reverse_cons, List.append_assoc] using htl'⟩

theorem SubstRAL.ofList_spec (xs : List α) :
    (SubstRAL.ofList xs).Wf ∧ (SubstRAL.ofList xs).toList = xs := by
  obtain ⟨hwf, htl⟩ := SubstRAL.ofListRevGo_spec xs.reverse (n := 0) (acc := .nil) trivial rfl
  exact ⟨hwf, by simpa [SubstRAL.ofList, SubstRAL.ofListRev, SubstRAL.empty, SkewRAL.toList] using htl⟩

theorem SubstRAL.lookupOpt_eq {s : SubstRAL (Expr md)} (hwf : s.Wf) (k : Nat) :
    s.lookupOpt k =
      match s.toList[k]? with
      | some r => .hit r
      | none => .miss (k - s.toList.length) := by
  unfold SubstRAL.lookupOpt
  rw [show s.data.lookup? k = s.toList[k]? from hwf.lookup?_eq_getElem? k, hwf.length_eq]
  cases s.toList[k]? <;> rfl

theorem SubstRAL.lookupOrBvar0_eq {s : SubstRAL (Expr md)} (hwf : s.Wf) (k : Nat) :
    s.lookupOrBvar0 k =
      match s.toList[k]? with
      | some r => r
      | none => .bvar (k - s.toList.length) := by
  unfold SubstRAL.lookupOrBvar0
  rw [show s.data.lookup? k = s.toList[k]? from hwf.lookup?_eq_getElem? k, hwf.length_eq]
  cases s.toList[k]? <;> rfl

theorem SubstRAL.lookupOrBvar_eq (d : Nat) {s : SubstRAL (Expr md)} (hwf : s.Wf) (k : Nat) :
    s.lookupOrBvar d k =
      match s.toList[k]? with
      | some r => r
      | none => .bvar (d + (k - s.toList.length)) := by
  unfold SubstRAL.lookupOrBvar
  rw [show s.data.lookup? k = s.toList[k]? from hwf.lookup?_eq_getElem? k, hwf.length_eq]
  cases s.toList[k]? <;> rfl

theorem SubstRAL.instClosedGo_eq {vs : SubstRAL (Expr md)} (hwf : vs.Wf)
    (hvs : ∀ v ∈ vs.toList, v.bvarBound = 0) :
    ∀ (e : Expr md) (d : Nat), SubstRAL.instClosedGo vs d e = e.instantiateList vs.toList d := by
  intro e
  induction e with
  | bvar i =>
    intro d
    unfold SubstRAL.instClosedGo
    by_cases hle : Nat.ble (bvarBoundFO (.bvar i : Expr md)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le (.bvar i : Expr md) vs.toList d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only
      have hlt := gt_of_not_natBle hle
      rw [bvarBoundFO_eq] at hlt
      simp only [Expr.bvarBound] at hlt
      have hl : vs.data.lookup? (i - d) = vs.toList[i - d]? := SkewRAL.lookup?_eq_getElem? hwf.data_wf (i - d)
      rw [Expr.instantiateList, if_neg (by omega), hl]
      by_cases hlen : i - d < vs.toList.length
      · rw [dif_pos hlen, List.getElem?_eq_getElem hlen]
        have hmem : vs.toList[i - d] ∈ vs.toList := List.getElem_mem hlen
        have hbb : vs.toList[i - d].bvarBound ≤ d := by rw [hvs _ hmem]; omega
        exact (Expr.instantiateList_of_bvarBound_le vs.toList[i - d] (vs.toList.take (i - d)) d hbb).symm
      · rw [dif_neg hlen, List.getElem?_eq_none (Nat.le_of_not_lt hlen)]
        dsimp only [mkBvarAddCold]
        congr 1; have := hwf.length_eq; omega
  | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro d; unfold SubstRAL.instClosedGo; split <;> rw [Expr.instantiateList]
  | app f a ihf iha =>
    intro d; unfold SubstRAL.instClosedGo
    by_cases hle : Nat.ble (bvarBoundFO (.app f a)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le _ _ _ (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; rw [Expr.instantiateList, ihf d, iha d]
  | lam ty body m iht ihb =>
    intro d; unfold SubstRAL.instClosedGo
    by_cases hle : Nat.ble (bvarBoundFO (.lam ty body m)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le _ _ _ (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; rw [Expr.instantiateList, iht d, ihb (d + 1)]
  | forallE ty body m iht ihb =>
    intro d; unfold SubstRAL.instClosedGo
    by_cases hle : Nat.ble (bvarBoundFO (.forallE ty body m)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le _ _ _ (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; rw [Expr.instantiateList, iht d, ihb (d + 1)]
  | letE ty val body lmeta iht ihv ihb =>
    intro d; unfold SubstRAL.instClosedGo
    by_cases hle : Nat.ble (bvarBoundFO (.letE ty val body lmeta)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le _ _ _ (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; rw [Expr.instantiateList, iht d, ihv d, ihb (d + 1)]
  | proj s i sub ihs =>
    intro d; unfold SubstRAL.instClosedGo
    by_cases hle : Nat.ble (bvarBoundFO (.proj s i sub)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le _ _ _ (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; rw [Expr.instantiateList, ihs d]

theorem SubstRAL.instClosedGo0_eq {vs : SubstRAL (Expr md)} (hwf : vs.Wf)
    (hvs : ∀ v ∈ vs.toList, v.bvarBound = 0) :
    ∀ (e : Expr md), SubstRAL.instClosedGo0 vs e = e.instantiateList vs.toList 0 := by
  intro e
  induction e with
  | bvar i =>
    unfold SubstRAL.instClosedGo0
    by_cases hz : Nat.beq (bvarBoundFO (.bvar i : Expr md)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiateList_of_bvarBound_le _ _ _ (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only
      have hl : vs.data.lookup? i = vs.toList[i]? := SkewRAL.lookup?_eq_getElem? hwf.data_wf i
      rw [Expr.instantiateList, if_neg (Nat.not_lt_zero i), hl]
      simp only [Nat.sub_zero]
      by_cases hlen : i < vs.toList.length
      · rw [dif_pos hlen, List.getElem?_eq_getElem hlen]
        have hmem : vs.toList[i] ∈ vs.toList := List.getElem_mem hlen
        have hbb : vs.toList[i].bvarBound ≤ 0 := by rw [hvs _ hmem]; exact Nat.le_refl 0
        exact (Expr.instantiateList_of_bvarBound_le vs.toList[i] (vs.toList.take i) 0 hbb).symm
      · rw [dif_neg hlen, List.getElem?_eq_none (Nat.le_of_not_lt hlen)]
        simp [mkBvarCold, hwf.length_eq]
  | fvar _ _ | sort _ | const _ _ | lit _ =>
    unfold SubstRAL.instClosedGo0; split <;> rw [Expr.instantiateList]
  | app f a ihf iha =>
    unfold SubstRAL.instClosedGo0
    by_cases hz : Nat.beq (bvarBoundFO (.app f a)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiateList_of_bvarBound_le _ _ _ (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only; rw [Expr.instantiateList, ihf, iha]
  | lam ty body m iht _ =>
    unfold SubstRAL.instClosedGo0
    by_cases hz : Nat.beq (bvarBoundFO (.lam ty body m)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiateList_of_bvarBound_le _ _ _ (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only; rw [Expr.instantiateList, Nat.zero_add, iht, SubstRAL.instClosedGo_eq hwf hvs]
  | forallE ty body m iht _ =>
    unfold SubstRAL.instClosedGo0
    by_cases hz : Nat.beq (bvarBoundFO (.forallE ty body m)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiateList_of_bvarBound_le _ _ _ (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only; rw [Expr.instantiateList, Nat.zero_add, iht, SubstRAL.instClosedGo_eq hwf hvs]
  | letE ty val body lmeta iht ihv _ =>
    unfold SubstRAL.instClosedGo0
    by_cases hz : Nat.beq (bvarBoundFO (.letE ty val body lmeta)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiateList_of_bvarBound_le _ _ _ (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only; rw [Expr.instantiateList, Nat.zero_add, iht, ihv, SubstRAL.instClosedGo_eq hwf hvs]
  | proj s i sub ihs =>
    unfold SubstRAL.instClosedGo0
    by_cases hz : Nat.beq (bvarBoundFO (.proj s i sub)) 0 = true
    · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
      exact (Expr.instantiateList_of_bvarBound_le _ _ _ (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
    · rw [if_neg hz]; dsimp only; rw [Expr.instantiateList, ihs]

theorem SubstRAL.instClosed_eq (e : Expr md) {vs : SubstRAL (Expr md)} (hwf : vs.Wf)
    (hvs : ∀ v ∈ vs.toList, v.bvarBound = 0) (d : Nat) :
    SubstRAL.instClosed e vs d = e.instantiateList vs.toList d := by
  unfold SubstRAL.instClosed
  by_cases hem : Nat.beq vs.len 0 = true
  · rw [if_pos hem]
    have hnil : vs.toList = [] := List.eq_nil_of_length_eq_zero (hwf.length_eq.trans (Nat.eq_of_beq_eq_true hem))
    rw [hnil, Expr.instantiateList_nil]
  · rw [if_neg hem]
    cases d with
    | zero =>
      by_cases hz : Nat.beq (bvarBoundFO e) 0 = true
      · rw [if_pos hz]; rw [bvarBoundFO_eq] at hz
        exact (Expr.instantiateList_of_bvarBound_le _ _ _ (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
      · rw [if_neg hz]; exact SubstRAL.instClosedGo0_eq hwf hvs e
    | succ d' =>
      by_cases hle : Nat.ble (bvarBoundFO e) (d' + 1) = true
      · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
        exact (Expr.instantiateList_of_bvarBound_le _ _ _ (Nat.le_of_ble_eq_true hle)).symm
      · rw [if_neg hle]; exact SubstRAL.instClosedGo_eq hwf hvs e (d' + 1)

theorem instantiateListClosedFO_eq (e : Expr md) (vs : List (Expr md))
    (hvs : allBVarClosedFO vs = true) (d : Nat) :
    instantiateListClosedFO e vs d = e.instantiateList vs d := by
  unfold instantiateListClosedFO
  cases vs with
  | nil => exact (Expr.instantiateList_nil e d).symm
  | cons v rest =>
    have hcl := (allBVarClosedFO_iff _).mp hvs
    cases d with
    | zero =>
      dsimp only
      by_cases hz : Nat.beq (bvarBoundFO e) 0 = true
      · rw [if_pos hz]
        rw [bvarBoundFO_eq] at hz
        exact (Expr.instantiateList_of_bvarBound_le e (v :: rest) 0
          (Nat.le_of_eq (Nat.eq_of_beq_eq_true hz))).symm
      · rw [if_neg hz]
        cases rest with
        | nil =>
          dsimp only
          rw [Expr.instantiateList_cons, Expr.instantiateList_nil]
          exact instantiate1Go0FO_eq v e
        | cons v2 r2 =>
          dsimp only
          by_cases hlong : listLongerThanFO 16 (v2 :: r2) = true
          · rw [if_pos hlong]
            obtain ⟨hwfR, htoR⟩ := SubstRAL.ofList_spec (v :: v2 :: r2)
            have h0 := SubstRAL.instClosedGo0_eq hwfR (htoR.symm ▸ hcl) e
            rw [htoR] at h0
            simpa using h0
          · rw [if_neg hlong]
            exact instantiateListClosedGo0FO_eq hcl e
    | succ d' =>
      cases rest with
      | nil =>
        change (if Nat.ble (bvarBoundFO e) (d' + 1) = true then e
          else instantiate1GoFO v (d' + 1) e) = e.instantiateList [v] (d' + 1)
        by_cases hle : Nat.ble (bvarBoundFO e) (d' + 1) = true
        · rw [if_pos hle]
          rw [bvarBoundFO_eq] at hle
          exact (Expr.instantiateList_of_bvarBound_le e [v] (d' + 1)
            (Nat.le_of_ble_eq_true hle)).symm
        · rw [if_neg hle]
          rw [Expr.instantiateList_cons, Expr.instantiateList_nil]
          exact instantiate1GoFO_eq v e (d' + 1)
      | cons v2 r2 =>
        change (if Nat.ble (bvarBoundFO e) (d' + 1) = true then e
          else if listLongerThanFO 16 (v2 :: r2) = true
            then SubstRAL.instClosedGo (SubstRAL.ofList (v :: v2 :: r2)) (d' + 1) e
            else instantiateListClosedGoFO (v :: v2 :: r2) (d' + 1) e) =
          e.instantiateList (v :: v2 :: r2) (d' + 1)
        by_cases hle : Nat.ble (bvarBoundFO e) (d' + 1) = true
        · rw [if_pos hle]
          rw [bvarBoundFO_eq] at hle
          exact (Expr.instantiateList_of_bvarBound_le e (v :: v2 :: r2) (d' + 1)
            (Nat.le_of_ble_eq_true hle)).symm
        · rw [if_neg hle]
          by_cases hlong : listLongerThanFO 16 (v2 :: r2) = true
          · rw [if_pos hlong]
            obtain ⟨hwfR, htoR⟩ := SubstRAL.ofList_spec (v :: v2 :: r2)
            have h1 := SubstRAL.instClosedGo_eq hwfR (htoR.symm ▸ hcl) e (d' + 1)
            rw [htoR] at h1
            exact h1
          · rw [if_neg hlong]
            exact instantiateListClosedGoFO_eq hcl e (d' + 1)

@[simp] theorem liftLooseBVarsGoFO_eq (amount : Nat) :
    ∀ (e : Expr md) (c : Nat), liftLooseBVarsGoFO amount c e = Expr.liftLooseBVars amount c e := by
  intro e
  induction e with
  | bvar i =>
    intro c
    unfold liftLooseBVarsGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.bvar i : Expr md)) c = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.liftLooseBVars_of_bvarBound_le (.bvar i : Expr md) amount c (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only
      have hlt := gt_of_not_natBle hle
      rw [bvarBoundFO_eq] at hlt
      simp only [Expr.bvarBound] at hlt
      simp only [Expr.liftLooseBVars]
      rw [if_pos (by omega)]
  | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro c; unfold liftLooseBVarsGoFO; split <;> rfl
  | app f a ihf iha =>
    intro c
    unfold liftLooseBVarsGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.app f a)) c = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.liftLooseBVars_of_bvarBound_le (.app f a) amount c (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.liftLooseBVars, ihf c, iha c]
  | lam ty body m iht ihb =>
    intro c
    unfold liftLooseBVarsGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.lam ty body m)) c = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.liftLooseBVars_of_bvarBound_le (.lam ty body m) amount c (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.liftLooseBVars, iht c, ihb (c + 1)]
  | forallE ty body m iht ihb =>
    intro c
    unfold liftLooseBVarsGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.forallE ty body m)) c = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.liftLooseBVars_of_bvarBound_le (.forallE ty body m) amount c (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.liftLooseBVars, iht c, ihb (c + 1)]
  | letE ty val body lmeta iht ihv ihb =>
    intro c
    unfold liftLooseBVarsGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.letE ty val body lmeta)) c = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.liftLooseBVars_of_bvarBound_le (.letE ty val body lmeta) amount c (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.liftLooseBVars, iht c, ihv c, ihb (c + 1)]
  | proj s i sub ihs =>
    intro c
    unfold liftLooseBVarsGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.proj s i sub)) c = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.liftLooseBVars_of_bvarBound_le (.proj s i sub) amount c (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.liftLooseBVars, ihs c]

private theorem liftLooseBVars_zero :
    ∀ (e : Expr md) (c : Nat), Expr.liftLooseBVars 0 c e = e := by
  intro e
  induction e <;> intro c <;> simp [Expr.liftLooseBVars, *]

@[simp] theorem liftLooseBVarsFO_eq (amount c : Nat) (e : Expr md) :
    liftLooseBVarsFO amount c e = Expr.liftLooseBVars amount c e := by
  unfold liftLooseBVarsFO
  by_cases hz : Nat.beq amount 0 = true
  · rw [if_pos hz]
    obtain rfl := Nat.eq_of_beq_eq_true hz
    exact (liftLooseBVars_zero e c).symm
  · rw [if_neg hz]
    by_cases hle : Nat.ble (bvarBoundFO e) c = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.liftLooseBVars_of_bvarBound_le e amount c (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]
      exact liftLooseBVarsGoFO_eq amount e c

@[simp] theorem instantiate1LiftGoFO_eq (v : Expr md) :
    ∀ (e : Expr md) (d : Nat), instantiate1LiftGoFO v d e = e.instantiate1Lift v d := by
  intro e
  induction e with
  | bvar i =>
    intro d
    unfold instantiate1LiftGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.bvar i : Expr md)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1Lift_of_bvarBound_le (.bvar i : Expr md) v d (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only
      have hlt := gt_of_not_natBle hle
      rw [bvarBoundFO_eq] at hlt
      simp only [Expr.bvarBound] at hlt
      simp only [Expr.instantiate1Lift, liftLooseBVarsFO_eq]
      by_cases heq : i = d
      · subst heq; simp [Nat.beq_refl]
      · have hne : Nat.beq i d = false := by
          rw [natBeq_eq_beq]; exact beq_false_of_ne heq
        rw [if_neg (by simp [hne]), if_neg heq, if_pos (by omega)]
  | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro d; unfold instantiate1LiftGoFO; split <;> rfl
  | app f a ihf iha =>
    intro d
    unfold instantiate1LiftGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.app f a)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1Lift_of_bvarBound_le (.app f a) v d (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.instantiate1Lift, ihf d, iha d]
  | lam ty body m iht ihb =>
    intro d
    unfold instantiate1LiftGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.lam ty body m)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1Lift_of_bvarBound_le (.lam ty body m) v d (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.instantiate1Lift, iht d, ihb (d + 1)]
  | forallE ty body m iht ihb =>
    intro d
    unfold instantiate1LiftGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.forallE ty body m)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1Lift_of_bvarBound_le (.forallE ty body m) v d (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.instantiate1Lift, iht d, ihb (d + 1)]
  | letE ty val body lmeta iht ihv ihb =>
    intro d
    unfold instantiate1LiftGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.letE ty val body lmeta)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1Lift_of_bvarBound_le (.letE ty val body lmeta) v d (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.instantiate1Lift, iht d, ihv d, ihb (d + 1)]
  | proj s i sub ihs =>
    intro d
    unfold instantiate1LiftGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.proj s i sub)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1Lift_of_bvarBound_le (.proj s i sub) v d (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.instantiate1Lift, ihs d]

@[simp] theorem instantiate1LiftFO_eq (e v : Expr md) (d : Nat) :
    instantiate1LiftFO e v d = e.instantiate1Lift v d := by
  unfold instantiate1LiftFO
  by_cases hle : Nat.ble (bvarBoundFO e) d = true
  · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
    exact (Expr.instantiate1Lift_of_bvarBound_le e v d (Nat.le_of_ble_eq_true hle)).symm
  · rw [if_neg hle]
    exact instantiate1LiftGoFO_eq v e d

@[simp] theorem instSpineFO_eq :
    ∀ (as : List (Expr md)) (t : Nat) (e : Expr md),
      instSpineFO as t e = Expr.instSpine as t e
  | [], _, _ => rfl
  | a :: as, t, e => by
    simp only [instSpineFO, Expr.instSpine, instantiate1FO_eq, instSpineFO_eq as (t - 1)]

@[simp] theorem abstract1GoFO_eq (d : Nat) :
    ∀ (e : Expr md) (k : Nat), abstract1GoFO d k e = e.abstract1 d k := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro k; unfold abstract1GoFO; split <;> rfl
  | fvar idx ty =>
    intro k
    unfold abstract1GoFO
    by_cases hle : Nat.ble (fvarBoundFO (.fvar idx ty)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (Expr.abstract1_of_fvarRange_le (.fvar idx ty) d k
        (Nat.le_trans (fvarRange_le_fvarBoundDeep _) (Nat.le_of_ble_eq_true hle))).symm
    · rw [if_neg hle]; dsimp only
      simp only [Expr.abstract1, natBeq_eq_beq]
      by_cases heq : idx = d
      · subst heq; simp
      · simp [heq]
  | app f a ihf iha =>
    intro k
    unfold abstract1GoFO
    by_cases hle : Nat.ble (fvarBoundFO (.app f a)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (Expr.abstract1_of_fvarRange_le (.app f a) d k
        (Nat.le_trans (fvarRange_le_fvarBoundDeep _) (Nat.le_of_ble_eq_true hle))).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.abstract1, ihf k, iha k]
  | lam ty body m iht ihb =>
    intro k
    unfold abstract1GoFO
    by_cases hle : Nat.ble (fvarBoundFO (.lam ty body m)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (Expr.abstract1_of_fvarRange_le (.lam ty body m) d k
        (Nat.le_trans (fvarRange_le_fvarBoundDeep _) (Nat.le_of_ble_eq_true hle))).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.abstract1, iht k, ihb (k + 1)]
  | forallE ty body m iht ihb =>
    intro k
    unfold abstract1GoFO
    by_cases hle : Nat.ble (fvarBoundFO (.forallE ty body m)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (Expr.abstract1_of_fvarRange_le (.forallE ty body m) d k
        (Nat.le_trans (fvarRange_le_fvarBoundDeep _) (Nat.le_of_ble_eq_true hle))).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.abstract1, iht k, ihb (k + 1)]
  | letE ty val body lmeta iht ihv ihb =>
    intro k
    unfold abstract1GoFO
    by_cases hle : Nat.ble (fvarBoundFO (.letE ty val body lmeta)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (Expr.abstract1_of_fvarRange_le (.letE ty val body lmeta) d k
        (Nat.le_trans (fvarRange_le_fvarBoundDeep _) (Nat.le_of_ble_eq_true hle))).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.abstract1, iht k, ihv k, ihb (k + 1)]
  | proj s i sub ihs =>
    intro k
    unfold abstract1GoFO
    by_cases hle : Nat.ble (fvarBoundFO (.proj s i sub)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (Expr.abstract1_of_fvarRange_le (.proj s i sub) d k
        (Nat.le_trans (fvarRange_le_fvarBoundDeep _) (Nat.le_of_ble_eq_true hle))).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.abstract1, ihs k]

@[simp] theorem abstract1FO_eq (e : Expr md) (d k : Nat) :
    abstract1FO e d k = e.abstract1 d k := by
  unfold abstract1FO
  by_cases hle : Nat.ble (fvarBoundFO e) d = true
  · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
    exact (Expr.abstract1_of_fvarRange_le e d k
      (Nat.le_trans (fvarRange_le_fvarBoundDeep _) (Nat.le_of_ble_eq_true hle))).symm
  · rw [if_neg hle]
    exact abstract1GoFO_eq d e k

private theorem fvarsBelow_of_fvarRange_le {d : Nat} :
    ∀ {e : Expr md}, e.fvarRange ≤ d → e.fvarsBelow d := by
  intro e
  induction e <;> intro h <;> simp_all [Expr.fvarRange, Expr.fvarsBelow, Nat.max_le] <;> omega

@[simp] theorem abstractRangeGoFO_eq (d k : Nat) :
    ∀ (e : Expr md) (c : Nat), abstractRangeGoFO d (d + k) c e = e.abstractRange d k c := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro c; unfold abstractRangeGoFO; split <;> rfl
  | fvar idx ty =>
    intro c
    unfold abstractRangeGoFO
    by_cases hle : Nat.ble (fvarBoundFO (.fvar idx ty)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (abstractRange_eq_self (fvarsBelow_of_fvarRange_le
        (Nat.le_trans (fvarRange_le_fvarBoundDeep _) (Nat.le_of_ble_eq_true hle)))).symm
    · rw [if_neg hle]; dsimp only
      simp only [Expr.abstractRange]
      by_cases hlo : d ≤ idx
      · have hble : Nat.ble d idx = true := Nat.ble_eq_true_of_le hlo
        by_cases hhi : idx < d + k
        · have hblt : Nat.blt idx (d + k) = true := Nat.ble_eq_true_of_le hhi
          rw [if_pos (by simp [hble, hblt]), if_pos ⟨hlo, hhi⟩]
        · have hblt : Nat.blt idx (d + k) = false := by
            cases hc : Nat.blt idx (d + k) with
            | false => rfl
            | true => exact absurd (Nat.le_of_ble_eq_true hc) hhi
          rw [if_neg (by simp [hble, hblt]), if_neg (by omega)]
      · have hble : Nat.ble d idx = false := by
          cases hc : Nat.ble d idx with
          | false => rfl
          | true => exact absurd (Nat.le_of_ble_eq_true hc) hlo
        rw [if_neg (by simp [hble]), if_neg (by omega)]
  | app f a ihf iha =>
    intro c
    unfold abstractRangeGoFO
    by_cases hle : Nat.ble (fvarBoundFO (.app f a)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (abstractRange_eq_self (fvarsBelow_of_fvarRange_le
        (Nat.le_trans (fvarRange_le_fvarBoundDeep _) (Nat.le_of_ble_eq_true hle)))).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.abstractRange, ihf c, iha c]
  | lam ty body m iht ihb =>
    intro c
    unfold abstractRangeGoFO
    by_cases hle : Nat.ble (fvarBoundFO (.lam ty body m)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (abstractRange_eq_self (fvarsBelow_of_fvarRange_le
        (Nat.le_trans (fvarRange_le_fvarBoundDeep _) (Nat.le_of_ble_eq_true hle)))).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.abstractRange, iht c, ihb (c + 1)]
  | forallE ty body m iht ihb =>
    intro c
    unfold abstractRangeGoFO
    by_cases hle : Nat.ble (fvarBoundFO (.forallE ty body m)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (abstractRange_eq_self (fvarsBelow_of_fvarRange_le
        (Nat.le_trans (fvarRange_le_fvarBoundDeep _) (Nat.le_of_ble_eq_true hle)))).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.abstractRange, iht c, ihb (c + 1)]
  | letE ty val body lmeta iht ihv ihb =>
    intro c
    unfold abstractRangeGoFO
    by_cases hle : Nat.ble (fvarBoundFO (.letE ty val body lmeta)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (abstractRange_eq_self (fvarsBelow_of_fvarRange_le
        (Nat.le_trans (fvarRange_le_fvarBoundDeep _) (Nat.le_of_ble_eq_true hle)))).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.abstractRange, iht c, ihv c, ihb (c + 1)]
  | proj s i sub ihs =>
    intro c
    unfold abstractRangeGoFO
    by_cases hle : Nat.ble (fvarBoundFO (.proj s i sub)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (abstractRange_eq_self (fvarsBelow_of_fvarRange_le
        (Nat.le_trans (fvarRange_le_fvarBoundDeep _) (Nat.le_of_ble_eq_true hle)))).symm
    · rw [if_neg hle]; dsimp only; simp only [Expr.abstractRange, ihs c]

@[simp] theorem abstractRangeFO_eq (e : Expr md) (d k c : Nat) :
    abstractRangeFO e d k c = e.abstractRange d k c := by
  unfold abstractRangeFO
  by_cases hk : Nat.beq k 0 = true
  · rw [if_pos hk]
    obtain rfl := Nat.eq_of_beq_eq_true hk
    exact (abstractRange_zero e d c).symm
  · rw [if_neg hk]
    by_cases hle : Nat.ble (fvarBoundFO e) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (abstractRange_eq_self (fvarsBelow_of_fvarRange_le
        (Nat.le_trans (fvarRange_le_fvarBoundDeep _) (Nat.le_of_ble_eq_true hle)))).symm
    · rw [if_neg hle]
      by_cases hk1 : Nat.beq k 1 = true
      · rw [if_pos hk1]
        obtain rfl := Nat.eq_of_beq_eq_true hk1
        rw [abstract1GoFO_eq]
        have h1 : e.abstractRange d 1 c = e.abstract1 d c := by
          rw [show (1 : Nat) = 0 + 1 from rfl, abstractRange_succ, Nat.add_zero, abstractRange_zero]
        exact h1.symm
      · rw [if_neg hk1]
        exact abstractRangeGoFO_eq d k e c

/-! ## Application spine algebra -/

theorem collectAppSpineAcc_eq :
    ∀ (e : Expr md) (acc : List (Expr md)),
      (collectAppSpineAcc e acc).fn = e.getAppFn ∧
      (collectAppSpineAcc e acc).args = e.getAppArgs ++ acc
  | .app f a, acc => by
    obtain ⟨hfn, hargs⟩ := collectAppSpineAcc_eq f (a :: acc)
    refine ⟨hfn, ?_⟩
    simp only [collectAppSpineAcc, hargs, Expr.getAppArgs, List.append_assoc, List.singleton_append]
  | .bvar _, acc | .fvar _ _, acc | .sort _, acc | .const _ _, acc | .lam _ _ _, acc
  | .forallE _ _ _, acc | .letE _ _ _ _, acc | .lit _, acc | .proj _ _ _, acc =>
    ⟨rfl, rfl⟩

theorem collectAppSpineAcc_app_singleton (f a : Expr md) :
    (collectAppSpineAcc f [a]).fn = (Expr.app f a).getAppFn ∧
    (collectAppSpineAcc f [a]).args = (Expr.app f a).getAppArgs := by
  have h := collectAppSpineAcc_eq (Expr.app f a) []
  rw [List.append_nil] at h
  exact h

@[simp] theorem listRevFast_eq (xs : List (Expr md)) :
    listRevFast xs = xs.reverse := by
  unfold listRevFast
  cases xs with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil => rfl
    | cons _ _ => rfl

theorem mkAppN_append_eq (f : Expr md) (xs ys : List (Expr md)) :
    Expr.mkAppN f (xs ++ ys) = Expr.mkAppN (Expr.mkAppN f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, Expr.mkAppN, ih]

/-! ## Fvar-chain telescope closing theorems -/

/-- Reversed list of consecutively opened free variables `[.fvar (d + k - 1) _, ..., .fvar d _]`. -/
@[expose] def IsFvarChain (baseDepth : Nat) : List (Expr md) → Prop
  | [] => True
  | fv :: rest => (∃ ty, fv = .fvar (baseDepth + rest.length) ty) ∧ IsFvarChain baseDepth rest

theorem IsFvarChain.allBVarClosed {baseDepth : Nat} :
    ∀ {fvsRev : List (Expr md)}, IsFvarChain baseDepth fvsRev → allBVarClosedFO fvsRev = true
  | [], _ => rfl
  | _ :: rest, ⟨⟨_, rfl⟩, hrest⟩ => by
    simp only [allBVarClosedFO, bvarBoundFO, exprMetaFO, Nat.beq_refl, Bool.true_and,
      IsFvarChain.allBVarClosed hrest]

theorem IsFvarChain.bvarBound_zero {baseDepth : Nat} {fvsRev : List (Expr md)}
    (hc : IsFvarChain baseDepth fvsRev) : ∀ v ∈ fvsRev, v.bvarBound = 0 :=
  (allBVarClosedFO_iff fvsRev).mp hc.allBVarClosed

theorem IsFvarChain.getElem {baseDepth : Nat} :
    ∀ {fvsRev : List (Expr md)} (_hc : IsFvarChain baseDepth fvsRev) {j : Nat}
      (hj : j < fvsRev.length),
      ∃ ty, fvsRev[j] = .fvar (baseDepth + (fvsRev.length - 1 - j)) ty
  | _ :: rest, ⟨⟨ty, rfl⟩, hrest⟩, 0, _ => by
    refine ⟨ty, ?_⟩
    simp only [List.getElem_cons_zero, List.length_cons]
    rfl
  | _ :: rest, ⟨_, hrest⟩, k + 1, hj => by
    have hk : k < rest.length := by simpa using hj
    obtain ⟨ty, hget⟩ := IsFvarChain.getElem hrest hk
    refine ⟨ty, ?_⟩
    simp only [List.getElem_cons_succ, hget, List.length_cons]
    congr 1; omega

/-- Instantiating by an `IsFvarChain` preserves `Expr.lamPw` structurally
(every replaced `bvar` becomes an `fvar`, whose `lamPw` is `none = (.bvar i).lamPw`). -/
theorem lamPw_instantiateList_fvarChain {baseDepth : Nat} {fvsRev : List (Expr md)}
    (hc : IsFvarChain baseDepth fvsRev) (e : Expr md) (c : Nat) :
    (e.instantiateList fvsRev c).lamPw = e.lamPw := by
  cases e with
  | bvar i =>
    rw [Expr.instantiateList]
    by_cases hic : i < c
    · rw [if_pos hic]
    · rw [if_neg hic]
      by_cases hlt : i - c < fvsRev.length
      · rw [dif_pos hlt]
        obtain ⟨ty, hget⟩ := hc.getElem hlt
        rw [hget, Expr.instantiateList]
        rfl
      · rw [dif_neg hlt]; rfl
  | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ =>
    simp only [Expr.instantiateList, Expr.lamPw]

/-- Opening `e` with a contiguous fvar chain at `baseDepth` and closing with
`abstractRange baseDepth fvsRev.length c` recovers `e` verbatim whenever
`e.fvarRange ≤ baseDepth` and `e.bvarBound ≤ c + fvsRev.length`. -/
theorem abstractRange_instantiateList_fvarChain {baseDepth : Nat} {fvsRev : List (Expr md)}
    (hc : IsFvarChain baseDepth fvsRev) :
    ∀ (e : Expr md) (c : Nat),
      e.fvarRange ≤ baseDepth →
      e.bvarBound ≤ c + fvsRev.length →
      (e.instantiateList fvsRev c).abstractRange baseDepth fvsRev.length c = e := by
  intro e
  induction e with
  | bvar i =>
    intro c _ hbb
    dsimp only [Expr.bvarBound] at hbb
    rw [Expr.instantiateList]
    by_cases hic : i < c
    · rw [if_pos hic]; rfl
    · rw [if_neg hic]
      have hlt : i - c < fvsRev.length := by omega
      rw [dif_pos hlt]
      obtain ⟨ty, hget⟩ := hc.getElem hlt
      rw [hget, Expr.instantiateList, Expr.abstractRange]
      have hin : baseDepth ≤ baseDepth + (fvsRev.length - 1 - (i - c)) ∧
          baseDepth + (fvsRev.length - 1 - (i - c)) < baseDepth + fvsRev.length := by omega
      rw [if_pos hin]
      congr 1; omega
  | fvar idx ty =>
    intro c hfv _
    dsimp only [Expr.fvarRange] at hfv
    rw [Expr.instantiateList, Expr.abstractRange, if_neg (by omega)]
  | sort u => intro c _ _; rw [Expr.instantiateList, Expr.abstractRange]
  | const n us => intro c _ _; rw [Expr.instantiateList, Expr.abstractRange]
  | lit l => intro c _ _; rw [Expr.instantiateList, Expr.abstractRange]
  | app f a ihf iha =>
    intro c hfv hbb
    simp only [Expr.fvarRange, Expr.bvarBound, Nat.max_le] at hfv hbb
    rw [Expr.instantiateList, Expr.abstractRange, ihf c hfv.1 hbb.1, iha c hfv.2 hbb.2]
  | lam ty body m iht ihb =>
    intro c hfv hbb
    simp only [Expr.fvarRange, Expr.bvarBound, Nat.max_le] at hfv hbb
    rw [Expr.instantiateList, Expr.abstractRange, iht c hfv.1 hbb.1, ihb (c + 1) hfv.2 (by omega)]
  | forallE ty body m iht ihb =>
    intro c hfv hbb
    simp only [Expr.fvarRange, Expr.bvarBound, Nat.max_le] at hfv hbb
    rw [Expr.instantiateList, Expr.abstractRange, iht c hfv.1 hbb.1, ihb (c + 1) hfv.2 (by omega)]
  | letE ty val body lmeta iht ihv ihb =>
    intro c hfv hbb
    simp only [Expr.fvarRange, Expr.bvarBound, Nat.max_le] at hfv hbb
    rw [Expr.instantiateList, Expr.abstractRange, iht c hfv.1.1 hbb.1.1, ihv c hfv.1.2 hbb.1.2,
      ihb (c + 1) hfv.2 (by omega)]
  | proj s i sub ihs =>
    intro c hfv hbb
    dsimp only [Expr.fvarRange, Expr.bvarBound] at hfv hbb
    rw [Expr.instantiateList, Expr.abstractRange, ihs c hfv hbb]

/-! ## Zero-walk pre-annotated `Rules.Annot` skip theorem -/

private theorem sizeB_pos : ∀ (e : Expr md), 1 ≤ e.sizeB
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => Nat.le_refl 1
  | .app f _ => by
    have := sizeB_pos f; simp only [Expr.sizeB]; omega
  | .lam ty _ _ | .forallE ty _ _ => by
    have := sizeB_pos ty; simp only [Expr.sizeB]; omega
  | .letE ty _ _ _ => by
    have := sizeB_pos ty; simp only [Expr.sizeB]; omega
  | .proj _ _ sub => by
    have := sizeB_pos sub; simp only [Expr.sizeB]; omega

private theorem hasLetProjFO_app (f a : Expr md) :
    hasLetProjFO (.app f a) = (hasLetProjFO f || hasLetProjFO a) := rfl

private theorem hasLetProjFO_lam (ty body : Expr md) (m : BinderMeta) :
    hasLetProjFO (.lam ty body m) = (hasLetProjFO ty || hasLetProjFO body) := rfl

private theorem hasLetProjFO_forallE (ty body : Expr md) (m : BinderMeta) :
    hasLetProjFO (.forallE ty body m) = (hasLetProjFO ty || hasLetProjFO body) := rfl

private theorem hasLetProjFO_instantiate1_fvar (idx : Nat) (ty : Expr md) :
    ∀ (e : Expr md) (k : Nat),
      hasLetProjFO e = false → hasLetProjFO (e.instantiate1 (.fvar idx ty) k) = false := by
  intro e
  induction e with
  | bvar i =>
    intro k _
    simp only [Expr.instantiate1]
    split
    · rfl
    · split <;> rfl
  | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _; rfl
  | letE _ _ _ _ | proj _ _ _ => intro _ h; exact nomatch h
  | app f a ihf iha =>
    intro k h
    simp only [hasLetProjFO_app, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, hasLetProjFO_app, ihf k h.1, iha k h.2]; rfl
  | lam t b _ iht ihb =>
    intro k h
    simp only [hasLetProjFO_lam, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, hasLetProjFO_lam, iht k h.1, ihb (k + 1) h.2]; rfl
  | forallE t b _ iht ihb =>
    intro k h
    simp only [hasLetProjFO_forallE, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, hasLetProjFO_forallE, iht k h.1, ihb (k + 1) h.2]; rfl

private theorem bvarBound_instantiate1_closed {v : Expr md} (hv : v.bvarBound = 0) :
    ∀ (e : Expr md) (k : Nat), (e.instantiate1 v k).bvarBound ≤ max k (e.bvarBound - 1) := by
  intro e
  induction e with
  | bvar i =>
    intro k
    simp only [Expr.instantiate1, Expr.bvarBound]
    split
    · rw [hv]; omega
    · split
      · simp only [Expr.bvarBound]; omega
      · simp only [Expr.bvarBound]; omega
  | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro k; simp [Expr.instantiate1, Expr.bvarBound]
  | app f a ihf iha =>
    intro k
    have hf := ihf k
    have ha := iha k
    simp only [Expr.instantiate1, Expr.bvarBound] at *
    omega
  | lam ty b _ iht ihb | forallE ty b _ iht ihb =>
    intro k
    have ht := iht k
    have hb := ihb (k + 1)
    simp only [Expr.instantiate1, Expr.bvarBound] at *
    omega
  | letE ty val b _ iht ihv ihb =>
    intro k
    have ht := iht k
    have hv' := ihv k
    have hb := ihb (k + 1)
    simp only [Expr.instantiate1, Expr.bvarBound] at *
    omega
  | proj _ _ sub ihs =>
    intro k
    exact ihs k

private theorem fvarRange_instantiate1_le {v : Expr md} {d' : Nat} (hv : v.fvarRange ≤ d') :
    ∀ (e : Expr md) (k : Nat), e.fvarRange ≤ d' → (e.instantiate1 v k).fvarRange ≤ d' := by
  intro e
  induction e with
  | bvar i =>
    intro k _
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> simp [Expr.fvarRange]
  | fvar _ _ | sort _ | const _ _ | lit _ => intro _ h; exact h
  | app f a ihf iha =>
    intro k h
    simp only [Expr.fvarRange, Nat.max_le] at h
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
    exact ⟨ihf k h.1, iha k h.2⟩
  | lam ty b _ iht ihb | forallE ty b _ iht ihb =>
    intro k h
    simp only [Expr.fvarRange, Nat.max_le] at h
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | letE ty val b _ iht ihv ihb =>
    intro k h
    simp only [Expr.fvarRange, Nat.max_le] at h
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
    exact ⟨⟨iht k h.1.1, ihv k h.1.2⟩, ihb (k + 1) h.2⟩
  | proj _ _ sub ihs =>
    intro k h; exact ihs k h

private theorem annot_self_of_noLetProj_aux :
    ∀ (n : Nat) (e : Expr md) (d : Nat),
      e.sizeB ≤ n →
      hasLetProjFO e = false →
      e.bvarBound = 0 →
      e.fvarRange ≤ d →
      Rules.Annot d e e
  | 0, e, _, hsz, _, _, _ => by
    have := sizeB_pos e; omega
  | n + 1, e, d, hsz, hlp, hbb, hfv => by
    cases e with
    | bvar i => dsimp only [Expr.bvarBound] at hbb; omega
    | fvar idx ty => dsimp only [Expr.fvarRange] at hfv; exact .fvar (by omega)
    | sort _ => exact .sort
    | const _ _ => exact .const
    | lit _ => exact .lit
    | letE _ _ _ _ => exact nomatch hlp
    | proj _ _ _ => exact nomatch hlp
    | app f a =>
      simp only [hasLetProjFO_app, Bool.or_eq_false_iff] at hlp
      simp only [Expr.bvarBound, Nat.max_eq_zero_iff] at hbb
      simp only [Expr.fvarRange, Nat.max_le] at hfv
      have hsf := sizeB_pos f
      have hsa := sizeB_pos a
      dsimp only [Expr.sizeB] at hsz
      exact .app
        (annot_self_of_noLetProj_aux n f d (by omega) hlp.1 hbb.1 hfv.1)
        (annot_self_of_noLetProj_aux n a d (by omega) hlp.2 hbb.2 hfv.2)
    | forallE ty body mb =>
      simp only [hasLetProjFO_forallE, Bool.or_eq_false_iff] at hlp
      simp only [Expr.bvarBound, Nat.max_eq_zero_iff] at hbb
      simp only [Expr.fvarRange, Nat.max_le] at hfv
      have hst := sizeB_pos ty
      have hsb := sizeB_pos body
      dsimp only [Expr.sizeB] at hsz
      have hty := annot_self_of_noLetProj_aux n ty d (by omega) hlp.1 hbb.1 hfv.1
      have hszB : (body.instantiate1 (.fvar d ty) 0).sizeB ≤ n := by
        rw [Expr.sizeB_instantiate1 (.fvar d ty) rfl body 0]; omega
      have hlpB := hasLetProjFO_instantiate1_fvar d ty body 0 hlp.2
      have hbbB : (body.instantiate1 (.fvar d ty) 0).bvarBound = 0 := by
        have hle := bvarBound_instantiate1_closed (v := Expr.fvar d ty) rfl body 0
        omega
      have hfvB : (body.instantiate1 (.fvar d ty) 0).fvarRange ≤ d + 1 :=
        fvarRange_instantiate1_le (d' := d + 1) (Nat.le_refl _) body 0 (by omega)
      have hbody := annot_self_of_noLetProj_aux n (body.instantiate1 (.fvar d ty) 0) (d + 1)
        hszB hlpB hbbB hfvB
      have hclose : (body.instantiate1 (.fvar d ty) 0).abstract1 d 0 = body := by
        have hchain : IsFvarChain d ([Expr.fvar d ty] : List (Expr md)) := ⟨⟨ty, rfl⟩, trivial⟩
        have h := abstractRange_instantiateList_fvarChain hchain body 0 hfv.2 (by simp; omega)
        simpa [Expr.instantiateList_cons, Expr.instantiateList_nil, abstractRange_succ,
          abstractRange_zero] using h
      have hmb : ({ mb with pw := mb.pw } : BinderMeta) = mb := by cases mb; rfl
      have hr := Rules.Annot.forallE (mb := mb) (pw := mb.pw) hty hbody
      rwa [hclose, hmb] at hr
    | lam ty body mb =>
      simp only [hasLetProjFO_lam, Bool.or_eq_false_iff] at hlp
      simp only [Expr.bvarBound, Nat.max_eq_zero_iff] at hbb
      simp only [Expr.fvarRange, Nat.max_le] at hfv
      have hst := sizeB_pos ty
      have hsb := sizeB_pos body
      dsimp only [Expr.sizeB] at hsz
      have hty := annot_self_of_noLetProj_aux n ty d (by omega) hlp.1 hbb.1 hfv.1
      have hszB : (body.instantiate1 (.fvar d ty) 0).sizeB ≤ n := by
        rw [Expr.sizeB_instantiate1 (.fvar d ty) rfl body 0]; omega
      have hlpB := hasLetProjFO_instantiate1_fvar d ty body 0 hlp.2
      have hbbB : (body.instantiate1 (.fvar d ty) 0).bvarBound = 0 := by
        have hle := bvarBound_instantiate1_closed (v := Expr.fvar d ty) rfl body 0
        omega
      have hfvB : (body.instantiate1 (.fvar d ty) 0).fvarRange ≤ d + 1 :=
        fvarRange_instantiate1_le (d' := d + 1) (Nat.le_refl _) body 0 (by omega)
      have hbody := annot_self_of_noLetProj_aux n (body.instantiate1 (.fvar d ty) 0) (d + 1)
        hszB hlpB hbbB hfvB
      have hclose : (body.instantiate1 (.fvar d ty) 0).abstract1 d 0 = body := by
        have hchain : IsFvarChain d ([Expr.fvar d ty] : List (Expr md)) := ⟨⟨ty, rfl⟩, trivial⟩
        have h := abstractRange_instantiateList_fvarChain hchain body 0 hfv.2 (by simp; omega)
        simpa [Expr.instantiateList_cons, Expr.instantiateList_nil, abstractRange_succ,
          abstractRange_zero] using h
      have hmb : ({ mb with pw := mb.pw } : BinderMeta) = mb := by cases mb; rfl
      have hr := Rules.Annot.lam (mb := mb) (pw := mb.pw) hty hbody
      rwa [hclose, hmb] at hr

/-- Any let/proj-free, bvar-closed expression with all fvars below `d` satisfies
`Rules.Annot d e e` directly (justifying the O(1) `annotateFast` skip). -/
theorem annot_self_of_noLetProj {e : Expr md} {d : Nat}
    (hlp : hasLetProjFO e = false) (hbb : e.bvarBound = 0) (hfv : e.fvarRange ≤ d) :
    Rules.Annot d e e :=
  annot_self_of_noLetProj_aux e.sizeB e d (Nat.le_refl _) hlp hbb hfv

private theorem hasLetFO_app (f a : Expr md) :
    hasLetFO (.app f a) = (hasLetFO f || hasLetFO a) := rfl

private theorem hasLetFO_lam (ty body : Expr md) (m : BinderMeta) :
    hasLetFO (.lam ty body m) = (hasLetFO ty || hasLetFO body) := rfl

private theorem hasLetFO_forallE (ty body : Expr md) (m : BinderMeta) :
    hasLetFO (.forallE ty body m) = (hasLetFO ty || hasLetFO body) := rfl

private theorem hasLetFO_proj (sn : Key md) (i : Nat) (sub : Expr md) :
    hasLetFO (.proj sn i sub) = hasLetFO sub := rfl

private theorem hasLetFO_instantiate1_fvar (idx : Nat) (ty : Expr md) :
    ∀ (e : Expr md) (k : Nat),
      hasLetFO e = false → hasLetFO (e.instantiate1 (.fvar idx ty) k) = false := by
  intro e
  induction e with
  | bvar i =>
    intro k _
    simp only [Expr.instantiate1]
    split
    · rfl
    · split <;> rfl
  | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _; rfl
  | letE _ _ _ _ => intro _ h; exact nomatch h
  | proj _ _ sub ihs =>
    intro k h; exact ihs k h
  | app f a ihf iha =>
    intro k h
    simp only [hasLetFO_app, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, hasLetFO_app, ihf k h.1, iha k h.2]; rfl
  | lam t b _ iht ihb =>
    intro k h
    simp only [hasLetFO_lam, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, hasLetFO_lam, iht k h.1, ihb (k + 1) h.2]; rfl
  | forallE t b _ iht ihb =>
    intro k h
    simp only [hasLetFO_forallE, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, hasLetFO_forallE, iht k h.1, ihb (k + 1) h.2]; rfl

private theorem annot_self_of_noLet_aux :
    ∀ (n : Nat) (e : Expr md) (d : Nat),
      e.sizeB ≤ n →
      hasLetFO e = false →
      e.bvarBound = 0 →
      e.fvarRange ≤ d →
      Rules.Annot d e e
  | 0, e, _, hsz, _, _, _ => by
    have := sizeB_pos e; omega
  | n + 1, e, d, hsz, hlp, hbb, hfv => by
    cases e with
    | bvar i => dsimp only [Expr.bvarBound] at hbb; omega
    | fvar idx ty => dsimp only [Expr.fvarRange] at hfv; exact .fvar (by omega)
    | sort _ => exact .sort
    | const _ _ => exact .const
    | lit _ => exact .lit
    | letE _ _ _ _ => exact nomatch hlp
    | proj _ _ sub =>
      rw [hasLetFO_proj] at hlp
      have hss := sizeB_pos sub
      dsimp only [Expr.sizeB] at hsz
      exact .proj (annot_self_of_noLet_aux n sub d (by omega) hlp hbb hfv)
    | app f a =>
      simp only [hasLetFO_app, Bool.or_eq_false_iff] at hlp
      simp only [Expr.bvarBound, Nat.max_eq_zero_iff] at hbb
      simp only [Expr.fvarRange, Nat.max_le] at hfv
      have hsf := sizeB_pos f
      have hsa := sizeB_pos a
      dsimp only [Expr.sizeB] at hsz
      exact .app
        (annot_self_of_noLet_aux n f d (by omega) hlp.1 hbb.1 hfv.1)
        (annot_self_of_noLet_aux n a d (by omega) hlp.2 hbb.2 hfv.2)
    | forallE ty body mb =>
      simp only [hasLetFO_forallE, Bool.or_eq_false_iff] at hlp
      simp only [Expr.bvarBound, Nat.max_eq_zero_iff] at hbb
      simp only [Expr.fvarRange, Nat.max_le] at hfv
      have hst := sizeB_pos ty
      have hsb := sizeB_pos body
      dsimp only [Expr.sizeB] at hsz
      have hty := annot_self_of_noLet_aux n ty d (by omega) hlp.1 hbb.1 hfv.1
      have hszB : (body.instantiate1 (.fvar d ty) 0).sizeB ≤ n := by
        rw [Expr.sizeB_instantiate1 (.fvar d ty) rfl body 0]; omega
      have hlpB := hasLetFO_instantiate1_fvar d ty body 0 hlp.2
      have hbbB : (body.instantiate1 (.fvar d ty) 0).bvarBound = 0 := by
        have hle := bvarBound_instantiate1_closed (v := Expr.fvar d ty) rfl body 0
        omega
      have hfvB : (body.instantiate1 (.fvar d ty) 0).fvarRange ≤ d + 1 :=
        fvarRange_instantiate1_le (d' := d + 1) (Nat.le_refl _) body 0 (by omega)
      have hbody := annot_self_of_noLet_aux n (body.instantiate1 (.fvar d ty) 0) (d + 1)
        hszB hlpB hbbB hfvB
      have hclose : (body.instantiate1 (.fvar d ty) 0).abstract1 d 0 = body := by
        have hchain : IsFvarChain d ([Expr.fvar d ty] : List (Expr md)) := ⟨⟨ty, rfl⟩, trivial⟩
        have h := abstractRange_instantiateList_fvarChain hchain body 0 hfv.2 (by simp; omega)
        simpa [Expr.instantiateList_cons, Expr.instantiateList_nil, abstractRange_succ,
          abstractRange_zero] using h
      have hmb : ({ mb with pw := mb.pw } : BinderMeta) = mb := by cases mb; rfl
      have hr := Rules.Annot.forallE (mb := mb) (pw := mb.pw) hty hbody
      rwa [hclose, hmb] at hr
    | lam ty body mb =>
      simp only [hasLetFO_lam, Bool.or_eq_false_iff] at hlp
      simp only [Expr.bvarBound, Nat.max_eq_zero_iff] at hbb
      simp only [Expr.fvarRange, Nat.max_le] at hfv
      have hst := sizeB_pos ty
      have hsb := sizeB_pos body
      dsimp only [Expr.sizeB] at hsz
      have hty := annot_self_of_noLet_aux n ty d (by omega) hlp.1 hbb.1 hfv.1
      have hszB : (body.instantiate1 (.fvar d ty) 0).sizeB ≤ n := by
        rw [Expr.sizeB_instantiate1 (.fvar d ty) rfl body 0]; omega
      have hlpB := hasLetFO_instantiate1_fvar d ty body 0 hlp.2
      have hbbB : (body.instantiate1 (.fvar d ty) 0).bvarBound = 0 := by
        have hle := bvarBound_instantiate1_closed (v := Expr.fvar d ty) rfl body 0
        omega
      have hfvB : (body.instantiate1 (.fvar d ty) 0).fvarRange ≤ d + 1 :=
        fvarRange_instantiate1_le (d' := d + 1) (Nat.le_refl _) body 0 (by omega)
      have hbody := annot_self_of_noLet_aux n (body.instantiate1 (.fvar d ty) 0) (d + 1)
        hszB hlpB hbbB hfvB
      have hclose : (body.instantiate1 (.fvar d ty) 0).abstract1 d 0 = body := by
        have hchain : IsFvarChain d ([Expr.fvar d ty] : List (Expr md)) := ⟨⟨ty, rfl⟩, trivial⟩
        have h := abstractRange_instantiateList_fvarChain hchain body 0 hfv.2 (by simp; omega)
        simpa [Expr.instantiateList_cons, Expr.instantiateList_nil, abstractRange_succ,
          abstractRange_zero] using h
      have hmb : ({ mb with pw := mb.pw } : BinderMeta) = mb := by cases mb; rfl
      have hr := Rules.Annot.lam (mb := mb) (pw := mb.pw) hty hbody
      rwa [hclose, hmb] at hr

/-- Any let-free, bvar-closed expression with all fvars below `d` satisfies
`Rules.Annot d e e` directly: `Rules.Annot.proj` leaves the structure name free, so
projections need no annotation-time check (justifying the O(1) `annotateFast` skip). -/
theorem annot_self_of_noLet {e : Expr md} {d : Nat}
    (hlp : hasLetFO e = false) (hbb : e.bvarBound = 0) (hfv : e.fvarRange ≤ d) :
    Rules.Annot d e e :=
  annot_self_of_noLet_aux e.sizeB e d (Nat.le_refl _) hlp hbb hfv

end Ix.Kernel
