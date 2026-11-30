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

@[simp] theorem bvarBoundFO_eq : ∀ (e : Expr md), bvarBoundFO e = e.bvarBound
  | .bvar _ => rfl
  | .fvar _ _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .lit _ => rfl
  | .app f a => by
    simp only [bvarBoundFO, Expr.bvarBound, natMaxFO_eq, bvarBoundFO_eq f, bvarBoundFO_eq a]
  | .lam ty body _ => by
    simp only [bvarBoundFO, Expr.bvarBound, natMaxFO_eq, bvarBoundFO_eq ty, bvarBoundFO_eq body]
  | .forallE ty body _ => by
    simp only [bvarBoundFO, Expr.bvarBound, natMaxFO_eq, bvarBoundFO_eq ty, bvarBoundFO_eq body]
  | .letE ty val body _ => by
    simp only [bvarBoundFO, Expr.bvarBound, natMaxFO_eq, bvarBoundFO_eq ty, bvarBoundFO_eq val,
      bvarBoundFO_eq body]
  | .proj _ _ sub => bvarBoundFO_eq sub

@[simp] theorem looseBVarsBoundedFO_eq (k : Nat) (e : Expr md) :
    looseBVarsBoundedFO k e = e.looseBVarsBounded k := by
  unfold looseBVarsBoundedFO
  rw [bvarBoundFO_eq, Bool.eq_iff_iff, Expr.looseBVarsBounded_iff]
  exact ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

@[simp] theorem fvarBoundFO_eq : ∀ (e : Expr md), fvarBoundFO e = e.fvarRange
  | .fvar _ _ => rfl
  | .bvar _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .lit _ => rfl
  | .app f a => by
    simp only [fvarBoundFO, Expr.fvarRange, natMaxFO_eq, fvarBoundFO_eq f, fvarBoundFO_eq a]
  | .lam ty body _ => by
    simp only [fvarBoundFO, Expr.fvarRange, natMaxFO_eq, fvarBoundFO_eq ty, fvarBoundFO_eq body]
  | .forallE ty body _ => by
    simp only [fvarBoundFO, Expr.fvarRange, natMaxFO_eq, fvarBoundFO_eq ty, fvarBoundFO_eq body]
  | .letE ty val body _ => by
    simp only [fvarBoundFO, Expr.fvarRange, natMaxFO_eq, fvarBoundFO_eq ty, fvarBoundFO_eq val,
      fvarBoundFO_eq body]
  | .proj _ _ sub => fvarBoundFO_eq sub

@[simp] theorem hasFvarFO_eq (e : Expr md) : hasFvarFO e = e.hasFvar := by
  unfold hasFvarFO
  rw [fvarBoundFO_eq, natBeq_eq_beq, ← Expr.fvarRange_bne_zero]
  rfl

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

@[simp] theorem exprHasLevelParamFO_eq :
    ∀ (e : Expr md), exprHasLevelParamFO e = e.hasLevelParam
  | .bvar _ => rfl
  | .lit _ => rfl
  | .sort u => levelHasParamFO_eq u
  | .const _ us => levelListHasParamFO_eq us
  | .fvar _ ty => exprHasLevelParamFO_eq ty
  | .app f a => by
    simp only [exprHasLevelParamFO, Expr.hasLevelParam, exprHasLevelParamFO_eq f,
      exprHasLevelParamFO_eq a]
  | .lam ty body _ => by
    simp only [exprHasLevelParamFO, Expr.hasLevelParam, exprHasLevelParamFO_eq ty,
      exprHasLevelParamFO_eq body]
  | .forallE ty body _ => by
    simp only [exprHasLevelParamFO, Expr.hasLevelParam, exprHasLevelParamFO_eq ty,
      exprHasLevelParamFO_eq body]
  | .letE ty val body _ => by
    simp only [exprHasLevelParamFO, Expr.hasLevelParam, exprHasLevelParamFO_eq ty,
      exprHasLevelParamFO_eq val, exprHasLevelParamFO_eq body]
  | .proj _ _ sub => exprHasLevelParamFO_eq sub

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

@[simp] theorem instantiate1GoFO_eq (v : Expr md) :
    ∀ (e : Expr md) (d : Nat), instantiate1GoFO v d e = e.instantiate1 v d := by
  intro e
  induction e with
  | bvar i =>
    intro d
    unfold instantiate1GoFO
    rw [bvarBoundFO_eq]
    by_cases hle : Nat.ble (Expr.bvar i : Expr md).bvarBound d = true
    · rw [if_pos hle]
      exact (Expr.instantiate1_of_bvarBound_le (.bvar i) v d (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]
      have hgt : d < i + 1 := by
        have hnot : ¬ (i + 1 ≤ d) := fun h => hle (Nat.ble_eq_true_of_le h)
        omega
      simp only [Expr.instantiate1]
      by_cases heq : i = d
      · subst heq
        simp [natBeq_eq_beq]
      · have hne : Nat.beq i d = false := by
          rw [natBeq_eq_beq]; exact beq_false_of_ne heq
        rw [if_neg (by simp [hne]), if_neg heq, if_pos (by omega)]
  | fvar idx ty =>
    intro d; unfold instantiate1GoFO; simp [bvarBoundFO, Expr.instantiate1]
  | sort u =>
    intro d; unfold instantiate1GoFO; simp [bvarBoundFO, Expr.instantiate1]
  | const n us =>
    intro d; unfold instantiate1GoFO; simp [bvarBoundFO, Expr.instantiate1]
  | lit l =>
    intro d; unfold instantiate1GoFO; simp [bvarBoundFO, Expr.instantiate1]
  | app f a ihf iha =>
    intro d
    unfold instantiate1GoFO
    by_cases hle : Nat.ble (bvarBoundFO (.app f a)) d = true
    · rw [if_pos hle]
      rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1_of_bvarBound_le (.app f a) v d (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]
      simp only [Expr.instantiate1, ihf d, iha d]
  | lam ty body m iht ihb =>
    intro d
    unfold instantiate1GoFO
    by_cases hle : Nat.ble (bvarBoundFO (.lam ty body m)) d = true
    · rw [if_pos hle]
      rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1_of_bvarBound_le (.lam ty body m) v d (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]
      simp only [Expr.instantiate1, iht d, ihb (d + 1)]
  | forallE ty body m iht ihb =>
    intro d
    unfold instantiate1GoFO
    by_cases hle : Nat.ble (bvarBoundFO (.forallE ty body m)) d = true
    · rw [if_pos hle]
      rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1_of_bvarBound_le (.forallE ty body m) v d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]
      simp only [Expr.instantiate1, iht d, ihb (d + 1)]
  | letE ty val body lmeta iht ihv ihb =>
    intro d
    unfold instantiate1GoFO
    by_cases hle : Nat.ble (bvarBoundFO (.letE ty val body lmeta)) d = true
    · rw [if_pos hle]
      rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1_of_bvarBound_le (.letE ty val body lmeta) v d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]
      simp only [Expr.instantiate1, iht d, ihv d, ihb (d + 1)]
  | proj s i sub ihs =>
    intro d
    unfold instantiate1GoFO
    by_cases hle : Nat.ble (bvarBoundFO (.proj s i sub)) d = true
    · rw [if_pos hle]
      rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1_of_bvarBound_le (.proj s i sub) v d (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]
      simp only [Expr.instantiate1, ihs d]

@[simp] theorem instantiate1FO_eq (e v : Expr md) (d : Nat) :
    instantiate1FO e v d = e.instantiate1 v d :=
  instantiate1GoFO_eq v e d

theorem listNthExpr?_eq_getElem? :
    ∀ (vs : List (Expr md)) (i : Nat), listNthExpr? vs i = vs[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => listNthExpr?_eq_getElem? xs k

theorem instantiateListClosedGoFO_eq {vs : List (Expr md)}
    (hvs : ∀ v ∈ vs, v.bvarBound = 0) :
    ∀ (e : Expr md) (d : Nat),
      instantiateListClosedGoFO vs vs.length d e = e.instantiateList vs d := by
  intro e
  induction e with
  | bvar i =>
    intro d
    unfold instantiateListClosedGoFO
    rw [bvarBoundFO_eq]
    by_cases hle : Nat.ble (Expr.bvar i : Expr md).bvarBound d = true
    · rw [if_pos hle]
      exact (Expr.instantiateList_of_bvarBound_le (.bvar i) vs d (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]
      dsimp only
      have hge : d ≤ i := by
        have hnot : ¬ (i + 1 ≤ d) := fun h => hle (Nat.ble_eq_true_of_le h)
        omega
      rw [listNthExpr?_eq_getElem?, Expr.instantiateList, if_neg (by omega)]
      by_cases hlt : i - d < vs.length
      · rw [dif_pos hlt, List.getElem?_eq_getElem hlt]
        have hmem : vs[i - d] ∈ vs := List.getElem_mem hlt
        have hbb : vs[i - d].bvarBound ≤ d := by rw [hvs _ hmem]; omega
        exact (Expr.instantiateList_of_bvarBound_le vs[i - d] (vs.take (i - d)) d hbb).symm
      · rw [dif_neg hlt, List.getElem?_eq_none (by omega)]
  | fvar idx ty =>
    intro d; unfold instantiateListClosedGoFO; simp [bvarBoundFO, Expr.instantiateList]
  | sort u =>
    intro d; unfold instantiateListClosedGoFO; simp [bvarBoundFO, Expr.instantiateList]
  | const n us =>
    intro d; unfold instantiateListClosedGoFO; simp [bvarBoundFO, Expr.instantiateList]
  | lit l =>
    intro d; unfold instantiateListClosedGoFO; simp [bvarBoundFO, Expr.instantiateList]
  | app f a ihf iha =>
    intro d
    unfold instantiateListClosedGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.app f a)) d = true
    · rw [if_pos hle]
      rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le (.app f a) vs d (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; rw [Expr.instantiateList, ihf d, iha d]
  | lam ty body m iht ihb =>
    intro d
    unfold instantiateListClosedGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.lam ty body m)) d = true
    · rw [if_pos hle]
      rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le (.lam ty body m) vs d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; rw [Expr.instantiateList, iht d, ihb (d + 1)]
  | forallE ty body m iht ihb =>
    intro d
    unfold instantiateListClosedGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.forallE ty body m)) d = true
    · rw [if_pos hle]
      rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le (.forallE ty body m) vs d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; rw [Expr.instantiateList, iht d, ihb (d + 1)]
  | letE ty val body lmeta iht ihv ihb =>
    intro d
    unfold instantiateListClosedGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.letE ty val body lmeta)) d = true
    · rw [if_pos hle]
      rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le (.letE ty val body lmeta) vs d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; rw [Expr.instantiateList, iht d, ihv d, ihb (d + 1)]
  | proj s i sub ihs =>
    intro d
    unfold instantiateListClosedGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.proj s i sub)) d = true
    · rw [if_pos hle]
      rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le (.proj s i sub) vs d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; dsimp only; rw [Expr.instantiateList, ihs d]

theorem instantiateListClosedFO_eq (e : Expr md) (vs : List (Expr md))
    (hvs : allBVarClosedFO vs = true) (d : Nat) :
    instantiateListClosedFO e vs d = e.instantiateList vs d := by
  unfold instantiateListClosedFO
  cases vs with
  | nil => exact (Expr.instantiateList_nil e d).symm
  | cons v rest =>
    by_cases hle : Nat.ble (bvarBoundFO e) d = true
    · rw [if_pos hle]
      rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiateList_of_bvarBound_le e (v :: rest) d (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]
      exact instantiateListClosedGoFO_eq ((allBVarClosedFO_iff _).mp hvs) e d

@[simp] theorem liftLooseBVarsGoFO_eq (amount : Nat) :
    ∀ (e : Expr md) (c : Nat), liftLooseBVarsGoFO amount c e = Expr.liftLooseBVars amount c e := by
  intro e
  induction e with
  | bvar i =>
    intro c
    unfold liftLooseBVarsGoFO
    rw [bvarBoundFO_eq]
    by_cases hle : Nat.ble (Expr.bvar i : Expr md).bvarBound c = true
    · rw [if_pos hle]
      exact (Expr.liftLooseBVars_of_bvarBound_le (.bvar i) amount c
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]
      have hge : i ≥ c := by
        have hnot : ¬ (i + 1 ≤ c) := fun h => hle (Nat.ble_eq_true_of_le h)
        omega
      simp [Expr.liftLooseBVars, hge]
  | fvar idx ty =>
    intro c; unfold liftLooseBVarsGoFO; simp [bvarBoundFO, Expr.liftLooseBVars]
  | sort u =>
    intro c; unfold liftLooseBVarsGoFO; simp [bvarBoundFO, Expr.liftLooseBVars]
  | const n us =>
    intro c; unfold liftLooseBVarsGoFO; simp [bvarBoundFO, Expr.liftLooseBVars]
  | lit l =>
    intro c; unfold liftLooseBVarsGoFO; simp [bvarBoundFO, Expr.liftLooseBVars]
  | app f a ihf iha =>
    intro c
    unfold liftLooseBVarsGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.app f a)) c = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.liftLooseBVars_of_bvarBound_le (.app f a) amount c
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; simp only [Expr.liftLooseBVars, ihf c, iha c]
  | lam ty body m iht ihb =>
    intro c
    unfold liftLooseBVarsGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.lam ty body m)) c = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.liftLooseBVars_of_bvarBound_le (.lam ty body m) amount c
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; simp only [Expr.liftLooseBVars, iht c, ihb (c + 1)]
  | forallE ty body m iht ihb =>
    intro c
    unfold liftLooseBVarsGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.forallE ty body m)) c = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.liftLooseBVars_of_bvarBound_le (.forallE ty body m) amount c
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; simp only [Expr.liftLooseBVars, iht c, ihb (c + 1)]
  | letE ty val body lmeta iht ihv ihb =>
    intro c
    unfold liftLooseBVarsGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.letE ty val body lmeta)) c = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.liftLooseBVars_of_bvarBound_le (.letE ty val body lmeta) amount c
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; simp only [Expr.liftLooseBVars, iht c, ihv c, ihb (c + 1)]
  | proj s i sub ihs =>
    intro c
    unfold liftLooseBVarsGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.proj s i sub)) c = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.liftLooseBVars_of_bvarBound_le (.proj s i sub) amount c
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; simp only [Expr.liftLooseBVars, ihs c]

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
    exact liftLooseBVarsGoFO_eq amount e c

@[simp] theorem instantiate1LiftGoFO_eq (v : Expr md) :
    ∀ (e : Expr md) (d : Nat), instantiate1LiftGoFO v d e = e.instantiate1Lift v d := by
  intro e
  induction e with
  | bvar i =>
    intro d
    unfold instantiate1LiftGoFO
    rw [bvarBoundFO_eq]
    by_cases hle : Nat.ble (Expr.bvar i : Expr md).bvarBound d = true
    · rw [if_pos hle]
      exact (Expr.instantiate1Lift_of_bvarBound_le (.bvar i) v d (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]
      have hgt : d < i + 1 := by
        have hnot : ¬ (i + 1 ≤ d) := fun h => hle (Nat.ble_eq_true_of_le h)
        omega
      simp only [Expr.instantiate1Lift, liftLooseBVarsFO_eq]
      by_cases heq : i = d
      · subst heq; simp [natBeq_eq_beq]
      · have hne : Nat.beq i d = false := by
          rw [natBeq_eq_beq]; exact beq_false_of_ne heq
        rw [if_neg (by simp [hne]), if_neg heq, if_pos (by omega)]
  | fvar idx ty =>
    intro d; unfold instantiate1LiftGoFO; simp [bvarBoundFO, Expr.instantiate1Lift]
  | sort u =>
    intro d; unfold instantiate1LiftGoFO; simp [bvarBoundFO, Expr.instantiate1Lift]
  | const n us =>
    intro d; unfold instantiate1LiftGoFO; simp [bvarBoundFO, Expr.instantiate1Lift]
  | lit l =>
    intro d; unfold instantiate1LiftGoFO; simp [bvarBoundFO, Expr.instantiate1Lift]
  | app f a ihf iha =>
    intro d
    unfold instantiate1LiftGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.app f a)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1Lift_of_bvarBound_le (.app f a) v d (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; simp only [Expr.instantiate1Lift, ihf d, iha d]
  | lam ty body m iht ihb =>
    intro d
    unfold instantiate1LiftGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.lam ty body m)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1Lift_of_bvarBound_le (.lam ty body m) v d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; simp only [Expr.instantiate1Lift, iht d, ihb (d + 1)]
  | forallE ty body m iht ihb =>
    intro d
    unfold instantiate1LiftGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.forallE ty body m)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1Lift_of_bvarBound_le (.forallE ty body m) v d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; simp only [Expr.instantiate1Lift, iht d, ihb (d + 1)]
  | letE ty val body lmeta iht ihv ihb =>
    intro d
    unfold instantiate1LiftGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.letE ty val body lmeta)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1Lift_of_bvarBound_le (.letE ty val body lmeta) v d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; simp only [Expr.instantiate1Lift, iht d, ihv d, ihb (d + 1)]
  | proj s i sub ihs =>
    intro d
    unfold instantiate1LiftGoFO
    by_cases hle : Nat.ble (bvarBoundFO (.proj s i sub)) d = true
    · rw [if_pos hle]; rw [bvarBoundFO_eq] at hle
      exact (Expr.instantiate1Lift_of_bvarBound_le (.proj s i sub) v d
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; simp only [Expr.instantiate1Lift, ihs d]

@[simp] theorem instantiate1LiftFO_eq (e v : Expr md) (d : Nat) :
    instantiate1LiftFO e v d = e.instantiate1Lift v d :=
  instantiate1LiftGoFO_eq v e d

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
  | bvar i => intro k; unfold abstract1GoFO; simp [fvarBoundFO, Expr.abstract1]
  | sort u => intro k; unfold abstract1GoFO; simp [fvarBoundFO, Expr.abstract1]
  | const n us => intro k; unfold abstract1GoFO; simp [fvarBoundFO, Expr.abstract1]
  | lit l => intro k; unfold abstract1GoFO; simp [fvarBoundFO, Expr.abstract1]
  | fvar idx ty =>
    intro k
    unfold abstract1GoFO
    rw [fvarBoundFO_eq]
    by_cases hle : Nat.ble (Expr.fvar idx ty : Expr md).fvarRange d = true
    · rw [if_pos hle]
      exact (Expr.abstract1_of_fvarRange_le (.fvar idx ty) d k (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]
      simp only [Expr.abstract1, natBeq_eq_beq]
      by_cases heq : idx = d
      · subst heq; simp
      · simp [heq]
  | app f a ihf iha =>
    intro k
    unfold abstract1GoFO
    by_cases hle : Nat.ble (fvarBoundFO (.app f a)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (Expr.abstract1_of_fvarRange_le (.app f a) d k (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; simp only [Expr.abstract1, ihf k, iha k]
  | lam ty body m iht ihb =>
    intro k
    unfold abstract1GoFO
    by_cases hle : Nat.ble (fvarBoundFO (.lam ty body m)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (Expr.abstract1_of_fvarRange_le (.lam ty body m) d k (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; simp only [Expr.abstract1, iht k, ihb (k + 1)]
  | forallE ty body m iht ihb =>
    intro k
    unfold abstract1GoFO
    by_cases hle : Nat.ble (fvarBoundFO (.forallE ty body m)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (Expr.abstract1_of_fvarRange_le (.forallE ty body m) d k
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; simp only [Expr.abstract1, iht k, ihb (k + 1)]
  | letE ty val body lmeta iht ihv ihb =>
    intro k
    unfold abstract1GoFO
    by_cases hle : Nat.ble (fvarBoundFO (.letE ty val body lmeta)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (Expr.abstract1_of_fvarRange_le (.letE ty val body lmeta) d k
        (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; simp only [Expr.abstract1, iht k, ihv k, ihb (k + 1)]
  | proj s i sub ihs =>
    intro k
    unfold abstract1GoFO
    by_cases hle : Nat.ble (fvarBoundFO (.proj s i sub)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (Expr.abstract1_of_fvarRange_le (.proj s i sub) d k (Nat.le_of_ble_eq_true hle)).symm
    · rw [if_neg hle]; simp only [Expr.abstract1, ihs k]

@[simp] theorem abstract1FO_eq (e : Expr md) (d k : Nat) :
    abstract1FO e d k = e.abstract1 d k :=
  abstract1GoFO_eq d e k

private theorem fvarsBelow_of_fvarRange_le {d : Nat} :
    ∀ {e : Expr md}, e.fvarRange ≤ d → e.fvarsBelow d := by
  intro e
  induction e <;> intro h <;> simp_all [Expr.fvarRange, Expr.fvarsBelow, Nat.max_le] <;> omega

@[simp] theorem abstractRangeGoFO_eq (d k : Nat) :
    ∀ (e : Expr md) (c : Nat), abstractRangeGoFO d (d + k) c e = e.abstractRange d k c := by
  intro e
  induction e with
  | bvar i => intro c; unfold abstractRangeGoFO; simp [fvarBoundFO, Expr.abstractRange]
  | sort u => intro c; unfold abstractRangeGoFO; simp [fvarBoundFO, Expr.abstractRange]
  | const n us => intro c; unfold abstractRangeGoFO; simp [fvarBoundFO, Expr.abstractRange]
  | lit l => intro c; unfold abstractRangeGoFO; simp [fvarBoundFO, Expr.abstractRange]
  | fvar idx ty =>
    intro c
    unfold abstractRangeGoFO
    rw [fvarBoundFO_eq]
    by_cases hle : Nat.ble (Expr.fvar idx ty : Expr md).fvarRange d = true
    · rw [if_pos hle]
      exact (abstractRange_eq_self (fvarsBelow_of_fvarRange_le (Nat.le_of_ble_eq_true hle))).symm
    · rw [if_neg hle]
      simp only [Expr.abstractRange]
      by_cases hin : d ≤ idx ∧ idx < d + k
      · have hb : (Nat.ble d idx && Nat.blt idx (d + k)) = true := by
          simp only [Bool.and_eq_true]
          exact ⟨Nat.ble_eq_true_of_le hin.1, Nat.ble_eq_true_of_le hin.2⟩
        rw [if_pos hb, if_pos hin]
      · have hb : (Nat.ble d idx && Nat.blt idx (d + k)) = false := by
          cases hc : (Nat.ble d idx && Nat.blt idx (d + k)) with
          | false => rfl
          | true =>
            obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hc
            exact absurd ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩ hin
        rw [if_neg (by simp [hb]), if_neg hin]
  | app f a ihf iha =>
    intro c
    unfold abstractRangeGoFO
    by_cases hle : Nat.ble (fvarBoundFO (.app f a)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (abstractRange_eq_self (fvarsBelow_of_fvarRange_le (Nat.le_of_ble_eq_true hle))).symm
    · rw [if_neg hle]; simp only [Expr.abstractRange, ihf c, iha c]
  | lam ty body m iht ihb =>
    intro c
    unfold abstractRangeGoFO
    by_cases hle : Nat.ble (fvarBoundFO (.lam ty body m)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (abstractRange_eq_self (fvarsBelow_of_fvarRange_le (Nat.le_of_ble_eq_true hle))).symm
    · rw [if_neg hle]; simp only [Expr.abstractRange, iht c, ihb (c + 1)]
  | forallE ty body m iht ihb =>
    intro c
    unfold abstractRangeGoFO
    by_cases hle : Nat.ble (fvarBoundFO (.forallE ty body m)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (abstractRange_eq_self (fvarsBelow_of_fvarRange_le (Nat.le_of_ble_eq_true hle))).symm
    · rw [if_neg hle]; simp only [Expr.abstractRange, iht c, ihb (c + 1)]
  | letE ty val body lmeta iht ihv ihb =>
    intro c
    unfold abstractRangeGoFO
    by_cases hle : Nat.ble (fvarBoundFO (.letE ty val body lmeta)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (abstractRange_eq_self (fvarsBelow_of_fvarRange_le (Nat.le_of_ble_eq_true hle))).symm
    · rw [if_neg hle]; simp only [Expr.abstractRange, iht c, ihv c, ihb (c + 1)]
  | proj s i sub ihs =>
    intro c
    unfold abstractRangeGoFO
    by_cases hle : Nat.ble (fvarBoundFO (.proj s i sub)) d = true
    · rw [if_pos hle]; rw [fvarBoundFO_eq] at hle
      exact (abstractRange_eq_self (fvarsBelow_of_fvarRange_le (Nat.le_of_ble_eq_true hle))).symm
    · rw [if_neg hle]; simp only [Expr.abstractRange, ihs c]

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
      exact (abstractRange_eq_self (fvarsBelow_of_fvarRange_le (Nat.le_of_ble_eq_true hle))).symm
    · rw [if_neg hle]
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
    simp only [allBVarClosedFO, bvarBoundFO, Nat.beq_refl, Bool.true_and,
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
    simp only [hasLetProjFO, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, hasLetProjFO, ihf k h.1, iha k h.2]; rfl
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro k h
    simp only [hasLetProjFO, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, hasLetProjFO, iht k h.1, ihb (k + 1) h.2]; rfl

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
      simp only [hasLetProjFO, Bool.or_eq_false_iff] at hlp
      simp only [Expr.bvarBound, Nat.max_eq_zero_iff] at hbb
      simp only [Expr.fvarRange, Nat.max_le] at hfv
      have hsf := sizeB_pos f
      have hsa := sizeB_pos a
      dsimp only [Expr.sizeB] at hsz
      exact .app
        (annot_self_of_noLetProj_aux n f d (by omega) hlp.1 hbb.1 hfv.1)
        (annot_self_of_noLetProj_aux n a d (by omega) hlp.2 hbb.2 hfv.2)
    | forallE ty body mb =>
      simp only [hasLetProjFO, Bool.or_eq_false_iff] at hlp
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
      simp only [hasLetProjFO, Bool.or_eq_false_iff] at hlp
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

end Ix.Kernel
