module

public import IxCK.Kernel.Checker.EqFast
public import IxCK.Kernel.Verify.KeyTrie
public import IxCK.Kernel.Verify.SubstFast
public import IxCK.Kernel.Verify.Utf8Nat
import IxCK.Kernel.Verify.InstLevels

public section

/-!
# Exact equivalence proofs for `IxCK/Kernel/Checker/EqFast.lean`

Proves that every zero-closure, single-scrutinee first-order helper in
`IxCK/Kernel/Checker/EqFast.lean` equals its specification function
(`DecidableEq`, `List.beq`, `List.contains`, `Level.subst`, `Level.simplify`,
`Level.substPW`, `PropWhen.paramsDefined`, `Expr.instantiateLevelParams`,
`Expr.allLevelParamsDefined`, `Expr.mentionsConst`, `Expr.erasePwEq`,
`ConstantVal.matchesPin`, `ConstantInfo.canonEq`, `basisPinHit`, `quotPinHit`,
`natOpDeps`, `natOpResult`, `natOpEquations`, `divModCertStmts`,
`evidenceDefeqOk`, `evidenceProofs`, `evidenceDepKeys`, `ConstantInfo.refExprs`,
`ConstantInfo.refKeys`, `anchorMismatch?`, `Role.spec.evidenceAllowed`).
-/

namespace Ix.Kernel

/-! ## Small `Bool` / `Nat` bridge helpers -/

private theorem natBle_eq_true_iff (a b : Nat) : Nat.ble a b = true ↔ a ≤ b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private theorem natBle_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, natBle_eq_true_iff, decide_eq_true_iff]

private theorem natBlt_eq_decide (a b : Nat) : Nat.blt a b = decide (a < b) :=
  natBle_eq_decide (a + 1) b

/-! ## First-order `Nat`, `Key`, `Option`, and `Bool` equalities & memberships -/

@[simp] theorem natListEqFO_eq : ∀ (xs ys : List Nat), natListEqFO xs ys = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [natListEqFO, natListEqFO_eq xs ys]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, natBeq_eq_true, beq_iff_eq, List.cons.injEq]

@[simp] theorem natListContainsFO_eq :
    ∀ (xs : List Nat) (n : Nat), natListContainsFO xs n = xs.contains n
  | [], _ => rfl
  | x :: xs, n => by
    simp only [natListContainsFO, natListContainsFO_eq xs n]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, natBeq_eq_true, List.contains_iff_mem, List.mem_cons]
    exact ⟨fun h => h.elim (fun heq => Or.inl heq.symm) Or.inr,
      fun h => h.elim (fun heq => Or.inl heq.symm) Or.inr⟩

@[simp] theorem natListSubsetFO_eq (params : List Nat) :
    ∀ xs : List Nat, natListSubsetFO params xs = xs.all params.contains
  | [] => rfl
  | x :: xs => by
    simp only [natListSubsetFO, List.all_cons, natListContainsFO_eq, natListSubsetFO_eq params xs]

@[simp] theorem natListNodupFO_eq : ∀ ns : List LevelParam, natListNodupFO ns = LevelParam.nodup ns
  | [] => rfl
  | n :: ns => by
    simp only [natListNodupFO, LevelParam.nodup, natListContainsFO_eq, natListNodupFO_eq ns]

@[simp] theorem keyListEqFO_eq :
    ∀ (xs ys : List (Key md)), keyListEqFO xs ys = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [keyListEqFO, keyEqFO_eq, keyListEqFO_eq xs ys]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq]

@[simp] theorem keyListContainsFO_eq :
    ∀ (xs : List (Key md)) (k : Key md), keyListContainsFO xs k = xs.contains k
  | [], _ => rfl
  | x :: xs, k => by
    simp only [keyListContainsFO, keyEqFO_eq, keyListContainsFO_eq xs k]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_cons]
    exact ⟨fun h => h.elim (fun heq => Or.inl heq.symm) Or.inr,
      fun h => h.elim (fun heq => Or.inl heq.symm) Or.inr⟩

@[simp] theorem optKeyEqFO_eq (a b : Option (Key md)) : optKeyEqFO a b = (a == b) := by
  cases a with
  | none => cases b <;> rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      simp only [optKeyEqFO, keyEqFO_eq]
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, Option.some.injEq]

@[simp] theorem boolEqFO_eq (a b : Bool) : boolEqFO a b = (a == b) := by
  cases a <;> cases b <;> rfl

/-! ## First-order `Level` and `PropWhen` operations -/

@[simp] theorem levelEqFO_eq : ∀ (a b : Level), levelEqFO a b = (a == b)
  | .zero, b => by cases b <;> rfl
  | .succ l₁, b => by
    cases b with
    | succ l₂ =>
      simp only [levelEqFO, levelEqFO_eq l₁ l₂]
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, Level.succ.injEq]
    | zero | max _ _ | imax _ _ | param _ => rfl
  | .max a₁ b₁, b => by
    cases b with
    | max a₂ b₂ =>
      simp only [levelEqFO, levelEqFO_eq a₁ a₂, levelEqFO_eq b₁ b₂]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Level.max.injEq]
    | zero | succ _ | imax _ _ | param _ => rfl
  | .imax a₁ b₁, b => by
    cases b with
    | imax a₂ b₂ =>
      simp only [levelEqFO, levelEqFO_eq a₁ a₂, levelEqFO_eq b₁ b₂]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Level.imax.injEq]
    | zero | succ _ | max _ _ | param _ => rfl
  | .param p₁, b => by
    cases b with
    | param p₂ =>
      simp only [levelEqFO]
      rw [Bool.eq_iff_iff]
      simp only [natBeq_eq_true, beq_iff_eq, Level.param.injEq]
    | zero | succ _ | max _ _ | imax _ _ => rfl

@[simp] theorem levelListEqFO_eq : ∀ (xs ys : List Level), levelListEqFO xs ys = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [levelListEqFO, levelEqFO_eq, levelListEqFO_eq xs ys]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq]

@[simp] theorem levelAllParamsDefinedFO_eq (params : List LevelParam) :
    ∀ l : Level, levelAllParamsDefinedFO params l = Level.allParamsDefined params l
  | .zero => rfl
  | .succ l => levelAllParamsDefinedFO_eq params l
  | .max l r => by
    simp only [levelAllParamsDefinedFO, Level.allParamsDefined,
      levelAllParamsDefinedFO_eq params l, levelAllParamsDefinedFO_eq params r]
  | .imax l r => by
    simp only [levelAllParamsDefinedFO, Level.allParamsDefined,
      levelAllParamsDefinedFO_eq params l, levelAllParamsDefinedFO_eq params r]
  | .param n => natListContainsFO_eq params n

@[simp] theorem levelListAllParamsDefinedFO_eq (params : List LevelParam) :
    ∀ us : List Level,
      levelListAllParamsDefinedFO params us = us.all (Level.allParamsDefined params)
  | [] => rfl
  | u :: us => by
    simp only [levelListAllParamsDefinedFO, List.all_cons, levelAllParamsDefinedFO_eq,
      levelListAllParamsDefinedFO_eq params us]

@[simp] theorem levelIsZeroLitFO_eq (l : Level) : levelIsZeroLitFO l = decide (l = .zero) := by
  cases l <;> rfl

@[simp] theorem levelIsOneLitFO_eq (l : Level) : levelIsOneLitFO l = decide (l = .succ .zero) := by
  cases l with
  | succ u => cases u <;> rfl
  | zero | max _ _ | imax _ _ | param _ => rfl

@[simp] theorem levelSubstGoFO_eq :
    ∀ (ks : List LevelParam) (vs : List Level) (n : LevelParam),
      levelSubstGoFO ks vs n = Level.subst.go ks vs n
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | k :: ks, v :: vs, n => by
    simp only [levelSubstGoFO, Level.subst.go, natBeq_eq_true, levelSubstGoFO_eq ks vs n]

@[simp] theorem levelSubstFO_eq (ks : List LevelParam) (vs : List Level) :
    ∀ l : Level, levelSubstFO ks vs l = Level.subst ks vs l
  | .zero => rfl
  | .succ l => by simp only [levelSubstFO, Level.subst, levelSubstFO_eq ks vs l]
  | .max l r => by
    simp only [levelSubstFO, Level.subst, levelSubstFO_eq ks vs l, levelSubstFO_eq ks vs r]
  | .imax l r => by
    simp only [levelSubstFO, Level.subst, levelSubstFO_eq ks vs l, levelSubstFO_eq ks vs r]
  | .param n => levelSubstGoFO_eq ks vs n

@[simp] theorem levelCombiningFO_eq :
    ∀ (l r : Level), levelCombiningFO l r = Level.combining l r
  | .zero, _ => rfl
  | .succ l, r => by
    cases r with
    | zero => rfl
    | succ r' => simp only [levelCombiningFO, Level.combining, levelCombiningFO_eq l r']
    | max _ _ | imax _ _ | param _ => rfl
  | .max _ _, r => by cases r <;> rfl
  | .imax _ _, r => by cases r <;> rfl
  | .param _, r => by cases r <;> rfl

@[simp] theorem levelSimplifyFO_eq : ∀ l : Level, levelSimplifyFO l = Level.simplify l
  | .zero => rfl
  | .param _ => rfl
  | .succ l => by simp only [levelSimplifyFO, Level.simplify, levelSimplifyFO_eq l]
  | .max l r => by
    simp only [levelSimplifyFO, Level.simplify, levelSimplifyFO_eq l, levelSimplifyFO_eq r,
      levelCombiningFO_eq]
  | .imax l r => by
    simp only [levelSimplifyFO, Level.simplify, levelSimplifyFO_eq l, levelSimplifyFO_eq r,
      levelIsZeroLitFO_eq, levelIsOneLitFO_eq]
    by_cases h : (decide (Level.simplify l = .zero) || decide (Level.simplify l = .succ .zero)) = true
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      cases Level.simplify r <;> simp [levelCombiningFO_eq]

@[simp] theorem levelIsZeroFO_eq (l : Level) : levelIsZeroFO l = Level.isZero l := by
  simp only [levelIsZeroFO, Level.isZero, levelIsZeroLitFO_eq, levelSimplifyFO_eq]

@[simp] theorem levelSubstListFO_eq (ks : List LevelParam) (us : List Level) :
    ∀ vs : List Level, levelSubstListFO ks us vs = vs.map (Level.subst ks us)
  | [] => rfl
  | v :: vs => by
    simp only [levelSubstListFO, List.map_cons, levelSubstFO_eq, levelSubstListFO_eq ks us vs]

@[simp] theorem levelSubstParamsFO_eq (lps : List LevelParam) (us : List Level) :
    ∀ ps : List LevelParam,
      levelSubstParamsFO lps us ps = ps.map (fun p => Level.subst lps us (.param p))
  | [] => rfl
  | p :: ps => by
    simp only [levelSubstParamsFO, List.map_cons, Level.subst, levelSubstGoFO_eq,
      levelSubstParamsFO_eq lps us ps]

@[simp] theorem pwIsPropFO_eq (pw : PropWhen) : pwIsPropFO pw = pw.isProp := by
  cases pw with
  | never =>
    simp [pwIsPropFO, PropWhen.isProp, beq_false_of_ne (PropWhen.ifAllZero_ne_never []).symm]
  | ifAllZero ps =>
    simp only [pwIsPropFO, PropWhen.toList?_ifAllZero, PropWhen.isProp]
    cases hc : PropWhen.canon ps with
    | nil =>
      have hps : ps = [] := PropWhen.canon_eq_nil_iff.mp hc
      subst hps; simp
    | cons _ _ =>
      have hne : ps ≠ [] := fun h => by rw [h, PropWhen.canon_nil] at hc; exact nomatch hc
      have hnepw : PropWhen.ifAllZero ps ≠ PropWhen.ifAllZero [] := by
        intro h
        have hall := (PropWhen.ifAllZero_eq_iff ps []).mp h
        cases ps with
        | nil => exact hne rfl
        | cons x _ => exact nomatch (hall x).mp (by simp)
      simp [beq_false_of_ne hnepw]

@[simp] theorem pwEqFO_eq (a b : PropWhen) : pwEqFO a b = (a == b) := by
  cases a with
  | never =>
    cases b with
    | never => simp [pwEqFO]
    | ifAllZero qs =>
      simp [pwEqFO, beq_false_of_ne (PropWhen.ifAllZero_ne_never qs).symm]
  | ifAllZero ps =>
    cases b with
    | never =>
      simp [pwEqFO, beq_false_of_ne (PropWhen.ifAllZero_ne_never ps)]
    | ifAllZero qs =>
      simp only [pwEqFO, PropWhen.toList?_ifAllZero, natListEqFO_eq]
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, PropWhen.ifAllZero_eq_iff]
      constructor
      · intro h n
        rw [← PropWhen.mem_canon (ps := ps), h, PropWhen.mem_canon]
      · intro h
        exact PropWhen.sorted_ext (PropWhen.sorted_canon ps) (PropWhen.sorted_canon qs)
          fun n => by rw [PropWhen.mem_canon, PropWhen.mem_canon]; exact h n

@[simp] theorem pwParamsDefinedFO_eq (params : List LevelParam) (pw : PropWhen) :
    pwParamsDefinedFO params pw = pw.paramsDefined params := by
  cases pw with
  | never => simp [pwParamsDefinedFO]
  | ifAllZero ps =>
    simp only [pwParamsDefinedFO, PropWhen.toList?_ifAllZero, natListSubsetFO_eq,
      PropWhen.paramsDefined_ifAllZero]
    exact PropWhen.all_canon params.contains ps

theorem holds_substPWListFO (φ : LevelParam → Nat) (ks : List LevelParam) (vs : List Level) :
    ∀ ps : List LevelParam,
      (substPWListFO ks vs ps).holds φ =
        ps.all (fun n => (Level.zeronessOf (Level.subst.go ks vs n)).holds φ)
  | [] => by rw [substPWListFO, PropWhen.holds_ifAllZero]; rfl
  | p :: ps => by
    simp only [substPWListFO, PropWhen.holds_inter, levelSubstGoFO_eq,
      holds_substPWListFO φ ks vs ps, List.all_cons]

@[simp] theorem substPWFO_eq (ks : List LevelParam) (vs : List Level) (pw : PropWhen) :
    substPWFO ks vs pw = Level.substPW ks vs pw := by
  cases pw with
  | never => simp [substPWFO, Level.substPW]
  | ifAllZero ps =>
    simp only [substPWFO, PropWhen.toList?_ifAllZero, Level.substPW, PropWhen.bindZ_ifAllZero]
    apply PropWhen.eq_of_holds
    intro φ
    rw [holds_substPWListFO, PropWhen.holds_bindZ_go]
    exact PropWhen.all_canon _ ps

@[simp] theorem capsNeverZeroFO_eq (lps : List LevelParam) (us : List Level) (caps : IndCaps md) :
    capsNeverZeroFO lps us caps = capsNeverZero lps us caps := by
  simp only [capsNeverZeroFO, capsNeverZero, substPWFO_eq]

@[simp] theorem indCapsEqFO_eq (a b : IndCaps md) : indCapsEqFO a b = (a == b) := by
  cases a; cases b
  simp only [indCapsEqFO, boolEqFO_eq, optKeyEqFO_eq, pwEqFO_eq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, natBeq_eq_true, beq_iff_eq, IndCaps.mk.injEq, and_assoc]

/-! ## First-order `Literal`, `BinderMeta`, `LetMeta`, and `Expr` operations -/

@[simp] theorem litEqFO_eq (a b : Literal) : litEqFO a b = (a == b) := by
  cases a with
  | natVal n₁ =>
    cases b with
    | natVal n₂ =>
      simp only [litEqFO]
      rw [Bool.eq_iff_iff]
      simp only [natBeq_eq_true, beq_iff_eq, Literal.natVal.injEq]
    | strVal _ => rfl
  | strVal s₁ =>
    cases b with
    | natVal _ => rfl
    | strVal s₂ =>
      simp only [litEqFO, stringEqFO_eq]
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, Literal.strVal.injEq]

@[simp] theorem binderMetaEqFO_eq (a b : BinderMeta) : binderMetaEqFO a b = (a == b) := by
  cases a with | mk pa da =>
  cases b with | mk pb db =>
  simp only [binderMetaEqFO, pwEqFO_eq]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, BinderMeta.mk.injEq]
  exact ⟨fun h => ⟨h, Subsingleton.elim da db⟩, fun h => h.1⟩

@[simp] theorem letMetaEqFO_eq (a b : LetMeta) : letMetaEqFO a b = (a == b) := by
  cases a with | mk na da =>
  cases b with | mk nb db =>
  simp only [letMetaEqFO, boolEqFO_eq]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, LetMeta.mk.injEq]
  exact ⟨fun h => ⟨h, Subsingleton.elim da db⟩, fun h => h.1⟩

@[simp] theorem exprEqFO_eq : ∀ (a b : Expr md), exprEqFO a b = (a == b)
  | .bvar i₁, b => by
    cases b with
    | bvar i₂ =>
      simp only [exprEqFO]; rw [Bool.eq_iff_iff]
      simp only [natBeq_eq_true, beq_iff_eq, Expr.bvar.injEq]
    | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .fvar i₁ t₁, b => by
    cases b with
    | fvar i₂ t₂ =>
      simp only [exprEqFO, exprEqFO_eq t₁ t₂]; rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, natBeq_eq_true, beq_iff_eq, Expr.fvar.injEq]
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .sort u₁, b => by
    cases b with
    | sort u₂ =>
      simp only [exprEqFO, levelEqFO_eq]; rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, Expr.sort.injEq]
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .const n₁ us₁, b => by
    cases b with
    | const n₂ us₂ =>
      simp only [exprEqFO, keyEqFO_eq, levelListEqFO_eq]; rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Expr.const.injEq]
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .app f₁ a₁, b => by
    cases b with
    | app f₂ a₂ =>
      simp only [exprEqFO, exprEqFO_eq f₁ f₂, exprEqFO_eq a₁ a₂]; rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Expr.app.injEq]
      exact ⟨fun ⟨h2, h1⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .lam t₁ b₁ m₁, b => by
    cases b with
    | lam t₂ b₂ m₂ =>
      simp only [exprEqFO, binderMetaEqFO_eq, exprEqFO_eq t₁ t₂, exprEqFO_eq b₁ b₂]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Expr.lam.injEq]
      exact ⟨fun ⟨⟨hm, ht⟩, hb⟩ => ⟨ht, hb, hm⟩, fun ⟨ht, hb, hm⟩ => ⟨⟨hm, ht⟩, hb⟩⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .forallE t₁ b₁ m₁, b => by
    cases b with
    | forallE t₂ b₂ m₂ =>
      simp only [exprEqFO, binderMetaEqFO_eq, exprEqFO_eq t₁ t₂, exprEqFO_eq b₁ b₂]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Expr.forallE.injEq]
      exact ⟨fun ⟨⟨hm, ht⟩, hb⟩ => ⟨ht, hb, hm⟩, fun ⟨ht, hb, hm⟩ => ⟨⟨hm, ht⟩, hb⟩⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .letE t₁ v₁ b₁ l₁, b => by
    cases b with
    | letE t₂ v₂ b₂ l₂ =>
      simp only [exprEqFO, letMetaEqFO_eq, exprEqFO_eq t₁ t₂, exprEqFO_eq v₁ v₂,
        exprEqFO_eq b₁ b₂]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, Expr.letE.injEq]
      exact ⟨fun ⟨⟨⟨hl, ht⟩, hv⟩, hb⟩ => ⟨ht, hv, hb, hl⟩,
        fun ⟨ht, hv, hb, hl⟩ => ⟨⟨⟨hl, ht⟩, hv⟩, hb⟩⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | lit _ | proj _ _ _ => rfl
  | .lit l₁, b => by
    cases b with
    | lit l₂ =>
      simp only [exprEqFO, litEqFO_eq]; rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, Expr.lit.injEq]
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | proj _ _ _ => rfl
  | .proj s₁ i₁ e₁, b => by
    cases b with
    | proj s₂ i₂ e₂ =>
      simp only [exprEqFO, keyEqFO_eq, exprEqFO_eq e₁ e₂]; rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, natBeq_eq_true, beq_iff_eq, Expr.proj.injEq]
      exact ⟨fun ⟨⟨hi, hs⟩, he⟩ => ⟨hs, hi, he⟩, fun ⟨hs, hi, he⟩ => ⟨⟨hi, hs⟩, he⟩⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | lit _ => rfl

@[simp] theorem exprListEqFO_eq :
    ∀ (xs ys : List (Expr md)), exprListEqFO xs ys = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [exprListEqFO, exprEqFO_eq, exprListEqFO_eq xs ys]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq]

@[simp] theorem exprListContainsFO_eq :
    ∀ (xs : List (Expr md)) (e : Expr md), exprListContainsFO xs e = xs.contains e
  | [], _ => rfl
  | x :: xs, e => by
    simp only [exprListContainsFO, exprEqFO_eq, exprListContainsFO_eq xs e]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_cons]
    exact ⟨fun h => h.elim (fun heq => Or.inl heq.symm) Or.inr,
      fun h => h.elim (fun heq => Or.inl heq.symm) Or.inr⟩

@[simp] theorem fvarLeafEqFO_eq (a b : Nat × Expr md) : fvarLeafEqFO a b = (a == b) := by
  cases a; cases b
  simp only [fvarLeafEqFO, exprEqFO_eq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, natBeq_eq_true, beq_iff_eq, Prod.mk.injEq]

@[simp] theorem fvarLeafContainsFO_eq :
    ∀ (xs : List (Nat × Expr md)) (l : Nat × Expr md),
      fvarLeafContainsFO xs l = xs.contains l
  | [], _ => rfl
  | x :: xs, l => by
    simp only [fvarLeafContainsFO, fvarLeafEqFO_eq, fvarLeafContainsFO_eq xs l]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_cons]
    exact ⟨fun h => h.elim (fun heq => Or.inl heq.symm) Or.inr,
      fun h => h.elim (fun heq => Or.inl heq.symm) Or.inr⟩

@[simp] theorem fvarLeavesSubsetFO_eq :
    ∀ (xs ys : List (Nat × Expr md)),
      fvarLeavesSubsetFO xs ys = xs.all (fun l => ys.contains l)
  | [], _ => rfl
  | l :: rest, ys => by
    simp only [fvarLeavesSubsetFO, List.all_cons, fvarLeafContainsFO_eq,
      fvarLeavesSubsetFO_eq rest ys]

@[simp] theorem exprQuickPairFO_eq (a b : Expr md) :
    exprQuickPairFO a b = a.quickPair b := by
  cases a <;> cases b <;> rfl

@[simp] theorem exprIsBoolTrueFO_eq (e : Expr md) :
    exprIsBoolTrueFO e = e.isBoolTrue := by
  cases e with
  | const c us =>
    cases us with
    | nil => simp [exprIsBoolTrueFO, Expr.isBoolTrue]
    | cons _ _ => rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

@[simp] theorem rawNatLit?FO_eq (e : Expr md) : rawNatLit?FO e = rawNatLit? e := by
  cases e with
  | lit l => cases l <;> rfl
  | const c us =>
    cases us with
    | nil => simp [rawNatLit?FO, rawNatLit?, beq_iff_eq]
    | cons _ _ => rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | proj _ _ _ => rfl

@[simp] theorem exprMentionsConstFO_eq (T : Key md) :
    ∀ e : Expr md, exprMentionsConstFO T e = e.mentionsConst T
  | .bvar _ | .sort _ | .lit _ => rfl
  | .const n _ => keyEqFO_eq n T
  | .fvar _ ty => exprMentionsConstFO_eq T ty
  | .app f a => by
    simp only [exprMentionsConstFO, Expr.mentionsConst,
      exprMentionsConstFO_eq T f, exprMentionsConstFO_eq T a]
  | .lam ty b _ => by
    simp only [exprMentionsConstFO, Expr.mentionsConst,
      exprMentionsConstFO_eq T ty, exprMentionsConstFO_eq T b]
  | .forallE ty b _ => by
    simp only [exprMentionsConstFO, Expr.mentionsConst,
      exprMentionsConstFO_eq T ty, exprMentionsConstFO_eq T b]
  | .letE ty v b _ => by
    simp only [exprMentionsConstFO, Expr.mentionsConst,
      exprMentionsConstFO_eq T ty, exprMentionsConstFO_eq T v, exprMentionsConstFO_eq T b]
  | .proj s _ e => by
    simp only [exprMentionsConstFO, Expr.mentionsConst, keyEqFO_eq, exprMentionsConstFO_eq T e]

private theorem levelParamsRangeFrom_spec :
    ∀ (i : Nat) (ps : List LevelParam) (n : Nat),
      levelParamsRangeFrom i ps = some n →
      i ≤ n ∧ ∀ (p : Nat), p ∈ ps ↔ i ≤ p ∧ p < n
  | i, [], n, h => by
    obtain rfl := Option.some.inj h
    refine ⟨Nat.le_refl i, fun p => ?_⟩
    constructor
    · intro hp; exact nomatch hp
    · intro ⟨h1, h2⟩; omega
  | i, (p : Nat) :: ps, n, h => by
    unfold levelParamsRangeFrom at h
    by_cases hpi : Nat.beq p i = true
    · rw [if_pos hpi] at h
      have hpeq : p = i := Nat.eq_of_beq_eq_true hpi
      subst hpeq
      obtain ⟨hle, hrest⟩ := levelParamsRangeFrom_spec (p + 1) ps n h
      refine ⟨by omega, fun q => ?_⟩
      simp only [List.mem_cons, hrest q]
      constructor
      · intro hq
        rcases hq with rfl | ⟨h1, h2⟩
        · exact ⟨Nat.le_refl _, by omega⟩
        · exact ⟨by omega, h2⟩
      · intro ⟨h1, h2⟩
        by_cases heq : q = p
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, h2⟩
    · rw [if_neg hpi] at h; exact nomatch h

private theorem levelParamsRangeLen_spec {params : List LevelParam} {n : Nat}
    (h : levelParamsRangeLen params = some n) :
    ∀ (p : Nat), p ∈ params ↔ p < n := by
  unfold levelParamsRangeLen at h
  cases params with
  | nil =>
    obtain rfl := Option.some.inj h
    intro p; simp
  | cons p ps =>
    change (if Nat.beq (p : Nat) 0 then levelParamsRangeFrom 1 ps else _) = some n at h
    have hpNat : ∃ p' : Nat, p' = p := ⟨p, rfl⟩
    obtain ⟨p', hp'⟩ := hpNat
    rw [← hp'] at h ⊢
    by_cases hp0 : Nat.beq p' 0 = true
    · rw [if_pos hp0] at h
      have hpeq : p' = 0 := Nat.eq_of_beq_eq_true hp0
      subst hpeq
      obtain ⟨hle, hrest⟩ := levelParamsRangeFrom_spec 1 ps n h
      intro q
      simp only [List.mem_cons, hrest q]
      constructor
      · intro hq
        rcases hq with rfl | ⟨_, h2⟩
        · omega
        · exact h2
      · intro hq
        by_cases hz : q = 0
        · exact Or.inl hz
        · exact Or.inr ⟨by omega, hq⟩
    · rw [if_neg hp0] at h
      cases hrf : levelParamsRangeFrom 0 ps with
      | none => simp only [hrf] at h; exact nomatch h
      | some m =>
        simp only [hrf] at h
        by_cases hpm : Nat.beq p' m = true
        · rw [if_pos hpm] at h
          obtain rfl := Option.some.inj h
          have hpeq : p' = m := Nat.eq_of_beq_eq_true hpm
          subst hpeq
          obtain ⟨_, hrest⟩ := levelParamsRangeFrom_spec 0 ps p' hrf
          intro q
          simp only [List.mem_cons, hrest q]
          constructor
          · intro hq
            rcases hq with rfl | ⟨_, h2⟩
            · omega
            · omega
          · intro hq
            by_cases heq : q = p'
            · exact Or.inl heq
            · exact Or.inr ⟨Nat.zero_le _, by omega⟩
        · rw [if_neg hpm] at h; exact nomatch h

private theorem exprAllLevelParamsDefinedGoFO_eq (params : List LevelParam) :
    ∀ e : Expr md, exprAllLevelParamsDefinedGoFO params e = e.allLevelParamsDefined params := by
  intro e
  induction e with
  | bvar _ => unfold exprAllLevelParamsDefinedGoFO; simp [exprMaxLevelParamFO, Expr.allLevelParamsDefined]
  | lit _ => unfold exprAllLevelParamsDefinedGoFO; simp [exprMaxLevelParamFO, Expr.allLevelParamsDefined]
  | fvar idx t iht =>
    unfold exprAllLevelParamsDefinedGoFO
    by_cases hp : Nat.beq (exprMaxLevelParamFO (.fvar idx t)) 0 = true
    · rw [if_pos hp]
      have h0 : (Expr.fvar idx t).hasLevelParam = false :=
        (exprMaxLevelParamFO_eq_zero_iff _).mp (Nat.eq_of_beq_eq_true hp)
      exact (Expr.allLevelParamsDefined_of_not_hasLevelParam h0).symm
    · rw [if_neg hp]; exact iht
  | sort u =>
    unfold exprAllLevelParamsDefinedGoFO
    by_cases hp : Nat.beq (exprMaxLevelParamFO (.sort u : Expr md)) 0 = true
    · rw [if_pos hp]
      have h0 : (Expr.sort u : Expr md).hasLevelParam = false :=
        (exprMaxLevelParamFO_eq_zero_iff _).mp (Nat.eq_of_beq_eq_true hp)
      exact (Expr.allLevelParamsDefined_of_not_hasLevelParam h0).symm
    · rw [if_neg hp]; exact levelAllParamsDefinedFO_eq params u
  | const n us =>
    unfold exprAllLevelParamsDefinedGoFO
    by_cases hp : Nat.beq (exprMaxLevelParamFO (.const n us)) 0 = true
    · rw [if_pos hp]
      have h0 : (Expr.const n us).hasLevelParam = false :=
        (exprMaxLevelParamFO_eq_zero_iff _).mp (Nat.eq_of_beq_eq_true hp)
      exact (Expr.allLevelParamsDefined_of_not_hasLevelParam h0).symm
    · rw [if_neg hp]; exact levelListAllParamsDefinedFO_eq params us
  | app f a ihf iha =>
    unfold exprAllLevelParamsDefinedGoFO
    by_cases hp : Nat.beq (exprMaxLevelParamFO (.app f a)) 0 = true
    · rw [if_pos hp]
      have h0 : (Expr.app f a).hasLevelParam = false :=
        (exprMaxLevelParamFO_eq_zero_iff _).mp (Nat.eq_of_beq_eq_true hp)
      exact (Expr.allLevelParamsDefined_of_not_hasLevelParam h0).symm
    · rw [if_neg hp]; simp only [Expr.allLevelParamsDefined, ihf, iha]
  | lam t b m iht ihb =>
    unfold exprAllLevelParamsDefinedGoFO
    by_cases hp : Nat.beq (exprMaxLevelParamFO (.lam t b m)) 0 = true
    · rw [if_pos hp]
      have h0 : (Expr.lam t b m).hasLevelParam = false :=
        (exprMaxLevelParamFO_eq_zero_iff _).mp (Nat.eq_of_beq_eq_true hp)
      exact (Expr.allLevelParamsDefined_of_not_hasLevelParam h0).symm
    · rw [if_neg hp]; simp only [Expr.allLevelParamsDefined, iht, ihb, pwParamsDefinedFO_eq]
  | forallE t b m iht ihb =>
    unfold exprAllLevelParamsDefinedGoFO
    by_cases hp : Nat.beq (exprMaxLevelParamFO (.forallE t b m)) 0 = true
    · rw [if_pos hp]
      have h0 : (Expr.forallE t b m).hasLevelParam = false :=
        (exprMaxLevelParamFO_eq_zero_iff _).mp (Nat.eq_of_beq_eq_true hp)
      exact (Expr.allLevelParamsDefined_of_not_hasLevelParam h0).symm
    · rw [if_neg hp]; simp only [Expr.allLevelParamsDefined, iht, ihb, pwParamsDefinedFO_eq]
  | letE t v b l iht ihv ihb =>
    unfold exprAllLevelParamsDefinedGoFO
    by_cases hp : Nat.beq (exprMaxLevelParamFO (.letE t v b l)) 0 = true
    · rw [if_pos hp]
      have h0 : (Expr.letE t v b l).hasLevelParam = false :=
        (exprMaxLevelParamFO_eq_zero_iff _).mp (Nat.eq_of_beq_eq_true hp)
      exact (Expr.allLevelParamsDefined_of_not_hasLevelParam h0).symm
    · rw [if_neg hp]; simp only [Expr.allLevelParamsDefined, iht, ihv, ihb]
  | proj s i sub ihs =>
    unfold exprAllLevelParamsDefinedGoFO
    by_cases hp : Nat.beq (exprMaxLevelParamFO (.proj s i sub)) 0 = true
    · rw [if_pos hp]
      have h0 : (Expr.proj s i sub).hasLevelParam = false :=
        (exprMaxLevelParamFO_eq_zero_iff _).mp (Nat.eq_of_beq_eq_true hp)
      exact (Expr.allLevelParamsDefined_of_not_hasLevelParam h0).symm
    · rw [if_neg hp]; exact ihs

@[simp] theorem exprAllLevelParamsDefinedFO_eq (params : List LevelParam) (e : Expr md) :
    exprAllLevelParamsDefinedFO params e = e.allLevelParamsDefined params := by
  unfold exprAllLevelParamsDefinedFO
  dsimp only
  by_cases hp : Nat.beq (exprMaxLevelParamFO e) 0 = true
  · rw [if_pos hp]
    have h0 : e.hasLevelParam = false :=
      (exprMaxLevelParamFO_eq_zero_iff e).mp (Nat.eq_of_beq_eq_true hp)
    exact (Expr.allLevelParamsDefined_of_not_hasLevelParam h0).symm
  · rw [if_neg hp]
    cases hr : levelParamsRangeLen params with
    | some n =>
      dsimp only
      rw [Bool.eq_iff_iff]
      exact ⟨fun hle => (exprMaxLevelParamFO_le_iff (levelParamsRangeLen_spec hr) e).mp (Nat.le_of_ble_eq_true hle),
        fun hd => Nat.ble_eq_true_of_le ((exprMaxLevelParamFO_le_iff (levelParamsRangeLen_spec hr) e).mpr hd)⟩
    | none =>
      dsimp only
      exact exprAllLevelParamsDefinedGoFO_eq params e

private theorem exprInstLevelParamsGoFO_eq (ks : List LevelParam) (us : List Level) :
    ∀ e : Expr md, exprInstLevelParamsGoFO ks us e = e.instantiateLevelParams ks us := by
  intro e
  induction e with
  | bvar _ => unfold exprInstLevelParamsGoFO; simp [exprMaxLevelParamFO, Expr.instantiateLevelParams]
  | lit _ => unfold exprInstLevelParamsGoFO; simp [exprMaxLevelParamFO, Expr.instantiateLevelParams]
  | fvar idx ty iht =>
    unfold exprInstLevelParamsGoFO
    by_cases hp : Nat.beq (exprMaxLevelParamFO (.fvar idx ty)) 0 = true
    · rw [if_pos hp]
      have h0 : (Expr.fvar idx ty).hasLevelParam = false :=
        (exprMaxLevelParamFO_eq_zero_iff _).mp (Nat.eq_of_beq_eq_true hp)
      exact (Expr.instantiateLevelParams_eq_self h0).symm
    · rw [if_neg hp]; simp only [Expr.instantiateLevelParams, iht]
  | sort u =>
    unfold exprInstLevelParamsGoFO
    by_cases hp : Nat.beq (exprMaxLevelParamFO (.sort u : Expr md)) 0 = true
    · rw [if_pos hp]
      have h0 : (Expr.sort u : Expr md).hasLevelParam = false :=
        (exprMaxLevelParamFO_eq_zero_iff _).mp (Nat.eq_of_beq_eq_true hp)
      exact (Expr.instantiateLevelParams_eq_self h0).symm
    · rw [if_neg hp]; simp only [Expr.instantiateLevelParams, levelSubstFO_eq]
  | const n vs =>
    unfold exprInstLevelParamsGoFO
    by_cases hp : Nat.beq (exprMaxLevelParamFO (.const n vs)) 0 = true
    · rw [if_pos hp]
      have h0 : (Expr.const n vs).hasLevelParam = false :=
        (exprMaxLevelParamFO_eq_zero_iff _).mp (Nat.eq_of_beq_eq_true hp)
      exact (Expr.instantiateLevelParams_eq_self h0).symm
    · rw [if_neg hp]; simp only [Expr.instantiateLevelParams, levelSubstListFO_eq]
  | app f a ihf iha =>
    unfold exprInstLevelParamsGoFO
    by_cases hp : Nat.beq (exprMaxLevelParamFO (.app f a)) 0 = true
    · rw [if_pos hp]
      have h0 : (Expr.app f a).hasLevelParam = false :=
        (exprMaxLevelParamFO_eq_zero_iff _).mp (Nat.eq_of_beq_eq_true hp)
      exact (Expr.instantiateLevelParams_eq_self h0).symm
    · rw [if_neg hp]; simp only [Expr.instantiateLevelParams, ihf, iha]
  | lam ty body m iht ihb =>
    unfold exprInstLevelParamsGoFO
    by_cases hp : Nat.beq (exprMaxLevelParamFO (.lam ty body m)) 0 = true
    · rw [if_pos hp]
      have h0 : (Expr.lam ty body m).hasLevelParam = false :=
        (exprMaxLevelParamFO_eq_zero_iff _).mp (Nat.eq_of_beq_eq_true hp)
      exact (Expr.instantiateLevelParams_eq_self h0).symm
    · rw [if_neg hp]; simp only [Expr.instantiateLevelParams, iht, ihb, substPWFO_eq]
  | forallE ty body m iht ihb =>
    unfold exprInstLevelParamsGoFO
    by_cases hp : Nat.beq (exprMaxLevelParamFO (.forallE ty body m)) 0 = true
    · rw [if_pos hp]
      have h0 : (Expr.forallE ty body m).hasLevelParam = false :=
        (exprMaxLevelParamFO_eq_zero_iff _).mp (Nat.eq_of_beq_eq_true hp)
      exact (Expr.instantiateLevelParams_eq_self h0).symm
    · rw [if_neg hp]; simp only [Expr.instantiateLevelParams, iht, ihb, substPWFO_eq]
  | letE ty val body l iht ihv ihb =>
    unfold exprInstLevelParamsGoFO
    by_cases hp : Nat.beq (exprMaxLevelParamFO (.letE ty val body l)) 0 = true
    · rw [if_pos hp]
      have h0 : (Expr.letE ty val body l).hasLevelParam = false :=
        (exprMaxLevelParamFO_eq_zero_iff _).mp (Nat.eq_of_beq_eq_true hp)
      exact (Expr.instantiateLevelParams_eq_self h0).symm
    · rw [if_neg hp]; simp only [Expr.instantiateLevelParams, iht, ihv, ihb]
  | proj s i sub ihs =>
    unfold exprInstLevelParamsGoFO
    by_cases hp : Nat.beq (exprMaxLevelParamFO (.proj s i sub)) 0 = true
    · rw [if_pos hp]
      have h0 : (Expr.proj s i sub).hasLevelParam = false :=
        (exprMaxLevelParamFO_eq_zero_iff _).mp (Nat.eq_of_beq_eq_true hp)
      exact (Expr.instantiateLevelParams_eq_self h0).symm
    · rw [if_neg hp]; simp only [Expr.instantiateLevelParams, ihs]

private theorem isIdentityLevelSubstFO_imp_eq :
    ∀ (ks : List LevelParam) (us : List Level),
      isIdentityLevelSubstFO ks us = true → us = ks.map .param
  | [], [], _ => rfl
  | k :: ks, .param p :: us, h => by
    simp only [isIdentityLevelSubstFO, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, isIdentityLevelSubstFO_imp_eq ks us h.2]; rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: _, .zero :: _, h | _ :: _, .succ _ :: _, h
  | _ :: _, .max _ _ :: _, h | _ :: _, .imax _ _ :: _, h => nomatch h

@[simp] theorem exprInstLevelParamsFO_eq (ks : List LevelParam) (us : List Level) (e : Expr md) :
    exprInstLevelParamsFO ks us e = e.instantiateLevelParams ks us := by
  unfold exprInstLevelParamsFO
  cases ks with
  | nil => exact (exprInstLevelParams_nil us e).symm
  | cons k ks' =>
    by_cases hp : Nat.beq (exprMaxLevelParamFO e) 0 = true
    · rw [if_pos hp]
      have h0 : e.hasLevelParam = false :=
        (exprMaxLevelParamFO_eq_zero_iff e).mp (Nat.eq_of_beq_eq_true hp)
      exact (Expr.instantiateLevelParams_eq_self h0).symm
    · rw [if_neg hp]
      by_cases hid : isIdentityLevelSubstFO (k :: ks') us = true
      · rw [if_pos hid, isIdentityLevelSubstFO_imp_eq _ _ hid, Expr.instantiateLevelParams_self]
      · rw [if_neg hid]
        exact exprInstLevelParamsGoFO_eq (k :: ks') us e

@[simp] theorem exprErasePwEqFO_eq :
    ∀ (a b : Expr md), exprErasePwEqFO a b = a.erasePwEq b
  | .bvar i₁, b => by
    cases b <;> simp [exprErasePwEqFO, Expr.erasePwEq, natBeq_eq_beq]
  | .fvar i₁ t₁, b => by
    cases b with
    | fvar i₂ t₂ =>
      simp only [exprErasePwEqFO, Expr.erasePwEq, natBeq_eq_beq, exprErasePwEqFO_eq t₁ t₂]
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .sort u₁, b => by
    cases b with
    | sort u₂ => simp only [exprErasePwEqFO, Expr.erasePwEq, levelEqFO_eq]
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .const n₁ us₁, b => by
    cases b with
    | const n₂ us₂ =>
      simp only [exprErasePwEqFO, Expr.erasePwEq, keyEqFO_eq, levelListEqFO_eq]
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .app f₁ a₁, b => by
    cases b with
    | app f₂ a₂ =>
      simp only [exprErasePwEqFO, Expr.erasePwEq,
        exprErasePwEqFO_eq f₁ f₂, exprErasePwEqFO_eq a₁ a₂]
    | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .lam t₁ b₁ _, b => by
    cases b with
    | lam t₂ b₂ _ =>
      simp only [exprErasePwEqFO, Expr.erasePwEq,
        exprErasePwEqFO_eq t₁ t₂, exprErasePwEqFO_eq b₁ b₂]
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .forallE t₁ b₁ _, b => by
    cases b with
    | forallE t₂ b₂ _ =>
      simp only [exprErasePwEqFO, Expr.erasePwEq,
        exprErasePwEqFO_eq t₁ t₂, exprErasePwEqFO_eq b₁ b₂]
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .letE t₁ v₁ b₁ l₁, b => by
    cases b with
    | letE t₂ v₂ b₂ l₂ =>
      simp only [exprErasePwEqFO, Expr.erasePwEq, letMetaEqFO_eq,
        exprErasePwEqFO_eq t₁ t₂, exprErasePwEqFO_eq v₁ v₂, exprErasePwEqFO_eq b₁ b₂]
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | lit _ | proj _ _ _ => rfl
  | .lit l₁, b => by
    cases b with
    | lit l₂ => simp only [exprErasePwEqFO, Expr.erasePwEq, litEqFO_eq]
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | proj _ _ _ => rfl
  | .proj s₁ i₁ e₁, b => by
    cases b with
    | proj s₂ i₂ e₂ =>
      simp only [exprErasePwEqFO, Expr.erasePwEq, keyEqFO_eq, natBeq_eq_beq,
        exprErasePwEqFO_eq e₁ e₂]
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | lit _ => rfl

@[simp] theorem stripLamsFO_eq :
    ∀ (k : Nat) (e : Expr md), stripLamsFO k e = e.stripLams k
  | 0, _ => rfl
  | k + 1, e => by
    cases e with
    | lam ty b m =>
      simp only [stripLamsFO, Expr.stripLams, stripLamsFO_eq k b]
      cases b.stripLams k <;> rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

@[simp] theorem stripPisFO_eq :
    ∀ (k : Nat) (e : Expr md), stripPisFO k e = e.stripPis k
  | 0, _ => rfl
  | k + 1, e => by
    cases e with
    | forallE ty b m =>
      simp only [stripPisFO, Expr.stripPis, stripPisFO_eq k b]
      cases b.stripPis k <;> rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

@[simp] theorem instPisAtFO_eq :
    ∀ (as : List (Expr md)) (e : Expr md), instPisAtFO as e = Expr.instPisAt as e
  | [], _ => rfl
  | a :: as, e => by
    cases e with
    | forallE dom body _ =>
      simp only [instPisAtFO, Expr.instPisAt, instantiate1FO_eq,
        instPisAtFO_eq as (body.instantiate1 a)]
      cases Expr.instPisAt as (body.instantiate1 a) <;> rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

@[simp] theorem instLamsAtFO_eq :
    ∀ (as : List (Expr md)) (e : Expr md), instLamsAtFO as e = Expr.instLamsAt as e
  | [], _ => rfl
  | a :: as, e => by
    cases e with
    | lam dom body _ =>
      simp only [instLamsAtFO, Expr.instLamsAt, instantiate1FO_eq,
        instLamsAtFO_eq as (body.instantiate1 a)]
      cases Expr.instLamsAt as (body.instantiate1 a) <;> rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

@[simp] theorem piSortTeleLenFO_eq :
    ∀ e : Expr md, piSortTeleLenFO e = e.piSortTeleLen?
  | .forallE _ body _ => by
    simp only [piSortTeleLenFO, Expr.piSortTeleLen?, piSortTeleLenFO_eq body]
    cases body.piSortTeleLen? <;> rfl
  | .sort _ => rfl
  | .bvar _ | .fvar _ _ | .const _ _ | .app _ _ | .lam _ _ _ | .letE _ _ _ _
  | .lit _ | .proj _ _ _ => rfl

@[simp] theorem projEntryTypeAtFO_eq (entry : ProjEntry md) (us : List Level)
    (targs : List (Expr md)) (pe : Expr md) :
    projEntryTypeAtFO entry us targs pe = entry.typeAt us targs pe := by
  simp only [projEntryTypeAtFO, ProjEntry.typeAt, exprInstLevelParamsFO_eq]

theorem projEntryTypeAtClosedFO?_eq_some {entry : ProjEntry md} {us : List Level}
    {targs : List (Expr md)} {pe r : Expr md}
    (h : projEntryTypeAtClosedFO? entry us targs pe = some r) :
    r = entry.typeAt us targs pe := by
  unfold projEntryTypeAtClosedFO? at h
  by_cases hc : allBVarClosedFO (pe :: targs.reverse) = true
  · rw [if_pos hc] at h
    obtain rfl := Option.some.inj h
    rw [instantiateListClosedFO_eq _ _ hc 0, exprInstLevelParamsFO_eq]
    rfl
  · rw [if_neg hc] at h; exact nomatch h

theorem projEntryTypeAtClosedRevFO?_eq_some {entry : ProjEntry md} {us : List Level}
    {targs : List (Expr md)} {pe r : Expr md}
    (h : projEntryTypeAtClosedRevFO? entry us targs.reverse pe = some r) :
    r = entry.typeAt us targs pe :=
  projEntryTypeAtClosedFO?_eq_some h

@[simp] theorem recRuleFireIsInertFO_eq (f : RecRuleFire md) :
    recRuleFireIsInertFO f = (f == .inert) := by
  cases f <;> rfl

theorem recFirePinsFO_eq (lps : List LevelParam) (us : List Level)
    (prefixArgs : List (Expr md)) (top : Nat) :
    ∀ pins : List (Expr md),
      recFirePinsFO lps us prefixArgs top pins =
        pins.map (fun p => Expr.instSpine prefixArgs top (p.instantiateLevelParams lps us))
  | [] => rfl
  | p :: ps => by
    simp only [recFirePinsFO, List.map_cons, instSpineFO_eq, exprInstLevelParamsFO_eq,
      recFirePinsFO_eq lps us prefixArgs top ps]

@[simp] theorem piResidualFO_eq :
    ∀ (e : Expr md) (args : List (Expr md)), piResidualFO e args = piResidual e args
  | _, [] => rfl
  | e, a :: as => by
    cases e with
    | forallE _ b _ =>
      simp only [piResidualFO, piResidual, instantiate1FO_eq, piResidualFO_eq (b.instantiate1 a) as]
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

@[simp] theorem recRuleKFO_eq (rules : List (RecRule md)) :
    recRuleKFO rules = recRuleK rules := by
  cases rules with
  | nil => rfl
  | cons _ rest => cases rest <;> rfl

@[simp] theorem recFireComparandsFO_eq (rl : RecRule md) (lps : List LevelParam)
    (us : List Level) (cvjLps : List LevelParam) (args : List (Expr md)) (rP : Nat) :
    recFireComparandsFO rl lps us cvjLps args rP =
      recFireComparands rl lps us cvjLps args rP := by
  unfold recFireComparandsFO recFireComparands
  cases rl.fire with
  | nested lvls pins =>
    simp only [levelSubstListFO_eq, recFirePinsFO_eq]
  | plain | inert =>
    simp only [levelSubstParamsFO_eq]

@[simp] theorem exprSubstConst0FO_eq (n : Key md) (r : Expr md) :
    ∀ e : Expr md, exprSubstConst0FO n r e = Expr.substConst0 n r e
  | .const c us => by
    cases us with
    | nil => simp [exprSubstConst0FO, Expr.substConst0, beq_iff_eq]
    | cons _ _ => simp [exprSubstConst0FO, Expr.substConst0]
  | .app f a => by
    simp only [exprSubstConst0FO, Expr.substConst0,
      exprSubstConst0FO_eq n r f, exprSubstConst0FO_eq n r a]
  | .bvar _ | .fvar _ _ | .sort _ | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ _
  | .lit _ | .proj _ _ _ => rfl

@[simp] theorem exprSubstConstAllFO_eq (n : Key md) (r : Expr md) :
    ∀ e : Expr md, exprSubstConstAllFO n r e = Expr.substConstAll n r e
  | .const c us => by
    cases us with
    | nil => simp [exprSubstConstAllFO, Expr.substConstAll, beq_iff_eq]
    | cons _ _ => simp [exprSubstConstAllFO, Expr.substConstAll]
  | .app f a => by
    simp only [exprSubstConstAllFO, Expr.substConstAll,
      exprSubstConstAllFO_eq n r f, exprSubstConstAllFO_eq n r a]
  | .lam ty b _ => by
    simp only [exprSubstConstAllFO, Expr.substConstAll,
      exprSubstConstAllFO_eq n r ty, exprSubstConstAllFO_eq n r b]
  | .forallE ty b _ => by
    simp only [exprSubstConstAllFO, Expr.substConstAll,
      exprSubstConstAllFO_eq n r ty, exprSubstConstAllFO_eq n r b]
  | .letE ty v b _ => by
    simp only [exprSubstConstAllFO, Expr.substConstAll,
      exprSubstConstAllFO_eq n r ty, exprSubstConstAllFO_eq n r v, exprSubstConstAllFO_eq n r b]
  | .proj _ _ e => by
    simp only [exprSubstConstAllFO, Expr.substConstAll, exprSubstConstAllFO_eq n r e]
  | .bvar _ | .fvar _ _ | .sort _ | .lit _ => rfl

theorem strLitToConstructorListFO_eq :
    ∀ cs : List Char,
      (strLitToConstructorListFO (md := md) cs) =
        cs.foldr
          (init := .app (.const listNilName [.zero]) (.const charName []))
          (fun c e =>
            .app (.app (.app (.const listConsName [.zero]) (.const charName []))
              (.app (.const charOfNatName []) (.lit (.natVal c.toNat)))) e)
  | [] => rfl
  | c :: rest => by
    simp only [strLitToConstructorListFO, List.foldr_cons, strLitToConstructorListFO_eq rest]

@[simp] theorem strLitToConstructorFO_eq (s : String) :
    (strLitToConstructorFO (md := md) s) = strLitToConstructor s :=
  strLitToConstructorNatFO_eq s

@[simp] theorem strLitToConstructorListNatFO_eq_listFO (s : String) :
    (strLitToConstructorListNatFO (md := md) s) = strLitToConstructorListFO s.toList := by
  have h1 : (strLitToConstructorFO (md := md) s) = strLitToConstructor s :=
    strLitToConstructorFO_eq s
  have h2 : (strLitToConstructor (md := md) s) =
      .app (.const stringOfListName []) (strLitToConstructorListFO s.toList) := by
    simp only [strLitToConstructor, strLitToConstructorListFO_eq]
  exact (Expr.app.inj (h1.trans h2)).2

/-! ## First-order `RecFieldKind`, `ConstantInfo`, literal guards, and `Eq` check -/

@[simp] theorem recFieldKindEqFO_eq (a b : RecFieldKind) :
    recFieldKindEqFO a b = (a == b) := by
  cases a <;> cases b <;> rfl

@[simp] theorem constantValEqFO_eq (a b : ConstantVal md) :
    constantValEqFO a b = (a == b) := by
  cases a; cases b
  simp only [constantValEqFO, keyEqFO_eq, natListEqFO_eq, exprEqFO_eq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, ConstantVal.mk.injEq, and_assoc]

@[simp] theorem constantValMatchesPinFO_eq (cv pin : ConstantVal md) :
    constantValMatchesPinFO cv pin = cv.matchesPin pin := by
  simp only [constantValMatchesPinFO, ConstantVal.matchesPin, keyEqFO_eq, natListEqFO_eq,
    exprErasePwEqFO_eq, Expr.erasePwEq_eq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

@[simp] theorem reducibilityHintEqFO_eq (a b : ReducibilityHint) :
    reducibilityHintEqFO a b = (a == b) := by
  cases a with
  | «opaque» => cases b <;> rfl
  | «abbrev» => cases b <;> rfl
  | regular h₁ =>
    cases b with
    | «opaque» | «abbrev» => rfl
    | regular h₂ =>
      simp only [reducibilityHintEqFO]; rw [Bool.eq_iff_iff]
      simp only [natBeq_eq_true, beq_iff_eq, ReducibilityHint.regular.injEq]

@[simp] theorem reducibilityHintLtFO_eq (a b : ReducibilityHint) :
    reducibilityHintLtFO a b = ReducibilityHint.lt a b := by
  cases a with
  | «opaque» => cases b <;> rfl
  | «abbrev» => cases b <;> rfl
  | regular h₁ =>
    cases b with
    | «opaque» | «abbrev» => rfl
    | regular h₂ =>
      simp only [reducibilityHintLtFO, ReducibilityHint.lt, natBlt_eq_decide]

@[simp] theorem recRuleFireEqFO_eq (a b : RecRuleFire md) :
    recRuleFireEqFO a b = (a == b) := by
  cases a with
  | inert => cases b <;> rfl
  | plain => cases b <;> rfl
  | nested lvls₁ pins₁ =>
    cases b with
    | inert | plain => rfl
    | nested lvls₂ pins₂ =>
      simp only [recRuleFireEqFO, levelListEqFO_eq, exprListEqFO_eq]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, RecRuleFire.nested.injEq]

@[simp] theorem recRuleEqFO_eq (a b : RecRule md) :
    recRuleEqFO a b = (a == b) := by
  cases a; cases b
  simp only [recRuleEqFO, keyEqFO_eq, recRuleFireEqFO_eq, exprEqFO_eq, boolEqFO_eq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, natBeq_eq_true, beq_iff_eq, RecRule.mk.injEq, and_assoc]

@[simp] theorem recRuleListEqFO_eq :
    ∀ (xs ys : List (RecRule md)), recRuleListEqFO xs ys = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [recRuleListEqFO, recRuleEqFO_eq, recRuleListEqFO_eq xs ys]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq]

@[simp] theorem projTableEqFO_eq (a b : ProjTable md) :
    projTableEqFO a b = (a == b) := by
  cases a with | mk sn₁ lp₁ np₁ ct₁ nf₁ ss₁ ba₁ gs₁ o₁ =>
  cases b with | mk sn₂ lp₂ np₂ ct₂ nf₂ ss₂ ba₂ gs₂ o₂ =>
  cases ba₁; cases ba₂
  simp only [projTableEqFO, keyEqFO_eq, natListEqFO_eq, levelEqFO_eq, exprListEqFO_eq,
    levelListEqFO_eq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, natBeq_eq_true, beq_iff_eq, ProjTable.mk.injEq, and_assoc]
  constructor <;> (intro h; simp_all)

@[simp] theorem constantInfoEqFO_eq (a b : ConstantInfo md) :
    constantInfoEqFO a b = (a == b) := by
  cases a with
  | axiomInfo cv₁ =>
    cases b with
    | axiomInfo cv₂ =>
      simp only [constantInfoEqFO, constantValEqFO_eq]; rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, ConstantInfo.axiomInfo.injEq]
    | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
    | projInfo _ => rfl
  | defnInfo cv₁ v₁ h₁ =>
    cases b with
    | defnInfo cv₂ v₂ h₂ =>
      simp only [constantInfoEqFO, constantValEqFO_eq, exprEqFO_eq, reducibilityHintEqFO_eq]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, ConstantInfo.defnInfo.injEq, and_assoc]
    | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
    | projInfo _ => rfl
  | thmInfo cv₁ v₁ =>
    cases b with
    | thmInfo cv₂ v₂ =>
      simp only [constantInfoEqFO, constantValEqFO_eq, exprEqFO_eq]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, ConstantInfo.thmInfo.injEq]
    | axiomInfo _ | defnInfo _ _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
    | projInfo _ => rfl
  | indInfo cv₁ caps₁ =>
    cases b with
    | indInfo cv₂ caps₂ =>
      simp only [constantInfoEqFO, constantValEqFO_eq, indCapsEqFO_eq]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, ConstantInfo.indInfo.injEq]
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
    | projInfo _ => rfl
  | ctorInfo cv₁ nP₁ nF₁ =>
    cases b with
    | ctorInfo cv₂ nP₂ nF₂ =>
      simp only [constantInfoEqFO, constantValEqFO_eq]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, natBeq_eq_true, beq_iff_eq, ConstantInfo.ctorInfo.injEq,
        and_assoc]
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
    | projInfo _ => rfl
  | recInfo cv₁ mI₁ rP₁ rs₁ =>
    cases b with
    | recInfo cv₂ mI₂ rP₂ rs₂ =>
      simp only [constantInfoEqFO, constantValEqFO_eq, recRuleListEqFO_eq]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, natBeq_eq_true, beq_iff_eq, ConstantInfo.recInfo.injEq,
        and_assoc]
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
    | projInfo _ => rfl
  | projInfo tbl₁ =>
    cases b with
    | projInfo tbl₂ =>
      simp only [constantInfoEqFO, projTableEqFO_eq]
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, ConstantInfo.projInfo.injEq]
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
    | recInfo _ _ _ _ => rfl

@[simp] theorem optConstantInfoEqFO_eq (o : Option (ConstantInfo md)) (ref : ConstantInfo md) :
    optConstantInfoEqFO o ref = (o == some ref) := by
  cases o with
  | none => rfl
  | some ci =>
    simp only [optConstantInfoEqFO, constantInfoEqFO_eq]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, Option.some.injEq]

@[simp] theorem optIsEqAFO_eq (o : Option (ConstantInfo md)) :
    optIsEqAFO o = (o == some eqA) :=
  optConstantInfoEqFO_eq o eqA

@[simp] theorem constantInfoListEqFO_eq :
    ∀ (xs ys : List (ConstantInfo md)), constantInfoListEqFO xs ys = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [constantInfoListEqFO, constantInfoEqFO_eq, constantInfoListEqFO_eq xs ys]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq]

@[simp] theorem indParamsOkFO_eq (nP : Nat) :
    ∀ block : List (ConstantInfo md), indParamsOkFO nP block = indParamsOk nP block
  | [] => rfl
  | ci :: rest => by
    unfold indParamsOkFO
    rw [indParamsOkFO_eq nP rest]
    unfold indParamsOk
    rw [List.all_cons]
    dsimp only
    congr 1
    cases ci with
    | indInfo cvT _ =>
      dsimp only
      rw [piSortTeleLenFO_eq]
      cases cvT.type.piSortTeleLen? with
      | none => rfl
      | some n => exact natBle_eq_decide nP n
    | ctorInfo _ nPc _ => exact natBeq_eq_beq nPc nP
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | recInfo _ _ _ _ | projInfo _ => rfl

@[simp] theorem basisKindIsQuotFO_eq (k : BasisKind) :
    basisKindIsQuotFO k = (k == .quotK) := by
  cases k <;> rfl

@[simp] theorem isSortOneFO_eq (e : Expr md) :
    isSortOneFO e = (e == .sort (.succ .zero)) := by
  cases e with
  | sort u =>
    simp only [isSortOneFO, levelEqFO_eq]; rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, Expr.sort.injEq]
  | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

@[simp] theorem isConstNilFO_eq (k : Key md) (e : Expr md) :
    isConstNilFO k e = (e == .const k []) := by
  cases e with
  | const c us =>
    cases us with
    | nil =>
      simp only [isConstNilFO, keyEqFO_eq]; rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, Expr.const.injEq, and_true]
    | cons _ _ => exact (beq_false_of_ne (by intro h; cases h)).symm
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

@[simp] theorem natIndOkFO_eq (o : Option (ConstantInfo md)) :
    natIndOkFO o = natIndOk o := by
  cases o with
  | none => rfl
  | some ci =>
    cases ci <;> simp [natIndOkFO, natIndOk]

@[simp] theorem natZeroOkFO_eq (o : Option (ConstantInfo md)) :
    natZeroOkFO o = natZeroOk o := by
  cases o with
  | none => rfl
  | some ci =>
    cases ci <;> simp [natZeroOkFO, natZeroOk]

@[simp] theorem natSuccOkFO_eq (o : Option (ConstantInfo md)) :
    natSuccOkFO o = natSuccOk o := by
  cases o with
  | none => rfl
  | some ci =>
    cases ci with
    | ctorInfo cv _ _ =>
      simp only [natSuccOkFO, natSuccOk]
      cases cv.type with
      | forallE dom body _ =>
        simp only [isConstNilFO_eq]
        cases dom with
        | const c1 us1 =>
          cases us1 with
          | nil =>
            cases body with
            | const c2 us2 =>
              cases us2 with
              | nil =>
                have h1 : (Expr.const c1 [] == Expr.const natName []) = (c1 == natName) := by
                  rw [Bool.eq_iff_iff]; simp
                have h2 : (Expr.const c2 [] == Expr.const natName []) = (c2 == natName) := by
                  rw [Bool.eq_iff_iff]; simp
                rw [h1, h2]
              | cons _ _ => simp
            | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
            | letE _ _ _ _ | lit _ | proj _ _ _ => simp
          | cons _ _ => simp
        | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
        | letE _ _ _ _ | lit _ | proj _ _ _ => simp
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => simp
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
    | projInfo _ => rfl

@[simp] theorem simpleTypeOneOkFO_eq_string (o : Option (ConstantInfo md)) :
    simpleTypeOneOkFO o = stringTyOk o := by
  cases o <;> simp [simpleTypeOneOkFO, stringTyOk]

@[simp] theorem simpleTypeOneOkFO_eq_char (o : Option (ConstantInfo md)) :
    simpleTypeOneOkFO o = charTyOk o := by
  cases o <;> simp [simpleTypeOneOkFO, charTyOk]

@[simp] theorem isSortSuccParamFO_eq (p : LevelParam) (e : Expr md) :
    isSortSuccParamFO p e = (match e with | .sort u => u == .succ (.param p) | _ => false) := by
  cases e <;> simp [isSortSuccParamFO]

@[simp] theorem isBVarIdxFO_eq (idx : Nat) (e : Expr md) :
    isBVarIdxFO idx e = (match e with | .bvar i => i == idx | _ => false) := by
  cases e <;> simp [isBVarIdxFO, natBeq_eq_beq]

@[simp] theorem isListParamBVarFO_eq (p : LevelParam) (idx : Nat) (e : Expr md) :
    isListParamBVarFO p idx e =
      (match e with
       | .app (.const l us) (.bvar i) => i == idx && l == listName && us == [.param p]
       | _ => false) := by
  cases e with
  | app fn arg =>
    cases arg with
    | bvar i =>
      cases fn with
      | const l us =>
        simp only [isListParamBVarFO, isBVarIdxFO, keyEqFO_eq, levelListEqFO_eq, natBeq_eq_beq,
          Bool.and_assoc]
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => simp [isListParamBVarFO]
    | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => simp [isListParamBVarFO, isBVarIdxFO]
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rfl

@[simp] theorem listTyOkFO_eq (o : Option (ConstantInfo md)) :
    listTyOkFO o = listTyOk o := by
  cases o with
  | none => rfl
  | some ci =>
    simp only [listTyOkFO, listTyOk]
    cases ci.toConstantVal.levelParams with
    | nil => rfl
    | cons p rest =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        cases ci.toConstantVal.type with
        | forallE dom body _ =>
          simp only [isSortSuccParamFO_eq]
          cases dom <;> cases body <;> simp
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
        | lit _ | proj _ _ _ => rfl

@[simp] theorem listNilTyOkFO_eq (o : Option (ConstantInfo md)) :
    listNilTyOkFO o = listNilTyOk o := by
  cases o with
  | none => rfl
  | some ci =>
    simp only [listNilTyOkFO, listNilTyOk]
    cases ci.toConstantVal.levelParams with
    | nil => rfl
    | cons p rest =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        cases ci.toConstantVal.type with
        | forallE dom body _ =>
          simp only [isSortSuccParamFO_eq, isListParamBVarFO_eq]
          cases dom with
          | sort u1 =>
            cases body with
            | app fn arg =>
              cases fn with
              | const l1 us1 =>
                cases arg with
                | bvar i =>
                  cases i with
                  | zero => simp [Bool.and_assoc]
                  | succ _ => simp
                | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
                | letE _ _ _ _ | lit _ | proj _ _ _ => simp
              | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
              | letE _ _ _ _ | lit _ | proj _ _ _ => simp
            | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _
            | letE _ _ _ _ | lit _ | proj _ _ _ => simp
          | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
          | letE _ _ _ _ | lit _ | proj _ _ _ => simp
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
        | lit _ | proj _ _ _ => rfl

@[simp] theorem listConsTyOkFO_eq (o : Option (ConstantInfo md)) :
    listConsTyOkFO o = listConsTyOk o := by
  cases o with
  | none => rfl
  | some ci =>
    simp only [listConsTyOkFO, listConsTyOk]
    cases ci.toConstantVal.levelParams with
    | nil => rfl
    | cons p rest =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        cases ci.toConstantVal.type with
        | forallE d1 b1 _ =>
          simp only [isSortSuccParamFO_eq]
          cases d1 with
          | sort u1 =>
            cases b1 with
            | forallE d2 b2 _ =>
              simp only [isBVarIdxFO_eq]
              cases d2 with
              | bvar i2 =>
                cases i2 with
                | zero =>
                  cases b2 with
                  | forallE d3 b3 _ =>
                    simp only [isListParamBVarFO_eq]
                    cases d3 with
                    | app fn1 arg1 =>
                      cases fn1 with
                      | const l1 us1 =>
                        cases arg1 with
                        | bvar i3 =>
                          cases i3 with
                          | succ j3 =>
                            cases j3 with
                            | zero =>
                              cases b3 with
                              | app fn2 arg2 =>
                                cases fn2 with
                                | const l2 us2 =>
                                  cases arg2 with
                                  | bvar i4 =>
                                    cases i4 with
                                    | succ j4 =>
                                      cases j4 with
                                      | succ k4 =>
                                        cases k4 with
                                        | zero =>
                                          rw [Bool.eq_iff_iff]
                                          simp only [Bool.and_eq_true, beq_iff_eq]
                                          constructor <;> (intro h; simp_all)
                                        | succ _ => simp
                                      | zero => simp
                                    | zero => simp
                                  | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
                                  | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => simp
                                | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _
                                | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => simp
                              | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _
                              | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => simp
                            | succ _ => simp
                          | zero => simp
                        | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
                        | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => simp
                      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _
                      | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => simp
                    | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _
                    | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => simp
                  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
                  | letE _ _ _ _ | lit _ | proj _ _ _ => simp
                | succ _ => simp
              | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
              | letE _ _ _ _ | lit _ | proj _ _ _ => simp
            | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
            | letE _ _ _ _ | lit _ | proj _ _ _ => simp
          | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
          | letE _ _ _ _ | lit _ | proj _ _ _ => simp
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
        | lit _ | proj _ _ _ => rfl

@[simp] theorem charOfNatTyOkFO_eq (o : Option (ConstantInfo md)) :
    charOfNatTyOkFO o = charOfNatTyOk o := by
  cases o with
  | none => rfl
  | some ci =>
    simp only [charOfNatTyOkFO, charOfNatTyOk]
    cases ci.toConstantVal.type with
    | forallE dom body _ =>
      simp only [isConstNilFO_eq]
      cases dom with
      | const c1 us1 =>
        cases us1 with
        | nil =>
          cases body with
          | const c2 us2 =>
            cases us2 with
            | nil =>
              have h1 : (Expr.const c1 [] == Expr.const natName []) = (c1 == natName) := by
                rw [Bool.eq_iff_iff]; simp
              have h2 : (Expr.const c2 [] == Expr.const charName []) = (c2 == charName) := by
                rw [Bool.eq_iff_iff]; simp
              rw [h1, h2]
            | cons _ _ => simp
          | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
          | letE _ _ _ _ | lit _ | proj _ _ _ => simp
        | cons _ _ => simp
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ => simp
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => simp

@[simp] theorem stringOfListTyOkFO_eq (o : Option (ConstantInfo md)) :
    stringOfListTyOkFO o = stringOfListTyOk o := by
  cases o with
  | none => rfl
  | some ci =>
    simp only [stringOfListTyOkFO, stringOfListTyOk]
    cases ci.toConstantVal.type with
    | forallE dom body _ =>
      simp only [isConstNilFO_eq]
      cases dom with
      | app fn arg =>
        cases fn with
        | const l1 us1 =>
          cases arg with
          | const c1 us2 =>
            cases us2 with
            | nil =>
              cases body with
              | const c2 us3 =>
                cases us3 with
                | nil =>
                  simp only [keyEqFO_eq, levelListEqFO_eq]
                  have h1 : (Expr.const c1 [] == Expr.const charName []) = (c1 == charName) := by
                    rw [Bool.eq_iff_iff]; simp
                  have h2 : (Expr.const c2 [] == Expr.const stringName []) = (c2 == stringName) := by
                    rw [Bool.eq_iff_iff]; simp
                  rw [h1, h2]
                  rw [Bool.eq_iff_iff]
                  simp only [Bool.and_eq_true, beq_iff_eq]
                  constructor <;> (intro h; simp_all)
                | cons _ _ => simp
              | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
              | letE _ _ _ _ | lit _ | proj _ _ _ => simp
            | cons _ _ => simp
          | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
          | letE _ _ _ _ | lit _ | proj _ _ _ => simp
        | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
        | letE _ _ _ _ | lit _ | proj _ _ _ => simp
      | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ => simp
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => simp

/-! ## First-order `natOp` / `divMod` specifications -/

@[simp] theorem natOpDepsFO_eq (c : Key md) : natOpDepsFO c = natOpDeps c := by
  simp only [natOpDepsFO, natOpDeps, keyEqFO_eq, beq_iff_eq]

@[simp] theorem natOpResultFO_eq (c : Key md) (a b : Nat) :
    natOpResultFO c a b = natOpResultExec c a b := by
  unfold natOpResultFO natOpResultExec natOpResult
  simp only [keyEqFO_eq, beq_iff_eq, natBeq_eq_true, natBle_eq_true_iff]
  by_cases hpow : c = natPowName
  · subst hpow
    have h1 : (natPowName : Key md) ≠ natPredName := by cases md <;> decide
    have h2 : (natPowName : Key md) ≠ natAddName := by cases md <;> decide
    have h3 : (natPowName : Key md) ≠ natSubName := by cases md <;> decide
    have h4 : (natPowName : Key md) ≠ natMulName := by cases md <;> decide
    simp only [h1, h2, h3, h4, ↓reduceIte]
    split <;> simp_all
  · by_cases hshl : c = natShiftLeftName
    · subst hshl
      have h1 : (natShiftLeftName : Key md) ≠ natPredName := by cases md <;> decide
      have h2 : (natShiftLeftName : Key md) ≠ natAddName := by cases md <;> decide
      have h3 : (natShiftLeftName : Key md) ≠ natSubName := by cases md <;> decide
      have h4 : (natShiftLeftName : Key md) ≠ natMulName := by cases md <;> decide
      have h5 : (natShiftLeftName : Key md) ≠ natPowName := by cases md <;> decide
      have h6 : (natShiftLeftName : Key md) ≠ natDivName := by cases md <;> decide
      have h7 : (natShiftLeftName : Key md) ≠ natModName := by cases md <;> decide
      have h8 : (natShiftLeftName : Key md) ≠ natGcdName := by cases md <;> decide
      have h9 : (natShiftLeftName : Key md) ≠ natLandName := by cases md <;> decide
      have h10 : (natShiftLeftName : Key md) ≠ natLorName := by cases md <;> decide
      have h11 : (natShiftLeftName : Key md) ≠ natXorName := by cases md <;> decide
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ↓reduceIte]
      split <;> simp_all
    · simp only [hpow, hshl, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true]

theorem natOpResultFO_sound {c : Key md} {a b : Nat} {r : Expr md}
    (h : natOpResultFO c a b = some r) : natOpResult c a b = some r := by
  rw [natOpResultFO_eq] at h
  exact natOpResultExec_sound h

@[simp] theorem natOpEquationsFO_eq (d : Nat) (c : Key md) :
    natOpEquationsFO d c = natOpEquations d c := by
  simp only [natOpEquationsFO, natOpEquations, mkApp1Const, mkApp2Const, keyEqFO_eq, beq_iff_eq]

@[simp] theorem divModCertStmtsFO_eq (c : Key md) :
    divModCertStmtsFO c = divModCertStmts c := by
  simp only [divModCertStmtsFO, divModCertStmts, mkApp2Const, mkEqBoolFO, mkEqNatFO,
    keyEqFO_eq, beq_iff_eq]

/-! ## First-order canonical equality, `basisPinHit`, and `quotPinHit` -/

theorem canonNameIdxGo_eq (n : LevelParam) :
    ∀ (idx : Nat) (ps : List LevelParam),
      canonNameIdxGo n idx ps =
        match ps.findIdx? (fun p => p == n) with
        | some i => idx + i
        | none => n
  | _, [] => rfl
  | idx, p :: ps => by
    simp only [canonNameIdxGo, List.findIdx?_cons]
    by_cases h : p = n
    · subst h; simp
    · have hne : Nat.beq p n = false := natBeq_eq_false_of_ne h
      have hbeq : (p == n) = false := (natBeq_eq_beq p n).symm.trans hne
      simp only [hne, hbeq, Bool.false_eq_true, ↓reduceIte, canonNameIdxGo_eq n (idx + 1) ps]
      cases ps.findIdx? (fun p => p == n) with
      | none => simp
      | some i =>
        have hsum : idx + 1 + i = idx + (i + 1) := by omega
        simpa using hsum

@[simp] theorem canonNameIdxFO_eq (ps : List LevelParam) (n : LevelParam) :
    canonNameIdxFO ps n = canonNameMap ps n := by
  unfold canonNameIdxFO canonNameMap
  rw [canonNameIdxGo_eq]
  cases ps.findIdx? (fun p => p == n) <;> simp

@[simp] theorem canonLevelFO_eq (ps : List LevelParam) :
    ∀ l : Level, canonLevelFO ps l = canonLevel (canonNameMap ps) l
  | .zero => rfl
  | .succ l => by simp only [canonLevelFO, canonLevel, canonLevelFO_eq ps l]
  | .max a b => by
    simp only [canonLevelFO, canonLevel, canonLevelFO_eq ps a, canonLevelFO_eq ps b]
  | .imax a b => by
    simp only [canonLevelFO, canonLevel, canonLevelFO_eq ps a, canonLevelFO_eq ps b]
  | .param n => by simp only [canonLevelFO, canonLevel, canonNameIdxFO_eq]

@[simp] theorem canonLevelListEqFO_eq (ps ps' : List LevelParam) :
    ∀ (xs ys : List Level),
      canonLevelListEqFO ps ps' xs ys =
        (xs.map (canonLevel (canonNameMap ps)) == ys.map (canonLevel (canonNameMap ps')))
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [canonLevelListEqFO, levelEqFO_eq, canonLevelFO_eq,
      canonLevelListEqFO_eq ps ps' xs ys]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, List.map_cons, List.cons.injEq]

@[simp] theorem canonExprEqFO_eq (ps ps' : List LevelParam) :
    ∀ (a b : Expr md),
      canonExprEqFO ps ps' a b =
        canonExprEqFast (canonNameMap ps) (canonNameMap ps') a b
  | .bvar i, b => by
    cases b <;> simp [canonExprEqFO, canonExprEqFast, natBeq_eq_beq]
  | .fvar i t, b => by
    cases b with
    | fvar j t' =>
      simp only [canonExprEqFO, canonExprEqFast, natBeq_eq_beq, canonExprEqFO_eq ps ps' t t']
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .sort u, b => by
    cases b with
    | sort v =>
      simp only [canonExprEqFO, canonExprEqFast, levelEqFO_eq, canonLevelFO_eq]
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .const n us, b => by
    cases b with
    | const n' us' =>
      simp only [canonExprEqFO, canonExprEqFast, keyEqFO_eq, canonLevelListEqFO_eq]
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .app f a, b => by
    cases b with
    | app f' a' =>
      simp only [canonExprEqFO, canonExprEqFast,
        canonExprEqFO_eq ps ps' f f', canonExprEqFO_eq ps ps' a a']
    | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .lam t body _, b => by
    cases b with
    | lam t' body' _ =>
      simp only [canonExprEqFO, canonExprEqFast,
        canonExprEqFO_eq ps ps' t t', canonExprEqFO_eq ps ps' body body']
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .forallE t body _, b => by
    cases b with
    | forallE t' body' _ =>
      simp only [canonExprEqFO, canonExprEqFast,
        canonExprEqFO_eq ps ps' t t', canonExprEqFO_eq ps ps' body body']
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  | .letE t v body l, b => by
    cases b with
    | letE t' v' body' l' =>
      simp only [canonExprEqFO, canonExprEqFast, letMetaEqFO_eq,
        canonExprEqFO_eq ps ps' t t', canonExprEqFO_eq ps ps' v v',
        canonExprEqFO_eq ps ps' body body']
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | lit _ | proj _ _ _ => rfl
  | .lit l, b => by
    cases b with
    | lit l' => simp only [canonExprEqFO, canonExprEqFast, litEqFO_eq]
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | proj _ _ _ => rfl
  | .proj s i e, b => by
    cases b with
    | proj s' i' e' =>
      simp only [canonExprEqFO, canonExprEqFast, keyEqFO_eq, natBeq_eq_beq,
        canonExprEqFO_eq ps ps' e e']
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | lit _ => rfl

@[simp] theorem constantValCanonEqFO_eq (cv cv' : ConstantVal md) :
    constantValCanonEqFO cv cv' = ConstantVal.canonEq cv cv' := by
  have h1 : constantValCanonEqFO cv cv' = ConstantVal.canonEqFast cv cv' := by
    simp only [constantValCanonEqFO, ConstantVal.canonEqFast, keyEqFO_eq, natBeq_eq_beq,
      canonExprEqFO_eq]
  rw [h1, ConstantVal.canonEq_eq_canonEqFast]

@[simp] theorem canonRulesEqFO_eq (ps ps' : List LevelParam) :
    ∀ (rs rs' : List (RecRule md)),
      canonRulesEqFO ps ps' rs rs' =
        canonRulesEqFast (canonNameMap ps) (canonNameMap ps') rs rs'
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | r :: rs, r' :: rs' => by
    cases r; cases r'
    simp only [canonRulesEqFO, canonRulesEqFast, keyEqFO_eq, recRuleFireEqFO_eq, boolEqFO_eq,
      canonExprEqFO_eq, canonRulesEqFO_eq ps ps' rs rs']
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, natBeq_eq_true, beq_iff_eq, RecRule.mk.injEq]
    constructor <;> (intro h; simp_all)

@[simp] theorem canonInfoEqFO_eq (a b : ConstantInfo md) :
    canonInfoEqFO a b = ConstantInfo.canonEq a b := by
  rw [ConstantInfo.canonEq_eq_canonEqFast]
  cases a with
  | axiomInfo cv =>
    cases b with
    | axiomInfo cv' =>
      simp only [canonInfoEqFO, ConstantInfo.canonEqFast, constantValCanonEqFO_eq,
        ConstantVal.canonEq_eq_canonEqFast]
    | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
    | projInfo _ => rfl
  | defnInfo cv v h =>
    cases b with
    | defnInfo cv' v' h' =>
      simp only [canonInfoEqFO, ConstantInfo.canonEqFast, constantValCanonEqFO_eq,
        ConstantVal.canonEq_eq_canonEqFast, canonExprEqFO_eq, reducibilityHintEqFO_eq]
    | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
    | projInfo _ => rfl
  | thmInfo cv v =>
    cases b with
    | thmInfo cv' v' =>
      simp only [canonInfoEqFO, ConstantInfo.canonEqFast, constantValCanonEqFO_eq,
        ConstantVal.canonEq_eq_canonEqFast, canonExprEqFO_eq]
    | axiomInfo _ | defnInfo _ _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
    | projInfo _ => rfl
  | indInfo cv _ =>
    cases b with
    | indInfo cv' _ =>
      simp only [canonInfoEqFO, ConstantInfo.canonEqFast, constantValCanonEqFO_eq,
        ConstantVal.canonEq_eq_canonEqFast]
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _
    | projInfo _ => rfl
  | ctorInfo cv nP nF =>
    cases b with
    | ctorInfo cv' nP' nF' =>
      simp only [canonInfoEqFO, ConstantInfo.canonEqFast, constantValCanonEqFO_eq,
        ConstantVal.canonEq_eq_canonEqFast, natBeq_eq_beq]
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
    | projInfo _ => rfl
  | recInfo cv mI rP rules =>
    cases b with
    | recInfo cv' mI' rP' rules' =>
      simp only [canonInfoEqFO, ConstantInfo.canonEqFast, constantValCanonEqFO_eq,
        ConstantVal.canonEq_eq_canonEqFast, natBeq_eq_beq, canonRulesEqFO_eq]
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
    | projInfo _ => rfl
  | projInfo t =>
    cases b with
    | projInfo t' => simp only [canonInfoEqFO, ConstantInfo.canonEqFast, projTableEqFO_eq]
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
    | recInfo _ _ _ _ => rfl

@[simp] theorem canonInfoListEqFO_eq :
    ∀ (xs ys : List (ConstantInfo md)), canonInfoListEqFO xs ys = canonEqList xs ys
  | [], [] => by rw [canonEqList_eq_canonEqListFast]; rfl
  | [], _ :: _ => by rw [canonEqList_eq_canonEqListFast]; rfl
  | _ :: _, [] => by rw [canonEqList_eq_canonEqListFast]; rfl
  | x :: xs, y :: ys => by
    rw [canonEqList_eq_canonEqListFast]
    simp only [canonInfoListEqFO, canonEqListFast, canonInfoEqFO_eq,
      ConstantInfo.canonEq_eq_canonEqFast, canonInfoListEqFO_eq xs ys,
      canonEqList_eq_canonEqListFast]

@[simp] theorem blockNamesMatchFO_eq :
    ∀ (xs ys : List (ConstantInfo md)),
      blockNamesMatchFO xs ys = (xs.map (·.name) == ys.map (·.name))
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [blockNamesMatchFO, keyEqFO_eq, blockNamesMatchFO_eq xs ys]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, List.map_cons, List.cons.injEq]

@[simp] theorem basisPinHitFO_eq (block : List (ConstantInfo md)) :
    basisPinHitFO block = basisPinHit block := by
  unfold basisPinHitFO basisPinHitKindFO basisPinHit
  simp only [blockNamesMatchFO_eq, canonInfoListEqFO_eq, List.find?_cons, List.find?_nil]
  cases ((BasisKind.decls (md := md) .eqK).map (·.name) == block.map (·.name)) with
  | true => rfl
  | false =>
    cases ((BasisKind.decls (md := md) .natK).map (·.name) == block.map (·.name)) with
    | true => rfl
    | false =>
      cases ((BasisKind.decls (md := md) .punitK).map (·.name) == block.map (·.name)) with
      | true => rfl
      | false =>
        cases ((BasisKind.decls (md := md) .emptyK).map (·.name) == block.map (·.name)) with
        | true => rfl
        | false =>
          cases ((BasisKind.decls (md := md) .falseK).map (·.name) == block.map (·.name)) with
          | true => rfl
          | false => rfl

@[simp] theorem quotPinHitFO_eq (k : QuotKind) (cv : ConstantVal md) :
    quotPinHitFO k cv = quotPinHit k cv := by
  cases k <;> simp [quotPinHitFO, quotPinHit, BasisKind.decls, QuotKind.slot, quotBasis]

@[simp] theorem quotSoundAxiomCanonEqFO_eq (cv : ConstantVal md) :
    quotSoundAxiomCanonEqFO cv =
      ConstantInfo.canonEq (.axiomInfo cv) (quotBasis.getD 4 (.axiomInfo default)) := by
  rw [ConstantInfo.canonEq_eq_canonEqFast]
  simp only [quotSoundAxiomCanonEqFO, constantValCanonEqFO_eq, ConstantVal.canonEq_eq_canonEqFast]
  rfl

/-! ## First-order `Roles` evidence, dependency, anchor-pin, and `evidenceAllowed` helpers -/

@[simp] theorem keyIsCompilerTrustAxiomFO_eq (k : Key md) :
    keyIsCompilerTrustAxiomFO k = k.isCompilerTrustAxiom := by
  cases k with
  | id _ => rfl
  | aux _ _ => rfl
  | role r => cases r <;> rfl

@[simp] theorem keyIsCompilerTrustOpaqueFO_eq (k : Key md) :
    keyIsCompilerTrustOpaqueFO k = k.isCompilerTrustOpaque := by
  cases k with
  | id _ => rfl
  | aux _ _ => rfl
  | role r => cases r <;> rfl

@[simp] theorem keyIsCompilerTrustFO_eq (k : Key md) :
    keyIsCompilerTrustFO k = k.isCompilerTrust := by
  cases k with
  | id _ => rfl
  | aux _ _ => rfl
  | role r => cases r <;> rfl

@[simp] theorem keyIsTrustCompilerFO_eq (k : Key md) :
    keyIsTrustCompilerFO k = k.isTrustCompiler := by
  cases k with
  | id _ => rfl
  | aux _ _ => rfl
  | role r => cases r <;> rfl

@[simp] theorem keyIsModelSuffixFO_eq (k : Key md) :
    keyIsModelSuffixFO k = k.isModelSuffix := by
  cases k with
  | id _ => rfl
  | role _ => rfl
  | aux _ d => cases d <;> rfl

@[simp] theorem keyIsProjFnShapeFO_eq (k : Key md) :
    keyIsProjFnShapeFO k = k.isProjFnShape := by
  cases k with
  | id _ => rfl
  | role _ => rfl
  | aux _ d => cases d <;> rfl

@[simp] theorem opRole?FO_eq (c : Key md) : opRole?FO c = opRole? c := by
  cases c with
  | id _ => rfl
  | aux _ _ => rfl
  | role r => cases r <;> rfl

@[simp] theorem evidencesOfFO_eq (r : Role) :
    ∀ ev : Evidences md, evidencesOfFO r ev = ev.of r
  | [] => rfl
  | entry :: rest => by
    simp only [evidencesOfFO, Evidences.of, List.find?_cons, roleEqFO_eq]
    cases (entry.1 == r) with
    | true => rfl
    | false => exact evidencesOfFO_eq r rest

@[simp] theorem allEvidenceDefeqFO_eq :
    ∀ es : List (Evidence (Key md × Expr md)),
      allEvidenceDefeqFO es = es.all (·.isDefeqKind true)
  | [] => rfl
  | e :: rest => by
    cases e with
    | defeq =>
      simp only [allEvidenceDefeqFO, List.all_cons, Evidence.isDefeqKind, Bool.true_and,
        allEvidenceDefeqFO_eq rest]
    | proof _ =>
      simp [allEvidenceDefeqFO, Evidence.isDefeqKind]

@[simp] theorem evidenceDefeqOkFO_eq (ev : Evidences md) (c : Key md) :
    evidenceDefeqOkFO ev c = evidenceDefeqOk ev c := by
  simp only [evidenceDefeqOkFO, evidenceDefeqOk, opRole?FO_eq]
  cases opRole? c with
  | none => rfl
  | some r =>
    simp only [evidencesOfFO_eq, natOpEquationsFO_eq, allEvidenceDefeqFO_eq, natBeq_eq_beq]

@[simp] theorem extractEvidenceProofsFO_eq :
    ∀ es : List (Evidence (Key md × Expr md)),
      extractEvidenceProofsFO es =
        es.mapM (fun | .proof (_, v) => some v | .defeq => none)
  | [] => rfl
  | e :: rest => by
    cases e with
    | defeq => rfl
    | proof kv =>
      simp only [extractEvidenceProofsFO, List.mapM_cons, ← extractEvidenceProofsFO_eq rest]
      cases extractEvidenceProofsFO rest <;> rfl

@[simp] theorem evidenceProofsFO_eq (ev : Evidences md) (c : Key md) :
    evidenceProofsFO ev c = evidenceProofs ev c := by
  simp only [evidenceProofsFO, evidenceProofs, opRole?FO_eq]
  cases opRole? c with
  | none => rfl
  | some r =>
    simp only [evidencesOfFO_eq, divModCertStmtsFO_eq, natBeq_eq_beq]
    cases ((ev.of r).length == (divModCertStmts c).length) with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      generalize ev.of r = es
      induction es with
      | nil => rfl
      | cons e rest ih =>
        cases e with
        | defeq => rfl
        | proof kv =>
          simp only [extractEvidenceProofsFO, List.mapM_cons, ← ih]
          cases extractEvidenceProofsFO rest <;> rfl

theorem mapRoleKeyAppendFO_eq (acc : List (Key md)) :
    ∀ rs : List Role, mapRoleKeyAppendFO acc rs = rs.map roleKey ++ acc
  | [] => rfl
  | r :: rest => by
    simp only [mapRoleKeyAppendFO, List.map_cons, List.cons_append,
      mapRoleKeyAppendFO_eq acc rest]

theorem rolesBlockKeysFO_eq :
    ∀ rs : List Role,
      (rolesBlockKeysFO (md := md) rs) = (rs.flatMap Role.block).map roleKey
  | [] => rfl
  | r :: rest => by
    simp only [rolesBlockKeysFO, List.flatMap_cons, List.map_append, mapRoleKeyAppendFO_eq,
      rolesBlockKeysFO_eq rest]

@[simp] theorem evidenceDepKeysFO_eq (c : Key md) :
    evidenceDepKeysFO c = evidenceDepKeys c := by
  simp only [evidenceDepKeysFO, evidenceDepKeys, opRole?FO_eq]
  cases opRole? c with
  | none => rfl
  | some r => exact rolesBlockKeysFO_eq r.deps

theorem recRulesRefExprsFO_eq :
    ∀ rules : List (RecRule md),
      recRulesRefExprsFO rules =
        rules.flatMap (fun rl => rl.rhs :: match rl.fire with | .nested _ ps => ps | _ => [])
  | [] => rfl
  | rl :: rest => by
    simp only [recRulesRefExprsFO, List.flatMap_cons, recRulesRefExprsFO_eq rest]
    cases rl.fire <;> rfl

@[simp] theorem constantInfoRefExprsFO_eq (ci : ConstantInfo md) :
    constantInfoRefExprsFO ci = ci.refExprs := by
  cases ci with
  | recInfo cv _ _ rules =>
    simp only [constantInfoRefExprsFO, ConstantInfo.refExprs]
    congr 1
    induction rules with
    | nil => rfl
    | cons rl rest ih =>
      simp only [recRulesRefExprsFO, List.flatMap_cons, ih]
      cases rl.fire <;> rfl
  | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _
  | projInfo _ => rfl

theorem recRulesRefKeysFO_eq :
    ∀ rules : List (RecRule md), recRulesRefKeysFO rules = rules.map (·.ctor)
  | [] => rfl
  | rl :: rest => by simp only [recRulesRefKeysFO, List.map_cons, recRulesRefKeysFO_eq rest]

@[simp] theorem constantInfoRefKeysFO_eq (ci : ConstantInfo md) :
    constantInfoRefKeysFO ci = ci.refKeys := by
  cases ci with
  | indInfo _ caps =>
    cases h : caps.etaCtor <;> simp [constantInfoRefKeysFO, ConstantInfo.refKeys, h]
  | recInfo _ _ _ rules =>
    simp only [constantInfoRefKeysFO, ConstantInfo.refKeys, recRulesRefKeysFO_eq]
  | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | projInfo _ => rfl

@[simp] theorem anchorMismatch?FO_eq (cv : ConstantVal md) :
    anchorMismatch?FO cv = anchorMismatch? cv := by
  unfold anchorMismatch?FO anchorMismatch?
  cases installAnchorPin? cv.name with
  | none => rfl
  | some pin => simp only [constantValMatchesPinFO_eq]

/-- Static `Role.evidenceAllowedFO` matches `(Role.spec r).evidenceAllowed` for all 108 roles
and all three modes. -/
@[simp] theorem Role.evidenceAllowedFO_eq (r : Role) :
    r.evidenceAllowedFO = (Role.spec (md := md) r).evidenceAllowed := by
  cases r <;> cases md <;> rfl

end Ix.Kernel
