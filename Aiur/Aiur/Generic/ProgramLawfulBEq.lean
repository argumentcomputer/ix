import Aiur.Generic.LawfulBEq
import Aiur.Optimized.SimplifyExpr.Defs

/-!
# `==` on programs is equality

`Aiur.Program` (core Aiur; the static tables of a prepared source are one) and
`Aiur.Generic.Program` (the prepared program) compare with derived `BEq` instances, and so do the
declaration types inside them. A derived `BEq` comes with no proof that `a == b` gives `a = b`, so
a run that prints `prepared.program == emitted` evaluated a Boolean that no theorem related to the
equation `prepared.program = emitted` (the `Matches` predicates of the verifier programs are such
equations).

This file supplies the proofs, for every type between the expressions and the two program types:

* core Aiur: `Value` (so `Constant`), `Pattern` and `Expr` compare with hand-written functions.
  `Optimized.SimplifyExpr` proves `a == b → a = b` for `Pattern` and `Expr`; here are the same for
  `Value`, the reflexivity of all three, and the `LawfulBEq` instances. Then the deriving handler's
  instances for `ConstructorDecl`, `EnumDecl`, `MapDecl`, `Table`, `Function` and `Program`;
* generic Aiur: `Generic.LawfulBEq` has `Pattern` and `Expr`; here are the deriving handler's
  instances for `Function`, `ConstructorDecl`, `EnumDecl`, `StructDecl`, `Table`, `MapDecl`,
  `AliasDecl`, `ConstDecl` and `Program`.

`Program.eq_of_beq` (both namespaces) and `Generic.program_tables_eq_of_beq` state the consequence
in the form a run evaluates.
-/

namespace Aiur

variable {α Address : Type}

/-! ## Core Aiur: values -/

mutual
  theorem value_eq_of_beq [BEq α] [LawfulBEq α] [BEq Address] [LawfulBEq Address] :
      ∀ (a b : Value α Address), Value.beq a b = true → a = b
    | .field x, b, h => by
      cases b with
      | field y => simp only [Value.beq, beq_iff_eq] at h; rw [h]
      | _ => simp [Value.beq] at h
    | .tuple xs, b, h => by
      cases b with
      | tuple ys => simp only [Value.beq] at h; rw [valueList_eq_of_beq xs ys h]
      | _ => simp [Value.beq] at h
    | .ptr t x, b, h => by
      cases b with
      | ptr u y =>
        simp only [Value.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, h.2]
      | _ => simp [Value.beq] at h
    | .construct e c xs, b, h => by
      cases b with
      | construct e' c' ys =>
        simp only [Value.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1, h.1.2, valueList_eq_of_beq xs ys h.2]
      | _ => simp [Value.beq] at h

  theorem valueList_eq_of_beq [BEq α] [LawfulBEq α] [BEq Address] [LawfulBEq Address] :
      ∀ (xs ys : List (Value α Address)), Value.listBeq xs ys = true → xs = ys
    | [], ys, h => by
      cases ys with
      | nil => rfl
      | cons y ys => simp [Value.listBeq] at h
    | x :: xs, ys, h => by
      cases ys with
      | nil => simp [Value.listBeq] at h
      | cons y ys =>
        simp only [Value.listBeq, Bool.and_eq_true] at h
        rw [value_eq_of_beq x y h.1, valueList_eq_of_beq xs ys h.2]
end

mutual
  theorem value_beq_refl [BEq α] [ReflBEq α] [BEq Address] [ReflBEq Address] :
      ∀ (a : Value α Address), Value.beq a a = true
    | .field _ => by simp [Value.beq]
    | .tuple xs => by simp [Value.beq, valueList_beq_refl xs]
    | .ptr _ _ => by simp [Value.beq]
    | .construct _ _ xs => by simp [Value.beq, valueList_beq_refl xs]

  theorem valueList_beq_refl [BEq α] [ReflBEq α] [BEq Address] [ReflBEq Address] :
      ∀ (xs : List (Value α Address)), Value.listBeq xs xs = true
    | [] => by simp [Value.listBeq]
    | x :: xs => by simp [Value.listBeq, value_beq_refl x, valueList_beq_refl xs]
end

/-- `==` on values is reflexive. -/
instance [BEq α] [ReflBEq α] [BEq Address] [ReflBEq Address] : ReflBEq (Value α Address) where
  rfl := value_beq_refl _

/-- `==` on values is equality. -/
instance [BEq α] [LawfulBEq α] [BEq Address] [LawfulBEq Address] :
    LawfulBEq (Value α Address) where
  rfl := value_beq_refl _
  eq_of_beq := value_eq_of_beq _ _

/-! ## Core Aiur: patterns and expressions -/

mutual
  theorem pattern_beq_refl [BEq α] [ReflBEq α] : ∀ (a : Pattern α), Pattern.beq a a = true
    | .literal _ => by simp [Pattern.beq]
    | .wildcard => by simp [Pattern.beq]
    | .bind _ => by simp [Pattern.beq]
    | .tuple xs => by simp [Pattern.beq, patternList_beq_refl xs]
    | .construct _ _ xs => by simp [Pattern.beq, patternList_beq_refl xs]

  theorem patternList_beq_refl [BEq α] [ReflBEq α] :
      ∀ (xs : List (Pattern α)), Pattern.listBeq xs xs = true
    | [] => by simp [Pattern.listBeq]
    | x :: xs => by simp [Pattern.listBeq, pattern_beq_refl x, patternList_beq_refl xs]
end

/-- `==` on core patterns is reflexive. -/
instance [BEq α] [ReflBEq α] : ReflBEq (Pattern α) where
  rfl := pattern_beq_refl _

/-- `==` on core patterns is equality. -/
instance [BEq α] [LawfulBEq α] : LawfulBEq (Pattern α) where
  rfl := pattern_beq_refl _
  eq_of_beq := Optimized.SimplifyExpr.pattern_eq_of_beq

mutual
  theorem expr_beq_refl [BEq α] [ReflBEq α] : ∀ (a : Expr α), Expr.beq a a = true
    | .literal _ => by simp [Expr.beq]
    | .var _ => by simp [Expr.beq]
    | .tuple xs => by simp [Expr.beq, exprList_beq_refl xs]
    | .construct _ _ xs => by simp [Expr.beq, exprList_beq_refl xs]
    | .project v _ => by simp [Expr.beq, expr_beq_refl v]
    | .letValue _ v body => by simp [Expr.beq, expr_beq_refl v, expr_beq_refl body]
    | .store v => by simp [Expr.beq, expr_beq_refl v]
    | .load p => by simp [Expr.beq, expr_beq_refl p]
    | .hint _ k _ => by simp [Expr.beq, expr_beq_refl k]
    | .neg v => by simp [Expr.beq, expr_beq_refl v]
    | .binary _ l r => by simp [Expr.beq, expr_beq_refl l, expr_beq_refl r]
    | .assertEq _ l r => by simp [Expr.beq, expr_beq_refl l, expr_beq_refl r]
    | .ptrEq l r => by simp [Expr.beq, expr_beq_refl l, expr_beq_refl r]
    | .call _ xs => by simp [Expr.beq, exprList_beq_refl xs]
    | .matchValue s arms => by simp [Expr.beq, expr_beq_refl s, exprArms_beq_refl arms]

  theorem exprList_beq_refl [BEq α] [ReflBEq α] :
      ∀ (xs : List (Expr α)), Expr.listBeq xs xs = true
    | [] => by simp [Expr.listBeq]
    | x :: xs => by simp [Expr.listBeq, expr_beq_refl x, exprList_beq_refl xs]

  theorem exprArms_beq_refl [BEq α] [ReflBEq α] :
      ∀ (xs : List (Pattern α × Expr α)), Expr.armsBeq xs xs = true
    | [] => by simp [Expr.armsBeq]
    | (_, e) :: xs => by simp [Expr.armsBeq, expr_beq_refl e, exprArms_beq_refl xs]
end

/-- `==` on core expressions is reflexive. -/
instance [BEq α] [ReflBEq α] : ReflBEq (Expr α) where
  rfl := expr_beq_refl _

/-- `==` on core expressions is equality. -/
instance [BEq α] [LawfulBEq α] : LawfulBEq (Expr α) where
  rfl := expr_beq_refl _
  eq_of_beq := Optimized.SimplifyExpr.expr_eq_of_beq

/-! ## Core Aiur: declarations and programs -/

deriving instance ReflBEq, LawfulBEq for ConstructorDecl
deriving instance ReflBEq, LawfulBEq for EnumDecl
deriving instance ReflBEq, LawfulBEq for MapDecl
deriving instance ReflBEq, LawfulBEq for Table
deriving instance ReflBEq, LawfulBEq for Function
deriving instance ReflBEq, LawfulBEq for Program

/-- **`==` on core programs is equality.** -/
theorem Program.eq_of_beq [BEq α] [LawfulBEq α] {p q : Program α} (h : (p == q) = true) :
    p = q :=
  LawfulBEq.eq_of_beq h

namespace Generic

/-! ## Generic Aiur: reflexivity over a reflexive leaf type

`Generic.LawfulBEq` proves reflexivity of `==` on `Pattern α` and `Expr α` over a lawful `α`. The
deriving handler's `ReflBEq` instance of a structure over `α` assumes only `ReflBEq α`, so the
same is needed over a reflexive `α`. -/

mutual
  theorem pattern_beq_refl [BEq α] [ReflBEq α] : ∀ (a : Pattern α), Pattern.beq a a = true
    | .literal _ => by simp [Pattern.beq]
    | .wildcard => by simp [Pattern.beq]
    | .bind _ => by simp [Pattern.beq]
    | .global _ _ => by simp [Pattern.beq]
    | .load p => by simp [Pattern.beq, pattern_beq_refl p]
    | .orElse l r _ => by simp [Pattern.beq, pattern_beq_refl l, pattern_beq_refl r]
    | .tuple xs => by simp [Pattern.beq, patternList_beq_refl xs]
    | .array xs => by simp [Pattern.beq, patternList_beq_refl xs]
    | .repeat p _ => by simp [Pattern.beq, pattern_beq_refl p]
    | .record _ xs => by simp [Pattern.beq, patternList_beq_refl xs]
    | .construct _ _ xs => by simp [Pattern.beq, patternList_beq_refl xs]
    | .constructAs _ _ _ xs => by simp [Pattern.beq, patternList_beq_refl xs]

  theorem patternList_beq_refl [BEq α] [ReflBEq α] :
      ∀ (xs : List (Pattern α)), Pattern.listBeq xs xs = true
    | [] => by simp [Pattern.listBeq]
    | x :: xs => by simp [Pattern.listBeq, pattern_beq_refl x, patternList_beq_refl xs]
end

/-- `==` on patterns is reflexive. -/
instance [BEq α] [ReflBEq α] : ReflBEq (Pattern α) where
  rfl := pattern_beq_refl _

mutual
  theorem expr_beq_refl [BEq α] [ReflBEq α] : ∀ (a : Expr α), Expr.beq a a = true
    | .literal _ => by simp [Expr.beq]
    | .var _ => by simp [Expr.beq]
    | .global _ _ => by simp [Expr.beq]
    | .tuple xs => by simp [Expr.beq, exprList_beq_refl xs]
    | .array xs => by simp [Expr.beq, exprList_beq_refl xs]
    | .repeat v _ => by simp [Expr.beq, expr_beq_refl v]
    | .index v _ => by simp [Expr.beq, expr_beq_refl v]
    | .slice v _ _ => by simp [Expr.beq, expr_beq_refl v]
    | .construct _ _ _ xs => by simp [Expr.beq, exprList_beq_refl xs]
    | .constructAs _ _ _ xs => by simp [Expr.beq, exprList_beq_refl xs]
    | .record _ xs => by simp [Expr.beq, exprList_beq_refl xs]
    | .member v _ => by simp [Expr.beq, expr_beq_refl v]
    | .update _ os => by simp [Expr.beq, exprList_beq_refl os]
    | .builtin _ os => by simp [Expr.beq, exprList_beq_refl os]
    | .project v _ => by simp [Expr.beq, expr_beq_refl v]
    | .letValue _ v body => by simp [Expr.beq, expr_beq_refl v, expr_beq_refl body]
    | .store v => by simp [Expr.beq, expr_beq_refl v]
    | .load p => by simp [Expr.beq, expr_beq_refl p]
    | .hint _ k _ => by simp [Expr.beq, expr_beq_refl k]
    | .neg v => by simp [Expr.beq, expr_beq_refl v]
    | .binary _ l r => by simp [Expr.beq, expr_beq_refl l, expr_beq_refl r]
    | .call _ _ xs => by simp [Expr.beq, exprList_beq_refl xs]
    | .matchValue s arms => by simp [Expr.beq, expr_beq_refl s, exprArms_beq_refl arms]
    | .control _ body => by simp [Expr.beq, expr_beq_refl body]

  theorem exprList_beq_refl [BEq α] [ReflBEq α] :
      ∀ (xs : List (Expr α)), Expr.listBeq xs xs = true
    | [] => by simp [Expr.listBeq]
    | x :: xs => by simp [Expr.listBeq, expr_beq_refl x, exprList_beq_refl xs]

  theorem exprArms_beq_refl [BEq α] [ReflBEq α] :
      ∀ (xs : List (Pattern α × Expr α)), Expr.armsBeq xs xs = true
    | [] => by simp [Expr.armsBeq]
    | (_, e) :: xs => by simp [Expr.armsBeq, expr_beq_refl e, exprArms_beq_refl xs]
end

/-- `==` on expressions is reflexive. -/
instance [BEq α] [ReflBEq α] : ReflBEq (Expr α) where
  rfl := expr_beq_refl _

/-! ## Generic Aiur: declarations and programs -/

deriving instance ReflBEq, LawfulBEq for Function
deriving instance ReflBEq, LawfulBEq for ConstructorDecl
deriving instance ReflBEq, LawfulBEq for EnumDecl
deriving instance ReflBEq, LawfulBEq for StructDecl
deriving instance ReflBEq, LawfulBEq for Table
deriving instance ReflBEq, LawfulBEq for MapDecl
deriving instance ReflBEq, LawfulBEq for AliasDecl
deriving instance ReflBEq, LawfulBEq for ConstDecl
deriving instance ReflBEq, LawfulBEq for Program

/-- **`==` on prepared programs is equality.** -/
theorem Program.eq_of_beq [BEq α] [LawfulBEq α] {p q : Program α} (h : (p == q) = true) :
    p = q :=
  LawfulBEq.eq_of_beq h

/-- **The Boolean a run prints for a prepared source, as the two equations**: the prepared
program is `q` and the static tables are `u`. The `Matches` predicates of the verifier programs
are conjunctions of this shape. -/
theorem program_tables_eq_of_beq [BEq α] [LawfulBEq α] {p q : Program α} {t u : Aiur.Program α}
    (h : (p == q && t == u) = true) : p = q ∧ t = u := by
  rw [Bool.and_eq_true] at h
  exact ⟨Program.eq_of_beq h.1, Aiur.Program.eq_of_beq h.2⟩

end Generic

/-! ## Axiom fence -/

/-- info: 'Aiur.Program.eq_of_beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Program.eq_of_beq

/-- info: 'Aiur.Generic.Program.eq_of_beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Generic.Program.eq_of_beq

/-- info: 'Aiur.Generic.program_tables_eq_of_beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Generic.program_tables_eq_of_beq

end Aiur
