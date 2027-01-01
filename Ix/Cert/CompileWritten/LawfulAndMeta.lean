import Ix.CompileCertified
import IxCK.Ixon.Verify.Framing
import IxCK.Ixon.Verify.ConstantTables

/-! # Scoped `LawfulBEq` instances, §7 circuit-metadata validation, and framing

Provides scoped `LawfulBEq` instances for Ixon and circuit-metadata types
(`Ix.Cert.CompileWritten.LawfulBEq`), soundness of §7 circuit-metadata
validation (`validateCircuitMeta_ok`, `checkCircuitMetaAnon_ok`,
`validateFinalized_ok`), `Ixon.serEnvWithCircuitMeta` framing, and
`checkDecodedRoundTrip_ok`.
-/

namespace Ix.Cert.CompileWritten.LawfulBEq

scoped instance : LawfulBEq ByteArray where
  eq_of_beq {a b} h :=
    congrArg Address.hash (Address.beq_iff_eq.mp (show (Address.mk a == Address.mk b) = true from h))
  rfl {a} := show (Address.mk a == Address.mk a) = true from Address.beq_iff_eq.mpr rfl

scoped instance : LawfulBEq Ixon.CircuitInlinePolicy where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

scoped instance : LawfulBEq Ixon.CircuitRangeCheckMode where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

scoped instance : LawfulBEq Ixon.CircuitRepr where
  eq_of_beq {a b} h := by
    cases a with
    | limbs c1 b1 =>
      cases b <;> try cases h
      change ((c1 == _) && (b1 == _)) = true at h; simp_all
    | flatArray n1 =>
      cases b <;> try cases h
      change (n1 == _) = true at h; simp_all
    | _ => cases b <;> first | rfl | cases h
  rfl {a} := by
    cases a with
    | limbs c b => change ((c == c) && (b == b)) = true; simp
    | flatArray n => change (n == n) = true; simp
    | _ => rfl

scoped instance : LawfulBEq Ixon.CircuitFnSchedule where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqCircuitFnSchedule.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqCircuitFnSchedule.beq]; simp

scoped instance : LawfulBEq Ixon.CircuitBudget where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqCircuitBudget.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqCircuitBudget.beq]; simp

scoped instance : LawfulBEq Ixon.CircuitAiurConfig where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqCircuitAiurConfig.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqCircuitAiurConfig.beq]; simp

scoped instance : LawfulBEq Ixon.CircuitGuessMeta where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqCircuitGuessMeta.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqCircuitGuessMeta.beq]; simp

scoped instance : LawfulBEq Lean.ReducibilityHints where
  eq_of_beq {a b} h := by
    cases a with
    | regular n1 =>
      cases b <;> try cases h
      change (n1 == _) = true at h; simp_all
    | _ => cases b <;> first | rfl | cases h
  rfl {a} := by
    cases a with
    | regular n => change (n == n) = true; simp
    | _ => rfl

scoped instance : LawfulBEq Ixon.RoleBinding where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqRoleBinding.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqRoleBinding.beq]; simp

scoped instance : LawfulBEq Ix.DefKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

scoped instance : LawfulBEq Ix.DefinitionSafety where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

scoped instance : LawfulBEq Ix.QuotKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private theorem univ_eq_of_beq : ∀ {a b : Ixon.Univ}, (a == b) = true → a = b := by
  intro a
  induction a with
  | zero => intro b h; cases b <;> first | rfl | cases h
  | succ x ih =>
    intro b h; cases b <;> try cases h
    exact congrArg _ (ih (show (x == _) = true from h))
  | max x1 x2 ih1 ih2 =>
    intro b h; cases b with
    | max y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | imax x1 x2 ih1 ih2 =>
    intro b h; cases b with
    | imax y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | var x =>
    intro b h; cases b <;> try cases h
    exact congrArg _ (beq_iff_eq.mp (show (x == _) = true from h))

private theorem univ_beq_refl : ∀ a : Ixon.Univ, (a == a) = true := by
  intro a
  induction a with
  | zero => rfl
  | succ _ ih => exact ih
  | max x1 x2 ih1 ih2 =>
    show ((x1 == x1) && (x2 == x2)) = true
    rw [ih1, ih2]; rfl
  | imax x1 x2 ih1 ih2 =>
    show ((x1 == x1) && (x2 == x2)) = true
    rw [ih1, ih2]; rfl
  | var x => exact beq_self_eq_true x

scoped instance : LawfulBEq Ixon.Univ where
  eq_of_beq := univ_eq_of_beq
  rfl := univ_beq_refl _

private theorem expr_eq_of_beq : ∀ {a b : Ixon.Expr}, (a == b) = true → a = b := by
  intro a
  induction a with
  | sort x => intro b h; cases b with | sort y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h
  | var x => intro b h; cases b with | var y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h
  | ref x1 x2 =>
    intro b h; cases b with
    | ref y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      rw [h'.1, h'.2]
    | _ => cases h
  | recur x1 x2 =>
    intro b h; cases b with
    | recur y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      rw [h'.1, h'.2]
    | _ => cases h
  | prj x1 x2 x3 ih =>
    intro b h; cases b with
    | prj y1 y2 y3 =>
      have h' : ((x1 == y1) && ((x2 == y2) && (x3 == y3))) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [beq_iff_eq.mp h'.1, beq_iff_eq.mp h'.2.1, ih h'.2.2]
    | _ => cases h
  | str x => intro b h; cases b with | str y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h
  | nat x => intro b h; cases b with | nat y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h
  | app x1 x2 ih1 ih2 =>
    intro b h; cases b with
    | app y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | lam x1 x2 ih1 ih2 =>
    intro b h; cases b with
    | lam y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | all x1 x2 ih1 ih2 =>
    intro b h; cases b with
    | all y1 y2 =>
      have h' : ((x1 == y1) && (x2 == y2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [ih1 h'.1, ih2 h'.2]
    | _ => cases h
  | letE x1 x2 x3 x4 x5 ih1 ih2 ih3 =>
    intro b h; cases b with
    | letE y1 y2 y3 y4 y5 =>
      have h' : ((x1 == y1) && ((x2 == y2) && ((x3 == y3) && ((x4 == y4) && (x5 == y5))))) = true := h
      simp only [Bool.and_eq_true] at h'
      rcases h' with ⟨e1, e2, e3, e4, e5⟩
      rw [beq_iff_eq.mp e1, beq_iff_eq.mp e2, ih1 e3, ih2 e4, ih3 e5]
    | _ => cases h
  | share x => intro b h; cases b with | share y => exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)) | _ => cases h

private theorem expr_beq_refl : ∀ a : Ixon.Expr, (a == a) = true := by
  intro a
  induction a with
  | sort x | var x | str x | nat x | share x => exact beq_self_eq_true x
  | ref x1 x2 | recur x1 x2 =>
    show ((x1 == x1) && (x2 == x2)) = true
    rw [beq_self_eq_true, beq_self_eq_true]; rfl
  | prj x1 x2 x3 ih =>
    show ((x1 == x1) && ((x2 == x2) && (x3 == x3))) = true
    rw [beq_self_eq_true, beq_self_eq_true, ih]; rfl
  | app x1 x2 ih1 ih2 | lam x1 x2 ih1 ih2 | all x1 x2 ih1 ih2 =>
    show ((x1 == x1) && (x2 == x2)) = true
    rw [ih1, ih2]; rfl
  | letE x1 x2 x3 x4 x5 ih1 ih2 ih3 =>
    show ((x1 == x1) && ((x2 == x2) && ((x3 == x3) && ((x4 == x4) && (x5 == x5))))) = true
    rw [beq_self_eq_true, beq_self_eq_true, ih1, ih2, ih3]; rfl

scoped instance : LawfulBEq Ixon.Expr where
  eq_of_beq := expr_eq_of_beq
  rfl := expr_beq_refl _

scoped instance : LawfulBEq Ixon.Definition where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqDefinition.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqDefinition.beq]; simp

scoped instance : LawfulBEq Ixon.RecursorRule where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqRecursorRule.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqRecursorRule.beq]; simp

scoped instance : LawfulBEq Ixon.Recursor where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqRecursor.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqRecursor.beq]; simp

scoped instance : LawfulBEq Ixon.Axiom where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqAxiom.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqAxiom.beq]; simp

scoped instance : LawfulBEq Ixon.Quotient where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqQuotient.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqQuotient.beq]; simp

private theorem fieldModes_toArray_inj {n : Nat} {a b : Ixon.FieldModes n}
    (h : a.toArray = b.toArray) : a = b := by
  cases a with
  | inherited =>
    cases b with
    | inherited => rfl
    | listed modes hs =>
      simp only [Ixon.FieldModes.toArray] at h
      rw [← h] at hs
      simp at hs
  | listed modes hs =>
    cases b with
    | inherited =>
      simp only [Ixon.FieldModes.toArray] at h
      rw [h] at hs
      simp at hs
    | listed modes' _ =>
      simp only [Ixon.FieldModes.toArray] at h
      cases modes; cases modes'
      simp only at h
      subst h
      rfl

scoped instance : LawfulBEq Ixon.Constructor where
  eq_of_beq {a b} h := by
    cases a with
    | mk u1 l1 c1 p1 f1 fm1 t1 =>
      cases b with
      | mk u2 l2 c2 p2 f2 fm2 t2 =>
        have h' : (((((((u1 == u2) && (l1 == l2)) && (c1 == c2)) && (p1 == p2)) && (f1 == f2)) &&
            (fm1.toArray == fm2.toArray)) && (t1 == t2)) = true := h
        simp only [Bool.and_eq_true, beq_iff_eq] at h'
        rcases h' with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hfm⟩, rfl⟩
        rw [fieldModes_toArray_inj hfm]
  rfl {a} := by
    cases a with
    | mk u l c p f fm t =>
      show (((((((u == u) && (l == l)) && (c == c)) && (p == p)) && (f == f)) &&
        (fm.toArray == fm.toArray)) && (t == t)) = true
      simp

scoped instance : LawfulBEq Ixon.Inductive where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqInductive.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqInductive.beq]; simp

scoped instance : LawfulBEq Ixon.InductiveProj where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqInductiveProj.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqInductiveProj.beq]; simp

scoped instance : LawfulBEq Ixon.ConstructorProj where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqConstructorProj.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqConstructorProj.beq]; simp

scoped instance : LawfulBEq Ixon.RecursorProj where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqRecursorProj.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqRecursorProj.beq]; simp

scoped instance : LawfulBEq Ixon.DefinitionProj where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqDefinitionProj.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqDefinitionProj.beq]; simp

scoped instance : LawfulBEq Ixon.MutConst where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | cases h | (rename_i x y; exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)))
  rfl {a} := by cases a <;> (rename_i x; exact beq_self_eq_true x)

scoped instance : LawfulBEq Ixon.ConstantInfo where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | cases h | (rename_i x y; exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)))
  rfl {a} := by cases a <;> (rename_i x; exact beq_self_eq_true x)

scoped instance : LawfulBEq Ixon.BinderNode where
  eq_of_beq {a b} h := by
    cases a with
    | ifAllZero ps1 m1 =>
      cases b with
      | ifAllZero ps2 m2 =>
        have h' : ((ps1 == ps2) && (m1 == m2)) = true := h
        simp only [Bool.and_eq_true, beq_iff_eq] at h'
        rw [h'.1, h'.2]
      | _ => cases h
    | _ => cases b <;> first | cases h | (rename_i x y; exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)))
  rfl {a} := by
    cases a with
    | ifAllZero ps m =>
      show ((ps == ps) && (m == m)) = true
      rw [beq_self_eq_true, beq_self_eq_true]; rfl
    | _ => rename_i x; exact beq_self_eq_true x

scoped instance : LawfulBEq Ixon.BinderBlock where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqBinderBlock.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqBinderBlock.beq]; simp

scoped instance : LawfulBEq Ixon.Constant where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqConstant.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqConstant.beq]; simp

scoped instance : LawfulBEq Ixon.Comm where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqComm.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqComm.beq]; simp

scoped instance : LawfulBEq Ixon.DataValue where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | cases h | (rename_i x y; exact congrArg _ (beq_iff_eq.mp (show (x == y) = true from h)))
  rfl {a} := by cases a <;> (rename_i x; exact beq_self_eq_true x)

scoped instance : LawfulBEq Lean.BinderInfo where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

scoped instance : LawfulBEq Ixon.ExprMetaData where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl
      | cases h
      | (dsimp only [BEq.beq] at h; rw [Ixon.instBEqExprMetaData.beq] at h; simp_all)
  rfl {a} := by
    cases a <;> first | rfl | (dsimp only [BEq.beq]; rw [Ixon.instBEqExprMetaData.beq]; simp)

scoped instance : LawfulBEq Ixon.ExprMetaArena where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqExprMetaArena.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqExprMetaArena.beq]; simp

scoped instance : LawfulBEq Ixon.AuxLayout where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqAuxLayout.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqAuxLayout.beq]; simp

scoped instance : LawfulBEq Ixon.ConstantMetaInfo where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl
      | cases h
      | (dsimp only [BEq.beq] at h; rw [Ixon.instBEqConstantMetaInfo.beq] at h; simp_all)
  rfl {a} := by
    cases a <;> first | rfl | (dsimp only [BEq.beq]; rw [Ixon.instBEqConstantMetaInfo.beq]; simp)

scoped instance : LawfulBEq Ixon.UnivPatch where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqUnivPatch.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqUnivPatch.beq]; simp

scoped instance : LawfulBEq Ixon.ConstantMeta where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqConstantMeta.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqConstantMeta.beq]; simp

scoped instance : LawfulBEq Ixon.Named where
  eq_of_beq {a b} h := by
    cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqNamed.beq] at h; simp_all
  rfl {a} := by cases a; dsimp only [BEq.beq]; rw [Ixon.instBEqNamed.beq]; simp

end Ix.Cert.CompileWritten.LawfulBEq

namespace Ix.Cert

section LocalLawfulBEq

open scoped Ix.Cert.CompileWritten.LawfulBEq

private theorem circuitMeta_eq_of_beq {a b : Ixon.CircuitMeta} (h : (a == b) = true) : a = b := by
  cases a; cases b; dsimp only [BEq.beq] at h; rw [Ixon.instBEqCircuitMeta.beq] at h; simp_all

theorem const_eq_of_beq {a b : Ixon.Constant} (h : (a == b) = true) : a = b :=
  eq_of_beq h

theorem const_beq_refl (a : Ixon.Constant) : (a == a) = true :=
  beq_self_eq_true a

private theorem hint_eq_of_beq {a b : Lean.ReducibilityHints} (h : (a == b) = true) : a = b :=
  eq_of_beq h

private theorem hint_beq_refl (a : Lean.ReducibilityHints) : (a == a) = true :=
  beq_self_eq_true a

theorem opt_const_eq_of_beq {x y : Option Ixon.Constant} (h : (x == y) = true) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h | (exact congrArg some (const_eq_of_beq h))

theorem opt_const_beq_refl (x : Option Ixon.Constant) : (x == x) = true := by
  cases x <;> first | rfl | exact const_beq_refl _

theorem opt_hint_eq_of_beq {x y : Option Lean.ReducibilityHints} (h : (x == y) = true) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h | (exact congrArg some (hint_eq_of_beq h))

/-! ## §7 circuit-metadata validation soundness -/

/-- Validated §7 circuit metadata against `artifact`: every referenced address
is 32 bytes and present in `artifact.consts`, and `Ixon.CircuitMeta.serSection`
round-trips canonically through `Ixon.CircuitMeta.getSection` with exact EOF. -/
structure CircuitMetaValid (artifact : Ixon.Env) (cm : Ixon.CircuitMeta) : Prop where
  byAddress : ∀ p ∈ cm.byAddress, p.1.hash.size = 64 ∧ artifact.consts.contains p.1 = true
  guesses : ∀ g ∈ cm.guesses,
    g.subject.hash.size = 64 ∧ artifact.consts.contains g.subject = true ∧
    g.checker.hash.size = 64 ∧ artifact.consts.contains g.checker = true ∧
    g.theoremAddr.hash.size = 64 ∧ artifact.consts.contains g.theoremAddr = true ∧
    ∀ ca, g.compAddr = some ca → ca.hash.size = 64 ∧ artifact.consts.contains ca = true
  roundTrip : ∃ sec : ByteArray,
    Ixon.CircuitMeta.serSection cm = .ok sec ∧
    Ixon.runGetExact Ixon.CircuitMeta.getSection sec = .ok cm ∧
    ∃ st, Ixon.CircuitMeta.getSection.run { idx := 0, bytes := sec } = .ok cm st ∧
      st.idx = sec.size

/-- `CircuitMetaValid` is monotone under preserving constant membership (for
instance across `--anon` stripping that leaves `consts` intact). -/
theorem CircuitMetaValid.mono {a₁ a₂ : Ixon.Env} {cm : Ixon.CircuitMeta}
    (hsub : ∀ addr, a₁.consts.contains addr = true → a₂.consts.contains addr = true)
    (h : CircuitMetaValid a₁ cm) : CircuitMetaValid a₂ cm where
  byAddress p hp := let ⟨hsz, hm⟩ := h.byAddress p hp; ⟨hsz, hsub _ hm⟩
  guesses g hg := by
    obtain ⟨s1, s2, c1, c2, t1, t2, hcomp⟩ := h.guesses g hg
    refine ⟨s1, hsub _ s2, c1, hsub _ c2, t1, hsub _ t2, fun ca hca => ?_⟩
    obtain ⟨k1, k2⟩ := hcomp ca hca
    exact ⟨k1, hsub _ k2⟩
  roundTrip := h.roundTrip

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem checkCircuitMetaAddr_ok {artifact : Ixon.Env} {ctx : String} {addr : Address}
    (h : Ix.CompileM.checkCircuitMetaAddr artifact ctx addr = .ok ()) :
    addr.hash.size = 64 ∧ artifact.consts.contains addr = true := by
  unfold Ix.CompileM.checkCircuitMetaAddr at h
  by_cases hsz : addr.hash.size = 64
  · by_cases hmem : artifact.consts.contains addr = true
    · exact ⟨hsz, hmem⟩
    · simp [hsz, hmem, throw, throwThe, MonadExceptOf.throw] at h
  · simp [hsz, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem list_forIn_except_unit_ok {α : Type} {f : α → Except String Unit} :
    ∀ (l : List α),
      (forIn (m := Except String) l PUnit.unit fun x _ => f x >>= fun _ => pure (ForInStep.yield PUnit.unit)) =
        .ok PUnit.unit →
      ∀ x ∈ l, f x = .ok ()
  | [], _, _, hx => nomatch hx
  | a :: l, h, x, hx => by
    rw [List.forIn_cons] at h
    cases ha : f a with
    | error _ => simp [ha, bind, Except.bind] at h
    | ok u =>
      cases u
      simp only [ha, bind, Except.bind, pure, Except.pure] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact list_forIn_except_unit_ok l h x hx

private theorem array_forIn_except_unit_ok {α : Type} {f : α → Except String Unit}
    {xs : Array α}
    (h : (forIn (m := Except String) xs PUnit.unit fun x _ => f x >>= fun _ => pure (ForInStep.yield PUnit.unit)) =
      .ok PUnit.unit) :
    ∀ x ∈ xs, f x = .ok () := by
  rw [← Array.forIn_toList] at h
  intro x hx
  exact list_forIn_except_unit_ok xs.toList h x hx.val

/-- **Soundness of `validateCircuitMeta`**: success yields address width and
membership for every `byAddress` and `guesses` entry plus exact-EOF canonical
§7 round-trip back to the exact same `CircuitMeta`. -/
theorem validateCircuitMeta_ok {artifact : Ixon.Env} {cm : Ixon.CircuitMeta}
    (h : Ix.CompileM.validateCircuitMeta artifact cm = .ok ()) :
    CircuitMetaValid artifact cm := by
  unfold Ix.CompileM.validateCircuitMeta at h
  obtain ⟨u₁, hByAddr, h⟩ := except_bind_ok h
  cases u₁
  obtain ⟨u₂, hGuesses, h⟩ := except_bind_ok h
  cases u₂
  obtain ⟨sec, hSer, h⟩ := except_bind_ok h
  obtain ⟨cm', hGet, h⟩ := except_bind_ok h
  dsimp only at h
  have hcm : cm' = cm := by
    by_cases hbeq : (cm' == cm) = true
    · exact circuitMeta_eq_of_beq hbeq
    · simp [hbeq, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  subst hcm
  have hByAddr' : ∀ p ∈ cm'.byAddress, p.1.hash.size = 64 ∧ artifact.consts.contains p.1 = true := by
    have hall := array_forIn_except_unit_ok
      (f := fun p : Address × Ixon.CircuitFnSchedule =>
        Ix.CompileM.checkCircuitMetaAddr artifact "byAddress" p.1)
      hByAddr
    intro p hp
    exact checkCircuitMetaAddr_ok (hall p hp)
  have hGuesses' : ∀ g ∈ cm'.guesses,
      g.subject.hash.size = 64 ∧ artifact.consts.contains g.subject = true ∧
      g.checker.hash.size = 64 ∧ artifact.consts.contains g.checker = true ∧
      g.theoremAddr.hash.size = 64 ∧ artifact.consts.contains g.theoremAddr = true ∧
      ∀ ca, g.compAddr = some ca → ca.hash.size = 64 ∧ artifact.consts.contains ca = true := by
    let checkG : Ixon.CircuitGuessMeta → Except String Unit := fun g =>
      Ix.CompileM.checkCircuitMetaAddr artifact "guess.subject" g.subject >>= fun _ =>
      Ix.CompileM.checkCircuitMetaAddr artifact "guess.checker" g.checker >>= fun _ =>
      Ix.CompileM.checkCircuitMetaAddr artifact "guess.theorem" g.theoremAddr >>= fun _ =>
      match g.compAddr with
      | some ca => Ix.CompileM.checkCircuitMetaAddr artifact "guess.comp" ca
      | none => pure ()
    have hGuesses' : forIn (m := Except String) cm'.guesses PUnit.unit
        (fun g _ => checkG g >>= fun _ => pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit := by
      have hf : (fun (g : Ixon.CircuitGuessMeta) (_ : PUnit) =>
          checkG g >>= fun _ => pure (ForInStep.yield PUnit.unit)) =
          (fun (g : Ixon.CircuitGuessMeta) (_ : PUnit) =>
            Ix.CompileM.checkCircuitMetaAddr artifact "guess.subject" g.subject >>= fun _ =>
            Ix.CompileM.checkCircuitMetaAddr artifact "guess.checker" g.checker >>= fun _ =>
            Ix.CompileM.checkCircuitMetaAddr artifact "guess.theorem" g.theoremAddr >>= fun _ =>
            match g.compAddr with
            | some ca =>
              Ix.CompileM.checkCircuitMetaAddr artifact "guess.comp" ca >>= fun _ =>
              pure (ForInStep.yield PUnit.unit)
            | _ => pure (ForInStep.yield PUnit.unit)) := by
        funext g _
        dsimp only [checkG]
        cases Ix.CompileM.checkCircuitMetaAddr artifact "guess.subject" g.subject with
        | error _ => rfl
        | ok _ =>
          cases Ix.CompileM.checkCircuitMetaAddr artifact "guess.checker" g.checker with
          | error _ => rfl
          | ok _ =>
            cases Ix.CompileM.checkCircuitMetaAddr artifact "guess.theorem" g.theoremAddr with
            | error _ => rfl
            | ok _ => cases g.compAddr <;> rfl
      rw [← hGuesses]
      exact congrArg (forIn (m := Except String) cm'.guesses PUnit.unit) hf
    have hall := array_forIn_except_unit_ok (f := checkG) hGuesses'
    intro g hg
    have hgOk := hall g hg
    dsimp only [checkG] at hgOk
    obtain ⟨_, hs, hgOk⟩ := except_bind_ok hgOk
    obtain ⟨_, hc, hgOk⟩ := except_bind_ok hgOk
    obtain ⟨_, ht, hgOk⟩ := except_bind_ok hgOk
    obtain ⟨s1, s2⟩ := checkCircuitMetaAddr_ok hs
    obtain ⟨c1, c2⟩ := checkCircuitMetaAddr_ok hc
    obtain ⟨t1, t2⟩ := checkCircuitMetaAddr_ok ht
    refine ⟨s1, s2, c1, c2, t1, t2, fun ca hca => ?_⟩
    rw [hca] at hgOk
    exact checkCircuitMetaAddr_ok hgOk
  obtain ⟨st, hrun, hidx⟩ := Ixon.Verify.runGetExact_complete hGet
  exact ⟨hByAddr', hGuesses', sec, hSer, hGet, st, hrun, hidx⟩

/-- **Soundness of `checkCircuitMetaAnon`**: when `artifact.named` is empty, no
guess entry carries a diagnostic name. -/
theorem checkCircuitMetaAnon_ok {artifact : Ixon.Env} {cm : Ixon.CircuitMeta}
    (h : Ix.CompileM.checkCircuitMetaAnon artifact (some cm) = .ok ())
    (hempty : artifact.named.isEmpty = true) :
    ∀ g ∈ cm.guesses, g.name = none := by
  unfold Ix.CompileM.checkCircuitMetaAnon at h
  simp only [hempty, Bool.true_and] at h
  cases hany : cm.guesses.any (·.name.isSome) with
  | true => simp [hany] at h
  | false =>
    intro g hg
    have hnone := Array.any_eq_false.mp hany
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hg
    cases hn : cm.guesses[i].name with
    | none => rfl
    | some _ =>
      have := hnone i hi
      simp [hn] at this

/-- **Soundness of `validateFinalized`**: success guarantees mode-check
acceptance whenever `annotated = true`, and `CircuitMetaValid artifact cm`
whenever `circuitMeta? = some cm` (regardless of `annotated`). -/
theorem validateFinalized_ok {annotated : Bool} {modeCheck : Ix.CompileM.ModeChecker}
    {artifact : Ixon.Env} {cm? : Option Ixon.CircuitMeta}
    (h : Ix.CompileM.validateFinalized annotated modeCheck artifact cm? = .ok ()) :
    (annotated = true → ∃ msg, modeCheck artifact = .ok msg) ∧
    (∀ cm, cm? = some cm → CircuitMetaValid artifact cm) := by
  unfold Ix.CompileM.validateFinalized at h
  dsimp only at h
  cases annotated with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨(fun ha => nomatch ha), fun cm hcm => validateCircuitMeta_ok (by rwa [hcm] at h)⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨msg, hmsg, hMeta⟩ := except_bind_ok h
    exact ⟨fun _ => ⟨msg, hmsg⟩, fun cm hcm => validateCircuitMeta_ok (by rwa [hcm] at hMeta)⟩

/-! ## §7 framing of `Ixon.serEnvWithCircuitMeta` -/

/-- With `none`, `Ixon.serEnvWithCircuitMeta` is definitionally `Ixon.serEnv`. -/
theorem serEnvWithCircuitMeta_none (env : Ixon.Env) :
    Ixon.serEnvWithCircuitMeta env none = Ixon.serEnv env := rfl

private theorem putSection_run (cm : Ixon.CircuitMeta) (before : ByteArray) :
    ((Ixon.CircuitMeta.putSection cm).run).run before =
      match Ixon.CircuitMeta.serSection cm with
      | .ok sec => (.ok (), before ++ sec)
      | .error e => (.error e, before) := by
  cases hp : Ixon.CircuitMeta.serPayload cm with
  | error e =>
    have h0 : ∀ buf, ((Ixon.CircuitMeta.putSection cm).run).run buf = (.error e, buf) := by
      intro buf
      unfold Ixon.CircuitMeta.putSection
      simp only [hp]
      rfl
    unfold Ixon.CircuitMeta.serSection
    rw [h0 ByteArray.empty, h0 before]
  | ok payload =>
    have hw :=
      (Ixon.Verify.Codec.putTagN_writes 4 Ixon.CIRCUIT_META_FLAG Ixon.CIRCUIT_META_VARIANT).bind
        ((Ixon.Verify.Codec.putTagN_writes 0 0 payload.size.toUInt64).bind
          (Ixon.Verify.Codec.ConstantTables.putBytes_writes payload))
    let sec :=
      Ixon.Verify.Codec.tagNBytes 4 Ixon.CIRCUIT_META_FLAG Ixon.CIRCUIT_META_VARIANT ++
        (Ixon.Verify.Codec.tagNBytes 0 0 payload.size.toUInt64 ++ payload)
    have hstep : ∀ buf : ByteArray,
        ((Ixon.CircuitMeta.putSection cm).run).run buf = (.ok (), buf ++ sec) := by
      intro buf
      have hwb := hw buf
      unfold Ixon.CircuitMeta.putSection
      simp only [hp]
      show (Except.ok (),
        ((Ixon.putTagN 4 Ixon.CIRCUIT_META_FLAG Ixon.CIRCUIT_META_VARIANT >>= fun _ =>
          Ixon.putTagN 0 0 payload.size.toUInt64 >>= fun _ =>
          Ixon.putBytes payload).run buf).2) = (Except.ok (), buf ++ sec)
      rw [hwb]
    have hser : Ixon.CircuitMeta.serSection cm = .ok sec := by
      unfold Ixon.CircuitMeta.serSection
      rw [hstep ByteArray.empty, ByteArray.empty_append]
    rw [hstep before, hser]

/-- With `some cm`, `Ixon.serEnvWithCircuitMeta` equals `Ixon.serEnv` followed
by `Ixon.appendCircuitMetaSection`. -/
theorem serEnvWithCircuitMeta_some_eq_append (env : Ixon.Env) (cm : Ixon.CircuitMeta) :
    Ixon.serEnvWithCircuitMeta env (some cm) =
      (Ixon.serEnv env >>= fun envBytes => Ixon.appendCircuitMetaSection envBytes cm) := by
  let runTail : ByteArray → ExceptT String Ixon.PutM Unit → Except String ByteArray := fun init m =>
    match StateT.run m.run init with
    | (.ok _, bytes) => .ok bytes
    | (.error e, _) => .error e
  have hbind : ∀ (init : ByteArray) (m : ExceptT String Ixon.PutM Unit),
      runTail init (m >>= fun _ => Ixon.CircuitMeta.putSection cm) =
        (runTail init m >>= fun envBytes => Ixon.appendCircuitMetaSection envBytes cm) := by
    intro init m
    dsimp only [runTail]
    have hstep : StateT.run (m >>= fun _ => Ixon.CircuitMeta.putSection cm).run init =
        match StateT.run m.run init with
        | (.ok _, envBytes) => StateT.run (Ixon.CircuitMeta.putSection cm).run envBytes
        | (.error e, envBytes) => (.error e, envBytes) := by
      change (match m.run init with
        | (r, s) => ExceptT.bindCont (fun _ => Ixon.CircuitMeta.putSection cm) r s) = _
      cases hm : StateT.run m.run init with
      | mk r b =>
        have hm' : m.run init = (r, b) := hm
        rw [hm']
        cases r <;> rfl
    rw [hstep]
    cases hm : StateT.run m.run init with
    | mk res envBytes =>
      cases res with
      | error e => rfl
      | ok _ =>
        dsimp only
        rw [putSection_run cm envBytes]
        cases hs : Ixon.CircuitMeta.serSection cm <;>
          simp [Ixon.appendCircuitMetaSection, hs, bind, Except.bind, pure, Except.pure]
  have hthrow : ∀ (e : String) (k : Unit → ExceptT String Ixon.PutM Unit),
      ((throw e : ExceptT String Ixon.PutM Unit) >>= k) = throw e := fun _ _ => rfl
  have hput : ∀ (tasks : Ixon.Env.PutTasks),
      Ixon.Env.putEnv env (some tasks) (some cm) =
        (Ixon.Env.putEnv env (some tasks) none >>= fun _ => Ixon.CircuitMeta.putSection cm) := by
    intro tasks
    unfold Ixon.Env.putEnv
    dsimp only
    cases env.roleBinding <;> dsimp only
    · cases env.main <;> simp only [bind_assoc, pure_bind]
    · rename_i rb
      cases Ixon.Env.checkBinding rb with
      | error _ => simp only [hthrow]
      | ok _ => cases env.main <;> simp only [bind_assoc, pure_bind]
  unfold Ixon.serEnv Ixon.serEnvWithCircuitMeta
  dsimp only
  let tasks := Ixon.Env.spawnPutTasks env
  let init := ByteArray.emptyWithCapacity
    (env.consts.fold (fun acc _ lc => acc + 37 + lc.len)
      (env.blobs.fold (fun acc _ b => acc + 37 + b.size)
        (env.named.size * 64 + env.names.size * 48 +
          env.anonHints.size * 8 + env.comms.size * 97 + 128)))
  change runTail init (Ixon.Env.putEnv env (some tasks) (some cm)) =
    (runTail init (Ixon.Env.putEnv env (some tasks) none) >>= fun envBytes =>
      Ixon.appendCircuitMetaSection envBytes cm)
  rw [hput tasks, hbind init (Ixon.Env.putEnv env (some tasks) none)]

/-- `Ixon.serEnvWithCircuitMeta env (some cm)` returns `.ok bytes` iff
`Ixon.serEnv env = .ok envBytes`, `Ixon.CircuitMeta.serSection cm = .ok sec`,
and `bytes = envBytes ++ sec`. -/
theorem serEnvWithCircuitMeta_some_iff (env : Ixon.Env) (cm : Ixon.CircuitMeta)
    (bytes : ByteArray) :
    Ixon.serEnvWithCircuitMeta env (some cm) = .ok bytes ↔
      ∃ envBytes sec, Ixon.serEnv env = .ok envBytes ∧
        Ixon.CircuitMeta.serSection cm = .ok sec ∧ bytes = envBytes ++ sec := by
  rw [serEnvWithCircuitMeta_some_eq_append]
  constructor
  · intro h
    obtain ⟨envBytes, hEnv, hApp⟩ := except_bind_ok h
    unfold Ixon.appendCircuitMetaSection at hApp
    obtain ⟨sec, hSec, hEq⟩ := except_bind_ok hApp
    cases hEq
    exact ⟨envBytes, sec, hEnv, hSec, rfl⟩
  · rintro ⟨envBytes, sec, hEnv, hSec, rfl⟩
    simp [hEnv, Ixon.appendCircuitMetaSection, hSec, bind, Except.bind, pure, Except.pure]

/-- A `LiveChecks.checkDecodedRoundTrip` success yields exact `deEnvWithCircuitMeta`
decoding back to wire-equal `Env` and identical optional §7 `CircuitMeta`. -/
theorem checkDecodedRoundTrip_ok {artifact : Ixon.Env} {cm? : Option Ixon.CircuitMeta}
    {bytes : ByteArray}
    (h : Ix.CompileM.LiveChecks.checkDecodedRoundTrip artifact cm? bytes = .ok ()) :
    ∃ decoded cm?',
      Ixon.deEnvWithCircuitMeta bytes = .ok (decoded, cm?') ∧
      Ix.CompileM.LiveChecks.envWireEqB artifact decoded = true ∧
      cm?' = cm? := by
  unfold Ix.CompileM.LiveChecks.checkDecodedRoundTrip at h
  obtain ⟨⟨decoded, cm?'⟩, hde, h⟩ := except_bind_ok h
  dsimp only at h
  by_cases hwire : Ix.CompileM.LiveChecks.envWireEqB artifact decoded = true
  · simp only [hwire, ↓reduceIte] at h
    by_cases hcm : (cm?' == cm?) = true
    · have hcmEq : cm?' = cm? := by
        cases cm?' <;> cases cm?
        · rfl
        · cases hcm
        · cases hcm
        · exact congrArg some (circuitMeta_eq_of_beq hcm)
      exact ⟨decoded, cm?', hde, hwire, hcmEq⟩
    · simp [hcm, throw, throwThe, MonadExceptOf.throw] at h
  · have hwf : Ix.CompileM.LiveChecks.envWireEqB artifact decoded = false := by
      cases hx : Ix.CompileM.LiveChecks.envWireEqB artifact decoded <;> simp_all
    simp [hwf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

end LocalLawfulBEq

end Ix.Cert
