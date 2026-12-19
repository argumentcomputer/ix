import IxCC.Ground.NatEntryCheck
import IxCCGrounding.BigNatBridge

/-!
# The `Nat` library entries' stored equations hold in every model
(`IxCCGrounding.NatEntryStmt`)

`natEntryStoredB` (`IxCC.Ground.NatEntryCheck`) is sound: when it accepts, the entry's stored
canonical equation, read in any model `M` through `NatAccel`, gives the entry's value on
literals (`natEntryStored_model`): the primitive's result, `op.sem`, as a set.
-/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel

universe w

/-- What `natEntryStoredB` decides. -/
structure NatEntryStored (env : KEnv) (op : Lam.Prim) (kc kThm : KKey) : Prop where
  prim : ∃ o, Src.Table.natEntryPrimOp? op = some o ∧ KeyStored env (primKey o)
  entry : KeyStored env kc
  thm : ∃ (cv : ConstantVal .anon) (pf : KExpr) (ms : List BinderMeta),
    env.find? kThm = some (.thmInfo cv pf) ∧ cv.levelParams = [] ∧
      natEntryStmtK op kc ms = some cv.type

/-- **`natEntryStoredB` is sound.** -/
theorem natEntryStored_of_check {env : KEnv} {op : Lam.Prim} {kc kThm : KKey}
    (h : natEntryStoredB env op kc kThm = true) : NatEntryStored env op kc kThm := by
  unfold natEntryStoredB at h
  split at h
  · cases h
  · rename_i o ho
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hc, hp⟩, ht⟩ := h
    refine ⟨⟨o, ho, keyStored_of hp⟩, keyStored_of hc, ?_⟩
    split at ht
    · rename_i cv pf hf
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at ht
      exact ⟨cv, pf, _, hf, ht.1, ht.2⟩
    · cases ht

section Sem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- A primitive's result as a set of the model. -/
noncomputable def primResultSet (M : Model V env) (φ : LevelParam → Nat) :
    IxCC.Src.PrimResult → V
  | .nat n => litSet M φ n
  | .bool b => boolSet M φ b

/-- A stored two-binder equation `∀ a b, @Eq T (c a b) (P a' b)`, `a'` being `a` or its
successor (`lhs`), read in `M` at literals. -/
theorem stmt2_model (M : Model V env) (hN : NatBasis env) (hE : EqBasis env)
    {kThm kc kP : KKey} {cv : ConstantVal .anon} {pf : KExpr} {T : KExpr} {m0 m1 : BinderMeta}
    (hf : env.find? kThm = some (.thmInfo cv pf))
    (hC : KeyStored env kc) (hP : KeyStored env kP) (succ : Bool)
    (hty : cv.type = .forallE natK (.forallE natK
      (eqE (.succ .zero) T (.app (.app (.const kc []) (.bvar 1)) (.bvar 0))
        (.app (.app (.const kP [])
          (if succ then .app succK (.bvar 1) else .bvar 1)) (.bvar 0))) m1) m0)
    (φ : LevelParam → Nat) (a b : Nat) :
    app (app (M.cval kc φ) (litSet M φ a)) (litSet M φ b) =
      app (app (M.cval kP φ) (litSet M φ (if succ then a + 1 else a))) (litSet M φ b) := by
  obtain ⟨ciC, hfC, hlC⟩ := hC
  obtain ⟨ciP, hfP, hlP⟩ := hP
  have hF := natFacts M hN φ
  obtain ⟨T0, hT, hm⟩ := mem_key M hf φ (fun _ => empty)
  have hty' : (ConstantInfo.thmInfo cv pf).toConstantVal.type = cv.type := rfl
  rw [hty', hty] at hT
  obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT ((hF.natD _ _).mpr rfl) hm (lit_mem M hF a)
  obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 ((hF.natD _ _).mpr rfl) hm1 (lit_mem M hF b)
  obtain ⟨⟨x, hxL, hxR⟩, _⟩ := eq_of_inhabited_pt M hE hB2 hm2
  have hl := Denotes_functional hxL (.app (.app ((den_const0 hfC hlC).mpr rfl) .bvar) .bvar)
  cases succ
  · have hr := Denotes_functional hxR (.app (.app ((den_const0 hfP hlP).mpr rfl) .bvar) .bvar)
    exact hl.symm.trans hr
  · have hr := Denotes_functional hxR
      (.app (.app ((den_const0 hfP hlP).mpr rfl) (.app ((hF.succD _ _).mpr rfl) .bvar)) .bvar)
    exact hl.symm.trans hr

/-- A stored one-binder equation `∀ a, @Eq T (c a) (P a)`, read in `M` at a literal. -/
theorem stmt1_model (M : Model V env) (hN : NatBasis env) (hE : EqBasis env)
    {kThm kc kP : KKey} {cv : ConstantVal .anon} {pf : KExpr} {T : KExpr} {m0 : BinderMeta}
    (hf : env.find? kThm = some (.thmInfo cv pf))
    (hC : KeyStored env kc) (hP : KeyStored env kP)
    (hty : cv.type = .forallE natK
      (eqE (.succ .zero) T (.app (.const kc []) (.bvar 0)) (.app (.const kP []) (.bvar 0))) m0)
    (φ : LevelParam → Nat) (a : Nat) :
    app (M.cval kc φ) (litSet M φ a) = app (M.cval kP φ) (litSet M φ a) := by
  obtain ⟨ciC, hfC, hlC⟩ := hC
  obtain ⟨ciP, hfP, hlP⟩ := hP
  have hF := natFacts M hN φ
  obtain ⟨T0, hT, hm⟩ := mem_key M hf φ (fun _ => empty)
  have hty' : (ConstantInfo.thmInfo cv pf).toConstantVal.type = cv.type := rfl
  rw [hty', hty] at hT
  obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hT ((hF.natD _ _).mpr rfl) hm (lit_mem M hF a)
  obtain ⟨⟨x, hxL, hxR⟩, _⟩ := eq_of_inhabited_pt M hE hB1 hm1
  have hl := Denotes_functional hxL (.app ((den_const0 hfC hlC).mpr rfl) .bvar)
  have hr := Denotes_functional hxR (.app ((den_const0 hfP hlP).mpr rfl) .bvar)
  exact hl.symm.trans hr

/-- A two-argument primitive `o` of SrcEval applied to literals in `M` is its result. -/
theorem prim2_model (M : Model V env) (hacc : NatAccel M) (hN : NatBasis env) (hB : BoolBasis env)
    {o : IxCC.Src.PrimOp} (har : o.arity = 2) (hP : KeyStored env (primKey o))
    (φ : LevelParam → Nat) (a b : Nat) :
    app (app (M.cval (primKey o) φ) (litSet M φ a)) (litSet M φ b) =
      primResultSet M φ (o.eval2 a b) := by
  obtain ⟨ci, hf, hl⟩ := hP
  cases h : o.eval2 a b with
  | nat n => exact natPrimBin_accel M hacc hN har hf hl φ h
  | bool c => exact natPrimCmp_accel M hacc hN hB har hf hl φ h

/-- **An entry whose stored equation `natEntryStoredB` accepts computes its primitive** in every
model: applied to the literals `ns`, it is the primitive's result `op.sem ns`. -/
theorem natEntryStored_model (M : Model V env) (hacc : NatAccel M) (hN : NatBasis env)
    (hB : BoolBasis env) (hE : EqBasis env) {op : Lam.Prim} {kc kThm : KKey}
    (h : natEntryStoredB env op kc kThm = true) (φ : LevelParam → Nat)
    {ns : List Nat} {r : IxCC.Src.PrimResult} (hev : op.sem ns = some r) :
    ns.foldl (fun f n => app f (litSet M φ n)) (M.cval kc φ) = primResultSet M φ r := by
  obtain ⟨⟨o, ho, hP⟩, hC, cv, pf, ms, hf, -, hty⟩ := natEntryStored_of_check h
  cases op
  case word => simp [Src.Table.natEntryPrimOp?] at ho
  case arr => simp [Src.Table.natEntryPrimOp?] at ho
  case natPred =>
    simp only [Src.Table.natEntryPrimOp?, Option.some.injEq] at ho
    subst ho
    simp only [natEntryStmtK, Src.Table.natEntryPrimOp?, Src.Table.natEntryBool,
      Bool.false_eq_true, ↓reduceIte] at hty
    have hty := Option.some.inj hty
    match ns, hev with
    | [a], hev =>
      simp only [Lam.Prim.sem, Option.some.injEq] at hev
      subst hev
      have hp := natPred_accel M hacc hN hP.choose_spec.1 hP.choose_spec.2 φ a
      exact (stmt1_model M hN hE hf hC hP hty.symm φ a).trans hp
    | [], hev | _ :: _ :: _, hev => simp [Lam.Prim.sem] at hev
  case natBlt =>
    simp only [Src.Table.natEntryPrimOp?, Option.some.injEq] at ho
    subst ho
    simp only [natEntryStmtK, Src.Table.natEntryPrimOp?, Src.Table.natEntryBool,
      ↓reduceIte] at hty
    have hty := Option.some.inj hty
    match ns, hev with
    | [a, b], hev =>
      simp only [Lam.Prim.sem, Option.some.injEq] at hev
      subst hev
      have h2 := stmt2_model M hN hE hf hC hP true hty.symm φ a b
      simp only [ite_true] at h2
      show app (app (M.cval kc φ) (litSet M φ a)) (litSet M φ b) = _
      rw [h2, prim2_model M hacc hN hB rfl hP φ (a + 1) b]
      simp [IxCC.Src.PrimOp.eval2, Nat.lt_iff_add_one_le]
    | [], hev | [_], hev | _ :: _ :: _ :: _, hev => simp [Lam.Prim.sem] at hev
  all_goals
    simp only [Src.Table.natEntryPrimOp?, Option.some.injEq] at ho
    subst ho
    simp only [natEntryStmtK, Src.Table.natEntryPrimOp?, Src.Table.natEntryBool,
      Bool.false_eq_true, ↓reduceIte] at hty
    have hty := Option.some.inj hty
    match ns, hev with
    | [a, b], hev =>
      simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Option.some.injEq] at hev
      subst hev
      have h2 := stmt2_model M hN hE hf hC hP false hty.symm φ a b
      exact h2.trans (prim2_model M hacc hN hB rfl hP φ a b)
    | [], hev | [_], hev | _ :: _ :: _ :: _, hev => simp [Lam.Prim.sem] at hev

end Sem

end IxCC.Grounding
