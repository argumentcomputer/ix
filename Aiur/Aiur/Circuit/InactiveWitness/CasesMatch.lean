import Aiur.Circuit.InactiveWitness.Context

namespace Aiur.Circuit.Compiler

variable {F : Type} {rom : WireROM F}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem lowerArms_inactive_of [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {scrutinee result : Symbolic F} {remaining : ArithExpr F}
    {arms : List (Pattern F × Expr F)} {selectors : List (ArithExpr F)} {before after : BuildState F}
    (hArms : ∀ arm ∈ arms, ExprInactive program rom function arm.2)
    (compiled : lowerArms program function locals scrutinee result remaining arms before = .ok (selectors, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (inputBound : Bounded before.nextVar scrutinee) (resultBound : Bounded before.nextVar result)
    (remainingBound : remaining.inBounds before.nextVar = true) (inactive : remaining.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧
      (∀ selector ∈ selectors, selector.inBounds after.nextVar = true) ∧
      (∀ selector ∈ selectors, selector.denote assignment = 0) := by
  induction arms generalizing remaining selectors before initial with
  | nil =>
      simp only [lowerArms, pure_ok] at compiled
      obtain ⟨rfl, rfl⟩ := compiled
      exact ⟨initial, .refl layout valid, by simp, by simp⟩
  | cons arm arms ih =>
      rcases arm with ⟨pattern, body⟩
      simp only [lowerArms] at compiled
      obtain ⟨⟨test, bindings⟩, s₁, patternRun, rest⟩ := bind_ok.mp compiled
      obtain ⟨selector, s₂, freshRun, rest⟩ := bind_ok.mp rest
      obtain ⟨finished, s₃, booleanRun, rest⟩ := bind_ok.mp rest
      cases finished
      obtain ⟨finished, s₄, equationRun, rest⟩ := bind_ok.mp rest
      cases finished
      obtain ⟨bodyValue, s₅, bodyRun, rest⟩ := bind_ok.mp rest
      obtain ⟨finished, s₆, valueRun, rest⟩ := bind_ok.mp rest
      cases finished
      obtain ⟨a, e₁, testBound, bindingsBound⟩ := lowerPattern_complete patternRun layout valid inputBound
      obtain ⟨b, e₂, idBound, selZero⟩ := fresh_complete freshRun e₁.layout e₁.valid 0
      have selectorBound : (ArithExpr.var selector : ArithExpr F).inBounds s₂.nextVar = true := by
        simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using idBound
      have e₃ := boolean_complete booleanRun e₂.layout e₂.valid selectorBound (Or.inl selZero)
      have chainExt := (e₁.trans e₂).trans e₃
      have e₄ := constrain_complete equationRun e₃.layout e₃.valid
        (by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using
          And.intro (e₃.bound selectorBound) (And.intro (chainExt.bound remainingBound) ((e₂.trans e₃).bound testBound)))
        (by change b selector - remaining.denote b * test.denote b = 0
            rw [selZero, chainExt.polynomial remainingBound, inactive]; simp)
      obtain ⟨c, e₅, bodyBound⟩ := hArms (pattern, body) List.mem_cons_self bodyRun e₄.layout e₄.valid
        (localsBounded_append.mpr ⟨bindingsBound.mono ((e₂.trans e₃).trans e₄).increase,
          localsBound.mono (chainExt.trans e₄).increase⟩)
        ((e₃.trans e₄).bound selectorBound)
        (by simpa only [ArithExpr.denote, Scalar.Circuit.ArithExpr.denote] using selZero)
      have selZeroC : (ArithExpr.var selector : ArithExpr F).denote c = 0 :=
        ((e₃.trans e₄).trans e₅).polynomial selectorBound |>.trans selZero
      have headExt := (chainExt.trans e₄).trans e₅
      have e₆ := constrainValue_complete valueRun e₅.layout e₅.valid
        (((e₃.trans e₄).trans e₅).bound selectorBound) (resultBound.mono headExt.increase) bodyBound (Or.inl selZeroC)
      have total := headExt.trans e₆
      have finalBound := (((e₃.trans e₄).trans e₅).trans e₆).bound selectorBound
      split at rest
      · obtain ⟨rfl, rfl⟩ := pure_ok.mp rest
        exact ⟨c, total, by simpa using finalBound, by simpa using selZeroC⟩
      · simp only [pure_bind] at rest
        obtain ⟨tail, last, tailRun, finished⟩ := bind_ok.mp rest
        obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
        have nextBound : (ArithExpr.mul remaining (.sub (.const 1) test)).inBounds s₆.nextVar = true := by
          simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using
            And.intro (total.bound remainingBound) (((((e₂.trans e₃).trans e₄).trans e₅).trans e₆).bound testBound)
        have nextZero : (ArithExpr.mul remaining (.sub (.const 1) test)).denote c = 0 := by
          change remaining.denote c * (1 - test.denote c) = 0
          rw [total.polynomial remainingBound, inactive, zero_mul]
        obtain ⟨d, tailExt, tailBound, tailZero⟩ := ih (fun a' h => hArms a' (List.mem_cons_of_mem _ h))
          tailRun total.layout total.valid
          (localsBound.mono total.increase) (inputBound.mono total.increase) (resultBound.mono total.increase)
          nextBound nextZero
        refine ⟨d, total.trans tailExt, ?_, ?_⟩
        · intro p member
          rcases List.mem_cons.mp member with rfl | member
          · exact tailExt.bound finalBound
          · exact tailBound p member
        · intro p member
          rcases List.mem_cons.mp member with rfl | member
          · exact (tailExt.polynomial finalBound).trans selZeroC
          · exact tailZero p member

theorem lowerExpr_matchValue_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {enable : ArithExpr F} {scrutinee : Expr F} {arms : List (Pattern F × Expr F)}
    {output : Symbolic F} {before after : BuildState F}
    (hScrutinee : ExprInactive program rom function scrutinee)
    (hArms : ∀ arm ∈ arms, ExprInactive program rom function arm.2)
    (compiled : lowerExpr program function locals enable (.matchValue scrutinee arms) before = .ok (output, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (enableBound : enable.inBounds before.nextVar = true) (inactive : enable.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output := by
  simp only [lowerExpr] at compiled
  obtain ⟨checked, s₁, checkRun, rest⟩ := bind_ok.mp compiled
  obtain ⟨_, rfl⟩ := lift_eq_ok checkRun
  obtain ⟨type, s₂, typeRun, rest⟩ := bind_ok.mp rest
  obtain ⟨_, rfl⟩ := lift_eq_ok typeRun
  obtain ⟨input, s₃, scrutineeRun, rest⟩ := bind_ok.mp rest
  obtain ⟨result, s₄, resultRun, rest⟩ := bind_ok.mp rest
  obtain ⟨⟨⟩, s₅, validationRun, rest⟩ := bind_ok.mp rest
  obtain ⟨selectors, s₆, armsRun, rest⟩ := bind_ok.mp rest
  obtain ⟨⟨⟩, s₇, exclusionRun, rest⟩ := bind_ok.mp rest
  obtain ⟨⟨⟩, s₈, sumRun, finished⟩ := bind_ok.mp rest
  obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
  obtain ⟨a, e₁, inputBound⟩ := hScrutinee scrutineeRun layout valid localsBound enableBound inactive
  obtain ⟨b, e₂, resultBound⟩ := freshValue_zero_complete resultRun e₁.layout e₁.valid
  have initialExt := e₁.trans e₂
  obtain ⟨v, validationExt⟩ := validateValue_inactive validationRun e₂.layout e₂.valid
    (initialExt.bound enableBound) resultBound ((initialExt.polynomial enableBound).trans inactive)
  have chainExt := initialExt.trans validationExt
  obtain ⟨c, e₃, selectorsBound, selectorsZero⟩ := lowerArms_inactive_of hArms armsRun validationExt.layout validationExt.valid
    (localsBound.mono chainExt.increase) (inputBound.mono (e₂.trans validationExt).increase)
    (resultBound.mono validationExt.increase)
    (chainExt.bound enableBound) ((chainExt.polynomial enableBound).trans inactive)
  have selection := Scalar.Circuit.SelectorsValid.zeros
    (selectors := selectors.map (ArithExpr.denote c)) (by
    simpa only [List.forall_mem_map] using selectorsZero)
  have e₄ := excludePairs_complete exclusionRun e₃.layout e₃.valid selectorsBound selection.exclusive
  have e₅ := sum_complete sumRun e₄.layout e₄.valid
    (fun p h => e₄.bound (selectorsBound p h)) (((chainExt.trans e₃).trans e₄).bound enableBound)
    (by rw [((chainExt.trans e₃).trans e₄).polynomial enableBound, inactive]; exact selection.sum)
  exact ⟨c, ((chainExt.trans e₃).trans e₄).trans e₅,
    resultBound.mono (((validationExt.trans e₃).trans e₄).trans e₅).increase⟩

end Aiur.Circuit.Compiler
