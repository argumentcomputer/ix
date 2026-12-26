import Aiur.Circuit.ExpressionCorrectness.Context

namespace Aiur.Circuit.Compiler

variable {F : Type} {rom : WireROM F}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- A selected branch is exactly the first matching source arm, with decoded bindings. -/
theorem lowerArms_sound_of [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {scrutinee result : Symbolic F} {remaining : ArithExpr F}
    {arms : List (Pattern F × Expr F)} {selectors : List (ArithExpr F)} {before after : BuildState F}
    (hArms : ∀ arm ∈ arms, ExprSound program rom calls sourceCalls function arm.2)
    (compiled : lowerArms program function locals scrutinee result remaining arms before = .ok (selectors, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment → ∀ input,
      (scrutinee.map (ArithExpr.denote assignment)).decode program.enums = some input →
      ∀ selector ∈ selectors, selector.denote assignment ≠ 0 →
        remaining.denote assignment ≠ 0 ∧ ∃ bindings body,
          selectArm input arms = some (bindings, body) ∧
          ExpressionMeaning program.enums rom sourceCalls (bindings ++ environment) body
            (result.map (ArithExpr.denote assignment)) := by
  induction arms generalizing remaining selectors before with
  | nil =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerArms] using compiled)
      exact ⟨valid, by simp⟩
  | cons arm arms ih =>
      rcases arm with ⟨pattern, body⟩
      simp only [lowerArms] at compiled
      obtain ⟨⟨test, bindings⟩, s₁, patternRun, rest⟩ := bind_ok.mp compiled
      obtain ⟨selector, s₂, selectorRun, rest⟩ := bind_ok.mp rest
      obtain ⟨⟨⟩, s₃, booleanRun, rest⟩ := bind_ok.mp rest
      obtain ⟨⟨⟩, s₄, equationRun, rest⟩ := bind_ok.mp rest
      obtain ⟨bodyWire, s₅, bodyRun, rest⟩ := bind_ok.mp rest
      obtain ⟨⟨⟩, s₆, valueRun, rest⟩ := bind_ok.mp rest
      have headFacts (endValid : s₆.Valid rom calls assignment) :
          before.Valid rom calls assignment ∧
          (∀ input, (scrutinee.map (ArithExpr.denote assignment)).decode program.enums = some input →
            PatternTest program.enums (pattern.bindings input) (test.denote assignment)
              (localsEnvironment bindings assignment)) ∧
          assignment selector = remaining.denote assignment * test.denote assignment ∧
          (assignment selector = 0 ∨ assignment selector = 1) ∧
          (assignment selector = 1 → ∀ environment,
            DecodesEnvironment program.enums (localsEnvironment (bindings ++ locals) assignment) environment →
            ExpressionMeaning program.enums rom sourceCalls environment body
              (result.map (ArithExpr.denote assignment))) := by
        obtain ⟨s₅valid, resultEq⟩ := constrainValue_sound valueRun endValid
        obtain ⟨s₄valid, evaluated⟩ := hArms (pattern, body) List.mem_cons_self bodyRun s₅valid
        obtain ⟨s₃valid, equation⟩ := constrain_valid equationRun s₄valid
        obtain ⟨s₂valid, boolean⟩ := boolean_valid booleanRun s₃valid
        have s₁valid := fresh_valid selectorRun s₂valid
        obtain ⟨previous, _, matched⟩ := lowerPattern_sound checked tags patternRun s₁valid
        refine ⟨previous, matched, sub_eq_zero.mp equation, boolean, fun active environment decoded => ?_⟩
        rw [resultEq active]
        exact evaluated active environment decoded
      have headSelected (endValid : s₆.Valid rom calls assignment) (active : assignment selector ≠ 0)
          (environment : Environment F)
          (decoded : DecodesEnvironment program.enums (localsEnvironment locals assignment) environment)
          (input : Value F) (inputDecode : (scrutinee.map (ArithExpr.denote assignment)).decode program.enums = some input) :
          remaining.denote assignment ≠ 0 ∧ ∃ matched body',
            selectArm input ((pattern, body) :: arms) = some (matched, body') ∧
            ExpressionMeaning program.enums rom sourceCalls (matched ++ environment) body'
              (result.map (ArithExpr.denote assignment)) := by
        obtain ⟨_, matched, equation, boolean, evaluated⟩ := headFacts endValid
        have one := boolean.resolve_left active
        have remainingNonzero : remaining.denote assignment ≠ 0 := by
          intro zero
          exact active (by simpa [zero] using equation)
        rcases matched input inputDecode with ⟨values, matched, _, bindingsDecode⟩ | ⟨_, zero⟩
        · refine ⟨remainingNonzero, values, body, by simp [selectArm, matched], ?_⟩
          exact evaluated one (values ++ environment)
            (by simpa only [localsEnvironment_append] using bindingsDecode.append decoded)
        · exact (active (by simpa [zero] using equation)).elim
      split at rest
      · obtain ⟨rfl, rfl⟩ := pure_ok.mp rest
        refine ⟨(headFacts valid).1, ?_⟩
        intro environment decoded input inputDecode chosen member active
        obtain rfl := List.mem_singleton.mp member
        exact headSelected valid active environment decoded input inputDecode
      · simp only [pure_bind] at rest
        obtain ⟨tail, last, tailRun, finished⟩ := bind_ok.mp rest
        obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
        obtain ⟨s₆valid, tailEval⟩ := ih (fun a' h => hArms a' (List.mem_cons_of_mem _ h)) tailRun
        obtain ⟨previous, matched, _, _, _⟩ := headFacts s₆valid
        refine ⟨previous, ?_⟩
        intro environment decoded input inputDecode chosen member active
        rcases List.mem_cons.mp member with same | member
        · subst chosen
          exact headSelected s₆valid active environment decoded input inputDecode
        · obtain ⟨remainingNonzero, selectedBindings, selectedBody, selected, evaluated⟩ :=
            tailEval environment decoded input inputDecode chosen member active
          change remaining.denote assignment * (1 - test.denote assignment) ≠ 0 at remainingNonzero
          have nonzero := (mul_ne_zero_iff.mp remainingNonzero).1
          refine ⟨nonzero, selectedBindings, selectedBody, ?_, evaluated⟩
          rcases matched input inputDecode with ⟨_, _, one, _⟩ | ⟨unmatched, _⟩
          · exact (remainingNonzero (by simp [one])).elim
          · simpa only [selectArm, unmatched] using selected

theorem lowerExpr_matchValue_sound [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {scrutinee : Expr F} {arms : List (Pattern F × Expr F)}
    {output : Symbolic F} {before after : BuildState F}
    (hScrutinee : ExprSound program rom calls sourceCalls function scrutinee)
    (hArms : ∀ arm ∈ arms, ExprSound program rom calls sourceCalls function arm.2)
    (compiled : lowerExpr program function locals enable (.matchValue scrutinee arms) before = .ok (output, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
      ExpressionMeaning program.enums rom sourceCalls environment (.matchValue scrutinee arms)
        (output.map (ArithExpr.denote assignment))) := by
  simp only [lowerExpr] at compiled
  obtain ⟨⟨⟩, s₁, checkRun, rest⟩ := bind_ok.mp compiled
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
  obtain ⟨s₇valid, equation⟩ := constrain_valid sumRun valid
  have s₆valid := excludePairs_valid exclusionRun s₇valid
  obtain ⟨s₅valid, armsEval⟩ := lowerArms_sound_of checked tags hArms armsRun s₆valid
  have s₄valid := (validateValue_sound checked validationRun s₅valid).1
  have s₃valid := freshValue_valid resultRun s₄valid
  obtain ⟨previous, inputEval⟩ := hScrutinee scrutineeRun s₃valid
  refine ⟨previous, fun active environment decoded => ?_⟩
  obtain ⟨inputValue, inputDecode, evaluated⟩ := inputEval active environment decoded
  have sum : (selectors.map (ArithExpr.denote assignment)).sum = 1 := by
    simpa [Scalar.Circuit.ArithExpr.denote, Scalar.Circuit.ArithExpr.denote_foldl_add,
      active, sub_eq_zero] using equation
  have nonzero : ∃ selector ∈ selectors, selector.denote assignment ≠ 0 := by
    by_contra absent
    push Not at absent
    have zero : (selectors.map (ArithExpr.denote assignment)).sum = 0 :=
      List.sum_eq_zero (by simpa using absent)
    exact zero_ne_one (zero.symm.trans sum)
  obtain ⟨selector, member, nonzero⟩ := nonzero
  obtain ⟨_, bindings, body, selected, value, valueDecode, bodyEval⟩ :=
    armsEval environment decoded inputValue inputDecode selector member nonzero
  exact ⟨value, valueDecode, .matchValue evaluated selected bodyEval⟩

end Aiur.Circuit.Compiler
