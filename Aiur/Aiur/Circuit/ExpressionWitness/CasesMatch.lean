import Aiur.Circuit.ExpressionWitness.Context

namespace Aiur.Circuit.Compiler

variable {F : Type} {rom : WireROM F}

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem lowerArms_complete_of [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {scrutinee result : Symbolic F} {remaining : ArithExpr F}
    {arms : List (Pattern F × Expr F)} {selectors : List (ArithExpr F)} {before after : BuildState F}
    (hArms : ∀ arm ∈ arms, ExprComplete program rom sourceCalls calls function arm.2)
    (compiled : lowerArms program function locals scrutinee result remaining arms before = .ok (selectors, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (inputBound : Bounded before.nextVar scrutinee) (resultBound : Bounded before.nextVar result)
    (remainingBound : remaining.inBounds before.nextVar = true) (active : remaining.denote initial = 1)
    {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {input value : Value F}
    (inputDecode : (scrutinee.map (ArithExpr.denote initial)).decode program.enums = some input)
    (resultDecode : (result.map (ArithExpr.denote initial)).decode program.enums = some value)
    {matched : Environment F} {body : Expr F} (selected : selectArm input arms = some (matched, body))
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls (matched ++ environment) body value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧
      (∀ selector ∈ selectors, selector.inBounds after.nextVar = true) ∧
      Scalar.Circuit.SelectorsValid (1 : F) (selectors.map (ArithExpr.denote assignment)) := by
  induction arms generalizing remaining selectors before initial with
  | nil => simp [selectArm] at selected
  | cons arm arms ih =>
      rcases arm with ⟨pattern, branch⟩
      simp only [lowerArms] at compiled
      obtain ⟨⟨test, bindings⟩, s₁, patternRun, rest⟩ := bind_ok.mp compiled
      obtain ⟨selector, s₂, freshRun, rest⟩ := bind_ok.mp rest
      obtain ⟨finished, s₃, booleanRun, rest⟩ := bind_ok.mp rest
      cases finished
      obtain ⟨finished, s₄, equationRun, rest⟩ := bind_ok.mp rest
      cases finished
      obtain ⟨bodyValue, s₅, bodyRun, rest⟩ := bind_ok.mp rest
      obtain ⟨finished, s₆, valueRun, armsRest⟩ := bind_ok.mp rest
      cases finished
      obtain ⟨a, e₁, testBound, bindingsBound⟩ := lowerPattern_complete patternRun layout valid inputBound
      have patternSound := lowerPattern_sound checked tags patternRun e₁.valid
      have patternTest := patternSound.2.2 input (e₁.decoded_value inputBound inputDecode)
      have testBool := patternSound.2.1
      obtain ⟨b, e₂, idBound, selEq⟩ := fresh_complete freshRun e₁.layout e₁.valid (test.denote a)
      have selectorBound : (ArithExpr.var selector : ArithExpr F).inBounds s₂.nextVar = true := by
        simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using idBound
      have e₃ := boolean_complete booleanRun e₂.layout e₂.valid selectorBound (by
        change b selector = 0 ∨ b selector = 1; rw [selEq]; exact testBool)
      have chainExt := (e₁.trans e₂).trans e₃
      have e₄ := constrain_complete equationRun e₃.layout e₃.valid
        (by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using
          And.intro (e₃.bound selectorBound) (And.intro (chainExt.bound remainingBound) ((e₂.trans e₃).bound testBound)))
        (by change b selector - remaining.denote b * test.denote b = 0
            rw [selEq, chainExt.polynomial remainingBound, active, e₂.polynomial testBound]; simp)
      have localsBound' : LocalsBounded s₄.nextVar (bindings ++ locals) :=
        localsBounded_append.mpr ⟨bindingsBound.mono ((e₂.trans e₃).trans e₄).increase,
          localsBound.mono (chainExt.trans e₄).increase⟩
      rcases patternTest with ⟨headValues, matchedHead, testOne, bindingsDecode⟩ | ⟨unmatchedHead, testZero⟩
      · have selectedHead : matched = headValues ∧ body = branch := by
          simpa only [selectArm, matchedHead, Option.some.injEq, Prod.mk.injEq] using selected.symm
        obtain ⟨rfl, rfl⟩ := selectedHead
        have selOne : (ArithExpr.var selector : ArithExpr F).denote b = 1 := selEq.trans testOne
        obtain ⟨c, e₅, bodyBound, bodyDecode⟩ := hArms (pattern, body) List.mem_cons_self bodyRun
          e₄.layout e₄.valid localsBound' ((e₃.trans e₄).bound selectorBound) selOne
          (by simpa only [localsEnvironment_append] using
            (DecodesEnvironment.append (((e₂.trans e₃).trans e₄).environment bindingsBound bindingsDecode)
              ((chainExt.trans e₄).environment localsBound decoded))) evaluated
        have headExt := (chainExt.trans e₄).trans e₅
        have selOneC := (((e₃.trans e₄).trans e₅).polynomial selectorBound).trans selOne
        have e₆ := constrainValue_decoded_complete checked valueRun e₅.layout e₅.valid
          (((e₃.trans e₄).trans e₅).bound selectorBound) (resultBound.mono headExt.increase) bodyBound
          (headExt.decoded_value resultBound resultDecode) bodyDecode
        have total := headExt.trans e₆
        have finalBound := (((e₃.trans e₄).trans e₅).trans e₆).bound selectorBound
        split at armsRest
        · obtain ⟨rfl, rfl⟩ := pure_ok.mp armsRest
          refine ⟨c, total, by simpa using finalBound, ?_⟩
          simpa only [List.map_cons, List.map_nil, selOneC, List.nil_append] using
            (Scalar.Circuit.SelectorsValid.single (before := []) (after := []) (by simp) (by simp) :
              Scalar.Circuit.SelectorsValid (1 : F) [1])
        · simp only [pure_bind] at armsRest
          obtain ⟨tail, last, tailRun, finished⟩ := bind_ok.mp armsRest
          obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
          have testFinal := ((((e₂.trans e₃).trans e₄).trans e₅).trans e₆).bound testBound
          have nextBound : (ArithExpr.mul remaining (.sub (.const 1) test)).inBounds s₆.nextVar = true := by
            simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using
              And.intro (total.bound remainingBound) testFinal
          have nextZero : (ArithExpr.mul remaining (.sub (.const 1) test)).denote c = 0 := by
            change remaining.denote c * (1 - test.denote c) = 0
            rw [((((e₂.trans e₃).trans e₄).trans e₅).trans e₆).polynomial testBound, testOne]
            simp
          obtain ⟨d, tailExt, tailBound, tailZero⟩ := lowerArms_inactive tailRun total.layout total.valid
            (localsBound.mono total.increase) (inputBound.mono total.increase) (resultBound.mono total.increase)
            nextBound nextZero
          refine ⟨d, total.trans tailExt, ?_, ?_⟩
          · intro p member
            rcases List.mem_cons.mp member with rfl | member
            · exact tailExt.bound finalBound
            · exact tailBound p member
          · have one := (tailExt.polynomial finalBound).trans selOneC
            simp only [List.map_cons, one]
            exact Scalar.Circuit.SelectorsValid.single (before := []) (by simp)
              (by simpa only [List.forall_mem_map] using tailZero)
      · have selectedTail : selectArm input arms = some (matched, body) := by
          simpa only [selectArm, unmatchedHead] using selected
        have selZero : (ArithExpr.var selector : ArithExpr F).denote b = 0 := selEq.trans testZero
        obtain ⟨c, e₅, bodyBound⟩ := lowerExpr_inactive bodyRun e₄.layout e₄.valid localsBound'
          ((e₃.trans e₄).bound selectorBound) selZero
        have headExt := (chainExt.trans e₄).trans e₅
        have selZeroC := (((e₃.trans e₄).trans e₅).polynomial selectorBound).trans selZero
        have e₆ := constrainValue_complete valueRun e₅.layout e₅.valid
          (((e₃.trans e₄).trans e₅).bound selectorBound) (resultBound.mono headExt.increase) bodyBound (Or.inl selZeroC)
        have total := headExt.trans e₆
        have finalBound := (((e₃.trans e₄).trans e₅).trans e₆).bound selectorBound
        split at armsRest
        · rename_i irrefutable
          have one := lowerPattern_irrefutable checked tags patternRun irrefutable e₁.valid
            (e₁.decoded_value inputBound inputDecode)
          exact (zero_ne_one (testZero.symm.trans one)).elim
        · simp only [pure_bind] at armsRest
          obtain ⟨tail, last, tailRun, finished⟩ := bind_ok.mp armsRest
          obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
          have testFinal := ((((e₂.trans e₃).trans e₄).trans e₅).trans e₆).bound testBound
          have nextBound : (ArithExpr.mul remaining (.sub (.const 1) test)).inBounds s₆.nextVar = true := by
            simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using
              And.intro (total.bound remainingBound) testFinal
          have nextOne : (ArithExpr.mul remaining (.sub (.const 1) test)).denote c = 1 := by
            change remaining.denote c * (1 - test.denote c) = 1
            rw [total.polynomial remainingBound, active,
              ((((e₂.trans e₃).trans e₄).trans e₅).trans e₆).polynomial testBound, testZero]
            simp
          obtain ⟨d, tailExt, tailBound, selection⟩ := ih (fun a' h => hArms a' (List.mem_cons_of_mem _ h))
            tailRun total.layout total.valid (localsBound.mono total.increase)
            (inputBound.mono total.increase) (resultBound.mono total.increase) nextBound nextOne
            (total.environment localsBound decoded) (total.decoded_value inputBound inputDecode)
            (total.decoded_value resultBound resultDecode) selectedTail
          refine ⟨d, total.trans tailExt, ?_, ?_⟩
          · intro p member
            rcases List.mem_cons.mp member with rfl | member
            · exact tailExt.bound finalBound
            · exact tailBound p member
          · have zero := (tailExt.polynomial finalBound).trans selZeroC
            simpa only [List.map_cons, zero] using selection.zero_cons

theorem lowerExpr_matchValue_complete [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    (typed : CallsTyped program sourceCalls)
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {scrutinee : Expr F} {arms : List (Pattern F × Expr F)}
    {output : Symbolic F} {before after : BuildState F}
    (hScrutinee : ExprComplete program rom sourceCalls calls function scrutinee)
    (hArms : ∀ arm ∈ arms, ExprComplete program rom sourceCalls calls function arm.2)
    (compiled : lowerExpr program function locals enable (.matchValue scrutinee arms) before = .ok (output, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) (enableBound : enable.inBounds before.nextVar = true)
    (active : enable.denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F}
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.matchValue scrutinee arms) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output ∧
      (output.map (ArithExpr.denote assignment)).decode program.enums = some value := by
  have allEval := evaluated
  cases evaluated with
  | matchValue inputEval selected branchEval =>
      simp only [lowerExpr] at compiled
      obtain ⟨⟨⟩, s₁, checkRun, rest⟩ := bind_ok.mp compiled
      obtain ⟨_, rfl⟩ := lift_eq_ok checkRun
      obtain ⟨type, s₂, typeRun, rest⟩ := bind_ok.mp rest
      obtain ⟨inferred, rfl⟩ := lift_eq_ok typeRun
      have typeChecked : inferType program function (environmentTypes environment)
          (.matchValue scrutinee arms) = .ok type := by
        rw [decoded_environment_types decoded]
        cases h : inferType program function (locals.map fun (name, value) => (name, value.type))
          (.matchValue scrutinee arms) <;> simp_all [Except.mapError]
      have resultType := allEval.wellTyped typed (WireROM.decode_wellFormed program.enums rom)
        decoded.wellFormed function type typeChecked
      obtain ⟨input, s₃, inputRun, rest⟩ := bind_ok.mp rest
      obtain ⟨result, s₄, resultRun, rest⟩ := bind_ok.mp rest
      obtain ⟨⟨⟩, s₅, validationRun, rest⟩ := bind_ok.mp rest
      obtain ⟨selectors, s₆, armsRun, rest⟩ := bind_ok.mp rest
      obtain ⟨⟨⟩, s₇, exclusionRun, rest⟩ := bind_ok.mp rest
      obtain ⟨⟨⟩, s₈, sumRun, finished⟩ := bind_ok.mp rest
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      obtain ⟨a, e₁, inputBound, inputDecode⟩ := hScrutinee inputRun
        layout valid localsBound enableBound active decoded inputEval
      obtain ⟨b, e₂, resultBound, resultDecode⟩ := freshValue_decoded_complete checked tags resultRun
        e₁.layout e₁.valid value resultType.1 resultType.2
      have resultDecodeB : ((result.map ArithExpr.var).map (ArithExpr.denote b)).decode program.enums = some value := by
        simpa only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using resultDecode
      have initialExt := e₁.trans e₂
      obtain ⟨v, validationExt⟩ := validateValue_complete tags validationRun e₂.layout e₂.valid
        (initialExt.bound enableBound) resultBound (Or.inr ⟨value, resultDecodeB⟩)
      have chainExt := initialExt.trans validationExt
      obtain ⟨c, e₃, selectorsBound, selection⟩ := lowerArms_complete_of checked tags hArms armsRun
        validationExt.layout validationExt.valid (localsBound.mono chainExt.increase)
        (inputBound.mono (e₂.trans validationExt).increase) (resultBound.mono validationExt.increase)
        (chainExt.bound enableBound) ((chainExt.polynomial enableBound).trans active)
        (chainExt.environment localsBound decoded) ((e₂.trans validationExt).decoded_value inputBound inputDecode)
        (validationExt.decoded_value resultBound resultDecodeB) selected branchEval
      have e₄ := excludePairs_complete exclusionRun e₃.layout e₃.valid selectorsBound selection.exclusive
      have e₅ := sum_complete sumRun e₄.layout e₄.valid
        (fun p h => e₄.bound (selectorsBound p h)) (((chainExt.trans e₃).trans e₄).bound enableBound)
        (by rw [((chainExt.trans e₃).trans e₄).polynomial enableBound, active]; exact selection.sum)
      exact ⟨c, ((chainExt.trans e₃).trans e₄).trans e₅,
        resultBound.mono (((validationExt.trans e₃).trans e₄).trans e₅).increase,
        (validationExt.trans e₃).decoded_value resultBound resultDecodeB⟩

end Aiur.Circuit.Compiler
