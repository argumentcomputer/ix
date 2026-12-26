import Aiur.Optimized.ExpressionCorrectness.Context

namespace Aiur.Optimized.Compiler

open Circuit.Compiler (ExpressionMeaning localsEnvironment)

variable {F : Type} [Field F] [DecidableEq F]

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem lower_neg_sound {program : Program F} {calls : Circuit.CallRelation F}
    {sourceCalls : Aiur.CallRelation F} {rom : WireROM F}
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    {function : String} {locals : Locals F} {scope : ScopeId} {operand : Expr F}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hOperand : ExprSound program rom calls sourceCalls guard function operand)
    (compiled : lower program function locals scope (.neg operand) target before = .ok (output, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment (.neg operand) →
        ExpressionMeaning program.enums rom sourceCalls environment (.neg operand)
          (output.map (Circuit.ArithExpr.denote assignment))) := by
  rw [lower.eq_def] at compiled
  obtain ⟨value, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_sound ?_ finishRun
  obtain ⟨input, s₁, inputRun, rest⟩ := bind_ok.mp valueRun
  obtain ⟨polynomial, s₂, fieldRun, finished⟩ := bind_ok.mp rest
  obtain ⟨rfl, rfl⟩ := asField_eq fieldRun
  obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
  obtain ⟨extension, meaning⟩ := hOperand inputRun
  refine ⟨extension, fun assignment root valid => ?_⟩
  obtain ⟨previous, evaluated⟩ := meaning assignment root valid
  refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
  obtain ⟨value, valueDecode, valueEval⟩ := evaluated active environment decoded trusted (guard.sub guarded (by constructor))
  simp only [WireValue.map_field, WireValue.decode_field, Option.some.injEq] at valueDecode
  subst value
  exact ⟨.field (0 - polynomial.denote assignment), by simp [Scalar.Circuit.ArithExpr.denote],
    .neg valueEval (by simp [evalNeg])⟩

theorem lower_assertEq_sound {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F} {rom : WireROM F}
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    {function : String} {locals : Locals F} {scope : ScopeId}
    {message : Assertion} {left right : Expr F}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hLeft : ExprSound program rom calls sourceCalls guard function left)
    (hRight : ExprSound program rom calls sourceCalls guard function right)
    (compiled : lower program function locals scope (.assertEq message left right) target before = .ok (output, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment (.assertEq message left right) →
        ExpressionMeaning program.enums rom sourceCalls environment (.assertEq message left right)
          (output.map (Circuit.ArithExpr.denote assignment))) := by
  rw [lower.eq_def] at compiled
  obtain ⟨value, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_sound ?_ finishRun
  obtain ⟨leftWire, s₁, leftRun, rest⟩ := bind_ok.mp valueRun
  obtain ⟨rightWire, s₂, rightRun, rest⟩ := bind_ok.mp rest
  split at rest
  · simp [StateT.bind, bind, Except.bind] at rest
  · rename_i free
    obtain ⟨⟨⟩, unchangedState, unchanged, eqBind⟩ := bind_ok.mp rest
    obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
    subst unchangedState
    obtain ⟨⟨⟩, last, equated, finished⟩ := bind_ok.mp eqBind
    obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
    obtain ⟨leftExtension, leftMeaning⟩ := hLeft leftRun
    obtain ⟨rightExtension, rightMeaning⟩ := hRight rightRun
    have beforeEq := leftExtension.trans rightExtension
    refine ⟨beforeEq.trans (equalValue_extends equated), fun assignment root valid => ?_⟩
    obtain ⟨valid₂, equal⟩ := equalValue_sound equated valid
    obtain ⟨valid₁, rightEval⟩ := rightMeaning assignment (leftExtension.active root) valid₂
    obtain ⟨previous, leftEval⟩ := leftMeaning assignment root valid₁
    refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
    obtain ⟨x, xDecode, xEval⟩ := leftEval active environment decoded trusted (guard.sub guarded (by constructor))
    obtain ⟨y, yDecode, yEval⟩ := rightEval (leftExtension.active active) environment decoded trusted (guard.sub guarded (by constructor))
    have same : x = y := Option.some.inj (xDecode.symm.trans ((equal (beforeEq.active active)) ▸ yDecode))
    have data := WireValue.decode_spec xDecode
    have pointerFree : x.pointerFree = true := Value.pointerFree_of_type
      (by simpa [data.1, WireValue.type_map] using free) data.2.1
    exact ⟨.tuple [], by simpa only [WireValue.map_tuple, List.map_nil] using
      WireValue.decode_tuple checked tags (.nil : DecodesValues program.enums [] []),
      .assertEq xEval yEval (evalAssertEq_ok.mpr ⟨pointerFree, same, rfl⟩)⟩

theorem lower_ptrEq_sound {program : Program F} {calls : Circuit.CallRelation F}
    {sourceCalls : Aiur.CallRelation F} {rom : WireROM F}
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    {function : String} {locals : Locals F} {scope : ScopeId} {left right : Expr F}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hLeft : ExprSound program rom calls sourceCalls guard function left)
    (hRight : ExprSound program rom calls sourceCalls guard function right)
    (compiled : lower program function locals scope (.ptrEq left right) target before = .ok (output, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment (.ptrEq left right) →
        ExpressionMeaning program.enums rom sourceCalls environment (.ptrEq left right)
          (output.map (Circuit.ArithExpr.denote assignment))) := by
  rw [lower.eq_def] at compiled
  obtain ⟨value, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_sound ?_ finishRun
  obtain ⟨leftWire, s₁, leftRun, rightBind⟩ := bind_ok.mp valueRun
  rcases leftWire with ⟨lt, lw⟩
  cases lt with
  | field | tuple | enum => simp at rightBind
  | ptr t₁ =>
      cases lw with
      | nil => simp at rightBind
      | cons a₁ lrest =>
          cases lrest with
          | cons => simp at rightBind
          | nil =>
              dsimp only at rightBind
              obtain ⟨rightWire, s₂, rightRun, typeCheck⟩ := bind_ok.mp rightBind
              rcases rightWire with ⟨rt, rw'⟩
              cases rt with
              | field | tuple | enum => simp at typeCheck
              | ptr t₂ =>
                  cases rw' with
                  | nil => simp at typeCheck
                  | cons a₂ rrest =>
                      cases rrest with
                      | cons => simp at typeCheck
                      | nil =>
                          dsimp only at typeCheck
                          split at typeCheck
                          · simp [StateT.bind, bind, Except.bind] at typeCheck
                          · rename_i sameType
                            have sameType : t₁ = t₂ := not_ne_iff.mp sameType
                            subst sameType
                            obtain ⟨⟨⟩, s₂', unchanged, choiceBind⟩ := bind_ok.mp typeCheck
                            obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
                            subst s₂'
                            obtain ⟨branches, s₃, choiceRun, branchBind⟩ := bind_ok.mp choiceBind
                            cases branches with
                            | nil => simp at branchBind
                            | cons eqBranch brest =>
                                cases brest with
                                | nil => simp at branchBind
                                | cons neqBranch brest₂ =>
                                    cases brest₂ with
                                    | cons => simp at branchBind
                                    | nil =>
                                        dsimp only at branchBind
                                        obtain ⟨⟨⟩, s₄, eqRun, failBind⟩ := bind_ok.mp branchBind
                                        obtain ⟨⟨⟩, s₅, failRun, scopeBind⟩ := bind_ok.mp failBind
                                        obtain ⟨eqScope, s₆, scopeRun, pureRun⟩ := bind_ok.mp scopeBind
                                        obtain ⟨eqScopeFound, stateEq⟩ := getScope_eq scopeRun
                                        subst s₆
                                        obtain ⟨rfl, rfl⟩ := pure_ok.mp pureRun
                                        obtain ⟨leftExt, leftMeaning⟩ := hLeft leftRun
                                        obtain ⟨rightExt, rightMeaning⟩ := hRight rightRun
                                        have beforeChoice := leftExt.trans rightExt
                                        have choiceExt := choice_extends choiceRun
                                        have eqExt := equation_extends eqRun
                                        have failExt := failure_extends failRun
                                        have afterChoiceExt := eqExt.trans failExt
                                        refine ⟨((beforeChoice.trans choiceExt).trans eqExt).trans failExt,
                                          fun assignment root valid => ?_⟩
                                        obtain ⟨s₄valid, failMeaning⟩ := failure_sound failRun valid
                                        obtain ⟨s₃valid, eqEquation⟩ := equation_valid eqRun s₄valid
                                        obtain ⟨s₂valid, cs⟩ := choice_sound choiceRun s₃valid (beforeChoice.active root)
                                        obtain ⟨s₁valid, rightEval⟩ := rightMeaning assignment (leftExt.active root) s₂valid
                                        obtain ⟨previous, leftEval⟩ := leftMeaning assignment root s₁valid
                                        refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
                                        obtain ⟨x, xDecode, xEval⟩ := leftEval active environment decoded trusted (guard.sub guarded (by constructor))
                                        obtain ⟨y, yDecode, yEval⟩ := rightEval (leftExt.active active) environment decoded trusted
                                          (guard.sub guarded (by constructor))
                                        have hx := WireValue.ptr_decoded_eq xDecode
                                        have hy := WireValue.ptr_decoded_eq yDecode
                                        subst x; subst y
                                        have eqBranchValid : eqBranch < s₃.scopes.size :=
                                          choice_child_bound choiceRun eqBranch (by simp)
                                        have eqActEq : eqScope.activation = s₃.activation eqBranch := by
                                          have h5 := afterChoiceExt.activation_eq eqBranchValid
                                          simpa [State.activation, eqScopeFound] using h5
                                        obtain ⟨⟨idx, hidx⟩, hi, _⟩ := cs.active (beforeChoice.active active)
                                        match idx with
                                        | 0 =>
                                          have hEqOne : (s₃.activation eqBranch).denote assignment = 1 := by
                                            simpa using hi
                                          have hDiffZero : a₁.denote assignment - a₂.denote assignment = 0 := by
                                            simpa [hEqOne, Scalar.Circuit.ArithExpr.denote] using eqEquation
                                          have hAddrEq : a₁.denote assignment = a₂.denote assignment :=
                                            sub_eq_zero.mp hDiffZero
                                          refine ⟨.field (if a₁.denote assignment = a₂.denote assignment then 1 else 0),
                                            ?_, .ptrEq xEval yEval⟩
                                          simp [WireValue.map_field, WireValue.decode_field, eqActEq, hEqOne, hAddrEq]
                                        | 1 =>
                                          have hNeqOne : (s₃.activation neqBranch).denote assignment = 1 := by
                                            simpa using hi
                                          have hEqZero : (s₃.activation eqBranch).denote assignment = 0 := by
                                            have hexcl := cs.exclusive ⟨0, by simp⟩ ⟨1, by simp⟩ (by intro h; cases h)
                                            simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hexcl
                                            rw [hNeqOne, mul_one] at hexcl
                                            exact hexcl
                                          have hNotZero := failMeaning (by rw [eqExt.active hNeqOne])
                                          have hAddrNe : a₁.denote assignment ≠ a₂.denote assignment := by
                                            intro hEq
                                            apply hNotZero
                                            intro c hc
                                            simp only [List.mem_singleton] at hc
                                            subst hc
                                            simp [Scalar.Circuit.ArithExpr.denote, hEq]
                                          refine ⟨.field (if a₁.denote assignment = a₂.denote assignment then 1 else 0),
                                            ?_, .ptrEq xEval yEval⟩
                                          simp [WireValue.map_field, WireValue.decode_field, eqActEq, hEqZero, hAddrNe]
                                        | _ + 2 => simp at hidx

theorem lower_binary_sound {program : Program F} {calls : Circuit.CallRelation F}
    {sourceCalls : Aiur.CallRelation F} {rom : WireROM F}
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    {function : String} {locals : Locals F} {scope : ScopeId}
    {op : BinOp} {left right : Expr F}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hLeft : ExprSound program rom calls sourceCalls guard function left)
    (hRight : ExprSound program rom calls sourceCalls guard function right)
    (compiled : lower program function locals scope (.binary op left right) target before = .ok (output, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment (.binary op left right) →
        ExpressionMeaning program.enums rom sourceCalls environment (.binary op left right)
          (output.map (Circuit.ArithExpr.denote assignment))) := by
  rw [lower.eq_def] at compiled
  obtain ⟨value, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_sound ?_ finishRun
  obtain ⟨leftWire, s₁, leftRun, leftBind⟩ := bind_ok.mp valueRun
  obtain ⟨leftPoly, s₂, leftField, rightBind⟩ := bind_ok.mp leftBind
  obtain ⟨rfl, rfl⟩ := asField_eq leftField
  obtain ⟨rightWire, s₃, rightRun, rightFieldBind⟩ := bind_ok.mp rightBind
  obtain ⟨rightPoly, s₄, rightField, rest⟩ := bind_ok.mp rightFieldBind
  obtain ⟨rfl, rfl⟩ := asField_eq rightField
  obtain ⟨leftExtension, leftMeaning⟩ := hLeft leftRun
  obtain ⟨rightExtension, rightMeaning⟩ := hRight rightRun
  have beforeOperation := leftExtension.trans rightExtension
  cases op with
  | add | sub | mul =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp rest
      refine ⟨beforeOperation, fun assignment root valid => ?_⟩
      obtain ⟨s₁valid, rightEval⟩ := rightMeaning assignment (leftExtension.active root) valid
      obtain ⟨previous, leftEval⟩ := leftMeaning assignment root s₁valid
      refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
      obtain ⟨x, xDecode, xEval⟩ := leftEval active environment decoded trusted (guard.sub guarded (by constructor))
      obtain ⟨y, yDecode, yEval⟩ := rightEval (leftExtension.active active) environment decoded trusted (guard.sub guarded (by constructor))
      simp only [WireValue.map_field, WireValue.decode_field, Option.some.injEq] at xDecode yDecode
      subst x; subst y
      exact ⟨_, WireValue.decode_field _ _, .binary xEval yEval (by
        simp [evalBinOp, Scalar.Circuit.ArithExpr.denote])⟩
  | div =>
      cases folded : rightPoly.constantInverse? with
      | some inverse =>
          simp only [folded] at rest
          obtain ⟨rfl, rfl⟩ := pure_ok.mp rest
          refine ⟨beforeOperation, fun assignment root valid => ?_⟩
          obtain ⟨s₁valid, rightEval⟩ := rightMeaning assignment (leftExtension.active root) valid
          obtain ⟨previous, leftEval⟩ := leftMeaning assignment root s₁valid
          refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
          obtain ⟨x, xDecode, xEval⟩ := leftEval active environment decoded trusted (guard.sub guarded (by constructor))
          obtain ⟨y, yDecode, yEval⟩ := rightEval (leftExtension.active active) environment decoded trusted (guard.sub guarded (by constructor))
          simp only [WireValue.map_field, WireValue.decode_field, Option.some.injEq] at xDecode yDecode
          subst x; subst y
          have known := Polynomial.constantInverse?_sound folded assignment
          exact ⟨_, WireValue.decode_field _ _, .binary xEval yEval (by
            simp [evalBinOp, Scalar.Circuit.ArithExpr.denote, known.1, known.2, div_eq_mul_inv])⟩
      | none =>
          simp only [folded] at rest
          obtain ⟨inverse, s₅, inverseRun, inverseBind⟩ := bind_ok.mp rest
          obtain ⟨⟨⟩, s₆, equationRun, finished⟩ := bind_ok.mp inverseBind
          obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
          have beforeEquation := beforeOperation.trans (fresh_extends inverseRun)
          refine ⟨beforeEquation.trans (equation_extends equationRun), fun assignment root valid => ?_⟩
          obtain ⟨s₅valid, equation⟩ := equation_valid equationRun valid
          have s₃valid := fresh_valid inverseRun s₅valid
          obtain ⟨s₁valid, rightEval⟩ := rightMeaning assignment (leftExtension.active root) s₃valid
          obtain ⟨previous, leftEval⟩ := leftMeaning assignment root s₁valid
          refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
          obtain ⟨x, xDecode, xEval⟩ := leftEval active environment decoded trusted (guard.sub guarded (by constructor))
          obtain ⟨y, yDecode, yEval⟩ := rightEval (leftExtension.active active) environment decoded trusted (guard.sub guarded (by constructor))
          simp only [WireValue.map_field, WireValue.decode_field, Option.some.injEq] at xDecode yDecode
          subst x; subst y
          change (s₅.activation scope).denote assignment *
            (rightPoly.denote assignment * assignment inverse - 1) = 0 at equation
          rw [beforeEquation.active active, one_mul] at equation
          exact ⟨_, WireValue.decode_field _ _, .binary xEval yEval (by
            simp [evalBinOp, Scalar.Circuit.ArithExpr.denote, Scalar.Circuit.inverse_nonzero equation,
              Scalar.Circuit.inverse_eq equation, div_eq_mul_inv])⟩

end Aiur.Optimized.Compiler
