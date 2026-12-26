import Aiur.Circuit.ExpressionWitness.Context

namespace Aiur.Circuit.Compiler

variable {F : Type} {rom : WireROM F}

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem lowerExpr_neg_complete [Field F] [DecidableEq F]
    {program : Program F} {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F} {operand : Expr F}
    {output : Symbolic F} {before after : BuildState F}
    (hOperand : ExprComplete program rom sourceCalls calls function operand)
    (compiled : lowerExpr program function locals enable (.neg operand) before = .ok (output, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) (enableBound : enable.inBounds before.nextVar = true)
    (active : enable.denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F}
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.neg operand) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output ∧
      (output.map (ArithExpr.denote assignment)).decode program.enums = some value := by
  cases evaluated with
  | neg inputEval operation =>
      simp only [lowerExpr] at compiled
      obtain ⟨input, s₁, inputRun, rest⟩ := bind_ok.mp compiled
      obtain ⟨polynomial, s₂, fieldRun, finished⟩ := bind_ok.mp rest
      obtain ⟨rfl, rfl⟩ := asField_ok fieldRun
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      obtain ⟨a, ext, bounded, inputDecode⟩ := hOperand inputRun
        layout valid localsBound enableBound active decoded inputEval
      simp only [WireValue.map_field, WireValue.decode_field, Option.some.injEq] at inputDecode
      rw [← inputDecode] at operation
      refine ⟨a, ext, by simpa [Scalar.Circuit.ArithExpr.inBounds] using bounded, ?_⟩
      simpa [evalNeg, Scalar.Circuit.ArithExpr.denote] using operation

theorem lowerExpr_assertEq_complete [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {message : Assertion} {left right : Expr F}
    {output : Symbolic F} {before after : BuildState F}
    (hLeft : ExprComplete program rom sourceCalls calls function left)
    (hRight : ExprComplete program rom sourceCalls calls function right)
    (compiled : lowerExpr program function locals enable (.assertEq message left right) before = .ok (output, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) (enableBound : enable.inBounds before.nextVar = true)
    (active : enable.denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F}
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.assertEq message left right) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output ∧
      (output.map (ArithExpr.denote assignment)).decode program.enums = some value := by
  cases evaluated with
  | assertEq leftEval rightEval operation =>
      obtain ⟨_, same, rfl⟩ := evalAssertEq_ok.mp operation
      simp only [lowerExpr] at compiled
      obtain ⟨leftWire, s₁, leftRun, rest⟩ := bind_ok.mp compiled
      obtain ⟨rightWire, s₂, rightRun, rest⟩ := bind_ok.mp rest
      split at rest
      · simp [StateT.bind, bind, Except.bind] at rest
      · obtain ⟨⟨⟩, middle, unchanged, rest⟩ := bind_ok.mp rest
        obtain ⟨_, rfl⟩ := pure_ok.mp unchanged
        obtain ⟨⟨⟩, last, equated, finished⟩ := bind_ok.mp rest
        obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
        obtain ⟨a, e₁, leftBound, leftDecode⟩ := hLeft leftRun
          layout valid localsBound enableBound active decoded leftEval
        obtain ⟨b, e₂, rightBound, rightDecode⟩ := hRight rightRun
          e₁.layout e₁.valid (localsBound.mono e₁.increase) (e₁.bound enableBound)
          ((e₁.polynomial enableBound).trans active) (e₁.environment localsBound decoded) rightEval
        have chainExt := e₁.trans e₂
        have leftDecodeB := e₂.decoded_value leftBound leftDecode
        rw [same] at leftDecodeB
        have equal := WireValue.decode_injective checked leftDecodeB rightDecode
        have e₃ := constrainValue_complete equated e₂.layout e₂.valid (chainExt.bound enableBound)
          (leftBound.mono e₂.increase) rightBound (Or.inr equal)
        exact ⟨b, chainExt.trans e₃, bounded_tuple.mpr (by simp), by
          simpa only [WireValue.map_tuple, List.map_nil] using
            WireValue.decode_tuple checked tags (.nil : DecodesValues program.enums [] [])⟩

theorem lowerExpr_ptrEq_complete [Field F] [DecidableEq F]
    {program : Program F} {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F} {left right : Expr F}
    {output : Symbolic F} {before after : BuildState F}
    (hLeft : ExprComplete program rom sourceCalls calls function left)
    (hRight : ExprComplete program rom sourceCalls calls function right)
    (compiled : lowerExpr program function locals enable (.ptrEq left right) before = .ok (output, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) (enableBound : enable.inBounds before.nextVar = true)
    (active : enable.denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F}
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.ptrEq left right) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output ∧
      (output.map (ArithExpr.denote assignment)).decode program.enums = some value := by
  cases evaluated with
  | @ptrEq _ _ target v₁ _ v₂ leftEval rightEval =>
      simp only [lowerExpr] at compiled
      obtain ⟨leftWire, s₁, leftRun, rest⟩ := bind_ok.mp compiled
      rcases leftWire with ⟨t₁, ws₁⟩
      cases t₁ with
      | field | tuple | enum => simp at rest
      | ptr target₁ =>
          cases ws₁ with
          | nil => simp at rest
          | cons a₁ ws₁ => cases ws₁ with
            | cons => simp at rest
            | nil =>
                dsimp only at rest
                obtain ⟨rightWire, s₂, rightRun, rest⟩ := bind_ok.mp rest
                rcases rightWire with ⟨t₂, ws₂⟩
                cases t₂ with
                | field | tuple | enum => simp at rest
                | ptr target₂ =>
                    cases ws₂ with
                    | nil => simp at rest
                    | cons a₂ ws₂ => cases ws₂ with
                      | cons => simp at rest
                      | nil =>
                          dsimp only at rest
                          split at rest
                          · simp [StateT.bind, bind, Except.bind] at rest
                          · rename_i sameTy
                            have hty : target₁ = target₂ := by simpa using sameTy
                            subst hty
                            obtain ⟨⟨⟩, s₃, unchanged, rest⟩ := bind_ok.mp rest
                            obtain ⟨_, rfl⟩ := pure_ok.mp unchanged
                            obtain ⟨test, s₄, indRun, finished⟩ := bind_ok.mp rest
                            obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
                            obtain ⟨a, e₁, leftBound, leftDecode⟩ :=
                              hLeft leftRun layout valid localsBound enableBound active decoded leftEval
                            obtain ⟨b, e₂, rightBound, rightDecode⟩ :=
                              hRight rightRun e₁.layout e₁.valid (localsBound.mono e₁.increase)
                                (e₁.bound enableBound) ((e₁.polynomial enableBound).trans active)
                                (e₁.environment localsBound decoded) rightEval
                            have lb : a₁.inBounds s₂.nextVar = true :=
                              e₂.bound (leftBound a₁ (by simp))
                            have rb : a₂.inBounds s₂.nextVar = true := rightBound a₂ (by simp)
                            have diffBound : (ArithExpr.sub a₁ a₂).inBounds s₂.nextVar = true := by
                              simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, lb, rb]
                            obtain ⟨c, e₃, testBound⟩ :=
                              equalIndicator_complete indRun e₂.layout e₂.valid diffBound
                            have leftDecodeB := e₂.decoded_value leftBound leftDecode
                            have hleftEq := Value.ptr.inj (WireValue.ptr_decoded_eq leftDecodeB)
                            have hrightEq := Value.ptr.inj (WireValue.ptr_decoded_eq rightDecode)
                            have ha₁c : a₁.denote c = v₁ := (e₃.polynomial lb).trans hleftEq.2.symm
                            have ha₂c : a₂.denote c = v₂ := (e₃.polynomial rb).trans hrightEq.2.symm
                            have indEq := (equalIndicator_sound indRun e₃.valid).2
                            have hdiff : (ArithExpr.sub a₁ a₂).denote c = 0 ↔ v₁ = v₂ := by
                              simp [Scalar.Circuit.ArithExpr.denote, ha₁c, ha₂c, sub_eq_zero]
                            refine ⟨c, (e₁.trans e₂).trans e₃,
                              bounded_field.mpr testBound, ?_⟩
                            simpa only [WireValue.map_field, WireValue.decode_field,
                              Option.some.injEq, Value.field.injEq, hdiff] using indEq

theorem lowerExpr_binary_complete [Field F] [DecidableEq F]
    {program : Program F} {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {op : BinOp} {left right : Expr F}
    {output : Symbolic F} {before after : BuildState F}
    (hLeft : ExprComplete program rom sourceCalls calls function left)
    (hRight : ExprComplete program rom sourceCalls calls function right)
    (compiled : lowerExpr program function locals enable (.binary op left right) before = .ok (output, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) (enableBound : enable.inBounds before.nextVar = true)
    (active : enable.denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F}
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.binary op left right) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output ∧
      (output.map (ArithExpr.denote assignment)).decode program.enums = some value := by
  cases evaluated with
  | binary leftEval rightEval operation =>
      simp only [lowerExpr] at compiled
      obtain ⟨leftWire, s₁, leftRun, rest⟩ := bind_ok.mp compiled
      obtain ⟨leftPoly, s₂, leftField, rest⟩ := bind_ok.mp rest
      obtain ⟨rfl, rfl⟩ := asField_ok leftField
      obtain ⟨rightWire, s₃, rightRun, rest⟩ := bind_ok.mp rest
      obtain ⟨rightPoly, s₄, rightField, rest⟩ := bind_ok.mp rest
      obtain ⟨rfl, rfl⟩ := asField_ok rightField
      obtain ⟨a, e₁, leftBound, leftDecode⟩ := hLeft leftRun
        layout valid localsBound enableBound active decoded leftEval
      obtain ⟨b, e₂, rightBound, rightDecode⟩ := hRight rightRun
        e₁.layout e₁.valid (localsBound.mono e₁.increase) (e₁.bound enableBound)
        ((e₁.polynomial enableBound).trans active) (e₁.environment localsBound decoded) rightEval
      have chainExt := e₁.trans e₂
      have lb := bounded_field.mp (leftBound.mono e₂.increase)
      have rb := bounded_field.mp rightBound
      have leftDecodeB := e₂.decoded_value leftBound leftDecode
      simp only [WireValue.map_field, WireValue.decode_field, Option.some.injEq] at leftDecodeB rightDecode
      rw [← leftDecodeB, ← rightDecode] at operation
      cases op with
      | add | sub | mul =>
          obtain ⟨rfl, rfl⟩ := pure_ok.mp rest
          exact ⟨b, chainExt, by
            simpa [Scalar.Circuit.ArithExpr.inBounds] using And.intro lb rb,
            by simpa [evalBinOp, Scalar.Circuit.ArithExpr.denote] using operation⟩
      | div =>
          have nonzero : rightPoly.denote b ≠ 0 := by
            intro zero
            simp [evalBinOp, zero] at operation
          have quotient : Value.field (leftPoly.denote b / rightPoly.denote b) = value := by
            simpa [evalBinOp, nonzero] using operation
          obtain ⟨inverse, s₅, freshRun, rest⟩ := bind_ok.mp rest
          obtain ⟨⟨⟩, s₆, inverseRun, finished⟩ := bind_ok.mp rest
          obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
          obtain ⟨c, e₃, invBound, invEq⟩ := fresh_complete freshRun e₂.layout e₂.valid (rightPoly.denote b)⁻¹
          have ib : (ArithExpr.var inverse : ArithExpr F).inBounds s₅.nextVar = true := by
            simpa [Scalar.Circuit.ArithExpr.inBounds] using invBound
          have e₄ := guarded_complete inverseRun e₃.layout e₃.valid ((chainExt.trans e₃).bound enableBound)
            (by simpa [Scalar.Circuit.ArithExpr.inBounds] using And.intro (e₃.bound rb) ib)
            (Or.inr (by
              change rightPoly.denote c * c inverse - 1 = 0
              rw [e₃.polynomial rb, invEq]
              simp [nonzero]))
          refine ⟨c, (chainExt.trans e₃).trans e₄, ?_, ?_⟩
          · simpa [Scalar.Circuit.ArithExpr.inBounds] using And.intro ((e₃.trans e₄).bound lb) (e₄.bound ib)
          · simp only [WireValue.map_field, WireValue.decode_field, Option.some.injEq]
            change Value.field (leftPoly.denote c * c inverse) = value
            rw [e₃.polynomial lb, invEq, ← div_eq_mul_inv]
            exact quotient

end Aiur.Circuit.Compiler
