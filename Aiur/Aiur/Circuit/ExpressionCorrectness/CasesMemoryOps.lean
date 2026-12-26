import Aiur.Circuit.ExpressionCorrectness.Context

namespace Aiur.Circuit.Compiler

variable {F : Type} {rom : WireROM F}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem lowerExpr_store_sound [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F} {operand : Expr F}
    {output : Symbolic F} {before after : BuildState F}
    (hOperand : ExprSound program rom calls sourceCalls function operand)
    (compiled : lowerExpr program function locals enable (.store operand) before = .ok (output, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
      ExpressionMeaning program.enums rom sourceCalls environment (.store operand)
        (output.map (ArithExpr.denote assignment))) := by
  simp only [lowerExpr] at compiled
  obtain ⟨input, s₁, inputRun, rest⟩ := bind_ok.mp compiled
  obtain ⟨address, s₂, addressRun, rest⟩ := bind_ok.mp rest
  obtain ⟨⟨⟩, s₃, booleanRun, rest⟩ := bind_ok.mp rest
  obtain ⟨⟨⟩, s₄, validationRun, rest⟩ := bind_ok.mp rest
  obtain ⟨⟨⟩, s₅, cellRun, finished⟩ := bind_ok.mp rest
  obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
  obtain ⟨s₄valid, cell⟩ := requireCell_valid cellRun valid
  have s₃valid := (validateValue_sound checked validationRun s₄valid).1
  have s₂valid := (boolean_valid booleanRun s₃valid).1
  have s₁valid := fresh_valid addressRun s₂valid
  obtain ⟨previous, evaluated⟩ := hOperand inputRun s₁valid
  refine ⟨previous, fun active environment decoded => ?_⟩
  obtain ⟨value, valueDecode, valueEval⟩ := evaluated active environment decoded
  obtain ⟨type, _, layout, expansion, _⟩ := WireValue.decode_spec valueDecode
  have names := (Declarations.layout_parts expansion).1
  refine ⟨.ptr value.type (assignment address), ?_, .store valueEval ?_⟩
  · simpa only [WireValue.map_ptr, Scalar.Circuit.ArithExpr.denote, type, WireValue.map, WireValue.ptr, List.map_cons, List.map_nil] using
      WireValue.decode_ptr names (assignment address)
  · exact WireROM.mem_decode.mpr ⟨_, cell active, valueDecode⟩

theorem lowerExpr_load_sound [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F} {operand : Expr F}
    {output : Symbolic F} {before after : BuildState F}
    (hOperand : ExprSound program rom calls sourceCalls function operand)
    (compiled : lowerExpr program function locals enable (.load operand) before = .ok (output, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
      ExpressionMeaning program.enums rom sourceCalls environment (.load operand)
        (output.map (ArithExpr.denote assignment))) := by
  simp only [lowerExpr] at compiled
  obtain ⟨input, s₁, inputRun, rest⟩ := bind_ok.mp compiled
  rcases input with ⟨type, words⟩
  cases type with
  | field | tuple | enum => simp at rest
  | ptr target =>
      cases words with
      | nil => simp at rest
      | cons address words => cases words with
        | cons => simp at rest
        | nil =>
            dsimp only at rest
            obtain ⟨result, s₂, resultRun, rest⟩ := bind_ok.mp rest
            obtain ⟨⟨⟩, s₃, booleanRun, rest⟩ := bind_ok.mp rest
            obtain ⟨⟨⟩, s₄, validationRun, rest⟩ := bind_ok.mp rest
            obtain ⟨⟨⟩, s₅, cellRun, finished⟩ := bind_ok.mp rest
            obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
            obtain ⟨s₄valid, cell⟩ := requireCell_valid cellRun valid
            obtain ⟨s₃valid, resultDecoded⟩ := validateValue_sound checked validationRun s₄valid
            have s₂valid := (boolean_valid booleanRun s₃valid).1
            have s₁valid := freshValue_valid resultRun s₂valid
            obtain ⟨previous, evaluated⟩ := hOperand inputRun s₁valid
            refine ⟨previous, fun active environment decoded => ?_⟩
            obtain ⟨value, valueDecode, valueEval⟩ := evaluated active environment decoded
            have same := WireValue.ptr_decoded_eq valueDecode
            subst value
            obtain ⟨value, resultDecode⟩ := resultDecoded active
            refine ⟨value, resultDecode, .load valueEval (WireROM.mem_decode.mpr ⟨_, cell active, resultDecode⟩) ?_⟩
            exact (WireValue.decode_spec resultDecode).1.trans (freshValue_spec resultRun).2.2.1

theorem lowerExpr_hint_sound [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {type : Ty} {key : Expr F} {channel : String}
    {output : Symbolic F} {before after : BuildState F}
    (hKey : ExprSound program rom calls sourceCalls function key)
    (compiled : lowerExpr program function locals enable (.hint type key channel) before = .ok (output, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
      ExpressionMeaning program.enums rom sourceCalls environment (.hint type key channel)
        (output.map (ArithExpr.denote assignment))) := by
  simp only [lowerExpr] at compiled
  obtain ⟨input, s₁, keyRun, rest⟩ := bind_ok.mp compiled
  split at rest
  · simp [StateT.bind, bind, Except.bind] at rest
  · rename_i free
    have free : type.pointerFree program.enums = true := by simpa using free
    obtain ⟨⟨⟩, middle, unchanged, rest⟩ := bind_ok.mp rest
    obtain ⟨_, rfl⟩ := pure_ok.mp unchanged
    obtain ⟨result, s₂, freshRun, rest⟩ := bind_ok.mp rest
    obtain ⟨⟨⟩, s₃, validationRun, finished⟩ := bind_ok.mp rest
    obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
    obtain ⟨s₂valid, resultDecoded⟩ := validateValue_sound checked validationRun valid
    have s₁valid := freshValue_valid freshRun s₂valid
    obtain ⟨previous, keyMeaning⟩ := hKey keyRun s₁valid
    refine ⟨previous, fun active environment decoded => ?_⟩
    obtain ⟨keyValue, _, keyEval⟩ := keyMeaning active environment decoded
    obtain ⟨value, resultDecode⟩ := resultDecoded active
    have spec := WireValue.decode_spec resultDecode
    have shape : value.type = type := spec.1.trans (freshValue_spec freshRun).2.2.1
    have valueFree := Value.pointerFree_of_type (shape ▸ free) spec.2.1
    obtain ⟨constant, same⟩ := value.exists_constant valueFree
    subst value
    exact ⟨_, resultDecode, .hint keyEval (by
      simpa [Value.WellTyped, Value.hasType] using And.intro shape spec.2.1)⟩

theorem lowerExpr_neg_sound [Field F] [DecidableEq F]
    {program : Program F} {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F} {operand : Expr F}
    {output : Symbolic F} {before after : BuildState F}
    (hOperand : ExprSound program rom calls sourceCalls function operand)
    (compiled : lowerExpr program function locals enable (.neg operand) before = .ok (output, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
      ExpressionMeaning program.enums rom sourceCalls environment (.neg operand)
        (output.map (ArithExpr.denote assignment))) := by
  simp only [lowerExpr] at compiled
  obtain ⟨input, s₁, inputRun, rest⟩ := bind_ok.mp compiled
  obtain ⟨polynomial, s₂, fieldRun, finished⟩ := bind_ok.mp rest
  obtain ⟨rfl, rfl⟩ := asField_ok fieldRun
  obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
  obtain ⟨previous, evaluated⟩ := hOperand inputRun valid
  refine ⟨previous, fun active environment decoded => ?_⟩
  obtain ⟨value, valueDecode, valueEval⟩ := evaluated active environment decoded
  simp only [WireValue.map_field, WireValue.decode_field, Option.some.injEq] at valueDecode
  subst value
  exact ⟨.field (0 - polynomial.denote assignment), by simp [Scalar.Circuit.ArithExpr.denote],
    .neg valueEval (by simp [evalNeg])⟩

theorem lowerExpr_assertEq_sound [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {message : Assertion} {left right : Expr F}
    {output : Symbolic F} {before after : BuildState F}
    (hLeft : ExprSound program rom calls sourceCalls function left)
    (hRight : ExprSound program rom calls sourceCalls function right)
    (compiled : lowerExpr program function locals enable (.assertEq message left right) before = .ok (output, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
      ExpressionMeaning program.enums rom sourceCalls environment (.assertEq message left right)
        (output.map (ArithExpr.denote assignment))) := by
  simp only [lowerExpr] at compiled
  obtain ⟨leftWire, s₁, leftRun, rest⟩ := bind_ok.mp compiled
  obtain ⟨rightWire, s₂, rightRun, rest⟩ := bind_ok.mp rest
  split at rest
  · simp [StateT.bind, bind, Except.bind] at rest
  · rename_i free
    obtain ⟨⟨⟩, middle, unchanged, rest⟩ := bind_ok.mp rest
    obtain ⟨_, rfl⟩ := pure_ok.mp unchanged
    obtain ⟨⟨⟩, last, equated, finished⟩ := bind_ok.mp rest
    obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
    obtain ⟨valid₂, equal⟩ := constrainValue_sound equated valid
    obtain ⟨valid₁, rightEval⟩ := hRight rightRun valid₂
    obtain ⟨previous, leftEval⟩ := hLeft leftRun valid₁
    refine ⟨previous, fun active environment decoded => ?_⟩
    obtain ⟨x, xDecode, xEval⟩ := leftEval active environment decoded
    obtain ⟨y, yDecode, yEval⟩ := rightEval active environment decoded
    have same : x = y := Option.some.inj (xDecode.symm.trans ((equal active) ▸ yDecode))
    have data := WireValue.decode_spec xDecode
    have pointerFree : x.pointerFree = true := Value.pointerFree_of_type
      (by simpa [data.1, WireValue.type_map] using free) data.2.1
    exact ⟨.tuple [], by simpa only [WireValue.map_tuple, List.map_nil] using
      WireValue.decode_tuple checked tags (.nil : DecodesValues program.enums [] []),
      .assertEq xEval yEval (evalAssertEq_ok.mpr ⟨pointerFree, same, rfl⟩)⟩

theorem lowerExpr_ptrEq_sound [Field F] [DecidableEq F]
    {program : Program F} {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F} {left right : Expr F}
    {output : Symbolic F} {before after : BuildState F}
    (hLeft : ExprSound program rom calls sourceCalls function left)
    (hRight : ExprSound program rom calls sourceCalls function right)
    (compiled : lowerExpr program function locals enable (.ptrEq left right) before = .ok (output, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
      ExpressionMeaning program.enums rom sourceCalls environment (.ptrEq left right)
        (output.map (ArithExpr.denote assignment))) := by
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
                        obtain ⟨valid₂, indEq⟩ := equalIndicator_sound indRun valid
                        obtain ⟨valid₁, rightEval⟩ := hRight rightRun valid₂
                        obtain ⟨previous, leftEval⟩ := hLeft leftRun valid₁
                        refine ⟨previous, fun active environment decoded => ?_⟩
                        obtain ⟨x, xDecode, xEval⟩ := leftEval active environment decoded
                        obtain ⟨y, yDecode, yEval⟩ := rightEval active environment decoded
                        have xEq := WireValue.ptr_decoded_eq xDecode
                        have yEq := WireValue.ptr_decoded_eq yDecode
                        subst x; subst y
                        have hdiff : (ArithExpr.sub a₁ a₂).denote assignment = 0 ↔
                            a₁.denote assignment = a₂.denote assignment := by
                          simp [Scalar.Circuit.ArithExpr.denote, sub_eq_zero]
                        refine ⟨.field (if a₁.denote assignment = a₂.denote assignment then 1 else 0),
                          ?_, .ptrEq xEval yEval⟩
                        simpa only [WireValue.map_field, WireValue.decode_field,
                          Option.some.injEq, Value.field.injEq, hdiff] using indEq

theorem lowerExpr_binary_sound [Field F] [DecidableEq F]
    {program : Program F} {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {op : BinOp} {left right : Expr F}
    {output : Symbolic F} {before after : BuildState F}
    (hLeft : ExprSound program rom calls sourceCalls function left)
    (hRight : ExprSound program rom calls sourceCalls function right)
    (compiled : lowerExpr program function locals enable (.binary op left right) before = .ok (output, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
      ExpressionMeaning program.enums rom sourceCalls environment (.binary op left right)
        (output.map (ArithExpr.denote assignment))) := by
  simp only [lowerExpr] at compiled
  obtain ⟨leftWire, s₁, leftRun, rest⟩ := bind_ok.mp compiled
  obtain ⟨leftPoly, s₂, leftField, rest⟩ := bind_ok.mp rest
  obtain ⟨rfl, rfl⟩ := asField_ok leftField
  obtain ⟨rightWire, s₃, rightRun, rest⟩ := bind_ok.mp rest
  obtain ⟨rightPoly, s₄, rightField, rest⟩ := bind_ok.mp rest
  obtain ⟨rfl, rfl⟩ := asField_ok rightField
  cases op with
  | add | sub | mul =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp rest
      obtain ⟨s₁valid, rightEval⟩ := hRight rightRun valid
      obtain ⟨previous, leftEval⟩ := hLeft leftRun s₁valid
      refine ⟨previous, fun active environment decoded => ?_⟩
      obtain ⟨x, xDecode, xEval⟩ := leftEval active environment decoded
      obtain ⟨y, yDecode, yEval⟩ := rightEval active environment decoded
      simp only [WireValue.map_field, WireValue.decode_field, Option.some.injEq] at xDecode yDecode
      subst x; subst y
      exact ⟨_, WireValue.decode_field _ _, .binary xEval yEval (by
        simp [evalBinOp, Scalar.Circuit.ArithExpr.denote])⟩
  | div =>
      obtain ⟨inverse, s₅, inverseRun, rest⟩ := bind_ok.mp rest
      obtain ⟨⟨⟩, s₆, equationRun, finished⟩ := bind_ok.mp rest
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      obtain ⟨s₅valid, equation⟩ := constrain_valid equationRun valid
      have s₃valid := fresh_valid inverseRun s₅valid
      obtain ⟨s₁valid, rightEval⟩ := hRight rightRun s₃valid
      obtain ⟨previous, leftEval⟩ := hLeft leftRun s₁valid
      refine ⟨previous, fun active environment decoded => ?_⟩
      obtain ⟨x, xDecode, xEval⟩ := leftEval active environment decoded
      obtain ⟨y, yDecode, yEval⟩ := rightEval active environment decoded
      simp only [WireValue.map_field, WireValue.decode_field, Option.some.injEq] at xDecode yDecode
      subst x; subst y
      change enable.denote assignment * (rightPoly.denote assignment * assignment inverse - 1) = 0 at equation
      rw [active, one_mul] at equation
      exact ⟨_, WireValue.decode_field _ _, .binary xEval yEval (by
        simp [evalBinOp, Scalar.Circuit.ArithExpr.denote, Scalar.Circuit.inverse_nonzero equation, Scalar.Circuit.inverse_eq equation,
          div_eq_mul_inv])⟩

theorem lowerExpr_call_sound [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    (callSound : CallsSound program.enums calls sourceCalls)
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {name : String} {args : List (Expr F)}
    {output : Symbolic F} {before after : BuildState F}
    (hArgs : ∀ arg ∈ args, ExprSound program rom calls sourceCalls function arg)
    (compiled : lowerExpr program function locals enable (.call name args) before = .ok (output, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
      ExpressionMeaning program.enums rom sourceCalls environment (.call name args)
        (output.map (ArithExpr.denote assignment))) := by
  cases found : program.findSignature? name with
  | none => simp [lowerExpr, found] at compiled
  | some callee =>
      simp only [lowerExpr, found] at compiled
      obtain ⟨arguments, s₁, argsRun, rest⟩ := bind_ok.mp compiled
      split at rest
      · simp [StateT.bind, bind, Except.bind] at rest
      · obtain ⟨⟨⟩, middle, unchanged, rest⟩ := bind_ok.mp rest
        obtain ⟨_, rfl⟩ := pure_ok.mp unchanged
        obtain ⟨result, s₂, resultRun, rest⟩ := bind_ok.mp rest
        obtain ⟨⟨⟩, s₃, booleanRun, rest⟩ := bind_ok.mp rest
        obtain ⟨⟨⟩, s₄, argsValidation, rest⟩ := bind_ok.mp rest
        obtain ⟨⟨⟩, s₅, resultValidation, rest⟩ := bind_ok.mp rest
        simp [StateT.bind, bind, Except.bind, StateT.pure, pure, Except.pure] at rest
        obtain ⟨rfl, rfl⟩ := rest
        have s₅valid : s₅.Valid rom calls assignment := valid.of_subset
          (fun _ h => h) (fun _ h => by simp [h]) (fun _ h => h)
        obtain ⟨s₄valid, resultDecoded⟩ := validateValue_sound checked resultValidation s₅valid
        have s₃valid := (validateValues_sound checked argsValidation s₄valid).1
        have s₂valid := (boolean_valid booleanRun s₃valid).1
        have s₁valid := freshValue_valid resultRun s₂valid
        obtain ⟨previous, argsEval⟩ := lowerArgs_sound_of hArgs argsRun s₁valid
        refine ⟨previous, fun active environment decoded => ?_⟩
        obtain ⟨values, argsDecode, argsEval⟩ := argsEval active environment decoded
        obtain ⟨value, resultDecode⟩ := resultDecoded active
        refine ⟨value, resultDecode, .call argsEval ?_⟩
        exact callSound name _ _ (valid.calls ⟨name, arguments, result, enable⟩ (by simp) active)
          values value argsDecode (by simpa only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using resultDecode)

end Aiur.Circuit.Compiler
