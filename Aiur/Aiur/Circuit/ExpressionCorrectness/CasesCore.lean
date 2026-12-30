import Aiur.Circuit.ExpressionCorrectness.Context

namespace Aiur.Circuit.Compiler

variable {F : Type} {rom : WireROM F}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem lowerExpr_literal_sound [Field F] [DecidableEq F]
    {program : Program F} {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F} {value : F}
    {output : Symbolic F} {before after : BuildState F}
    (compiled : lowerExpr program function locals enable (.literal value) before = .ok (output, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
      ExpressionMeaning program.enums rom sourceCalls environment (.literal value)
        (output.map (ArithExpr.denote assignment))) := by
  obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerExpr] using compiled)
  exact ⟨valid, fun _ _ _ => ⟨.field value, by simp [Scalar.Circuit.ArithExpr.denote], .literal⟩⟩

theorem lowerExpr_var_sound [Field F] [DecidableEq F]
    {program : Program F} {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F} {name : String}
    {output : Symbolic F} {before after : BuildState F}
    (compiled : lowerExpr program function locals enable (.var name) before = .ok (output, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
      ExpressionMeaning program.enums rom sourceCalls environment (.var name)
        (output.map (ArithExpr.denote assignment))) := by
  cases found : locals.find? (·.1 == name) with
  | none => simp [lowerExpr, found] at compiled
  | some binding =>
      rcases binding with ⟨bindingName, wire⟩
      have same : bindingName = name := by simpa using List.find?_some found
      subst bindingName
      obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerExpr, found] using compiled)
      refine ⟨valid, fun _ environment decoded => ?_⟩
      obtain ⟨value, lookup, valueDecode⟩ := decoded.find name (wire := (name, wire.map (ArithExpr.denote assignment)))
        (by simp [localsEnvironment, List.find?_map, Function.comp_def, found])
      exact ⟨value, valueDecode, .var lookup⟩

theorem lowerExpr_tuple_sound [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F} {items : List (Expr F)}
    {output : Symbolic F} {before after : BuildState F}
    (hItems : ∀ item ∈ items, ExprSound program rom calls sourceCalls function item)
    (compiled : lowerExpr program function locals enable (.tuple items) before = .ok (output, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
      ExpressionMeaning program.enums rom sourceCalls environment (.tuple items)
        (output.map (ArithExpr.denote assignment))) := by
  simp only [lowerExpr] at compiled
  obtain ⟨wires, middle, argsRun, finished⟩ := bind_ok.mp compiled
  obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
  obtain ⟨previous, evaluated⟩ := lowerArgs_sound_of hItems argsRun valid
  refine ⟨previous, fun active environment decoded => ?_⟩
  obtain ⟨values, decodedValues, evaluations⟩ := evaluated active environment decoded
  exact ⟨.tuple values, by
    simpa only [WireValue.map_tuple] using WireValue.decode_tuple checked tags decodedValues,
    .tuple evaluations⟩

theorem lowerExpr_construct_sound [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {name ctor : String} {args : List (Expr F)}
    {output : Symbolic F} {before after : BuildState F}
    (hArgs : ∀ arg ∈ args, ExprSound program rom calls sourceCalls function arg)
    (compiled : lowerExpr program function locals enable (.construct name ctor args) before = .ok (output, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
      ExpressionMeaning program.enums rom sourceCalls environment (.construct name ctor args)
        (output.map (ArithExpr.denote assignment))) := by
  cases found : program.enums.findEnum? name with
  | none => simp [lowerExpr, found] at compiled
  | some definition =>
      cases atIndex : definition.constructors[definition.constructors.findIdx (·.name == ctor)]? with
      | none => simp [lowerExpr, found, atIndex] at compiled
      | some constructor =>
          simp only [lowerExpr, found, atIndex] at compiled
          obtain ⟨wires, s₁, argsRun, rest⟩ := bind_ok.mp compiled
          split at rest
          · simp [StateT.bind, bind, Except.bind] at rest
          · rename_i types
            obtain ⟨⟨⟩, middle, unchanged, rest⟩ := bind_ok.mp rest
            obtain ⟨_, rfl⟩ := pure_ok.mp unchanged
            obtain ⟨layout, middle, layoutRun, rest⟩ := bind_ok.mp rest
            obtain ⟨expansion, rfl⟩ := getLayout_eq layoutRun
            split at rest
            · simp [StateT.bind, bind, Except.bind] at rest
            · obtain ⟨⟨⟩, middle, unchanged, finished⟩ := bind_ok.mp rest
              obtain ⟨_, rfl⟩ := pure_ok.mp unchanged
              obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
              obtain ⟨previous, evaluated⟩ := lowerArgs_sound_of hArgs argsRun valid
              refine ⟨previous, fun active environment decoded => ?_⟩
              obtain ⟨values, argsDecode, argsEval⟩ := evaluated active environment decoded
              have ctorName : constructor.name = ctor := by
                simpa using List.findIdx_of_getElem?_eq_some atIndex
              refine ⟨.construct name ctor values, ?_, .construct argsEval⟩
              have constructed := WireValue.decode_construct checked tags found atIndex argsDecode
                (by simpa [Function.comp_def, WireValue.map] using (not_ne_iff.mp types)) expansion
              simpa [ctorName, WireValue.map, List.map_flatMap, List.flatMap_map,
                List.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using constructed

theorem lowerExpr_project_sound [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {operand : Expr F} {index : Nat}
    {output : Symbolic F} {before after : BuildState F}
    (hOperand : ExprSound program rom calls sourceCalls function operand)
    (compiled : lowerExpr program function locals enable (.project operand index) before = .ok (output, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
      ExpressionMeaning program.enums rom sourceCalls environment (.project operand index)
        (output.map (ArithExpr.denote assignment))) := by
  simp only [lowerExpr] at compiled
  obtain ⟨input, s₁, inputRun, rest⟩ := bind_ok.mp compiled
  rcases input with ⟨type, words⟩
  cases type with
  | field | ptr | enum => simp at rest
  | tuple types =>
      dsimp only at rest
      obtain ⟨wires, s₂, splitRun, rest⟩ := bind_ok.mp rest
      have unchanged := (splitValues_spec splitRun).1
      subst s₂
      cases projected : wires[index]? with
      | none => simp [projected] at rest
      | some result =>
          obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [projected] using rest)
          obtain ⟨previous, evaluated⟩ := hOperand inputRun valid
          refine ⟨previous, fun active environment decoded => ?_⟩
          obtain ⟨value, inputDecode, inputEval⟩ := evaluated active environment decoded
          obtain ⟨values, rfl, decodedValues⟩ := splitValues_decode checked splitRun inputDecode
          obtain ⟨value, valueAt, valueDecode⟩ := decodedValues.getElem (index := index)
            (wire := result.map (ArithExpr.denote assignment))
            (by simp [List.getElem?_map, projected])
          exact ⟨value, valueDecode, .project inputEval (by simp [projectValue, valueAt, pure, Except.pure])⟩

theorem lowerExpr_letValue_sound [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {pattern : Pattern F} {operand body : Expr F}
    {output : Symbolic F} {before after : BuildState F}
    (hOperand : ExprSound program rom calls sourceCalls function operand)
    (hBody : ExprSound program rom calls sourceCalls function body)
    (compiled : lowerExpr program function locals enable (.letValue pattern operand body) before = .ok (output, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
      ExpressionMeaning program.enums rom sourceCalls environment (.letValue pattern operand body)
        (output.map (ArithExpr.denote assignment))) := by
  simp only [lowerExpr] at compiled
  obtain ⟨input, s₁, inputRun, rest⟩ := bind_ok.mp compiled
  obtain ⟨⟨test, bindings⟩, s₂, patternRun, rest⟩ := bind_ok.mp rest
  obtain ⟨⟨⟩, s₃, guardRun, bodyRun⟩ := bind_ok.mp rest
  obtain ⟨s₃valid, bodyEval⟩ := hBody bodyRun valid
  obtain ⟨s₂valid, equation⟩ := constrain_valid guardRun s₃valid
  obtain ⟨s₁valid, _, matched⟩ := lowerPattern_sound checked tags patternRun s₂valid
  obtain ⟨previous, inputEval⟩ := hOperand inputRun s₁valid
  refine ⟨previous, fun active environment decoded => ?_⟩
  obtain ⟨inputValue, inputDecode, inputEval⟩ := inputEval active environment decoded
  have testOne : test.denote assignment = 1 := by
    change enable.denote assignment * (test.denote assignment - 1) = 0 at equation
    simpa [active, sub_eq_zero] using equation
  rcases matched inputValue inputDecode with ⟨values, matched, _, decodedBindings⟩ | ⟨_, zero⟩
  · obtain ⟨value, resultDecode, evaluated⟩ := bodyEval active (values ++ environment)
      (by simpa only [localsEnvironment_append] using decodedBindings.append decoded)
    exact ⟨value, resultDecode, .letValue inputEval matched evaluated⟩
  · exact (zero_ne_one (zero.symm.trans testOne)).elim

end Aiur.Circuit.Compiler
