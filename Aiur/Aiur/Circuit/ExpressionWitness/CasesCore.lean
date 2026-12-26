import Aiur.Circuit.ExpressionWitness.Context

namespace Aiur.Circuit.Compiler

variable {F : Type} {rom : WireROM F}

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem lowerExpr_literal_complete [Field F] [DecidableEq F]
    {program : Program F} {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F} {literal : F}
    {output : Symbolic F} {before after : BuildState F}
    (compiled : lowerExpr program function locals enable (.literal literal) before = .ok (output, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    {environment : Environment F} {value : Value F}
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.literal literal) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output ∧
      (output.map (ArithExpr.denote assignment)).decode program.enums = some value := by
  cases evaluated
  obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerExpr] using compiled)
  exact ⟨initial, .refl layout valid, bounded_field.mpr rfl, WireValue.decode_field _ _⟩

theorem lowerExpr_var_complete [Field F] [DecidableEq F]
    {program : Program F} {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F} {name : String}
    {output : Symbolic F} {before after : BuildState F}
    (compiled : lowerExpr program function locals enable (.var name) before = .ok (output, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F}
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.var name) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output ∧
      (output.map (ArithExpr.denote assignment)).decode program.enums = some value := by
  cases evaluated with
  | var lookup =>
      cases found : locals.find? (·.1 == name) with
      | none => simp [lowerExpr, found] at compiled
      | some binding =>
          rcases binding with ⟨bindingName, result⟩
          have same : bindingName = name := by simpa using List.find?_some found
          subst bindingName
          obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerExpr, found] using compiled)
          obtain ⟨actual, actualFound, valueDecode⟩ := decoded.find name
            (wire := (name, result.map (ArithExpr.denote initial)))
            (by simp [localsEnvironment, List.find?_map, Function.comp_def, found])
          have equal := (Prod.mk.inj (Option.some.inj (actualFound.symm.trans lookup))).2
          exact ⟨initial, .refl layout valid, localsBound _ (List.mem_of_find?_eq_some found), equal ▸ valueDecode⟩

theorem lowerExpr_tuple_complete [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F} {items : List (Expr F)}
    {output : Symbolic F} {before after : BuildState F}
    (hItems : ∀ item ∈ items, ExprComplete program rom sourceCalls calls function item)
    (compiled : lowerExpr program function locals enable (.tuple items) before = .ok (output, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) (enableBound : enable.inBounds before.nextVar = true)
    (active : enable.denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F}
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.tuple items) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output ∧
      (output.map (ArithExpr.denote assignment)).decode program.enums = some value := by
  cases evaluated with
  | tuple itemsEval =>
      simp only [lowerExpr] at compiled
      obtain ⟨wires, middle, argsRun, finished⟩ := bind_ok.mp compiled
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      obtain ⟨a, ext, bounds, valuesDecode⟩ := lowerArgs_complete_of hItems argsRun
        layout valid localsBound enableBound active decoded itemsEval
      exact ⟨a, ext, bounded_tuple.mpr bounds, by
        simpa only [WireValue.map_tuple] using WireValue.decode_tuple checked tags valuesDecode⟩

theorem lowerExpr_construct_complete [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {name ctor : String} {args : List (Expr F)}
    {output : Symbolic F} {before after : BuildState F}
    (hArgs : ∀ arg ∈ args, ExprComplete program rom sourceCalls calls function arg)
    (compiled : lowerExpr program function locals enable (.construct name ctor args) before = .ok (output, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) (enableBound : enable.inBounds before.nextVar = true)
    (active : enable.denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F}
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.construct name ctor args) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output ∧
      (output.map (ArithExpr.denote assignment)).decode program.enums = some value := by
  cases evaluated with
  | construct argsEval =>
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
                obtain ⟨typeLayout, middle, layoutRun, rest⟩ := bind_ok.mp rest
                obtain ⟨expansion, rfl⟩ := getLayout_eq layoutRun
                split at rest
                · simp [StateT.bind, bind, Except.bind] at rest
                · obtain ⟨⟨⟩, middle, unchanged, finished⟩ := bind_ok.mp rest
                  obtain ⟨_, rfl⟩ := pure_ok.mp unchanged
                  obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
                  obtain ⟨a, ext, valuesBound, argsDecode⟩ := lowerArgs_complete_of hArgs
                    argsRun layout valid localsBound enableBound active decoded argsEval
                  refine ⟨a, ext, ?_, ?_⟩
                  · unfold Bounded
                    refine Layout.enumWords_all _ _ _ ?_ ?_
                    · rfl
                    · intro polynomial member
                      simp only [List.mem_append] at member
                      rcases member with member | member
                      · obtain ⟨wire, member, leaf⟩ := List.mem_flatMap.mp member
                        exact valuesBound wire member polynomial leaf
                      · have zero : polynomial = .const 0 := List.eq_of_mem_replicate member
                        subst polynomial; rfl
                  · have ctorName : constructor.name = ctor := by
                      simpa using List.findIdx_of_getElem?_eq_some atIndex
                    have constructed := WireValue.decode_construct checked tags found atIndex argsDecode
                      (by simpa [Function.comp_def, WireValue.map] using not_ne_iff.mp types) expansion
                    simpa [ctorName, WireValue.map, List.map_flatMap, List.flatMap_map,
                      List.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using constructed

theorem lowerExpr_project_complete [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {operand : Expr F} {index : Nat}
    {output : Symbolic F} {before after : BuildState F}
    (hOperand : ExprComplete program rom sourceCalls calls function operand)
    (compiled : lowerExpr program function locals enable (.project operand index) before = .ok (output, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) (enableBound : enable.inBounds before.nextVar = true)
    (active : enable.denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F}
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.project operand index) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output ∧
      (output.map (ArithExpr.denote assignment)).decode program.enums = some value := by
  cases evaluated with
  | project inputEval projected =>
      simp only [lowerExpr] at compiled
      obtain ⟨input, middle, inputRun, rest⟩ := bind_ok.mp compiled
      rcases input with ⟨type, words⟩
      cases type with
      | field | ptr | enum => simp at rest
      | tuple types =>
          dsimp only at rest
          obtain ⟨wires, last, splitRun, rest⟩ := bind_ok.mp rest
          have unchanged := (splitValues_spec splitRun).1
          subst last
          cases found : wires[index]? with
          | none => simp [found] at rest
          | some result =>
              obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [found] using rest)
              obtain ⟨a, ext, bounds, inputDecode⟩ := hOperand inputRun
                layout valid localsBound enableBound active decoded inputEval
              obtain ⟨values, rfl, valuesDecode⟩ := splitValues_decode checked splitRun inputDecode
              obtain ⟨actual, atValue, valueDecode⟩ := valuesDecode.getElem (index := index)
                (wire := result.map (ArithExpr.denote a)) (by simp [List.getElem?_map, found])
              have same : actual = value := by simpa [projectValue, atValue, pure, Except.pure] using projected
              exact ⟨a, ext, splitValues_bounded splitRun bounds result (List.mem_of_getElem? found), same ▸ valueDecode⟩

theorem lowerExpr_letValue_complete [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {pattern : Pattern F} {operand body : Expr F}
    {output : Symbolic F} {before after : BuildState F}
    (hOperand : ExprComplete program rom sourceCalls calls function operand)
    (hBody : ExprComplete program rom sourceCalls calls function body)
    (compiled : lowerExpr program function locals enable (.letValue pattern operand body) before = .ok (output, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) (enableBound : enable.inBounds before.nextVar = true)
    (active : enable.denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F}
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.letValue pattern operand body) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output ∧
      (output.map (ArithExpr.denote assignment)).decode program.enums = some value := by
  cases evaluated with
  | letValue inputEval matched bodyEval =>
      simp only [lowerExpr] at compiled
      obtain ⟨input, s₁, inputRun, rest⟩ := bind_ok.mp compiled
      obtain ⟨⟨test, bindings⟩, s₂, patternRun, rest⟩ := bind_ok.mp rest
      obtain ⟨⟨⟩, s₃, guardRun, bodyRun⟩ := bind_ok.mp rest
      obtain ⟨a, e₁, inputBound, inputDecode⟩ := hOperand inputRun
        layout valid localsBound enableBound active decoded inputEval
      obtain ⟨b, e₂, testBound, bindingsBound⟩ := lowerPattern_complete patternRun e₁.layout e₁.valid inputBound
      have chainExt := e₁.trans e₂
      have patternTest := (lowerPattern_sound checked tags patternRun e₂.valid).2.2 _
        (e₂.decoded_value inputBound inputDecode)
      obtain ⟨bindingsDecode, testOne⟩ : DecodesEnvironment program.enums
          (localsEnvironment bindings b) _ ∧ test.denote b = 1 := by
        rcases patternTest with ⟨values, actualMatch, one, formed⟩ | ⟨absent, _⟩
        · have same := Option.some.inj (actualMatch.symm.trans matched)
          exact ⟨same ▸ formed, one⟩
        · rw [matched] at absent; cases absent
      have e₃ := guarded_complete guardRun e₂.layout e₂.valid (chainExt.bound enableBound)
        (by simpa [Scalar.Circuit.ArithExpr.inBounds] using testBound)
        (Or.inr (by change test.denote b - 1 = 0; simp [testOne]))
      obtain ⟨c, e₄, bodyBound, resultDecode⟩ := hBody bodyRun
        e₃.layout e₃.valid
        (localsBounded_append.mpr ⟨bindingsBound.mono e₃.increase, localsBound.mono (chainExt.trans e₃).increase⟩)
        ((chainExt.trans e₃).bound enableBound) (((chainExt.trans e₃).polynomial enableBound).trans active)
        (by simpa only [localsEnvironment_append] using bindingsDecode.append (chainExt.environment localsBound decoded)) bodyEval
      exact ⟨c, (chainExt.trans e₃).trans e₄, bodyBound, resultDecode⟩

end Aiur.Circuit.Compiler
