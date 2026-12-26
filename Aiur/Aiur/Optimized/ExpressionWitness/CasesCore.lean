import Aiur.Optimized.ExpressionWitness.Args

namespace Aiur.Optimized.Compiler

variable {F : Type} [Field F] [DecidableEq F]
open Circuit.Compiler (Bounded LocalsBounded localsEnvironment localsEnvironment_append)

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem lower_literal_complete {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {scope : ScopeId} {literal : F}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (compiled : lower program function locals scope (.literal literal) target before = .ok (output, after))
    {rom : WireROM F} {initial : Witness → F}
    (stateLayout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (targetBound : TargetBound (F := F) before.roles.size target)
    {environment : Environment F} {value : Value F}
    (targetDecode : TargetDecodes program.enums target initial value)
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.literal literal) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.roles.size output ∧
      (output.map (Circuit.ArithExpr.denote assignment)).decode program.enums = some value := by
  have allStructure := (lower_scoped compiled scopeLayout scopeValid).1
  rw [lower.eq_def] at compiled
  obtain ⟨wire, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_complete checked scopeLayout scopeValid targetBound targetDecode allStructure ?_ finishRun
  cases evaluated
  obtain ⟨rfl, rfl⟩ := pure_ok.mp valueRun
  exact ⟨initial, .refl stateLayout ((before.valid_iff_reference rom calls initial).mp valid),
    Circuit.Compiler.bounded_field.mpr rfl, WireValue.decode_field _ _⟩

theorem lower_var_complete {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {scope : ScopeId} {name : String}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (compiled : lower program function locals scope (.var name) target before = .ok (output, after))
    {rom : WireROM F} {initial : Witness → F}
    (stateLayout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (localsBound : LocalsBounded before.roles.size locals)
    (targetBound : TargetBound (F := F) before.roles.size target)
    {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F} (targetDecode : TargetDecodes program.enums target initial value)
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.var name) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.roles.size output ∧
      (output.map (Circuit.ArithExpr.denote assignment)).decode program.enums = some value := by
  have allStructure := (lower_scoped compiled scopeLayout scopeValid).1
  rw [lower.eq_def] at compiled
  obtain ⟨wire, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_complete checked scopeLayout scopeValid targetBound targetDecode allStructure ?_ finishRun
  cases evaluated with
  | var lookup =>
      cases found : locals.find? (·.1 == name) with
      | none => simp [found] at valueRun
      | some binding =>
          rcases binding with ⟨bindingName, result⟩
          have same : bindingName = name := by simpa using List.find?_some found
          subst bindingName
          obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [found] using valueRun)
          obtain ⟨actual, actualFound, valueDecode⟩ := decoded.find name
            (wire := (name, result.map (Circuit.ArithExpr.denote initial)))
            (by simp [localsEnvironment, List.find?_map, Function.comp_def, found])
          have equal := (Prod.mk.inj (Option.some.inj (actualFound.symm.trans lookup))).2
          exact ⟨initial, .refl stateLayout ((before.valid_iff_reference rom calls initial).mp valid),
            localsBound _ (List.mem_of_find?_eq_some found), equal ▸ valueDecode⟩

theorem lower_tuple_complete {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {scope : ScopeId} {items : List (Expr F)}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hItems : ∀ item ∈ items, ExprComplete program sourceCalls calls function item)
    (compiled : lower program function locals scope (.tuple items) target before = .ok (output, after))
    {rom : WireROM F} {initial : Witness → F}
    (stateLayout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (localsBound : LocalsBounded before.roles.size locals)
    (targetBound : TargetBound (F := F) before.roles.size target)
    (active : (before.activation scope).denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F} (targetDecode : TargetDecodes program.enums target initial value)
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.tuple items) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.roles.size output ∧
      (output.map (Circuit.ArithExpr.denote assignment)).decode program.enums = some value := by
  have allStructure := (lower_scoped compiled scopeLayout scopeValid).1
  rw [lower.eq_def] at compiled
  obtain ⟨wire, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_complete checked scopeLayout scopeValid targetBound targetDecode allStructure ?_ finishRun
  cases evaluated with
  | tuple itemsEval =>
      obtain ⟨wires, last, argsRun, finished⟩ := bind_ok.mp valueRun
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      obtain ⟨a, ext, bounds, valuesDecode⟩ := lowerArgs_complete_of hItems argsRun
        stateLayout scopeLayout valid scopeValid localsBound active decoded itemsEval
      exact ⟨a, ext, Circuit.Compiler.bounded_tuple.mpr bounds, by
        simpa only [WireValue.map_tuple] using WireValue.decode_tuple checked tags valuesDecode⟩

theorem lower_construct_complete {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {scope : ScopeId}
    {name ctor : String} {args : List (Expr F)}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hArgs : ∀ arg ∈ args, ExprComplete program sourceCalls calls function arg)
    (compiled : lower program function locals scope (.construct name ctor args) target before = .ok (output, after))
    {rom : WireROM F} {initial : Witness → F}
    (stateLayout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (localsBound : LocalsBounded before.roles.size locals)
    (targetBound : TargetBound (F := F) before.roles.size target)
    (active : (before.activation scope).denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F} (targetDecode : TargetDecodes program.enums target initial value)
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.construct name ctor args) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.roles.size output ∧
      (output.map (Circuit.ArithExpr.denote assignment)).decode program.enums = some value := by
  have allStructure := (lower_scoped compiled scopeLayout scopeValid).1
  rw [lower.eq_def] at compiled
  obtain ⟨wire, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_complete checked scopeLayout scopeValid targetBound targetDecode allStructure ?_ finishRun
  cases evaluated with
  | construct argsEval =>
      cases found : program.enums.findEnum? name with
      | none => simp [found] at valueRun
      | some definition =>
          cases atIndex : definition.constructors[definition.constructors.findIdx (·.name == ctor)]? with
          | none => simp [found, atIndex] at valueRun
          | some constructor =>
              simp only [found, atIndex] at valueRun
              obtain ⟨wires, s₁, argsRun, rest⟩ := bind_ok.mp valueRun
              split at rest
              · simp [StateT.bind, bind, Except.bind] at rest
              · rename_i types
                obtain ⟨⟨⟩, unchangedState, unchanged, layoutBind⟩ := bind_ok.mp rest
                obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
                subst unchangedState
                obtain ⟨typeLayout, layoutState, layoutRun, shapeBind⟩ := bind_ok.mp layoutBind
                obtain ⟨expansion, stateEq⟩ := getLayout_eq layoutRun
                subst layoutState
                split at shapeBind
                · simp [StateT.bind, bind, Except.bind] at shapeBind
                · obtain ⟨⟨⟩, unchangedState, unchanged, finished⟩ := bind_ok.mp shapeBind
                  obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
                  subst unchangedState
                  obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
                  obtain ⟨a, ext, valuesBound, argsDecode⟩ := lowerArgs_complete_of hArgs
                    argsRun stateLayout scopeLayout valid scopeValid localsBound active decoded argsEval
                  refine ⟨a, ext, ?_, ?_⟩
                  · unfold Bounded
                    refine Layout.enumWords_all _ _ _ ?_ ?_
                    · rfl
                    · intro polynomial member
                      simp only [List.mem_append] at member
                      rcases member with member | member
                      · obtain ⟨item, member, leaf⟩ := List.mem_flatMap.mp member
                        exact valuesBound item member polynomial leaf
                      · have zero : polynomial = .const 0 := List.eq_of_mem_replicate member
                        subst polynomial; rfl
                  · have ctorName : constructor.name = ctor := by
                      simpa using List.findIdx_of_getElem?_eq_some atIndex
                    have constructed := WireValue.decode_construct checked tags found atIndex argsDecode
                      (by simpa [Function.comp_def, WireValue.map] using not_ne_iff.mp types) expansion
                    simpa [ctorName, WireValue.map, List.map_flatMap, List.flatMap_map,
                      List.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using constructed

theorem lower_project_complete {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {scope : ScopeId}
    {operand : Expr F} {index : Nat}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hOperand : ExprComplete program sourceCalls calls function operand)
    (compiled : lower program function locals scope (.project operand index) target before = .ok (output, after))
    {rom : WireROM F} {initial : Witness → F}
    (stateLayout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (localsBound : LocalsBounded before.roles.size locals)
    (targetBound : TargetBound (F := F) before.roles.size target)
    (active : (before.activation scope).denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F} (targetDecode : TargetDecodes program.enums target initial value)
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.project operand index) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.roles.size output ∧
      (output.map (Circuit.ArithExpr.denote assignment)).decode program.enums = some value := by
  have allStructure := (lower_scoped compiled scopeLayout scopeValid).1
  rw [lower.eq_def] at compiled
  obtain ⟨wire, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_complete checked scopeLayout scopeValid targetBound targetDecode allStructure ?_ finishRun
  cases evaluated with
  | project inputEval projected =>
      obtain ⟨input, s₁, inputRun, rest⟩ := bind_ok.mp valueRun
      rcases input with ⟨type, words⟩
      cases type with
      | field | ptr | enum => simp at rest
      | tuple types =>
          dsimp only at rest
          obtain ⟨items, last, splitRun, tailBind⟩ := bind_ok.mp rest
          obtain ⟨stateEq, reference⟩ := splitValues_reference splitRun
          subst last
          cases found : items[index]? with
          | none => simp [found] at tailBind
          | some result =>
              obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [found] using tailBind)
              obtain ⟨a, ext, bounds, inputDecode⟩ := hOperand inputRun
                stateLayout scopeLayout valid scopeValid localsBound (by simp [TargetBound]) active decoded
                (by simp [TargetDecodes]) inputEval
              obtain ⟨values, rfl, valuesDecode⟩ := Circuit.Compiler.splitValues_decode checked (reference {}) inputDecode
              obtain ⟨actual, atValue, valueDecode⟩ := valuesDecode.getElem (index := index)
                (wire := result.map (Circuit.ArithExpr.denote a)) (by simp [List.getElem?_map, found])
              have same : actual = value := by simpa [projectValue, atValue, pure, Except.pure] using projected
              exact ⟨a, ext, splitValues_bounded splitRun bounds result (List.mem_of_getElem? found), same ▸ valueDecode⟩

theorem lower_letValue_complete {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {scope : ScopeId}
    {pat : Pattern F} {operand body : Expr F}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hOperand : ExprComplete program sourceCalls calls function operand)
    (hBody : ExprComplete program sourceCalls calls function body)
    (compiled : lower program function locals scope (.letValue pat operand body) target before = .ok (output, after))
    {rom : WireROM F} {initial : Witness → F}
    (stateLayout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (localsBound : LocalsBounded before.roles.size locals)
    (targetBound : TargetBound (F := F) before.roles.size target)
    (active : (before.activation scope).denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F} (targetDecode : TargetDecodes program.enums target initial value)
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.letValue pat operand body) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.roles.size output ∧
      (output.map (Circuit.ArithExpr.denote assignment)).decode program.enums = some value := by
  have allStructure := (lower_scoped compiled scopeLayout scopeValid).1
  rw [lower.eq_def] at compiled
  obtain ⟨wire, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_complete checked scopeLayout scopeValid targetBound targetDecode allStructure ?_ finishRun
  cases evaluated with
  | letValue inputEval matched bodyEval =>
      obtain ⟨input, s₁, inputRun, rest⟩ := bind_ok.mp valueRun
      obtain ⟨⟨conditions, bindings⟩, s₂, patternRun, restBind⟩ := bind_ok.mp rest
      obtain ⟨⟨⟩, s₃, conditionsRun, bodyRun⟩ := bind_ok.mp restBind
      obtain ⟨a, inputExt, inputBound, inputDecode⟩ := hOperand inputRun
        stateLayout scopeLayout valid scopeValid localsBound (by simp [TargetBound]) active decoded
        (by simp [TargetDecodes]) inputEval
      obtain ⟨inputStructure, inputScoped⟩ := lower_scoped inputRun scopeLayout scopeValid
      obtain ⟨stateEq, conditionBound, bindingsBound⟩ := pattern_bounded patternRun inputBound
      subst s₂
      have meaning := (pattern_correct checked tags patternRun).2 a _ inputDecode
      obtain ⟨bindingDecode, conditionZero⟩ :
          DecodesEnvironment program.enums (localsEnvironment bindings a) _ ∧ AllZero conditions a := by
        rcases meaning with ⟨environment, actual, zeros, bindingsDecode⟩ | ⟨absent, _⟩
        · have same := Option.some.inj (actual.symm.trans matched)
          exact ⟨same ▸ bindingsDecode, zeros⟩
        · rw [matched] at absent; cases absent
      have conditionsRun' : (do for c in conditions do equation scope c : Build F Unit)
          s₁ = .ok ((), s₃) := bind_ok.mpr ⟨PUnit.unit, s₃, conditionsRun, rfl⟩
      have equationsExt := equations_complete conditionsRun' inputExt.layout inputExt.validAssignment
        (inputScoped.activation_bound scope) conditionBound (Or.inr conditionZero)
      have equationsScoped := equations_scoped conditionsRun' inputScoped (inputStructure.scopeValid scopeValid)
      have equationsScopes := equations_scopes conditionsRun'
      have untilBody := inputExt.trans equationsExt
      have currentActive : (s₃.activation scope).denote a = 1 := by
        simpa only [State.activation, equationsScopes] using
          (inputExt.activation inputStructure scopeLayout scopeValid).trans active
      have currentScope : scope < s₃.scopes.size := by
        rw [equationsScopes]; exact inputStructure.scopeValid scopeValid
      obtain ⟨b, bodyExt, bodyBound, resultDecode⟩ := hBody bodyRun
        equationsExt.layout equationsScoped equationsExt.validAssignment currentScope
        (Circuit.Compiler.localsBounded_append.mpr
          ⟨bindingsBound.mono equationsExt.increase, localsBound.mono untilBody.increase⟩)
        (targetBound.mono untilBody.increase) currentActive
        (by simpa only [localsEnvironment_append] using bindingDecode.append (untilBody.environment localsBound decoded))
        (Extension.targetDecode untilBody targetBound targetDecode) bodyEval
      exact ⟨b, untilBody.trans bodyExt, bodyBound, resultDecode⟩

end Aiur.Optimized.Compiler
