import Aiur.Optimized.ExpressionCorrectness.Context

namespace Aiur.Optimized.Compiler

open Circuit.Compiler (ExpressionMeaning localsEnvironment localsEnvironment_append)

variable {F : Type} [Field F] [DecidableEq F]

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem lower_literal_sound {program : Program F} {calls : Circuit.CallRelation F}
    {sourceCalls : Aiur.CallRelation F} {rom : WireROM F}
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    {function : String} {locals : Locals F} {scope : ScopeId} {literal : F}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (compiled : lower program function locals scope (.literal literal) target before = .ok (output, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment (.literal literal) →
        ExpressionMeaning program.enums rom sourceCalls environment (.literal literal)
          (output.map (Circuit.ArithExpr.denote assignment))) := by
  rw [lower.eq_def] at compiled
  obtain ⟨value, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_sound ?_ finishRun
  obtain ⟨rfl, rfl⟩ := pure_ok.mp valueRun
  exact ⟨.refl _, fun _ _ valid => ⟨valid, fun _ _ _ _ _ =>
    ⟨.field literal, by simp [Scalar.Circuit.ArithExpr.denote], .literal⟩⟩⟩

theorem lower_var_sound {program : Program F} {calls : Circuit.CallRelation F}
    {sourceCalls : Aiur.CallRelation F} {rom : WireROM F}
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    {function : String} {locals : Locals F} {scope : ScopeId} {name : String}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (compiled : lower program function locals scope (.var name) target before = .ok (output, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment (.var name) →
        ExpressionMeaning program.enums rom sourceCalls environment (.var name)
          (output.map (Circuit.ArithExpr.denote assignment))) := by
  rw [lower.eq_def] at compiled
  obtain ⟨value, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_sound ?_ finishRun
  cases found : locals.find? (·.1 == name) with
  | none => simp [found] at valueRun
  | some binding =>
      rcases binding with ⟨bindingName, wire⟩
      have same : bindingName = name := by simpa using List.find?_some found
      subst bindingName
      obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [found] using valueRun)
      refine ⟨.refl _, fun assignment _ valid => ⟨valid, fun _ environment decoded _ _ => ?_⟩⟩
      obtain ⟨value, lookup, valueDecode⟩ := decoded.find name
        (wire := (name, wire.map (Circuit.ArithExpr.denote assignment)))
        (by simp [localsEnvironment, List.find?_map, Function.comp_def, found])
      exact ⟨value, valueDecode, .var lookup⟩

theorem lower_tuple_sound {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F} {rom : WireROM F}
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    {function : String} {locals : Locals F} {scope : ScopeId} {items : List (Expr F)}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hItems : ∀ item ∈ items, ExprSound program rom calls sourceCalls guard function item)
    (compiled : lower program function locals scope (.tuple items) target before = .ok (output, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment (.tuple items) →
        ExpressionMeaning program.enums rom sourceCalls environment (.tuple items)
          (output.map (Circuit.ArithExpr.denote assignment))) := by
  rw [lower.eq_def] at compiled
  obtain ⟨value, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_sound ?_ finishRun
  obtain ⟨wires, last, argsRun, finished⟩ := bind_ok.mp valueRun
  obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
  obtain ⟨extension, meaning⟩ := lowerArgs_sound_of hItems argsRun
  refine ⟨extension, fun assignment root valid => ?_⟩
  obtain ⟨previous, evaluated⟩ := meaning assignment root valid
  refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
  obtain ⟨values, decodedValues, evaluations⟩ := evaluated active environment decoded trusted
    (fun item member => guard.sub guarded (.tuple member))
  exact ⟨.tuple values, by
    simpa only [WireValue.map_tuple] using WireValue.decode_tuple checked tags decodedValues,
    .tuple evaluations⟩

theorem lower_construct_sound {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F} {rom : WireROM F}
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    {function : String} {locals : Locals F} {scope : ScopeId}
    {name ctor : String} {args : List (Expr F)}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hArgs : ∀ arg ∈ args, ExprSound program rom calls sourceCalls guard function arg)
    (compiled : lower program function locals scope (.construct name ctor args) target before = .ok (output, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment (.construct name ctor args) →
        ExpressionMeaning program.enums rom sourceCalls environment (.construct name ctor args)
          (output.map (Circuit.ArithExpr.denote assignment))) := by
  rw [lower.eq_def] at compiled
  obtain ⟨value, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_sound ?_ finishRun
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
            obtain ⟨layout, layoutState, layoutRun, shapeBind⟩ := bind_ok.mp layoutBind
            obtain ⟨expansion, stateEq⟩ := getLayout_eq layoutRun
            subst layoutState
            split at shapeBind
            · simp [StateT.bind, bind, Except.bind] at shapeBind
            · obtain ⟨⟨⟩, unchangedState, unchanged, finished⟩ := bind_ok.mp shapeBind
              obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
              subst unchangedState
              obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
              obtain ⟨extension, meaning⟩ := lowerArgs_sound_of hArgs argsRun
              refine ⟨extension, fun assignment root valid => ?_⟩
              obtain ⟨previous, evaluated⟩ := meaning assignment root valid
              refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
              obtain ⟨values, argsDecode, argsEval⟩ := evaluated active environment decoded trusted
                (fun item member => guard.sub guarded (.construct member))
              have ctorName : constructor.name = ctor := by
                simpa using List.findIdx_of_getElem?_eq_some atIndex
              refine ⟨.construct name ctor values, ?_, .construct argsEval⟩
              have constructed := WireValue.decode_construct checked tags found atIndex argsDecode
                (by simpa [Function.comp_def, WireValue.map] using (not_ne_iff.mp types)) expansion
              simpa [ctorName, WireValue.map, List.map_flatMap, List.flatMap_map,
                List.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using constructed

theorem lower_project_sound {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F} {rom : WireROM F}
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    {function : String} {locals : Locals F} {scope : ScopeId}
    {operand : Expr F} {index : Nat}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hOperand : ExprSound program rom calls sourceCalls guard function operand)
    (compiled : lower program function locals scope (.project operand index) target before = .ok (output, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment (.project operand index) →
        ExpressionMeaning program.enums rom sourceCalls environment (.project operand index)
          (output.map (Circuit.ArithExpr.denote assignment))) := by
  rw [lower.eq_def] at compiled
  obtain ⟨value, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_sound ?_ finishRun
  obtain ⟨input, s₁, inputRun, rest⟩ := bind_ok.mp valueRun
  rcases input with ⟨type, words⟩
  cases type with
  | field | ptr | enum => simp at rest
  | tuple types =>
      dsimp only at rest
      obtain ⟨wires, s₂, splitRun, resultBind⟩ := bind_ok.mp rest
      obtain ⟨stateEq, reference⟩ := splitValues_reference splitRun
      subst s₂
      cases projected : wires[index]? with
      | none => simp [projected] at resultBind
      | some result =>
          obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [projected] using resultBind)
          obtain ⟨extension, meaning⟩ := hOperand inputRun
          refine ⟨extension, fun assignment root valid => ?_⟩
          obtain ⟨previous, evaluated⟩ := meaning assignment root valid
          refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
          obtain ⟨value, inputDecode, inputEval⟩ := evaluated active environment decoded trusted (guard.sub guarded (by constructor))
          obtain ⟨values, rfl, decodedValues⟩ := Circuit.Compiler.splitValues_decode checked (reference {}) inputDecode
          obtain ⟨value, valueAt, valueDecode⟩ := decodedValues.getElem (index := index)
            (wire := result.map (Circuit.ArithExpr.denote assignment))
            (by simp [List.getElem?_map, projected])
          exact ⟨value, valueDecode, .project inputEval (by simp [projectValue, valueAt, pure, Except.pure])⟩

theorem lower_letValue_sound {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {rom : WireROM F} (romValid : rom.Valid)
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    (callProvenance : ∀ name args result, sourceCalls name args result →
      (∀ v ∈ args, (rom.decode program.enums).Provenance v) →
      (rom.decode program.enums).Provenance result)
    {function : String} {locals : Locals F} {scope : ScopeId}
    {pat : Pattern F} {operand body : Expr F}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hOperand : ExprSound program rom calls sourceCalls guard function operand)
    (hBody : ExprSound program rom calls sourceCalls guard function body)
    (compiled : lower program function locals scope (.letValue pat operand body) target before = .ok (output, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment (.letValue pat operand body) →
        ExpressionMeaning program.enums rom sourceCalls environment (.letValue pat operand body)
          (output.map (Circuit.ArithExpr.denote assignment))) := by
  rw [lower.eq_def] at compiled
  obtain ⟨value, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_sound ?_ finishRun
  obtain ⟨input, s₁, inputRun, patternBind⟩ := bind_ok.mp valueRun
  obtain ⟨⟨conditions, bindings⟩, s₂, patternRun, guardBind⟩ := bind_ok.mp patternBind
  obtain ⟨stateEq, matched⟩ := pattern_correct checked tags patternRun
  subst s₂
  obtain ⟨⟨⟩, s₃, guardRun, bodyRun⟩ := bind_ok.mp guardBind
  have guardRun' : (do for condition in conditions do equation scope condition : Build F Unit)
      s₁ = .ok ((), s₃) := bind_ok.mpr ⟨(), s₃, guardRun, rfl⟩
  obtain ⟨inputExtension, inputMeaning⟩ := hOperand inputRun
  have guardExtension := equations_extends guardRun'
  obtain ⟨bodyExtension, bodyMeaning⟩ := hBody bodyRun
  have beforeBody := inputExtension.trans guardExtension
  refine ⟨beforeBody.trans bodyExtension, fun assignment root valid => ?_⟩
  obtain ⟨s₃valid, bodyEval⟩ := bodyMeaning assignment (beforeBody.active root) valid
  obtain ⟨s₁valid, equations⟩ := equations_sound guardRun' s₃valid
  obtain ⟨previous, inputEval⟩ := inputMeaning assignment root s₁valid
  refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
  obtain ⟨inputValue, inputDecode, inputEval⟩ := inputEval active environment decoded trusted
    (guard.sub guarded .letValue)
  have zeros : AllZero conditions assignment := fun condition member => by
    simpa only [inputExtension.active active, one_mul] using equations condition member
  rcases matched assignment inputValue inputDecode with
    ⟨values, matched, _, decodedBindings⟩ | ⟨_, failed⟩
  · obtain ⟨value, resultDecode, evaluated⟩ := bodyEval (beforeBody.active active) (values ++ environment)
      (by simpa only [localsEnvironment_append] using decodedBindings.append decoded)
      (by
        intro binding member
        rcases List.mem_append.mp member with member | member
        · exact Pattern.bindings_provenance
            (inputEval.provenance (WireROM.decode_valid romValid) callProvenance trusted) matched binding member
        · exact trusted binding member)
      (guard.sub guarded (.letBody inputEval matched))
    exact ⟨value, resultDecode, .letValue inputEval matched evaluated⟩
  · exact (failed zeros).elim

end Aiur.Optimized.Compiler
