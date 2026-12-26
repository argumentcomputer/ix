import Aiur.Optimized.ExpressionCorrectness.Context

namespace Aiur.Optimized.Compiler

open Circuit.Compiler (ExpressionMeaning localsEnvironment)

variable {F : Type} [Field F] [DecidableEq F]

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem lower_store_sound {program : Program F} {calls : Circuit.CallRelation F}
    {sourceCalls : Aiur.CallRelation F} {rom : WireROM F}
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    {function : String} {locals : Locals F} {scope : ScopeId} {operand : Expr F}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hOperand : ExprSound program rom calls sourceCalls guard function operand)
    (compiled : lower program function locals scope (.store operand) target before = .ok (output, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment (.store operand) →
        ExpressionMeaning program.enums rom sourceCalls environment (.store operand)
          (output.map (Circuit.ArithExpr.denote assignment))) := by
  rw [lower.eq_def] at compiled
  obtain ⟨value, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_sound ?_ finishRun
  obtain ⟨input, s₁, inputRun, destBind⟩ := bind_ok.mp valueRun
  obtain ⟨result, s₂, destRun, shapeBind⟩ := bind_ok.mp destBind
  have resultType := (destination_spec destRun).2.2
  rcases result with ⟨resultType', resultWords⟩
  dsimp only at resultType
  subst resultType'
  cases resultWords with
  | nil => simp at shapeBind
  | cons address words =>
      cases words with
      | cons => simp at shapeBind
      | nil =>
          dsimp only at shapeBind
          obtain ⟨⟨⟩, s₃, cellRun, finished⟩ := bind_ok.mp shapeBind
          obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
          obtain ⟨inputExtension, inputMeaning⟩ := hOperand inputRun
          have beforeCell := inputExtension.trans (destination_extends destRun)
          obtain ⟨cellExtension, cellMeaning⟩ := cell_sound cellRun
          refine ⟨beforeCell.trans cellExtension, fun assignment root valid => ?_⟩
          obtain ⟨s₂valid, cell⟩ := cellMeaning valid
          obtain ⟨previous, evaluated⟩ := inputMeaning assignment root (destination_valid destRun s₂valid)
          refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
          obtain ⟨value, valueDecode, valueEval⟩ := evaluated active environment decoded trusted (guard.sub guarded (by constructor))
          obtain ⟨type, _, layout, expansion, _⟩ := WireValue.decode_spec valueDecode
          have names := (Declarations.layout_parts expansion).1
          refine ⟨.ptr value.type (assignment address), ?_, .store valueEval ?_⟩
          · simpa only [WireValue.map_ptr, Scalar.Circuit.ArithExpr.denote, type, WireValue.map, WireValue.ptr, List.map_cons, List.map_nil] using
              WireValue.decode_ptr names (assignment address)
          · exact WireROM.mem_decode.mpr ⟨_, cell (beforeCell.active active), valueDecode⟩

theorem lower_load_sound {program : Program F} {calls : Circuit.CallRelation F}
    {sourceCalls : Aiur.CallRelation F} {rom : WireROM F} (romValid : rom.Valid)
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    (callProvenance : ∀ name args result, sourceCalls name args result →
      (∀ v ∈ args, (rom.decode program.enums).Provenance v) →
      (rom.decode program.enums).Provenance result)
    {function : String} {locals : Locals F} {scope : ScopeId} {operand : Expr F}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hOperand : ExprSound program rom calls sourceCalls guard function operand)
    (compiled : lower program function locals scope (.load operand) target before = .ok (output, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment (.load operand) →
        ExpressionMeaning program.enums rom sourceCalls environment (.load operand)
          (output.map (Circuit.ArithExpr.denote assignment))) := by
  rw [lower.eq_def] at compiled
  obtain ⟨value, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_sound ?_ finishRun
  obtain ⟨input, s₁, inputRun, shapeBind⟩ := bind_ok.mp valueRun
  rcases input with ⟨type, words⟩
  cases type with
  | field | tuple | enum => simp at shapeBind
  | ptr pointerType =>
      cases words with
      | nil => simp at shapeBind
      | cons address words =>
          cases words with
          | cons => simp at shapeBind
          | nil =>
              dsimp only at shapeBind
              obtain ⟨result, s₂, destRun, cellBind⟩ := bind_ok.mp shapeBind
              obtain ⟨⟨⟩, s₃, cellRun, finished⟩ := bind_ok.mp cellBind
              obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
              obtain ⟨inputExtension, inputMeaning⟩ := hOperand inputRun
              have beforeCell := inputExtension.trans (destination_extends destRun)
              obtain ⟨cellExtension, cellMeaning⟩ := cell_sound cellRun
              refine ⟨beforeCell.trans cellExtension, fun assignment root valid => ?_⟩
              obtain ⟨s₂valid, cell⟩ := cellMeaning valid
              obtain ⟨previous, evaluated⟩ := inputMeaning assignment root (destination_valid destRun s₂valid)
              refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
              obtain ⟨value, valueDecode, valueEval⟩ := evaluated active environment decoded trusted (guard.sub guarded (by constructor))
              have same := WireValue.ptr_decoded_eq valueDecode
              subst value
              have pointerTrusted := valueEval.provenance (WireROM.decode_valid romValid) callProvenance trusted
              obtain ⟨value, resultDecode, resultType, _⟩ :=
                WireROM.load_of_provenance romValid pointerTrusted (cell (beforeCell.active active))
                  (by simpa only [WireValue.map] using (destination_spec destRun).2.2)
              exact ⟨value, resultDecode, .load valueEval
                (WireROM.mem_decode.mpr ⟨_, cell (beforeCell.active active), resultDecode⟩) resultType⟩

theorem lower_hint_sound {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F} {rom : WireROM F}
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    {function : String} {locals : Locals F} {scope : ScopeId}
    {type : Ty} {key : Expr F} {channel : String}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hKey : ExprSound program rom calls sourceCalls guard function key)
    (compiled : lower program function locals scope (.hint type key channel) target before = .ok (output, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment (.hint type key channel) →
        ExpressionMeaning program.enums rom sourceCalls environment (.hint type key channel)
          (output.map (Circuit.ArithExpr.denote assignment))) := by
  rw [lower.eq_def] at compiled
  obtain ⟨value, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_sound ?_ finishRun
  obtain ⟨input, s₁, keyRun, rest⟩ := bind_ok.mp valueRun
  split at rest
  · simp [StateT.bind, bind, Except.bind] at rest
  · rename_i free
    have free : type.pointerFree program.enums = true := by simpa using free
    obtain ⟨⟨⟩, unchangedState, unchanged, destBind⟩ := bind_ok.mp rest
    obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
    subst unchangedState
    obtain ⟨result, s₂, destRun, validationBind⟩ := bind_ok.mp destBind
    obtain ⟨⟨⟩, s₃, validationRun, finished⟩ := bind_ok.mp validationBind
    obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
    obtain ⟨keyExtension, keyMeaning⟩ := hKey keyRun
    have destExtension := destination_extends destRun
    obtain ⟨validationExtension, validationMeaning⟩ := validateValue_sound checked tags validationRun
    have beforeValidation := keyExtension.trans destExtension
    refine ⟨beforeValidation.trans validationExtension, fun assignment root valid => ?_⟩
    obtain ⟨s₂valid, resultDecoded⟩ := validationMeaning rom calls assignment (beforeValidation.active root) valid
    obtain ⟨previous, keyEval⟩ := keyMeaning assignment root (destination_valid destRun s₂valid)
    refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
    obtain ⟨keyValue, _, keyEval⟩ := keyEval active environment decoded trusted
      (guard.sub guarded .hint)
    obtain ⟨value, resultDecode⟩ := resultDecoded (beforeValidation.active active)
    have spec := WireValue.decode_spec resultDecode
    have shape : value.type = type := spec.1.trans (destination_spec destRun).2.2
    have valueFree := Value.pointerFree_of_type (shape ▸ free) spec.2.1
    obtain ⟨constant, same⟩ := value.exists_constant valueFree
    subst value
    exact ⟨_, resultDecode, .hint keyEval (by
      simpa [Value.WellTyped, Value.hasType] using And.intro shape spec.2.1)⟩

theorem lower_call_sound {program : Program F} {calls : Circuit.CallRelation F}
    {sourceCalls : Aiur.CallRelation F} {rom : WireROM F} (romValid : rom.Valid)
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    (callSound : CallsSound program rom calls sourceCalls guard)
    (callProvenance : ∀ name args result, sourceCalls name args result →
      (∀ v ∈ args, (rom.decode program.enums).Provenance v) →
      (rom.decode program.enums).Provenance result)
    {function : String} {locals : Locals F} {scope : ScopeId}
    {name : String} {args : List (Expr F)}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hArgs : ∀ arg ∈ args, ExprSound program rom calls sourceCalls guard function arg)
    (compiled : lower program function locals scope (.call name args) target before = .ok (output, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment (.call name args) →
        ExpressionMeaning program.enums rom sourceCalls environment (.call name args)
          (output.map (Circuit.ArithExpr.denote assignment))) := by
  rw [lower.eq_def] at compiled
  obtain ⟨value, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_sound ?_ finishRun
  cases found : program.findSignature? name with
  | none => simp [found] at valueRun
  | some callee =>
      simp only [found] at valueRun
      obtain ⟨arguments, s₁, argsRun, guardBind⟩ := bind_ok.mp valueRun
      split at guardBind
      · simp [StateT.bind, bind, Except.bind] at guardBind
      · obtain ⟨⟨⟩, unchangedState, unchanged, destBind⟩ := bind_ok.mp guardBind
        obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
        subst unchangedState
        obtain ⟨result, s₂, destRun, callBind⟩ := bind_ok.mp destBind
        obtain ⟨⟨⟩, s₃, callRun, finished⟩ := bind_ok.mp callBind
        obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
        obtain ⟨argsExtension, argsMeaning⟩ := lowerArgs_sound_of hArgs argsRun
        have beforeCall := argsExtension.trans (destination_extends destRun)
        obtain ⟨callExtension, callMeaning⟩ := call_sound callRun
        refine ⟨beforeCall.trans callExtension, fun assignment root valid => ?_⟩
        obtain ⟨s₂valid, callValid⟩ := callMeaning valid
        obtain ⟨previous, argsEval⟩ := argsMeaning assignment root (destination_valid destRun s₂valid)
        refine ⟨previous, fun active environment decoded trusted guarded => ?_⟩
        obtain ⟨values, argsDecode, argsEval⟩ := argsEval active environment decoded trusted
          (fun arg member => guard.sub guarded (.callArg member))
        obtain ⟨value, resultDecode, calleeEval⟩ :=
          callSound name _ _ (callValid (beforeCall.active active))
          (by
            intro sig hsig
            obtain rfl := Option.some.inj (found.symm.trans hsig)
            simpa only [Call.message, WireValue.type_map] using (destination_spec destRun).2.2)
          values argsDecode
          (argsEval.provenance (WireROM.decode_valid romValid) callProvenance trusted)
          (guard.call guarded argsEval)
        exact ⟨value, by simpa only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote, Call.message] using resultDecode, .call argsEval calleeEval⟩

end Aiur.Optimized.Compiler
