import Aiur.Optimized.ExpressionWitness.Args
import Aiur.Optimized.ParameterWitness

namespace Aiur.Optimized.Compiler

variable {F : Type} [Field F] [DecidableEq F]
open Circuit.Compiler (Bounded LocalsBounded CallsComplete localsEnvironment)

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem lower_store_complete {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {scope : ScopeId} {operand : Expr F}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hOperand : ExprComplete program sourceCalls calls function operand)
    (compiled : lower program function locals scope (.store operand) target before = .ok (output, after))
    {rom : WireROM F} {initial : Witness → F}
    (stateLayout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (localsBound : LocalsBounded before.roles.size locals)
    (targetBound : TargetBound (F := F) before.roles.size target)
    (active : (before.activation scope).denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F} (targetDecode : TargetDecodes program.enums target initial value)
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.store operand) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.roles.size output ∧
      (output.map (Circuit.ArithExpr.denote assignment)).decode program.enums = some value := by
  have allStructure := (lower_scoped compiled scopeLayout scopeValid).1
  rw [lower.eq_def] at compiled
  obtain ⟨wire, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_complete checked scopeLayout scopeValid targetBound targetDecode allStructure ?_ finishRun
  cases evaluated with
  | @store _ _ stored address operandEval cell =>
      obtain ⟨input, s₁, inputRun, destBind⟩ := bind_ok.mp valueRun
      obtain ⟨result, s₂, destRun, shapeBind⟩ := bind_ok.mp destBind
      have resultType := (destination_spec destRun).2.2
      rcases result with ⟨resultType', resultWords⟩
      dsimp only at resultType
      subst resultType'
      cases resultWords with
      | nil => simp at shapeBind
      | cons addressVar words => cases words with
        | cons => simp at shapeBind
        | nil =>
            dsimp only at shapeBind
            obtain ⟨⟨⟩, s₃, cellRun, finished⟩ := bind_ok.mp shapeBind
            obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
            obtain ⟨a, inputExt, inputBound, inputDecode⟩ := hOperand inputRun
              stateLayout scopeLayout valid scopeValid localsBound (by simp [TargetBound]) active decoded
              (by simp [TargetDecodes]) operandEval
            obtain ⟨inputStructure, inputScoped⟩ := lower_scoped inputRun scopeLayout scopeValid
            obtain ⟨b, destExt, resultBound, resultDecode⟩ := destination_decoded_complete checked tags destRun
              inputExt.layout inputExt.validAssignment (.ptr stored.type address)
              (by simp only [Value.type]; exact congrArg Ty.ptr (WireValue.decode_spec inputDecode).1)
              (by simp) (targetBound.mono inputExt.increase)
              (Extension.targetDecode inputExt targetBound targetDecode)
            have destScoped := destination_scoped destRun inputScoped
            have initialExt := inputExt.trans destExt
            have resultDecodeB : ((WireValue.mk (.ptr input.type) [addressVar]).map Polynomial.var |>.map
                (Circuit.ArithExpr.denote b)).decode program.enums = some (.ptr stored.type address) := by
              simpa only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using resultDecode
            have addressEq : b addressVar = address :=
              (Value.ptr.inj (WireValue.ptr_decoded_eq resultDecode)).2.symm
            have ab : (Polynomial.var addressVar : Polynomial F).inBounds s₂.roles.size = true :=
              resultBound _ (by simp)
            have inputDecodeB := destExt.decoded_value inputBound inputDecode
            have cellExt := cell_complete cellRun destExt.layout destExt.validAssignment
              (destScoped.activation_bound scope) ab
              (inputBound.mono destExt.increase) (by
                intro _
                obtain ⟨wireValue, rawCell, storedDecode⟩ := WireROM.mem_decode.mp cell
                have same := WireValue.decode_injective checked inputDecodeB storedDecode
                change (b addressVar, input.map (Circuit.ArithExpr.denote b)) ∈ rom.entries
                rw [addressEq, same]
                exact rawCell)
            exact ⟨b, initialExt.trans cellExt, resultBound.mono cellExt.increase, resultDecodeB⟩

theorem lower_load_complete {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {scope : ScopeId} {operand : Expr F}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hOperand : ExprComplete program sourceCalls calls function operand)
    (compiled : lower program function locals scope (.load operand) target before = .ok (output, after))
    {rom : WireROM F} {initial : Witness → F}
    (stateLayout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (localsBound : LocalsBounded before.roles.size locals)
    (targetBound : TargetBound (F := F) before.roles.size target)
    (active : (before.activation scope).denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F} (targetDecode : TargetDecodes program.enums target initial value)
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.load operand) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.roles.size output ∧
      (output.map (Circuit.ArithExpr.denote assignment)).decode program.enums = some value := by
  have allStructure := (lower_scoped compiled scopeLayout scopeValid).1
  rw [lower.eq_def] at compiled
  obtain ⟨wire, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_complete checked scopeLayout scopeValid targetBound targetDecode allStructure ?_ finishRun
  cases evaluated with
  | load pointerEval cell sourceType =>
      obtain ⟨input, s₁, inputRun, shapeBind⟩ := bind_ok.mp valueRun
      rcases input with ⟨type, words⟩
      cases type with
      | field | tuple | enum => simp at shapeBind
      | ptr pointerType =>
          cases words with
          | nil => simp at shapeBind
          | cons address words => cases words with
            | cons => simp at shapeBind
            | nil =>
                dsimp only at shapeBind
                obtain ⟨result, s₂, destRun, cellBind⟩ := bind_ok.mp shapeBind
                obtain ⟨⟨⟩, s₃, cellRun, finished⟩ := bind_ok.mp cellBind
                obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
                obtain ⟨a, inputExt, inputBound, pointerDecode⟩ := hOperand inputRun
                  stateLayout scopeLayout valid scopeValid localsBound (by simp [TargetBound]) active decoded
                  (by simp [TargetDecodes]) pointerEval
                obtain ⟨inputStructure, inputScoped⟩ := lower_scoped inputRun scopeLayout scopeValid
                have pointerEq := WireValue.ptr_decoded_eq pointerDecode
                rcases Value.ptr.inj pointerEq with ⟨rfl, addressEq⟩
                rw [addressEq] at cell
                obtain ⟨wireValue, rawCell, valueDecode⟩ := WireROM.mem_decode.mp cell
                obtain ⟨b, destExt, resultBound, resultDecode⟩ := destination_decoded_complete checked tags destRun
                  inputExt.layout inputExt.validAssignment value sourceType (WireValue.decode_spec valueDecode).2.1
                  (targetBound.mono inputExt.increase) (Extension.targetDecode inputExt targetBound targetDecode)
                have resultDecodeB : ((result.map Polynomial.var).map (Circuit.ArithExpr.denote b)).decode
                    program.enums = some value := by simpa only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using resultDecode
                have destScoped := destination_scoped destRun inputScoped
                have initialExt := inputExt.trans destExt
                have ab := inputBound address (by simp)
                have cellExt := cell_complete cellRun destExt.layout destExt.validAssignment
                  (destScoped.activation_bound scope) (destExt.bound ab) resultBound (by
                    intro _
                    have same := WireValue.decode_injective checked resultDecodeB valueDecode
                    change (address.denote b, (result.map Polynomial.var).map (Circuit.ArithExpr.denote b)) ∈ rom.entries
                    rw [same, destExt.polynomial ab]
                    exact rawCell)
                exact ⟨b, initialExt.trans cellExt, resultBound.mono cellExt.increase, resultDecodeB⟩

theorem lower_hint_complete {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {scope : ScopeId}
    {type : Ty} {key : Expr F} {channel : String}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hKey : ExprComplete program sourceCalls calls function key)
    (compiled : lower program function locals scope (.hint type key channel) target before = .ok (output, after))
    {rom : WireROM F} {initial : Witness → F}
    (stateLayout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (localsBound : LocalsBounded before.roles.size locals)
    (targetBound : TargetBound (F := F) before.roles.size target)
    (active : (before.activation scope).denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F} (targetDecode : TargetDecodes program.enums target initial value)
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.hint type key channel) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.roles.size output ∧
      (output.map (Circuit.ArithExpr.denote assignment)).decode program.enums = some value := by
  have allStructure := (lower_scoped compiled scopeLayout scopeValid).1
  rw [lower.eq_def] at compiled
  obtain ⟨wire, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_complete checked scopeLayout scopeValid targetBound targetDecode allStructure ?_ finishRun
  cases evaluated with
  | hint keyEval valueTyped =>
      rename_i constant
      obtain ⟨input, s₁, keyRun, rest⟩ := bind_ok.mp valueRun
      split at rest
      · simp [StateT.bind, bind, Except.bind] at rest
      · obtain ⟨⟨⟩, unchangedState, unchanged, destBind⟩ := bind_ok.mp rest
        obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
        subst unchangedState
        obtain ⟨result, s₂, destRun, validationBind⟩ := bind_ok.mp destBind
        obtain ⟨⟨⟩, s₃, validationRun, finished⟩ := bind_ok.mp validationBind
        obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
        obtain ⟨a, keyExt, _, _⟩ := hKey keyRun
          stateLayout scopeLayout valid scopeValid localsBound (by simp [TargetBound]) active decoded
          (by simp [TargetDecodes]) keyEval
        obtain ⟨keyStructure, keyScoped⟩ := lower_scoped keyRun scopeLayout scopeValid
        have valueTyped : constant.type = type ∧ constant.wellFormed program.enums = true := by
          simpa [Value.WellTyped, Value.hasType] using valueTyped
        obtain ⟨b, destExt, resultBound, resultDecode⟩ := destination_decoded_complete checked tags destRun
          keyExt.layout keyExt.validAssignment constant.toValue (by simpa using valueTyped.1)
          (by simpa using valueTyped.2) (targetBound.mono keyExt.increase)
          (Extension.targetDecode keyExt targetBound targetDecode)
        have destScoped := destination_scoped destRun keyScoped
        have beforeValidation := keyStructure.trans (destination_extends destRun)
        have initialExt := keyExt.trans destExt
        have resultDecodeB : ((result.map Polynomial.var).map (Circuit.ArithExpr.denote b)).decode
            program.enums = some constant.toValue := by simpa only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using resultDecode
        obtain ⟨c, validationExt⟩ := validateValue_complete tags validationRun destExt.layout destScoped
          destExt.validAssignment (beforeValidation.scopeValid scopeValid) resultBound
          (Or.inr ⟨(Extension.activation initialExt beforeValidation scopeLayout scopeValid).trans active,
            constant.toValue, resultDecodeB⟩)
        exact ⟨c, initialExt.trans validationExt, resultBound.mono validationExt.increase,
          validationExt.decoded_value resultBound resultDecodeB⟩

theorem lower_call_complete {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    (typed : CallsTyped program sourceCalls) (callComplete : CallsComplete program.enums sourceCalls calls)
    {function : String} {locals : Locals F} {scope : ScopeId}
    {name : String} {args : List (Expr F)}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hArgs : ∀ arg ∈ args, ExprComplete program sourceCalls calls function arg)
    (compiled : lower program function locals scope (.call name args) target before = .ok (output, after))
    {rom : WireROM F} {initial : Witness → F}
    (stateLayout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (localsBound : LocalsBounded before.roles.size locals)
    (targetBound : TargetBound (F := F) before.roles.size target)
    (active : (before.activation scope).denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F} (targetDecode : TargetDecodes program.enums target initial value)
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.call name args) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.roles.size output ∧
      (output.map (Circuit.ArithExpr.denote assignment)).decode program.enums = some value := by
  have allStructure := (lower_scoped compiled scopeLayout scopeValid).1
  rw [lower.eq_def] at compiled
  obtain ⟨wire, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_complete checked scopeLayout scopeValid targetBound targetDecode allStructure ?_ finishRun
  cases evaluated with
  | call argsEval calleeEval =>
      cases found : program.findSignature? name with
      | none => simp [found] at valueRun
      | some callee =>
          simp only [found] at valueRun
          obtain ⟨arguments, s₁, argsRun, rest⟩ := bind_ok.mp valueRun
          split at rest
          · simp [StateT.bind, bind, Except.bind] at rest
          · obtain ⟨⟨⟩, unchangedState, unchanged, destBind⟩ := bind_ok.mp rest
            obtain ⟨_, stateEq⟩ := pure_ok.mp unchanged
            subst unchangedState
            obtain ⟨result, s₂, destRun, callBind⟩ := bind_ok.mp destBind
            obtain ⟨⟨⟩, s₅, callRun, finished⟩ := bind_ok.mp callBind
            obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
            obtain ⟨a, argsExt, argsBound, argsDecode⟩ := lowerArgs_complete_of hArgs argsRun
              stateLayout scopeLayout valid scopeValid localsBound active decoded argsEval
            obtain ⟨argsStructure, argsScoped⟩ := lowerArgs_scoped argsRun scopeLayout scopeValid
            have resultType := typed _ _ _ calleeEval callee found
            obtain ⟨b, destExt, resultBound, resultDecode⟩ := destination_decoded_complete checked tags destRun
              argsExt.layout argsExt.validAssignment value resultType.1 resultType.2
              (targetBound.mono argsExt.increase) (Extension.targetDecode argsExt targetBound targetDecode)
            have resultDecodeB : ((result.map Polynomial.var).map (Circuit.ArithExpr.denote b)).decode program.enums =
                some value := by simpa only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using resultDecode
            have destScoped := destination_scoped destRun argsScoped
            have initialExt := argsExt.trans destExt
            have callExt := call_complete callRun destExt.layout destExt.validAssignment
              (destScoped.activation_bound scope)
              (fun arg member => (argsBound arg member).mono destExt.increase)
              resultBound (by
                intro _
                exact callComplete name _ value calleeEval _ _
                  (destExt.decoded_values argsBound argsDecode) resultDecode)
            exact ⟨b, initialExt.trans callExt, resultBound.mono callExt.increase, resultDecodeB⟩

end Aiur.Optimized.Compiler
