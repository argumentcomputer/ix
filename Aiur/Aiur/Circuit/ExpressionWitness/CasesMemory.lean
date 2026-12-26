import Aiur.Circuit.ExpressionWitness.Context

namespace Aiur.Circuit.Compiler

variable {F : Type} {rom : WireROM F}

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem lowerExpr_store_complete [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F} {operand : Expr F}
    {output : Symbolic F} {before after : BuildState F}
    (hOperand : ExprComplete program rom sourceCalls calls function operand)
    (compiled : lowerExpr program function locals enable (.store operand) before = .ok (output, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) (enableBound : enable.inBounds before.nextVar = true)
    (active : enable.denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F}
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.store operand) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output ∧
      (output.map (ArithExpr.denote assignment)).decode program.enums = some value := by
  cases evaluated with
  | @store _ _ stored address operandEval cell =>
      simp only [lowerExpr] at compiled
      obtain ⟨input, s₁, inputRun, rest⟩ := bind_ok.mp compiled
      obtain ⟨id, s₂, addressRun, rest⟩ := bind_ok.mp rest
      obtain ⟨⟨⟩, s₃, booleanRun, rest⟩ := bind_ok.mp rest
      obtain ⟨⟨⟩, s₄, validationRun, rest⟩ := bind_ok.mp rest
      obtain ⟨⟨⟩, s₅, cellRun, finished⟩ := bind_ok.mp rest
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      obtain ⟨a, e₁, inputBound, inputDecode⟩ := hOperand inputRun
        layout valid localsBound enableBound active decoded operandEval
      obtain ⟨b, e₂, addressBound, addressEq⟩ := fresh_complete addressRun e₁.layout e₁.valid address
      have chainExt := e₁.trans e₂
      have e₃ := boolean_complete booleanRun e₂.layout e₂.valid (chainExt.bound enableBound)
        (Or.inr ((chainExt.polynomial enableBound).trans active))
      have ab : (ArithExpr.var id : ArithExpr F).inBounds s₂.nextVar = true := by
        simpa [Scalar.Circuit.ArithExpr.inBounds] using addressBound
      have throughBoolean := chainExt.trans e₃
      obtain ⟨c, e₄⟩ := validateValue_complete tags validationRun e₃.layout e₃.valid
        (throughBoolean.bound enableBound) (inputBound.mono (e₂.trans e₃).increase)
        (Or.inr ⟨stored, (e₂.trans e₃).decoded_value inputBound inputDecode⟩)
      have throughValidation := throughBoolean.trans e₄
      have addressEqC : c id = address := ((e₃.trans e₄).polynomial ab).trans addressEq
      have inputDecodeC := ((e₂.trans e₃).trans e₄).decoded_value inputBound inputDecode
      have e₅ := requireCell_complete cellRun e₄.layout e₄.valid
        (throughValidation.bound enableBound) ((e₃.trans e₄).bound ab)
        (inputBound.mono ((e₂.trans e₃).trans e₄).increase) (by
          intro _
          obtain ⟨wire, rawCell, storedDecode⟩ := WireROM.mem_decode.mp cell
          have same := WireValue.decode_injective checked inputDecodeC storedDecode
          change (c id, input.map (ArithExpr.denote c)) ∈ rom.entries
          rw [addressEqC, same]
          exact rawCell)
      refine ⟨c, throughValidation.trans e₅, by
        simpa only [bounded_ptr] using ((e₃.trans e₄).trans e₅).bound ab, ?_⟩
      obtain ⟨shape, _, typeLayout, expanded, _⟩ := WireValue.decode_spec inputDecode
      have names := (Declarations.layout_parts expanded).1
      simpa only [WireValue.map_ptr, Scalar.Circuit.ArithExpr.denote, addressEqC, shape, WireValue.map, WireValue.ptr, List.map_cons, List.map_nil] using
        WireValue.decode_ptr names address

theorem lowerExpr_load_complete [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F} {operand : Expr F}
    {output : Symbolic F} {before after : BuildState F}
    (hOperand : ExprComplete program rom sourceCalls calls function operand)
    (compiled : lowerExpr program function locals enable (.load operand) before = .ok (output, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) (enableBound : enable.inBounds before.nextVar = true)
    (active : enable.denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F}
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.load operand) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output ∧
      (output.map (ArithExpr.denote assignment)).decode program.enums = some value := by
  cases evaluated with
  | load pointerEval cell sourceType =>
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
                obtain ⟨a, e₁, inputBound, pointerDecode⟩ := hOperand inputRun
                  layout valid localsBound enableBound active decoded pointerEval
                have pointerEq := WireValue.ptr_decoded_eq pointerDecode
                rcases Value.ptr.inj pointerEq with ⟨rfl, addressEq⟩
                rw [addressEq] at cell
                obtain ⟨wire, rawCell, valueDecode⟩ := WireROM.mem_decode.mp cell
                obtain ⟨b, e₂, resultBound, assigned⟩ := freshValue_complete resultRun e₁.layout e₁.valid wire
                  ((WireValue.decode_spec valueDecode).1.symm.trans sourceType) (WireValue.decode_sized checked valueDecode)
                have resultDecodeB : ((result.map ArithExpr.var).map (ArithExpr.denote b)).decode program.enums = some value := by
                  simp only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote]
                  change (result.map b).decode program.enums = some value
                  rw [assigned]; exact valueDecode
                have chainExt := e₁.trans e₂
                have e₃ := boolean_complete booleanRun e₂.layout e₂.valid (chainExt.bound enableBound)
                  (Or.inr ((chainExt.polynomial enableBound).trans active))
                have throughBoolean := chainExt.trans e₃
                obtain ⟨c, e₄⟩ := validateValue_complete tags validationRun e₃.layout e₃.valid
                  (throughBoolean.bound enableBound) (resultBound.mono e₃.increase) (Or.inr ⟨value, resultDecodeB⟩)
                have throughValidation := throughBoolean.trans e₄
                have ab := inputBound address (by simp)
                have outputEq : result.map c = wire := ((e₃.trans e₄).variables resultBound).trans assigned
                have e₅ := requireCell_complete cellRun e₄.layout e₄.valid
                  (throughValidation.bound enableBound) (((e₂.trans e₃).trans e₄).bound ab)
                  (resultBound.mono (e₃.trans e₄).increase) (by
                    intro _
                    simp only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote]
                    change (address.denote c, result.map c) ∈ rom.entries
                    rw [outputEq, ((e₂.trans e₃).trans e₄).polynomial ab]
                    exact rawCell)
                exact ⟨c, throughValidation.trans e₅, resultBound.mono ((e₃.trans e₄).trans e₅).increase,
                  by simp only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote]; change (result.map c).decode program.enums = some value
                     rw [outputEq]; exact valueDecode⟩

theorem lowerExpr_hint_complete [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {type : Ty} {key : Expr F} {channel : String}
    {output : Symbolic F} {before after : BuildState F}
    (hKey : ExprComplete program rom sourceCalls calls function key)
    (compiled : lowerExpr program function locals enable (.hint type key channel) before = .ok (output, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) (enableBound : enable.inBounds before.nextVar = true)
    (active : enable.denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F}
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.hint type key channel) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output ∧
      (output.map (ArithExpr.denote assignment)).decode program.enums = some value := by
  cases evaluated with
  | hint keyEval valueTyped =>
      rename_i constant
      simp only [lowerExpr] at compiled
      obtain ⟨input, s₁, keyRun, rest⟩ := bind_ok.mp compiled
      split at rest
      · simp [StateT.bind, bind, Except.bind] at rest
      · obtain ⟨⟨⟩, middle, unchanged, rest⟩ := bind_ok.mp rest
        obtain ⟨_, rfl⟩ := pure_ok.mp unchanged
        obtain ⟨result, s₂, freshRun, rest⟩ := bind_ok.mp rest
        obtain ⟨⟨⟩, s₃, validationRun, finished⟩ := bind_ok.mp rest
        obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
        obtain ⟨a, e₁, _, _⟩ := hKey keyRun
          layout valid localsBound enableBound active decoded keyEval
        have valueTyped : constant.type = type ∧ constant.wellFormed program.enums = true := by
          simpa [Value.WellTyped, Value.hasType] using valueTyped
        obtain ⟨b, e₂, resultBound, resultDecode⟩ := freshValue_decoded_complete checked tags freshRun
          e₁.layout e₁.valid constant.toValue (by simpa using valueTyped.1)
          (by simpa using valueTyped.2)
        have ext := e₁.trans e₂
        have decodedResult : ((result.map ArithExpr.var).map (ArithExpr.denote b)).decode program.enums =
            some constant.toValue := by simpa only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using resultDecode
        obtain ⟨c, e₃⟩ := validateValue_complete tags validationRun e₂.layout e₂.valid
          (ext.bound enableBound) resultBound (Or.inr ⟨constant.toValue, decodedResult⟩)
        exact ⟨c, ext.trans e₃, resultBound.mono e₃.increase, e₃.decoded_value resultBound decodedResult⟩

theorem lowerExpr_call_complete [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    (typed : CallsTyped program sourceCalls) (callComplete : CallsComplete program.enums sourceCalls calls)
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {name : String} {args : List (Expr F)}
    {output : Symbolic F} {before after : BuildState F}
    (hArgs : ∀ arg ∈ args, ExprComplete program rom sourceCalls calls function arg)
    (compiled : lowerExpr program function locals enable (.call name args) before = .ok (output, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) (enableBound : enable.inBounds before.nextVar = true)
    (active : enable.denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F}
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.call name args) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output ∧
      (output.map (ArithExpr.denote assignment)).decode program.enums = some value := by
  cases evaluated with
  | call argsEval calleeEval =>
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
            obtain ⟨a, e₁, argsBound, argsDecode⟩ := lowerArgs_complete_of hArgs argsRun
              layout valid localsBound enableBound active decoded argsEval
            have resultType := typed _ _ _ calleeEval callee found
            obtain ⟨b, e₂, resultBound, resultDecode⟩ := freshValue_decoded_complete checked tags resultRun
              e₁.layout e₁.valid value resultType.1 resultType.2
            have resultDecodeB : ((result.map ArithExpr.var).map (ArithExpr.denote b)).decode program.enums = some value := by
              simpa only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using resultDecode
            have chainExt := e₁.trans e₂
            have e₃ := boolean_complete booleanRun e₂.layout e₂.valid (chainExt.bound enableBound)
              (Or.inr ((chainExt.polynomial enableBound).trans active))
            have throughBoolean := chainExt.trans e₃
            obtain ⟨c, e₄⟩ := validateValues_complete tags argsValidation e₃.layout e₃.valid
              (throughBoolean.bound enableBound) (fun w h => (argsBound w h).mono (e₂.trans e₃).increase)
              (Or.inr (fun wire member => ((e₂.trans e₃).decoded_values argsBound argsDecode).each
                (wire.map (ArithExpr.denote b)) (List.mem_map.mpr ⟨wire, member, rfl⟩)))
            have throughArgs := throughBoolean.trans e₄
            obtain ⟨d, e₅⟩ := validateValue_complete tags resultValidation e₄.layout e₄.valid
              (throughArgs.bound enableBound) (resultBound.mono (e₃.trans e₄).increase)
              (Or.inr ⟨value, (e₃.trans e₄).decoded_value resultBound resultDecodeB⟩)
            have throughResult := throughArgs.trans e₅
            have resultDecodeD := ((e₃.trans e₄).trans e₅).decoded_value resultBound resultDecodeB
            have e₆ := send_complete e₅.layout e₅.valid ⟨name, arguments, result, enable⟩
              (send_bounded (fun w h => (argsBound w h).mono (((e₂.trans e₃).trans e₄).trans e₅).increase)
                (resultBound.mono ((e₃.trans e₄).trans e₅).increase) (throughResult.bound enableBound)) (by
                  intro _
                  exact callComplete name _ value calleeEval _ _
                    ((((e₂.trans e₃).trans e₄).trans e₅).decoded_values argsBound argsDecode)
                    (by simpa only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using resultDecodeD))
            exact ⟨d, throughResult.trans e₆, resultBound.mono (((e₃.trans e₄).trans e₅).trans e₆).increase,
              resultDecodeD⟩

end Aiur.Circuit.Compiler
