import Aiur.Circuit.InactiveWitness.Context

namespace Aiur.Circuit.Compiler

variable {F : Type} {rom : WireROM F}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem lowerExpr_store_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {enable : ArithExpr F} {operand : Expr F} {output : Symbolic F} {before after : BuildState F}
    (hOperand : ExprInactive program rom function operand)
    (compiled : lowerExpr program function locals enable (.store operand) before = .ok (output, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (enableBound : enable.inBounds before.nextVar = true) (inactive : enable.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output := by
  simp only [lowerExpr] at compiled
  obtain ⟨input, s₁, operandRun, rest⟩ := bind_ok.mp compiled
  obtain ⟨id, s₂, addressRun, rest⟩ := bind_ok.mp rest
  obtain ⟨⟨⟩, s₃, booleanRun, rest⟩ := bind_ok.mp rest
  obtain ⟨⟨⟩, s₄, validationRun, rest⟩ := bind_ok.mp rest
  obtain ⟨⟨⟩, s₅, cellRun, finished⟩ := bind_ok.mp rest
  obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
  obtain ⟨a, e₁, inputBound⟩ := hOperand operandRun layout valid localsBound enableBound inactive
  obtain ⟨b, e₂, addressBound, _⟩ := fresh_complete addressRun e₁.layout e₁.valid 0
  have chainExt := e₁.trans e₂
  have e₃ := boolean_complete booleanRun e₂.layout e₂.valid (chainExt.bound enableBound)
    (Or.inl ((chainExt.polynomial enableBound).trans inactive))
  have ab : (ArithExpr.var id : ArithExpr F).inBounds s₂.nextVar = true := by
    simpa [Scalar.Circuit.ArithExpr.inBounds] using addressBound
  have throughBoolean := chainExt.trans e₃
  obtain ⟨c, e₄⟩ := validateValue_inactive validationRun e₃.layout e₃.valid
    (throughBoolean.bound enableBound) (inputBound.mono (e₂.trans e₃).increase)
    ((throughBoolean.polynomial enableBound).trans inactive)
  have throughValidation := throughBoolean.trans e₄
  have e₅ := requireCell_complete cellRun e₄.layout e₄.valid
    (throughValidation.bound enableBound) ((e₃.trans e₄).bound ab)
    (inputBound.mono ((e₂.trans e₃).trans e₄).increase) (by
      intro active
      have zero := (throughValidation.polynomial enableBound).trans inactive
      exact (zero_ne_one (zero.symm.trans active)).elim)
  exact ⟨c, throughValidation.trans e₅, by
    simpa only [bounded_ptr] using ((e₃.trans e₄).trans e₅).bound ab⟩

theorem lowerExpr_load_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {enable : ArithExpr F} {operand : Expr F} {output : Symbolic F} {before after : BuildState F}
    (hOperand : ExprInactive program rom function operand)
    (compiled : lowerExpr program function locals enable (.load operand) before = .ok (output, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (enableBound : enable.inBounds before.nextVar = true) (inactive : enable.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output := by
  simp only [lowerExpr] at compiled
  obtain ⟨input, s₁, operandRun, rest⟩ := bind_ok.mp compiled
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
            obtain ⟨a, e₁, inputBound⟩ := hOperand operandRun layout valid localsBound enableBound inactive
            obtain ⟨b, e₂, resultBound⟩ := freshValue_zero_complete resultRun e₁.layout e₁.valid
            have chainExt := e₁.trans e₂
            have e₃ := boolean_complete booleanRun e₂.layout e₂.valid (chainExt.bound enableBound)
              (Or.inl ((chainExt.polynomial enableBound).trans inactive))
            have throughBoolean := chainExt.trans e₃
            obtain ⟨c, e₄⟩ := validateValue_inactive validationRun e₃.layout e₃.valid
              (throughBoolean.bound enableBound) (resultBound.mono e₃.increase)
              ((throughBoolean.polynomial enableBound).trans inactive)
            have throughValidation := throughBoolean.trans e₄
            have e₅ := requireCell_complete cellRun e₄.layout e₄.valid
              (throughValidation.bound enableBound) (((e₂.trans e₃).trans e₄).bound (inputBound address (by simp)))
              (resultBound.mono (e₃.trans e₄).increase) (by
                intro active
                have zero := (throughValidation.polynomial enableBound).trans inactive
                exact (zero_ne_one (zero.symm.trans active)).elim)
            exact ⟨c, throughValidation.trans e₅, resultBound.mono ((e₃.trans e₄).trans e₅).increase⟩

theorem lowerExpr_hint_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {enable : ArithExpr F} {type : Ty} {key : Expr F} {channel : String}
    {output : Symbolic F} {before after : BuildState F}
    (hKey : ExprInactive program rom function key)
    (compiled : lowerExpr program function locals enable (.hint type key channel) before = .ok (output, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (enableBound : enable.inBounds before.nextVar = true) (inactive : enable.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output := by
  simp only [lowerExpr] at compiled
  obtain ⟨input, s₁, keyRun, rest⟩ := bind_ok.mp compiled
  split at rest
  · simp [StateT.bind, bind, Except.bind] at rest
  · obtain ⟨⟨⟩, middle, unchanged, rest⟩ := bind_ok.mp rest
    obtain ⟨_, rfl⟩ := pure_ok.mp unchanged
    obtain ⟨result, s₂, freshRun, rest⟩ := bind_ok.mp rest
    obtain ⟨⟨⟩, s₃, validationRun, finished⟩ := bind_ok.mp rest
    obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
    obtain ⟨a, e₁, _⟩ := hKey keyRun layout valid localsBound enableBound inactive
    obtain ⟨b, e₂, resultBound⟩ := freshValue_zero_complete freshRun e₁.layout e₁.valid
    have ext := e₁.trans e₂
    obtain ⟨c, e₃⟩ := validateValue_inactive validationRun e₂.layout e₂.valid
      (ext.bound enableBound) resultBound ((ext.polynomial enableBound).trans inactive)
    exact ⟨c, ext.trans e₃, resultBound.mono e₃.increase⟩

theorem lowerExpr_neg_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {enable : ArithExpr F} {value : Expr F} {output : Symbolic F} {before after : BuildState F}
    (hValue : ExprInactive program rom function value)
    (compiled : lowerExpr program function locals enable (.neg value) before = .ok (output, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (enableBound : enable.inBounds before.nextVar = true) (inactive : enable.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output := by
  simp only [lowerExpr] at compiled
  obtain ⟨input, s₁, valueRun, rest⟩ := bind_ok.mp compiled
  obtain ⟨polynomial, s₂, fieldRun, finished⟩ := bind_ok.mp rest
  obtain ⟨rfl, rfl⟩ := asField_ok fieldRun
  obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
  obtain ⟨a, extension, bounded⟩ := hValue valueRun layout valid localsBound enableBound inactive
  exact ⟨a, extension, by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using bounded⟩

theorem lowerExpr_assertEq_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {enable : ArithExpr F} {message : Assertion} {left right : Expr F}
    {output : Symbolic F} {before after : BuildState F}
    (hLeft : ExprInactive program rom function left)
    (hRight : ExprInactive program rom function right)
    (compiled : lowerExpr program function locals enable (.assertEq message left right) before = .ok (output, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (enableBound : enable.inBounds before.nextVar = true) (inactive : enable.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output := by
  simp only [lowerExpr] at compiled
  obtain ⟨leftWire, s₁, leftRun, rest⟩ := bind_ok.mp compiled
  obtain ⟨rightWire, s₂, rightRun, rest⟩ := bind_ok.mp rest
  split at rest
  · simp [StateT.bind, bind, Except.bind] at rest
  · obtain ⟨⟨⟩, middle, unchanged, rest⟩ := bind_ok.mp rest
    obtain ⟨_, rfl⟩ := pure_ok.mp unchanged
    obtain ⟨⟨⟩, last, equated, finished⟩ := bind_ok.mp rest
    obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
    obtain ⟨a, e₁, leftBound⟩ := hLeft leftRun layout valid localsBound enableBound inactive
    obtain ⟨b, e₂, rightBound⟩ := hRight rightRun e₁.layout e₁.valid
      (localsBound.mono e₁.increase) (e₁.bound enableBound) ((e₁.polynomial enableBound).trans inactive)
    have chainExt := e₁.trans e₂
    have e₃ := constrainValue_complete equated e₂.layout e₂.valid (chainExt.bound enableBound)
      (leftBound.mono e₂.increase) rightBound (Or.inl ((chainExt.polynomial enableBound).trans inactive))
    exact ⟨b, chainExt.trans e₃, bounded_tuple.mpr (by simp)⟩

theorem lowerExpr_ptrEq_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {enable : ArithExpr F} {left right : Expr F} {output : Symbolic F} {before after : BuildState F}
    (hLeft : ExprInactive program rom function left)
    (hRight : ExprInactive program rom function right)
    (compiled : lowerExpr program function locals enable (.ptrEq left right) before = .ok (output, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (enableBound : enable.inBounds before.nextVar = true) (inactive : enable.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output := by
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
                      · obtain ⟨⟨⟩, s₃, unchanged, rest⟩ := bind_ok.mp rest
                        obtain ⟨_, rfl⟩ := pure_ok.mp unchanged
                        obtain ⟨test, s₄, indRun, finished⟩ := bind_ok.mp rest
                        obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
                        obtain ⟨a, e₁, leftBound⟩ :=
                          hLeft leftRun layout valid localsBound enableBound inactive
                        obtain ⟨b, e₂, rightBound⟩ :=
                          hRight rightRun e₁.layout e₁.valid
                            (localsBound.mono e₁.increase) (e₁.bound enableBound)
                            ((e₁.polynomial enableBound).trans inactive)
                        have lb : a₁.inBounds s₂.nextVar = true :=
                          e₂.bound (leftBound a₁ (by simp))
                        have rb : a₂.inBounds s₂.nextVar = true := rightBound a₂ (by simp)
                        have diffBound : (ArithExpr.sub a₁ a₂).inBounds s₂.nextVar = true := by
                          simp [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, lb, rb]
                        obtain ⟨c, e₃, testBound⟩ :=
                          equalIndicator_complete indRun e₂.layout e₂.valid diffBound
                        exact ⟨c, (e₁.trans e₂).trans e₃, bounded_field.mpr testBound⟩

theorem lowerExpr_binary_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {enable : ArithExpr F} {op : BinOp} {left right : Expr F}
    {output : Symbolic F} {before after : BuildState F}
    (hLeft : ExprInactive program rom function left)
    (hRight : ExprInactive program rom function right)
    (compiled : lowerExpr program function locals enable (.binary op left right) before = .ok (output, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (enableBound : enable.inBounds before.nextVar = true) (inactive : enable.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output := by
  simp only [lowerExpr] at compiled
  obtain ⟨leftValue, s₁, leftRun, rest⟩ := bind_ok.mp compiled
  obtain ⟨leftPoly, s₂, leftField, rest⟩ := bind_ok.mp rest
  obtain ⟨rfl, rfl⟩ := asField_ok leftField
  obtain ⟨rightValue, s₃, rightRun, rest⟩ := bind_ok.mp rest
  obtain ⟨rightPoly, s₄, rightField, rest⟩ := bind_ok.mp rest
  obtain ⟨rfl, rfl⟩ := asField_ok rightField
  obtain ⟨a, e₁, leftBound⟩ := hLeft leftRun layout valid localsBound enableBound inactive
  obtain ⟨b, e₂, rightBound⟩ := hRight rightRun e₁.layout e₁.valid
    (localsBound.mono e₁.increase) (e₁.bound enableBound) ((e₁.polynomial enableBound).trans inactive)
  have chainExt := e₁.trans e₂
  have lb := bounded_field.mp (leftBound.mono e₂.increase)
  have rb := bounded_field.mp rightBound
  cases op with
  | add | sub | mul =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp rest
      exact ⟨b, chainExt, by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using And.intro lb rb⟩
  | div =>
      obtain ⟨inverse, s₅, freshRun, rest⟩ := bind_ok.mp rest
      obtain ⟨finished, s₆, inverseRun, finishedRun⟩ := bind_ok.mp rest
      cases finished
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finishedRun
      obtain ⟨c, e₃, invBound, _⟩ := fresh_complete freshRun e₂.layout e₂.valid 0
      have ib : (ArithExpr.var inverse : ArithExpr F).inBounds s₅.nextVar = true := by
        simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using invBound
      have e₄ := guarded_complete inverseRun e₃.layout e₃.valid ((chainExt.trans e₃).bound enableBound)
        (by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using And.intro (e₃.bound rb) ib)
        (Or.inl (((chainExt.trans e₃).polynomial enableBound).trans inactive))
      exact ⟨c, (chainExt.trans e₃).trans e₄, by
        simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using
          And.intro ((e₃.trans e₄).bound lb) (e₄.bound ib)⟩

theorem lowerExpr_call_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {enable : ArithExpr F} {name : String} {args : List (Expr F)}
    {output : Symbolic F} {before after : BuildState F}
    (hArgs : ∀ arg ∈ args, ExprInactive program rom function arg)
    (compiled : lowerExpr program function locals enable (.call name args) before = .ok (output, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (enableBound : enable.inBounds before.nextVar = true) (inactive : enable.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output := by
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
        obtain ⟨a, e₁, argsBound⟩ := lowerArgs_inactive_of hArgs argsRun layout valid localsBound enableBound inactive
        obtain ⟨b, e₂, resultBound⟩ := freshValue_zero_complete resultRun e₁.layout e₁.valid
        have chainExt := e₁.trans e₂
        have e₃ := boolean_complete booleanRun e₂.layout e₂.valid (chainExt.bound enableBound)
          (Or.inl ((chainExt.polynomial enableBound).trans inactive))
        have throughBoolean := chainExt.trans e₃
        obtain ⟨c, e₄⟩ := validateValues_inactive argsValidation e₃.layout e₃.valid
          (throughBoolean.bound enableBound) (fun w h => (argsBound w h).mono (e₂.trans e₃).increase)
          ((throughBoolean.polynomial enableBound).trans inactive)
        have throughArgs := throughBoolean.trans e₄
        obtain ⟨d, e₅⟩ := validateValue_inactive resultValidation e₄.layout e₄.valid
          (throughArgs.bound enableBound) (resultBound.mono (e₃.trans e₄).increase)
          ((throughArgs.polynomial enableBound).trans inactive)
        have throughResult := throughArgs.trans e₅
        have e₆ := send_complete e₅.layout e₅.valid ⟨name, arguments, result, enable⟩
          (send_bounded (fun value h => (argsBound value h).mono (((e₂.trans e₃).trans e₄).trans e₅).increase)
            (resultBound.mono ((e₃.trans e₄).trans e₅).increase) (throughResult.bound enableBound)) (by
              intro active
              have zero := (throughResult.polynomial enableBound).trans inactive
              exact (zero_ne_one (zero.symm.trans active)).elim)
        exact ⟨d, throughResult.trans e₆, resultBound.mono (((e₃.trans e₄).trans e₅).trans e₆).increase⟩

end Aiur.Circuit.Compiler
