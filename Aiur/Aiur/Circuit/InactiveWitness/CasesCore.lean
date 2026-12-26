import Aiur.Circuit.InactiveWitness.Context

namespace Aiur.Circuit.Compiler

variable {F : Type} {rom : WireROM F}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem lowerExpr_literal_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {enable : ArithExpr F} {value : F} {output : Symbolic F} {before after : BuildState F}
    (compiled : lowerExpr program function locals enable (.literal value) before = .ok (output, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output := by
  simp only [lowerExpr, pure_ok] at compiled
  obtain ⟨rfl, rfl⟩ := compiled
  exact ⟨initial, .refl layout valid, bounded_field.mpr rfl⟩

theorem lowerExpr_var_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {enable : ArithExpr F} {name : String} {output : Symbolic F} {before after : BuildState F}
    (compiled : lowerExpr program function locals enable (.var name) before = .ok (output, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output := by
  cases found : locals.find? (·.1 == name) with
  | none => simp [lowerExpr, found] at compiled
  | some binding =>
      obtain ⟨bindingName, value⟩ := binding
      simp only [lowerExpr, found, pure_ok] at compiled
      obtain ⟨rfl, rfl⟩ := compiled
      exact ⟨initial, .refl layout valid, localsBound _ (List.mem_of_find?_eq_some found)⟩

theorem lowerExpr_tuple_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {enable : ArithExpr F} {items : List (Expr F)} {output : Symbolic F} {before after : BuildState F}
    (hItems : ∀ item ∈ items, ExprInactive program rom function item)
    (compiled : lowerExpr program function locals enable (.tuple items) before = .ok (output, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (enableBound : enable.inBounds before.nextVar = true) (inactive : enable.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output := by
  simp only [lowerExpr] at compiled
  obtain ⟨values, middle, itemsRun, finished⟩ := bind_ok.mp compiled
  obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
  obtain ⟨assignment, extension, bounded⟩ :=
    lowerArgs_inactive_of hItems itemsRun layout valid localsBound enableBound inactive
  exact ⟨assignment, extension, bounded_tuple.mpr bounded⟩

theorem lowerExpr_construct_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {enable : ArithExpr F} {name ctor : String} {args : List (Expr F)}
    {output : Symbolic F} {before after : BuildState F}
    (hArgs : ∀ arg ∈ args, ExprInactive program rom function arg)
    (compiled : lowerExpr program function locals enable (.construct name ctor args) before = .ok (output, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (enableBound : enable.inBounds before.nextVar = true) (inactive : enable.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output := by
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
          · obtain ⟨⟨⟩, middle, unchanged, rest⟩ := bind_ok.mp rest
            obtain ⟨_, rfl⟩ := pure_ok.mp unchanged
            obtain ⟨typeLayout, middle, layoutRun, rest⟩ := bind_ok.mp rest
            obtain ⟨_, rfl⟩ := getLayout_eq layoutRun
            split at rest
            · simp [StateT.bind, bind, Except.bind] at rest
            · obtain ⟨⟨⟩, middle, unchanged, finished⟩ := bind_ok.mp rest
              obtain ⟨_, rfl⟩ := pure_ok.mp unchanged
              obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
              obtain ⟨a, ext, valuesBound⟩ := lowerArgs_inactive_of hArgs argsRun layout valid localsBound enableBound inactive
              refine ⟨a, ext, ?_⟩
              unfold Bounded
              refine Layout.enumWords_all _ _ _ ?_ ?_
              · rfl
              · intro polynomial member
                simp only [List.mem_append] at member
                rcases member with member | member
                · obtain ⟨wire, member, leaf⟩ := List.mem_flatMap.mp member
                  exact valuesBound wire member polynomial leaf
                · have zero : polynomial = .const 0 := List.eq_of_mem_replicate member
                  subst polynomial; rfl

theorem lowerExpr_project_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {enable : ArithExpr F} {value : Expr F} {index : Nat}
    {output : Symbolic F} {before after : BuildState F}
    (hValue : ExprInactive program rom function value)
    (compiled : lowerExpr program function locals enable (.project value index) before = .ok (output, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (enableBound : enable.inBounds before.nextVar = true) (inactive : enable.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output := by
  simp only [lowerExpr] at compiled
  obtain ⟨input, middle, valueRun, rest⟩ := bind_ok.mp compiled
  rcases input with ⟨type, words⟩
  cases type with
  | field | ptr | enum => simp at rest
  | tuple types =>
      dsimp only at rest
      obtain ⟨items, last, splitRun, rest⟩ := bind_ok.mp rest
      have unchanged := (splitValues_spec splitRun).1
      subst last
      cases projected : items[index]? with
      | none => simp [projected] at rest
      | some result =>
          obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [projected] using rest)
          obtain ⟨a, ext, bounded⟩ := hValue valueRun layout valid localsBound enableBound inactive
          exact ⟨a, ext, splitValues_bounded splitRun bounded result (List.mem_of_getElem? projected)⟩

theorem lowerExpr_letValue_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {enable : ArithExpr F} {pattern : Pattern F} {value body : Expr F}
    {output : Symbolic F} {before after : BuildState F}
    (hValue : ExprInactive program rom function value)
    (hBody : ExprInactive program rom function body)
    (compiled : lowerExpr program function locals enable (.letValue pattern value body) before = .ok (output, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (enableBound : enable.inBounds before.nextVar = true) (inactive : enable.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output := by
  simp only [lowerExpr] at compiled
  obtain ⟨input, s₁, valueRun, rest⟩ := bind_ok.mp compiled
  obtain ⟨⟨test, bindings⟩, s₂, patternRun, rest⟩ := bind_ok.mp rest
  obtain ⟨finished, s₃, guardRun, bodyRun⟩ := bind_ok.mp rest
  cases finished
  obtain ⟨a, e₁, inputBound⟩ := hValue valueRun layout valid localsBound enableBound inactive
  obtain ⟨b, e₂, testBound, bindingsBound⟩ := lowerPattern_complete patternRun e₁.layout e₁.valid inputBound
  have chainExt := e₁.trans e₂
  have e₃ := guarded_complete guardRun e₂.layout e₂.valid (chainExt.bound enableBound)
    (by simpa [ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds] using testBound)
    (Or.inl ((chainExt.polynomial enableBound).trans inactive))
  obtain ⟨c, e₄, bodyBound⟩ := hBody bodyRun e₃.layout e₃.valid
    (localsBounded_append.mpr ⟨bindingsBound.mono e₃.increase, localsBound.mono (chainExt.trans e₃).increase⟩)
    ((chainExt.trans e₃).bound enableBound) (((chainExt.trans e₃).polynomial enableBound).trans inactive)
  exact ⟨c, (chainExt.trans e₃).trans e₄, bodyBound⟩

end Aiur.Circuit.Compiler
