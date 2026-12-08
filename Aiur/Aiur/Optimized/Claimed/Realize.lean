import Aiur.Memory.Cells
import Aiur.Optimized.Claimed.Memo

set_option autoImplicit false

/-!
# Realizing a constrained ROM evaluation keeps the constraint on every call

`ROMEvalCall.realizeCells` turns a ROM evaluation into a core evaluation over a heap by fresh
allocations. `ROMEvalExprWith.realizeOpen` is the same construction with calls left as premises:
each ROM call is realized by a supplied core call relation at arguments the ROM represents.
`CallOk.realize` closes it by induction over the constrained ROM evaluation: every call of the
realized core evaluation, the root included, has arguments that the ROM represents, relative to
the heap at the call, by the arguments of a ROM call that satisfies the constraint.
-/

namespace Aiur

variable {F : Type} {rom : ROM F}

private theorem option_related_some {α β : Type} {R : α → β → Prop} {source : Option α}
    {target : β} (related : Option.Rel R source (some target)) :
    ∃ value, source = some value ∧ R value target := by
  cases related with
  | some relation => exact ⟨_, rfl, relation⟩

/-- The calls of a core evaluation realized from ROM calls: realizing ROM call `ys ↦ r` at
arguments the ROM represents by `ys` gives a call of `S` whose result it represents by `r`,
allocating only ROM cells. -/
def RealizesCalls [Field F] [DecidableEq F] (rom : ROM F) (R : CallRelation F)
    (S : Generic.CallRelation F) : Prop :=
  ∀ name targets result, R name targets result → ∀ heap sources,
    RepresentsArgs rom heap sources targets →
    ∃ source after, S name sources heap source after ∧ heap <+: after ∧
      Represents rom after source result ∧ CellsInROM rom heap.length after

/-- `ROMEvalExpr.realizeCells` with calls left as premises. -/
theorem ROMEvalExprWith.realizeOpen [Field F] [DecidableEq F] (valid : rom.Valid)
    {program : Program F} {R : CallRelation F} {S : Generic.CallRelation F}
    (calls : RealizesCalls rom R S) {locals : Environment F} {expr : Expr F} {target : Value F}
    (evaluated : ROMEvalExprWith program.enums rom R locals expr target) :
    ∀ heap sourceLocals, RepresentsEnv rom heap sourceLocals locals →
      ∃ source after, Generic.OpenCore.EvalExpr (.ofProgram program) S sourceLocals expr heap
          source after ∧ heap <+: after ∧
        Represents rom after source target ∧ CellsInROM rom heap.length after := by
  induction evaluated using ROMEvalExprWith.rec
    (motive_2 := fun locals exprs targets _ => ∀ heap sourceLocals,
      RepresentsEnv rom heap sourceLocals locals →
      ∃ sources after, Generic.OpenCore.EvalArgs (.ofProgram program) S sourceLocals exprs heap
          sources after ∧ heap <+: after ∧
        RepresentsArgs rom after sources targets ∧ CellsInROM rom heap.length after) with
  | literal =>
      intro heap locals _
      exact ⟨_, heap, .literal, List.prefix_refl _, .field, CellsInROM.empty heap⟩
  | var found =>
      intro heap locals related
      obtain ⟨source, lookup, related⟩ := related.lookup found
      exact ⟨source, heap, .var lookup, List.prefix_refl _, related, CellsInROM.empty heap⟩
  | tuple _ ih =>
      intro heap locals related
      obtain ⟨sources, after, evaluated, grows, results, cells⟩ := ih heap locals related
      exact ⟨.tuple sources, after, .tuple evaluated, grows, .tuple results, cells⟩
  | construct _ ih =>
      intro heap locals related
      obtain ⟨sources, after, evaluated, grows, results, cells⟩ := ih heap locals related
      exact ⟨_, after, .construct evaluated, grows, .construct results, cells⟩
  | project _ projected ih =>
      intro heap locals related
      obtain ⟨source, after, evaluated, grows, result, cells⟩ := ih heap locals related
      obtain ⟨value, projected, result⟩ := result.project projected
      exact ⟨value, after, .project evaluated projected, grows, result, cells⟩
  | letValue _ matched _ valueIH bodyIH =>
      intro heap locals related
      obtain ⟨source, middle, valueEval, first, input, cells₁⟩ := valueIH heap locals related
      obtain ⟨bindings, matchSource, bindingRep⟩ := option_related_some
        (by rw [← matched]; exact Pattern.represents _ input)
      obtain ⟨result, after, bodyEval, second, output, cells₂⟩ :=
        bodyIH middle (bindings ++ locals) (List.rel_append bindingRep (related.mono first))
      exact ⟨result, after, .letValue valueEval matchSource bodyEval, first.trans second, output,
        cells₁.trans cells₂ second⟩
  | store _ cell ih =>
      intro heap locals related
      obtain ⟨source, middle, evaluated, grows, result, cells⟩ := ih heap locals related
      have appends : middle <+: middle ++ [source] := ⟨[source], rfl⟩
      exact ⟨.ptr source.type middle.length, middle ++ [source], .store evaluated,
        grows.trans appends, .ptr (by simp) cell (result.mono appends),
        cells.snoc cell (result.mono appends)⟩
  | load _ cell shape ih =>
      intro heap locals related
      obtain ⟨pointer, after, evaluated, grows, pointerRep, cells⟩ := ih heap locals related
      cases pointerRep with
      | ptr source stored content =>
          have same := ROM.functional valid stored cell shape.symm
          subst_vars
          exact ⟨_, after, .load evaluated (by simp [loadValue, source, pure, Except.pure, bind,
            Except.bind]), grows, content, cells⟩
  | neg _ operation ih =>
      intro heap locals related
      obtain ⟨source, after, evaluated, grows, result, cells⟩ := ih heap locals related
      obtain ⟨value, operation, result⟩ := result.neg operation
      exact ⟨value, after, .neg evaluated operation, grows, result, cells⟩
  | @hint locals expr input type channel _ constant typed ih =>
      intro heap sourceLocals related
      obtain ⟨key, after, keyEval, grows, _, cells⟩ := ih heap sourceLocals related
      refine ⟨constant.toValue, after, .hint keyEval typed, grows, ?_, cells⟩
      simpa only [Constant.toValue_mapAddress] using
        (Represents.of_pointerFree (rom := rom) (heap := after) constant.toValue
          (Constant.toValue_pointerFree constant) (fun _ => (0 : F)))
  | assertEq _ _ operation leftIH rightIH =>
      intro heap locals related
      obtain ⟨left, middle, leftEval, first, leftRep, cells₁⟩ := leftIH heap locals related
      obtain ⟨right, after, rightEval, second, rightRep, cells₂⟩ :=
        rightIH middle locals (related.mono first)
      obtain ⟨value, operation, result⟩ := (leftRep.mono second).assertEq rightRep operation
      exact ⟨value, after, .assertEq leftEval rightEval operation, first.trans second, result,
        cells₁.trans cells₂ second⟩
  | @ptrEq locals lhs target a₁ rhs a₂ _ _ leftIH rightIH =>
      intro heap locals related
      obtain ⟨left, middle, leftEval, first, leftRep, cells₁⟩ := leftIH heap locals related
      obtain ⟨right, after, rightEval, second, rightRep, cells₂⟩ :=
        rightIH middle locals (related.mono first)
      have leftRepAfter := leftRep.mono second
      generalize hw₁ : Value.ptr target a₁ = w₁ at leftRepAfter
      cases leftRepAfter with
      | field => cases hw₁
      | tuple => cases hw₁
      | construct => cases hw₁
      | @ptr l₁ s₁ _ e₁ h₁ cell₁ c₁ =>
          obtain ⟨hty₁, rfl⟩ := Value.ptr.inj hw₁
          generalize hw₂ : Value.ptr target a₂ = w₂ at rightRep
          cases rightRep with
          | field => cases hw₂
          | tuple => cases hw₂
          | construct => cases hw₂
          | @ptr l₂ s₂ _ e₂ h₂ cell₂ c₂ =>
              obtain ⟨hty₂, rfl⟩ := Value.ptr.inj hw₂
              have hts₁ : s₁.type = target := c₁.type.trans hty₁.symm
              have hts₂ : s₂.type = target := c₂.type.trans hty₂.symm
              have h1 : l₁ < after.length := (List.getElem?_eq_some_iff.mp h₁).1
              have h2 : l₂ < after.length := (List.getElem?_eq_some_iff.mp h₂).1
              have hsound : decide (a₁ = a₂) = true →
                  HeapValueEq after (.ptr target l₁) (.ptr target l₂) := by
                intro hdec
                have haeq : a₁ = a₂ := of_decide_eq_true hdec
                subst haeq
                have hsame := ROM.functional valid cell₁ cell₂ (hty₁.symm.trans hty₂)
                subst hsame
                exact .ptr h₁ h₂ hts₁ hts₂ (Represents.heapValueEq valid c₁ c₂)
              have hres : (if decide (a₁ = a₂) then (1 : F) else 0) = (if a₁ = a₂ then 1 else 0) := by
                by_cases h : a₁ = a₂ <;> simp [h]
              refine ⟨.field (if decide (a₁ = a₂) then 1 else 0), after,
                .ptrEq (hts₁ ▸ leftEval) (hts₂ ▸ rightEval) h1 h2 hsound,
                first.trans second, ?_, cells₁.trans cells₂ second⟩
              rw [hres]
              exact .field
  | binary _ _ operation leftIH rightIH =>
      intro heap locals related
      obtain ⟨left, middle, leftEval, first, leftRep, cells₁⟩ := leftIH heap locals related
      obtain ⟨right, after, rightEval, second, rightRep, cells₂⟩ :=
        rightIH middle locals (related.mono first)
      obtain ⟨value, operation, result⟩ := (leftRep.mono second).binary rightRep operation
      exact ⟨value, after, .binary leftEval rightEval operation, first.trans second, result,
        cells₁.trans cells₂ second⟩
  | call _ callee argsIH =>
      intro heap locals related
      obtain ⟨args, middle, argsEval, first, argsRep, cells₁⟩ := argsIH heap locals related
      obtain ⟨value, after, callEval, second, result, cells₂⟩ := calls _ _ _ callee middle args argsRep
      exact ⟨value, after, .call argsEval callEval, first.trans second, result,
        cells₁.trans cells₂ second⟩
  | matchValue _ selected _ valueIH bodyIH =>
      intro heap locals related
      obtain ⟨source, middle, valueEval, first, input, cells₁⟩ := valueIH heap locals related
      obtain ⟨⟨bindings, body⟩, selectedSource, bindingRep, same⟩ := option_related_some
        (by rw [← selected]; exact selectArm_represents input _)
      dsimp at same
      subst body
      obtain ⟨result, after, bodyEval, second, output, cells₂⟩ :=
        bodyIH middle (bindings ++ locals) (List.rel_append bindingRep (related.mono first))
      exact ⟨result, after, .matchValue valueEval selectedSource bodyEval, first.trans second, output,
        cells₁.trans cells₂ second⟩
  | nil =>
      rename_i heap locals related
      exact ⟨[], heap, .nil, List.prefix_refl _, .nil, CellsInROM.empty heap⟩
  | cons _ _ headIH tailIH =>
      rename_i heap locals related
      obtain ⟨head, middle, headEval, first, headRep, cells₁⟩ := headIH heap locals related
      obtain ⟨tail, after, tailEval, second, tailRep, cells₂⟩ := tailIH middle locals (related.mono first)
      exact ⟨head :: tail, after, .cons headEval tailEval, first.trans second,
        .cons (headRep.mono second) tailRep, cells₁.trans cells₂ second⟩

/-- The constraint the realized core calls satisfy: arguments the ROM represents, relative to
the heap at the call, by the arguments of a ROM call that satisfies `ok`. -/
def RealizedOk (rom : ROM F) (ok : CallRelation F) : Generic.CallRelation F :=
  fun name sources heap _ _ => ∃ targets result, ok name targets result ∧
    RepresentsArgs rom heap sources targets

/-- **`ROMEvalCall.realizeCells` for a constrained ROM evaluation**: the realized core
evaluation has every call, the root included, represented by a ROM call that satisfies the
constraint. -/
theorem _root_.Aiur.Circuit.CallOk.realize [Field F] [DecidableEq F] {wire : WireROM F}
    {program : Program F} (valid : (wire.decode program.enums).Valid) {ok : CallRelation F}
    {name : String} {targets : List (Value F)} {result : Value F}
    (evaluated : Circuit.CallOk program wire ok name targets result) :
    ∀ heap sources, RepresentsArgs (wire.decode program.enums) heap sources targets →
      ∃ source after, Generic.Engine.EvalFnOk (.ofProgram program)
          (RealizedOk (wire.decode program.enums) ok) name sources heap source after ∧
        heap <+: after ∧ Represents (wire.decode program.enums) after source result ∧
        CellsInROM (wire.decode program.enums) heap.length after :=
  evaluated
    (fun name targets result => ∀ heap sources,
      RepresentsArgs (wire.decode program.enums) heap sources targets →
      ∃ source after, Generic.Engine.EvalFnOk (.ofProgram program)
          (RealizedOk (wire.decode program.enums) ok) name sources heap source after ∧
        heap <+: after ∧ Represents (wire.decode program.enums) after source result ∧
        CellsInROM (wire.decode program.enums) heap.length after)
    (fun name targets result holds ⟨locals, body, prepared, step⟩ heap sources related => by
      obtain ⟨sourceLocals, preparedSource, environment⟩ := prepareCall_represents related prepared
      obtain ⟨source, after, evaluated, grows, output, cells⟩ :=
        step.realizeOpen valid (S := Generic.Engine.EvalFnOk (.ofProgram program)
          (RealizedOk (wire.decode program.enums) ok)) (fun _ _ _ h heap sources related => h heap sources related)
          heap sourceLocals environment
      exact ⟨source, after, .intro ⟨targets, result, holds, related⟩ preparedSource evaluated,
        grows, output, cells⟩)

end Aiur
