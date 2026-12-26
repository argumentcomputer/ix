import Aiur.Circuit.InactiveBasics

namespace Aiur.Circuit.Compiler

variable {F : Type} {rom : WireROM F}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Induction hypothesis consumed by the modular `lowerExpr_inactive` case lemmas. -/
def ExprInactive [Field F] [DecidableEq F] (program : Program F) (rom : WireROM F)
    (function : String) (expr : Expr F) : Prop :=
  ∀ {locals : Locals F} {enable : ArithExpr F} {output : Symbolic F} {before after : BuildState F}
    {calls : CallRelation F} {initial : Var → F},
    lowerExpr program function locals enable expr before = .ok (output, after) →
    before.WellFormed → before.Valid rom calls initial →
    LocalsBounded before.nextVar locals →
    enable.inBounds before.nextVar = true → enable.denote initial = 0 →
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output

theorem lowerArgs_inactive_of [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F} {enable : ArithExpr F}
    {args : List (Expr F)} {outputs : List (Symbolic F)} {before after : BuildState F}
    (hArgs : ∀ arg ∈ args, ExprInactive program rom function arg)
    (compiled : lowerArgs program function locals enable args before = .ok (outputs, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (enableBound : enable.inBounds before.nextVar = true) (inactive : enable.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧
      ∀ value ∈ outputs, Bounded after.nextVar value := by
  induction args generalizing outputs before initial with
  | nil =>
      simp only [lowerArgs, pure_ok] at compiled
      obtain ⟨rfl, rfl⟩ := compiled
      exact ⟨initial, .refl layout valid, by simp⟩
  | cons arg args ih =>
      simp only [lowerArgs] at compiled
      obtain ⟨head, middle, headRun, rest⟩ := bind_ok.mp compiled
      obtain ⟨tail, last, tailRun, finished⟩ := bind_ok.mp rest
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      obtain ⟨a, e₁, headBound⟩ := hArgs arg List.mem_cons_self headRun layout valid
        localsBound enableBound inactive
      obtain ⟨b, e₂, tailBound⟩ := ih (fun a' h => hArgs a' (List.mem_cons_of_mem _ h)) tailRun
        e₁.layout e₁.valid (localsBound.mono e₁.increase) (e₁.bound enableBound)
        ((e₁.polynomial enableBound).trans inactive)
      refine ⟨b, e₁.trans e₂, ?_⟩
      intro value member
      rcases List.mem_cons.mp member with rfl | member
      · exact headBound.mono e₂.increase
      · exact tailBound value member

end Aiur.Circuit.Compiler
