import Aiur.Generic.Engine

namespace Aiur.Generic.Engine

def inScope (names : List String) (hintType : Aiur.Ty → Bool) : Aiur.Expr α → Bool
  | .literal _ | .var _ => true
  | .tuple xs | .construct _ _ xs => (xs.map (inScope names hintType)).all id
  | .call n xs => names.contains n && (xs.map (inScope names hintType)).all id
  | .project x _ | .store x | .load x | .neg x => inScope names hintType x
  | .hint t x channel => hintType t && inScope names hintType x
  | .letValue _ x b | .binary _ x b | .assertEq _ x b | .ptrEq x b => inScope names hintType x && inScope names hintType b
  | .matchValue x arms => inScope names hintType x && (arms.map fun a => inScope names hintType a.2).all id
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; first | omega | cases ‹_ × _›; simp_all only [Prod.mk.sizeOf_spec]; omega

/-- The finite certificate concerns syntax and lookup, not evaluation or
termination. This simulation works for all finite evaluations and all hints. -/
structure Agreement (left right : World F) (names : List String) (hintType : Aiur.Ty → Bool) : Prop where
  prepare : ∀ n ∈ names, ∀ args locals body,
    left.prepare n args = .ok (locals, body) ↔ right.prepare n args = .ok (locals, body)
  hint : ∀ t, hintType t = true → ∀ v, left.typed t v = true ↔ right.typed t v = true
  closed : ∀ n ∈ names, ∀ args locals body,
    left.prepare n args = .ok (locals, body) → inScope names hintType body = true

def Agreement.symm (a : Agreement left right names hintType) : Agreement right left names hintType where
  prepare n hn args locals body := (a.prepare n hn args locals body).symm
  hint t ht v := (a.hint t ht v).symm
  closed n hn args locals body h := a.closed n hn args locals body ((a.prepare n hn args locals body).mpr h)

variable {F : Type} {left right : World F} {names : List String} {hintType : Aiur.Ty → Bool}

end Aiur.Generic.Engine
