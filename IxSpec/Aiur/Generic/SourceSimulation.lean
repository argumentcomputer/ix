import Aiur.Generic.SourceSemantics

namespace Aiur.Generic.SourceSemantics
set_option linter.unusedSimpArgs false

def inScope (names : List String) (hintType : Aiur.Ty → Bool) (types : Types) : Expr α → Bool
  | .literal _ | .var _ => true
  | .global _ _ => true
  | .builtin _ xs | .update _ xs | .record _ xs | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs => (xs.map (inScope names hintType types)).all id
  | .call n ts xs => names.contains (instanceName types n ts) && (xs.map (inScope names hintType types)).all id
  | .member x _ | .control _ x | .project x _ | .index x _ | .slice x _ _ | .repeat x _ | .store x | .load x | .neg x => inScope names hintType types x
  | .hint t x channel => hintType (t.subst types).toCore && inScope names hintType types x
  | .letValue _ x b | .binary _ x b => inScope names hintType types x && inScope names hintType types b
  | .matchValue x arms => inScope names hintType types x && (arms.map fun a => inScope names hintType types a.2).all id
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; first | omega | cases ‹_ × _›; simp_all only [Prod.mk.sizeOf_spec]; omega

/-- The finite certificate concerns syntax and lookup, not evaluation or
termination. This simulation works for all finite evaluations and all hints. -/
structure Agreement (left right : World F) (names : List String) (hintType : Aiur.Ty → Bool) : Prop where
  constants : left.constant = right.constant
  constDepth : left.constDepth = right.constDepth
  prepare : ∀ n ∈ names, ∀ args types locals body,
    left.prepare n args = .ok (types, locals, body) ↔ right.prepare n args = .ok (types, locals, body)
  hint : ∀ t, hintType t = true → ∀ v, left.typed t v = true ↔ right.typed t v = true
  closed : ∀ n ∈ names, ∀ args types locals body,
    left.prepare n args = .ok (types, locals, body) → inScope names hintType types body = true

def Agreement.symm (a : Agreement left right names hintType) : Agreement right left names hintType where
  constants := a.constants.symm
  constDepth := a.constDepth.symm
  prepare n hn args types locals body := (a.prepare n hn args types locals body).symm
  hint t ht v := (a.hint t ht v).symm
  closed n hn args types locals body h := a.closed n hn args types locals body ((a.prepare n hn args types locals body).mpr h)

variable {F : Type} {left right : World F} {names : List String} {hintType : Aiur.Ty → Bool}

end Aiur.Generic.SourceSemantics
