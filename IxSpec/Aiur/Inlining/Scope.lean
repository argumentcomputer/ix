import Aiur.Generic.PatternLowering
import Aiur.Generic.OpenCore

namespace Aiur.Inlining
open Generic Generic.Engine Generic.PatternLowering

def hasScope (names : List String) : Aiur.Expr F → Bool
  | .literal _ => true
  | .var n => names.contains n
  | .tuple xs | .construct _ _ xs | .call _ xs => (xs.map (hasScope names)).all id
  | .project x _ | .store x | .load x | .hint _ x channel | .neg x => hasScope names x
  | .binary _ x y | .assertEq _ x y | .ptrEq x y => hasScope names x && hasScope names y
  | .letValue p x b => hasScope names x && hasScope (patternNames p ++ names) b
  | .matchValue x arms => hasScope names x &&
      (arms.map fun a => hasScope (patternNames a.1 ++ names) a.2).all id
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; first | omega | cases ‹_ × _›; simp_all only [Prod.mk.sizeOf_spec]; omega

end Aiur.Inlining
