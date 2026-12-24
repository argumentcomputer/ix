import IxCC.Ground.StrictLets
import IxCC.Ground.LetTyped

/-!
# Strict `let`s on Route M (`IxCC.Ground.StrictLetsL`)

`strictDeads` and `strictCloDoms` walked as `witDomsL` walks: also through the value of a `let`
of the typed shape (`letTypedSite?`), which runs against its copy like a live `let`'s.
-/

namespace IxCC.Grounding

open Ix.Kernel
open IxCC.Src (Term)

/-- The values of the dead `let`s that may be relevant, walked as `witDomsL` walks. -/
def strictDeadsL : Term → KExpr → List Term
  | .app f a _ _, .app f' a' => strictDeadsL f f' ++ strictDeadsL a a'
  | .lam _ _ body, .lam _ body' _ => strictDeadsL body body'
  | .proj _ _ x, .proj _ _ x' => strictDeadsL x x'
  | .letE _ _ r _ v b, e =>
    (match zcopy b e with
      | some v' => if subAt0B v' e then strictDeadsL v v' else []
      | none => if r.alwaysIrr then [] else [v]) ++
    ((match cloSite? b e with | some (_, cp) => strictDeadsL v cp | none => []) ++
    ((match witSite? b e with | some (_, cp) => strictDeadsL v cp | none => []) ++
    ((match letTypedSite? b e with | some v' => strictDeadsL v v' | none => []) ++
      strictDeadsL b e)))
  | _, _ => []

/-- The λ domains of the closure-capture `let`s that may be relevant, walked as `witDomsL`
walks. -/
def strictCloDomsL : Term → KExpr → List KExpr
  | .app f a _ _, .app f' a' => strictCloDomsL f f' ++ strictCloDomsL a a'
  | .lam _ _ body, .lam _ body' _ => strictCloDomsL body body'
  | .proj _ _ x, .proj _ _ x' => strictCloDomsL x x'
  | .letE _ _ r _ v b, e =>
    (match zcopy b e with
      | some v' => if subAt0B v' e then strictCloDomsL v v' else []
      | none => []) ++
    ((match cloSite? b e with
      | some (A, cp) => (if r.alwaysIrr then [] else [A]) ++ strictCloDomsL v cp
      | none => []) ++
    ((match witSite? b e with | some (_, cp) => strictCloDomsL v cp | none => []) ++
    ((match letTypedSite? b e with | some v' => strictCloDomsL v v' | none => []) ++
      strictCloDomsL b e)))
  | _, _ => []

end IxCC.Grounding
