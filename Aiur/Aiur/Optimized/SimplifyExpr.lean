import Aiur.Optimized.SimplifyExpr.Defs
import Aiur.Optimized.SimplifyExpr.TypePreservation
import Aiur.Optimized.SimplifyExpr.Soundness
import Aiur.Optimized.SimplifyExpr.CallGuard

/-!
# Certified Expression Simplification (`U1`, `U2`, `U3`)

Re-exports the split submodules:
- `Aiur.Optimized.SimplifyExpr.Defs`: executable pass (`simplify`, `simplifyFast`), lawful `BEq` lemmas, and syntactic helpers.
- `Aiur.Optimized.SimplifyExpr.TypePreservation`: `simplify_inferType` and typing congruence lemmas.
- `Aiur.Optimized.SimplifyExpr.Soundness`: `simplify_sound` and `simplify_complete`.
- `Aiur.Optimized.SimplifyExpr.CallGuard`: `strengthenGuard`, `pullbackGuard`, and `pullbackGuard_holds`.
-/
