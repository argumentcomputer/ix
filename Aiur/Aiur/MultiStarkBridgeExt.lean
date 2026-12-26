import Aiur.MultiStarkBridgeExt.FixedTables
import Aiur.MultiStarkBridgeExt.Segmented
import Aiur.MultiStarkBridgeExt.Vectorized
import Aiur.MultiStarkBridgeExt.ForwardCompleteness

/-!
# Extended Multi-STARK Bridge

Re-exports the four parallel submodules of `Aiur.MultiStarkBridgeExt`:
- `FixedTables`: Goldilocks full modulus (`S7-09`), constructive `FixedTablesValid`,
  Schwartz-Zippel bounds, policy-parametric lowering (`S7-08`), and reusable `FnRowCore`.
- `Segmented`: segmented `checkMemo`/Stage-2/bounded Goldilocks soundness and multi-shard `MEMSEG`.
- `Vectorized`: vectorized Multi-STARK bridge over `lowerVectorizedFullSystem` (`S7-06`).
- `ForwardCompleteness`: Stage-1/Stage-2 forward completeness and Square 7 end-to-end closure (`S7-03`).

Axiom audit `#print axioms` guards for these theorems live in `Aiur.Audit`.
-/
