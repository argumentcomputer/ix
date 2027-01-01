import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract.CoreAndSteps
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract.SingleHop
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHop
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract.ControlsAndUncond

/-!
# Single-Final-Proof Outer-to-Inner Knowledge Extraction E2E Soundness
(`Refine.EndToEnd.CompiledIxVMOuterExtract`)

Closes Gap P1-3a by dropping the explicit-witness adversary output requirement (`rootI` and
intermediate `hopOut i` in `CompiledIxVMOuterE2E.threeStageJointExp` and
`ShippedCompressWrapMultiHopE2E.multiHopJointExp`) and proving **single-final-proof outer-to-inner
recursive knowledge extraction** via standard `Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter` +
depth induction:

- The adversary receives **ONLY** the single final outer STARK verification key and outputs **ONLY**
  the single final outer STARK proof `(claimsFinal, proofFinal)` — **NEVER** `rootI` and **NEVER**
  intermediate hop proofs `hopOut i`!
- The experiment runs **ONLY** the single final outer STARK verifier (`byteExperiment` =
  `Ix.Cert.Aggr.Recursion.experiment` of the outer-only `RomVerifier`) against one shared `ByteAns`
  random oracle — **ZERO** inner `twoKeySetup` queries and **ZERO** `V_I.verifyM` runs!
- Every intermediate hop proof (for `1..=8` / arbitrary `m + 1` hops) and the inner aggregation
  root `rootInner : ByteNode` are **extracted** by the `ChildKnowledgeAfter` tree extractor,
  cryptographically bound at every hop via `verifyMultiStarkProofPureF = 1` and exact BLAKE3 /
  `"ix/compress-wrap/v1\0"` digests (up to a concrete target-scoped 256-bit BLAKE3 second-preimage
  collision), down to depth-`d`
  inner aggregation trees (`fixed_ixvm_aggr` & handwritten `MultiStark.aggregateProgram`) and
  certified compiled-IxVM leaves (`IxVMVSetFullLeafConclusion` / `IxVMVSetFullTwoRunConclusion`,
  `VSet.{u}` consistency, models, pure 3-way `no-False`, and all 4 production shapes: `Catalog`,
  `DynamicLink`, `LinkedCheckEnv`, and `TopoShardOrdered` sharded `CheckEnv`).

## Structure
1. **Section 1 — Outer-Only `RomVerifier`, `OuterAccepts → r.2 = true` Bridges, & Core
   `ChildKnowledgeAfter` Extraction Engine:**
   - `OuterExtractNode`, `MultiHopExtractNode`, `outerOnlyRomVerifier`,
     `multiHopFinalOnlyRomVerifier`;
   - Exact experiment identities `experiment_outerOnly_eq_byteExperiment` and
     `experiment_multiHopFinalOnly_eq_byteExperiment`;
   - Unconditional acceptance bridges `outerTransparent_outcome_accepts_implies_true` and
     `outerZk_outcome_accepts_implies_true`;
   - Generic single-final-proof extraction core `outer_extract_depth_core` + concrete-`κ`
     arithmetic `outer_extract_concrete_kappa_123`.
2. **Section 2 — Cryptographically Tight Step Witness Relations, Key/Hop Binding, Projection, &
   Inductive Multi-Hop Unchaining Bridges:**
   - `OuterCompactStepWitnessed` (+ constructive realizability and known-target unchaining);
   - `CompressWrapNodeWitnesses` (`↔ CompressWrapMirrorLenient zeroDigest8`, plus known-target
     unchaining), `FinalHopStepWitnessed`, `MidHopStepWitnessed`;
   - `isAggrNode_of_eq_encodeKey`, `aggrWitnessedRelFor_active_of_isAggrNode`, `InnerAggrKeyBound`,
     `shippedNarrowHopOuterProg`, `ShippedHopsBindPins` (binding `kA` to `progA` &
     `keyChecksPinnedImported`, binding `vkV = encodeKey kV`, and binding every `hops i` to
     `pins i` + `FixedHop` predecessors with zero dead parameters);
   - `OuterInnerWitnessedRel`, `MultiHopWitnessedRel`, inner-tree projections `projectInnerCh` /
     `projectMultiHopInnerCh`, strengthened `OuterExtractedInnerFails` & `MultiHopExtractedChainValid`
     preserving `Valid l (.inner rootInner)` AND `IsAggrNode kA kV rootInner ∧ ¬ IsVmNode kA kV rootInner`
     with an active `MultiStark::ix_aggr` execution witness (blocking `AggrWitnessedRelFor`'s
     vacuous `¬ IsAggrNode` disjunct), and inductive `(m + 1)`-hop extraction theorem
     `not_multiHopExtractedFails_of_valid`.
3. **Section 3 — Single-Hop Shipped `OuterCompact` (Transparent & `--stark-zk`) → `fixed_ixvm_aggr`
   & Handwritten Aggr → Compiled IxVM `VSet.{u}` `no-False` + All 4 Production Shapes.**
4. **Section 4 — Multi-Hop (`m + 1` Hops, `1`-, `4`-, & RC2 `8`-Hop) Shipped
   `CompressWrap`/`FixedHop` Recursive Extraction → `fixed_ixvm_aggr` & Handwritten Aggr →
   Compiled IxVM `VSet.{u}` `no-False` + All 4 Production Shapes (122–123b Classical ROM Bounds).**
5. **Section 5 — Anti-Vacuity & Tamper-Sensitivity Controls (Closed-Tree `κ = 0` Satisfiability,
   Bad-Leaf Refutability, Non-Vacuous `IsAggrNode` / `Valid` Enforcement, and Live-Parameter
   Tamper Controls for `kA`, `progA`, `kV`, `hops`, and `pins`) and Mechanical
   `#guard_msgs in #print axioms` Fences** strictly `[propext, Classical.choice, Quot.sound]`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`, zero warnings.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMOuterExtract

/-! ### Private Helper Compatibility Shims
Downstream modules (`CompiledIxVMOuterAggrExtract`, `LadderExtractE2E`) access these 7 internal
lemmas via `open private ... from IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract`.
Each aliases its public `Internal.*` definition in `CoreAndSteps` with kernel-identical type. -/

private alias addr_eq_of_hash_eq := Internal.addr_eq_of_hash_eq
private alias filterMap_map_multiHop_inner := Internal.filterMap_map_multiHop_inner
private alias nodeAt_append := Internal.nodeAt_append
private alias vkDig_size_32 := Internal.vkDig_size_32
private alias multiHop_extract_raw := Internal.multiHop_extract_raw
private alias keyWith_check_of_root := Internal.keyWith_check_of_root
private alias zkKeyWith_check_of_root := Internal.zkKeyWith_check_of_root

end Refine.EndToEnd.CompiledIxVMOuterExtract
