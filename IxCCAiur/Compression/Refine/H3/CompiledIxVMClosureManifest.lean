import IxCK.Kernel.Audit.ClosureManifest
import IxCCAiur.Compression.Refine.H3.CompiledIxVM128
import IxCCAiur.Compression.Refine.H3.CompiledIxVMAggrE2E
import IxCCAiur.Compression.Refine.H3.CompiledIxVMOuterE2E
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowRefines
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowCompressWrapRefines
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowFixedHopRefines
import IxCCAiur.Compression.Refine.H3.CompiledIxVMQrom
import IxCCAiur.Compression.Refine.H3.FrontendOuterE2E
import IxCCAiur.Compression.Refine.H3.ConstructiveMultiHopE2E
import IxCCAiur.Compression.Refine.H3.FrontendTiling2E2E
import IxCCAiur.Compression.Refine.H3.CompiledIxVMDlcOuterE2E
import IxCCAiur.Compression.Refine.H3.FrontendMultiHopE2E
import IxCCAiur.Compression.Refine.H3.ConstructiveMultiHopAllShapesE2E
import IxCCAiur.Compression.Refine.H3.CompiledIxVMOuterQrom
import IxCCAiur.Compression.Refine.H3.CompiledIxVMFullQrom
import IxCCAiur.Compression.Refine.H3.CompiledIxVMDlcWitness
import IxCCAiur.Compression.Refine.H3.CompressWrapMultiHopE2E
import IxCCAiur.Compression.Refine.H3.ShippedCompressWrapMultiHopE2E
import IxCCAiur.Frontend.CompiledEndToEnd
import IxCCAiur.Sq8PartitionCoherence
import IxCCAiur.Sq8IxVMCert
import IxCCAiur.BidirectionalClaim
import Ix.Cert.MultiStark.OuterCompiledSound
import Ix.Cert.ProgramBridge.OuterTiling2Sound
import Ix.Cert.Aggr.HandwrittenAggrPcd

/-! # Definitional closure of the compiled IxVM end-to-end statements, pinned

Pins the full definitional closure (every definition, inductive, constructor, recursor, and
statement type — excluding theorem proofs) of the compiled IxVM end-to-end theorems across:
* `Refine.H3.CompiledIxVM128` (124-bit single-run and 123-bit two-run compiled IxVM `VSet`
  soundness & `no-False` headlines, default `2^39` and parametric `rowCap ≤ 2^39`),
* `Refine.H3.CompiledIxVMAggrE2E` (123-bit depth-`d` compiled-IxVM-in-aggregation PCD
  soundness, full two-run `Binding + Check/CheckEnv` `no-False`, and concrete
  `Ix.Cert.Aggr.CompiledLeaf` + `PartitionGlue` sharded multi-leaf gluing),
* `Refine.H3.CompiledIxVMOuterE2E` (3-stage Outer STARK Compression [transparent & `--stark-zk`],
  EP1 compiled verifier, 4-hop `LeanTiling2V1` Options B & C, and `CompiledLeaf` E2E),
* `IxCCAiur.Frontend.CompiledEndToEnd` (zero-`hDepth` 124-bit `verifyElabIxonLitePure` and
  123-bit Frontend → `IxonLite` → Compiled `IxVM` → `VSet` E2E composition),
* `Ix.Cert.MultiStark.OuterCompiled` (`verifyEp1BalancedCompiled_sound_bits_124_ep1`) and
  `Ix.Cert.ProgramBridge` (`outerVerify_tiling2{Mixed,Single}_sound*`).

Updating it (only with a reviewed change to the statements or the definitions they name):
build this module with `IX_COMPILED_IXVM_E2E_CLOSURE_MANIFEST_WRITE` set to the absolute path
of `Tests/Fixtures/compiled-ixvm-e2e-closure-manifest.txt`, then update `pinnedDigest` below
with the reported SHA-256 digest and commit both.
-/

set_option autoImplicit false

namespace Refine.H3.CompiledIxVMClosureManifest

/-- All compiled-IxVM E2E headline roots (128-bit leaf, aggregation PCD + sharded gluing,
3-stage outer compression/shrinker/EP1, and Frontend → Compiled IxVM). -/
def roots : Array Lean.Name := #[
  -- Compiled IxVM 124b/123b leaf & two-run headlines
  ``Refine.H3.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124,
  ``Refine.H3.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124_withCap,
  ``Refine.H3.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123,
  ``Refine.H3.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123_withCap,
  ``Refine.H3.CompiledIxVM128.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124,
  ``Refine.H3.CompiledIxVM128.compiled_ixvm_driver_certified_checkEnv_no_False_VSet_bits_124,
  ``Refine.H3.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_check_no_False_VSet_bits_123,
  ``Refine.H3.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_checkEnv_no_False_VSet_bits_123,
  -- Compiled IxVM in Aggregation (Tracks 1-6 + concrete CompiledLeaf / PartitionGlue sharded gluing)
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap,
  -- 3-Stage Outer STARK Compression (Transparent + ZK), EP1 Compiled Verifier, 4-Hop LeanTiling2V1, & CompiledLeaf
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap,
  -- Constructive, bridge-free LeanTiling2V1 (MultiStark.StarkShrinkNarrow.recursionProgram) E2E + refinement root
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap,
  ``Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient,
  -- 4-Stage Frontend -> IxonLite -> Compiled IxVM -> Aggregation -> Outer STARK E2E (Transparent & ZK)
  ``Refine.H3.FrontendOuterE2E.compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap,
  ``Refine.H3.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap,
  ``Refine.H3.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap,
  ``Refine.H3.FrontendOuterE2E.compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap,
  ``Refine.H3.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap,
  ``Refine.H3.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  -- Constructive Bridge-Free Multi-Hop (k-hop, 4-hop, RC2 8-hop MAX_AIUR_HOPS = 8) LeanTiling2V1 E2E
  ``Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.ConstructiveMultiHopE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap,
  -- 4-Stage Constructive Bridge-Free Frontend -> LeanTiling2V1 Outer STARK E2E (Sharded & Catalog)
  ``Refine.H3.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap,
  ``Refine.H3.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap,
  ``Refine.H3.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap,
  ``Refine.H3.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  -- 3-Stage & 4-Stage Shape-17 DynamicLink (DLC) & Shape-18 Linked CheckEnv Outer STARK E2E
  ``Refine.H3.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap,
  ``Refine.H3.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap,
  ``Refine.H3.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  -- 4-Stage Constructive Bridge-Free Multi-Hop (RC2 8-hop) Frontend -> All 4 Shapes E2E
  ``Refine.H3.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap,
  ``Refine.H3.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  -- 3-Stage Constructive Bridge-Free Multi-Hop (RC2 8-hop) All-Shapes E2E
  ``Refine.H3.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  -- Post-Quantum Standard-QRO Multi-Circuit EP1 Outer / Aggr / Frontend / All-Shapes E2E
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_ixvm_ep1_v6hop4_tiling2_single_narrow_qrom63_5_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_ixvm_ep1_v6hop4_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_v6hop4_tiling2_single_narrow_qrom63_5_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_v6hop4_outer_mirror_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_v6hop4_tiling2_single_narrow_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_v6hop4_tiling2_single_catalog_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_v6hop4_tiling2_single_dynamicLink_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_v6hop4_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap,
  -- Shipped CompressWrap & FixedHop Narrow Refinements (Wave 11 Lanes 0 & 4)
  ``Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient,
  ``Refine.Outer.verify_root_compressWrap_narrow_prepared_strict64,
  ``Refine.Outer.outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient,
  ``Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient,
  ``Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64,
  ``Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient,
  ``Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64,
  ``Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient,
  -- Full-Stack Single-QRO: ShardedTopo, 4-Circuit Frontend+IxVM+Aggr+EP1, no-False, & 8-Hop QROM (Wave 11 Lane 1)
  ``Refine.H3.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_v6hop4_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_v6hop4_tiling2_single_catalog_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_v6hop4_tiling2_single_dynamicLink_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_v6hop4_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_v6hop4_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_v6hop4_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_v6hop4_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_v6hop4_tiling2_single_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_v6hop4_tiling2_single_catalog_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_v6hop4_tiling2_single_dynamicLink_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_v6hop4_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap,
  -- Concrete Non-Vacuous Shape-17 DLC Witness (Sq8FibCert / K1.fib) Closed E2E Capstones (Wave 11 Lane 2)
  ``Refine.H3.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap,
  -- CompressWrap Multi-Hop ("ix/compress-wrap/v1\0") 3- & 4-Stage All-Shapes E2E (Wave 11 Lane 3)
  ``Refine.H3.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_innerRoot,
  ``Refine.H3.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap,
  -- Shipped CompressWrap & FixedHop Multi-Hop Live-Outer-Claim & 8-Hop All-Shapes E2E (P1-6)
  ``Refine.H3.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_multihop_chain_sound,
  ``Refine.H3.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion,
  ``Refine.H3.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion,
  ``Refine.H3.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e,
  ``Refine.H3.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e,
  ``Refine.H3.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e,
  ``Refine.H3.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e,
  ``Refine.H3.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e,
  ``Refine.H3.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e,
  ``Refine.H3.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e,
  ``Refine.H3.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e,
  -- Post-Quantum Standard-QRO Compiled IxVM E2E (61.5b full-cap & 64.0b ixvm-2p23)
  ``Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict,
  ``Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict,
  ``Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict,
  ``Refine.H3.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict,
  ``Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict,
  ``Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict,
  ``Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict,
  ``Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict,
  ``Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict,
  ``Refine.H3.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict,
  -- Square 8 (TopoShardOrdered, BidirectionalClaim, Sq8IxVMCert) & HandwrittenAggrPcd
  ``IxCC.AiurBackend.Sq8PartitionCoherence.partitionOrderedCoherent_of_topoOrdered,
  ``IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_package_VSet,
  ``IxCC.AiurBackend.Sq8IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet,
  ``Ix.Cert.Aggr.HandwrittenAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_bits_123,
  -- Frontend -> IxonLite -> Compiled IxVM E2E
  ``IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124,
  ``IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap,
  ``IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123,
  ``IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap,
  -- Outer EP1 Compiled Verifier & 4-Hop LeanTiling2V1 base headlines
  ``Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1,
  ``Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify,
  ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict]

/-- The committed text of the manifest, relative to the repository root. -/
def manifestPath : System.FilePath := "Tests/Fixtures/compiled-ixvm-e2e-closure-manifest.txt"

/-- The SHA-256 digest of the manifest's text (its lines, each followed by a newline). -/
def pinnedDigest : String := "7abc73f37b3818bdac972eef86a4d9256338b77c36908aee91603a8f5b243548"

open Lean Elab Command in
elab "#check_closure_manifest" : command =>
  Ix.Kernel.Audit.ClosureManifest.checkClosureManifest
    roots manifestPath pinnedDigest "IX_COMPILED_IXVM_E2E_CLOSURE_MANIFEST_WRITE"

#check_closure_manifest

end Refine.H3.CompiledIxVMClosureManifest
