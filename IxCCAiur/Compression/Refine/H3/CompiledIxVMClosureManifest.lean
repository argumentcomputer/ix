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
import IxCCAiur.Compression.Refine.H3.CompiledIxVMShippedOuterQrom
import IxCCAiur.Compression.Refine.H3.CompiledIxVMOuterExtract
import IxCCAiur.Compression.Refine.H3.NonVacuityWitnesses
import IxCCAiur.Compression.WireBridge.Row11BufferBound
import IxCCAiur.Frontend.CompiledEndToEnd
import IxCCAiur.Sq8PartitionCoherence
import IxCCAiur.Sq8IxVMCert
import IxCCAiur.Sq8ConcreteArtifactWitness
import IxCCAiur.BidirectionalClaim
import Ix.Cert.MultiStark.OuterCompiledSound
import Ix.Cert.MultiStark.BatchLogDeg23
import Ix.Cert.ProgramBridge.OuterTiling2Sound
import Ix.Cert.Aggr.HandwrittenAggrPcd

/-! # Definitional closure of the compiled IxVM end-to-end statements, pinned (214 roots)

Pins the full definitional closure (every definition, inductive, constructor, recursor, and
statement type — excluding theorem proofs) of the 214 compiled-IxVM end-to-end headline roots across:
* `Refine.H3.CompiledIxVM128` (124-bit single-run and 123-bit two-run compiled IxVM `VSet`
  soundness & `no-False` headlines, default `2^39` and parametric `rowCap ≤ 2^39`),
* `Refine.H3.CompiledIxVMAggrE2E` (123-bit depth-`d` compiled-IxVM-in-aggregation PCD
  soundness, full two-run `Binding + Check/CheckEnv` `no-False`, concrete
  `Ix.Cert.Aggr.CompiledLeaf` + `PartitionGlue` / `TopoShardOrdered` sharded multi-leaf gluing,
  handwritten & fixed-leaf-VK production aggregators, and Shape-16 `Catalog` / Shape-17
  `DynamicLink` / Shape-18 `LinkedCheckEnv` headlines),
* `Refine.H3.CompiledIxVMOuterE2E` (3-stage Outer STARK compression [transparent, `--stark-zk`,
  and pinned-VK `--stark-zk`], EP1 compiled verifier, `LeanTiling2V1` Options B & C including
  constructive bridge-free narrow `LeanTiling2V1` E2E, `CompiledLeaf`, and `Catalog`),
* `Refine.Outer.{StarkShrinkNarrowRefines,StarkShrinkNarrowCompressWrapRefines,StarkShrinkNarrowFixedHopRefines}`
  (constructive narrow-tiling multi-arity refinements for `MultiStark::verify_multi_stark_proof`,
  `CompressWrap::verify_root`, `FixedHop::verify_root`, and `FixedHop::verify_pinned`),
* `Refine.H3.{FrontendOuterE2E,FrontendTiling2E2E,FrontendMultiHopE2E}` (4-stage
  Frontend `verifyElabIxonLitePure` → `IxonLite` → Compiled `IxVM` → Aggregation → Outer STARK
  E2E, including constructive bridge-free single-hop and multi-hop up to 8-hop `LeanTiling2V1`
  across all four production root shapes),
* `Refine.H3.{ConstructiveMultiHopE2E,ConstructiveMultiHopAllShapesE2E,CompressWrapMultiHopE2E,ShippedCompressWrapMultiHopE2E}`
  (arbitrary `k`-hop, 4-hop, and 8-hop [`maxAiurHops = 8`] constructive bridge-free
  `LeanTiling2V1` and `"ix/compress-wrap/v1\0"` `CompressWrap`/`FixedHop` 3- and 4-stage E2E
  across all four production root shapes),
* `Refine.H3.{CompiledIxVMDlcOuterE2E,CompiledIxVMDlcWitness}` (3- and 4-stage Shape-17
  `DynamicLink` & Shape-18 `LinkedCheckEnv` outer E2E, plus concrete non-vacuous `Sq8FibCert` /
  `K1.fib` Shape-17 DLC witness closed E2E capstones),
* `Refine.H3.{CompiledIxVMQrom,CompiledIxVMOuterQrom,CompiledIxVMFullQrom,CompiledIxVMShippedOuterQrom}`
  (post-quantum standard-QRO single-circuit, multi-circuit EP1/Aggr/Frontend, zero-loss
  `ShardedTopo`, 4-circuit `Frontend + IxVM + Aggr + EP1`, explicit `no-False`, explicit-chain
  8-hop QROM, and shipped 1-shard transparent `OuterCompact` & hiding `--stark-zk`
  `OuterZkCompact` single-hop + `Frontend` + 8-hop QROM at 61.5b/64.0b),
* `Refine.H3.CompiledIxVMOuterExtract` (single-final-proof outer-to-inner recursive knowledge
  extraction for single-hop transparent & `--stark-zk` and shipped 8-hop / all-shapes),
* `Refine.H3.NonVacuityWitnesses` (live rotated Stage 2 pin parity & kernel-checked `Nonempty`
  inhabitation / anti-vacuity witnesses covering all 28 manifest families),
* `IxCC.AiurBackend.{Sq8PartitionCoherence,BidirectionalClaim,Sq8IxVMCert,Sq8ConcreteArtifactWitness}`
  (including concrete `by decide` `s6PureVerifyCertManifest` pin witnesses for `s6Slope63` and
  `s6Blake3Linear`),
* `WireBridge.Row11` (all 4 Row-11 BLAKE3 challenger-buffer bounds & `ChildWeak` `MAX_BATCH_ROWS`
  bridge),
* `Ix.Cert.Aggr.HandwrittenAggrPcd` (strict and `PinnedWeak` 123-bit PCD capstones for both
  handwritten and fixed-leaf-VK aggregators),
* `IxCCAiur.Frontend.CompiledEndToEnd`,
* `Ix.Cert.MultiStark.{OuterCompiled,BatchLogDeg23}` (including unconditional 64.0b
  `BatchLogDegLE 23` verifier gate & fixed-keygen QROM headline), and `Ix.Cert.ProgramBridge`.

Updating it (only with a reviewed change to the statements or the definitions they name):
build this module with `IX_COMPILED_IXVM_E2E_CLOSURE_MANIFEST_WRITE` set to the absolute path
of `Tests/Fixtures/compiled-ixvm-e2e-closure-manifest.txt`, then update `pinnedDigest` below
with the reported SHA-256 digest and commit both.
-/

set_option autoImplicit false

namespace Refine.H3.CompiledIxVMClosureManifest

/-- All 214 compiled-IxVM E2E headline roots (124/123-bit leaf, aggregation PCD & sharded gluing,
3-stage outer STARK/EP1/constructive `LeanTiling2V1`, narrow `CompressWrap`/`FixedHop` refinements
with kernel-checked table typing, multi-hop up to 8-hop including concrete `NarrowCW`/`NarrowFixedHop`
wired shipped capstones, single-final-proof outer-to-inner recursive extraction, 4-stage Frontend
E2E, concrete `Sq8FibCert` DLC & `s6PureVerifyCertManifest` pin capstones, Row-11 challenger-buffer
bounds, `PinnedWeak` 123-bit PCD, unconditional `BatchLogDegLE 23` 64.0b QROM, and post-quantum
standard-QRO stack with shipped 1-shard transparent `OuterCompact`, hiding `--stark-zk`
`OuterZkCompact`, and `Ep1V6Tiling2{Single,Mixed}` / `Ep1V6OuterRec` shapes). -/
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
  -- 3-Stage Outer STARK Compression (Transparent + ZK), EP1 Compiled Verifier, LeanTiling2V1, & CompiledLeaf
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
  -- Constructive Bridge-Free Multi-Hop (k-hop, 4-hop, 8-hop MAX_AIUR_HOPS = 8) LeanTiling2V1 E2E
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
  -- 4-Stage Constructive Bridge-Free Multi-Hop (8-hop) Frontend -> All 4 Shapes E2E
  ``Refine.H3.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap,
  ``Refine.H3.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  -- 3-Stage Constructive Bridge-Free Multi-Hop (8-hop) All-Shapes E2E
  ``Refine.H3.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  -- Post-Quantum Standard-QRO Multi-Circuit EP1 Outer / Aggr / Frontend / All-Shapes E2E
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap,
  -- Shipped CompressWrap & FixedHop Narrow Refinements
  ``Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient,
  ``Refine.Outer.verify_root_compressWrap_narrow_prepared_strict64,
  ``Refine.Outer.outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient,
  ``Refine.Outer.NarrowFixedHop.tablesChecked,
  ``Refine.Outer.NarrowFixedHop.Matches.source_eq,
  ``Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient,
  ``Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64,
  ``Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient,
  ``Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64,
  ``Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient,
  -- Full-Stack Single-QRO: ShardedTopo, 4-Circuit Frontend+IxVM+Aggr+EP1, no-False, & 8-Hop QROM
  ``Refine.H3.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap,
  ``Refine.H3.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap,
  -- Concrete Non-Vacuous Shape-17 DLC Witness (Sq8FibCert / K1.fib) Closed E2E Capstones
  ``Refine.H3.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap,
  -- CompressWrap Multi-Hop ("ix/compress-wrap/v1\0") Chaining & 3-/4-Stage All-Shapes E2E
  ``Refine.H3.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_of_hopPins,
  ``Refine.H3.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64,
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
  ``Refine.H3.CompressWrapMultiHopE2E.compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap,
  -- Shipped 1-Shard Transparent OuterCompact & Hiding --stark-zk OuterZkCompact Standard-QRO (Wave 15, P1-4)
  ``Refine.H3.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap,
  ``Refine.H3.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap,
  ``Refine.H3.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap,
  ``Refine.H3.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap,
  ``Refine.H3.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap,
  ``Refine.H3.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap,
  ``Refine.H3.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap,
  ``Refine.H3.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap,
  -- Single-Final-Proof Outer-to-Inner Recursive Knowledge Extraction (Wave 15, P1-3a)
  ``Refine.H3.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e,
  ``Refine.H3.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_fixed_ixvm_aggr_vset_no_False_e2e,
  ``Refine.H3.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_handwritten_aggr_vset_no_False_e2e,
  ``Refine.H3.CompiledIxVMOuterExtract.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e,
  ``Refine.H3.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e,
  ``Refine.H3.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e,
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
  -- Square 8 (TopoShardOrdered, BidirectionalClaim, Sq8IxVMCert, Concrete Pin Witnesses) & HandwrittenAggrPcd
  ``IxCC.AiurBackend.Sq8PartitionCoherence.partitionOrderedCoherent_of_topoOrdered,
  ``IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_package_VSet,
  ``IxCC.AiurBackend.Sq8IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet,
  ``IxCC.AiurBackend.Sq8ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63,
  ``IxCC.AiurBackend.Sq8ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear,
  ``Ix.Cert.Aggr.HandwrittenAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_bits_123,
  ``Ix.Cert.Aggr.HandwrittenAggrPcd.handwritten_aggr_compiledIxVM_pcd_depth_weak_bits_123,
  ``Ix.Cert.Aggr.HandwrittenAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_weak_bits_123,
  -- Row-11 Challenger-Buffer Bounds & ChildWeak Row-Bound Bridge (Wave 15)
  ``WireBridge.Row11.row11_and_restDerivedBQ_weak_of_root_wireSizes,
  ``WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_rowBound,
  -- Frontend -> IxonLite -> Compiled IxVM E2E
  ``IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124,
  ``IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap,
  ``IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123,
  ``IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap,
  -- Outer EP1 Compiled Verifier, Unconditional 64.0b BatchLogDegLE 23 Gate, & LeanTiling2V1 base headlines
  ``Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1,
  ``Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_sound,
  ``Ix.Cert.MultiStark.BatchLogDeg23.ixVm2p23_4096sh_logDeg23_fixedKeygenBase_stdQro64_uncond,
  ``Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify,
  ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict,
  -- Live Rotated Stage 2 Pin Parity & Kernel-Checked Non-Vacuity Witnesses (All 28 Families)
  ``Refine.H3.NonVacuityWitnesses.liveIxvmCPinConstants_parity_ok,
  ``Refine.H3.NonVacuityWitnesses.nonempty_livePinParity_and_sq8ConcreteArtifactWitness,
  ``Refine.H3.NonVacuityWitnesses.nonempty_certifiedBindings22_subset_and_compiledIxVM128,
  ``Refine.H3.NonVacuityWitnesses.nonempty_compiledIxVMAggrE2E_rootLinked_and_handwrittenAggrPcd,
  ``Refine.H3.NonVacuityWitnesses.nonempty_compiledIxVMOuterE2E_and_outerRefinements,
  ``Refine.H3.NonVacuityWitnesses.nonempty_frontendEndToEnd_outer_tiling2_multiHop,
  ``Refine.H3.NonVacuityWitnesses.nonempty_constructiveMultiHop_and_allShapes,
  ``Refine.H3.NonVacuityWitnesses.nonempty_compressWrap_and_shippedMultiHop_with_keyRowWeightsMirrorOk,
  ``Refine.H3.NonVacuityWitnesses.nonempty_dlcOuterE2E_and_fibDlcWitness,
  ``Refine.H3.NonVacuityWitnesses.nonempty_outerExtract_finding49_keyAndPinBinding,
  ``Refine.H3.NonVacuityWitnesses.nonempty_qrom_stack_and_batchLogDeg23,
  ``Refine.H3.NonVacuityWitnesses.nonempty_sq8Coherence_bidirectionalClaim_and_row11
]

/-- The committed text of the manifest, relative to the repository root. -/
def manifestPath : System.FilePath := "Tests/Fixtures/compiled-ixvm-e2e-closure-manifest.txt"

/-- The SHA-256 digest of the manifest's text (its lines, each followed by a newline). -/
def pinnedDigest : String := "09f51f9ce95e554ffe05ed78a66f7a1e2bde756ca29cc488b54f9752d1388c4a"

open Lean Elab Command in
elab "#check_roots_axioms" : command => do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for r in roots do
    let axs ← Lean.collectAxioms r
    for a in axs do
      unless allowed.contains a do
        throwError "unexpected axiom {a} in {r} (axioms: {axs.toList})"

#check_roots_axioms

open Lean Elab Command in
elab "#check_closure_manifest" : command =>
  Ix.Kernel.Audit.ClosureManifest.checkClosureManifest
    roots manifestPath pinnedDigest "IX_COMPILED_IXVM_E2E_CLOSURE_MANIFEST_WRITE"

#check_closure_manifest

end Refine.H3.CompiledIxVMClosureManifest
