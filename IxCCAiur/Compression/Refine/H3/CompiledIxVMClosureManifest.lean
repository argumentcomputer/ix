import IxCK.Kernel.Audit.ClosureManifest
import IxCCAiur.Compression.Refine.H3.CompiledIxVM128
import IxCCAiur.Compression.Refine.H3.CompiledIxVMAggrE2E
import IxCCAiur.Compression.Refine.H3.CompiledIxVMOuterE2E
import IxCCAiur.Frontend.CompiledEndToEnd
import Ix.Cert.MultiStark.OuterCompiledSound
import Ix.Cert.ProgramBridge.OuterTiling2Sound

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
  -- 3-Stage Outer STARK Compression (Transparent + ZK), EP1 Compiled Verifier, 4-Hop LeanTiling2V1, & CompiledLeaf
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap,
  ``Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap,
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
def pinnedDigest : String := "fd3b42b4fc4434845fb2e46806e296d6eb3e1c7c481888514c2cbe6e14e20dbd"

open Lean Elab Command in
elab "#check_closure_manifest" : command =>
  Ix.Kernel.Audit.ClosureManifest.checkClosureManifest
    roots manifestPath pinnedDigest "IX_COMPILED_IXVM_E2E_CLOSURE_MANIFEST_WRITE"

#check_closure_manifest

end Refine.H3.CompiledIxVMClosureManifest
