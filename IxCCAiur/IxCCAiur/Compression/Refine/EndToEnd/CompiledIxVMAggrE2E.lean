import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E.Core
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E.WireGlue
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E.DriverWithCap
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E.DriverDefaultAndFused
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E.ShippedPerChip

/-!
# Grand Unified Compiled-IxVM-in-Compiled-Aggregation 123-Bit Depth-`d` PCD (`Refine.EndToEnd.CompiledIxVMAggrE2E`)

Replaces the handwritten `Ix.Cert.IxVMBridge.IxVMLink` leaf in `Refine.EndToEnd.CompiledE2E128` with the
certified IxCC-compiled IxVM (`--params-entry` 8-scalar-field ABI,
`IxCCAiur.IxVM.CompiledEndToEnd` & `IxCCAiur.IxVM.CompiledDriverBridge`) inside the exact
two-key depth-`d` 123-bit PCD machinery (`twoKeyRecSystem`, `twoKeySetup`, `twoKeyLoad`,
`ChildKnowledgeAfter`, `twoKeyTightErr_bits_123`):

1. **Compiled-IxVM Leaf Bridge (`LeafFactsWithCap`, `VmChildStatementWithCap`, `CompiledIxVMLeafValid`,
   `compiled_ixvm_leaf_sound`, `IxVMVSetLeafConclusion`):**
   - Connects accepted compiled-IxVM batches (`CompiledIxVMLeafBatchWithCap`, `LeafFactsWithCap` /
     `LeafFacts`, `VmChildStatementWithCap` / `VmChildStatement`) for both `CertifiedIxVMLinkedBelow`
     and direct `Driver.frontCertified` + `Driver.linkTypedWithEnv` + `strictOk = true` +
     `CertifiedBindings23Cert` (BOTH default `rowCap = 2^39` AND parametric `rowCap ≤ 2^39`) directly
     into:
     - `IxVMCompiledConclusion V d` (arbitrary `[Ix.Kernel.SetTheory V]`), and
     - Concrete `VSet.{u}` under `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`: non-empty model existence
       and consistency (`Nonempty (Ix.Kernel.Model VSet.{u} env) ∧ Ix.Kernel.Consistent env`) for
       self-contained `Check`, `CheckEnv`, and `Binding` claims, plus pure 3-way run-hashed BLAKE3
       collisions for `False`-typed `Check` (`IxVMNoFalseRunCollision`) AND `CheckEnv`
       (`AxiomsTreeSemantics.verify_checkEnv_no_False_runHashed_anyAdvice`, ZERO
       `ModelAdviceRemapsAddr` escape).

2. **Grand Unified Compiled-IxVM-in-Aggregation 123-Bit Depth-`d` PCD Headlines:**
   - **Track 1 (`CertifiedIxVMLinkedBelow`, ZERO handwritten `IxVMLink`, ZERO `hDepth`):**
     - `compiled_ixvm_aggr_pcd_depth_bits_123_withCap` (parametric `rowCap ≤ 2^39`),
     - `compiled_ixvm_aggr_pcd_depth_bits_123` (default `2^39`, directly over `VmChildStatement`).
   - **Track 2 (Direct `Driver.frontCertified` + `Driver.linkTypedWithEnv` + `strictOk` +
     `CertifiedBindings23Cert`, ZERO `hDepth`/`hbud`/`hentries`/`hEntryTransfer`/`IxVMLink`,
     plus automatic `Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)`):**
     - `compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap` and
       `compiled_ixvm_driver_aggr_e2e_bits_123_strict`.
   - **Track 3 (Concrete `VSet.{u}` Consistency & Pure 3-Way `Check` + `CheckEnv` `no-False`):**
     - `compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap` and
       `compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict`.
   - **Track 4 (Concrete-`κ` and Fixed-Budget `2^60` / `2^80` Corollaries):**
     - `compiled_ixvm_aggr_pcd_depth_concrete_kappa_123`,
     - `compiled_ixvm_driver_aggr_e2e_concrete_kappa_123_strict` (`_withCap`),
     - `compiled_ixvm_driver_aggr_VSet_concrete_kappa_123_strict` (`_withCap`).
   - **Track 5 (Canonical-Decoder 19-Shape Instantiation, ZERO Global BLAKE3 Injectivity):**
     - `compiled_ixvm_aggr_canonical_bits_123` (`_withCap`),
     - `compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict` (`_withCap`).
   - **Track 6 (Full Two-Run `Binding + Check/CheckEnv` `no-False`, `CompiledLeaf` + `PartitionGlue` /
     `TopoShardOrdered` Sharded Gluing, Production Aggregators, & All Remaining Root Shapes):**
     - Full two-run `compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict` (`_withCap`),
     - Sharded gluing & `CompiledLeaf` + `hCoh`-free `TopoShardOrdered` headlines across compiled,
       handwritten (`MultiStark.aggregateProgram`), and fixed-leaf-VK
       (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure`) aggregators,
     - Shape-16 `Catalog` (`.ixc`), Shape-17 `DynamicLink` (DLCs: `EvalSound` & `PropSound`), and
       Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` 123-bit PCD headlines (`Section 5` & `Section 6`).

All headline theorems use strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

