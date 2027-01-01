import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterE2E.Core
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterE2E.CompactAndZk
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterE2E.Ep1AndTiling2
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterE2E.ConstructiveNarrow
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterE2E.ShardedAndCatalog
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterE2E.ShippedPerChip

/-!
# Full 3-Stage Compiled IxVM → Aggregation → Outer Compression / Shrinker E2E Soundness
(`Refine.EndToEnd.CompiledIxVMOuterE2E`)

Connects outer STARK compression (`OuterCompact` transparent & hiding/ZK, pinned-VK `--stark-zk`,
`OuterCompiledSound` EP1 compiled verifier, and `LeanTiling2V1` via `OuterTiling2Sound` and
constructive bridge-free `StarkShrinkNarrowRefines`) through recursive aggregation
(`MultiStark::ix_aggr` / `AggrTreePinned` / `Ix.Cert.Aggr.EndToEnd`) down to certified compiled
`IxVM` leaves (`Refine.EndToEnd.CompiledIxVMAggrE2E` & `Ix.Cert.Aggr.CompiledLeaf`) in concrete `VSet.{u}`
(for multi-hop `1..8`-hop and arbitrary `k`-hop outer chains, see `ConstructiveMultiHopE2E`,
`ConstructiveMultiHopAllShapesE2E`, `FrontendMultiHopE2E`, and `CompressWrapMultiHopE2E`):

1. **Section 1 — Shared-Oracle 3-Stage Joint Experiment, Commutation & Union-Bound Arithmetic:**
   - `DLookupInvariant` and oracle log commutation (`prob_congr_log_dlookup`,
     `prob_bind_query_comm`, `prob_bind_comm`), enabling an outer setup (`setupO`) and the inner
     two-key aggregation/IxVM setup (`twoKeySetup`) to share ONE lazily sampled `ByteAns` random
     oracle without circularity;
   - `ThreeStageOuterSpec`, `jointOuterAdv`, `jointInnerAdv`, `threeStageJointExp`,
     `prob_threeStageJoint_outer_le`, `prob_threeStageJoint_inner_le`, and
     `prob_threeStageJoint_union_le`;
   - Exact 124-bit outer discharge (`outerImported_tightBound_bits_124`,
     `outerNoFixed_tightBound_bits_124`, `outerVerify_sound_bits_124`) and union-bound arithmetic
     (`outer124_add_aggr123_le`, `outer123_add_aggr123_le`, `outer123_7_add_aggr123_le`,
     `outer_aggr_concrete_kappa_123`).

2. **Section 2 — Deterministic Outer-to-Inner Mirror & Weak-to-`AggrTree` Bridges:**
   - `outerMirrorLenient_to_pureF_or_collision`: refines `Refine.Outer.OuterMirrorLenientHolds`
     on known verifier claims `cb₀` (`cb₀.size < 2^35`) via `Refine.Outer.knownClaims_of_lenient`
     into `verifyMultiStarkProofPureF` acceptance OR a concrete BLAKE3 collision `cb ≠ cb₀`;
   - `verifyMultiStarkProofPureF_to_pinnedWeak` & `outerMirrorLenient_to_pinnedWeak_of_fuel64`:
     specializes `fuel ≤ 64` via `verifyBatchBytesCoreF_mono` + `verifyMultiStarkProofPureF_64`
     and `WireBridge.verifyBatchBytesPinnedWeak_of_verifyRecursive` into CertiFRI's
     `Pinned.verifyBatchBytesPinnedWeak = true` under `VerifierEntries.streamsFit`,
     `claimsAtMostOneOk`, `decodeKey`, `Pinned.keyOk`, and `programKeyBoundsOk`;
   - Documents the weak-to-strong mirror boundary (`Pinned.verifyBatchBytesPinnedWeak`
     uses `shapeOkWeak` `fun _ => 0` whereas `CompiledIxVMAggrE2E`'s `twoKeyRecSystem` verifies
     the full strong pinned verifier `fixedCheckOf` inside `threeStageJointExp`, yielding
     `CheckedBatch` → `CompiledAggrStepWitness` → `PinnedAcceptedAggrTree` → `AggrDerivation19`).

3. **Section 3 — Closed 3-Stage `OuterCompact` (Transparent & ZK) → `CompiledIxVMAggrE2E` (`VSet.{u}`):**
   - **Transparent (`124` outer + `123` inner → `≤ (workO + workI)/2^123 ≤ max/2^122` + `∑ κ`):**
     `compiled_ixvm_outer_raw_imported_vset_e2e_bits_123_strict_withCap`,
     `compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap`, `_strict`,
     `compiled_ixvm_outer_compact_vset_concrete_kappa_123_strict_withCap`,
     `compiled_ixvm_outer_compact_canonical_vset_bits_123_strict_withCap`;
   - **Hiding / ZK (`123.7` outer + `123` inner → `≤ (workO + workI)/2^123 ≤ max/2^122` + `∑ κ`):**
     `compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap`, `_strict`,
     `compiled_ixvm_outer_zk_vset_concrete_kappa_123_strict_withCap`,
     `compiled_ixvm_outer_zk_canonical_vset_bits_123_strict_withCap`.

4. **Section 4 — EP1 Compiled Verifier (`OuterCompiledSound`) & `LeanTiling2V1` (`OuterTiling2Sound`):**
   - Route D `Ep1Bridge` E2E: `compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap`,
     `compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap`, and
     `compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap`
     (composing `OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1` on BOTH imported and
     no-fixed key branches directly with `CompiledIxVMAggrE2E`);
   - `LeanTiling2V1` (`OuterTiling2Sound`) E2E:
     - Option C (`SingleCircuit`, unguarded): `compiled_ixvm_tiling2_single_outer_vset_e2e_bits_123_strict_withCap`
       and `compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap`;
     - Option B (`MixedCompact`, strict unguarded & guarded): `compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap`
       and `compiled_ixvm_tiling2_mixed_guarded_outer_vset_e2e_bits_123_strict_withCap`;
     - Polymorphic `OuterTiling2SingleMirrorBridge` / `OuterTiling2MixedMirrorBridge` adapters
       (with canonical `.refl` identity bridge), superseded for the shipped narrow shrinker by
       the constructive bridge-free refinement in Section 5C below.

5. **Section 5 — Production Handwritten Aggregator (`Ix.Cert.Aggr.EndToEnd`), `CompiledLeaf`,
   `TopoShardOrdered` Sharded Gluing & Shape-16 `Catalog` Bridges:**
   - Lifts `AggregateSpec.PinnedAcceptedAggrTree` into all four `Ix.Cert.Aggr.EndToEnd` root shapes
     (`CheckEnv`, linked `CheckEnv`, `Catalog`, `DynamicLink` + `EvalSound`, both `WellFounded`
     and `finite_acyclic`);
   - Bridges `Ix.Cert.Aggr.CompiledLeaf` directly into `Ix.Cert.IxVMBridge.ClaimsFor`,
     `(aiurProfile kV).verifyBytesPinnedOf`, `compiledLeafAccepted_sound_driver_strict_withCap`,
     and 3-stage transparent & ZK `TopoShardOrdered` sharded and Shape-16 `Catalog` (`.ixc`)
     capstones across compiled, handwritten (`MultiStark.aggregateProgram`), and fixed-leaf-VK
     (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure`) aggregators.

6. **Section 5B — Pinned-VK `--stark-zk` 3-Stage Capstones & Hiding `LeanTiling2V1` 3-Stage E2E:**
   - Pinned-VK `--stark-zk` (`IXSTARK6` v3) Option C & Option B strict `LeanTiling2V1` E2E plus
     pinned-VK `--stark-zk` sharded `TopoShardOrdered` and Shape-16 `Catalog` capstones across
     both production aggregators.

7. **Section 5C — Constructive, Bridge-Free `LeanTiling2V1` (`MultiStark.StarkShrinkNarrow.recursionProgram`) E2E:**
   - Composes claimed/observed `OuterTiling2{Single,Mixed}SourceObsHolds` directly with
     `Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` (`OuterTiling2NarrowMirrorLenientHolds`),
     eliminating `OuterTiling2{Single,Mixed}MirrorBridge` completely across transparent and
     pinned-VK `--stark-zk` Option C (`SingleCircuit`) and Option B (`MixedCompact`, strict)
     3-stage compiled-IxVM outer E2E headlines.

8. **Section 6 — Mechanical `#guard_msgs` Axiom Audit Fences** on every headline theorem.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only.
-/
