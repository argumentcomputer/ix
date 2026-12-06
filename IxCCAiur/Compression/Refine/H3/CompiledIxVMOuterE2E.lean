import IxCCAiur.Compression.Refine.H3.CompiledIxVMAggrE2E
import IxCCAiur.Compression.Refine.Outer.EntryH2
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowRefines
import IxCCAiur.Compression.Refine.Lenient.Mono
import Ix.Cert.MultiStark.OuterSound
import Ix.Cert.MultiStark.OuterZkSound
import Ix.Cert.MultiStark.OuterCompiledSound
import Ix.Cert.ProgramBridge.OuterSourceSound
import Ix.Cert.ProgramBridge.OuterZkSourceSound
import Ix.Cert.ProgramBridge.OuterTiling2Sound
import Ix.Cert.Aggr.CompiledLeaf
import Ix.Cert.Aggr.HandwrittenAggrPcd
import IxCCAiur.Sq8PartitionCoherence

/-!
# Full 3-Stage Compiled IxVM → Aggregation → Outer Compression / Shrinker E2E Soundness
(`Refine.H3.CompiledIxVMOuterE2E`)

Closes P0-2 by connecting outer STARK compression (`OuterCompact` transparent & hiding/ZK,
`OuterCompiledSound` EP1 compiled verifier, and 4-hop `LeanTiling2V1` via `OuterTiling2Sound`)
through recursive aggregation (`MultiStark::ix_aggr` / `AggrTreePinned` / `Ix.Cert.Aggr.EndToEnd`)
down to certified compiled `IxVM` leaves (`Refine.H3.CompiledIxVMAggrE2E` & `Ix.Cert.Aggr.CompiledLeaf`)
in concrete `VSet.{u}`:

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
   - Transparently documents the weak-to-strong mirror boundary (`Pinned.verifyBatchBytesPinnedWeak`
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

4. **Section 4 — EP1 Compiled Verifier (`OuterCompiledSound`) & 4-Hop `LeanTiling2V1` (`OuterTiling2Sound`):**
   - Route D `Ep1Bridge` E2E: `compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap`
     (composing `OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1` on BOTH imported and
     no-fixed key branches directly with `CompiledIxVMAggrE2E`);
   - 4-Hop `LeanTiling2V1` (`OuterTiling2Sound`) E2E:
     - Option C (`SingleCircuit`, unguarded!): `compiled_ixvm_tiling2_single_outer_vset_e2e_bits_123_strict_withCap`
       and `compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap`;
     - Option B (`MixedCompact`, strict unguarded & guarded!): `compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap`
       and `compiled_ixvm_tiling2_mixed_guarded_outer_vset_e2e_bits_123_strict_withCap`;
     - Explicit `OuterTiling2SingleMirrorBridge` / `OuterTiling2MixedMirrorBridge` lifting `EvalFn`
       / `OuterTiling2*SourceHolds` into `OuterMirrorLenientHolds` → `verifyBatchBytesPinnedWeak`
       (`outerTiling2SingleMirrorBridge_to_pinnedWeak_of_fuel64`), with canonical identity bridge
       `.refl` and transparent documentation of the `StarkShrinkNarrow` mirror boundary.

5. **Section 5 — Production Handwritten Aggregator (`Ix.Cert.Aggr.EndToEnd`) & `CompiledLeaf` Bridges:**
   - Lifts `AggregateSpec.PinnedAcceptedAggrTree` into all four `Ix.Cert.Aggr.EndToEnd` root shapes
     (`CheckEnv`, linked `CheckEnv`, `Catalog`, `DynamicLink` + `EvalSound`, both `WellFounded`
     and `finite_acyclic`);
   - Bridges `Ix.Cert.Aggr.CompiledLeaf` (`compiledLeafClaimWords`, `CompiledLeafAccepted`,
     `RunHashedCollision`, `compiledLeafShardedAggrSemantics`) directly into
     `Ix.Cert.IxVMBridge.ClaimsFor`, `(aiurProfile kV).verifyBytesPinnedOf`,
     `compiledLeafAccepted_sound_driver_strict_withCap`, `compiledLeaf_pinnedAggrTree_sharded_model`,
     and `compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap`.

6. **Section 6 — Mechanical `#guard_msgs` Axiom Audit Fences** on every headline theorem.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace Refine.H3.CompiledIxVMOuterE2E

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open CertiFri CertiFri.P3 CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.Exec CertiFri.Exec.Stark CertiFri.Stark
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.VerifyBytesCompactSingle
open CertiFri.P3.VerifyBytesZkKeyed CertiFri.P3.VerifyBytesZkSingleSound
open CertiFri.P3.VerifyBytesZkSingleKeyed CertiFri.P3.CompactZkTransfer
open CertiFri.P3.TranscriptSim CertiFri.P3.TightBound
open CertiFri.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch
   compactSingleOf decodeKey_encodeKey)
open CertiFri.P3.ByteFaithful (ZkSingleAttempt)
open CertiFri.P3.VerifyBytesPinnedImported (keyWith_eq_self)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.OuterCompiled
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStarkRefinement (packDigest8 address_blake3Pure_size packDigest8_inj)
open WireBridge (digest8OfWords)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor claimFp batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open IxCC.AiurBackend.CompiledVerifierIngress (CheckedBatch DigestLink)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.Sq5BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (CertifiedIxVMLinkedBelow effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (IxVMCompiledConclusion rootChecksFields8B)
open Refine.Lenient (verifyMultiStarkProofPureF verifyMultiStarkProofPureF_64)
open Refine.Outer
  (RecursionEntryMirrorLenient OuterMirrorLenientHolds outerMirrorLenientHolds_of_source
   knownClaims_of_lenient outerVerify_source_sound_closed outerVerify_zk_source_sound_closed
   outerVerify_zk_source_sound_bits_123_7_closed outerVerify_zk_source_sound_bits_123_closed
   verifyMultiStarkProofWithFloorF_eq_one_iff)
open Refine.H3.CompiledPcd
  (CompiledAggrEntrySound CompiledAggrStepWitness CompiledAggrWitnessedRel)
open Refine.H3.CompiledE2E128
  (aiurProfile_shards_le depth_budget_of_bits_123 compiled_aggr_pcd_depth_concrete_kappa_123)
open Refine.H3.CompiledIxVMAggrE2E

universe u

/-! ## Section 1: Shared-Oracle `OracleComp` Commutation, 3-Stage Joint Experiment, & 122–124-Bit Union Bounds -/

section OracleCommutation

variable {X : Type*} {Y : X → Type*} [DecidableEq X]

/-- Log-lookup equivalence (`dlookup` agreement at every query). -/
def LookupEq (l₁ l₂ : Log Y) : Prop :=
  ∀ x, l₁.dlookup x = l₂.dlookup x

theorem LookupEq.refl (l : Log Y) : LookupEq l l := fun _ => rfl

theorem LookupEq.append_single {l₁ l₂ : Log Y} (h : LookupEq l₁ l₂) (x : X) (y : Y x) :
    LookupEq (l₁ ++ [⟨x, y⟩]) (l₂ ++ [⟨x, y⟩]) := by
  intro z
  simp only [List.dlookup_append, h z]

theorem LookupEq.append_swap_ne {l : Log Y} {x y : X} (hne : x ≠ y) (vx : Y x) (vy : Y y) :
    LookupEq ((l ++ [⟨x, vx⟩]) ++ [⟨y, vy⟩]) ((l ++ [⟨y, vy⟩]) ++ [⟨x, vx⟩]) := by
  intro z
  simp only [List.append_assoc, List.dlookup_append]
  cases h : l.dlookup z with
  | some w => simp only [Option.some_or]
  | none =>
    simp only [Option.none_or]
    by_cases hzx : z = x
    · subst hzx
      rw [List.dlookup_cons_eq _ _ vx, List.dlookup_cons_ne _ _ hne,
        List.dlookup_nil, Option.some_or, Option.none_or]
    · by_cases hzy : z = y
      · subst hzy
        rw [List.dlookup_cons_ne _ _ hzx, List.dlookup_cons_eq _ _ vy,
          List.dlookup_nil, Option.none_or, Option.some_or]
      · rw [List.dlookup_cons_ne _ _ hzx, List.dlookup_cons_ne _ _ hzy]

/-- Function `f` on `(α, Log Y)` depends on the log only via `dlookup`. -/
def ExpectLookupInvariant {α : Type*} (f : α → Log Y → ℝ) : Prop :=
  ∀ a l₁ l₂, LookupEq l₁ l₂ → f a l₁ = f a l₂

/-- Event `E` on `(α, Log Y)` depends on the log only via `dlookup`. -/
def DLookupInvariant {α : Type*} (E : α → Log Y → Prop) : Prop :=
  ∀ a l₁ l₂, LookupEq l₁ l₂ → (E a l₁ ↔ E a l₂)

theorem expectLookupInvariant_of_dlookupInvariant {α : Type*} {E : α → Log Y → Prop}
    (hE : DLookupInvariant E) :
    ExpectLookupInvariant (fun a l => @ite ℝ (E a l) (Classical.propDecidable (E a l)) 1 0) := by
  intro a l₁ l₂ hl
  by_cases h : E a l₁
  · have h2 : E a l₂ := (hE a l₁ l₂ hl).mp h
    simp [h, h2]
  · have h2 : ¬ E a l₂ := fun hh => h ((hE a l₁ l₂ hl).mpr hh)
    simp [h, h2]

section ProbComm
variable [∀ x, Fintype (Y x)]

/-- Expectation of a `dlookup`-invariant integrand is unchanged across `LookupEq` logs. -/
theorem expect_congr_log_dlookup {α : Type*} {f : α → Log Y → ℝ}
    (hf : ExpectLookupInvariant f) (c : OracleComp Y α) {l₁ l₂ : Log Y} (h : LookupEq l₁ l₂) :
    expect f c l₁ = expect f c l₂ := by
  induction c generalizing l₁ l₂ with
  | pure a => exact hf a l₁ l₂ h
  | queryBind x k ih =>
    have hx := h x
    cases hl₁ : l₁.dlookup x with
    | some y =>
      have hl₂ : l₂.dlookup x = some y := hx.symm.trans hl₁
      rw [expect_queryBind_of_lookup hl₁, expect_queryBind_of_lookup hl₂]
      exact ih y h
    | none =>
      have hl₂ : l₂.dlookup x = none := hx.symm.trans hl₁
      rw [expect_queryBind_of_fresh hl₁, expect_queryBind_of_fresh hl₂]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ih y (h.append_single x y)

/-- Probability of a `dlookup`-invariant event is unchanged across `LookupEq` logs. -/
theorem prob_congr_log_dlookup {α : Type*} {E : α → Log Y → Prop}
    (hE : DLookupInvariant E) (c : OracleComp Y α) {l₁ l₂ : Log Y} (h : LookupEq l₁ l₂) :
    prob E c l₁ = prob E c l₂ :=
  expect_congr_log_dlookup (expectLookupInvariant_of_dlookupInvariant hE) c h

/-- Binding a query already present in the initial log returns the logged value cleanly across any
preceding computation `c`. -/
theorem expect_bind_query_of_dlookup {α γ : Type*} {f : γ → Log Y → ℝ}
    (c : OracleComp Y α) {y : X} {vy : Y y} (g : α → Y y → OracleComp Y γ)
    {l : Log Y} (hl : l.dlookup y = some vy) :
    expect f (c.bind fun a => (query y).bind fun v => g a v) l =
      expect f (c.bind fun a => g a vy) l := by
  induction c generalizing l with
  | pure a =>
    simp only [pure_bind, query_bind]
    rw [expect_queryBind_of_lookup hl]
  | queryBind x k ih =>
    rw [queryBind_bind, queryBind_bind]
    cases hx : l.dlookup x with
    | some u =>
      rw [expect_queryBind_of_lookup hx, expect_queryBind_of_lookup hx]
      exact ih u hl
    | none =>
      rw [expect_queryBind_of_fresh hx, expect_queryBind_of_fresh hx]
      congr 1
      refine Finset.sum_congr rfl fun u _ =>
        ih u (dlookup_of_prefix hl (List.prefix_append l _))

/-- Single-query commutation past an arbitrary oracle computation `c₁` when `f` is `dlookup`-invariant. -/
theorem expect_bind_query_comm {α γ : Type*} {f : γ → Log Y → ℝ}
    (hf : ExpectLookupInvariant f) (c₁ : OracleComp Y α) (y : X)
    (g : α → Y y → OracleComp Y γ) (l : Log Y) :
    expect f (c₁.bind fun a => (query y).bind fun v => g a v) l =
      expect f ((query y).bind fun v => c₁.bind fun a => g a v) l := by
  induction c₁ generalizing l with
  | pure a => rfl
  | queryBind x k ih =>
    cases hy : l.dlookup y with
    | some vy =>
      rw [expect_bind_query_of_dlookup (.queryBind x k) g hy]
      rw [query_bind, expect_queryBind_of_lookup hy]
    | none =>
      cases hx : l.dlookup x with
      | some u =>
        rw [queryBind_bind, expect_queryBind_of_lookup hx, ih u l]
        rw [query_bind, expect_queryBind_of_fresh hy, query_bind, expect_queryBind_of_fresh hy]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [queryBind_bind, expect_queryBind_of_lookup (dlookup_of_prefix hx (List.prefix_append l _))]
      | none =>
        by_cases hxy : x = y
        · subst hxy
          rw [queryBind_bind, expect_queryBind_of_fresh hx, query_bind, expect_queryBind_of_fresh hy]
          congr 1
          refine Finset.sum_congr rfl fun u _ => ?_
          have hxu : (l ++ [(⟨x, u⟩ : Sigma Y)]).dlookup x = some u := by
            rw [List.dlookup_append, hx, Option.none_or, List.dlookup_cons_eq _ _ u]
          rw [expect_bind_query_of_dlookup (k u) g hxu, queryBind_bind, expect_queryBind_of_lookup hxu]
        · rw [queryBind_bind, expect_queryBind_of_fresh hx, query_bind, expect_queryBind_of_fresh hy]
          have hSwap1 :
              (∑ u : Y x, expect f ((k u).bind fun a => (query y).bind fun v => g a v)
                (l ++ [(⟨x, u⟩ : Sigma Y)])) /
                (Fintype.card (Y x) : ℝ) =
              (∑ u : Y x, (∑ v : Y y, expect f ((k u).bind fun a => g a v)
                ((l ++ [(⟨x, u⟩ : Sigma Y)]) ++ [(⟨y, v⟩ : Sigma Y)])) /
                  (Fintype.card (Y y) : ℝ)) /
                (Fintype.card (Y x) : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [ih u (l ++ [(⟨x, u⟩ : Sigma Y)])]
            have hly : (l ++ [(⟨x, u⟩ : Sigma Y)]).dlookup y = none := by
              rw [List.dlookup_append, hy, Option.none_or,
                List.dlookup_cons_ne _ _ (Ne.symm hxy), List.dlookup_nil]
            rw [query_bind, expect_queryBind_of_fresh hly]
          have hSwap2 :
              (∑ v : Y y, expect f ((queryBind x k).bind fun a => g a v)
                (l ++ [(⟨y, v⟩ : Sigma Y)])) /
                (Fintype.card (Y y) : ℝ) =
              (∑ v : Y y, (∑ u : Y x, expect f ((k u).bind fun a => g a v)
                ((l ++ [(⟨y, v⟩ : Sigma Y)]) ++ [(⟨x, u⟩ : Sigma Y)])) /
                  (Fintype.card (Y x) : ℝ)) /
                (Fintype.card (Y y) : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun v _ => ?_
            have hlx : (l ++ [(⟨y, v⟩ : Sigma Y)]).dlookup x = none := by
              rw [List.dlookup_append, hx, Option.none_or,
                List.dlookup_cons_ne _ _ hxy, List.dlookup_nil]
            rw [queryBind_bind, expect_queryBind_of_fresh hlx]
          rw [hSwap1, hSwap2]
          simp only [← Finset.sum_div, div_div]
          rw [mul_comm (Fintype.card (Y y) : ℝ) (Fintype.card (Y x) : ℝ), Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
          exact expect_congr_log_dlookup hf _ (LookupEq.append_swap_ne hxy u v)

/-- Arbitrary independent computation commutation for `dlookup`-invariant expectations. -/
theorem expect_bind_comm {α β γ : Type*} {f : γ → Log Y → ℝ}
    (hf : ExpectLookupInvariant f) (c₁ : OracleComp Y α) (c₂ : OracleComp Y β)
    (g : α → β → OracleComp Y γ) (l : Log Y) :
    expect f (c₁.bind fun a => c₂.bind fun b => g a b) l =
      expect f (c₂.bind fun b => c₁.bind fun a => g a b) l := by
  induction c₂ generalizing l with
  | pure b => simp only [pure_bind]
  | queryBind y k ih =>
    have hq : OracleComp.queryBind y k = (query y).bind k := rfl
    rw [hq]
    have hL : (c₁.bind fun a => ((query y).bind k).bind (g a)) =
        c₁.bind fun a => (query y).bind fun v => (k v).bind (g a) := by
      simp only [bind_assoc]
    have hR : ((query y).bind k).bind (fun b => c₁.bind fun a => g a b) =
        (query y).bind fun v => (k v).bind fun b => c₁.bind fun a => g a b :=
      bind_assoc _ _ _
    rw [hL, hR, expect_bind_query_comm hf c₁ y (fun a v => (k v).bind (g a)) l]
    rw [expect_bind, expect_bind]
    refine expect_congr_of_outcome fun v l' _ => ih v l'

/-- Arbitrary independent computation commutation for `dlookup`-invariant events. -/
theorem prob_bind_comm {α β γ : Type*} {E : γ → Log Y → Prop}
    (hE : DLookupInvariant E) (c₁ : OracleComp Y α) (c₂ : OracleComp Y β)
    (g : α → β → OracleComp Y γ) (l : Log Y) :
    prob E (c₁.bind fun a => c₂.bind fun b => g a b) l =
      prob E (c₂.bind fun b => c₁.bind fun a => g a b) l :=
  expect_bind_comm (expectLookupInvariant_of_dlookupInvariant hE) c₁ c₂ g l

end ProbComm
end OracleCommutation

/-! ## Shared-Oracle 3-Stage Joint Experiment & Marginal Reductions -/

/-- Abstract interface of an outer byte-level verifier sharing the `ByteAns` random oracle with an
inner recursive tree experiment (`twoKeySetup` / `twoKeyRecSystem`). -/
structure ThreeStageOuterSpec (KO AttO : Type) where
  setupO : OracleComp ByteAns KO
  queryBoundSetupO : ℕ
  setupO_queryBound : setupO.QueryBound queryBoundSetupO
  vkBytesO : KO → ByteArray
  attemptO : KO → ByteArray × ByteArray → AttO
  verifyO : AttO → OracleComp ByteAns Bool
  queryBoundVerifyO : ℕ
  verifyO_queryBound : ∀ att, (verifyO att).QueryBound queryBoundVerifyO
  OuterAccepts : KO → ByteArray × ByteArray → Log ByteAns → Prop
  outerAccepts_dlookup : ∀ ko cp, DLookupInvariant (fun (_ : Unit) l => OuterAccepts ko cp l)
  outerAccepts_prefix_anti : ∀ {ko cp l₁ l₂}, l₁ <+: l₂ → OuterAccepts ko cp l₂ → OuterAccepts ko cp l₁
  OuterStmt : KO → ByteArray × ByteArray → Prop

/-- Swap the deterministic `OuterStmt` predicate of a `ThreeStageOuterSpec`. -/
def ThreeStageOuterSpec.withStmt {KO AttO : Type} (spec : ThreeStageOuterSpec KO AttO)
    (S' : KO → ByteArray × ByteArray → Prop) : ThreeStageOuterSpec KO AttO :=
  { spec with OuterStmt := S' }

private theorem threeStageOuterSpec_withStmt_self {KO AttO : Type}
    (spec : ThreeStageOuterSpec KO AttO) :
    spec.withStmt spec.OuterStmt = spec := by
  cases spec; rfl

/-- Constructive `ThreeStageOuterSpec` for a transparent outer STARK with imported fixed traces. -/
noncomputable def outerTransparentImportedSpec (P : Profile) (kO : Key)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    {verifyM : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
      OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf P kO sysO TO)
      (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries P.bounds.shards) verifyM) :
    ThreeStageOuterSpec Digest
      (Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest) where
  setupO := keygenRoot sysO TO
  queryBoundSetupO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
  setupO_queryBound := queryBound_keygenRootComp .v6Batch sysO TO
  vkBytesO := fun dO => encodeKey (keyWith kO dO)
  attemptO := fun dO cp => (dO, compactSingleOf (keyWith kO default).compactShape cp.1 cp.2)
  verifyO := verifyM
  queryBoundVerifyO :=
    fixedRootQueries GoldilocksExt3.starkModel sysO TO +
      ByteQueries.byteBatchQueries sysO.fri.numQueries P.bounds.shards
  verifyO_queryBound := hvO.queryBound
  OuterAccepts := fun dO cp l =>
    ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      P.verifyCompactSingleBytesOf G (encodeKey (keyWith kO dO)) cp.1 cp.2 = true
  outerAccepts_dlookup := fun dO cp _ l₁ l₂ hl => by
    constructor <;> rintro ⟨G, hG, hacc⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).trans hxy), hacc⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).symm.trans hxy), hacc⟩
  outerAccepts_prefix_anti := fun {dO cp l₁ l₂} hpre ⟨G, hG, hacc⟩ =>
    ⟨G, fun x y hxy => hG x y (dlookup_of_prefix hxy hpre), hacc⟩
  OuterStmt := fun _ cp =>
    OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysO TO Goldilocks.toZMod
      P.bounds (compactSingleOf (keyWith kO default).compactShape cp.1 cp.2).preamble

/-- Constructive `ThreeStageOuterSpec` for a transparent outer STARK without fixed traces. -/
noncomputable def outerTransparentNoFixedSpec (P : Profile) (kO : Key)
    (sysO : System Goldilocks Digest)
    {V : (DomainSep.KeyedInput → Digest) →
      CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest → Bool}
    {verifyM : CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
      OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier V
      (ByteQueries.byteBatchQueries sysO.fri.numQueries P.bounds.shards) verifyM) :
    ThreeStageOuterSpec Unit
      (CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest) where
  setupO := .pure ()
  queryBoundSetupO := 0
  setupO_queryBound := queryBound_pure () 0
  vkBytesO := fun _ => encodeKey kO
  attemptO := fun _ cp => compactSingleOf kO.compactShape cp.1 cp.2
  verifyO := verifyM
  queryBoundVerifyO := ByteQueries.byteBatchQueries sysO.fri.numQueries P.bounds.shards
  verifyO_queryBound := hvO.queryBound
  OuterAccepts := fun _ cp l =>
    ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      P.verifyCompactSingleBytesOf G (encodeKey kO) cp.1 cp.2 = true
  outerAccepts_dlookup := fun _ cp _ l₁ l₂ hl => by
    constructor <;> rintro ⟨G, hG, hacc⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).trans hxy), hacc⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).symm.trans hxy), hacc⟩
  outerAccepts_prefix_anti := fun {_ cp l₁ l₂} hpre ⟨G, hG, hacc⟩ =>
    ⟨G, fun x y hxy => hG x y (dlookup_of_prefix hxy hpre), hacc⟩
  OuterStmt := fun _ cp =>
    OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysO
      (VerifyBytesPinnedNoFixed.emptyTrace sysO)
      Goldilocks.toZMod P.bounds (compactSingleOf kO.compactShape cp.1 cp.2).preamble

/-- Constructive `ThreeStageOuterSpec` for a hiding (`--stark-zk`) outer STARK with fixed traces `TO`. -/
noncomputable def outerZkImportedSpec (P : Profile) (kO : ZkKey)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    {verifyM : Digest × ZkSingleAttempt → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckZkOf P kO sysO TO)
      (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries 1) verifyM) :
    ThreeStageOuterSpec Digest (Digest × ZkSingleAttempt) where
  setupO := keygenRootZk sysO TO
  queryBoundSetupO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
  setupO_queryBound := queryBound_fixedRootZkB sysO TO (byteIfaceZ .v6ZkBatch)
  vkBytesO := fun dO => encodeZkKey (KeygenZk.zkKeyWith kO dO)
  attemptO := fun dO cp =>
    (dO, compactZkSingleOf (KeygenZk.zkKeyWith kO default).compactShape cp.1 cp.2)
  verifyO := verifyM
  queryBoundVerifyO :=
    fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
      ByteQueries.byteBatchQueries sysO.fri.numQueries 1
  verifyO_queryBound := hvO.queryBound
  OuterAccepts := fun dO cp l =>
    ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith kO dO)) cp.1 cp.2 = true
  outerAccepts_dlookup := fun dO cp _ l₁ l₂ hl => by
    constructor <;> rintro ⟨G, hG, hacc⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).trans hxy), hacc⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).symm.trans hxy), hacc⟩
  outerAccepts_prefix_anti := fun {dO cp l₁ l₂} hpre ⟨G, hG, hacc⟩ =>
    ⟨G, fun x y hxy => hG x y (dlookup_of_prefix hxy hpre), hacc⟩
  OuterStmt := fun _ cp =>
    OneShardStatementHoldsFieldPlainFixedBaseZk GoldilocksExt3.starkModel sysO TO
      Goldilocks.toZMod P.bounds
      (compactZkSingleOf (KeygenZk.zkKeyWith kO default).compactShape cp.1 cp.2).preamble

/-- Reduction adversary passed into the outer verifier's keyed experiment. -/
def jointOuterAdv {KAV A : Type} (setupAV : OracleComp ByteAns KAV)
    (adv : KAV × ByteArray → OracleComp ByteAns A) :
    ByteArray → OracleComp ByteAns (KAV × A) := fun vkO =>
  setupAV.bind fun kAV => (adv (kAV, vkO)).bind fun a => .pure (kAV, a)

theorem jointOuterAdv_queryBound {KAV A : Type} {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ}
    (hSAV : setupAV.QueryBound NSAV) {adv : KAV × ByteArray → OracleComp ByteAns A} {Q : ℕ}
    (hQ : ∀ p, (adv p).QueryBound Q) (vkO : ByteArray) :
    (jointOuterAdv setupAV adv vkO).QueryBound (NSAV + Q) := by
  unfold jointOuterAdv
  exact hSAV.bind fun kAV => ((hQ (kAV, vkO)).bind fun _ => queryBound_pure _ 0).mono (by omega)

theorem jointOuterAdv_queryCost_v6Single {KAV A : Type} {setupAV : OracleComp ByteAns KAV}
    {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    {adv : KAV × ByteArray → OracleComp ByteAns A} {WO : ℕ}
    (hWO : ∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) (vkO : ByteArray) :
    (jointOuterAdv setupAV adv vkO).QueryCost (transcriptLoad .v6Single 2) (NSAV * 2 + WO) := by
  unfold jointOuterAdv
  exact (hSAV.queryCost (fun x => transcriptLoad_le .v6Single 2 x)).bind fun kAV =>
    ((hWO (kAV, vkO)).bind fun _ => queryCost_pure _ 0).mono (by omega)

/-- Reduction adversary passed into the inner two-key PCD experiment. -/
def jointInnerAdv {KAV KO A AttO : Type} (spec : ThreeStageOuterSpec KO AttO)
    (adv : KAV × ByteArray → OracleComp ByteAns A)
    (outerOut : KAV × A → ByteArray × ByteArray) :
    KAV → OracleComp ByteAns ((KO × A) × Bool) := fun kAV =>
  spec.setupO.bind fun ko =>
    (adv (kAV, spec.vkBytesO ko)).bind fun a =>
      (spec.verifyO (spec.attemptO ko (outerOut (kAV, a)))).bind fun okO =>
        .pure ((ko, a), okO)

theorem jointInnerAdv_queryBound {KAV KO A AttO : Type} (spec : ThreeStageOuterSpec KO AttO)
    {adv : KAV × ByteArray → OracleComp ByteAns A} {Q : ℕ}
    (hQ : ∀ p, (adv p).QueryBound Q) (outerOut : KAV × A → ByteArray × ByteArray) (kAV : KAV) :
    (jointInnerAdv spec adv outerOut kAV).QueryBound
      (spec.queryBoundSetupO + Q + spec.queryBoundVerifyO) := by
  unfold jointInnerAdv
  refine (spec.setupO_queryBound.bind fun ko =>
    (hQ (kAV, spec.vkBytesO ko)).bind fun a =>
      (spec.verifyO_queryBound (spec.attemptO ko (outerOut (kAV, a)))).bind fun _ =>
        queryBound_pure _ 0).mono (by omega)

theorem jointInnerAdv_loadBounded {KAV KO A AttO : Type} (spec : ThreeStageOuterSpec KO AttO)
    (PA PV : Profile) {adv : KAV × ByteArray → OracleComp ByteAns A} {WI : Bool → ℕ}
    (hWI : ∀ b p, (adv p).QueryCost (twoKeyLoad PA PV b) (WI b))
    (outerOut : KAV × A → ByteArray × ByteArray)
    (rootI : KAV × ((KO × A) × Bool) → ByteNode) :
    LoadBounded (twoKeyLoad PA PV)
      (fun b =>
        spec.queryBoundSetupO * ((bif b then PA else PV).bounds.shards + 1) +
        WI b +
        spec.queryBoundVerifyO * ((bif b then PA else PV).bounds.shards + 1))
      ((KO × A) × Bool) (jointInnerAdv spec adv outerOut) rootI := by
  intro b kAV
  unfold jointInnerAdv
  let B := (bif b then PA else PV).bounds.shards + 1
  have hwt : ∀ x, twoKeyLoad PA PV b x ≤ B := fun x => transcriptLoad_le .v6Batch _ x
  have hS : spec.setupO.QueryCost (twoKeyLoad PA PV b) (spec.queryBoundSetupO * B) :=
    spec.setupO_queryBound.queryCost hwt
  have hV : ∀ att, (spec.verifyO att).QueryCost (twoKeyLoad PA PV b) (spec.queryBoundVerifyO * B) :=
    fun att => (spec.verifyO_queryBound att).queryCost hwt
  refine (hS.bind fun ko =>
    (hWI b (kAV, spec.vkBytesO ko)).bind fun a =>
      (hV (spec.attemptO ko (outerOut (kAV, a)))).bind fun _ =>
        queryCost_pure _ 0).mono ?_
  dsimp only [B]
  omega

/-- **Shared-oracle 3-stage joint experiment:** samples inner setup `setupAV` and outer setup
`spec.setupO`, runs `adv` against BOTH keys, executes the outer byte verifier `spec.verifyO` AND
the inner recursive verifier `V_I.verifyM` on ONE common lazily sampled `ByteAns` random oracle. -/
def threeStageJointExp {KAV KO A AttO Node : Type}
    (setupAV : OracleComp ByteAns KAV)
    (spec : ThreeStageOuterSpec KO AttO)
    (adv : KAV × ByteArray → OracleComp ByteAns A)
    (outerOut : KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × ((KO × A) × Bool) → Node) :
    OracleComp ByteAns ((KAV × ((KO × A) × Bool)) × Bool) :=
  setupAV.bind fun kAV =>
    spec.setupO.bind fun ko =>
      (adv (kAV, spec.vkBytesO ko)).bind fun a =>
        (spec.verifyO (spec.attemptO ko (outerOut (kAV, a)))).bind fun okO =>
          (V_I.verifyM (rootI (kAV, ((ko, a), okO)))).bind fun okI =>
            .pure ((kAV, ((ko, a), okO)), okI)

theorem threeStageJointExp_eq_innerExperiment {KAV KO A AttO Node : Type}
    (setupAV : OracleComp ByteAns KAV)
    (spec : ThreeStageOuterSpec KO AttO)
    (adv : KAV × ByteArray → OracleComp ByteAns A)
    (outerOut : KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × ((KO × A) × Bool) → Node) :
    threeStageJointExp setupAV spec adv outerOut V_I rootI =
      Ix.Cert.Aggr.Recursion.experiment V_I (afterSetup setupAV (jointInnerAdv spec adv outerOut)) rootI := by
  unfold threeStageJointExp Ix.Cert.Aggr.Recursion.experiment afterSetup jointInnerAdv
  simp only [bind_assoc, pure_bind]

private def threeStageMidStage {KAV KO A AttO : Type}
    (setupAV : OracleComp ByteAns KAV)
    (spec : ThreeStageOuterSpec KO AttO)
    (adv : KAV × ByteArray → OracleComp ByteAns A)
    (outerOut : KAV × A → ByteArray × ByteArray) :
    OracleComp ByteAns (KAV × ((KO × A) × Bool)) :=
  setupAV.bind fun kAV =>
    spec.setupO.bind fun ko =>
      (adv (kAV, spec.vkBytesO ko)).bind fun a =>
        (spec.verifyO (spec.attemptO ko (outerOut (kAV, a)))).bind fun okO =>
          .pure (kAV, ((ko, a), okO))

/-- Outer marginal reduction: drops `V_I.verifyM` (`prob_bind_le_prob`) and commutes `setupAV` past
`spec.setupO` (`prob_bind_comm`). -/
theorem prob_threeStageJoint_outer_le {KAV KO A AttO Node : Type}
    (setupAV : OracleComp ByteAns KAV)
    (spec : ThreeStageOuterSpec KO AttO)
    (adv : KAV × ByteArray → OracleComp ByteAns A)
    (outerOut : KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × ((KO × A) × Bool) → Node) :
    prob (fun out l =>
        spec.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
        ¬ spec.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)))
      (threeStageJointExp setupAV spec adv outerOut V_I rootI) [] ≤
    prob (fun out l =>
        spec.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
        ¬ spec.OuterStmt out.1.1 (outerOut out.1.2))
      (byteExperiment spec.verifyO
        (spec.setupO.bind fun ko => (jointOuterAdv setupAV adv (spec.vkBytesO ko)).bind fun ka =>
          .pure (ko, ka))
        (fun p => spec.attemptO p.1 (outerOut p.2))) [] := by
  have hSplit :
      threeStageJointExp setupAV spec adv outerOut V_I rootI =
        (threeStageMidStage setupAV spec adv outerOut).bind fun q =>
          (V_I.verifyM (rootI q)).bind fun okI => .pure (q, okI) := by
    unfold threeStageJointExp threeStageMidStage
    simp only [bind_assoc, pure_bind]
  rw [hSplit]
  have hDrop :
      prob (fun out l =>
          spec.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          ¬ spec.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)))
        ((threeStageMidStage setupAV spec adv outerOut).bind fun q =>
          (V_I.verifyM (rootI q)).bind fun okI => .pure (q, okI)) [] ≤
      prob (fun q l =>
          spec.OuterAccepts q.2.1.1 (outerOut (q.1, q.2.1.2)) l ∧
          ¬ spec.OuterStmt q.2.1.1 (outerOut (q.1, q.2.1.2)))
        (threeStageMidStage setupAV spec adv outerOut) [] := by
    refine prob_bind_le_prob fun q l' out l'' _ hV ⟨hAcc, hNot⟩ => ?_
    obtain ⟨okI, l₁, hV', hP⟩ := outcome_bind.mp hV
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hP
    exact ⟨spec.outerAccepts_prefix_anti hV'.prefix hAcc, hNot⟩
  refine hDrop.trans_eq ?_
  have hInv :
      DLookupInvariant (fun (q : KAV × ((KO × A) × Bool)) l =>
        spec.OuterAccepts q.2.1.1 (outerOut (q.1, q.2.1.2)) l ∧
        ¬ spec.OuterStmt q.2.1.1 (outerOut (q.1, q.2.1.2))) := by
    intro q l₁ l₂ hl
    exact and_congr (spec.outerAccepts_dlookup q.2.1.1 (outerOut (q.1, q.2.1.2)) () l₁ l₂ hl)
      Iff.rfl
  unfold threeStageMidStage
  rw [prob_bind_comm hInv setupAV spec.setupO]
  let repack : KAV × ((KO × A) × Bool) → (KO × (KAV × A)) × Bool :=
    fun q => ((q.2.1.1, (q.1, q.2.1.2)), q.2.2)
  have hExp :
      byteExperiment spec.verifyO
        (spec.setupO.bind fun ko => (jointOuterAdv setupAV adv (spec.vkBytesO ko)).bind fun ka =>
          .pure (ko, ka))
        (fun p => spec.attemptO p.1 (outerOut p.2)) =
      (spec.setupO.bind fun ko =>
        setupAV.bind fun kAV =>
          (adv (kAV, spec.vkBytesO ko)).bind fun a =>
            (spec.verifyO (spec.attemptO ko (outerOut (kAV, a)))).bind fun okO =>
              .pure (kAV, ((ko, a), okO))).bind fun q => .pure (repack q) := by
    unfold byteExperiment jointOuterAdv
    simp only [bind_assoc, pure_bind, repack]
  rw [hExp, prob_bind_pure]

theorem prob_threeStageJoint_inner_le {KAV KO A AttO Node : Type}
    (setupAV : OracleComp ByteAns KAV)
    (spec : ThreeStageOuterSpec KO AttO)
    (adv : KAV × ByteArray → OracleComp ByteAns A)
    (outerOut : KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × ((KO × A) × Bool) → Node)
    (InnerBad : Node → Log ByteAns → Prop) :
    prob (fun out l =>
        spec.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
        out.2 = true ∧ InnerBad (rootI out.1) l)
      (threeStageJointExp setupAV spec adv outerOut V_I rootI) [] ≤
    prob (fun r l => r.2 = true ∧ InnerBad (rootI r.1) l)
      (Ix.Cert.Aggr.Recursion.experiment V_I (afterSetup setupAV (jointInnerAdv spec adv outerOut)) rootI) [] := by
  rw [threeStageJointExp_eq_innerExperiment]
  exact prob_mono (fun _ _ ⟨_, hacc, hBad⟩ => ⟨hacc, hBad⟩) _ _

/-- **Unified 3-Stage ROM Union Bound:** splits joint bad acceptance (outer OR inner failure while
both outer and inner accept) into the outer byte-experiment error PLUS the inner two-key PCD
experiment error over the single shared `ByteAns` random oracle. -/
theorem prob_threeStageJoint_union_le {KAV KO A AttO Node : Type}
    (setupAV : OracleComp ByteAns KAV)
    (spec : ThreeStageOuterSpec KO AttO)
    (adv : KAV × ByteArray → OracleComp ByteAns A)
    (outerOut : KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × ((KO × A) × Bool) → Node)
    (InnerBad : Node → Log ByteAns → Prop) :
    prob (fun out l =>
        spec.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
        out.2 = true ∧
        (¬ spec.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
          InnerBad (rootI out.1) l))
      (threeStageJointExp setupAV spec adv outerOut V_I rootI) [] ≤
    prob (fun out l =>
        spec.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
        ¬ spec.OuterStmt out.1.1 (outerOut out.1.2))
      (byteExperiment spec.verifyO
        (spec.setupO.bind fun ko => (jointOuterAdv setupAV adv (spec.vkBytesO ko)).bind fun ka =>
          .pure (ko, ka))
        (fun p => spec.attemptO p.1 (outerOut p.2))) [] +
    prob (fun r l => r.2 = true ∧ InnerBad (rootI r.1) l)
      (Ix.Cert.Aggr.Recursion.experiment V_I (afterSetup setupAV (jointInnerAdv spec adv outerOut)) rootI) [] := by
  have hSplit := prob_le_add_of_outcome
    (E := fun out l =>
      spec.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
      out.2 = true ∧
      (¬ spec.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
        InnerBad (rootI out.1) l))
    (E₁ := fun out l =>
      spec.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
      ¬ spec.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)))
    (E₂ := fun out l =>
      spec.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
      out.2 = true ∧ InnerBad (rootI out.1) l)
    (c := threeStageJointExp setupAV spec adv outerOut V_I rootI) (l := [])
    (fun _ _ _ ⟨hAcc, hOkI, hOr⟩ =>
      hOr.elim (fun hNot => Or.inl ⟨hAcc, hNot⟩) (fun hBad => Or.inr ⟨hAcc, hOkI, hBad⟩))
  exact hSplit.trans (add_le_add
    (prob_threeStageJoint_outer_le setupAV spec adv outerOut V_I rootI)
    (prob_threeStageJoint_inner_le setupAV spec adv outerOut V_I rootI InnerBad))

/-- Drops the trivial outer unit setup from `prob_threeStageJoint_outer_le` for `NoFixed` keys. -/
theorem prob_outerNoFixed_setup_eq {A AttO : Type}
    (verifyO : AttO → OracleComp ByteAns Bool)
    (adv : ByteArray → OracleComp ByteAns A)
    (vkBytes : ByteArray)
    (attempt : A → AttO)
    (E : Unit × A → Log ByteAns → Prop) :
    prob (fun out l => E out.1 l)
      (byteExperiment verifyO
        ((.pure () : OracleComp ByteAns Unit).bind fun u =>
          (adv vkBytes).bind fun a => .pure (u, a))
        (fun p => attempt p.2)) [] =
    prob (fun out l => E ((), out.1) l)
      (byteExperiment verifyO (adv vkBytes) attempt) [] := by
  have h1 :
      byteExperiment verifyO
        ((.pure () : OracleComp ByteAns Unit).bind fun u =>
          (adv vkBytes).bind fun a => .pure (u, a))
        (fun p => attempt p.2) =
      (byteExperiment verifyO (adv vkBytes) attempt).bind fun r =>
        .pure (((), r.1), r.2) := by
    unfold byteExperiment
    simp only [pure_bind, bind_assoc]
  rw [h1, prob_bind_pure]

/-! ## Concrete 122–124-Bit Outer Discharges & Union-Bound Arithmetic -/

/-- Exact 124-bit outer tight-bound discharge for any 1-shard imported outer key. -/
theorem outerImported_tightBound_bits_124
    {B : BatchBounds} (hS : B.shards = 1)
    {kO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hks : kO.toSystem = some sysO) (hw : kO.wireOk = true) (hT : fixedTraceOk sysO TO = true)
    (Q W : ℕ) :
    let N := ByteQueries.byteBatchQueries sysO.fri.numQueries B.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sysO TO
    let SQ := B.shards * shardQueriesPrunedSponge sysO B.toBounds 32
    min 1 (tightBound 1 NT N SQ Q W) ≤ (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
  intro N NT SQ
  have hNT : NT ≤ 2 ^ 34 := TightBound.fixedRootQueries_le_of_fixedTraceOk hT
  have hq : sysO.fri.numQueries < 2 ^ 16 := TightBound.numQueries_lt_of_toSystem hw hks
  have hN1 : N = ByteQueries.byteBatchQueries sysO.fri.numQueries 1 := by simp [N, hS]
  have hN48 : NT + (NT + N) ≤ 2 ^ 48 := by
    rw [hN1]
    exact TightBound.two_nt_add_byteBatchQueries_le_pow48 hNT (by omega) hq
  have hSQ : SQ ≤ 2 * (NT + (NT + N)) := by
    simpa [SQ, N] using TightBound.unpinnedSQ_le_two_mul sysO B NT (by omega)
  exact TightBound.tightBound_bits_124 1 NT N SQ Q W (by omega) hN48 hSQ

/-- Exact 124-bit outer tight-bound discharge for any 1-shard outer key without fixed traces. -/
theorem outerNoFixed_tightBound_bits_124
    {B : BatchBounds} (hS : B.shards = 1)
    {kO : Key} {sysO : System Goldilocks Digest}
    (hks : kO.toSystem = some sysO) (hw : kO.wireOk = true) (Q W : ℕ) :
    let N := ByteQueries.byteBatchQueries sysO.fri.numQueries B.shards
    let SQ := B.shards * shardQueriesPrunedSponge sysO B.toBounds 32
    min 1 (tightBound 1 0 N SQ Q W) ≤ ((Q + N + W : ℕ) : ℝ) / 2 ^ 124 := by
  intro N SQ
  have hq : sysO.fri.numQueries < 2 ^ 16 := TightBound.numQueries_lt_of_toSystem hw hks
  have hN1 : N = ByteQueries.byteBatchQueries sysO.fri.numQueries 1 := by simp [N, hS]
  have hN48 : 0 + (0 + N) ≤ 2 ^ 48 := by
    rw [hN1]
    exact TightBound.two_nt_add_byteBatchQueries_le_pow48 (by omega) (by omega) hq
  have hSQ : SQ ≤ 2 * (0 + (0 + N)) := by
    simpa [SQ, N] using TightBound.unpinnedSQ_le_two_mul sysO B 0 (by omega)
  simpa using TightBound.tightBound_bits_124 1 0 N SQ Q W (by omega) hN48 hSQ

/-- **124-bit Transparent Outer Soundness (`outerVerify_sound_bits_124`):**
Upgrades `OuterCompact.outerVerify_sound` directly to `≤ work_O / 2^124` for BOTH imported
fixed-trace keys (`NT + Q + NT + N + W`) and no-fixed keys (`Q + N + W`). -/
theorem outerVerify_sound_bits_124 {profile : String} {key claims proof fixed : ByteArray}
    (h : outerAccepts false profile key claims proof = true)
    (hk : outerKeyCheck false profile key fixed = true) :
    ∃ P, outerProfile false profile = some P ∧ P.verifyCompactSingleBytes key claims proof = true ∧
      ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey key = some k ∧
          k.toSystem = some sys ∧ k.wireOk = true ∧ fixedTraceOk sys T = true ∧
          P.bounds.shards = 1 ∧ OuterSoundImported P key k sys T ∧
          ∀ verifyM (_ : ComputesByteVerifier (fixedSingleCheckOf P k sys T)
              (fixedRootQueries GoldilocksExt3.starkModel sys T +
                ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM)
            (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
            (∀ vk, (adv vk).QueryBound Q) →
            (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
            ∀ output : A → ByteArray × ByteArray,
              let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
              let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
              let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
              prob (fun out l =>
                  (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                    P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                      (output out.1.2).1 (output out.1.2).2 = true) ∧
                  ¬ OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T
                    Goldilocks.toZMod P.bounds
                    (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                      (output out.1.2).2).preamble)
                (byteExperiment verifyM (keyedAdversary k sys T adv)
                  fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                    (output p.2).2)) [] ≤
                tightBound 1 NT N SQ Q W →
              prob (fun out l =>
                  (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                    P.verifyCompactSingleBytesOf G (encodeKey (keyWith k out.1.1))
                      (output out.1.2).1 (output out.1.2).2 = true) ∧
                  ¬ OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T
                    Goldilocks.toZMod P.bounds
                    (compactSingleOf (keyWith k default).compactShape (output out.1.2).1
                      (output out.1.2).2).preamble)
                (byteExperiment verifyM (keyedAdversary k sys T adv)
                  fun p => (p.1, compactSingleOf (keyWith k default).compactShape (output p.2).1
                    (output p.2).2)) [] ≤
                (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124) ∨
       (∃ k sys, decodeKey key = some k ∧ k.toSystem = some sys ∧
          k.wireOk = true ∧ P.bounds.shards = 1 ∧ OuterSoundNoFixed P key k sys ∧
          ∀ verifyM (_ : ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof)
              (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) verifyM)
            (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
            (∀ vk, (adv vk).QueryBound Q) →
            (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
            ∀ output : A → ByteArray × ByteArray,
              let N := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
              let SQ := P.bounds.shards * shardQueriesPrunedSponge sys P.bounds.toBounds 32
              prob (fun out l =>
                  (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                    P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                      (output out.1).2 = true) ∧
                  ¬ OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys
                    (VerifyBytesPinnedNoFixed.emptyTrace sys)
                    Goldilocks.toZMod P.bounds
                    (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
                (byteExperiment verifyM (adv (encodeKey k))
                  fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
                tightBound 1 0 N SQ Q W →
              prob (fun out l =>
                  (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                    P.verifyCompactSingleBytesOf G (encodeKey k) (output out.1).1
                      (output out.1).2 = true) ∧
                  ¬ OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys
                    (VerifyBytesPinnedNoFixed.emptyTrace sys)
                    Goldilocks.toZMod P.bounds
                    (compactSingleOf k.compactShape (output out.1).1 (output out.1).2).preamble)
                (byteExperiment verifyM (adv (encodeKey k))
                  fun a => compactSingleOf k.compactShape (output a).1 (output a).2) [] ≤
                ((Q + N + W : ℕ) : ℝ) / 2 ^ 124)) := by
  obtain ⟨P, pre, k, hP, hpre, hd, hv, hcase⟩ := outerVerify_hypotheses h hk
  have hcases := outerPreset_cases hpre
  refine ⟨P, hP, hv, ?_⟩
  rcases hcase with hnf | ⟨T, hT, himp⟩
  · obtain ⟨sys, hks, hw, _, _, hsysOk⟩ := CertiFri.P3.KeyChecked.keyChecksOneShardNoFixed_spec hnf
    obtain ⟨_, hS1, _⟩ := CertiFri.P3.KeyChecked.oneShardSysOk_spec hsysOk
    obtain ⟨sys', hks', hs⟩ := outerSoundNoFixed_of_check hcases hd hnf
    rw [hks] at hks'; cases hks'
    refine Or.inr ⟨k, sys, hd, hks, hw, hS1, hs, ?_⟩
    intro verifyM _ A adv Q W _ _ output N SQ htb
    exact TightBound.prob_le_of_min_le htb (outerNoFixed_tightBound_bits_124 hS1 hks hw Q W)
  · obtain ⟨k', sys, hd', hks, hw, _, hFT, _, hsysOk⟩ :=
      CertiFri.P3.KeyChecked.keyChecksOneShardImported_spec himp
    rw [hd] at hd'; cases hd'
    obtain ⟨_, hS1, _⟩ := CertiFri.P3.KeyChecked.oneShardSysOk_spec hsysOk
    obtain ⟨k'', sys', hd'', hks', hs⟩ := outerSoundImported_of_check hcases himp
    rw [hd] at hd''; cases hd''
    rw [hks] at hks'; cases hks'
    refine Or.inl ⟨T, k, sys, hT, hd, hks, hw, hFT, hS1, hs, ?_⟩
    intro verifyM _ A adv Q W _ _ output N NT SQ htb
    exact TightBound.prob_le_of_min_le htb (outerImported_tightBound_bits_124 hS1 hks hw hFT Q W)

/-- Arithmetic union bound combining 124-bit outer soundness with 123-bit inner PCD soundness. -/
theorem outer124_add_aggr123_le {wO wA : ℝ} (hwO : 0 ≤ wO) (_hwA : 0 ≤ wA) :
    wO / 2 ^ 124 + wA / 2 ^ 123 ≤ (wO + wA) / 2 ^ 123 ∧
    (wO + wA) / 2 ^ 123 ≤ (max wO wA) / 2 ^ 122 := by
  have h1 : wO / (2 : ℝ) ^ 124 + wA / 2 ^ 123 = (wO / 2 + wA) / 2 ^ 123 := by ring
  have h2 : (wO / 2 + wA) / (2 : ℝ) ^ 123 ≤ (wO + wA) / 2 ^ 123 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have h3 : (wO + wA) / (2 : ℝ) ^ 123 ≤ (max wO wA) / 2 ^ 122 := by
    have hm : wO + wA ≤ 2 * max wO wA := by
      have := le_max_left wO wA
      have := le_max_right wO wA
      linarith
    calc (wO + wA) / (2 : ℝ) ^ 123 ≤ (2 * max wO wA) / (2 : ℝ) ^ 123 :=
          div_le_div_of_nonneg_right hm (by positivity)
      _ = (max wO wA) / (2 : ℝ) ^ 122 := by ring
  exact ⟨h1.symm ▸ h2, h3⟩

/-- Arithmetic union bound combining 123-bit outer soundness with 123-bit inner PCD soundness. -/
theorem outer123_add_aggr123_le {wO wA : ℝ} :
    wO / (2 : ℝ) ^ (123 : ℝ) + wA / 2 ^ 123 = (wO + wA) / 2 ^ 123 ∧
    (wO + wA) / 2 ^ 123 ≤ (max wO wA) / 2 ^ 122 := by
  have hpow : (2 : ℝ) ^ (123 : ℝ) = (2 : ℝ) ^ (123 : ℕ) := by norm_num
  have h1 : wO / (2 : ℝ) ^ (123 : ℝ) + wA / 2 ^ 123 = (wO + wA) / 2 ^ 123 := by
    rw [hpow]; ring
  have h2 : (wO + wA) / (2 : ℝ) ^ 123 ≤ (max wO wA) / 2 ^ 122 := by
    have hm : wO + wA ≤ 2 * max wO wA := by
      have := le_max_left wO wA
      have := le_max_right wO wA
      linarith
    calc (wO + wA) / (2 : ℝ) ^ 123 ≤ (2 * max wO wA) / (2 : ℝ) ^ 123 :=
          div_le_div_of_nonneg_right hm (by positivity)
      _ = (max wO wA) / (2 : ℝ) ^ 122 := by ring
  exact ⟨h1, h2⟩

/-- Arithmetic union bound combining 123.7-bit ZK outer soundness with 123-bit inner PCD soundness. -/
theorem outer123_7_add_aggr123_le {wO wA : ℝ} (hwO : 0 ≤ wO) :
    wO / (2 : ℝ) ^ (123.7 : ℝ) + wA / 2 ^ 123 ≤ (wO + wA) / 2 ^ 123 := by
  have hpow : (2 : ℝ) ^ (123 : ℝ) ≤ (2 : ℝ) ^ (123.7 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hle : wO / (2 : ℝ) ^ (123.7 : ℝ) ≤ wO / (2 : ℝ) ^ (123 : ℝ) :=
    div_le_div_of_nonneg_left hwO (Real.rpow_pos_of_pos (by norm_num) _) hpow
  have heq : wO / (2 : ℝ) ^ (123 : ℝ) + wA / 2 ^ 123 = (wO + wA) / 2 ^ 123 :=
    outer123_add_aggr123_le.1
  linarith

/-- Concrete-`κ` + fixed-budget (`2^60` / `2^80`) corollary over combined `(outer + aggr)` work. -/
theorem outer_aggr_concrete_kappa_123 {p workTotal : ℝ} {d : ℕ} {κ : ℕ → ℕ → ℝ} {Q_in : ℕ}
    (hp : p ≤ workTotal / 2 ^ 123 + ∑ k : Fin d, κ k Q_in)
    (hκ : ∀ k : Fin d, κ k Q_in ≤ workTotal / 2 ^ 124)
    (hwork : 0 ≤ workTotal) :
    p ≤ (1 + (d : ℝ)) * (workTotal / 2 ^ 123) ∧
    (workTotal ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
    (workTotal ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) :=
  compiled_aggr_pcd_depth_concrete_kappa_123 hp hκ hwork

/-! ## Section 2: Deterministic Outer-to-Inner Mirror & Weak-to-`AggrTree` Bridges -/

/-- **Deterministic Outer-to-Inner Lenient Mirror Bridge:**
Given `OuterMirrorLenientHolds pre` on an outer preamble carrying claims for `(a, b)` and known
verifier claims `cb₀` (`cb₀.size < 2^35`, `packDigest8 (Address.blake3Pure cb₀) = b`), either:
1. the lenient recursive verifier mirror `Refine.Outer.verifyMultiStarkProofPureF` accepts
   `(kb, cb₀, pb)` at some `kb.size < 2^64`, `fuel`, and `(sd, cd)` matching `(a, b)`, OR
2. a concrete 256-bit BLAKE3 collision `cb ≠ cb₀ ∧ Address.blake3Pure cb = Address.blake3Pure cb₀`
   occurred! -/
theorem outerMirrorLenient_to_pureF_or_collision
    {pre : BatchPreamble Goldilocks Digest}
    (hMirror : OuterMirrorLenientHolds pre) {a b : Digest8}
    (hclaims : batchClaimsFp pre =
      [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a ++ List.ofFn b)])
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8 (Address.blake3Pure cb₀) = b) :
    (∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
      kb.size < 2 ^ 64 ∧
      packDigest8 (Address.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
      digest8OfWords cd = b ∧
      verifyMultiStarkProofPureF fuel sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1) ∨
    (∃ cb : ByteArray, cb ≠ cb₀ ∧
      _root_.Address.blake3Pure cb = _root_.Address.blake3Pure cb₀) :=
  knownClaims_of_lenient (hMirror a b hclaims) cb₀ hcb₀ hb₀

/-- **Fuel-64 + `VerifierEntries.streamsFit` Upgrade to CertiFRI's Weak Pinned Verifier:**
Under `fuel ≤ 64`, `VerifierEntries.streamsFit`, `claimsAtMostOneOk`, `decodeKey`, `Pinned.keyOk`,
and `FixedTables.programKeyBoundsOk`, `verifyMultiStarkProofPureF fuel` acceptance implies
`Pinned.verifyBatchBytesPinnedWeak kb cb₀ pb = true`.

**Weak-vs-Strong Mirror Boundary Note:** `Pinned.verifyBatchBytesPinnedWeak` checks `shapeOkWeak`
(`fun _ => 0` in place of `Stark.quotientLog`) and does not run the two-key ROM verifier's
fixed-trace root check; Section 3 closes the strong side unconditionally by verifying the inner
two-key root node inside `threeStageJointExp` over the shared `ByteAns` random oracle. -/
theorem verifyMultiStarkProofPureF_to_pinnedWeak
    {fuel : Nat} (hfuel : fuel ≤ 64)
    {sd cd : StarkWire.Digest32Words} {kb cb₀ pb : ByteArray} {k : Key}
    (hPureF : verifyMultiStarkProofPureF fuel sd cd
      (WireBridge.ofBytes kb.data.toList)
      (WireBridge.ofBytes cb₀.data.toList)
      (WireBridge.ofBytes pb.data.toList) = 1)
    (hfit : VerifierEntries.streamsFit
      (WireBridge.ofBytes kb.data.toList)
      (WireBridge.ofBytes cb₀.data.toList)
      (WireBridge.ofBytes pb.data.toList) = true)
    (hone : WireBridge.claimsAtMostOneOk
      (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val
      (StarkWire.readClaims (WireBridge.ofBytes cb₀.data.toList)).val = 1)
    (hk : decodeKey kb = some k) (hkey : Pinned.keyOk k = true)
    (hbounds : FixedTables.programKeyBoundsOk kb = true) :
    Pinned.verifyBatchBytesPinnedWeak kb cb₀ pb = true ∧
      packDigest8 (_root_.Address.blake3Pure kb) = digest8OfWords sd ∧
      packDigest8 (_root_.Address.blake3Pure cb₀) = digest8OfWords cd := by
  obtain ⟨hsd, hcd, hcore⟩ := verifyMultiStarkProofWithFloorF_eq_one_iff.mp hPureF
  have hcore64 :
      Refine.Lenient.verifyBatchBytesCoreF 64 1
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1 := by
    rw [Refine.Lenient.verifyBatchBytesCoreF_mono hfuel (by rw [hcore]; decide)]
    exact hcore
  have hPure64 :
      verifyMultiStarkProofPureF 64 sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1 :=
    verifyMultiStarkProofWithFloorF_eq_one_iff.mpr ⟨hsd, hcd, hcore64⟩
  rw [congrFun (congrFun (congrFun (congrFun (congrFun verifyMultiStarkProofPureF_64 sd) cd) _) _) _] at hPure64
  have hrec : VerifierEntries.verifyRecursive sd cd
      (WireBridge.ofBytes kb.data.toList)
      (WireBridge.ofBytes cb₀.data.toList)
      (WireBridge.ofBytes pb.data.toList) = 1 :=
    (VerifierEntries.verifyRecursive_accepts sd cd _ _ _).mpr hPure64
  obtain ⟨hweak, -, -, hpd1, hpd2⟩ :=
    WireBridge.verifyBatchBytesPinnedWeak_of_verifyRecursive hrec hfit hone hk hkey hbounds
  exact ⟨hweak, hpd1, hpd2⟩

/-- End-to-end deterministic composition from `OuterMirrorLenientHolds` at `fuel ≤ 64` to either
`Pinned.verifyBatchBytesPinnedWeak = true` on `(kb, cb₀, pb)` or a concrete BLAKE3 collision
against `cb₀`. -/
theorem outerMirrorLenient_to_pinnedWeak_of_fuel64
    {pre : BatchPreamble Goldilocks Digest}
    (hMirror : OuterMirrorLenientHolds pre) {a b : Digest8}
    (hclaims : batchClaimsFp pre =
      [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a ++ List.ofFn b)])
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8 (_root_.Address.blake3Pure cb₀) = b)
    (hClose : ∀ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
      packDigest8 (_root_.Address.blake3Pure kb) = a →
      verifyMultiStarkProofPureF fuel sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1 →
      fuel ≤ 64 ∧
      VerifierEntries.streamsFit
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = true ∧
      WireBridge.claimsAtMostOneOk
        (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val
        (StarkWire.readClaims (WireBridge.ofBytes cb₀.data.toList)).val = 1 ∧
      ∃ k : Key, decodeKey kb = some k ∧ Pinned.keyOk k = true ∧
        FixedTables.programKeyBoundsOk kb = true) :
    (∃ (kb pb : ByteArray),
      packDigest8 (_root_.Address.blake3Pure kb) = a ∧
      Pinned.verifyBatchBytesPinnedWeak kb cb₀ pb = true) ∨
    (∃ cb : ByteArray, cb ≠ cb₀ ∧
      _root_.Address.blake3Pure cb = _root_.Address.blake3Pure cb₀) := by
  rcases outerMirrorLenient_to_pureF_or_collision hMirror hclaims cb₀ hcb₀ hb₀ with
    ⟨kb, pb, fuel, sd, cd, _, hpa, _, _, hPureF⟩ | hCol
  · obtain ⟨hfuel, hfit, hone, k, hk, hkey, hbounds⟩ := hClose kb pb fuel sd cd hpa hPureF
    obtain ⟨hweak, _, _⟩ :=
      verifyMultiStarkProofPureF_to_pinnedWeak hfuel hPureF hfit hone hk hkey hbounds
    exact Or.inl ⟨kb, pb, hpa, hweak⟩
  · exact Or.inr hCol

/-- Extracts `P.bounds.shards = 1` and `fixedTraceOk sys T = true` from the key-check hypotheses
of `EntryH2.outerVerify_source_sound_closed`. -/
theorem outerLink_fixedTraceOk_of_check
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf)
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hsys : key.toSystem = some sys) (hck : key.check = true) (hw : key.wireOk = true)
    (hkc : Pf.keyChecksOneShardImported pre (encodeKey key) T false true = true) :
    Pf.bounds.shards = 1 ∧ fixedTraceOk sys T = true := by
  have hS1 : Pf.bounds.shards = 1 := outerProfile_shards_eq_one hP
  have hdecK : decodeKey (encodeKey key) = some key :=
    decodeKey_encodeKey key (Key.wireOk_spec hw) hck
  obtain ⟨k', sys', hd', hs', _, _, hFT, _, _⟩ :=
    CertiFri.P3.KeyChecked.keyChecksOneShardImported_spec hkc
  rw [hdecK] at hd'; cases hd'
  rw [hsys] at hs'; cases hs'
  exact ⟨hS1, hFT⟩

/-- Direct deterministic `CheckedBatch` → `CompiledAggrStepWitness` → 19-shape
`PinnedAcceptedAggrTree` → `AggrDerivation19` → `AggrNodeHolds` bridge helper. -/
theorem outer_checkedBatch_to_aggrTree
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray}
    (hBatch : CheckedBatch kA sysA TA idxA a b bytes) :
    ∃ w : AggregatePure.AggrStepWitness,
      CompiledAggrStepWitness sourceA entryA a b w ∧
      ∀ {tbl : List ByteArray}
        (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
        (t : AggregatePure.AggrTreeWitness),
        t.rootStep = w →
        AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
        AggregateSpec.AggrTreeCovered tbl t →
        AggregateSpec.AllTreeChildrenPinnedAdmissible t →
        AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
        Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
          (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
        _root_.Aggr.AggrDerivation19 sem batchClaim
          (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
        _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b)) := by
  obtain ⟨w, hw⟩ :=
    Refine.H3.CompiledPcd.compiledAggrStepWitness_of_checkedBatch linkA unitA hEntryA hBatch
  refine ⟨w, hw, fun ctx t hrootEq hsub hcov hadm => ?_⟩
  obtain ⟨_, _, _, _, _, hacc⟩ := hw
  rw [← hrootEq] at hacc
  exact AggregateSpec.acceptedAggrTree_of_stepAndSubtrees hacc hsub ctx hcov hadm

/-! ## Shared Private Core for Transparent Imported Outer × `CompiledIxVMAggrE2E` -/

/-- Generic 124-bit transparent imported outer + 123-bit `CompiledIxVMAggrE2E` (`VSet.{u}`) joint
composition core, factoring out the outer statement predicate `OuterStmt`. -/
private theorem compiled_ixvm_outer_transparent_stmt_core_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {Pf : Profile} {kO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (OuterStmt : BatchPreamble Goldilocks Digest → Prop)
    (hOuterStmt :
      let N := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel sysO TO
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith kO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterStmt
                  (compactSingleOf (keyWith kO default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary kO sysO TO adv)
                fun p => (p.1, compactSingleOf (keyWith kO default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf kO sysO TO hvO).withStmt
          (fun _ cp => OuterStmt (compactSingleOf (keyWith kO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hMod, hpinF, hclV, hchkV, hverA, hverV, htree, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  obtain ⟨vO, hvO, hOuterBound⟩ := hOuterStmt
  refine ⟨hMod, hpinF, hclV, hchkV, hverA, hverV, htree, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R specO Class κ hκ0 hK A adv Q WO hQ hWO outerOut rootI
    hCl WI hWI d NS NTO NO Q_in W_in workO workI
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in :=
    jointInnerAdv_queryBound specO hQ outerOut
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hInnerProb⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK ((Digest × A) × Bool)
      (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / 2 ^ 124 :=
    hOuterBound ((Digest × Digest) × A)
      (jointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
      (NS + Q) (NS * 2 + WO)
      (jointOuterAdv_queryBound hNS_QB hQ)
      (jointOuterAdv_queryCost_v6Single hNS_QB hWO)
      outerOut
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI (CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  obtain ⟨h123, h122⟩ := outer124_add_aggr123_le (wO := workO) (wA := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hSum123 :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in :=
    calc _ ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := hUnion
      _ ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := add_le_add h123 le_rfl
  have hMax122 :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in :=
    calc _ ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := hSum123
      _ ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := add_le_add h122 le_rfl
  exact ⟨hUnion, hSum123, hMax122⟩

/-- **Raw 3-Stage Transparent Imported Outer + Inner Compiled-IxVM-in-Aggr `VSet.{u}` E2E Theorem.** -/
theorem compiled_ixvm_outer_raw_imported_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {P : Profile} {vkO : ByteArray} {kO : Key}
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hSO : P.bounds.shards = 1) (hksO : kO.toSystem = some sysO) (hwO : kO.wireOk = true)
    (hFTO : fixedTraceOk sysO TO = true) (hOuter : OuterSoundImported P vkO kO sysO TO)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf P kO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries P.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := outerTransparentImportedSpec P kO sysO TO hvO
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries P.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter124 :
      let N := ByteQueries.byteBatchQueries sysO.fri.numQueries P.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel sysO TO
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf P kO sysO TO) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyCompactSingleBytesOf G (encodeKey (keyWith kO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysO TO
                  Goldilocks.toZMod P.bounds
                  (compactSingleOf (keyWith kO default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary kO sysO TO adv)
                fun p => (p.1, compactSingleOf (keyWith kO default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
    obtain ⟨_, _, _, _, vO, hvO, htb⟩ := hOuter
    exact ⟨vO, hvO, fun A adv Q W hQ hW output =>
      TightBound.prob_le_of_min_le (htb A adv Q W hQ hW output)
        (outerImported_tightBound_bits_124 hSO hksO hwO hFTO Q W)⟩
  exact compiled_ixvm_outer_transparent_stmt_core_withCap hΩ
    (sem := sem) (batchClaim := batchClaim)
    (OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysO TO Goldilocks.toZMod P.bounds)
    hOuter124
    hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-! ## Section 3: Closed 3-Stage `OuterCompact` (Transparent & ZK) → `CompiledIxVMAggrE2E` (`VSet.{u}`) -/

/-- **Closed 3-Stage Transparent `OuterCompact` → `OuterMirrorLenientHolds` → `CompiledIxVMAggrE2E`
(`VSet.{u}`, parametric `rowCap ≤ 2^39`, `122–123` bits):**
Composes `Refine.Outer.outerVerify_source_sound_closed` (discharged cleanly to 124 bits) with
`CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap`
(123 bits) over ONE shared `ByteAns` random oracle via `threeStageJointExp`:
- Probability that BOTH outer and inner verifiers accept while EITHER `OuterMirrorLenientHolds`
  fails on the outer compressed proof OR `CompiledIxVMVSetConsumerFails` occurs in the extracted
  depth-`d` compiled-IxVM-in-aggregation tree is at most:
  `workO / 2^124 + workI / 2^123 + ∑ k : Fin d, κ k Q_in ≤ (workO + workI) / 2^123 + ∑ k`
  (and `≤ max workO workI / 2^122 + ∑ k`). -/
theorem compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    -- Closed transparent outer verifier + H2 mirror
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    -- Compiled aggregator
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    -- Driver-certified compiled IxVM leaf (`strictOk`, parametric `rowCap`)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  have hOuter124 :
      let N := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel sysO TO
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterMirrorLenientHolds
                  (compactSingleOf (keyWith keyO default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary keyO sysO TO adv)
                fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 :=
    ⟨vO, hvO, fun A adv Q W hQ hW output =>
      TightBound.prob_le_of_min_le (htb A adv Q W hQ hW output)
        (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT Q W)⟩
  exact compiled_ixvm_outer_transparent_stmt_core_withCap hΩ
    (sem := sem) (batchClaim := batchClaim)
    OuterMirrorLenientHolds hOuter124
    hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- Default `2^39` specialization of `compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap`
directly over standard `VmChildStatement`. -/
theorem compiled_ixvm_outer_compact_vset_e2e_bits_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) hP hpre LO hret hsysO hckO hwO hrootO hkcO
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Closed Transparent Outer E2E (`rowCap ≤ 2^39`).** -/
theorem compiled_ixvm_outer_compact_vset_concrete_kappa_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          let workTotal : ℝ := workO + workI
          (∀ k : Fin d, κ k Q_in ≤ workTotal / 2 ^ 124) →
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ (1 + (d : ℝ)) * (workTotal / 2 ^ 123) ∧
            (workTotal ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (workTotal ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  obtain ⟨-, -, -, -, -, -, -, vO, hvO, vA, hvA, vV, hvV, hjoint⟩ :=
    compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) hP hpre LO hret hsysO hckO hwO hrootO hkcO
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R specO Class κ hκ0 hK A adv Q WO hQ hWO outerOut rootI
    hCl WI hWI d NS NTO NO Q_in W_in workO workI workTotal hκ
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, -, hTot, -⟩ :=
    hjoint execChildren children calls Class κ hκ0 hK A adv Q WO hQ hWO outerOut rootI hCl WI hWI d
  exact ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, outer_aggr_concrete_kappa_123 hTot hκ (by positivity)⟩

/-- **Canonical-Decoder 19-Shape Closed Transparent Outer E2E (`rowCap ≤ 2^39`, ZERO Global
BLAKE3 Injectivity):** replaces explicit `ctx : AggrTreeBuildCtx` with
`AggregateSpec.canonicalAggrDecodersOn tbl`, returning `Blake3CollisionWitness tbl` or full
19-shape `AggregateRootAccepted`, `PinnedAcceptedAggrTree`, `AggrDerivation19`, and `AggrNodeHolds`. -/
theorem compiled_ixvm_outer_compact_canonical_vset_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hLeaf : ∀ (a : Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl →
      AggregateSpec.AggrTreeLeafProps sem batchClaim (digest32OfDigest8 a) tbl
        (AggregateSpec.canonicalAggrDecodersOn tbl))
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
      ∃ w : AggregatePure.AggrStepWitness,
        CompiledAggrStepWitness sourceA entryA a b w ∧
        ∀ (t : AggregatePure.AggrTreeWitness) (tbl : List ByteArray),
          t.rootStep = w →
          AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
          AggregateSpec.AggrTreeCovered tbl t →
          AggregateSpec.AllTreeChildrenPinnedAdmissible t →
          AggregateSpec.Blake3CollisionWitness tbl ∨
          (AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
           Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b))) ∧
           _root_.Aggr.AggrDerivation19 sem batchClaim
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)) ∧
           _root_.Aggr.AggrNodeHolds sem
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)))) ∧
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ (t : AggregatePure.AggrTreeWitness) (tbl : List ByteArray),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.Blake3CollisionWitness tbl ∨
                  (AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                   Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b))) ∧
                   _root_.Aggr.AggrDerivation19 sem batchClaim
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)) ∧
                   _root_.Aggr.AggrNodeHolds sem
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, htree, vO, hvO, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) hP hpre LO hret hsysO hckO hwO hrootO hkcO
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, hclV, hchkV, ?_, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  · intro a b bytes hbatch
    obtain ⟨w, hw, hbr⟩ := htree hbatch
    refine ⟨w, hw, fun t tbl hroot hsub hcov hadm => ?_⟩
    rcases AggregateSpec.blake3BindingOn_or_collision tbl with hB | hCol
    · exact Or.inr (hbr (AggregateSpec.AggrTreeBuildCtx.ofCanonical hB (hLeaf a tbl hB))
        t hroot hsub hcov hadm)
    · exact Or.inl hCol
  · intro execChildren children calls R specO Class κ hκ0 hK A adv Q WO hQ hWO outerOut rootI
      hCl WI hWI d NS NTO NO Q_in W_in workO workI
    obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hprob⟩ :=
      hpcd execChildren children calls Class κ hκ0 hK A adv Q WO hQ hWO outerOut rootI
        hCl WI hWI d
    refine ⟨Valid, ch, hV, ?_, hLeafV, hG, hVm, hprob⟩
    intro l n hval hAggr
    obtain ⟨a, b, w, hw, hexec, hbr⟩ := hAggrBr l n hval hAggr
    refine ⟨a, b, w, hw, hexec, fun t tbl hroot hsub hcov hadm => ?_⟩
    rcases AggregateSpec.blake3BindingOn_or_collision tbl with hB | hCol
    · exact Or.inr (hbr (AggregateSpec.AggrTreeBuildCtx.ofCanonical hB (hLeaf a tbl hB))
        t hroot hsub hcov hadm)
    · exact Or.inl hCol

/-- **Closed 3-Stage Hiding (`--stark-zk`) `OuterCompact` → `OuterMirrorLenientHolds` →
`CompiledIxVMAggrE2E` (`VSet.{u}`, parametric `rowCap ≤ 2^39`):**
Composes `Refine.Outer.outerVerify_zk_source_sound_bits_123_7_closed` (`123.7` bits outer) or
`outerVerify_zk_source_sound_bits_123_closed` (`123` bits outer), parameterized uniformly via
`lam` (`123 ≤ lam`), with `CompiledIxVMAggrE2E`'s `VSet.{u}` 123-bit depth-`d` PCD theorem over
ONE shared `ByteAns` random oracle! -/
theorem compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hMod, hpinF, hclV, hchkV, hverA, hverV, htree, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  obtain ⟨vO, hvO, hOuterBound⟩ :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  refine ⟨hMod, hpinF, hclV, hchkV, hverA, hverV, htree, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R specO Class κ hκ0 hK A adv Q hQ outerOut rootI
    hCl WI hWI d NS NTO NO Q_in W_in workO workI
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in :=
    jointInnerAdv_queryBound specO hQ outerOut
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hInnerProb⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK ((Digest × A) × Bool)
      (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) :=
    hOuterBound ((Digest × Digest) × A)
      (jointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
      (NS + Q) (jointOuterAdv_queryBound hNS_QB hQ) outerOut
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI (CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  have h123 : workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 ≤ (workO + workI) / 2 ^ 123 :=
    outer123_7_add_aggr123_le (Nat.cast_nonneg _)
  have h122 : (workO + workI) / (2 : ℝ) ^ 123 ≤ max workO workI / 2 ^ 122 :=
    outer123_add_aggr123_le.2
  have hSum123 :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in :=
    calc _ ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := hUnion
      _ ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := add_le_add h123 le_rfl
  have hMax122 :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in :=
    calc _ ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := hSum123
      _ ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := add_le_add h122 le_rfl
  exact ⟨hUnion, hSum123, hMax122⟩

/-- Default `2^39` specialization of `compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap`
directly over standard `VmChildStatement`. -/
theorem compiled_ixvm_outer_zk_vset_e2e_bits_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) hP hpre LO hret hsysO hckO hwO hrwO hmlO
      hrootO hkcO hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans
      c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Closed Hiding (`--stark-zk`) Outer E2E.** -/
theorem compiled_ixvm_outer_zk_vset_concrete_kappa_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          let workTotal : ℝ := workO + workI
          (∀ k : Fin d, κ k Q_in ≤ workTotal / 2 ^ 124) →
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ (1 + (d : ℝ)) * (workTotal / 2 ^ 123) ∧
            (workTotal ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (workTotal ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  obtain ⟨-, -, -, -, -, -, -, vO, hvO, vA, hvA, vV, hvV, hjoint⟩ :=
    compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) hP hpre LO hret hsysO hckO hwO hrwO hmlO
      hrootO hkcO hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans
      c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R specO Class κ hκ0 hK A adv Q hQ outerOut rootI
    hCl WI hWI d NS NTO NO Q_in W_in workO workI workTotal hκ
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, -, hTot, -⟩ :=
    hjoint execChildren children calls Class κ hκ0 hK A adv Q hQ outerOut rootI hCl WI hWI d
  exact ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, outer_aggr_concrete_kappa_123 hTot hκ (by positivity)⟩

/-- **Canonical-Decoder 19-Shape Closed Hiding (`--stark-zk`) Outer E2E (`rowCap ≤ 2^39`, ZERO
Global BLAKE3 Injectivity).** -/
theorem compiled_ixvm_outer_zk_canonical_vset_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hLeaf : ∀ (a : Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl →
      AggregateSpec.AggrTreeLeafProps sem batchClaim (digest32OfDigest8 a) tbl
        (AggregateSpec.canonicalAggrDecodersOn tbl))
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
      ∃ w : AggregatePure.AggrStepWitness,
        CompiledAggrStepWitness sourceA entryA a b w ∧
        ∀ (t : AggregatePure.AggrTreeWitness) (tbl : List ByteArray),
          t.rootStep = w →
          AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
          AggregateSpec.AggrTreeCovered tbl t →
          AggregateSpec.AllTreeChildrenPinnedAdmissible t →
          AggregateSpec.Blake3CollisionWitness tbl ∨
          (AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
           Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b))) ∧
           _root_.Aggr.AggrDerivation19 sem batchClaim
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)) ∧
           _root_.Aggr.AggrNodeHolds sem
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)))) ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ (t : AggregatePure.AggrTreeWitness) (tbl : List ByteArray),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.Blake3CollisionWitness tbl ∨
                  (AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                   Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b))) ∧
                   _root_.Aggr.AggrDerivation19 sem batchClaim
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)) ∧
                   _root_.Aggr.AggrNodeHolds sem
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, htree, vO, hvO, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) hP hpre LO hret hsysO hckO hwO hrwO hmlO
      hrootO hkcO hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans
      c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, hclV, hchkV, ?_, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  · intro a b bytes hbatch
    obtain ⟨w, hw, hbr⟩ := htree hbatch
    refine ⟨w, hw, fun t tbl hroot hsub hcov hadm => ?_⟩
    rcases AggregateSpec.blake3BindingOn_or_collision tbl with hB | hCol
    · exact Or.inr (hbr (AggregateSpec.AggrTreeBuildCtx.ofCanonical hB (hLeaf a tbl hB))
        t hroot hsub hcov hadm)
    · exact Or.inl hCol
  · intro execChildren children calls R specO Class κ hκ0 hK A adv Q hQ outerOut rootI
      hCl WI hWI d NS NTO NO Q_in W_in workO workI
    obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hprob⟩ :=
      hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ outerOut rootI
        hCl WI hWI d
    refine ⟨Valid, ch, hV, ?_, hLeafV, hG, hVm, hprob⟩
    intro l n hval hAggr
    obtain ⟨a, b, w, hw, hexec, hbr⟩ := hAggrBr l n hval hAggr
    refine ⟨a, b, w, hw, hexec, fun t tbl hroot hsub hcov hadm => ?_⟩
    rcases AggregateSpec.blake3BindingOn_or_collision tbl with hB | hCol
    · exact Or.inr (hbr (AggregateSpec.AggrTreeBuildCtx.ofCanonical hB (hLeaf a tbl hB))
        t hroot hsub hcov hadm)
    · exact Or.inl hCol

/-! ## Section 4: EP1 Compiled Verifier (`OuterCompiledSound`) & 4-Hop `LeanTiling2V1` (`OuterTiling2Sound`) Bridges -/

/-- Shared 3-stage no-fixed 124-bit outer + 123-bit inner `CompiledIxVMAggrE2E` core
(`OuterSoundNoFixedBits124`). -/
private theorem compiled_ixvm_outer_noFixed124_core_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {P : Profile} {vkO : ByteArray} {kO : Key} {sysO : System Goldilocks Digest}
    (hOuter124 : OuterSoundNoFixedBits124 P vkO kO sysO)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    ∃ (vO : CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fun G a => P.singleCheckOf G kO sysO a.claims a.proof)
        (ByteQueries.byteBatchQueries sysO.fri.numQueries P.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := outerTransparentNoFixedSpec P kO sysO hvO
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Unit × A) × Bool) → ByteNode),
          Class ((Unit × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries P.bounds.shards
          let Q_in := Q + NO
          let W_in : Bool → ℕ := fun b =>
            WI b + NO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NS + Q) + NO + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨-, -, -, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  obtain ⟨_, vO, hvO, hOuterBound⟩ := hOuter124
  refine ⟨vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R specO Class κ hκ0 hK A adv Q WO hQ hWO outerOut rootI
    hCl WI hWI d NS NO Q_in W_in workO workI
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV))
        (fun b =>
          specO.queryBoundSetupO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b +
          specO.queryBoundVerifyO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1))
        ((Unit × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerLBEq :
      (fun b =>
        specO.queryBoundSetupO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
        WI b +
        specO.queryBoundVerifyO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) =
      W_in := by
    funext b; simp [specO, outerTransparentNoFixedSpec, W_in, NO]
  rw [hInnerLBEq] at hInnerLB
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in := by
    intro k
    simpa [specO, outerTransparentNoFixedSpec, Q_in, NO] using
      jointInnerAdv_queryBound specO hQ outerOut k
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hInnerProb⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK ((Unit × A) × Bool)
      (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / 2 ^ 124 := by
    dsimp only [specO, outerTransparentNoFixedSpec]
    have hSetupEq := prob_outerNoFixed_setup_eq vO
      (jointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
      (encodeKey kO)
      (fun a => compactSingleOf kO.compactShape (outerOut a).1 (outerOut a).2)
      (fun p l =>
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
          P.verifyCompactSingleBytesOf G (encodeKey kO) (outerOut p.2).1
            (outerOut p.2).2 = true) ∧
        ¬ OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysO
          (VerifyBytesPinnedNoFixed.emptyTrace sysO) Goldilocks.toZMod P.bounds
          (compactSingleOf kO.compactShape (outerOut p.2).1 (outerOut p.2).2).preamble)
    rw [hSetupEq]
    exact hOuterBound ((Digest × Digest) × A)
      (jointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
      (NS + Q) (NS * 2 + WO)
      (jointOuterAdv_queryBound hNS_QB hQ)
      (jointOuterAdv_queryCost_v6Single hNS_QB hWO)
      outerOut
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI (CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  obtain ⟨h123, h122⟩ := outer124_add_aggr123_le (wO := workO) (wA := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hSum123 :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in :=
    calc _ ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := hUnion
      _ ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := add_le_add h123 le_rfl
  have hMax122 :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in :=
    calc _ ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := hSum123
      _ ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := add_le_add h122 le_rfl
  exact ⟨hUnion, hSum123, hMax122⟩

/-- **Route D EP1 Compiled Verifier (`verifyEp1BalancedCompiled`) → 3-Stage Compiled-IxVM-in-Aggr
`VSet.{u}` E2E (`compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap`):**
Directly composes `OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1` (accepting a
framed EP1 stdin `bs : ByteArray`) with `CompiledIxVMAggrE2E` on BOTH branches (`OuterSoundImportedBits124`
and `OuterSoundNoFixedBits124`), preserving exact Route D compatibility while adding the full
3-stage shared-oracle 122–123-bit ROM composition with compiled-IxVM consistency and 3-way `no-False`! -/
theorem compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest)
    (bs : ByteArray) (hbs : verifyEp1BalancedCompiled bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      outerAccepts false "balanced" vkBytes claimsBytes compactBytes = true ∧
      ∀ fixed : ByteArray, outerKeyCheck false "balanced" vkBytes fixed = true →
        ∃ P, outerProfile false "balanced" = some P ∧
          P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
          let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
          ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
              k.toSystem = some sys ∧ OuterSoundImportedBits124 P vkBytes k sys T ∧
              ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
                    OracleComp ByteAns Bool)
                (hvO : ComputesByteVerifier (fixedSingleCheckOf P k sys T)
                  (fixedRootQueries GoldilocksExt3.starkModel sys T +
                    ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) vO)
                (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
                (hvA : ComputesByteVerifier
                  (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
                  (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
                (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
                (hvV : ComputesByteVerifier
                  (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
                  (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
                ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
                  (children : Log ByteAns → ByteNode → List ByteNode)
                  (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
                  let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV
                    Pinned.proofMessagesBytes hvA hvV children calls
                  let specO := outerTransparentImportedSpec P k sys T hvO
                  ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
                  (∀ kk Q, 0 ≤ κ kk Q) →
                  ChildKnowledgeAfter
                    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
                    Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
                    (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
                  ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
                    (∀ p, (adv p).QueryBound Q) →
                    (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
                    ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
                      (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
                    Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
                    ∀ WI : Bool → ℕ,
                    (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
                    ∀ d : ℕ,
                    let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
                      fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
                    let NTO := fixedRootQueries GoldilocksExt3.starkModel sys T
                    let NO := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
                    let Q_in := NTO + Q + (NTO + NO)
                    let W_in : Bool → ℕ := fun b =>
                      NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
                      WI b +
                      (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
                    let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
                    let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
                    ∃ (Valid : Log ByteAns → ByteNode → Prop)
                      (ch : Log ByteAns → ByteNode → List ByteNode),
                      (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                        CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
                      (∀ l n, Valid l n → IsAggrNode kA kV n →
                        ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                          CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                          ∀ {tbl : List ByteArray}
                            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                            (t : AggregatePure.AggrTreeWitness),
                            t.rootStep = w →
                            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                            AggregateSpec.AggrTreeCovered tbl t →
                            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                            _root_.Aggr.AggrDerivation19 sem batchClaim
                              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                      (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
                      (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
                      (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
                      let p := prob (fun out l =>
                          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                          out.2 = true ∧
                          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                        (threeStageJointExp
                          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                          specO adv outerOut R.verifier rootI) []
                      p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
                      p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
                      p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in) ∨
           (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
              OuterSoundNoFixedBits124 P vkBytes k sys ∧
              ∃ (vO : CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
                    OracleComp ByteAns Bool)
                (hvO : ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof)
                  (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) vO)
                (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
                (hvA : ComputesByteVerifier
                  (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
                  (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
                (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
                (hvV : ComputesByteVerifier
                  (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
                  (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
                ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
                  (children : Log ByteAns → ByteNode → List ByteNode)
                  (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
                  let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV
                    Pinned.proofMessagesBytes hvA hvV children calls
                  let specO := outerTransparentNoFixedSpec P k sys hvO
                  ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
                  (∀ kk Q, 0 ≤ κ kk Q) →
                  ChildKnowledgeAfter
                    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
                    Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
                    (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
                  ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
                    (∀ p, (adv p).QueryBound Q) →
                    (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
                    ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
                      (rootI : (Digest × Digest) × ((Unit × A) × Bool) → ByteNode),
                    Class ((Unit × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
                    ∀ WI : Bool → ℕ,
                    (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
                    ∀ d : ℕ,
                    let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
                      fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
                    let NO := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
                    let Q_in := Q + NO
                    let W_in : Bool → ℕ := fun b =>
                      WI b + NO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
                    let workO : ℝ := (((NS + Q) + NO + (NS * 2 + WO) : ℕ) : ℝ)
                    let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
                    ∃ (Valid : Log ByteAns → ByteNode → Prop)
                      (ch : Log ByteAns → ByteNode → List ByteNode),
                      (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                        CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
                      (∀ l n, Valid l n → IsAggrNode kA kV n →
                        ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                          CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                          ∀ {tbl : List ByteArray}
                            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                            (t : AggregatePure.AggrTreeWitness),
                            t.rootStep = w →
                            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                            AggregateSpec.AggrTreeCovered tbl t →
                            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                            _root_.Aggr.AggrDerivation19 sem batchClaim
                              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                      (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
                      (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
                      (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
                      let p := prob (fun out l =>
                          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                          out.2 = true ∧
                          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                        (threeStageJointExp
                          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                          specO adv outerOut R.verifier rootI) []
                      p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
                      p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
                      p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in)) := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hdec, hacc, hrest⟩ :=
    verifyEp1BalancedCompiled_sound_bits_124_ep1 bs hbs
  refine ⟨vkBytes, claimsBytes, compactBytes, hdec, hacc, fun fixed hk => ?_⟩
  obtain ⟨P, hP, hv, hbranch⟩ := hrest fixed hk
  refine ⟨P, hP, hv, ?_⟩
  rcases hbranch with ⟨T, k, sys, hT, hd, hks, hs124⟩ | ⟨k, sys, hd, hks, hs124⟩
  · refine Or.inl ⟨T, k, sys, hT, hd, hks, hs124, ?_⟩
    obtain ⟨_, _, _, _, vO, hvO, hO124⟩ := hs124
    obtain ⟨_, _, _, _, _, _, _, vO', hvO', vA, hvA, vV, hvV, hjoint⟩ :=
      compiled_ixvm_outer_transparent_stmt_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
        (OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod P.bounds)
        ⟨vO, hvO, hO124⟩
        hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
        hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    have hSpecEq : (outerTransparentImportedSpec P k sys T hvO').withStmt
        (fun _ cp => OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T
          Goldilocks.toZMod P.bounds
          (compactSingleOf (keyWith k default).compactShape cp.1 cp.2).preamble) =
        outerTransparentImportedSpec P k sys T hvO' :=
      threeStageOuterSpec_withStmt_self _
    exact ⟨vO', hvO', vA, hvA, vV, hvV, fun execChildren children calls => by
      simpa only [hSpecEq] using hjoint execChildren children calls⟩
  · refine Or.inr ⟨k, sys, hd, hks, hs124, ?_⟩
    exact compiled_ixvm_outer_noFixed124_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
      hs124 hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans
      c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **4-Hop `LeanTiling2V1` Outer-to-Inner Mirror Boundary Predicate (`OuterTiling2SingleMirrorBridge`):**
Encapsulates the remaining deterministic mirror gap between `OuterTiling2SingleSourceHolds L`
(`MultiStark.StarkShrinkNarrow` Option C `EvalFn` / `Periodic.compactRom`) and an outer-to-inner
root predicate `Holds : BatchPreamble Goldilocks Digest → Prop` (in particular
`OuterMirrorLenientHolds` or `RecursionEntryMirrorLenient`).

**Transparent Boundary Documentation:** `MultiStark.recursionProgram` has a complete automated
mirror (`Refine.Outer.EntryH2.recursionMirrorH2_lenient`), whereas `MultiStark.StarkShrinkNarrow`
(Option B & Option C 1..4-hop shrinker programs) currently ends at
`OuterTiling2{Mixed,Single}SourceHolds` (`Aiur.Modules.Prepared.EvalFn`). Whenever a mirror bridge
from `OuterTiling2SingleSourceHolds` to `Holds` is supplied, ALL probabilistic 122–124-bit bounds,
ROM union bounds, and compiled-IxVM `VSet.{u}` conclusions compose with ZERO changes. -/
structure OuterTiling2SingleMirrorBridge (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (L : OuterTiling2SingleLink sys T) where
  Holds : BatchPreamble Goldilocks Digest → Prop
  toMirror : ∀ pre, OuterTiling2SingleSourceHolds L pre → Holds pre

/-- Canonical identity mirror bridge at `Holds := OuterTiling2SingleSourceHolds L` (non-vacuity
control and direct use when `EvalFn` is the target). -/
def OuterTiling2SingleMirrorBridge.refl {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2SingleLink sys T) :
    OuterTiling2SingleMirrorBridge sys T L where
  Holds := OuterTiling2SingleSourceHolds L
  toMirror := fun _ h => h

/-- Option B (`MixedCompact`) mirror bridge predicate (`OuterTiling2MixedSourceHolds`). -/
structure OuterTiling2MixedMirrorBridge (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (L : OuterTiling2MixedLink sys T) where
  Holds : BatchPreamble Goldilocks Digest → Prop
  toMirror : ∀ pre, OuterTiling2MixedSourceHolds L pre → Holds pre

/-- Canonical identity Option B mirror bridge. -/
def OuterTiling2MixedMirrorBridge.refl {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (L : OuterTiling2MixedLink sys T) :
    OuterTiling2MixedMirrorBridge sys T L where
  Holds := OuterTiling2MixedSourceHolds L
  toMirror := fun _ h => h

/-- **Deterministic Composition from `OuterTiling2SingleMirrorBridge` at `OuterMirrorLenientHolds`
→ `verifyMultiStarkProofPureF` / `verifyBatchBytesPinnedWeak`:** whenever a `StarkShrinkNarrow`
hop-refinement proof delivers `OuterMirrorLenientHolds`, Section 2's mirror-to-weak-pinned
bridge applies verbatim up to a concrete 256-bit BLAKE3 collision! -/
theorem outerTiling2SingleMirrorBridge_to_pinnedWeak_of_fuel64
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (L : OuterTiling2SingleLink sys T)
    (hHop : ∀ pre, OuterTiling2SingleSourceHolds L pre → OuterMirrorLenientHolds pre)
    {pre : BatchPreamble Goldilocks Digest} (hSrc : OuterTiling2SingleSourceHolds L pre)
    {a b : Digest8}
    (hclaims : batchClaimsFp pre =
      [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a ++ List.ofFn b)])
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8 (_root_.Address.blake3Pure cb₀) = b)
    (hClose : ∀ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
      packDigest8 (_root_.Address.blake3Pure kb) = a →
      verifyMultiStarkProofPureF fuel sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1 →
      fuel ≤ 64 ∧
      VerifierEntries.streamsFit
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = true ∧
      WireBridge.claimsAtMostOneOk
        (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val
        (StarkWire.readClaims (WireBridge.ofBytes cb₀.data.toList)).val = 1 ∧
      ∃ k : Key, decodeKey kb = some k ∧ Pinned.keyOk k = true ∧
        FixedTables.programKeyBoundsOk kb = true) :
    (∃ (kb pb : ByteArray),
      packDigest8 (_root_.Address.blake3Pure kb) = a ∧
      Pinned.verifyBatchBytesPinnedWeak kb cb₀ pb = true) ∨
    (∃ cb : ByteArray, cb ≠ cb₀ ∧
      _root_.Address.blake3Pure cb = _root_.Address.blake3Pure cb₀) :=
  outerMirrorLenient_to_pinnedWeak_of_fuel64 (hHop pre hSrc) hclaims cb₀ hcb₀ hb₀ hClose

/-- **Option C (`SingleCircuit`, UNGUARDED) 4-Hop `LeanTiling2V1` Outer → Compiled-IxVM-in-Aggr
`VSet.{u}` 122–123-Bit E2E:**
Composes `OuterTiling2Sound.outerVerify_tiling2Single_sound` (polymorphic in `balance` and
`rejectInactive`, discharged to 124 bits) + optional `OuterTiling2SingleMirrorBridge` with
`CompiledIxVMAggrE2E` over ONE shared `ByteAns` random oracle! -/
theorem compiled_ixvm_tiling2_single_outer_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (bridge : OuterTiling2SingleMirrorBridge sysO TO LO)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => bridge.Holds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨P', pre', k', sys', hP', -, hd', hs', hwO, _⟩ := outerTiling2KeyCheckPinnedVk_spec hkO
  rw [hP] at hP'; cases hP'
  rw [hdecO] at hd'; cases hd'
  rw [hsysO] at hs'; cases hs'
  have hS1 : Pf.bounds.shards = 1 := by
    unfold outerTiling2Profile outerProfile at hP
    split at hP <;> simp at hP <;> subst hP <;> rfl
  have hFT : fixedTraceOk sysO TO = true := by
    simpa [CertiFri.P3.KeyChecked.fixedTraceOk_eq] using hTO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_tiling2Single_sound hP hpre LO hdecO hsysO hkO hTO hRootO
  have hOuter124 :
      let N := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel sysO TO
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ bridge.Holds
                  (compactSingleOf (keyWith keyO default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary keyO sysO TO adv)
                fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
    refine ⟨vO, hvO, fun A adv Q W hQ hW output => ?_⟩
    have hhtb := htb A adv Q W hQ hW output
    refine TightBound.prob_le_of_min_le (le_trans ?_ hhtb)
      (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT Q W)
    exact prob_mono (fun out l hE => ⟨hE.1, fun hsrc => hE.2 (bridge.toMirror _ hsrc)⟩) _ _
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vO', hvO', vA, hvA, vV, hvV, hjoint⟩ :=
    compiled_ixvm_outer_transparent_stmt_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
      bridge.Holds hOuter124
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hpinF, hclV, hchkV, vO', hvO', vA, hvA, vV, hvV, hjoint⟩

/-- **Option C (`SingleCircuit`, live `OuterCompact.outerVerify_sound` fixed-trace bytes!)**
No offline `hRoot` or `hT` hypotheses required: `outerVerify_tiling2Single_sound_of_outerVerify`
discharges them automatically from `outerAccepts` + `outerKeyCheck`! -/
theorem compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {profile : String} {vkBytesO claims proof fixed : ByteArray}
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (bridge : OuterTiling2SingleMirrorBridge sysO TO LO)
    (hacc : outerAccepts false profile vkBytesO claims proof = true)
    (hkO : outerKeyCheck false profile vkBytesO fixed = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hfixedO : fixedTraceOfBytes fixed = some TO)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfile false profile = some Pf ∧
      Pf.verifyCompactSingleBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
            OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
          (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => bridge.Holds
              (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          (∀ k Q, 0 ≤ κ k Q) →
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
              (∀ l n, Valid l n → IsAggrNode kA kV n →
                ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                  CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                  ∀ {tbl : List ByteArray}
                    (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                    (t : AggregatePure.AggrTreeWitness),
                    t.rootStep = w →
                    AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                    AggregateSpec.AggrTreeCovered tbl t →
                    AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                    AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                    Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                      (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                    _root_.Aggr.AggrDerivation19 sem batchClaim
                      (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
              (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
              (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, pre, k', hP, hpre, hdec', hv, hcase⟩ := outerVerify_hypotheses hacc hkO
  rw [hdecO] at hdec'; cases hdec'
  have hS1 : Pf.bounds.shards = 1 := outerProfile_shards_eq_one hP
  obtain ⟨Pf', hP, hv', vO, hvO, htb⟩ :=
    outerVerify_tiling2Single_sound_of_outerVerify LO hacc hkO hdecO hsysO hfixedO
  rcases hcase with hnf | ⟨T', hT', himp⟩
  · exfalso
    obtain ⟨sys', hsys', -, -, hnone, -⟩ := CertiFri.P3.KeyChecked.keyChecksOneShardNoFixed_spec hnf
    cases hsysO.symm.trans hsys'
    have h0 : (sysO.preprocessedIndices.getD 0 none).isSome = true := LO.packedFixed.hasFixed
    cases hidx : sysO.preprocessedIndices[0]? with
    | none => simp [Array.getD_eq_getD_getElem?, hidx] at h0
    | some opt =>
      have hall := Array.all_eq_true_iff_forall_mem.mp hnone opt (Array.mem_of_getElem? hidx)
      simp only [Array.getD_eq_getD_getElem?, hidx, Option.getD_some] at h0
      cases opt <;> simp at hall h0
  · rw [hfixedO] at hT'; cases hT'
    obtain ⟨k', sys', hd', hs', hwO, _, hFT, _, _⟩ :=
      CertiFri.P3.KeyChecked.keyChecksOneShardImported_spec himp
    rw [hdecO] at hd'; cases hd'
    rw [hsysO] at hs'; cases hs'
    have hS1' : Pf'.bounds.shards = 1 := outerProfile_shards_eq_one hP
    have hOuter124 :
        let N := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf'.bounds.shards
        let NT := fixedRootQueries GoldilocksExt3.starkModel sysO TO
        ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf' keyO sysO TO) (NT + N) verifyM ∧
          ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
            (∀ vk, (adv vk).QueryBound Q) →
            (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
            ∀ output : A → ByteArray × ByteArray,
              prob (fun out l =>
                  (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                    Pf'.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
                      (output out.1.2).1 (output out.1.2).2 = true) ∧
                  ¬ bridge.Holds
                    (compactSingleOf (keyWith keyO default).compactShape (output out.1.2).1
                      (output out.1.2).2).preamble)
                (byteExperiment verifyM (keyedAdversary keyO sysO TO adv)
                  fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape (output p.2).1
                    (output p.2).2)) [] ≤
                (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
      refine ⟨vO, hvO, fun A adv Q W hQ hW output => ?_⟩
      have hhtb := htb A adv Q W hQ hW output
      refine TightBound.prob_le_of_min_le (le_trans ?_ hhtb)
        (outerImported_tightBound_bits_124 hS1' hsysO hwO hFT Q W)
      exact prob_mono (fun out l hE => ⟨hE.1, fun hsrc => hE.2 (bridge.toMirror _ hsrc)⟩) _ _
    obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vO', hvO', vA, hvA, vV, hvV, hjoint⟩ :=
      compiled_ixvm_outer_transparent_stmt_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
        bridge.Holds hOuter124
        hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
        hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    exact ⟨Pf', hP, hv', hMod, hpinF, hclV, hchkV, vO', hvO', vA, hvA, vV, hvV, hjoint⟩

/-- **Option B (`MixedCompact`, STRICT UNGUARDED `outerProfileStrict false`) 4-Hop `LeanTiling2V1`
Outer → Compiled-IxVM-in-Aggr `VSet.{u}` 122–123-Bit E2E:**
Composes `OuterTiling2Sound.outerVerify_tiling2Mixed_sound_of_outerCompactStrict` (closing
`Admissible.fixedActiveOk` automatically!) with `CompiledIxVMAggrE2E` over ONE shared `ByteAns`
random oracle. -/
theorem compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (bridge : OuterTiling2MixedMirrorBridge sysO TO LO)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => bridge.Holds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨P', pre', k', sys', hP', -, hd', hs', hwO, _⟩ := outerTiling2KeyCheckPinnedVk_spec hkO
  have hPT : outerTiling2Profile false true profile = some Pf := by
    rwa [← outerProfileStrict_eq_outerTiling2Profile]
  rw [hPT] at hP'; cases hP'
  rw [hdecO] at hd'; cases hd'
  rw [hsysO] at hs'; cases hs'
  have hS1 : Pf.bounds.shards = 1 := by
    unfold outerProfileStrict outerProfile at hP
    split at hP <;> simp at hP <;> subst hP <;> rfl
  have hFT : fixedTraceOk sysO TO = true := by
    simpa [CertiFri.P3.KeyChecked.fixedTraceOk_eq] using hTO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_tiling2Mixed_sound_of_outerCompactStrict hP hpre LO hdecO hsysO hkO hTO hRootO
  have hOuter124 :
      let N := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel sysO TO
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ bridge.Holds
                  (compactSingleOf (keyWith keyO default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary keyO sysO TO adv)
                fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 := by
    refine ⟨vO, hvO, fun A adv Q W hQ hW output => ?_⟩
    have hhtb := htb A adv Q W hQ hW output
    refine TightBound.prob_le_of_min_le (le_trans ?_ hhtb)
      (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT Q W)
    exact prob_mono (fun out l hE => ⟨hE.1, fun hsrc => hE.2 (bridge.toMirror _ hsrc)⟩) _ _
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vO', hvO', vA, hvA, vV, hvV, hjoint⟩ :=
    compiled_ixvm_outer_transparent_stmt_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
      bridge.Holds hOuter124
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hpinF, hclV, hchkV, vO', hvO', vA, hvA, vV, hvV, hjoint⟩

/-- **Option B (`MixedCompact`, GUARDED `outerProfile false`) 4-Hop `LeanTiling2V1` Outer →
Compiled-IxVM-in-Aggr `VSet.{u}` 122–123-Bit E2E:**
Under `outerProfile false` and `outerKeyCheckPinnedVk`, concludes guarded source soundness
`OuterTiling2MixedSourceHoldsGuarded LO` (`Admissible.fixedActiveOk` guard) alongside full inner
`CompiledIxVMAggrE2E` soundness! -/
theorem compiled_ixvm_tiling2_mixed_guarded_outer_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerKeyCheckPinnedVk profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterTiling2MixedSourceHoldsGuarded LO
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨P', pre', k', sys', hP', -, hd', hs', hwO, _⟩ := outerKeyCheckPinnedVk_spec hkO
  rw [hP] at hP'; cases hP'
  rw [hdecO] at hd'; cases hd'
  rw [hsysO] at hs'; cases hs'
  have hS1 : Pf.bounds.shards = 1 := outerProfile_shards_eq_one hP
  have hFT : fixedTraceOk sysO TO = true := by
    simpa [CertiFri.P3.KeyChecked.fixedTraceOk_eq] using hTO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_tiling2Mixed_sound_of_outerCompact hP hpre LO hdecO hsysO hkO hTO hRootO
  have hOuter124 :
      let N := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel sysO TO
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2MixedSourceHoldsGuarded LO
                  (compactSingleOf (keyWith keyO default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary keyO sysO TO adv)
                fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 :=
    ⟨vO, hvO, fun A adv Q W hQ hW output =>
      TightBound.prob_le_of_min_le (htb A adv Q W hQ hW output)
        (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT Q W)⟩
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vO', hvO', vA, hvA, vV, hvV, hjoint⟩ :=
    compiled_ixvm_outer_transparent_stmt_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
      (OuterTiling2MixedSourceHoldsGuarded LO) hOuter124
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hpinF, hclV, hchkV, vO', hvO', vA, hvA, vV, hvV, hjoint⟩

/-- **Route D Compiled EP1 `"balanced"` → Option C (`SingleCircuit`, 4-Hop `LeanTiling2V1`)
3-Stage Compiled-IxVM-in-Aggr `VSet.{u}` E2E (122–123 bits, UNGUARDED):**
Lifts `verifyEp1BalancedCompiled bs = true` directly via
`verifyEp1BalancedCompiled_tiling2Single_sound_bits_124_ep1` into 3-stage shared-oracle
122–123-bit ROM soundness over unguarded `OuterTiling2SingleSourceHolds` + compiled-IxVM
`VSet.{u}` consistency & 3-way run-hashed `no-False`! -/
theorem compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest)
    (bs : ByteArray) (hbs : verifyEp1BalancedCompiled bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      outerAccepts false "balanced" vkBytes claimsBytes compactBytes = true ∧
      ∀ (fixed : ByteArray) (keyO : Key) (sysO : System Goldilocks Digest)
        (TO : FixedTrace Goldilocks),
        outerKeyCheck false "balanced" vkBytes fixed = true →
        decodeKey vkBytes = some keyO →
        keyO.toSystem = some sysO →
        fixedTraceOfBytes fixed = some TO →
        ∀ LO : OuterTiling2SingleLink sysO TO,
          ∃ Pf, outerProfile false "balanced" = some Pf ∧
            Pf.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
            Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
            let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
            IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
            ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
            (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
            ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
                  OracleComp ByteAns Bool)
              (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
                (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
                  ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
              (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
              (hvA : ComputesByteVerifier
                (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
                (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
              (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
              (hvV : ComputesByteVerifier
                (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
                (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
              ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
                (children : Log ByteAns → ByteNode → List ByteNode)
                (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
                let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV
                  Pinned.proofMessagesBytes hvA hvV children calls
                let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
                  (fun _ cp => OuterTiling2SingleSourceHolds LO
                    (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
                ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
                (∀ k Q, 0 ≤ κ k Q) →
                ChildKnowledgeAfter
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
                  Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
                  (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
                ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
                  (∀ p, (adv p).QueryBound Q) →
                  (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
                  ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
                    (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
                  Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
                  ∀ WI : Bool → ℕ,
                  (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
                  ∀ d : ℕ,
                  let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
                    fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
                  let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
                  let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
                  let Q_in := NTO + Q + (NTO + NO)
                  let W_in : Bool → ℕ := fun b =>
                    NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
                    WI b +
                    (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
                  let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
                  let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
                  ∃ (Valid : Log ByteAns → ByteNode → Prop)
                    (ch : Log ByteAns → ByteNode → List ByteNode),
                    (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                      CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
                    (∀ l n, Valid l n → IsAggrNode kA kV n →
                      ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                        CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                        ∀ {tbl : List ByteArray}
                          (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                          (t : AggregatePure.AggrTreeWitness),
                          t.rootStep = w →
                          AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                          AggregateSpec.AggrTreeCovered tbl t →
                          AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                          AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                          Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                            (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                          _root_.Aggr.AggrDerivation19 sem batchClaim
                            (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                          _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                    (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
                    (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
                    (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
                    let p := prob (fun out l =>
                        specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                        out.2 = true ∧
                        (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                          CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                      (threeStageJointExp
                        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                        specO adv outerOut R.verifier rootI) []
                    p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
                    p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
                    p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc, hbody⟩ :=
    verifyEp1BalancedCompiled_tiling2Single_sound_bits_124_ep1 bs hbs
  refine ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc,
    fun fixed keyO sysO TO hkO hdecO hsysO hfixedO LO => ?_⟩
  obtain ⟨Pf, hP, hv, vO, hvO, hbound⟩ := hbody fixed keyO sysO TO hkO hdecO hsysO hfixedO LO
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vO', hvO', vA, hvA, vV, hvV, hjoint⟩ :=
    compiled_ixvm_outer_transparent_stmt_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
      (OuterTiling2SingleSourceHolds LO) ⟨vO, hvO, hbound⟩
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hpinF, hclV, hchkV, vO', hvO', vA, hvA, vV, hvV, hjoint⟩

/-- **Route D Strict Compiled EP1 `"balanced"` → Option B (`MixedCompact`, 4-Hop `LeanTiling2V1`)
3-Stage Compiled-IxVM-in-Aggr `VSet.{u}` E2E (122–123 bits, UNGUARDED):**
Lifts `verifyEp1BalancedCompiledStrict bs = true` directly via
`verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_bits_124_ep1` into 3-stage shared-oracle
122–123-bit ROM soundness over UNGUARDED `OuterTiling2MixedSourceHolds` + compiled-IxVM
`VSet.{u}` consistency & 3-way run-hashed `no-False`! -/
theorem compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest)
    (bs : ByteArray) (hbs : verifyEp1BalancedCompiledStrict bs = true) :
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      outerAcceptsStrict false "balanced" vkBytes claimsBytes compactBytes = true ∧
      ∀ (fixed : ByteArray) (keyO : Key) (sysO : System Goldilocks Digest)
        (TO : FixedTrace Goldilocks),
        outerKeyCheck false "balanced" vkBytes fixed = true →
        decodeKey vkBytes = some keyO →
        keyO.toSystem = some sysO →
        fixedTraceOfBytes fixed = some TO →
        ∀ LO : OuterTiling2MixedLink sysO TO,
          ∃ Pf, outerProfileStrict false "balanced" = some Pf ∧
            Pf.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
            Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
            let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
            IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
            ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
            (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
            ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
                  OracleComp ByteAns Bool)
              (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
                (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
                  ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
              (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
              (hvA : ComputesByteVerifier
                (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
                (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
              (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
              (hvV : ComputesByteVerifier
                (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
                (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
              ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
                (children : Log ByteAns → ByteNode → List ByteNode)
                (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
                let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV
                  Pinned.proofMessagesBytes hvA hvV children calls
                let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
                  (fun _ cp => OuterTiling2MixedSourceHolds LO
                    (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
                ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
                (∀ k Q, 0 ≤ κ k Q) →
                ChildKnowledgeAfter
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
                  Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
                  (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
                ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
                  (∀ p, (adv p).QueryBound Q) →
                  (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
                  ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
                    (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
                  Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
                  ∀ WI : Bool → ℕ,
                  (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
                  ∀ d : ℕ,
                  let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
                    fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
                  let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
                  let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
                  let Q_in := NTO + Q + (NTO + NO)
                  let W_in : Bool → ℕ := fun b =>
                    NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
                    WI b +
                    (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
                  let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
                  let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
                  ∃ (Valid : Log ByteAns → ByteNode → Prop)
                    (ch : Log ByteAns → ByteNode → List ByteNode),
                    (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                      CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
                    (∀ l n, Valid l n → IsAggrNode kA kV n →
                      ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                        CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                        ∀ {tbl : List ByteArray}
                          (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                          (t : AggregatePure.AggrTreeWitness),
                          t.rootStep = w →
                          AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                          AggregateSpec.AggrTreeCovered tbl t →
                          AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                          AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                          Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                            (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                          _root_.Aggr.AggrDerivation19 sem batchClaim
                            (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                          _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                    (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
                    (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
                    (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
                    let p := prob (fun out l =>
                        specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                        out.2 = true ∧
                        (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                          CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                      (threeStageJointExp
                        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                        specO adv outerOut R.verifier rootI) []
                    p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
                    p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
                    p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc, hbody⟩ :=
    verifyEp1BalancedCompiledStrict_tiling2Mixed_sound_bits_124_ep1 bs hbs
  refine ⟨vkBytes, claimsBytes, compactBytes, hframe, hacc,
    fun fixed keyO sysO TO hkO hdecO hsysO hfixedO LO => ?_⟩
  obtain ⟨Pf, hP, hv, vO, hvO, hbound⟩ := hbody fixed keyO sysO TO hkO hdecO hsysO hfixedO LO
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vO', hvO', vA, hvA, vV, hvV, hjoint⟩ :=
    compiled_ixvm_outer_transparent_stmt_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
      (OuterTiling2MixedSourceHolds LO) ⟨vO, hvO, hbound⟩
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hpinF, hclV, hchkV, vO', hvO', vA, hvA, vV, hvV, hjoint⟩

/-! ## Section 5: Production Handwritten Aggregator (`Ix.Cert.Aggr.EndToEnd`) & `CompiledLeaf` Bridges -/

section EndToEndAndCompiledLeafBridges

open Ix.Cert.Aggr
open Ix.DynamicLink
open _root_.Aggr

/-- Any `PinnedAcceptedAggrTree` over an unlinked, binding-discharged `CheckEnv` root establishes
`Valid mode.bindingOf Ax x` for all `x ∈ S` AND zero Mode 3a external dynamic-circuit discharges. -/
theorem pinnedAcceptedAggrTree_checkEnv_sound
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → Valid b Ax y) → Valid b Ax x)
    {mode : ValidatorMode _root_.Address} {S Ax : _root_.Address → Prop}
    (hDis : mode.isBindingDischarged = true)
    (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
      (.checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False))) :
    (∀ x, S x → Valid mode.bindingOf Ax x) ∧
    t.dynamicLinkDischarges = 0 := by
  have hUnl : mode.isLinked = false := by
    cases mode <;> simp [ValidatorMode.isBindingDischarged, ValidatorMode.isLinked] at hDis ⊢
  exact ⟨aggrDerivation19_checkEnv_sound hWf hStep hDis t.toDerivation19,
    t.unlinked_zero_dynamicLinkDischarges hUnl⟩

/-- Finite-acyclic variant of `pinnedAcceptedAggrTree_checkEnv_sound`. -/
theorem pinnedAcceptedAggrTree_checkEnv_sound_of_finite_acyclic
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    {mode : ValidatorMode _root_.Address} {S Ax : _root_.Address → Prop}
    (L : List _root_.Address)
    (hFin : ∀ x, S x → x ∈ L)
    (hAcyc : ∀ x, S x → ¬ DepPath (fun a b => S a ∧ S b ∧ sem.Dep a b) x x)
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → Valid b Ax y) → Valid b Ax x)
    (hDis : mode.isBindingDischarged = true)
    (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
      (.checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False))) :
    (∀ x, S x → Valid mode.bindingOf Ax x) ∧
    t.dynamicLinkDischarges = 0 := by
  have hUnl : mode.isLinked = false := by
    cases mode <;> simp [ValidatorMode.isBindingDischarged, ValidatorMode.isLinked] at hDis ⊢
  exact ⟨aggrDerivation19_checkEnv_sound_of_finite_acyclic L hFin hAcyc hStep hDis t.toDerivation19,
    t.unlinked_zero_dynamicLinkDischarges hUnl⟩

/-- Any `PinnedAcceptedAggrTree` rooted at a Mode 3a linked validator (`12`) certifies
`Valid b Ax Linked x` for every `x ∈ S`. -/
theorem pinnedAcceptedAggrTree_linked_checkEnv_sound
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : _root_.Address → (_root_.Address → Prop) → (LinkedCircuitEntry → Prop) →
      _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x)
    {b : _root_.Address} {S Ax : _root_.Address → Prop} {Linked : LinkedCircuitEntry → Prop}
    (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
      (.checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked)) :
    ∀ x, S x → Valid b Ax Linked x :=
  aggrDerivation19_linked_checkEnv_sound hWf hStep t.toDerivation19

/-- Finite-acyclic variant of `pinnedAcceptedAggrTree_linked_checkEnv_sound`. -/
theorem pinnedAcceptedAggrTree_linked_checkEnv_sound_of_finite_acyclic
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : _root_.Address → (_root_.Address → Prop) → (LinkedCircuitEntry → Prop) →
      _root_.Address → Prop}
    {b : _root_.Address} {S Ax : _root_.Address → Prop} {Linked : LinkedCircuitEntry → Prop}
    (L : List _root_.Address)
    (hFin : ∀ x, S x → x ∈ L)
    (hAcyc : ∀ x, S x → ¬ DepPath (fun a b => S a ∧ S b ∧ sem.Dep a b) x x)
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x)
    (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
      (.checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked)) :
    ∀ x, S x → Valid b Ax Linked x :=
  aggrDerivation19_linked_checkEnv_sound_of_finite_acyclic L hFin hAcyc hStep t.toDerivation19

/-- Any `PinnedAcceptedAggrTree` rooted at Shape 16 (`Catalog`) certifies `Valid b Ax x` for
every member `(b, S, Ax)` and every subject `x ∈ S`. -/
theorem pinnedAcceptedAggrTree_catalog_sound
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → Valid b Ax y) → Valid b Ax x)
    {members : (_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) → Prop}
    (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim (.catalogStmt members)) :
    ∀ b S Ax, members (b, S, Ax) → ∀ x, S x → Valid b Ax x :=
  aggrDerivation19_catalog_sound hWf hStep t.toDerivation19

/-- Finite-acyclic variant of `pinnedAcceptedAggrTree_catalog_sound`. -/
theorem pinnedAcceptedAggrTree_catalog_sound_of_finite_acyclic
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    {members : (_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) → Prop}
    (hMemberAcyc : ∀ b S Ax, members (b, S, Ax) →
      ∃ L : List _root_.Address, (∀ x, S x → x ∈ L) ∧
        (∀ x, S x → ¬ DepPath (fun a c => S a ∧ S c ∧ sem.Dep a c) x x))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → Valid b Ax y) → Valid b Ax x)
    (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim (.catalogStmt members)) :
    ∀ b S Ax, members (b, S, Ax) → ∀ x, S x → Valid b Ax x :=
  aggrDerivation19_catalog_sound_of_finite_acyclic hMemberAcyc hStep t.toDerivation19

/-- Any `PinnedAcceptedAggrTree` rooted at Shape 17 (`DynamicLink`) reifies via `EvalSound`
directly to `R x y`. -/
theorem pinnedAcceptedAggrTree_dynamicLink_sound
    {α β : Type} {accepts : TraceRelation}
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {s : DynamicLinkStatement}
    (hDLTrace : sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)
    {encode : α → β → Array UInt64} {R : α → β → Prop} {x : α} {y : β}
    (hEnc : encode x y = s.expectedMultiStarkClaim)
    (hBridge : EvalSound accepts s.circuit.vkDigest s.circuit.entryIdx encode R)
    (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim (.dynamicLinkStmt s)) :
    R x y :=
  reify_accepted_eval_trace
    (hDLTrace (aggrDerivation19_dynamicLink_sound t.toDerivation19))
    hEnc hBridge

/-- Exact correspondence between `CompiledLeaf.packDigest8F` and `IxVM.Refinement.packDigest`. -/
theorem baseToFp_packDigest8F_eq_packDigest (a : _root_.Address) :
    (CompiledLeaf.packDigest8F a).toList.map Ix.Cert.MultiStark.baseToFp =
      List.ofFn (IxVM.Refinement.packDigest a) := by
  apply List.ext_getElem
  · simp [CompiledLeaf.packDigest8F]
  · intro i hi1 hi2
    have hi8 : i < 8 := by simpa [CompiledLeaf.packDigest8F] using hi1
    simp only [CompiledLeaf.packDigest8F, Array.toList_map, List.map_map, List.getElem_map,
      Array.toList_range, List.getElem_range, Function.comp_apply, List.getElem_ofFn,
      Ix.Cert.MultiStark.baseToFp, Goldilocks.toZMod_ofUInt64, IxVM.Refinement.packDigest]
    have hlt256 : ∀ k, (a.hash.data.getD k 0).toNat < 256 := fun k => UInt8.toNat_lt _
    have hw_lt : (a.hash.data.getD (4 * i) 0).toNat +
        256 * (a.hash.data.getD (4 * i + 1) 0).toNat +
        65536 * (a.hash.data.getD (4 * i + 2) 0).toNat +
        16777216 * (a.hash.data.getD (4 * i + 3) 0).toNat < 2 ^ 64 := by
      have h0 := hlt256 (4 * i)
      have h1 := hlt256 (4 * i + 1)
      have h2 := hlt256 (4 * i + 2)
      have h3 := hlt256 (4 * i + 3)
      omega
    rw [UInt64.toNat_ofNat_of_lt' hw_lt]
    rfl

/-- Exact `Fp` word correspondence between `CompiledLeaf.compiledLeafClaimWords` and `claimFp`. -/
theorem compiledLeafClaimWords_to_claimFp (verifyIdx : Nat) (claimDigest : _root_.Address)
    (hIdx : verifyIdx < 2 ^ 64) :
    (CompiledLeaf.compiledLeafClaimWords verifyIdx claimDigest).toList.map
      Ix.Cert.MultiStark.baseToFp = claimFp verifyIdx (IxVM.Refinement.packDigest claimDigest) := by
  unfold CompiledLeaf.compiledLeafClaimWords claimFp
  rw [Array.toList_append, List.map_append, baseToFp_packDigest8F_eq_packDigest]
  have h1 : Ix.Cert.MultiStark.baseToFp Goldilocks.one = (1 : Ix.Cert.MultiStark.Fp) :=
    Goldilocks.toZMod_one
  have h2 : Ix.Cert.MultiStark.baseToFp (Goldilocks.ofUInt64 (UInt64.ofNat verifyIdx)) =
      (verifyIdx : Ix.Cert.MultiStark.Fp) := by
    change Goldilocks.toZMod (Goldilocks.ofUInt64 (UInt64.ofNat verifyIdx)) =
      (verifyIdx : ZMod Goldilocks.order)
    rw [Goldilocks.toZMod_ofUInt64, UInt64.toNat_ofNat_of_lt' hIdx]
  show (([Goldilocks.one, Goldilocks.ofUInt64 (UInt64.ofNat verifyIdx)] : List Goldilocks).map
      Ix.Cert.MultiStark.baseToFp) ++ List.ofFn (IxVM.Refinement.packDigest claimDigest) = _
  simp only [List.map_cons, List.map_nil, h1, h2, List.cons_append, List.nil_append]

/-- Bridges a `Wire.decodeClaims` acceptance of `CompiledLeaf.compiledLeafClaimWords` cleanly to
`Ix.Cert.IxVMBridge.ClaimsFor` whenever `verifyIdx < 2^64`. -/
theorem compiledLeafClaimWords_to_claimsFor
    {cfg : CompiledLeaf.CompiledLeafConfig} {claimDigest : _root_.Address} {claimsBytes : ByteArray}
    (hIdx : cfg.verifyIdx < 2 ^ 64)
    (hWire : CertiFri.P3.Wire.decodeClaims claimsBytes =
      some #[CompiledLeaf.compiledLeafClaimWords cfg.verifyIdx claimDigest]) :
    ClaimsFor cfg.verifyIdx (IxVM.Refinement.packDigest claimDigest) claimsBytes :=
  ⟨CompiledLeaf.compiledLeafClaimWords cfg.verifyIdx claimDigest, hWire,
    compiledLeafClaimWords_to_claimFp cfg.verifyIdx claimDigest hIdx⟩

/-- Connects `CompiledLeaf.CompiledLeafAccepted cfg claimDigest` at the pinned compiled IxVM VK
`cfg.vkDigest = Address.blake3Pure vkV` directly into EITHER a concrete
`CompiledLeaf.RunHashedCollision [vkBytes] [vkV]` witness OR verified `aiurProfile kV` acceptance
together with `Ix.Cert.IxVMBridge.ClaimsFor` (discharging wire-decoder parity unconditionally via
`Ix.Cert.MultiStark.decodeClaims_ok_implies_wire`). -/
theorem compiledLeafAccepted_vs_compiledIxVM
    {cfg : CompiledLeaf.CompiledLeafConfig} {claimDigest : _root_.Address}
    {vkV : ByteArray} {kV : Key}
    (hdecV : decodeKey vkV = some kV)
    (hStage1 : kV.params.stage1Pinning = true)
    (hCong : ∀ (G : DomainSep.KeyedInput → Digest) (c m p : ByteArray),
      (aiurProfile kV).verifyBytesPinnedOf G vkV c m p =
        (aiurProfile kV).verifyBytesPinnedOf G (encodeKey kV) c m p)
    (hVkPin : cfg.vkDigest = _root_.Address.blake3Pure vkV)
    (hIdx : cfg.verifyIdx < 2 ^ 64)
    (hAcc : CompiledLeaf.CompiledLeafAccepted cfg claimDigest) :
    (∃ vkBytes : ByteArray, CompiledLeaf.RunHashedCollision [vkBytes] [vkV]) ∨
      ∃ claimsBytes proofBytes : ByteArray,
        ClaimsFor cfg.verifyIdx (IxVM.Refinement.packDigest claimDigest) claimsBytes ∧
        Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes = true ∧
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true := by
  obtain ⟨vkBytes, claimsBytes, proofBytes, hVkMatch, hClMatch, hVerify⟩ := hAcc
  by_cases heq : vkBytes = vkV
  · subst heq
    refine Or.inr ⟨claimsBytes, proofBytes,
      compiledLeafClaimWords_to_claimsFor hIdx
        (Ix.Cert.MultiStark.decodeClaims_ok_implies_wire claimsBytes _ hClMatch),
      hVerify, ?_⟩
    exact (hCong CertiFri.P3.Encoding.keyedDigest claimsBytes
      (Pinned.proofMessagesBytes proofBytes) proofBytes).symm.trans
      (Pinned.verifyBatchBytes_pinnedOf hdecV hStage1 hVerify)
  · refine Or.inl ⟨vkBytes, vkBytes, by simp, vkV, by simp, heq, ?_⟩
    exact hVkMatch.trans hVkPin

/-- Direct driver-certified (`strictOk`) `CompiledLeafAccepted` → `IxVMVSetLeafConclusion` bridge
(parametric `rowCap`). -/
theorem compiledLeafAccepted_sound_driver_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    {cfg : CompiledLeaf.CompiledLeafConfig} {claimDigest : _root_.Address}
    (hVkPin : cfg.vkDigest = _root_.Address.blake3Pure vkV)
    (hIdxEq : cfg.verifyIdx = idxV)
    (hIdx : idxV < 2 ^ 64)
    (hAcc : CompiledLeaf.CompiledLeafAccepted cfg claimDigest)
    (hBatchRest : ∀ (claimsBytes proofBytes : ByteArray),
      ClaimsFor idxV (IxVM.Refinement.packDigest claimDigest) claimsBytes →
      (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
        claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true →
      Pinned.batchPolicyOkWithCap rowCap kV (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
      BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        Goldilocks.toZMod (aiurProfile kV).bounds (pinnedBatchOf proofBytes).batch.preamble) :
    (∃ vkBytes : ByteArray, CompiledLeaf.RunHashedCollision [vkBytes] [vkV]) ∨
      IxVMVSetLeafConclusion hΩ (IxVM.Refinement.packDigest claimDigest) := by
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hfacts := checkCompiledIxVMKeyPin_spec hpinV
  obtain ⟨hprogKey, key', hdec', _⟩ :=
    ConsumerKeyCheck.consumerKeyCheck_spec hfacts.consumerChecked
  have hkeyEq : key' = kV := Option.some.inj (hdec'.symm.trans hdecV)
  subst key'
  obtain ⟨key'', hdec'', hbranch⟩ := FixedTables.programKeyCheck_spec hprogKey
  have hkeyEq2 : key'' = kV := Option.some.inj (hdec''.symm.trans hdecV)
  subst key''
  have hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true := by
    rcases hbranch with ⟨hnf, _⟩ | ⟨_, sys', src', hsrc', hsys', himp⟩
    · rw [hfixedV] at hnf; cases hnf
    · have hsysEq : sys' = sysV := Option.some.inj (hsys'.symm.trans hsV)
      subst hsysEq
      have hsrcEq : src' = fixedSourceOf ZMod.val (certBytecodeOf certV exV) :=
        Option.some.inj (hsrc'.symm.trans hfacts.sourceDecoded)
      subst hsrcEq
      exact himp
  have hIdxCfg : cfg.verifyIdx < 2 ^ 64 := hIdxEq ▸ hIdx
  obtain ⟨sysV', hsV', hStage1, hPreRoot, -, -, hCong, -, -⟩ := deployed_family hdecV hchkV
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysV'
  obtain ⟨k', sys', hd', hs', hWire, hckV, -, -, hsysOk⟩ :=
    CertiFri.P3.KeyChecked.keyChecksPinnedImported_spec hchkV
  have hkEq' : k' = kV := Option.some.inj (hd'.symm.trans hdecV)
  subst k'
  have hsysEq' : sys' = sysV := Option.some.inj (hs'.symm.trans hsV)
  subst sys'
  have hAdm : sysV.admissible = true :=
    (CertiFri.P3.KeyChecked.pinnedSysOk_spec hsysOk).2.2.1
  have hKeyEq : keyWith kV (FixedKeygen.fixedRoot sysV TV) = kV :=
    keyWith_eq_self hPreRoot
  have hTmpl : (keyWith kV default).check = true := by
    rw [VerifyBytesPinnedKeyed.keyWith_check kV default (FixedKeygen.fixedRoot sysV TV), hKeyEq]
    exact hckV
  rcases compiledLeafAccepted_vs_compiledIxVM hdecV hStage1 (hCong (aiurProfile kV))
      hVkPin hIdxCfg hAcc with
    hCol | ⟨claimsBytes, proofBytes, hCl, _, hPinVer⟩
  · exact Or.inl hCol
  · rw [hIdxEq] at hCl
    obtain ⟨hPol, hStmt⟩ := hBatchRest claimsBytes proofBytes hCl hPinVer
    have hLeafBatch :
        CompiledIxVMLeafBatchWithCap rowCap kV sysV TV idxV
          (IxVM.Refinement.packDigest claimDigest)
          (claimsBytes, Pinned.proofMessagesBytes proofBytes, proofBytes) := by
      refine ⟨hsV, hPreRoot, hWire, hTmpl, hAdm, ?_, hPol, hCl, hStmt⟩
      exact ⟨CertiFri.P3.Encoding.keyedDigest,
        (FixedKeygen.fixedRoot sysV TV), by
          have hKeyEq : keyWith kV (FixedKeygen.fixedRoot sysV TV) = kV :=
            keyWith_eq_self hPreRoot
          simpa [hKeyEq] using hPinVer⟩
    have hFacts := leafFactsWithCap_of_leafBatch hLeafBatch
    exact Or.inr (compiled_ixvm_leaf_VSet_sound_driver_strict_withCap hΩ
      hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hrootV hDepthCap hHfuel hFacts)

/-- Bridges ANY `AggregateSpec.PinnedAcceptedAggrTree` rooted at a binding-discharged unlinked
`CheckEnv` directly into `CompiledLeaf.compiledPartition_yields_kernelModel` +
`CompiledLeafKernelModel.{u}` (`Nonempty (Ix.Kernel.Model W env) ∧ Ix.Kernel.Consistent env` with
concrete `SeedStoredAt`, plus `t.dynamicLinkDischarges = 0`). -/
theorem compiledLeaf_pinnedAggrTree_sharded_model (W : Type u) [Ix.Kernel.SetTheory W]
    {cfg : CompiledLeaf.CompiledLeafConfig}
    {RunOk : _root_.Address → List ByteArray → Prop}
    {Verdict : _root_.Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {mode : ValidatorMode _root_.Address} (hDis : mode.isBindingDischarged = true)
    {b : _root_.Address} {assumed : Bool} {V : IxVM.Refinement.View}
    {entries : List CompiledLeaf.CompiledShardEntry} {S : _root_.Address → Prop}
    (hLeaf : CompiledLeaf.CompiledLeafSound cfg RunOk Verdict)
    (hPart : CompiledLeaf.CompiledClosedPartition cfg b assumed V entries)
    (hCoh : CompiledLeaf.CompiledPartitionCoherence.{u} Verdict b assumed V entries)
    (hS : ∀ x, S x ↔ x ∈ CompiledLeaf.CompiledShardEntry.allSeeds entries)
    (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    (∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
    (∀ x y, S x → sem.Dep x y → S y) ∧
    t.dynamicLinkDischarges = 0 ∧
    (∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
        (entryBlobs : List (List ByteArray)),
      (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b)) ∧
      RunOk (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
      List.Forall₂ (fun e blobs => RunOk e.claimDigest blobs) entries entryBlobs ∧
      (CompiledLeaf.RunOrViewCollision V (bindBlobs ++ entryBlobs.flatten)
          (bindingBytes :: CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
        ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
          tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
          _root_.Address.blake3Pure tblBytes = b ∧
          Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
          tRole.check = .ok () ∧
          IxVM.Consistency.AllBound tRole ∧
          (∀ s, S s → CompiledLeaf.SeedStoredAt tRole (bindBlobs ++ entryBlobs.flatten) env s) ∧
          Nonempty (Ix.Kernel.Model W env) ∧
          Ix.Kernel.Consistent env)) := by
  have hUnl : mode.isLinked = false := by
    cases mode <;> simp [ValidatorMode.isBindingDischarged, ValidatorMode.isLinked] at hDis ⊢
  have hBindCond : mode.bindingCond sem.BindingValid := by
    cases mode <;> simp [ValidatorMode.isBindingDischarged, ValidatorMode.bindingCond] at hDis ⊢
  obtain ⟨hChk, hCl, _⟩ := aggrDerivation19_invariant t.toDerivation19
  refine ⟨hChk hBindCond, fun x y hx hDep => (hCl x y hx hDep).elim id False.elim,
    t.unlinked_zero_dynamicLinkDischarges hUnl, ?_⟩
  obtain ⟨bindingBytes, bindBlobs, entryBlobs, hBindDe, hBindRun, hEntryRuns, hRes⟩ :=
    CompiledLeaf.compiledPartition_yields_kernelModel hLeaf hPart hCoh
  refine ⟨bindingBytes, bindBlobs, entryBlobs, hBindDe, hBindRun, hEntryRuns, ?_⟩
  rcases hRes with hCol | hMod
  · exact Or.inl hCol
  · obtain ⟨tblBytes, tRole, env, hmem, hhash, hof, hchk, hall, hcov, hmodel, hcons⟩ :=
      CompiledLeaf.compiledLeafKernelModel_consistent W hMod
    exact Or.inr ⟨tblBytes, tRole, env, hmem, hhash, hof, hchk, hall,
      fun s hs => hcov s ((hS s).mp hs), hmodel, hcons⟩

/-- **Grand Unified 3-Stage Outer + `CompiledLeaf.compiledLeafShardedAggrSemantics` + `VSet.{u}` E2E:**
Instantiates `compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap` directly on
`CompiledLeaf.compiledLeafShardedAggrSemantics` so every inner `CheckedBatch` / `IsAggrNode` yields a
`PinnedAcceptedAggrTree` connecting to BOTH `Ix.Cert.Aggr.EndToEnd` (`AggrDerivation19` +
`AggrNodeHolds` + `t.dynamicLinkDischarges = 0` + `CompiledLeafKernelModel.{u}` / `Ix.Kernel.Consistent`)
AND concrete `VSet.{u}` consistency & 3-way run-hashed `no-False` at every kind-0 leaf! -/
theorem compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfgLeaf : CompiledLeaf.CompiledLeafConfig)
    (Vview : IxVM.Refinement.View)
    (hashedBlobs refs : List ByteArray) (b₀ : _root_.Address) (seeds : List _root_.Address)
    (Dep : _root_.Address → _root_.Address → Prop)
    (AxHolds : _root_.Address → _root_.Address → Prop)
    (EvalHolds : _root_.Address → EvalAssumption → Prop)
    (LinkHolds : _root_.Address → LinkedCircuitEntry → Prop)
    (LiteralClassOf : _root_.Address → _root_.Address → Prop)
    (DynamicLinkValid : DynamicLinkStatement → Prop)
    (LinkedRecords : DynamicLinkStatement → _root_.Address → EvalAssumption → LinkedCircuitEntry → Prop)
    (hLinkSound : ∀ {stmt b e₀ entry},
      DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀)
    (hClassAx : ∀ {b k a}, LiteralClassOf b k → AxHolds k a → AxHolds b a)
    (hClassEval : ∀ {b k e}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e)
    (hClassLink : ∀ {b k l}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l)
    (shardCount : Nat → Nat) (shardResidual : Nat → Nat → K) (messagesAccFn : Nat → K)
    (hBatchSound : ∀ (batchId : Nat) (mode : ValidatorMode _root_.Address)
      (S A Ax : _root_.Address → Prop) (EvalA : EvalAssumption → Prop),
      kResidualMonoid.add (messagesAccFn batchId)
        (rangeSum kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) =
        kResidualMonoid.zero →
      (batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
        (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop) →
      batchClaim batchId mode S A Ax EvalA →
      (mode.bindingCond (fun b => b = b₀) → ∀ x, S x →
          ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
            (fun _ x => x ∈ seeds →
              CompiledLeaf.RunOrViewCollision Vview hashedBlobs refs ∨
                CompiledLeaf.CompiledLeafKernelModel.{u} b₀ hashedBlobs seeds)
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S x → Dep x y → S y ∨ A y))
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    let semLeaf := CompiledLeaf.compiledLeafShardedAggrSemantics.{u}
      cfgLeaf Vview hashedBlobs refs b₀ seeds Dep AxHolds EvalHolds LinkHolds LiteralClassOf
      DynamicLinkValid LinkedRecords hLinkSound hClassAx hClassEval hClassLink shardCount
      shardResidual messagesAccFn hBatchSound
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx semLeaf batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree semLeaf batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 semLeaf batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds semLeaf (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx semLeaf batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree semLeaf batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 semLeaf batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds semLeaf (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  let semLeaf := CompiledLeaf.compiledLeafShardedAggrSemantics.{u}
    cfgLeaf Vview hashedBlobs refs b₀ seeds Dep AxHolds EvalHolds LinkHolds LiteralClassOf
    DynamicLinkValid LinkedRecords hLinkSound hClassAx hClassEval hClassLink shardCount
    shardResidual messagesAccFn hBatchSound
  obtain ⟨hMod, hpinF, -, -, -, -, htree, vO, hvO, vA, hvA, vV, hvV, hjoint⟩ :=
    compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap hΩ
      (sem := semLeaf) (batchClaim := batchClaim) hP hpre LO hret hsysO hckO hwO hrootO hkcO
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, ?_, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  · intro a b bytes hbatch
    obtain ⟨w, hw, hbr⟩ := htree hbatch
    refine ⟨w, hw, fun ctx t hroot hsub hcov hadm => ?_⟩
    obtain ⟨-, hp, hd, hn⟩ := hbr ctx t hroot hsub hcov hadm
    exact ⟨hp, hd, hn⟩
  · intro execChildren children calls R specO Class κ hκ0 hK A adv Q WO hQ hWO outerOut rootI
      hCl WI hWI d NS NTO NO Q_in W_in workO workI
    obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hprob⟩ :=
      hjoint execChildren children calls Class κ hκ0 hK A adv Q WO hQ hWO outerOut rootI
        hCl WI hWI d
    refine ⟨Valid, ch, hV, ?_, hLeafV, hG, hVm, hprob⟩
    intro l n hval hAggr
    obtain ⟨a, b, w, hw, hexec, hbr⟩ := hAggrBr l n hval hAggr
    refine ⟨a, b, w, hw, hexec, fun ctx t hroot hsub hcov hadm => ?_⟩
    obtain ⟨-, hp, hd, hn⟩ := hbr ctx t hroot hsub hcov hadm
    exact ⟨hp, hd, hn⟩


/-- **`hCoh`-free `PinnedAcceptedAggrTree` → `CompiledLeafKernelModel.{u}` bridge** via
`Sq8PartitionCoherence.compiledPartitionCoherence_of_topoOrdered`: eliminates the manual
`PartitionOrderedCoherent` hypothesis in favor of structural `TopoShardOrdered`. -/
theorem compiledLeaf_pinnedAggrTree_sharded_model_topoOrdered (W : Type u) [Ix.Kernel.SetTheory W]
    {cfg : CompiledLeaf.CompiledLeafConfig}
    {RunOk : _root_.Address → List ByteArray → Prop}
    {Verdict : _root_.Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {mode : ValidatorMode _root_.Address} (hDis : mode.isBindingDischarged = true)
    {b : _root_.Address} (hbSize : b.hash.size = 32) {assumed : Bool} {V : IxVM.Refinement.View}
    {entries : List CompiledLeaf.CompiledShardEntry} {S : _root_.Address → Prop}
    (hLeaf : CompiledLeaf.CompiledLeafSound cfg RunOk Verdict)
    (hPart : CompiledLeaf.CompiledClosedPartition cfg b assumed V entries)
    (hToParams : IxCCAiur.IxVM.PartitionGlue.LeafVerdictToVerifyParams Verdict b)
    (hRoleSpecBind : ∀ (tblBytes : ByteArray) (rtB : IxCCAiur.IxVM.IxonWire.WRoleTable),
      _root_.Address.blake3Pure tblBytes = b →
      IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray tblBytes) = some rtB →
      IxCCAiur.IxVM.IxonWire.checkWRoleTable rtB = true →
      IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true →
      ∃ t, IxCCAiur.IxVM.PartitionGlue.RoleTableRefinesSpec tblBytes rtB t)
    (hSeedsAlign : ∀ (e : CompiledLeaf.CompiledShardEntry)
      (p : IxCCAiur.IxVM.VerifyParams) (seeds : List IxCCAiur.IxVM.Wire.DigestWords),
      e ∈ entries →
      Ix.Cert.Aggr.ShardClaimSeeds e.claim V e.seeds →
      IxCCAiur.IxVM.PartitionGlue.shardSeedsOf p e.claim = some seeds →
      ∀ s ∈ e.seeds, s.hash.size = 32 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress s ∈ seeds)
    (hCidx : ∀ (e : CompiledLeaf.CompiledShardEntry)
      (p : IxCCAiur.IxVM.VerifyParams) (s : _root_.Address)
      (raw : IxCCAiur.IxVM.Wire.ByteList) (c : Ixon.Constant) (ms : Array Ixon.MutConst),
      e ∈ entries →
      IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk p →
      (let d := IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure e.claimBytes)
       IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) →
      p.index.readConst (IxCCAiur.IxVM.WireLift.digestWordsOfAddress s) = some raw →
      Ixon.deConstantExact (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw) = .ok c →
      c.info = .muts ms →
      ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
      ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j)
    (hTopo : ∀ (pB : IxCCAiur.IxVM.VerifyParams) (bindingBytes : ByteArray)
      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pB bindingBytes b shards →
      IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered W pB b shards)
    (hS : ∀ x, S x ↔ x ∈ CompiledLeaf.CompiledShardEntry.allSeeds entries)
    (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    (∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
    (∀ x y, S x → sem.Dep x y → S y) ∧
    t.dynamicLinkDischarges = 0 ∧
    (∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
        (entryBlobs : List (List ByteArray)),
      (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b)) ∧
      RunOk (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
      List.Forall₂ (fun e blobs => RunOk e.claimDigest blobs) entries entryBlobs ∧
      (CompiledLeaf.RunOrViewCollision V (bindBlobs ++ entryBlobs.flatten)
          (bindingBytes :: CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
        ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
          tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
          _root_.Address.blake3Pure tblBytes = b ∧
          Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
          tRole.check = .ok () ∧
          IxVM.Consistency.AllBound tRole ∧
          (∀ s, S s → CompiledLeaf.SeedStoredAt tRole (bindBlobs ++ entryBlobs.flatten) env s) ∧
          Nonempty (Ix.Kernel.Model W env) ∧
          Ix.Kernel.Consistent env)) :=
  compiledLeaf_pinnedAggrTree_sharded_model W hDis hLeaf hPart
    (IxCC.AiurBackend.Sq8PartitionCoherence.compiledPartitionCoherence_of_topoOrdered.{u, u} W
      hbSize hToParams hRoleSpecBind hSeedsAlign hCidx hTopo)
    hS t

/-- **Combined `hCoh`-free `VSet.{u}` + `TopoShardOrdered` Sharded Gluing + `CompiledLeaf`
Depth-`d` Failure Event for 3-Stage Outer E2E (`OuterCompiledLeafShardedTopoFails`):**
simultaneously captures:
1. Full single-leaf and two-run `VSet.{u}` consistency + 3-way run-hashed `no-False`
   (`CompiledIxVMVSetFullConsumerFails`),
2. Direct `PartitionGlue.gluePartition_actually_hashed_byte_tied` gluing under structural
   `Sq8PartitionCoherence.TopoShardOrdered` (`ShardedPartitionGluedOutcome`), AND
3. Concrete `CompiledLeaf` sharded `PinnedAcceptedAggrTree` kernel model (`AggrDerivation19`,
   `AggrNodeHolds`, `t.dynamicLinkDischarges = 0`, `SeedStoredAt`,
   `Nonempty (Ix.Kernel.Model VSet.{u} env) ∧ Consistent env` modulo run/view BLAKE3 collision)
   under structural `Sq8PartitionCoherence.TopoShardOrdered`. -/
def OuterCompiledLeafShardedTopoFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  let sem := pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b₀
    (CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep
  let batchClaim := pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False)
    (fun _ _ => False) view hashedBlobs refs b₀
    (CompiledLeaf.CompiledShardEntry.allSeeds entries)
  CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l ∨
  (∃ (bindRef : ByteArray) (b : _root_.Address)
      (shardSpecs : List (ByteArray × Ix.Claim)),
      PcdShardedPartitionWitness kA kV idxV ch n₀ d l bindRef b shardSpecs ∧
      (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
          (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
        shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
        IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
        IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet.{u} pBind b shards) ∧
      ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs) ∨
  (∃ (assumed : Bool) (S : _root_.Address → Prop)
      (mode : ValidatorMode _root_.Address),
      mode.isBindingDischarged = true ∧
      PcdTreeClosedPartition kA kV idxV ch n₀ d l b₀ assumed view entries ∧
      (∀ x, S x ↔ x ∈ CompiledLeaf.CompiledShardEntry.allSeeds entries) ∧
      (∀ (tblBytes : ByteArray) (rtB : IxCCAiur.IxVM.IxonWire.WRoleTable),
        _root_.Address.blake3Pure tblBytes = b₀ →
        IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray tblBytes) = some rtB →
        IxCCAiur.IxVM.IxonWire.checkWRoleTable rtB = true →
        IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true →
        ∃ tRole, IxCCAiur.IxVM.PartitionGlue.RoleTableRefinesSpec tblBytes rtB tRole) ∧
      (∀ (e : CompiledLeaf.CompiledShardEntry)
          (p : IxCCAiur.IxVM.VerifyParams) (seeds : List IxCCAiur.IxVM.Wire.DigestWords),
        e ∈ entries →
        Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds →
        IxCCAiur.IxVM.PartitionGlue.shardSeedsOf p e.claim = some seeds →
        ∀ s ∈ e.seeds, s.hash.size = 32 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress s ∈ seeds) ∧
      (∀ (e : CompiledLeaf.CompiledShardEntry)
          (p : IxCCAiur.IxVM.VerifyParams) (s : _root_.Address)
          (raw : IxCCAiur.IxVM.Wire.ByteList) (c : Ixon.Constant)
          (ms : Array Ixon.MutConst),
        e ∈ entries → IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk p →
        (let dS := IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure e.claimBytes)
         IxCCAiur.IxVM.verify p dS.w0 dS.w1 dS.w2 dS.w3 dS.w4 dS.w5 dS.w6 dS.w7 = 1) →
        p.index.readConst (IxCCAiur.IxVM.WireLift.digestWordsOfAddress s) = some raw →
        Ixon.deConstantExact (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw) = .ok c →
        c.info = .muts ms →
        ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
        ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j) ∧
      (∀ (pB : IxCCAiur.IxVM.VerifyParams) (bindingBytes : ByteArray)
          (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
        shards.map (fun s => (s.claimBytes, s.claim)) =
          entries.map (fun e => (e.claimBytes, e.claim)) →
        IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pB bindingBytes b₀ shards →
        IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet.{u} pB b₀ shards) ∧
      ∃ (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
          (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))),
        ¬ ((∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
           (∀ x y, S x → sem.Dep x y → S y) ∧
           _root_.Aggr.AggrDerivation19 sem batchClaim
             (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
           _root_.Aggr.AggrNodeHolds sem
             (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
           t.dynamicLinkDischarges = 0 ∧
           (∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
               (entryBlobs : List (List ByteArray)),
             (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b₀)) ∧
             PcdLeafRunOk hΩ b₀ (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
             List.Forall₂ (fun e blobs => PcdLeafRunOk hΩ b₀ e.claimDigest blobs) entries entryBlobs ∧
             (CompiledLeaf.RunOrViewCollision view (bindBlobs ++ entryBlobs.flatten)
                 (bindingBytes :: CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
               ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
                 tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
                 _root_.Address.blake3Pure tblBytes = b₀ ∧
                 Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
                 tRole.check = .ok () ∧
                 IxVM.Consistency.AllBound tRole ∧
                 (∀ s, S s → CompiledLeaf.SeedStoredAt tRole
                   (bindBlobs ++ entryBlobs.flatten) env s) ∧
                 Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
                 @Ix.Kernel.Consistent .anon env))))

private theorem not_outerCompiledLeafShardedTopoFails_of_valid
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {cfg : CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ}
    {Valid : Log ByteAns → ByteNode → Prop} {ch : Log ByteAns → ByteNode → List ByteNode}
    {l : Log ByteAns} {n₀ : ByteNode} {d : ℕ}
    (hall : ∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n)
    (hleaf : ∀ l' n, Valid l' n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) :
    ¬ OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
        kA kV idxV ch n₀ d l := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  have hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l := by
    rintro (⟨p, n, dd, hp, hn, hV, hcl, hnot⟩ |
      ⟨pB, pA, nB, nA, dB, dA, hpB, hnB, hVB, hclB, hpA, hnA, hVA, hclA, hnot⟩)
    · exact hnot (hleaf l n (hall p n hp hn) hV hV dd hcl)
    · have hB := hleaf l nB (hall pB nB hpB hnB) hVB hVB dB hclB
      have hA := hleaf l nA (hall pA nA hpA hnA) hVA hVA dA hclA
      exact hnot (ixvmVSetFullTwoRunConclusion_of_conclusions hΩ hB.1.1 hA.1.1)
  rintro (hFull | ⟨bindRef, b, shardSpecs, hPart, hTopo, hNotGlue⟩ |
      ⟨assumed, S, mode, hDis, hPart, hS, hRoleSpecBind, hSeedsAlign, hCidx, hTopo, t, hNotMod⟩)
  · exact hNotFails hFull
  · exact hNotGlue (shardedPartitionGluedOutcome_of_not_fullFails hΩ hNotFails hPart
      (fun pBind shards hMap hVP =>
        IxCC.AiurBackend.Sq8PartitionCoherence.partitionOrderedCoherent_of_topoOrdered
          Ix.Kernel.VSet.{u} (hTopo pBind shards hMap hVP)))
  · obtain ⟨_, bindingSpec, _, _, _, hBindDe, _⟩ := hPart.binding_exists
    have hbSize := claimDe_binding_b_size hBindDe
    have hCohCompiled := pcdCompiledPartitionCoherence hΩ hbSize (assumed := assumed)
      hRoleSpecBind hSeedsAlign hCidx
      (fun pB bindingBytes shards hMap hVP =>
        IxCC.AiurBackend.Sq8PartitionCoherence.partitionOrderedCoherent_of_topoOrdered
          Ix.Kernel.VSet.{u} (hTopo pB bindingBytes shards hMap hVP))
    exact hNotMod (pcd_pinnedAcceptedAggrTree_compiledLeaf_sharded_model hΩ hDis hNotFails hPart
      hCohCompiled hS t)

private theorem outer_driver_keyPin_and_artifact
    {fr : Front}
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true := by
  have hMand : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true := by
    unfold IxCC.AiurBackend.CertifiedBuild.CertifiedCutoverReport.strictOk at hStrict
    simp only [Bool.and_eq_true] at hStrict
    exact hStrict.1.1
  have hCut := IxCC.AiurBackend.CertifiedBuild.certifiedCutoverChecks_implies_hyps
    l fuelEraseMin false rootIdx (some fr) hMand
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    IxCCAiur.IxVM.CompiledDriverBridge.linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨certV.toModulesArtifact l.prepared hentries⟩
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hfacts := checkCompiledIxVMKeyPin_spec hpinV
  obtain ⟨hprogKey, key', hdec', _⟩ :=
    ConsumerKeyCheck.consumerKeyCheck_spec hfacts.consumerChecked
  have hkeyEq : key' = kV := Option.some.inj (hdec'.symm.trans hdecV)
  subst key'
  obtain ⟨key'', hdec'', hbranch⟩ := FixedTables.programKeyCheck_spec hprogKey
  have hkeyEq2 : key'' = kV := Option.some.inj (hdec''.symm.trans hdecV)
  subst key''
  have hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true := by
    rcases hbranch with ⟨hnf, _⟩ | ⟨_, sys', src', hsrc', hsys', himp⟩
    · rw [hfixedV] at hnf; cases hnf
    · have hsysEq : sys' = sysV := Option.some.inj (hsys'.symm.trans hsV)
      subst hsysEq
      have hsrcEq : src' = fixedSourceOf ZMod.val (certBytecodeOf certV exV) :=
        Option.some.inj (hsrc'.symm.trans hfacts.sourceDecoded)
      subst hsrcEq
      exact himp
  exact ⟨hMod, hfacts, hchkV⟩

/-- **3-Stage Shared-Oracle Transparent `OuterCompact` → Compiled Aggregator → Certified Compiled
IxVM + `hCoh`-Free `Sq8PartitionCoherence.TopoShardOrdered` Sharded `PartitionGlue` & `CompiledLeaf`
in `VSet.{u}` (122–123 bits):**
Composes 124-bit `outerVerify_source_sound_closed` with 123-bit
`compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap` +
`Sq8PartitionCoherence.partitionOrderedCoherent_of_topoOrdered` over ONE shared `ByteAns` oracle
(`threeStageJointExp`), ruling out EITHER outer mirror failure OR the full 3-way
`OuterCompiledLeafShardedTopoFails` event. -/
theorem compiled_ixvm_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    let sem := pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b₀
      (CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep
    let batchClaim := pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False)
      (fun _ _ => False) view hashedBlobs refs b₀
      (CompiledLeaf.CompiledShardEntry.allSeeds entries)
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hpinF, -, -, htree, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, htree, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R specO Class κ hκ0 hK A adv Q WO hQ hWO outerOut rootI
    hCl WI hWI d NS NTO NO Q_in W_in workO workI
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in :=
    jointInnerAdv_queryBound specO hQ outerOut
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hInnerProbRaw⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK ((Digest × A) × Bool)
      (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  have hInnerProb :
      prob (fun r l => r.2 = true ∧
          OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
            kA kV idxV ch (rootI r.1) d l)
        (experiment R.verifier (afterSetup
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (jointInnerAdv specO adv outerOut)) rootI) [] ≤
      workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    refine (prob_mono (fun r l ⟨hacc, hBad⟩ => ⟨hacc, ?_⟩) _ _).trans hInnerProbRaw
    rcases hBad with hFull | ⟨bindRef, b, shardSpecs, hPart, hTopo, hNotGlue⟩ |
        ⟨assumed, S, mode, hDis, hPart, hS, hRoleSpecBind, hSeedsAlign, hCidx, hTopo, t, hNotMod⟩
    · exact Or.inl hFull
    · exact Or.inr (Or.inl ⟨bindRef, b, shardSpecs, hPart,
        fun pBind shards hMap hVP =>
          IxCC.AiurBackend.Sq8PartitionCoherence.partitionOrderedCoherent_of_topoOrdered
            Ix.Kernel.VSet.{u} (hTopo pBind shards hMap hVP),
        hNotGlue⟩)
    · exact Or.inr (Or.inr ⟨assumed, S, mode, hDis, hPart, hS, hRoleSpecBind, hSeedsAlign, hCidx,
        fun pB bindingBytes shards hMap hVP =>
          IxCC.AiurBackend.Sq8PartitionCoherence.partitionOrderedCoherent_of_topoOrdered
            Ix.Kernel.VSet.{u} (hTopo pB bindingBytes shards hMap hVP),
        t, hNotMod⟩)
  refine ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / 2 ^ 124 :=
    TightBound.prob_le_of_min_le
      (htb ((Digest × Digest) × A)
        (jointOuterAdv
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
        (NS + Q) (NS * 2 + WO)
        (jointOuterAdv_queryBound hNS_QB hQ)
        (jointOuterAdv_queryCost_v6Single hNS_QB hWO)
        outerOut)
      (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT (NS + Q) (NS * 2 + WO))
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
              kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI
      (OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  obtain ⟨h123, h122⟩ := outer124_add_aggr123_le (wO := workO) (wA := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-- **3-Stage Shared-Oracle Transparent `OuterCompact` → Production Handwritten Aggregator
(`MultiStark.aggregateProgram`) → Certified Compiled IxVM + `hCoh`-Free `TopoShardOrdered`
Sharded `PartitionGlue` & `CompiledLeaf` in `VSet.{u}` (122–123 bits):**
Pins `AggregateProgramAstPinned MultiStark.aggregateProgram = true`,
`RecursionVerifierAstPinned MultiStark.recursionProgram = true`, `Nonempty (ModulesArtifact l.prepared)`,
and `IxVMKeyPinFacts`, and composes 124-bit `outerVerify_source_sound_closed` with 123-bit
`HandwrittenAggrPcd.handwritten_aggr_parametric_pcd_depth_bits_123` + certified compiled IxVM over
ONE shared `ByteAns` random oracle via `threeStageJointExp`. -/
theorem compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hpinF, hchkV⟩ :=
    outer_driver_keyPin_and_artifact hLinkDrv hStrict hsV hdecV hfixedV hpinV
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n := by
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    exact fun _ _ hStmt hVm dd hcl =>
      ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ
        (compiled_ixvm_leaf_sound_driver_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
          hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
          hbV hexV hkV hsV hrootV hDepthCap hHfuel (hStmt hVm dd hcl))
  obtain ⟨hAstA, hAstRec, -, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.HandwrittenAggrPcd.handwritten_aggr_parametric_pcd_depth_bits_123
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WO hQ hWO
    outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workO workI
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in :=
    jointInnerAdv_queryBound specO hQ outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hmain preparedA argsOf execChildren children calls Class
      (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
      (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf
      (OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) d
      (fun Valid ch l n₀ hall hleaf _ _ => not_outerCompiledLeafShardedTopoFails_of_valid hΩ hall hleaf)
      ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / 2 ^ 124 :=
    TightBound.prob_le_of_min_le
      (htb ((Digest × Digest) × A)
        (jointOuterAdv
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
        (NS + Q) (NS * 2 + WO)
        (jointOuterAdv_queryBound hNS_QB hQ)
        (jointOuterAdv_queryCost_v6Single hNS_QB hWO)
        outerOut)
      (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT (NS + Q) (NS * 2 + WO))
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
              kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI
      (OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  obtain ⟨h123, h122⟩ := outer124_add_aggr123_le (wO := workO) (wA := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-- **Grand Capstone 3-Stage Shared-Oracle Transparent `OuterCompact` → Production Fixed-Leaf-VK
Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) →
Driver-Certified Compiled IxVM + `hCoh`-Free `Sq8PartitionCoherence.TopoShardOrdered` Sharded
`PartitionGlue` & `CompiledLeaf` in `VSet.{u}` (122–123 bits):**
Unites:
1. 124-bit outer STARK compression (`outerVerify_source_sound_closed`),
2. Production fixed-leaf-VK handwritten aggregator (`FixedIxvmAggregateProgramAstPinned progA = true`
   including fail-closed `2^39` `assert_row_budget_fixed`, `RecursionVerifierAstPinned = true`),
3. Driver-certified compiled IxVM (`frontCertified` + `linkTypedWithEnv` + `strictOk = true` +
   `Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)` + `IxVMKeyPinFacts`), AND
4. Full 3-way `OuterCompiledLeafShardedTopoFails` (`VSet.{u}` single/two-run consistency & 3-way
   run-hashed `no-False`, `hCoh`-free `TopoShardOrdered` `ShardedPartitionGluedOutcome`, and
   `hCoh`-free `TopoShardOrdered` `CompiledLeaf` `PinnedAcceptedAggrTree` sharded kernel model)
over ONE shared `ByteAns` random oracle (`threeStageJointExp`) at 122–123 bits. -/
theorem compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hpinF, hchkV⟩ :=
    outer_driver_keyPin_and_artifact hLinkDrv hStrict hsV hdecV hfixedV hpinV
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n := by
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    exact fun _ _ hStmt hVm dd hcl =>
      ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ
        (compiled_ixvm_leaf_sound_driver_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
          hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
          hbV hexV hkV hsV hrootV hDepthCap hHfuel (hStmt hVm dd hcl))
  obtain ⟨hAstA, hAstRec, -, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.HandwrittenAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123
      hprog hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WO hQ hWO
    outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workO workI
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in :=
    jointInnerAdv_queryBound specO hQ outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hmain preparedA argsOf execChildren children calls Class
      (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
      (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf
      (OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) d
      (fun Valid ch l n₀ hall hleaf _ _ => not_outerCompiledLeafShardedTopoFails_of_valid hΩ hall hleaf)
      ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / 2 ^ 124 :=
    TightBound.prob_le_of_min_le
      (htb ((Digest × Digest) × A)
        (jointOuterAdv
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
        (NS + Q) (NS * 2 + WO)
        (jointOuterAdv_queryBound hNS_QB hQ)
        (jointOuterAdv_queryCost_v6Single hNS_QB hWO)
        outerOut)
      (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT (NS + Q) (NS * 2 + WO))
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
              kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI
      (OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  obtain ⟨h123, h122⟩ := outer124_add_aggr123_le (wO := workO) (wA := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩


/-- **3-Stage Shared-Oracle Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Compiled Aggregator →
Certified Compiled IxVM + `hCoh`-Free `Sq8PartitionCoherence.TopoShardOrdered` Sharded
`PartitionGlue` & `CompiledLeaf` in `VSet.{u}` (122–123 bits):**
ZK parity counterpart to
`compiled_ixvm_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap`,
composing 123.7-bit `outerVerify_zk_source_sound_bits_123_7_closed` with 123-bit
`compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap` +
`Sq8PartitionCoherence.partitionOrderedCoherent_of_topoOrdered` over ONE shared `ByteAns` oracle
(`threeStageJointExp`). -/
theorem compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    let sem := pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b₀
      (CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep
    let batchClaim := pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False)
      (fun _ _ => False) view hashedBlobs refs b₀
      (CompiledLeaf.CompiledShardEntry.allSeeds entries)
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨vO, hvO, hOuterBound⟩ :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hpinF, -, -, htree, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, htree, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R specO Class κ hκ0 hK A adv Q hQ outerOut rootI
    hCl WI hWI d NS NTO NO Q_in W_in workO workI
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in :=
    jointInnerAdv_queryBound specO hQ outerOut
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hInnerProbRaw⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK ((Digest × A) × Bool)
      (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  have hInnerProb :
      prob (fun r l => r.2 = true ∧
          OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
            kA kV idxV ch (rootI r.1) d l)
        (experiment R.verifier (afterSetup
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (jointInnerAdv specO adv outerOut)) rootI) [] ≤
      workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    refine (prob_mono (fun r l ⟨hacc, hBad⟩ => ⟨hacc, ?_⟩) _ _).trans hInnerProbRaw
    rcases hBad with hFull | ⟨bindRef, b, shardSpecs, hPart, hTopo, hNotGlue⟩ |
        ⟨assumed, S, mode, hDis, hPart, hS, hRoleSpecBind, hSeedsAlign, hCidx, hTopo, t, hNotMod⟩
    · exact Or.inl hFull
    · exact Or.inr (Or.inl ⟨bindRef, b, shardSpecs, hPart,
        fun pBind shards hMap hVP =>
          IxCC.AiurBackend.Sq8PartitionCoherence.partitionOrderedCoherent_of_topoOrdered
            Ix.Kernel.VSet.{u} (hTopo pBind shards hMap hVP),
        hNotGlue⟩)
    · exact Or.inr (Or.inr ⟨assumed, S, mode, hDis, hPart, hS, hRoleSpecBind, hSeedsAlign, hCidx,
        fun pB bindingBytes shards hMap hVP =>
          IxCC.AiurBackend.Sq8PartitionCoherence.partitionOrderedCoherent_of_topoOrdered
            Ix.Kernel.VSet.{u} (hTopo pB bindingBytes shards hMap hVP),
        t, hNotMod⟩)
  refine ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) :=
    hOuterBound ((Digest × Digest) × A)
      (jointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
      (NS + Q) (jointOuterAdv_queryBound hNS_QB hQ) outerOut
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
              kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI
      (OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  have h123 : workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 ≤ (workO + workI) / 2 ^ 123 :=
    outer123_7_add_aggr123_le (Nat.cast_nonneg _)
  have h122 : (workO + workI) / (2 : ℝ) ^ 123 ≤ max workO workI / 2 ^ 122 :=
    outer123_add_aggr123_le.2
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-- **3-Stage Shared-Oracle Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Production Handwritten
Aggregator (`MultiStark.aggregateProgram`) → Certified Compiled IxVM + `hCoh`-Free
`TopoShardOrdered` Sharded `PartitionGlue` & `CompiledLeaf` in `VSet.{u}` (122–123 bits):**
ZK parity counterpart to
`compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap`,
pinning `AggregateProgramAstPinned MultiStark.aggregateProgram = true`,
`RecursionVerifierAstPinned MultiStark.recursionProgram = true`,
`Nonempty (ModulesArtifact l.prepared)`, and `IxVMKeyPinFacts`. -/
theorem compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨vO, hvO, hOuterBound⟩ :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hpinF, hchkV⟩ :=
    outer_driver_keyPin_and_artifact hLinkDrv hStrict hsV hdecV hfixedV hpinV
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n := by
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    exact fun _ _ hStmt hVm dd hcl =>
      ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ
        (compiled_ixvm_leaf_sound_driver_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
          hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
          hbV hexV hkV hsV hrootV hDepthCap hHfuel (hStmt hVm dd hcl))
  obtain ⟨hAstA, hAstRec, -, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.HandwrittenAggrPcd.handwritten_aggr_parametric_pcd_depth_bits_123
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q hQ
    outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workO workI
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in :=
    jointInnerAdv_queryBound specO hQ outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hmain preparedA argsOf execChildren children calls Class
      (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
      (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf
      (OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) d
      (fun Valid ch l n₀ hall hleaf _ _ => not_outerCompiledLeafShardedTopoFails_of_valid hΩ hall hleaf)
      ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) :=
    hOuterBound ((Digest × Digest) × A)
      (jointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
      (NS + Q) (jointOuterAdv_queryBound hNS_QB hQ) outerOut
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
              kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI
      (OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  have h123 : workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 ≤ (workO + workI) / 2 ^ 123 :=
    outer123_7_add_aggr123_le (Nat.cast_nonneg _)
  have h122 : (workO + workI) / (2 : ℝ) ^ 123 ≤ max workO workI / 2 ^ 122 :=
    outer123_add_aggr123_le.2
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-- **Grand Capstone 3-Stage Shared-Oracle Hiding / ZK `OuterZkCompact` (`--stark-zk`) →
Production Fixed-Leaf-VK Handwritten Aggregator
(`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled IxVM +
`hCoh`-Free `Sq8PartitionCoherence.TopoShardOrdered` Sharded `PartitionGlue` & `CompiledLeaf` in
`VSet.{u}` (122–123 bits):**
ZK parity counterpart to
`compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap`,
uniting 123.7-bit hiding/ZK outer STARK compression (`outerVerify_zk_source_sound_bits_123_7_closed`),
fixed-leaf-VK handwritten aggregator (`FixedIxvmAggregateProgramAstPinned progA = true` including
fail-closed `2^39` `assert_row_budget_fixed`, `RecursionVerifierAstPinned = true`), driver-certified
compiled IxVM (`strictOk = true`, `Nonempty (ModulesArtifact l.prepared)`), and full 3-way
`OuterCompiledLeafShardedTopoFails` over ONE shared `ByteAns` oracle at 122–123 bits. -/
theorem compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨vO, hvO, hOuterBound⟩ :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hpinF, hchkV⟩ :=
    outer_driver_keyPin_and_artifact hLinkDrv hStrict hsV hdecV hfixedV hpinV
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n := by
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    exact fun _ _ hStmt hVm dd hcl =>
      ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ
        (compiled_ixvm_leaf_sound_driver_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
          hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
          hbV hexV hkV hsV hrootV hDepthCap hHfuel (hStmt hVm dd hcl))
  obtain ⟨hAstA, hAstRec, -, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.HandwrittenAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123
      hprog hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q hQ
    outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workO workI
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in :=
    jointInnerAdv_queryBound specO hQ outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hmain preparedA argsOf execChildren children calls Class
      (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
      (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf
      (OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) d
      (fun Valid ch l n₀ hall hleaf _ _ => not_outerCompiledLeafShardedTopoFails_of_valid hΩ hall hleaf)
      ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) :=
    hOuterBound ((Digest × Digest) × A)
      (jointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
      (NS + Q) (jointOuterAdv_queryBound hNS_QB hQ) outerOut
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
              kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI
      (OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  have h123 : workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 ≤ (workO + workI) / 2 ^ 123 :=
    outer123_7_add_aggr123_le (Nat.cast_nonneg _)
  have h122 : (workO + workI) / (2 : ℝ) ^ 123 ≤ max workO workI / 2 ^ 122 :=
    outer123_add_aggr123_le.2
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩


/-! ### 3-Stage Shared-Oracle Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` + `TopoShardOrdered` E2E Headlines (`OuterCompact` & `OuterZkCompact`) -/

private theorem outer_forall₂_imp {α β : Type} {P Q : α → β → Prop}
    (himp : ∀ a b, P a b → Q a b) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ P xs ys → List.Forall₂ Q xs ys
  | _, _, List.Forall₂.nil => List.Forall₂.nil
  | _, _, List.Forall₂.cons h rest => List.Forall₂.cons (himp _ _ h) (outer_forall₂_imp himp rest)

private theorem outer_exists_forall₂_of_forall_mem {α β : Type} {P : α → β → Prop} :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, P a b) → ∃ bs : List β, List.Forall₂ P l bs
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: rest, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨bs, hbs⟩ := outer_exists_forall₂_of_forall_mem rest
      (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨b :: bs, List.Forall₂.cons hb hbs⟩

private theorem outer_forall₂_collision_or_all_verdict
    {Verdict : _root_.Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {assumed : Bool} {b : _root_.Address} {view : IxVM.Refinement.View}
    {entries : List CompiledLeaf.CompiledShardEntry}
    {entryBlobs : List (List ByteArray)}
    (h : List.Forall₂
      (fun e blobs =>
        Ix.Claim.de e.claimBytes = .ok e.claim ∧
        Ix.Cert.Aggr.InScopeConditionalTyping assumed e.claim ∧
        (∃ ctx, e.claim.context? = some ctx ∧ ctx.binding = b) ∧
        Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds ∧
        Ix.Cert.Aggr.ShardClaimAssumptions e.claim view e.asms ∧
        (CompiledLeaf.RunHashedCollision blobs [e.claimBytes] ∨
          Verdict e.claimDigest e.claimBytes e.claim blobs))
      entries entryBlobs) :
    CompiledLeaf.RunHashedCollision entryBlobs.flatten
        (CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
      List.Forall₂
        (fun e blobs =>
          Ix.Claim.de e.claimBytes = .ok e.claim ∧
          Ix.Cert.Aggr.InScopeConditionalTyping assumed e.claim ∧
          (∃ ctx, e.claim.context? = some ctx ∧ ctx.binding = b) ∧
          Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds ∧
          Ix.Cert.Aggr.ShardClaimAssumptions e.claim view e.asms ∧
          Verdict e.claimDigest e.claimBytes e.claim blobs)
        entries entryBlobs := by
  induction h with
  | nil => exact Or.inr List.Forall₂.nil
  | @cons e blobs rest restBlobs hhead _ ih =>
    obtain ⟨hde, hsc, hctx, hseeds, hasms, hcv⟩ := hhead
    rcases hcv with hcol | hv
    · refine Or.inl (hcol.mono ?_ ?_)
      · intro x hx; exact List.mem_append_left restBlobs.flatten hx
      · intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact List.mem_cons_self
    · rcases ih with hrestCol | hrestV
      · refine Or.inl (hrestCol.mono ?_ ?_)
        · intro x hx; exact List.mem_append_right blobs hx
        · intro y hy; exact List.mem_cons_of_mem e.claimBytes hy
      · exact Or.inr (List.Forall₂.cons ⟨hde, hsc, hctx, hseeds, hasms, hv⟩ hrestV)

private theorem outer_pinnedAcceptedAggrTree_catalog_zero_dynamicLinkDischarges_aux
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt} (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim stmt) :
    ∀ (members : (_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) → Prop),
      stmt = .catalogStmt members → t.dynamicLinkDischarges = 0 := by
  induction t with
  | wrap _ _ sub ih =>
    intro members hEq
    exact ih members hEq
  | catalogJoin _ _ tL tR hSL hSR _ ihL ihR =>
    intro _ _
    have hUL : ∀ m : ValidatorMode _root_.Address,
        m.isBindingDischarged = true → m.isLinked = false := by
      intro m hm
      cases m <;> simp [ValidatorMode.isBindingDischarged, ValidatorMode.isLinked] at hm ⊢
    have hZeroL : tL.dynamicLinkDischarges = 0 := by
      rcases hSL with ⟨mode, S, Ax, hEq, hDis, _⟩ | hEq
      · subst hEq
        exact tL.unlinked_zero_dynamicLinkDischarges (hUL mode hDis)
      · exact ihL _ hEq
    have hZeroR : tR.dynamicLinkDischarges = 0 := by
      rcases hSR with ⟨mode, S, Ax, hEq, hDis, _⟩ | hEq
      · subst hEq
        exact tR.unlinked_zero_dynamicLinkDischarges (hUL mode hDis)
      · exact ihR _ hEq
    simp [AggregateSpec.PinnedAcceptedAggrTree.dynamicLinkDischarges, hZeroL, hZeroR]
  | leaf _ _ | bindingLeaf _ _ | evalDischargerLeaf _ _
  | pairFlat _ _ _ _ _ _ _ _ _ | pairStructural _ _ _ _ _ _ _ _ _
  | rangeLeaf _ _ _ | rangeJoin _ _ _ _ | rangeRoot _ _ _ _ _
  | dischargeBinding _ _ _ _ _ | crossBinding _ _ _ _ _ _ _ _ _ _
  | dynamicLink _ _ _ _ _ _ | dischargeEvalStep _ _ _ _ _ _ _
  | dischargeEvalAll _ _ _ _ _ _ _ | dischargeEvalLinkedFinal _ _ _ _ _ _ _
  | dischargeEvalViaDynamicLink _ _ _ _ _ _ _ _ =>
    intro _ hEq
    cases hEq

/-- **Combined Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` + `TopoShardOrdered`
Depth-`d` Failure Event for 3-Stage Outer E2E (`OuterCatalogVSetFails`):**
simultaneously captures:
1. Full single-leaf and two-run `VSet.{u}` consistency + pure 3-way run-hashed `no-False`
   (`CompiledIxVMVSetFullConsumerFails`),
2. Direct `PartitionGlue.gluePartition_actually_hashed_byte_tied` gluing under structural
   `Sq8PartitionCoherence.TopoShardOrdered` (`ShardedPartitionGluedOutcome`) for EVERY member
   binding `b` in the tree, AND
3. General Shape-16 `Catalog` soundness (`AggrDerivation19`, `AggrNodeHolds`,
   `t.dynamicLinkDischarges = 0`, `∀ b S Ax, members (b, S, Ax) → ∀ x, S x → ValidElem b Ax x`
   under `WellFounded (fun y x => sem.Dep x y)` and `hStep`) TOGETHER WITH per-member unconditional
   (`Ax = ∅`) `CompiledLeaf` concrete `VSet.{u}` `Model` + `Consistent` + `SeedStoredAt` +
   `AllBound` (modulo run/view BLAKE3 collision) for EVERY unconditional catalog member `(b, S, ∅)`
   whose compiled-IxVM leaves form a `PcdTreeClosedPartition` under `TopoShardOrdered`. -/
def OuterCatalogVSetFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry)
    (batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop)
    (ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l ∨
  (∃ (bindRef : ByteArray) (b : _root_.Address)
      (shardSpecs : List (ByteArray × Ix.Claim)),
      PcdShardedPartitionWitness kA kV idxV ch n₀ d l bindRef b shardSpecs ∧
      (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
          (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
        shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
        IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
        IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet.{u} pBind b shards) ∧
      ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs) ∨
  (∃ (members : (_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) → Prop)
      (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim (.catalogStmt members)),
      ¬ (_root_.Aggr.AggrDerivation19 sem batchClaim (.catalogStmt members) ∧
         _root_.Aggr.AggrNodeHolds sem (.catalogStmt members) ∧
         t.dynamicLinkDischarges = 0 ∧
         (∀ b S Ax, members (b, S, Ax) → ∀ x, S x → ValidElem b Ax x) ∧
         (∀ (b : _root_.Address) (S : _root_.Address → Prop)
            (assumed : Bool) (view : IxVM.Refinement.View)
            (entries : List CompiledLeaf.CompiledShardEntry),
           members (b, S, fun _ => False) →
           PcdTreeClosedPartition kA kV idxV ch n₀ d l b assumed view entries →
           (∀ x, S x ↔ x ∈ CompiledLeaf.CompiledShardEntry.allSeeds entries) →
           (∀ (tblBytes : ByteArray) (rtB : IxCCAiur.IxVM.IxonWire.WRoleTable),
             _root_.Address.blake3Pure tblBytes = b →
             IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray tblBytes) = some rtB →
             IxCCAiur.IxVM.IxonWire.checkWRoleTable rtB = true →
             IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true →
             ∃ tRole, IxCCAiur.IxVM.PartitionGlue.RoleTableRefinesSpec tblBytes rtB tRole) →
           (∀ (e : CompiledLeaf.CompiledShardEntry)
               (p : IxCCAiur.IxVM.VerifyParams) (seeds : List IxCCAiur.IxVM.Wire.DigestWords),
             e ∈ entries →
             Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds →
             IxCCAiur.IxVM.PartitionGlue.shardSeedsOf p e.claim = some seeds →
             ∀ s ∈ e.seeds, s.hash.size = 32 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress s ∈ seeds) →
           (∀ (e : CompiledLeaf.CompiledShardEntry)
               (p : IxCCAiur.IxVM.VerifyParams) (s : _root_.Address)
               (raw : IxCCAiur.IxVM.Wire.ByteList) (c : Ixon.Constant)
               (ms : Array Ixon.MutConst),
             e ∈ entries → IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk p →
             (let dS := IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure e.claimBytes)
              IxCCAiur.IxVM.verify p dS.w0 dS.w1 dS.w2 dS.w3 dS.w4 dS.w5 dS.w6 dS.w7 = 1) →
             p.index.readConst (IxCCAiur.IxVM.WireLift.digestWordsOfAddress s) = some raw →
             Ixon.deConstantExact (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw) = .ok c →
             c.info = .muts ms →
             ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
             ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j) →
           (∀ (pB : IxCCAiur.IxVM.VerifyParams) (bindingBytes : ByteArray)
               (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
             shards.map (fun s => (s.claimBytes, s.claim)) =
               entries.map (fun e => (e.claimBytes, e.claim)) →
             IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pB bindingBytes b shards →
             IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet.{u} pB b shards) →
           ∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
             (entryBlobs : List (List ByteArray)),
             (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b)) ∧
             PcdLeafRunOk hΩ b (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
             List.Forall₂ (fun e blobs => PcdLeafRunOk hΩ b e.claimDigest blobs) entries entryBlobs ∧
             (CompiledLeaf.RunOrViewCollision view (bindBlobs ++ entryBlobs.flatten)
                 (bindingBytes :: CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
               ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
                 tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
                 _root_.Address.blake3Pure tblBytes = b ∧
                 Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
                 tRole.check = .ok () ∧
                 IxVM.Consistency.AllBound tRole ∧
                 (∀ s, S s → CompiledLeaf.SeedStoredAt tRole
                   (bindBlobs ++ entryBlobs.flatten) env s) ∧
                 Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
                 @Ix.Kernel.Consistent .anon env))))

private theorem not_outerCatalogVSetFails_of_not_fullFails
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l) :
    ¬ OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch n₀ d l := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  rintro (hFull | ⟨bindRef, b, shardSpecs, hPart, hTopo, hNotGlue⟩ | ⟨members, t, hNotCat⟩)
  · exact hNotFails hFull
  · exact hNotGlue (shardedPartitionGluedOutcome_of_not_fullFails hΩ hNotFails hPart
      (fun pBind shards hMap hVP =>
        IxCC.AiurBackend.Sq8PartitionCoherence.partitionOrderedCoherent_of_topoOrdered
          Ix.Kernel.VSet.{u} (hTopo pBind shards hMap hVP)))
  · refine hNotCat ⟨t.toDerivation19, aggrDerivation19_invariant t.toDerivation19,
      outer_pinnedAcceptedAggrTree_catalog_zero_dynamicLinkDischarges_aux t members rfl,
      aggrDerivation19_catalog_sound hWf hStep t.toDerivation19, ?_⟩
    intro b S assumed view entries _ hPart hS hRoleSpecBind hSeedsAlign hCidx hTopo
    obtain ⟨bindingBytes, bindingSpec, pB, nB, dB, hBindDe, hpB, hnB, hVmB, hclB, hDigB⟩ :=
      hPart.binding_exists
    have hbSize := claimDe_binding_b_size hBindDe
    have hCoh := pcdCompiledPartitionCoherence hΩ hbSize (assumed := assumed)
      hRoleSpecBind hSeedsAlign hCidx
      (fun pB' bindingBytes' shards hMap hVP =>
        IxCC.AiurBackend.Sq8PartitionCoherence.partitionOrderedCoherent_of_topoOrdered
          Ix.Kernel.VSet.{u} (hTopo pB' bindingBytes' shards hMap hVP))
    have hLeafB : IxVMVSetFullLeafConclusion hΩ dB :=
      Classical.byContradiction fun hnot =>
        hNotFails (Or.inl ⟨pB, nB, dB, hpB, hnB, hVmB, hclB, hnot⟩)
    obtain ⟨bindBlobs, hBindRun, hBindRes⟩ :=
      pcdRunOrVerdict_of_leafConclusion hΩ bindingBytes (.binding bindingSpec b) hBindDe hDigB hLeafB
    have hEntryExists : ∀ e ∈ entries,
        ∃ blobs : List ByteArray,
          PcdLeafRunOk hΩ b e.claimDigest blobs ∧
          Ix.Claim.de e.claimBytes = .ok e.claim ∧
          Ix.Cert.Aggr.InScopeConditionalTyping assumed e.claim ∧
          (∃ ctx, e.claim.context? = some ctx ∧ ctx.binding = b) ∧
          Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds ∧
          Ix.Cert.Aggr.ShardClaimAssumptions e.claim view e.asms ∧
          (CompiledLeaf.RunHashedCollision blobs [e.claimBytes] ∨
            PcdRawVerdict hΩ b e.claimDigest e.claimBytes e.claim blobs) := by
      intro e he
      obtain ⟨hde, hsc, hctx, hseeds, hasms, pS, nS, dS, hpS, hnS, hVmS, hclS, hDigS⟩ :=
        hPart.entries_valid e he
      have hLeafS : IxVMVSetFullLeafConclusion hΩ dS :=
        Classical.byContradiction fun hnot =>
          hNotFails (Or.inl ⟨pS, nS, dS, hpS, hnS, hVmS, hclS, hnot⟩)
      obtain ⟨blobs, hrun, hres⟩ :=
        pcdRunOrVerdict_of_leafConclusion hΩ e.claimBytes e.claim hde hDigS hLeafS
      exact ⟨blobs, hrun, hde, hsc, hctx, hseeds, hasms, hres⟩
    obtain ⟨entryBlobs, hAll⟩ := outer_exists_forall₂_of_forall_mem entries hEntryExists
    have hEntryRuns : List.Forall₂ (fun e blobs => PcdLeafRunOk hΩ b e.claimDigest blobs) entries entryBlobs :=
      outer_forall₂_imp (fun _ _ h => h.1) hAll
    have hEntryBody := outer_forall₂_imp (fun _ _ h => h.2) hAll
    refine ⟨bindingBytes, bindBlobs, entryBlobs, ⟨bindingSpec, hBindDe⟩, hBindRun, hEntryRuns, ?_⟩
    rcases hBindRes with hBindCol | hBindV
    · refine Or.inl (CompiledLeaf.RunOrViewCollision.of_runHashed (hBindCol.mono ?_ ?_))
      · intro x hx; exact List.mem_append_left entryBlobs.flatten hx
      · intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact List.mem_cons_self
    · rcases outer_forall₂_collision_or_all_verdict hEntryBody with hEntryCol | hAllV
      · refine Or.inl (CompiledLeaf.RunOrViewCollision.of_runHashed (hEntryCol.mono ?_ ?_))
        · intro x hx; exact List.mem_append_right bindBlobs hx
        · intro y hy; exact List.mem_cons_of_mem bindingBytes hy
      · rcases hCoh.glue bindingBytes bindingSpec bindBlobs entryBlobs hBindDe hBindV hAllV
            hPart.dag_closed with hCol | hMod
        · exact Or.inl hCol
        · obtain ⟨tblBytes, tRole, env, hmem, hhash, hof, hchk, hall, hcov, hmodel, hcons⟩ :=
            @CompiledLeaf.compiledLeafKernelModel_consistent.{u + 1}
              Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) _ _ _ hMod
          exact Or.inr ⟨tblBytes, tRole, env, hmem, hhash, hof, hchk, hall,
            fun s hs => hcov s ((hS s).mp hs), hmodel, hcons⟩

private theorem not_outerCatalogVSetFails_of_valid
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {kA kV : Key} {idxV : ℕ}
    {Valid : Log ByteAns → ByteNode → Prop} {ch : Log ByteAns → ByteNode → List ByteNode}
    {l : Log ByteAns} {n₀ : ByteNode} {d : ℕ}
    (hall : ∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n)
    (hleaf : ∀ l' n, Valid l' n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) :
    ¬ OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch n₀ d l :=
  not_outerCatalogVSetFails_of_not_fullFails hΩ hWf hStep
    (not_compiledIxVMVSetFullConsumerFails_of_valid hΩ hall hleaf)

/-- **3-Stage Shared-Oracle Transparent `OuterCompact` → Compiled Aggregator → Driver-Certified
Compiled IxVM Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` + `TopoShardOrdered`
(122–123 bits):**
Composes 124-bit `outerVerify_source_sound_closed` with 123-bit compiled-aggregator + compiled-IxVM
PCD over ONE shared `ByteAns` oracle (`threeStageJointExp`), ruling out EITHER outer mirror failure
OR the full 3-way `OuterCatalogVSetFails` event. -/
theorem compiled_ixvm_outer_compact_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hpinF, -, -, -, -, htree, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, htree, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R specO Class κ hκ0 hK A adv Q WO hQ hWO outerOut rootI
    hCl WI hWI d NS NTO NO Q_in W_in workO workI
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in :=
    jointInnerAdv_queryBound specO hQ outerOut
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hInnerProbRaw⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK ((Digest × A) × Bool)
      (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  have hInnerProb :
      prob (fun r l => r.2 = true ∧
          OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI r.1) d l)
        (experiment R.verifier (afterSetup
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (jointInnerAdv specO adv outerOut)) rootI) [] ≤
      workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in :=
    (prob_mono (fun r l ⟨hacc, hBad⟩ =>
      ⟨hacc, Classical.byContradiction fun hNotFails =>
        not_outerCatalogVSetFails_of_not_fullFails hΩ hWf hStep hNotFails hBad⟩) _ _).trans
      hInnerProbRaw
  refine ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / 2 ^ 124 :=
    TightBound.prob_le_of_min_le
      (htb ((Digest × Digest) × A)
        (jointOuterAdv
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
        (NS + Q) (NS * 2 + WO)
        (jointOuterAdv_queryBound hNS_QB hQ)
        (jointOuterAdv_queryCost_v6Single hNS_QB hWO)
        outerOut)
      (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT (NS + Q) (NS * 2 + WO))
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI
      (OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  obtain ⟨h123, h122⟩ := outer124_add_aggr123_le (wO := workO) (wA := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-- **3-Stage Shared-Oracle Transparent `OuterCompact` → Production Handwritten Aggregator
(`MultiStark.aggregateProgram`) → Driver-Certified Compiled IxVM Multi-Member Shape-16 `Catalog`
(`.ixc`) + `VSet.{u}` + `TopoShardOrdered` (122–123 bits):**
Backs shrunk transparent `IXSTARK6` verification of `.ixc` catalog roots under `--ixvm-compiled`! -/
theorem compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hpinF, hchkV⟩ :=
    outer_driver_keyPin_and_artifact hLinkDrv hStrict hsV hdecV hfixedV hpinV
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n := by
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    exact fun _ _ hStmt hVm dd hcl =>
      ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ
        (compiled_ixvm_leaf_sound_driver_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
          hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
          hbV hexV hkV hsV hrootV hDepthCap hHfuel (hStmt hVm dd hcl))
  obtain ⟨hAstA, hAstRec, -, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.HandwrittenAggrPcd.handwritten_aggr_parametric_pcd_depth_bits_123
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WO hQ hWO
    outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workO workI
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in :=
    jointInnerAdv_queryBound specO hQ outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hmain preparedA argsOf execChildren children calls Class
      (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
      (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf
      (OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) d
      (fun Valid ch l n₀ hall hleaf _ _ =>
        not_outerCatalogVSetFails_of_valid hΩ hWf hStep hall hleaf)
      ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / 2 ^ 124 :=
    TightBound.prob_le_of_min_le
      (htb ((Digest × Digest) × A)
        (jointOuterAdv
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
        (NS + Q) (NS * 2 + WO)
        (jointOuterAdv_queryBound hNS_QB hQ)
        (jointOuterAdv_queryCost_v6Single hNS_QB hWO)
        outerOut)
      (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT (NS + Q) (NS * 2 + WO))
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI
      (OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  obtain ⟨h123, h122⟩ := outer124_add_aggr123_le (wO := workO) (wA := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-- **3-Stage Shared-Oracle Transparent `OuterCompact` → Production Fixed-Leaf-VK Handwritten
Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified
Compiled IxVM Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` + `TopoShardOrdered`
(122–123 bits):**
Backs shrunk transparent `IXSTARK6` verification of `.ixc` catalog roots under
`--ixvm-compiled --fixed-ixvm-vk`! -/
theorem compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hpinF, hchkV⟩ :=
    outer_driver_keyPin_and_artifact hLinkDrv hStrict hsV hdecV hfixedV hpinV
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n := by
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    exact fun _ _ hStmt hVm dd hcl =>
      ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ
        (compiled_ixvm_leaf_sound_driver_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
          hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
          hbV hexV hkV hsV hrootV hDepthCap hHfuel (hStmt hVm dd hcl))
  obtain ⟨hAstA, hAstRec, -, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.HandwrittenAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123
      hprog hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WO hQ hWO
    outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workO workI
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in :=
    jointInnerAdv_queryBound specO hQ outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hmain preparedA argsOf execChildren children calls Class
      (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
      (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf
      (OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) d
      (fun Valid ch l n₀ hall hleaf _ _ =>
        not_outerCatalogVSetFails_of_valid hΩ hWf hStep hall hleaf)
      ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / 2 ^ 124 :=
    TightBound.prob_le_of_min_le
      (htb ((Digest × Digest) × A)
        (jointOuterAdv
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
        (NS + Q) (NS * 2 + WO)
        (jointOuterAdv_queryBound hNS_QB hQ)
        (jointOuterAdv_queryCost_v6Single hNS_QB hWO)
        outerOut)
      (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT (NS + Q) (NS * 2 + WO))
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI
      (OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  obtain ⟨h123, h122⟩ := outer124_add_aggr123_le (wO := workO) (wA := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-- **3-Stage Shared-Oracle Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Compiled Aggregator →
Driver-Certified Compiled IxVM Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` +
`TopoShardOrdered` (122–123 bits):**
ZK parity counterpart to
`compiled_ixvm_outer_compact_aggr_catalog_vset_e2e_bits_123_strict_withCap`. -/
theorem compiled_ixvm_outer_zk_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨vO, hvO, hOuterBound⟩ :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hpinF, -, -, -, -, htree, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, htree, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R specO Class κ hκ0 hK A adv Q hQ outerOut rootI
    hCl WI hWI d NS NTO NO Q_in W_in workO workI
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in :=
    jointInnerAdv_queryBound specO hQ outerOut
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hInnerProbRaw⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK ((Digest × A) × Bool)
      (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  have hInnerProb :
      prob (fun r l => r.2 = true ∧
          OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI r.1) d l)
        (experiment R.verifier (afterSetup
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (jointInnerAdv specO adv outerOut)) rootI) [] ≤
      workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in :=
    (prob_mono (fun r l ⟨hacc, hBad⟩ =>
      ⟨hacc, Classical.byContradiction fun hNotFails =>
        not_outerCatalogVSetFails_of_not_fullFails hΩ hWf hStep hNotFails hBad⟩) _ _).trans
      hInnerProbRaw
  refine ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) :=
    hOuterBound ((Digest × Digest) × A)
      (jointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
      (NS + Q) (jointOuterAdv_queryBound hNS_QB hQ) outerOut
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI
      (OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  have h123 : workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 ≤ (workO + workI) / 2 ^ 123 :=
    outer123_7_add_aggr123_le (Nat.cast_nonneg _)
  have h122 : (workO + workI) / (2 : ℝ) ^ 123 ≤ max workO workI / 2 ^ 122 :=
    outer123_add_aggr123_le.2
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-- **3-Stage Shared-Oracle Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Production Handwritten
Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled IxVM Multi-Member Shape-16
`Catalog` (`.ixc`) + `VSet.{u}` + `TopoShardOrdered` (122–123 bits):**
Backs shrunk `--stark-zk` `IXSTARK6` verification of `.ixc` catalog roots under `--ixvm-compiled`! -/
theorem compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨vO, hvO, hOuterBound⟩ :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hpinF, hchkV⟩ :=
    outer_driver_keyPin_and_artifact hLinkDrv hStrict hsV hdecV hfixedV hpinV
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n := by
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    exact fun _ _ hStmt hVm dd hcl =>
      ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ
        (compiled_ixvm_leaf_sound_driver_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
          hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
          hbV hexV hkV hsV hrootV hDepthCap hHfuel (hStmt hVm dd hcl))
  obtain ⟨hAstA, hAstRec, -, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.HandwrittenAggrPcd.handwritten_aggr_parametric_pcd_depth_bits_123
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q hQ
    outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workO workI
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in :=
    jointInnerAdv_queryBound specO hQ outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hmain preparedA argsOf execChildren children calls Class
      (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
      (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf
      (OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) d
      (fun Valid ch l n₀ hall hleaf _ _ =>
        not_outerCatalogVSetFails_of_valid hΩ hWf hStep hall hleaf)
      ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) :=
    hOuterBound ((Digest × Digest) × A)
      (jointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
      (NS + Q) (jointOuterAdv_queryBound hNS_QB hQ) outerOut
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI
      (OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  have h123 : workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 ≤ (workO + workI) / 2 ^ 123 :=
    outer123_7_add_aggr123_le (Nat.cast_nonneg _)
  have h122 : (workO + workI) / (2 : ℝ) ^ 123 ≤ max workO workI / 2 ^ 122 :=
    outer123_add_aggr123_le.2
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-- **3-Stage Shared-Oracle Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Production Fixed-Leaf-VK
Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) →
Driver-Certified Compiled IxVM Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` +
`TopoShardOrdered` (122–123 bits):**
Backs shrunk `--stark-zk` `IXSTARK6` verification of `.ixc` catalog roots under
`--ixvm-compiled --fixed-ixvm-vk`! -/
theorem compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨vO, hvO, hOuterBound⟩ :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hpinF, hchkV⟩ :=
    outer_driver_keyPin_and_artifact hLinkDrv hStrict hsV hdecV hfixedV hpinV
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n := by
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    exact fun _ _ hStmt hVm dd hcl =>
      ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ
        (compiled_ixvm_leaf_sound_driver_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
          hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
          hbV hexV hkV hsV hrootV hDepthCap hHfuel (hStmt hVm dd hcl))
  obtain ⟨hAstA, hAstRec, -, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.HandwrittenAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123
      hprog hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q hQ
    outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workO workI
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in :=
    jointInnerAdv_queryBound specO hQ outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hmain preparedA argsOf execChildren children calls Class
      (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
      (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf
      (OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) d
      (fun Valid ch l n₀ hall hleaf _ _ =>
        not_outerCatalogVSetFails_of_valid hΩ hWf hStep hall hleaf)
      ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) :=
    hOuterBound ((Digest × Digest) × A)
      (jointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
      (NS + Q) (jointOuterAdv_queryBound hNS_QB hQ) outerOut
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI
      (OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  have h123 : workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 ≤ (workO + workI) / 2 ^ 123 :=
    outer123_7_add_aggr123_le (Nat.cast_nonneg _)
  have h122 : (workO + workI) / (2 : ℝ) ^ 123 ≤ max workO workI / 2 ^ 122 :=
    outer123_add_aggr123_le.2
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

end EndToEndAndCompiledLeafBridges

/-! ## Section 5B: Pinned-VK `--stark-zk` 3-Stage Grand Capstones & Hiding `LeanTiling2V1` 3-Stage E2E (`PinnedVkZkAndHidingTiling2E2E`) -/

section PinnedVkZkAndHidingTiling2E2E

open Ix.Cert.Aggr
open Ix.DynamicLink
open _root_.Aggr

/-- **Pinned-VK `--stark-zk` Key-Check Bridge (`outerZkPinnedVk_facts`):**
Given `outerAccepts true` + `outerZkKeyCheckPinnedVk` (the live path `BatchVerifier.checkOuter`
executes when verifying pinned `--stark-zk` `IXSTARK6` v3 proofs with `fixed.isEmpty`) together
with offline-certified `(hdecO, hsysO, hTO, hRootO)`, discharges ALL structural `ZkKey` checks,
`OuterZkSoundImportedBits (123.7)` on `vkBytesO`, AND CertiFRI's bundled
`Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true` (bridging `vkBytesO` to
`encodeZkKey keyO` via `decodeZkKey_encodeZkKey_of_fixedRoot`). -/
theorem outerZkPinnedVk_facts
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO)
    (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO]) :
    ∃ Pf pre,
      outerProfile true profile = some Pf ∧
      outerHidingPreset profile = some pre ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      keyO.check = true ∧
      keyO.key.wireOk = true ∧
      keyO.randomizerWidth < 65536 ∧
      keyO.minLogDegree < 65536 ∧
      Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true := by
  obtain ⟨Pf, pre, hP, hpre, hchkVk⟩ :=
    zkKeyChecksSingleImported_of_outerZkKeyCheckPinnedVk hkO hdecO hsysO hTO hRootO
  obtain ⟨P', _, k', sys', hP', hdec', hsys', hwO, hrwO, hmlO, hckO, -⟩ :=
    outerZkKeyCheckPinnedVk_spec hkO
  rw [hP] at hP'; cases hP'
  rw [hdecO] at hdec'; cases hdec'
  rw [hsysO] at hsys'; cases hsys'
  obtain ⟨Pf2, hP2, hv, hbits⟩ :=
    outerVerify_zk_sound_pinnedVk_bits_123_7 hacc hkO hdecO hsysO hTO hRootO
  rw [hP] at hP2; cases hP2
  have hdecEnc : decodeZkKey (encodeZkKey keyO) = some keyO :=
    CertiFri.P3.VerifyBytesZkSingleImported.decodeZkKey_encodeZkKey_of_fixedRoot hwO hrwO hmlO hckO hRootO
  have hchkEnc : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true := by
    unfold Profile.zkKeyChecksSingleImported ZkKeyChecks.keyOk at hchkVk ⊢
    rw [hdecO] at hchkVk
    rw [hdecEnc]
    exact hchkVk
  exact ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hchkEnc⟩

/-- Reusable 3-stage shared-oracle hiding / ZK (`--stark-zk`) core parameterized by an arbitrary
outer statement predicate `OuterStmt` with 123.7-bit ZK outer soundness (used by both hiding
`LeanTiling2V1` Option C single and Option B mixed-strict 3-stage headlines). -/
private theorem compiled_ixvm_outer_zk_stmt_core_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Pf : Profile} {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (OuterStmt : BatchPreamble Goldilocks Digest → Prop)
    (hOuter1237 :
      let N := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
      let NT := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterStmt
                  (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk keyO sysO TO adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ))
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterStmt
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  obtain ⟨vO, hvO, hOuterBound⟩ := hOuter1237
  refine ⟨hMod, hpinF, hclV, hchkV, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R specO Class κ hκ0 hK A adv Q hQ outerOut rootI
    hCl WI hWI d NS NTO NO Q_in W_in workO workI
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in :=
    jointInnerAdv_queryBound specO hQ outerOut
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hInnerProb⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK ((Digest × A) × Bool)
      (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
            adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) :=
    hOuterBound ((Digest × Digest) × A)
      (jointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
      (NS + Q) (jointOuterAdv_queryBound hNS_QB hQ) outerOut
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI
      (CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  have h123 : workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 ≤ (workO + workI) / 2 ^ 123 :=
    outer123_7_add_aggr123_le (Nat.cast_nonneg _)
  have h122 : (workO + workI) / (2 : ℝ) ^ 123 ≤ max workO workI / 2 ^ 122 :=
    outer123_add_aggr123_le.2
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-- **Pinned-VK Hiding / ZK (`--stark-zk`) Option C (`SingleCircuit`, UNGUARDED) 4-Hop
`LeanTiling2V1` 3-Stage E2E (`122–123` bits):**
Directly composes `OuterTiling2Sound.outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123_7`
(matching `BatchVerifier.checkOuter`'s live pinned-VK `--stark-zk` `IXSTARK6` v3 path with
`fixed.isEmpty`) + `OuterTiling2SingleMirrorBridge` + `CompiledIxVMAggrE2E` over ONE shared
`ByteAns` random oracle. -/
theorem compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (bridge : OuterTiling2SingleMirrorBridge sysO TO LO)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => bridge.Holds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          (∀ k Q, 0 ≤ κ k Q) →
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
              (∀ l n, Valid l n → IsAggrNode kA kV n →
                ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                  CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                  ∀ {tbl : List ByteArray}
                    (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                    (t : AggregatePure.AggrTreeWitness),
                    t.rootStep = w →
                    AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                    AggregateSpec.AggrTreeCovered tbl t →
                    AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                    AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                    Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                      (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                    _root_.Aggr.AggrDerivation19 sem batchClaim
                      (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
              (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
              (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, hP, hv, vO, hvO, hOuterBound⟩ :=
    outerVerify_zk_tiling2Single_sound_pinnedVk_bits_123_7 LO hacc hkO hdecO hsysO hTO hRootO
  have hOuterBridge :
      let N := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
      let NT := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ bridge.Holds
                  (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk keyO sysO TO adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) :=
    ⟨vO, hvO, fun A adv Q hQ output =>
      (prob_mono (fun out l hE => ⟨hE.1, fun hsrc => hE.2 (bridge.toMirror _ hsrc)⟩) _ _).trans
        (hOuterBound A adv Q hQ output)⟩
  obtain ⟨hMod, hpinF, hclV, hchkV, vO', hvO', vA, hvA, vV, hvV, hjoint⟩ :=
    compiled_ixvm_outer_zk_stmt_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
      bridge.Holds hOuterBridge
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hpinF, hclV, hchkV, vO', hvO', vA, hvA, vV, hvV, hjoint⟩

/-- **Pinned-VK Hiding / ZK (`--stark-zk`) Option B (`MixedCompact`, STRICT UNGUARDED
`outerProfileStrict true`) 4-Hop `LeanTiling2V1` 3-Stage E2E (`122–123` bits):**
Directly composes `OuterTiling2Sound.outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123_7`
(discharging `Admissible.fixedActiveOk` automatically via `rejectInactivePreprocessed := true`!)
+ `OuterTiling2MixedMirrorBridge` + `CompiledIxVMAggrE2E` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (bridge : OuterTiling2MixedMirrorBridge sysO TO LO)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => bridge.Holds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          (∀ k Q, 0 ≤ κ k Q) →
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
              (∀ l n, Valid l n → IsAggrNode kA kV n →
                ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                  CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                  ∀ {tbl : List ByteArray}
                    (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                    (t : AggregatePure.AggrTreeWitness),
                    t.rootStep = w →
                    AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                    AggregateSpec.AggrTreeCovered tbl t →
                    AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                    AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                    Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                      (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                    _root_.Aggr.AggrDerivation19 sem batchClaim
                      (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
              (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
              (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, hP, hv, vO, hvO, hOuterBound⟩ :=
    outerVerify_zk_tiling2Mixed_sound_pinnedVkStrict_bits_123_7 LO hacc hkO hdecO hsysO hTO hRootO
  have hOuterBridge :
      let N := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
      let NT := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ bridge.Holds
                  (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk keyO sysO TO adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) :=
    ⟨vO, hvO, fun A adv Q hQ output =>
      (prob_mono (fun out l hE => ⟨hE.1, fun hsrc => hE.2 (bridge.toMirror _ hsrc)⟩) _ _).trans
        (hOuterBound A adv Q hQ output)⟩
  obtain ⟨hMod, hpinF, hclV, hchkV, vO', hvO', vA, hvA, vV, hvV, hjoint⟩ :=
    compiled_ixvm_outer_zk_stmt_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
      bridge.Holds hOuterBridge
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hpinF, hclV, hchkV, vO', hvO', vA, hvA, vV, hvV, hjoint⟩

/-- **Pinned-VK 3-Stage Shared-Oracle Hiding / ZK `OuterZkCompact` (`--stark-zk`, `IXSTARK6` v3
with `fixed.isEmpty`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled IxVM (`hCoh`-Free `TopoShardOrdered` Sharded `PartitionGlue` & `CompiledLeaf` in `VSet.{u}`, 122–123 bits):**
Directly connects `BatchVerifier.checkOuter`'s live pinned-VK `--stark-zk` verifier checks
(`outerAccepts true` + `outerZkKeyCheckPinnedVk`) + offline-certified `(hdecO, hsysO, hTO, hRootO)`
to `OuterZkSoundImportedBits (123.7)` AND full 3-stage shared-oracle `OuterMirrorLenientHolds` +
inner compiled-IxVM `VSet.{u}` soundness at `122–123` bits! -/
theorem compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO)
    (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
          (argsOf : ByteArray → List (Aiur.SourceValue Fp))
          (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterMirrorLenientHolds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hkcEnc⟩ :=
    outerZkPinnedVk_facts hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, hbits,
    compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap hΩ cfg view hashedBlobs refs b₀ entries Dep
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hRootO hkcEnc
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀⟩


/-- **Pinned-VK 3-Stage Shared-Oracle Hiding / ZK `OuterZkCompact` (`--stark-zk`, `IXSTARK6` v3
with `fixed.isEmpty`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled IxVM (`hCoh`-Free `TopoShardOrdered` Sharded `PartitionGlue` & `CompiledLeaf` in `VSet.{u}`, 122–123 bits):**
Directly connects `BatchVerifier.checkOuter`'s live pinned-VK `--stark-zk` verifier checks
(`outerAccepts true` + `outerZkKeyCheckPinnedVk`) + offline-certified `(hdecO, hsysO, hTO, hRootO)`
to `OuterZkSoundImportedBits (123.7)` AND full 3-stage shared-oracle `OuterMirrorLenientHolds` +
inner compiled-IxVM `VSet.{u}` soundness at `122–123` bits! -/
theorem compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO)
    (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (preparedA : Aiur.Modules.Prepared progA)
          (argsOf : ByteArray → List (Aiur.SourceValue Fp))
          (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterMirrorLenientHolds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hkcEnc⟩ :=
    outerZkPinnedVk_facts hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, hbits,
    compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap hΩ cfg view hashedBlobs refs b₀ entries Dep
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hRootO hkcEnc
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀⟩


/-- **Pinned-VK 3-Stage Shared-Oracle Hiding / ZK `OuterZkCompact` (`--stark-zk`, `IXSTARK6` v3
with `fixed.isEmpty`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled IxVM (Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` + `TopoShardOrdered`, 122–123 bits):**
Directly connects `BatchVerifier.checkOuter`'s live pinned-VK `--stark-zk` verifier checks
(`outerAccepts true` + `outerZkKeyCheckPinnedVk`) + offline-certified `(hdecO, hsysO, hTO, hRootO)`
to `OuterZkSoundImportedBits (123.7)` AND full 3-stage shared-oracle `OuterMirrorLenientHolds` +
inner compiled-IxVM `VSet.{u}` soundness at `122–123` bits! -/
theorem compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO)
    (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
          (argsOf : ByteArray → List (Aiur.SourceValue Fp))
          (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterMirrorLenientHolds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hkcEnc⟩ :=
    outerZkPinnedVk_facts hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, hbits,
    compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap hΩ (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hRootO hkcEnc
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀⟩


/-- **Pinned-VK 3-Stage Shared-Oracle Hiding / ZK `OuterZkCompact` (`--stark-zk`, `IXSTARK6` v3
with `fixed.isEmpty`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled IxVM (Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` + `TopoShardOrdered`, 122–123 bits):**
Directly connects `BatchVerifier.checkOuter`'s live pinned-VK `--stark-zk` verifier checks
(`outerAccepts true` + `outerZkKeyCheckPinnedVk`) + offline-certified `(hdecO, hsysO, hTO, hRootO)`
to `OuterZkSoundImportedBits (123.7)` AND full 3-stage shared-oracle `OuterMirrorLenientHolds` +
inner compiled-IxVM `VSet.{u}` soundness at `122–123` bits! -/
theorem compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO)
    (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (preparedA : Aiur.Modules.Prepared progA)
          (argsOf : ByteArray → List (Aiur.SourceValue Fp))
          (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterMirrorLenientHolds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hkcEnc⟩ :=
    outerZkPinnedVk_facts hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, hbits,
    compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap hΩ (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hRootO hkcEnc
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀⟩

end PinnedVkZkAndHidingTiling2E2E

/-! ## Section 5B: Constructive, Bridge-Free `LeanTiling2V1` (`MultiStark.StarkShrinkNarrow.recursionProgram`) E2E

Composes Phase 8A's observed/claimed `LeanTiling2V1` soundness (`OuterTiling2{Single,Mixed}SourceObsHolds`,
`tiling2RetainedOkB`, `fieldArgsBoundedOn_of_tiling2RetainedOkB`,
`outerVerify{,_zk}_tiling2{Single,Mixed}_obs_sound_*`) with Phase 8B's complete refinement of
`MultiStark.StarkShrinkNarrow.recursionProgram` (`Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient`),
eliminating the `OuterTiling2{Single,Mixed}MirrorBridge` hypothesis structure completely across
transparent and pinned-VK hiding (`--stark-zk`) Option C (`SingleCircuit`) and Option B
(`MixedCompact`, strict unguarded) 3-stage compiled-IxVM outer E2E headlines. -/

section ConstructiveNarrowTiling2E2E

open Ix.Cert.Aggr
open Ix.DynamicLink
open _root_.Aggr

/-- **Constructive narrow-sharded outer mirror statement (`OuterTiling2NarrowMirrorLenientHolds`):**
For every pair of digests `a, b : Digest8` and every `Tiling2RootSpec` of `base` targeting
`MultiStark::verify_multi_stark_proof` on `[digestValue a, digestValue b]` whose narrow-sharded
claim rows (`requestClaimRows base.S base.idOf R.root`) equal `batchClaimsFp pre`, the full
lenient pure mirror `Refine.Outer.RecursionEntryMirrorLenient a b` holds constructively. -/
def OuterTiling2NarrowMirrorLenientHolds (base : Tiling2ExportBase)
    (pre : BatchPreamble Goldilocks Digest) : Prop :=
  ∀ (a b : Digest8) (R : Tiling2RootSpec base),
    R.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry →
    R.args = [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] →
    batchClaimsFp pre = requestClaimRows base.S base.idOf R.root →
    RecursionEntryMirrorLenient a b

/-- **Constructive bridge-free Option C (`SingleCircuit`) mirror lemma:**
discharges `OuterTiling2NarrowMirrorLenientHolds LO.base pre` directly from Phase 8A's
`OuterTiling2SingleSourceObsHolds LO pre` and Phase 8B's
`Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` — ZERO `MirrorBridge` structure! -/
theorem outerTiling2SingleSourceObsHolds_to_narrow_lenient
    (prep : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hm : Refine.Outer.NarrowRec.Matches prep)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sys T)
    (hsrc : LO.base.source = prep.environment.source)
    {sel : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prep.environment.assembly.instances}
    (hfind : prep.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some sel)
    (hres : sel.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hret : tiling2RetainedOkB retainedNamesRec LO.base = true)
    {pre : BatchPreamble Goldilocks Digest}
    (hholds : OuterTiling2SingleSourceObsHolds LO pre) :
    OuterTiling2NarrowMirrorLenientHolds LO.base pre := by
  intro a b R hRname hRargs hclaims
  obtain ⟨_, _, _, _, calls, _, hobs, -, -, -, -, hfb⟩ :=
    starkShrinkNarrow_recursion_obsFn_of_single prep LO hsrc hholds hfind R
      (hRname.trans hres.symm) hclaims
  rw [hRargs] at hobs
  exact Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient hm
    (fun entry hf => by rw [hfind] at hf; cases hf; exact hres)
    hobs (fieldArgsBoundedOn_of_tiling2RetainedOkB hret hfb)

/-- **Constructive bridge-free Option B (`MixedCompact`) mirror lemma:**
discharges `OuterTiling2NarrowMirrorLenientHolds LO.base pre` directly from Phase 8A's
`OuterTiling2MixedSourceObsHolds LO pre` and Phase 8B's
`Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` — ZERO `MirrorBridge` structure! -/
theorem outerTiling2MixedSourceObsHolds_to_narrow_lenient
    (prep : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hm : Refine.Outer.NarrowRec.Matches prep)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sys T)
    (hsrc : LO.base.source = prep.environment.source)
    {sel : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prep.environment.assembly.instances}
    (hfind : prep.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some sel)
    (hres : sel.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hret : tiling2RetainedOkB retainedNamesRec LO.base = true)
    {pre : BatchPreamble Goldilocks Digest}
    (hholds : OuterTiling2MixedSourceObsHolds LO pre) :
    OuterTiling2NarrowMirrorLenientHolds LO.base pre := by
  intro a b R hRname hRargs hclaims
  obtain ⟨_, _, _, _, calls, _, hobs, -, -, -, -, hfb⟩ :=
    starkShrinkNarrow_recursion_obsFn_of_mixed prep LO hsrc hholds hfind R
      (hRname.trans hres.symm) hclaims
  rw [hRargs] at hobs
  exact Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient hm
    (fun entry hf => by rw [hfind] at hf; cases hf; exact hres)
    hobs (fieldArgsBoundedOn_of_tiling2RetainedOkB hret hfb)

/-- **Deterministic composition from `OuterTiling2NarrowMirrorLenientHolds` at `fuel ≤ 64`**
to either `Pinned.verifyBatchBytesPinnedWeak = true` on `(kb, cb₀, pb)` or a concrete 256-bit
BLAKE3 collision against `cb₀` — completely bridge-free! -/
theorem outerTiling2NarrowMirrorLenient_to_pinnedWeak_of_fuel64
    {base : Tiling2ExportBase} {pre : BatchPreamble Goldilocks Digest}
    (hMirror : OuterTiling2NarrowMirrorLenientHolds base pre)
    {a b : Digest8} (R : Tiling2RootSpec base)
    (hRname : R.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hRargs : R.args = [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b])
    (hclaims : batchClaimsFp pre = requestClaimRows base.S base.idOf R.root)
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8 (_root_.Address.blake3Pure cb₀) = b)
    (hClose : ∀ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
      packDigest8 (_root_.Address.blake3Pure kb) = a →
      verifyMultiStarkProofPureF fuel sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1 →
      fuel ≤ 64 ∧
      VerifierEntries.streamsFit
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes cb₀.data.toList)
        (WireBridge.ofBytes pb.data.toList) = true ∧
      WireBridge.claimsAtMostOneOk
        (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val
        (StarkWire.readClaims (WireBridge.ofBytes cb₀.data.toList)).val = 1 ∧
      ∃ k : Key, decodeKey kb = some k ∧ Pinned.keyOk k = true ∧
        FixedTables.programKeyBoundsOk kb = true) :
    (∃ (kb pb : ByteArray),
      packDigest8 (_root_.Address.blake3Pure kb) = a ∧
      Pinned.verifyBatchBytesPinnedWeak kb cb₀ pb = true) ∨
    (∃ cb : ByteArray, cb ≠ cb₀ ∧
      _root_.Address.blake3Pure cb = _root_.Address.blake3Pure cb₀) := by
  rcases knownClaims_of_lenient (hMirror a b R hRname hRargs hclaims) cb₀ hcb₀ hb₀ with
    ⟨kb, pb, fuel, sd, cd, _, hpa, _, _, hPureF⟩ | hCol
  · obtain ⟨hfuel, hfit, hone, k, hk, hkey, hbounds⟩ := hClose kb pb fuel sd cd hpa hPureF
    obtain ⟨hweak, _, _⟩ :=
      verifyMultiStarkProofPureF_to_pinnedWeak hfuel hPureF hfit hone hk hkey hbounds
    exact Or.inl ⟨kb, pb, hpa, hweak⟩
  · exact Or.inr hCol

/-- **Constructive, Bridge-Free Transparent Option C (`SingleCircuit`, UNGUARDED) 4-Hop
`LeanTiling2V1` (`MultiStark.StarkShrinkNarrow.recursionProgram`) → Compiled-IxVM-in-Aggr
`VSet.{u}` 122–123-Bit 3-Stage E2E:**
ZERO `OuterTiling2SingleMirrorBridge` hypothesis! Composes Phase 8A's
`outerVerify_tiling2Single_obs_sound_bits_124` + Phase 8B's
`Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` (`OuterTiling2NarrowMirrorLenientHolds`)
+ `CompiledIxVMAggrE2E` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨vO, hvO, hOuterObs⟩ :=
    outerVerify_tiling2Single_obs_sound_bits_124 hP hpre LO hdecO hsysO hkO hTO hRootO
  have hOuter124 :
      let N := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel sysO TO
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2NarrowMirrorLenientHolds LO.base
                  (compactSingleOf (keyWith keyO default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary keyO sysO TO adv)
                fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 :=
    ⟨vO, hvO, fun A adv Q W hQ hW output =>
      (prob_mono (fun out l hE =>
        ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_narrow_lenient prepO hmO LO
          hsrcO hfindO hresO hretO hsrc)⟩) _ _).trans (hOuterObs A adv Q W hQ hW output)⟩
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vO', hvO', vA, hvA, vV, hvV, hjoint⟩ :=
    compiled_ixvm_outer_transparent_stmt_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
      (OuterTiling2NarrowMirrorLenientHolds LO.base) hOuter124
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hpinF, hclV, hchkV, vO', hvO', vA, hvA, vV, hvV, hjoint⟩

/-- **Constructive, Bridge-Free Transparent Option B (`MixedCompact`, STRICT UNGUARDED
`outerProfileStrict false`) 4-Hop `LeanTiling2V1` (`MultiStark.StarkShrinkNarrow.recursionProgram`)
→ Compiled-IxVM-in-Aggr `VSet.{u}` 122–123-Bit 3-Stage E2E:**
ZERO `OuterTiling2MixedMirrorBridge` hypothesis! Composes Phase 8A's
`outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124` + Phase 8B's
`Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` (`OuterTiling2NarrowMirrorLenientHolds`)
+ `CompiledIxVMAggrE2E` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨vO, hvO, hOuterObs⟩ :=
    outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124 hP hpre LO hdecO hsysO hkO
      hTO hRootO
  have hOuter124 :
      let N := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel sysO TO
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2NarrowMirrorLenientHolds LO.base
                  (compactSingleOf (keyWith keyO default).compactShape (output out.1.2).1
                    (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversary keyO sysO TO adv)
                fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape (output p.2).1
                  (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124 :=
    ⟨vO, hvO, fun A adv Q W hQ hW output =>
      (prob_mono (fun out l hE =>
        ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_narrow_lenient prepO hmO LO
          hsrcO hfindO hresO hretO hsrc)⟩) _ _).trans (hOuterObs A adv Q W hQ hW output)⟩
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vO', hvO', vA, hvA, vV, hvV, hjoint⟩ :=
    compiled_ixvm_outer_transparent_stmt_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
      (OuterTiling2NarrowMirrorLenientHolds LO.base) hOuter124
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hpinF, hclV, hchkV, vO', hvO', vA, hvA, vV, hvV, hjoint⟩

/-- **Constructive, Bridge-Free Pinned-VK Hiding / ZK (`--stark-zk`) Option C (`SingleCircuit`,
UNGUARDED) 4-Hop `LeanTiling2V1` (`MultiStark.StarkShrinkNarrow.recursionProgram`) →
Compiled-IxVM-in-Aggr `VSet.{u}` 122–123-Bit 3-Stage E2E:**
ZERO `OuterTiling2SingleMirrorBridge` hypothesis! Composes Phase 8A's
`outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7` + Phase 8B's
`Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` (`OuterTiling2NarrowMirrorLenientHolds`)
+ `CompiledIxVMAggrE2E` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          (∀ k Q, 0 ≤ κ k Q) →
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
              (∀ l n, Valid l n → IsAggrNode kA kV n →
                ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                  CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                  ∀ {tbl : List ByteArray}
                    (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                    (t : AggregatePure.AggrTreeWitness),
                    t.rootStep = w →
                    AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                    AggregateSpec.AggrTreeCovered tbl t →
                    AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                    AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                    Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                      (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                    _root_.Aggr.AggrDerivation19 sem batchClaim
                      (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
              (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
              (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, hP, hv, vO, hvO, hOuterObs⟩ :=
    outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7 LO hacc hkO hdecO hsysO hTO hRootO
  have hOuterMirror :
      let N := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
      let NT := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2NarrowMirrorLenientHolds LO.base
                  (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk keyO sysO TO adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) :=
    ⟨vO, hvO, fun A adv Q hQ output =>
      (prob_mono (fun out l hE =>
        ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_narrow_lenient prepO hmO LO
          hsrcO hfindO hresO hretO hsrc)⟩) _ _).trans (hOuterObs A adv Q hQ output)⟩
  obtain ⟨hMod, hpinF, hclV, hchkV, vO', hvO', vA, hvA, vV, hvV, hjoint⟩ :=
    compiled_ixvm_outer_zk_stmt_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
      (OuterTiling2NarrowMirrorLenientHolds LO.base) hOuterMirror
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hpinF, hclV, hchkV, vO', hvO', vA, hvA, vV, hvV, hjoint⟩

/-- **Constructive, Bridge-Free Pinned-VK Hiding / ZK (`--stark-zk`) Option B (`MixedCompact`,
STRICT UNGUARDED `outerProfileStrict true`) 4-Hop `LeanTiling2V1`
(`MultiStark.StarkShrinkNarrow.recursionProgram`) → Compiled-IxVM-in-Aggr `VSet.{u}` 122–123-Bit
3-Stage E2E:**
ZERO `OuterTiling2MixedMirrorBridge` hypothesis! Composes Phase 8A's
`outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7` + Phase 8B's
`Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient` (`OuterTiling2NarrowMirrorLenientHolds`)
+ `CompiledIxVMAggrE2E` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvA : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
        (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
        (hvV : ComputesByteVerifier
          (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
        ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
          (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          (∀ k Q, 0 ≤ κ k Q) →
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
              (∀ l n, Valid l n → IsAggrNode kA kV n →
                ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                  CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                  ∀ {tbl : List ByteArray}
                    (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                    (t : AggregatePure.AggrTreeWitness),
                    t.rootStep = w →
                    AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                    AggregateSpec.AggrTreeCovered tbl t →
                    AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                    AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                    Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                      (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                    _root_.Aggr.AggrDerivation19 sem batchClaim
                      (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
              (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
              (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, hP, hv, vO, hvO, hOuterObs⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7 LO hacc hkO hdecO hsysO hTO hRootO
  have hOuterMirror :
      let N := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
      let NT := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
      ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2NarrowMirrorLenientHolds LO.base
                  (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment verifyM (keyedAdversaryZk keyO sysO TO adv)
                fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) :=
    ⟨vO, hvO, fun A adv Q hQ output =>
      (prob_mono (fun out l hE =>
        ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_narrow_lenient prepO hmO LO
          hsrcO hfindO hresO hretO hsrc)⟩) _ _).trans (hOuterObs A adv Q hQ output)⟩
  obtain ⟨hMod, hpinF, hclV, hchkV, vO', hvO', vA, hvA, vV, hvV, hjoint⟩ :=
    compiled_ixvm_outer_zk_stmt_core_withCap hΩ (sem := sem) (batchClaim := batchClaim)
      (OuterTiling2NarrowMirrorLenientHolds LO.base) hOuterMirror
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hpinF, hclV, hchkV, vO', hvO', vA, hvA, vV, hvV, hjoint⟩

end ConstructiveNarrowTiling2E2E

/-! ## Section 6: Mechanical Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.prob_bind_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_bind_comm

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.prob_threeStageJoint_union_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_threeStageJoint_union_le

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.outerVerify_sound_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_sound_bits_124

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.outerMirrorLenient_to_pureF_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerMirrorLenient_to_pureF_or_collision

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.outerMirrorLenient_to_pinnedWeak_of_fuel64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerMirrorLenient_to_pinnedWeak_of_fuel64

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_raw_imported_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_raw_imported_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_vset_e2e_bits_123_strict

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_concrete_kappa_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_vset_concrete_kappa_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_canonical_vset_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_canonical_vset_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_vset_e2e_bits_123_strict

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_concrete_kappa_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_vset_concrete_kappa_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_canonical_vset_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_canonical_vset_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_single_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_guarded_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_mixed_guarded_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.pinnedAcceptedAggrTree_checkEnv_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedAcceptedAggrTree_checkEnv_sound

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiledLeafAccepted_vs_compiledIxVM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledLeafAccepted_vs_compiledIxVM

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiledLeafAccepted_sound_driver_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledLeafAccepted_sound_driver_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiledLeaf_pinnedAggrTree_sharded_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledLeaf_pinnedAggrTree_sharded_model

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap


/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiledLeaf_pinnedAggrTree_sharded_model_topoOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledLeaf_pinnedAggrTree_sharded_model_topoOrdered

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap


/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap


/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.outerZkPinnedVk_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerZkPinnedVk_facts

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.outerTiling2SingleSourceObsHolds_to_narrow_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2SingleSourceObsHolds_to_narrow_lenient

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.outerTiling2MixedSourceObsHolds_to_narrow_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2MixedSourceObsHolds_to_narrow_lenient

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.outerTiling2NarrowMirrorLenient_to_pinnedWeak_of_fuel64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2NarrowMirrorLenient_to_pinnedWeak_of_fuel64

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap

end AxiomFences

end Refine.H3.CompiledIxVMOuterE2E
