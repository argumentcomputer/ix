import Ix.Cert.Aggr.EndToEnd
import Ix.Cert.Aggr.Security128Audit
import Ix.Cert.Aggr.MonolithicRom
import Ix.Cert.MultiStark.VerifierRefinement.Batch
import Ix.Aggr.Protocol

/-! # Compiled-Leaf Aggregation Soundness & 128-Bit Static Cap Audit (`Ix.Cert.Aggr.CompiledLeaf`)

Provides the compiled-leaf aggregation soundness instance and static 128-bit verifying-key
shape/tensor-cap checker for compiled `IxVM` leaves feeding into the 19-shape recursive
aggregator (`MultiStark::ix_aggr`):

1. **Compiled-Leaf Public-Claim & VK-Pinning Interface:**
   - Exact 10-word leaf public-claim encoding `[1, verifyIdx, d0..d7]` (`compiledLeafClaimWords`,
     matching `MultiStark/Modules/Aggregation.lean`) and 18-word recursive child encoding
     `[1, aggrIdx, allowed0..7, out0..7]` (`recursiveAggrClaimWords`);
   - Parametric leaf VK pinning supporting both the 80-byte dynamic allowed-blob mode
     (`CompiledLeafVkMode.dynamicAllowed`) and the compiled fixed-leaf-VK mode
     (`CompiledLeafVkMode.fixedLeafVk`), together with tree-wide leaf VK pinning
     (`CompiledLeafVkPinned`) over all kind-0 leaves in an `AcceptedAggrTree`;
   - Run-scoped compiled-leaf soundness interface (`CompiledLeafAccepted`, `RunHashedCollision`,
     `RunOrViewCollision`, `CompiledLeafSound`) pinning every collision escape to the concrete
     byte blobs actually hashed during accepted leaf runs (no global `Blake3Collision` or free
     `Collision : Prop` parameters).

2. **Compiled-Leaf Conditional-Shard Partition Composition & Set-Theoretic Models:**
   - Closed conditional-shard DAG partition (`CompiledClosedPartition`, tying each shard's `seeds`
     and `asms` to `e.claim` via `ShardClaimSeeds` / `ShardClaimAssumptions` over `IxVM.Refinement.View`)
     and partition coherence interface (`CompiledPartitionCoherence`) discharging into concrete
     `CompiledLeafKernelModel` (`SeedStoredAt` — non-vacuous and false on `Ix.Kernel.Env.empty`),
     `Ix.Kernel.Model W env` existence, semantic consistency (`Ix.Kernel.Consistent env`, no `False`),
     and constant inhabitation in every `Ix.Kernel.SetTheory W`.

3. **Concrete `Aggr.AggrSemantics` Instance & `EndToEnd` / `MonolithicRom` Bridges:**
   - Full `compiledLeafAggrSemantics` instantiating all fields and all 6 semantic laws of
     `_root_.Aggr.AggrSemantics` across all 19 aggregation shapes (`0..18`), `A7` axiom sets,
     Shape 17 `DynamicLinkStatement`, Shape 18 Mode 2 (`@Eq` `Claim.check`) & Mode 3a
     (`LinkedCircuitEntry`), and `kResidualMonoid` range-sum batch balance;
   - Instantiations of `aggregated_root_sound`, `aggregated_root_sound_of_lowered`,
     `aggregated_root_sound_of_certifri`, `aggregated_root_checkEnv_sound`,
     `aggregated_root_linked_checkEnv_sound`, `aggregated_root_catalog_sound`,
     `aggregated_root_dynamicLink_sound`, `compiledLeaf_aggregated_root_sharded_model`, and
     `compiledLeaf_monolithic_sponge_aggrTree_rom_sound` (`c = 3 / 2`, zero `-log₂ M` penalty).

4. **Compiled-Leaf 128-Bit Profile & Static VK Tensor-Cap Discharge:**
   - Static VK upper bounds (`compiledLeafStaticMaxWidth`, `compiledLeafStaticMaxOpenings`,
     `compiledLeafStaticTensorCapOk`) with a proved static-to-dynamic discharge theorem
     (`shardTensorChallengeCapOk_of_staticTensorCap`) and zero-residual batch refinement
     (`verifyBatch_refines_verifyBatchTensor_of_staticTensorCap`,
     `verifyBatchBytes_refines_verifyBatchTensor_of_staticTensorCap`,
     `compiledLeaf_tree_children_refine_verifyBatchTensor`), upgrading every child proof's
     `verifyBatchBytes = true` directly to `CertiFri.Stark.verifyBatchTensor = true` whenever
     the pinned VK passes the static tensor-cap check;
   - Full `CompiledLeaf128CapCheck` (64-byte profile) and `CompiledLeafClassical128CapCheck`
     (32-byte production `BLAKE3-256` profile) combining `SecurityEnvelope128Ok`, `checkSystem`,
     `compiledLeafStaticTensorCapOk`, and `u16` wire headroom (`compiledLeafWireU16Ok`), plus
     constructive positive and negative controls and `#guard_msgs` axiom pins.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

set_option autoImplicit false

universe u

namespace Ix.Cert.Aggr.CompiledLeaf

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open CertiFri CertiFri.P3
open CertiFri.Oracle CertiFri.Oracle.OracleComp
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.Security128
open Ix.Cert.MultiStarkRefinement
open Ix.Cert.Aggr
open Ix.Cert.Aggr.Security128
open Ix.Cert.Aggr.MonolithicRom
open Ix.DynamicLink
open _root_.Aggr

/-! ## 1. Compiled-Leaf Public-Claim Layout, VK Pinning, and Soundness Interface -/

/-- Pack a 32-byte `Address` digest into 8 little-endian 32-bit `Goldilocks` field elements,
matching `Blake3::pack_digest` and `Ix.Cert.MultiStarkRefinement.packDigest8`. -/
def packDigest8F (a : Address) : Array F :=
  (Array.range 8).map fun i =>
    let b (k : Nat) : Nat := (a.hash.data.getD k 0).toNat
    Goldilocks.ofUInt64 (UInt64.ofNat
      (b (4 * i) + 256 * b (4 * i + 1) + 65536 * b (4 * i + 2) + 16777216 * b (4 * i + 3)))

/-- Exact 10-word public claim exposed by a compiled leaf proof (`kind = 0`):
`[1, verifyIdx, d0, d1, d2, d3, d4, d5, d6, d7]` (channel `1`, entrypoint index `verifyIdx`,
8 packed-4-LE-byte digest words of the claim bytes). Matches `Aggregation::aggr_child_check_env_digest`. -/
def compiledLeafClaimWords (verifyIdx : Nat) (claimDigest : Address) : Array F :=
  #[Goldilocks.one, Goldilocks.ofUInt64 (UInt64.ofNat verifyIdx)] ++ packDigest8F claimDigest

/-- Exact 18-word public claim exposed by a recursive `ix_aggr` child proof (`kind = 1`):
`[1, aggrIdx, allowed0..7, out0..7]`. Matches `Aggregation::aggr_child_check_env_digest`. -/
def recursiveAggrClaimWords (aggrIdx : Nat) (allowedDigest outClaimDigest : Address) : Array F :=
  #[Goldilocks.one, Goldilocks.ofUInt64 (UInt64.ofNat aggrIdx)] ++
    packDigest8F allowedDigest ++ packDigest8F outClaimDigest

theorem packDigest8F_size (a : Address) : (packDigest8F a).size = 8 := by
  simp [packDigest8F]

theorem compiledLeafClaimWords_size (verifyIdx : Nat) (claimDigest : Address) :
    (compiledLeafClaimWords verifyIdx claimDigest).size = 10 := by
  simp [compiledLeafClaimWords, packDigest8F_size]

theorem compiledLeafClaimWords_channel (verifyIdx : Nat) (claimDigest : Address) :
    (compiledLeafClaimWords verifyIdx claimDigest)[0]? = some Goldilocks.one := by
  unfold compiledLeafClaimWords
  rw [Array.getElem?_append_left (by simp)]
  rfl

theorem compiledLeafClaimWords_entryIdx (verifyIdx : Nat) (claimDigest : Address) :
    (compiledLeafClaimWords verifyIdx claimDigest)[1]? =
      some (Goldilocks.ofUInt64 (UInt64.ofNat verifyIdx)) := by
  unfold compiledLeafClaimWords
  rw [Array.getElem?_append_left (by simp)]
  rfl

theorem recursiveAggrClaimWords_size (aggrIdx : Nat) (allowedDigest outClaimDigest : Address) :
    (recursiveAggrClaimWords aggrIdx allowedDigest outClaimDigest).size = 18 := by
  simp [recursiveAggrClaimWords, packDigest8F_size]

/-- How the aggregator commits to the compiled leaf verifying key:
- `dynamicAllowed`: standard 80-byte allowed-identity blob committing to both the compiled leaf VK
  digest (`verifyIdx`) and the recursive aggregator VK digest (`aggrIdx`);
- `fixedLeafVk`: leaf VK compiled directly into the aggregator circuit (no dynamic leaf VK
  deserialization, same 10-word public-claim interface). -/
inductive CompiledLeafVkMode where
  | dynamicAllowed (aggrVkDigest : Address) (aggrIdx : Nat)
  | fixedLeafVk
  deriving DecidableEq, Repr

/-- Configuration identifying a compiled `IxVM` leaf system accepted by `MultiStark::ix_aggr`. -/
structure CompiledLeafConfig where
  /-- Canonical `Address.blake3Pure` digest of the compiled leaf `StarkSystem` wire bytes. -/
  vkDigest : Address
  /-- Entrypoint index of the compiled `verify_claim` circuit in the leaf system. -/
  verifyIdx : Nat
  /-- Dynamic allowed-blob or fixed-leaf-VK pinning mode. -/
  vkMode : CompiledLeafVkMode
  deriving DecidableEq, Repr

/-- The 80-byte allowed identity blob when operating in dynamic-VK mode (`none` for fixed-leaf-VK). -/
def CompiledLeafConfig.allowedBlobBytes? (cfg : CompiledLeafConfig) : Option ByteArray :=
  match cfg.vkMode with
  | .dynamicAllowed aggrVkDigest aggrIdx =>
    some (_root_.Aggr.allowedOfDigests cfg.vkDigest.hash cfg.verifyIdx aggrVkDigest.hash aggrIdx)
  | .fixedLeafVk => none

/-- A `vkBytes` blob matches `cfg` iff its canonical BLAKE3 digest equals `cfg.vkDigest`. -/
def CompiledLeafConfig.matchesChildVk (cfg : CompiledLeafConfig) (vkBytes : ByteArray) : Prop :=
  Address.blake3Pure vkBytes = cfg.vkDigest

/-- A `claimsBytes` blob matches `cfg` on `claimDigest` iff it decodes to the singleton 10-word
public claim `#[compiledLeafClaimWords cfg.verifyIdx claimDigest]`. -/
def CompiledLeafConfig.matchesChildClaim (cfg : CompiledLeafConfig) (claimDigest : Address)
    (claimsBytes : ByteArray) : Prop :=
  decodeClaims claimsBytes = .ok #[compiledLeafClaimWords cfg.verifyIdx claimDigest]

/-- A `VerifiedChildProof` is a compiled-leaf proof matching `cfg` on `claimDigest`. -/
def CompiledLeafConfig.leafProofMatches (cfg : CompiledLeafConfig) (vp : VerifiedChildProof)
    (claimDigest : Address) : Prop :=
  cfg.matchesChildVk vp.vkBytes ∧ cfg.matchesChildClaim claimDigest vp.claimsBytes

/-- Collect every kind-0 (compiled IxVM leaf) `VerifiedChildProof` occurring in an
`AcceptedAggrTree` (all base leaves `.leaf`, `.bindingLeaf`, `.evalDischargerLeaf`, every
kind-0 child of `.wrap`/`.pairFlat`/`.pairStructural`/`.dischargeBinding`, and every Shape 10
`.rangeLeaf` shard proof). -/
def leafChildProofs
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry} :
    AcceptedAggrTree sem batchClaim stmt → List VerifiedChildProof
  | .leaf vp _ => [vp]
  | .bindingLeaf vp _ => [vp]
  | .evalDischargerLeaf vp _ => [vp]
  | .wrap isAggr vp t => (if isAggr then [] else [vp]) ++ leafChildProofs t
  | .pairFlat lAggr rAggr _ vpL vpR tL tR _ _ =>
      (if lAggr then [] else [vpL]) ++ (if rAggr then [] else [vpR]) ++
        leafChildProofs tL ++ leafChildProofs tR
  | .pairStructural lAggr rAggr _ vpL vpR tL tR _ _ =>
      (if lAggr then [] else [vpL]) ++ (if rAggr then [] else [vpR]) ++
        leafChildProofs tL ++ leafChildProofs tR
  | .rangeLeaf shardProofs _ _ => shardProofs
  | .rangeJoin _ _ tL tR => leafChildProofs tL ++ leafChildProofs tR
  | .rangeRoot _ _ t _ _ => leafChildProofs t
  | .dischargeBinding isAggr vpC _ tC tB =>
      (if isAggr then [] else [vpC]) ++ leafChildProofs tC ++ leafChildProofs tB
  | .crossBinding _ _ tL tR _ _ _ _ _ _ => leafChildProofs tL ++ leafChildProofs tR
  | .catalogJoin _ _ tL tR _ _ _ => leafChildProofs tL ++ leafChildProofs tR
  | .dynamicLink _ _ _ _ _ _ _ _ => []
  | .dischargeEvalStep _ _ _ tC tD _ _ => leafChildProofs tC ++ leafChildProofs tD
  | .dischargeEvalAll _ _ _ tC tD _ _ => leafChildProofs tC ++ leafChildProofs tD
  | .dischargeEvalLinkedFinal _ _ _ tC tD _ _ => leafChildProofs tC ++ leafChildProofs tD
  | .dischargeEvalViaDynamicLink _ _ _ tC tDL _ _ _ => leafChildProofs tC ++ leafChildProofs tDL

/-- Every kind-0 leaf child proof collected by `leafChildProofs` is contained in `t.childProofs`. -/
theorem leafChildProofs_subset_childProofs
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTree sem batchClaim stmt) :
    ∀ {vp}, vp ∈ leafChildProofs t → vp ∈ t.childProofs := by
  induction t with
  | leaf vp _ => intro _ h; exact h
  | bindingLeaf vp _ => intro _ h; exact h
  | evalDischargerLeaf vp _ => intro _ h; exact h
  | wrap isAggr vp t ih =>
    intro x hx
    simp only [leafChildProofs, AcceptedAggrTree.childProofs, List.mem_append, List.mem_cons] at hx ⊢
    cases isAggr
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hx
      rcases hx with rfl | ht
      · exact Or.inl rfl
      · exact Or.inr (ih ht)
    · simp only [↓reduceIte, List.not_mem_nil, false_or] at hx
      exact Or.inr (ih hx)
  | pairFlat lAggr rAggr _ vpL vpR tL tR _ _ ihL ihR =>
    intro x hx
    simp only [leafChildProofs, AcceptedAggrTree.childProofs, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with ((hL | hR) | htL) | htR
    · cases lAggr <;> simp at hL
      simp [hL]
    · cases rAggr <;> simp at hR
      simp [hR]
    · simp [ihL htL]
    · simp [ihR htR]
  | pairStructural lAggr rAggr _ vpL vpR tL tR _ _ ihL ihR =>
    intro x hx
    simp only [leafChildProofs, AcceptedAggrTree.childProofs, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with ((hL | hR) | htL) | htR
    · cases lAggr <;> simp at hL
      simp [hL]
    · cases rAggr <;> simp at hR
      simp [hR]
    · simp [ihL htL]
    · simp [ihR htR]
  | rangeLeaf shardProofs _ _ => intro _ h; exact h
  | rangeJoin _ _ tL tR ihL ihR =>
    intro x hx
    simp only [leafChildProofs, AcceptedAggrTree.childProofs, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hL | hR
    · simp [ihL hL]
    · simp [ihR hR]
  | rangeRoot _ _ t _ _ ih =>
    intro x hx
    exact List.mem_cons_of_mem _ (ih hx)
  | dischargeBinding isAggr vpC _ tC tB ihC ihB =>
    intro x hx
    simp only [leafChildProofs, AcceptedAggrTree.childProofs, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with (hC | htC) | htB
    · cases isAggr <;> simp at hC
      simp [hC]
    · simp [ihC htC]
    · simp [ihB htB]
  | crossBinding _ _ tL tR _ _ _ _ _ _ ihL ihR =>
    intro x hx
    simp only [leafChildProofs, AcceptedAggrTree.childProofs, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hL | hR
    · simp [ihL hL]
    · simp [ihR hR]
  | catalogJoin _ _ tL tR _ _ _ ihL ihR =>
    intro x hx
    simp only [leafChildProofs, AcceptedAggrTree.childProofs, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hL | hR
    · simp [ihL hL]
    · simp [ihR hR]
  | dynamicLink _ _ _ _ _ _ _ _ =>
    intro _ hx; nomatch hx
  | dischargeEvalStep _ _ _ tC tD _ _ ihC ihD =>
    intro x hx
    simp only [leafChildProofs, AcceptedAggrTree.childProofs, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hC | hD
    · simp [ihC hC]
    · simp [ihD hD]
  | dischargeEvalAll _ _ _ tC tD _ _ ihC ihD =>
    intro x hx
    simp only [leafChildProofs, AcceptedAggrTree.childProofs, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hC | hD
    · simp [ihC hC]
    · simp [ihD hD]
  | dischargeEvalLinkedFinal _ _ _ tC tD _ _ ihC ihD =>
    intro x hx
    simp only [leafChildProofs, AcceptedAggrTree.childProofs, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hC | hD
    · simp [ihC hC]
    · simp [ihD hD]
  | dischargeEvalViaDynamicLink _ _ _ tC tDL _ _ _ ihC ihDL =>
    intro x hx
    simp only [leafChildProofs, AcceptedAggrTree.childProofs, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hC | hDL
    · simp [ihC hC]
    · simp [ihDL hDL]

/-- Every kind-0 leaf child proof in `t` is pinned to the compiled leaf VK digest `cfg.vkDigest`
(covering both dynamic allowed-blob pinning and compiled fixed-leaf-VK pinning). -/
def CompiledLeafVkPinned (cfg : CompiledLeafConfig)
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTree sem batchClaim stmt) : Prop :=
  ∀ vp ∈ leafChildProofs t, cfg.matchesChildVk vp.vkBytes

/-- Out-of-circuit Multi-STARK batch acceptance of a compiled leaf proof matching `cfg` on
public claim digest `claimDigest`. Completely independent of hand-written `IxVM.F` call traces. -/
def CompiledLeafAccepted (cfg : CompiledLeafConfig) (claimDigest : Address) : Prop :=
  ∃ (vkBytes claimsBytes proofBytes : ByteArray),
    cfg.matchesChildVk vkBytes ∧
    cfg.matchesChildClaim claimDigest claimsBytes ∧
    verifyBatchBytes vkBytes claimsBytes proofBytes = true

/-- Any pinned kind-0 leaf child proof in a collision-free `AcceptedAggrTree` yields
`CompiledLeafAccepted cfg claimDigest`. -/
theorem compiledLeafAccepted_of_tree_leaf
    {cfg : CompiledLeafConfig}
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTree sem batchClaim stmt)
    (hPin : CompiledLeafVkPinned cfg t)
    (hNoCol : ¬ t.HasTreeCollision)
    {vp : VerifiedChildProof} {claimDigest : Address}
    (hMem : vp ∈ leafChildProofs t)
    (hClaim : cfg.matchesChildClaim claimDigest vp.claimsBytes) :
    CompiledLeafAccepted cfg claimDigest := by
  obtain ⟨_, hChildOk⟩ := acceptedAggrTree_refines_derivation19 t
  rcases hChildOk with hCol | hAll
  · exact False.elim (hNoCol hCol)
  · obtain ⟨proofBytes, hv⟩ := hAll vp (leafChildProofs_subset_childProofs t hMem)
    exact ⟨vp.vkBytes, vp.claimsBytes, proofBytes, hPin vp hMem, hClaim, hv⟩

/-- **Run-scoped BLAKE3 collision (`RunHashedCollision`):**
A concrete `Address.blake3Pure` collision witnessed specifically by a byte string `a ∈ hashedBlobs`
that the compiled leaf run(s) actually hashed against either another hashed byte string or a
reference byte string in `refs`. Unlike a global existential over all `ByteArray`, this predicate
is non-vacuous (`¬ RunHashedCollision [] refs`). -/
def RunHashedCollision (hashedBlobs refs : List ByteArray) : Prop :=
  ∃ a ∈ hashedBlobs, ∃ b ∈ hashedBlobs ++ refs,
    a ≠ b ∧ Address.blake3Pure a = Address.blake3Pure b

/-- `RunHashedCollision` is monotone in both the hashed-blob and reference lists. -/
theorem RunHashedCollision.mono {h₁ h₂ r₁ r₂ : List ByteArray}
    (hh : ∀ x ∈ h₁, x ∈ h₂) (hr : ∀ y ∈ r₁, y ∈ r₂)
    (h : RunHashedCollision h₁ r₁) : RunHashedCollision h₂ r₂ := by
  obtain ⟨a, ha, b, hb, hne, heq⟩ := h
  refine ⟨a, hh a ha, b, ?_, hne, heq⟩
  rcases List.mem_append.mp hb with hb1 | hb2
  · exact List.mem_append_left r₂ (hh b hb1)
  · exact List.mem_append_right h₂ (hr b hb2)

/-- **Run- or view-scoped BLAKE3 collision (`RunOrViewCollision`):**
Either a `RunHashedCollision` among `hashedBlobs` and `refs`, or a concrete byte string
`a ∈ hashedBlobs` hashed during the compiled run(s) colliding with a preimage `held` held by the
shared view `V`. Strictly non-vacuous (`¬ RunOrViewCollision V [] refs`). -/
def RunOrViewCollision (V : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray) : Prop :=
  RunHashedCollision hashedBlobs refs ∨
  ∃ a ∈ hashedBlobs, ∃ (x : Address) (held : ByteArray),
    V.Preimage x held ∧ a ≠ held ∧ Address.blake3Pure a = x

/-- Every `RunHashedCollision` is a `RunOrViewCollision` for any view `V`. -/
theorem RunOrViewCollision.of_runHashed {V : IxVM.Refinement.View}
    {hashedBlobs refs : List ByteArray}
    (h : RunHashedCollision hashedBlobs refs) :
    RunOrViewCollision V hashedBlobs refs :=
  Or.inl h

/-- `RunOrViewCollision` is monotone in both the hashed-blob and reference lists. -/
theorem RunOrViewCollision.mono {V : IxVM.Refinement.View} {h₁ h₂ r₁ r₂ : List ByteArray}
    (hh : ∀ x ∈ h₁, x ∈ h₂) (hr : ∀ y ∈ r₁, y ∈ r₂)
    (h : RunOrViewCollision V h₁ r₁) : RunOrViewCollision V h₂ r₂ := by
  rcases h with hrun | ⟨a, ha, x, held, hpre, hne, heq⟩
  · exact Or.inl (hrun.mono hh hr)
  · exact Or.inr ⟨a, hh a ha, x, held, hpre, hne, heq⟩

/-- **Backend-Agnostic Compiled-Leaf Soundness Interface (`CompiledLeafSound`):**
Abstracts the soundness theorem of any compiled `IxVM` leaf system identified by `cfg`:
whenever a proof matching `cfg` on `claimDigest = Address.blake3Pure claimBytes` is accepted
by `verifyBatchBytes` and `claimBytes` decodes to `c : Ix.Claim`, there exists a concrete list
`hashedBlobs` of byte strings hashed during an accepted run (`RunOk claimDigest hashedBlobs`)
such that EITHER a run-scoped collision occurred between `hashedBlobs` and `[claimBytes]`
(`RunHashedCollision hashedBlobs [claimBytes]`) OR the semantic leaf verdict
`Verdict claimDigest claimBytes c hashedBlobs` holds.

Note: there is NO unconstrained `Collision : Prop` parameter; any collision escape MUST be
witnessed by a byte string actually present in `hashedBlobs`. -/
structure CompiledLeafSound (cfg : CompiledLeafConfig)
    (RunOk : Address → List ByteArray → Prop)
    (Verdict : Address → ByteArray → Ix.Claim → List ByteArray → Prop) : Prop where
  sound : ∀ (claimDigest : Address) (claimBytes : ByteArray) (c : Ix.Claim),
    CompiledLeafAccepted cfg claimDigest →
    Address.blake3Pure claimBytes = claimDigest →
    Ix.Claim.de claimBytes = .ok c →
    ∃ hashedBlobs : List ByteArray,
      RunOk claimDigest hashedBlobs ∧
      (RunHashedCollision hashedBlobs [claimBytes] ∨
        Verdict claimDigest claimBytes c hashedBlobs)

/-! ## 2. Compiled-Leaf Conditional-Shard Partition & Set-Theoretic Model Conclusion -/

/-- One compiled-leaf conditional shard entry in a closed DAG partition. -/
structure CompiledShardEntry where
  claimBytes : ByteArray
  claim : Ix.Claim
  seeds : List Address
  asms : List Address

/-- Canonical BLAKE3 claim digest of a compiled shard entry. -/
def CompiledShardEntry.claimDigest (e : CompiledShardEntry) : Address :=
  Address.blake3Pure e.claimBytes

/-- Union of all claimed subject seeds across a compiled shard partition. -/
def CompiledShardEntry.allSeeds (entries : List CompiledShardEntry) : List Address :=
  entries.flatMap (·.seeds)

/-- Union of all assumed leaves across a compiled shard partition. -/
def CompiledShardEntry.allAsms (entries : List CompiledShardEntry) : List Address :=
  entries.flatMap (·.asms)

/-- All serialized shard claim bytes across a compiled shard partition. -/
def CompiledShardEntry.allBytes (entries : List CompiledShardEntry) : List ByteArray :=
  entries.map (·.claimBytes)

/-- **Closed Conditional-Shard DAG Partition for Compiled Leaves (`CompiledClosedPartition`):**
Compiled-leaf analogue of `Ix.Cert.Aggr.ClosedShardPartition`:
1. An accepted compiled-leaf `binding` claim establishing `bindingSpec` / `b`;
2. Every shard entry decodes to an in-scope conditional typing claim (`check` or `checkEnv`,
   no user axioms, no literal class, uniform validation mode `assumed`) under binding `b`,
   has `e.seeds` and `e.asms` tied to `e.claim` and the shared view `V` via `ShardClaimSeeds`
   and `ShardClaimAssumptions` (matching `Ix.Cert.Aggr.ShardEntryValid`), and is accepted by
   the compiled leaf verifier (`CompiledLeafAccepted cfg e.claimDigest`);
3. **Topological DAG discharge closure:** every assumed leaf `x ∈ entries[k].asms` is claimed
   as a seed of some strictly earlier shard `j < k`. -/
structure CompiledClosedPartition (cfg : CompiledLeafConfig) (b : Address) (assumed : Bool)
    (V : IxVM.Refinement.View) (entries : List CompiledShardEntry) : Prop where
  binding_exists : ∃ (bindingBytes : ByteArray) (bindingSpec : Address),
    Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b) ∧
    CompiledLeafAccepted cfg (Address.blake3Pure bindingBytes)
  entries_valid : ∀ e ∈ entries,
    Ix.Claim.de e.claimBytes = .ok e.claim ∧
    InScopeConditionalTyping assumed e.claim ∧
    (∃ ctx, e.claim.context? = some ctx ∧ ctx.binding = b) ∧
    ShardClaimSeeds e.claim V e.seeds ∧
    ShardClaimAssumptions e.claim V e.asms ∧
    CompiledLeafAccepted cfg e.claimDigest
  dag_closed : ∀ (k : Nat) (hk : k < entries.length),
    ∀ x ∈ entries[k].asms, ∃ (j : Nat) (hj : j < entries.length), j < k ∧ x ∈ entries[j].seeds

/-- **Concrete Non-Vacuous Seed Coverage Predicate (`SeedStoredAt`):**
Under role table `t`, seed address `s` is stored in kernel environment `env` (relative to the
blobs `hashedBlobs` hashed across the compiled leaf runs) iff EITHER:
1. `env` directly stores a constant at `IxVM.Consistency.keyOf t s` (`env.find? ... = some ci`), OR
2. `hashedBlobs` contains raw bytes `raw` with `Address.blake3Pure raw = s` decoding canonically
   (`Ixon.deConstantExact raw = .ok c`) to a non-empty mutual block (`c.info = .muts ms`,
   `0 < ms.size`) such that EVERY member projection address (`memberAddr s i m`) and EVERY
   inductive constructor projection address (`ctorAddr s i j`) is stored in `env` under `keyOf t`.

Unlike a caller-chosen predicate `CoversSeed`, `SeedStoredAt` is strictly FALSE on
`Ix.Kernel.Env.empty` (`negControl_seedStoredAt_empty_false`). -/
def SeedStoredAt (t : Ix.Kernel.RoleTable) (hashedBlobs : List ByteArray)
    (env : Ix.Kernel.Env .anon) (s : Address) : Prop :=
  (∃ ci, env.find? (IxVM.Consistency.keyOf t s) = some ci) ∨
  ∃ (raw : ByteArray) (c : Ixon.Constant) (ms : Array Ixon.MutConst),
    raw ∈ hashedBlobs ∧
    Address.blake3Pure raw = s ∧
    Ixon.deConstantExact raw = .ok c ∧
    c.info = .muts ms ∧
    0 < ms.size ∧
    ∀ (i : Nat) (m : Ixon.MutConst), ms[i]? = some m →
      (∃ ci, env.find? (IxVM.Consistency.keyOf t (IxVM.Consistency.memberAddr s i m)) = some ci) ∧
      (∀ ind, m = .indc ind → ∀ j < ind.ctors.size,
        ∃ ci, env.find? (IxVM.Consistency.keyOf t (IxVM.Consistency.ctorAddr s i j)) = some ci)

/-- `SeedStoredAt` is monotone under blob-list widening. -/
theorem SeedStoredAt.mono_blobs {t : Ix.Kernel.RoleTable} {blobs₁ blobs₂ : List ByteArray}
    {env : Ix.Kernel.Env .anon} {s : Address}
    (hsub : ∀ x ∈ blobs₁, x ∈ blobs₂)
    (h : SeedStoredAt t blobs₁ env s) :
    SeedStoredAt t blobs₂ env s := by
  rcases h with h1 | ⟨raw, c, ms, hmem, hhash, hde, hinfo, hpos, hall⟩
  · exact Or.inl h1
  · exact Or.inr ⟨raw, c, ms, hsub raw hmem, hhash, hde, hinfo, hpos, hall⟩

/-- `SeedStoredAt` is monotone under any lookup-preserving environment extension
(in particular both `Ix.Kernel.EnvExt` and `Ix.Kernel.EnvExtThmBlind`). -/
theorem SeedStoredAt.mono_env {t : Ix.Kernel.RoleTable} {hashedBlobs : List ByteArray}
    {env env' : Ix.Kernel.Env .anon} {s : Address}
    (hmono : ∀ key ci, env.find? key = some ci → ∃ ci', env'.find? key = some ci')
    (h : SeedStoredAt t hashedBlobs env s) :
    SeedStoredAt t hashedBlobs env' s := by
  rcases h with ⟨ci, hf⟩ | ⟨raw, c, ms, hmem, hhash, hde, hinfo, hpos, hall⟩
  · exact Or.inl (hmono _ _ hf)
  · refine Or.inr ⟨raw, c, ms, hmem, hhash, hde, hinfo, hpos, fun i m hm => ?_⟩
    obtain ⟨⟨ci, hf⟩, hctors⟩ := hall i m hm
    exact ⟨hmono _ _ hf, fun ind hind j hj =>
      let ⟨ciC, hfC⟩ := hctors ind hind j hj
      hmono _ _ hfC⟩

/-- **Compiled-Leaf Set-Theoretic Model Conclusion (`CompiledLeafKernelModel`):**
States that the hashed blobs contain valid role-table bytes `tblBytes` at `b` admitting as a
well-formed, fully-bound `Ix.Kernel.RoleTable` `t`, and there exists a kernel environment
`env : Ix.Kernel.Env .anon` storing every seed in `seeds` via concrete `SeedStoredAt t hashedBlobs env`
such that `env` admits a genuine `Ix.Kernel.Model W env` in EVERY `Ix.Kernel.SetTheory W`
(universe `u`), is semantically consistent (`Ix.Kernel.Consistent env`, so no constant in
`env.consts` has type `False`), and every stored constant's type is inhabited in every model! -/
def CompiledLeafKernelModel (b : Address) (hashedBlobs : List ByteArray)
    (seeds : List Address) : Prop :=
  ∃ (tblBytes : ByteArray) (t : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
    tblBytes ∈ hashedBlobs ∧
    Address.blake3Pure tblBytes = b ∧
    Ix.Kernel.RoleTable.ofBytes tblBytes = some t ∧
    t.check = .ok () ∧
    IxVM.Consistency.AllBound t ∧
    (∀ s ∈ seeds, SeedStoredAt t hashedBlobs env s) ∧
    (∀ (W : Type u) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W env))

/-- Every `CompiledLeafKernelModel` yields a concrete `Ix.Kernel.Model W env` and
`Ix.Kernel.Consistent env` (no constant in `env.consts` has type `False`) in any `SetTheory W`. -/
theorem compiledLeafKernelModel_consistent (W : Type u) [Ix.Kernel.SetTheory W]
    {b : Address} {hashedBlobs : List ByteArray} {seeds : List Address}
    (h : CompiledLeafKernelModel.{u} b hashedBlobs seeds) :
    ∃ (tblBytes : ByteArray) (t : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
      tblBytes ∈ hashedBlobs ∧
      Address.blake3Pure tblBytes = b ∧
      Ix.Kernel.RoleTable.ofBytes tblBytes = some t ∧
      t.check = .ok () ∧
      IxVM.Consistency.AllBound t ∧
      (∀ s ∈ seeds, SeedStoredAt t hashedBlobs env s) ∧
      Nonempty (Ix.Kernel.Model W env) ∧
      Ix.Kernel.Consistent env := by
  obtain ⟨tblBytes, t, env, hmem, hhash, hof, hchk, hall, hcov, hmod⟩ := h
  exact ⟨tblBytes, t, env, hmem, hhash, hof, hchk, hall, hcov,
    hmod W, Ix.Kernel.consistent_of_model W (hmod W)⟩

/-- Every constant stored in the environment of a `CompiledLeafKernelModel` has an inhabited type
at every level and variable assignment in every `Ix.Kernel.Model W env`. -/
theorem compiledLeafKernelModel_consts_inhabited (W : Type u) [Ix.Kernel.SetTheory W]
    {b : Address} {hashedBlobs : List ByteArray} {seeds : List Address}
    (h : CompiledLeafKernelModel.{u} b hashedBlobs seeds) :
    ∃ (tblBytes : ByteArray) (t : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon)
      (M : Ix.Kernel.Model W env),
      tblBytes ∈ hashedBlobs ∧
      Address.blake3Pure tblBytes = b ∧
      Ix.Kernel.RoleTable.ofBytes tblBytes = some t ∧
      t.check = .ok () ∧
      IxVM.Consistency.AllBound t ∧
      (∀ s ∈ seeds, SeedStoredAt t hashedBlobs env s) ∧
      ∀ ci ∈ env.consts, ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → W),
        ∃ T, Ix.Kernel.Denotes M.cval env φ ρ ci.toConstantVal.type T ∧
          Ix.Kernel.SetTheory.Mem (M.cval ci.name φ) T := by
  obtain ⟨tblBytes, t, env, hmem, hhash, hof, hchk, hall, hcov, hmod⟩ := h
  obtain ⟨M⟩ := hmod W
  exact ⟨tblBytes, t, env, M, hmem, hhash, hof, hchk, hall, hcov,
    fun ci hci φ ρ => M.mem ci hci φ ρ⟩

/-- **Compiled-Leaf Partition Coherence Interface (`CompiledPartitionCoherence`):**
Glues per-shard compiled-leaf verdicts (with their run-scoped hashed blob lists `bindBlobs` and
`entryBlobs`) across a closed conditional-shard DAG partition (plus the verified `binding` verdict
at `b`) into a single unified concrete `CompiledLeafKernelModel.{u}` over the union of all shards'
claimed seeds — or a run/view-scoped collision `RunOrViewCollision V` witnessed specifically by
the hashed blobs `bindBlobs ++ entryBlobs.flatten`. -/
structure CompiledPartitionCoherence
    (Verdict : Address → ByteArray → Ix.Claim → List ByteArray → Prop)
    (b : Address) (assumed : Bool) (V : IxVM.Refinement.View)
    (entries : List CompiledShardEntry) : Prop where
  glue :
    ∀ (bindingBytes : ByteArray) (bindingSpec : Address) (bindBlobs : List ByteArray)
      (entryBlobs : List (List ByteArray)),
      Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b) →
      Verdict (Address.blake3Pure bindingBytes) bindingBytes (.binding bindingSpec b) bindBlobs →
      List.Forall₂
        (fun e blobs =>
          Ix.Claim.de e.claimBytes = .ok e.claim ∧
          InScopeConditionalTyping assumed e.claim ∧
          (∃ ctx, e.claim.context? = some ctx ∧ ctx.binding = b) ∧
          ShardClaimSeeds e.claim V e.seeds ∧
          ShardClaimAssumptions e.claim V e.asms ∧
          Verdict e.claimDigest e.claimBytes e.claim blobs)
        entries entryBlobs →
      (∀ (k : Nat) (hk : k < entries.length),
        ∀ x ∈ entries[k].asms, ∃ (j : Nat) (hj : j < entries.length), j < k ∧ x ∈ entries[j].seeds) →
      RunOrViewCollision V (bindBlobs ++ entryBlobs.flatten)
          (bindingBytes :: CompiledShardEntry.allBytes entries) ∨
        CompiledLeafKernelModel.{u} b (bindBlobs ++ entryBlobs.flatten)
          (CompiledShardEntry.allSeeds entries)

/-- **Constructive Step-by-Step Partition Gluing Witness (`CompiledPartitionStepGlue`, `A5`):**
Decomposes `CompiledPartitionCoherence` into an inductive binding step plus per-shard gluing steps
over a universe-free kernel invariant `Inv : Ix.Kernel.RoleTable → Ix.Kernel.Env .anon → Prop`:
1. `inv_model`: any environment satisfying `Inv t env` admits `Ix.Kernel.Model W env` in EVERY
   `SetTheory W` (universe `u`);
2. `bindingStep`: turns an accepted `binding` verdict into either a `RunOrViewCollision` or an
   admitted, fully-bound `RoleTable` `t` (from `tblBytes ∈ bindBlobs`) and base environment `env₀`
   satisfying `Inv t env₀`;
3. `shardStep`: at topological index `k < entries.length`, given the ACTUAL accumulated environment
   `env_k` satisfying `Inv t env_k` and covering every earlier shard `j < k`'s seeds (and therefore
   every assumption `x ∈ entries[k].asms` via DAG closure), glues shard `k` into either a
   `RunOrViewCollision` or a lookup-preserving extension `env_next` satisfying `Inv t env_next`
   and storing every seed `s ∈ entries[k].seeds` via `SeedStoredAt`! -/
structure CompiledPartitionStepGlue
    (Verdict : Address → ByteArray → Ix.Claim → List ByteArray → Prop)
    (b : Address) (assumed : Bool) (V : IxVM.Refinement.View)
    (entries : List CompiledShardEntry)
    (Inv : Ix.Kernel.RoleTable → Ix.Kernel.Env .anon → Prop) : Prop where
  inv_model : ∀ t env, Inv t env →
    ∀ (W : Type u) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W env)
  bindingStep :
    ∀ (bindingBytes : ByteArray) (bindingSpec : Address) (bindBlobs : List ByteArray)
      (entryBlobs : List (List ByteArray)),
      Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b) →
      Verdict (Address.blake3Pure bindingBytes) bindingBytes (.binding bindingSpec b) bindBlobs →
      RunOrViewCollision V (bindBlobs ++ entryBlobs.flatten)
          (bindingBytes :: CompiledShardEntry.allBytes entries) ∨
        ∃ (tblBytes : ByteArray) (t : Ix.Kernel.RoleTable) (env₀ : Ix.Kernel.Env .anon),
          tblBytes ∈ bindBlobs ∧
          Address.blake3Pure tblBytes = b ∧
          Ix.Kernel.RoleTable.ofBytes tblBytes = some t ∧
          t.check = .ok () ∧
          IxVM.Consistency.AllBound t ∧
          Inv t env₀
  shardStep :
    ∀ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
      (entryBlobs : List (List ByteArray))
      (tblBytes : ByteArray) (t : Ix.Kernel.RoleTable),
      tblBytes ∈ bindBlobs →
      Address.blake3Pure tblBytes = b →
      Ix.Kernel.RoleTable.ofBytes tblBytes = some t →
      t.check = .ok () →
      IxVM.Consistency.AllBound t →
      List.Forall₂
        (fun e blobs =>
          Ix.Claim.de e.claimBytes = .ok e.claim ∧
          InScopeConditionalTyping assumed e.claim ∧
          (∃ ctx, e.claim.context? = some ctx ∧ ctx.binding = b) ∧
          ShardClaimSeeds e.claim V e.seeds ∧
          ShardClaimAssumptions e.claim V e.asms ∧
          Verdict e.claimDigest e.claimBytes e.claim blobs)
        entries entryBlobs →
      ∀ (k : Nat) (hk : k < entries.length) (env_k : Ix.Kernel.Env .anon),
        Inv t env_k →
        (∀ (j : Nat) (hj : j < entries.length), j < k →
          ∀ s ∈ entries[j].seeds,
            SeedStoredAt t (bindBlobs ++ entryBlobs.flatten) env_k s) →
        (∀ x ∈ entries[k].asms,
          SeedStoredAt t (bindBlobs ++ entryBlobs.flatten) env_k x) →
        RunOrViewCollision V (bindBlobs ++ entryBlobs.flatten)
            (bindingBytes :: CompiledShardEntry.allBytes entries) ∨
          ∃ (env_next : Ix.Kernel.Env .anon),
            Inv t env_next ∧
            (∀ key ci, env_k.find? key = some ci → ∃ ci', env_next.find? key = some ci') ∧
            (∀ s ∈ entries[k].seeds,
              SeedStoredAt t (bindBlobs ++ entryBlobs.flatten) env_next s)

/-- **Constructive Builder (`CompiledPartitionCoherence.ofStepGlue`, `A5`):**
Inductively constructs `CompiledPartitionCoherence.{u}` from `CompiledPartitionStepGlue`
across all `k ≤ entries.length` shards, automatically discharging each shard's assumptions
from strictly earlier shards via `dag_closed`. -/
theorem CompiledPartitionCoherence.ofStepGlue
    {Verdict : Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {b : Address} {assumed : Bool} {V : IxVM.Refinement.View}
    {entries : List CompiledShardEntry}
    {Inv : Ix.Kernel.RoleTable → Ix.Kernel.Env .anon → Prop}
    (hStep : CompiledPartitionStepGlue.{u} Verdict b assumed V entries Inv) :
    CompiledPartitionCoherence.{u} Verdict b assumed V entries where
  glue := by
    intro bindingBytes bindingSpec bindBlobs entryBlobs hBindDe hBindV hEntries hDag
    rcases hStep.bindingStep bindingBytes bindingSpec bindBlobs entryBlobs hBindDe hBindV with
      hCol | ⟨tblBytes, t, env₀, htblMem, htblHash, hof, hchk, hall, hInv0⟩
    · exact Or.inl hCol
    · have hPrefix : ∀ k, k ≤ entries.length →
          RunOrViewCollision V (bindBlobs ++ entryBlobs.flatten)
              (bindingBytes :: CompiledShardEntry.allBytes entries) ∨
            ∃ env : Ix.Kernel.Env .anon,
              Inv t env ∧
              (∀ (j : Nat) (hj : j < entries.length), j < k →
                ∀ s ∈ entries[j].seeds,
                  SeedStoredAt t (bindBlobs ++ entryBlobs.flatten) env s) := by
        intro k
        induction k with
        | zero =>
          intro _
          exact Or.inr ⟨env₀, hInv0, fun _ _ hj => by omega⟩
        | succ k ih =>
          intro hle
          have hk : k < entries.length := Nat.lt_of_succ_le hle
          rcases ih (Nat.le_of_lt hk) with hCol | ⟨env_k, hInvK, hPrevK⟩
          · exact Or.inl hCol
          · have hAsmsK : ∀ x ∈ entries[k].asms,
                SeedStoredAt t (bindBlobs ++ entryBlobs.flatten) env_k x := by
              intro x hx
              obtain ⟨j, hj, hlt, hmem⟩ := hDag k hk x hx
              exact hPrevK j hj hlt x hmem
            rcases hStep.shardStep bindingBytes bindBlobs entryBlobs tblBytes t
                htblMem htblHash hof hchk hall hEntries k hk env_k hInvK hPrevK hAsmsK with
              hCol | ⟨env_next, hInvNext, hMono, hSeedsK⟩
            · exact Or.inl hCol
            · refine Or.inr ⟨env_next, hInvNext, fun j hj hlt s hs => ?_⟩
              by_cases hjk : j = k
              · subst hjk
                exact hSeedsK s hs
              · exact (hPrevK j hj (by omega) s hs).mono_env hMono
      rcases hPrefix entries.length (Nat.le_refl _) with hCol | ⟨envFin, hInvFin, hAllCov⟩
      · exact Or.inl hCol
      · refine Or.inr ⟨tblBytes, t, envFin, List.mem_append_left entryBlobs.flatten htblMem,
          htblHash, hof, hchk, hall, ?_, hStep.inv_model t envFin hInvFin⟩
        intro s hs
        obtain ⟨e, he, hse⟩ := List.mem_flatMap.mp hs
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
        exact hAllCov j hj hj s hse

private theorem exists_forall₂_of_forall_mem {α β : Type} {P : α → β → Prop} :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, P a b) → ∃ bs : List β, List.Forall₂ P l bs
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: rest, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨bs, hbs⟩ := exists_forall₂_of_forall_mem rest
      (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨b :: bs, List.Forall₂.cons hb hbs⟩

private theorem forall₂_imp {α β : Type} {P Q : α → β → Prop}
    (himp : ∀ a b, P a b → Q a b) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ P xs ys → List.Forall₂ Q xs ys
  | _, _, List.Forall₂.nil => List.Forall₂.nil
  | _, _, List.Forall₂.cons h rest => List.Forall₂.cons (himp _ _ h) (forall₂_imp himp rest)

private theorem forall₂_collision_or_all_verdict
    {Verdict : Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {assumed : Bool} {b : Address} {V : IxVM.Refinement.View}
    {entries : List CompiledShardEntry} {entryBlobs : List (List ByteArray)}
    (h : List.Forall₂
      (fun e blobs =>
        Ix.Claim.de e.claimBytes = .ok e.claim ∧
        InScopeConditionalTyping assumed e.claim ∧
        (∃ ctx, e.claim.context? = some ctx ∧ ctx.binding = b) ∧
        ShardClaimSeeds e.claim V e.seeds ∧
        ShardClaimAssumptions e.claim V e.asms ∧
        (RunHashedCollision blobs [e.claimBytes] ∨
          Verdict e.claimDigest e.claimBytes e.claim blobs))
      entries entryBlobs) :
    RunHashedCollision entryBlobs.flatten (CompiledShardEntry.allBytes entries) ∨
      List.Forall₂
        (fun e blobs =>
          Ix.Claim.de e.claimBytes = .ok e.claim ∧
          InScopeConditionalTyping assumed e.claim ∧
          (∃ ctx, e.claim.context? = some ctx ∧ ctx.binding = b) ∧
          ShardClaimSeeds e.claim V e.seeds ∧
          ShardClaimAssumptions e.claim V e.asms ∧
          Verdict e.claimDigest e.claimBytes e.claim blobs)
        entries entryBlobs := by
  induction h with
  | nil => exact Or.inr List.Forall₂.nil
  | @cons e blobs rest restBlobs hhead _ ih =>
    obtain ⟨hde, hsc, hctx, hseeds, hasms, hcv⟩ := hhead
    rcases hcv with hcol | hv
    · refine Or.inl (hcol.mono ?_ ?_)
      · intro x hx
        exact List.mem_append_left restBlobs.flatten hx
      · intro y hy
        simp only [List.mem_singleton] at hy
        subst hy
        exact List.mem_cons_self
    · rcases ih with hrestCol | hrestV
      · refine Or.inl (hrestCol.mono ?_ ?_)
        · intro x hx
          exact List.mem_append_right blobs hx
        · intro y hy
          exact List.mem_cons_of_mem e.claimBytes hy
      · exact Or.inr (List.Forall₂.cons ⟨hde, hsc, hctx, hseeds, hasms, hv⟩ hrestV)

/-- Composing `CompiledLeafSound` with a `CompiledClosedPartition` and `CompiledPartitionCoherence`
extracts accepted run blob witnesses (`bindBlobs` and `entryBlobs`, satisfying `RunOk` in BOTH
branches) and discharges either a run/view-scoped collision `RunOrViewCollision V` over those
exact hashed blobs or a full concrete `CompiledLeafKernelModel.{u}` covering all seeds in the
partition via `SeedStoredAt`. -/
theorem compiledPartition_yields_kernelModel
    {cfg : CompiledLeafConfig}
    {RunOk : Address → List ByteArray → Prop}
    {Verdict : Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {b : Address} {assumed : Bool} {V : IxVM.Refinement.View}
    {entries : List CompiledShardEntry}
    (hLeaf : CompiledLeafSound cfg RunOk Verdict)
    (hPart : CompiledClosedPartition cfg b assumed V entries)
    (hCoh : CompiledPartitionCoherence.{u} Verdict b assumed V entries) :
    ∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
        (entryBlobs : List (List ByteArray)),
      (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b)) ∧
      RunOk (Address.blake3Pure bindingBytes) bindBlobs ∧
      List.Forall₂ (fun e blobs => RunOk e.claimDigest blobs) entries entryBlobs ∧
      (RunOrViewCollision V (bindBlobs ++ entryBlobs.flatten)
          (bindingBytes :: CompiledShardEntry.allBytes entries) ∨
        CompiledLeafKernelModel.{u} b (bindBlobs ++ entryBlobs.flatten)
          (CompiledShardEntry.allSeeds entries)) := by
  obtain ⟨bindingBytes, bindingSpec, hBindDe, hBindAcc⟩ := hPart.binding_exists
  obtain ⟨bindBlobs, hBindRun, hBindRes⟩ :=
    hLeaf.sound (Address.blake3Pure bindingBytes) bindingBytes (.binding bindingSpec b)
      hBindAcc rfl hBindDe
  have hEntryExists : ∀ e ∈ entries,
      ∃ blobs : List ByteArray,
        RunOk e.claimDigest blobs ∧
        Ix.Claim.de e.claimBytes = .ok e.claim ∧
        InScopeConditionalTyping assumed e.claim ∧
        (∃ ctx, e.claim.context? = some ctx ∧ ctx.binding = b) ∧
        ShardClaimSeeds e.claim V e.seeds ∧
        ShardClaimAssumptions e.claim V e.asms ∧
        (RunHashedCollision blobs [e.claimBytes] ∨
          Verdict e.claimDigest e.claimBytes e.claim blobs) := by
    intro e he
    obtain ⟨hde, hsc, hctx, hseeds, hasms, hacc⟩ := hPart.entries_valid e he
    obtain ⟨blobs, hrun, hres⟩ := hLeaf.sound e.claimDigest e.claimBytes e.claim hacc rfl hde
    exact ⟨blobs, hrun, hde, hsc, hctx, hseeds, hasms, hres⟩
  obtain ⟨entryBlobs, hAll⟩ := exists_forall₂_of_forall_mem entries hEntryExists
  have hEntryRuns : List.Forall₂ (fun e blobs => RunOk e.claimDigest blobs) entries entryBlobs :=
    forall₂_imp (fun _ _ h => h.1) hAll
  have hEntryBody := forall₂_imp (fun _ _ h => h.2) hAll
  refine ⟨bindingBytes, bindBlobs, entryBlobs, ⟨bindingSpec, hBindDe⟩, hBindRun, hEntryRuns, ?_⟩
  rcases hBindRes with hBindCol | hBindV
  · refine Or.inl (RunOrViewCollision.of_runHashed (hBindCol.mono ?_ ?_))
    · intro x hx
      exact List.mem_append_left entryBlobs.flatten hx
    · intro y hy
      simp only [List.mem_singleton] at hy
      subst hy
      exact List.mem_cons_self
  · rcases forall₂_collision_or_all_verdict hEntryBody with hEntryCol | hAllV
    · refine Or.inl (RunOrViewCollision.of_runHashed (hEntryCol.mono ?_ ?_))
      · intro x hx
        exact List.mem_append_right bindBlobs hx
      · intro y hy
        exact List.mem_cons_of_mem bindingBytes hy
    · exact hCoh.glue bindingBytes bindingSpec bindBlobs entryBlobs hBindDe hBindV hAllV
        hPart.dag_closed

/-! ## 3. Concrete `Aggr.AggrSemantics` Instance for Compiled Leaves -/

/-- **Concrete 19-Shape `Aggr.AggrSemantics` Instance for Compiled Leaves (`compiledLeafAggrSemantics`):**
Instantiates ALL fields and ALL 6 semantic laws of
`_root_.Aggr.AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry`
for an arbitrary compiled `IxVM` leaf configuration `cfg`, parameterized cleanly over:
- `TargetValid`: the semantic conclusion carried per `(binding/class, subject)` (e.g., compiled-leaf
  kernel validity or `CompiledLeafKernelModel`),
- `Dep`, `BindingValid`, `LiteralClassOf`,
- `AxHolds`, `EvalHolds`, `LinkHolds`, `DynamicLinkValid`, `LinkedRecords`, and
- range-sum batch balance over concrete `Ix.Cert.Aggr.kResidualMonoid` (`K = GoldilocksExt3`). -/
def compiledLeafAggrSemantics
    (_cfg : CompiledLeafConfig)
    (TargetValid : Address → Address → Prop)
    (Dep : Address → Address → Prop)
    (BindingValid : Address → Prop)
    (AxHolds : Address → Address → Prop)
    (EvalHolds : Address → EvalAssumption → Prop)
    (LinkHolds : Address → LinkedCircuitEntry → Prop)
    (LiteralClassOf : Address → Address → Prop)
    (DynamicLinkValid : DynamicLinkStatement → Prop)
    (LinkedRecords : DynamicLinkStatement → Address → EvalAssumption → LinkedCircuitEntry → Prop)
    (hLinkSound : ∀ {stmt b e₀ entry},
      DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀)
    (hClassAx : ∀ {b k a}, LiteralClassOf b k → AxHolds k a → AxHolds b a)
    (hClassEval : ∀ {b k e}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e)
    (hClassLink : ∀ {b k l}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l)
    (hClassTarget : ∀ {b k x}, LiteralClassOf b k → TargetValid b x → TargetValid k x)
    (shardCount : Nat → Nat)
    (shardResidual : Nat → Nat → K)
    (messagesAccFn : Nat → K)
    (hBatchSound : ∀ (batchId : Nat) (mode : ValidatorMode Address)
      (S A Ax : Address → Prop) (EvalA : EvalAssumption → Prop),
      kResidualMonoid.add (messagesAccFn batchId)
        (rangeSum kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) =
        kResidualMonoid.zero →
      (batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
        (Address → Prop) → (EvalAssumption → Prop) → Prop) →
      batchClaim batchId mode S A Ax EvalA →
      (mode.bindingCond BindingValid → ∀ x, S x →
          ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds TargetValid
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S x → Dep x y → S y ∨ A y)) :
    AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry where
  Checked := ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds TargetValid
  Dep := Dep
  BindingValid := BindingValid
  LiteralClassOf := LiteralClassOf
  EvalValid := ConditionalEvalValid AxHolds EvalHolds
  DynamicLinkValid := DynamicLinkValid
  LinkedRecords := LinkedRecords
  residualMonoid := kResidualMonoid
  shardCount := shardCount
  shardResidual := shardResidual
  messagesAcc := messagesAccFn
  checked_mono_ax := fun hSub hC hAx hEv hLnk =>
    hC (fun a ha => hAx a (hSub a ha)) hEv hLnk
  checked_discharge_eval := fun hRem hE hC hAx hAfter hLnk =>
    hC hAx (fun e he => by
      rcases (hRem.before_iff e).mp he with rfl | hm
      · exact hE hAx
      · exact hAfter e hm) hLnk
  checked_discharge_eval_via_link := fun hRem hDL hRec hMerge hC =>
    conditionalCheckedWithLinks_discharge_via_link hRem hMerge (hLinkSound hDL hRec) hC
  evalValid_mono_ax := fun hSub hE => conditionalEvalValid_mono_ax hSub hE
  checked_to_class := fun hCls hC hAxK hEvK hLnkK =>
    hClassTarget hCls
      (hC (fun a ha => hClassAx hCls (hAxK a ha))
          (fun e he => hClassEval hCls (hEvK e he))
          (fun l hl => hClassLink hCls (hLnkK l hl)))
  batch_balance_sound := hBatchSound

/-- Specialized `compiledLeafAggrSemantics` whose `TargetValid` carries the compiled-leaf
closed-partition set-theoretic model conclusion directly (`RunOrViewCollision` or concrete
`CompiledLeafKernelModel` with `SeedStoredAt`). -/
def compiledLeafShardedAggrSemantics
    (cfg : CompiledLeafConfig)
    (V : IxVM.Refinement.View)
    (hashedBlobs refs : List ByteArray)
    (b₀ : Address) (seeds : List Address)
    (Dep : Address → Address → Prop)
    (AxHolds : Address → Address → Prop)
    (EvalHolds : Address → EvalAssumption → Prop)
    (LinkHolds : Address → LinkedCircuitEntry → Prop)
    (LiteralClassOf : Address → Address → Prop)
    (DynamicLinkValid : DynamicLinkStatement → Prop)
    (LinkedRecords : DynamicLinkStatement → Address → EvalAssumption → LinkedCircuitEntry → Prop)
    (hLinkSound : ∀ {stmt b e₀ entry},
      DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀)
    (hClassAx : ∀ {b k a}, LiteralClassOf b k → AxHolds k a → AxHolds b a)
    (hClassEval : ∀ {b k e}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e)
    (hClassLink : ∀ {b k l}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l)
    (shardCount : Nat → Nat)
    (shardResidual : Nat → Nat → K)
    (messagesAccFn : Nat → K)
    (hBatchSound : ∀ (batchId : Nat) (mode : ValidatorMode Address)
      (S A Ax : Address → Prop) (EvalA : EvalAssumption → Prop),
      kResidualMonoid.add (messagesAccFn batchId)
        (rangeSum kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) =
        kResidualMonoid.zero →
      (batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
        (Address → Prop) → (EvalAssumption → Prop) → Prop) →
      batchClaim batchId mode S A Ax EvalA →
      (mode.bindingCond (fun b => b = b₀) → ∀ x, S x →
          ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
            (fun _ x => x ∈ seeds →
              RunOrViewCollision V hashedBlobs refs ∨
                CompiledLeafKernelModel.{u} b₀ hashedBlobs seeds)
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S x → Dep x y → S y ∨ A y)) :
    AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry :=
  compiledLeafAggrSemantics cfg
    (fun _ x => x ∈ seeds →
      RunOrViewCollision V hashedBlobs refs ∨
        CompiledLeafKernelModel.{u} b₀ hashedBlobs seeds)
    Dep (fun b => b = b₀) AxHolds EvalHolds LinkHolds LiteralClassOf DynamicLinkValid LinkedRecords
    hLinkSound hClassAx hClassEval hClassLink (fun _ h => h)
    shardCount shardResidual messagesAccFn hBatchSound

/-! ## 4. Compiled-Leaf `EndToEnd` & `MonolithicRom` Bridge Theorems -/

/-- **Compiled-Leaf Stage-Isolated Aggregated Root Soundness (`compiledLeaf_aggregated_root_sound`):**
Instantiates `Ix.Cert.Aggr.aggregated_root_sound` for an `AcceptedAggrTree` whose kind-0 leaves
are pinned to `cfg : CompiledLeafConfig` (`CompiledLeafVkPinned cfg t`), establishing pinned
aggregator programs, observed `MultiStark::ix_aggr` execution, tree ROM error union bound,
19-shape root validity, child-proof `verifyBatchBytes` verification, AND `CompiledLeafAccepted`
for every pinned leaf claim when collision-free. -/
theorem compiledLeaf_aggregated_root_sound
    {cfg : CompiledLeafConfig}
    (prepared : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    {id : String → Except String ℕ}
    (plan : Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : plan.WellFormedActivation)
    {entry : Aiur.Modules.Selection MultiStark.aggregateProgram
      prepared.environment.assembly.instances}
    (selected : prepared.find? ixAggrEntry = some entry)
    {rom : Aiur.WidthROM Fp}
    (ivlsOf : ℕ → List (ℕ × ℕ))
    (hdisj : ∀ w, DisjointIntervals (ivlsOf w))
    (hrom_lt : ∀ w,
      (∑ x : Fp, (rom.entries.filter fun e => decide (e.2.length = w ∧ e.1 = x)).length) + 1 <
        CertiFri.P3.Goldilocks.order)
    (hmemseg : ∀ (w : ℕ) (x : Fp),
      (((rom.entries.filter fun e => decide (e.2.length = w ∧ e.1 = x)).length : Fp) -
        ((rom.entries.filter fun e => decide (e.2.length = w ∧ e.1 = x - 1)).length : Fp)) +
        memsegBoundary (ivlsOf w) x = 0)
    (allowedDig outClaimDig : Fin 8 → Fp)
    {result : Aiur.Value Fp}
    {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message Fp}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    (rows : List (Row Fp)) (hrows_len : rows.length ≤ 2 ^ 39)
    (inspected : List (Option (RuleClaims (Message Fp))))
    (hctx : (Aiur.Optimized.Depth.system dcfg physical.system).checkContext
      (Erasure.rawROM rom) root = .ok ())
    (hinsp : rows.mapM (plan.inspectRow (Erasure.rawROM rom)) = .ok inspected)
    (hdem_lt : (Balance.required
        (fun c => decide ((Aiur.Optimized.Depth.system dcfg physical.system).MapClaim c))
        root (activeRules inspected)).length < CertiFri.P3.Goldilocks.order)
    (provWeight : RuleClaims (Message Fp) → Fp)
    (hbal : ∀ claim ∈ Balance.required
          (fun c => decide ((Aiur.Optimized.Depth.system dcfg physical.system).MapClaim c))
          root (activeRules inspected),
        (((activeRules inspected).filter fun r => decide (r.1 = claim)).map provWeight).sum =
          ((((Balance.required
            (fun c => decide ((Aiur.Optimized.Depth.system dcfg physical.system).MapClaim c))
            root (activeRules inspected)).countP fun x => decide (x = claim)) : ℕ) : Fp))
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues [digest8SourceValue allowedDig, digest8SourceValue outClaimDig]))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {rootStmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTree sem batchClaim rootStmt)
    (hPin : CompiledLeafVkPinned cfg t)
    (nodeProbs : List ℝ) {ε : ℝ}
    (hLenProbs : nodeProbs.length = t.verificationCount)
    (hNodeBound : ∀ p ∈ nodeProbs, p ≤ ε) :
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    (∃ value heap calls,
      prepared.ObsFn ixAggrEntry
        [digest8SourceValue allowedDig, digest8SourceValue outClaimDig] value heap calls ∧
      Aiur.Represents (compiled.traceROM rom) heap value result ∧
      Aiur.Generic.SourceSemantics.CallsInROM (compiled.traceROM rom) calls) ∧
    nodeProbs.sum ≤ (t.verificationCount : ℝ) * ε ∧
    AggrNodeHolds sem rootStmt ∧
    (t.HasTreeCollision ∨
      (∀ vp ∈ t.childProofs, ∃ proofBytes,
        verifyBatchBytes vp.vkBytes vp.claimsBytes proofBytes = true) ∧
      (∀ vp ∈ leafChildProofs t, ∀ claimDigest,
        cfg.matchesChildClaim claimDigest vp.claimsBytes →
        CompiledLeafAccepted cfg claimDigest)) := by
  obtain ⟨hRec, hAgg, hObs, hErr, hHolds, hChild⟩ :=
    aggregated_root_sound prepared compiled physical certified bits plan activated selected
      ivlsOf hdisj hrom_lt hmemseg allowedDig outClaimDig signed rooted outside rows hrows_len
      inspected hctx hinsp hdem_lt provWeight hbal arguments decoded t nodeProbs hLenProbs hNodeBound
  refine ⟨hRec, hAgg, hObs, hErr, hHolds, ?_⟩
  rcases hChild with hCol | hAll
  · exact Or.inl hCol
  · refine Or.inr ⟨hAll, fun vp hvp claimDigest hcl => ?_⟩
    obtain ⟨proofBytes, hv⟩ := hAll vp (leafChildProofs_subset_childProofs t hvp)
    exact ⟨vp.vkBytes, vp.claimsBytes, proofBytes, hPin vp hvp, hcl, hv⟩

/-- **Compiled-Leaf Lowered-AIR Aggregated Root Soundness
(`compiledLeaf_aggregated_root_sound_of_lowered`):**
Specializes `Ix.Cert.Aggr.aggregated_root_sound_of_lowered` with compiled-leaf VK pinning. -/
theorem compiledLeaf_aggregated_root_sound_of_lowered
    {cfg : CompiledLeafConfig}
    (prepared : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config} {id : String → Except String ℕ}
    (plan : Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    {measures : Aiur.Optimized.Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true)
    {entry : Aiur.Modules.Selection MultiStark.aggregateProgram
      prepared.environment.assembly.instances}
    (selected : prepared.find? ixAggrEntry = some entry)
    (allowedDig outClaimDig : Fin 8 → Fp)
    {result : Aiur.Value Fp}
    {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message Fp}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues [digest8SourceValue allowedDig, digest8SourceValue outClaimDig]))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta) (romWidths : List Nat)
    (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : Aiur.MultiStarkSpec.RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP
      Aiur.Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (Aiur.MultiStarkBridge.CircuitTrace Fp))
    (hsat : Aiur.MultiStarkBridge.LoweredSystemSatisfied callableId plan fixedMaps romWidths
      logBlowup true extDegree romLayout root
      (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) traces)
    (hrowsBound : Aiur.MultiStarkBridge.totalRows
      (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows)
    (hbudget : Aiur.MultiStarkBridge.systemLookupBudget
      (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout)
      traces < 2 ^ 63)
    (hromCnt : List.Forall₂ (fun w tr =>
        (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 <
          Aiur.Library.U32.Goldilocks.modulus)
      romWidths (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan,
      ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system dcfg physical.system)
      (Aiur.Tiling.Grouped.allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system dcfg physical.system).checkContext
      (Erasure.rawROM ⟨[]⟩) root = .ok ())
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {rootStmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTree sem batchClaim rootStmt)
    (hPin : CompiledLeafVkPinned cfg t)
    (nodeProbs : List ℝ) {ε : ℝ}
    (hLenProbs : nodeProbs.length = t.verificationCount)
    (hNodeBound : ∀ p ∈ nodeProbs, p ≤ ε) :
    let rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout
      (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces)
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    rom.Valid ∧
    (∃ value heap calls,
      prepared.ObsFn ixAggrEntry
        [digest8SourceValue allowedDig, digest8SourceValue outClaimDig] value heap calls ∧
      Aiur.Represents (compiled.traceROM rom) heap value result ∧
      Aiur.Generic.SourceSemantics.CallsInROM (compiled.traceROM rom) calls) ∧
    nodeProbs.sum ≤ (t.verificationCount : ℝ) * ε ∧
    AggrNodeHolds sem rootStmt ∧
    (t.HasTreeCollision ∨
      (∀ vp ∈ t.childProofs, ∃ proofBytes,
        verifyBatchBytes vp.vkBytes vp.claimsBytes proofBytes = true) ∧
      (∀ vp ∈ leafChildProofs t, ∀ claimDigest,
        cfg.matchesChildClaim claimDigest vp.claimsBytes →
        CompiledLeafAccepted cfg claimDigest)) := by
  obtain ⟨hRec, hAgg, hRom, hObs, hErr, hHolds, hChild⟩ :=
    aggregated_root_sound_of_lowered prepared compiled physical plan certOK selected
      allowedDig outClaimDig signed rooted outside arguments decoded callableId idOk names
      fixedMaps romWidths hndRom logBlowup extDegree romLayout ivlsOf hdisj traces hsat
      hrowsBound hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty t nodeProbs hLenProbs hNodeBound
  refine ⟨hRec, hAgg, hRom, hObs, hErr, hHolds, ?_⟩
  rcases hChild with hCol | hAll
  · exact Or.inl hCol
  · refine Or.inr ⟨hAll, fun vp hvp claimDigest hcl => ?_⟩
    obtain ⟨proofBytes, hv⟩ := hAll vp (leafChildProofs_subset_childProofs t hvp)
    exact ⟨vp.vkBytes, vp.claimsBytes, proofBytes, hPin vp hvp, hcl, hv⟩

/-- **Compiled-Leaf CertiFRI STARK → Aggregated Root Soundness
(`compiledLeaf_aggregated_root_sound_of_certifri`):**
Specializes `Ix.Cert.Aggr.aggregated_root_sound_of_certifri` with compiled-leaf VK pinning. -/
theorem compiledLeaf_aggregated_root_sound_of_certifri
    {cfg : CompiledLeafConfig}
    {F' EF' D' L : Type} [FieldOps F'] [FieldOps EF'] [TwoAdicOps F'] [ExtensionOps F' EF']
    [Field L] [DecidableEq L] [Inhabited D'] [DecidableEq D']
    (M : CertiFri.Exec.Stark.StarkModel F' EF' L) (ofBase : Fp → F') (embed : Fp →+* L)
    (hι : ∀ x : Fp, M.base.toModel (ofBase x) = embed x)
    (h2ne : (2 : L) ≠ 0)
    (prepared : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config} {id : String → Except String ℕ}
    (plan : Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    {measures : Aiur.Optimized.Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true)
    {entry : Aiur.Modules.Selection MultiStark.aggregateProgram
      prepared.environment.assembly.instances}
    (selected : prepared.find? ixAggrEntry = some entry)
    (allowedDig outClaimDig : Fin 8 → Fp)
    {result : Aiur.Value Fp}
    {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message Fp}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues [digest8SourceValue allowedDig, digest8SourceValue outClaimDig]))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta) (romWidths : List Nat)
    (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : Aiur.MultiStarkSpec.RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP
      Aiur.Library.U32.Goldilocks.modulus (ivlsOf w))
    (sys : CertiFri.Stark.System F' D') (θ : ℝ) (com : CertiFri.Compiled.Committed L D')
    (pre : CertiFri.Stark.BatchPreamble F' D') (hdr : CertiFri.Stark.ShardHeader F' D')
    {stage2 quot : D'} {β γ acc0 : L} {accs : Array L}
    (traces : List (Aiur.MultiStarkBridge.CircuitTrace Fp))
    (hsys : sys.circuits = ((Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths
      logBlowup true extDegree romLayout).map (compileToCertiFriCircuit ofBase)).toArray)
    (hpreHdr : pre.headers = #[hdr])
    (hclaims : hdr.claims = #[((Aiur.Tiling.Bridge.encode callableId root).map ofBase).toArray])
    (hmsgs : ∃ baseMsgs : List (Fp × List Fp),
      pre.messages.toList.map (fun m => (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) =
        baseMsgs.map (fun p => (embed p.1, p.2.map embed)) ∧
      itemsLedger baseMsgs = Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf)
    (hext : ExtractedCircuitTraces M sys θ com embed hdr.active hdr.logDegrees hdr.stage1Commit
      (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout)
      traces)
    (hnoFail : ¬ CertiFri.Exec.Stark.ConstraintFail M sys θ com hdr.active hdr.logDegrees
      hdr.stage1Commit stage2 quot β γ acc0 accs)
    (hbal : CertiFri.Stark.Model.Balanced (CertiFri.Exec.Stark.allItems M sys θ com pre))
    (hfixed : Aiur.MultiStarkBridge.FixedTablesValid (Aiur.Optimized.Depth.system dcfg physical.system)
      callableId (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps logBlowup)
      (Aiur.MultiStarkBridge.tblTracesOf callableId plan fixedMaps logBlowup traces))
    (henables : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true)
    (hrowsBound : Aiur.MultiStarkBridge.totalRows
      (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows)
    (hbudget : Aiur.MultiStarkBridge.systemLookupBudget
      (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout)
      traces < 2 ^ 63)
    (hromCnt : List.Forall₂ (fun w tr =>
        (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 <
          Aiur.Library.U32.Goldilocks.modulus)
      romWidths (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan,
      ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system dcfg physical.system)
      (Aiur.Tiling.Grouped.allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system dcfg physical.system).checkContext
      (Erasure.rawROM ⟨[]⟩) root = .ok ())
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {rootStmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTree sem batchClaim rootStmt)
    (hPin : CompiledLeafVkPinned cfg t)
    (nodeProbs : List ℝ) {ε : ℝ}
    (hLenProbs : nodeProbs.length = t.verificationCount)
    (hNodeBound : ∀ p ∈ nodeProbs, p ≤ ε) :
    let rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout
      (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces)
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    rom.Valid ∧
    (∃ value heap calls,
      prepared.ObsFn ixAggrEntry
        [digest8SourceValue allowedDig, digest8SourceValue outClaimDig] value heap calls ∧
      Aiur.Represents (compiled.traceROM rom) heap value result ∧
      Aiur.Generic.SourceSemantics.CallsInROM (compiled.traceROM rom) calls) ∧
    nodeProbs.sum ≤ (t.verificationCount : ℝ) * ε ∧
    AggrNodeHolds sem rootStmt ∧
    (t.HasTreeCollision ∨
      (∀ vp ∈ t.childProofs, ∃ proofBytes,
        verifyBatchBytes vp.vkBytes vp.claimsBytes proofBytes = true) ∧
      (∀ vp ∈ leafChildProofs t, ∀ claimDigest,
        cfg.matchesChildClaim claimDigest vp.claimsBytes →
        CompiledLeafAccepted cfg claimDigest)) := by
  obtain ⟨hRec, hAgg, hRom, hObs, hErr, hHolds, hChild⟩ :=
    aggregated_root_sound_of_certifri M ofBase embed hι h2ne prepared compiled physical plan certOK
      selected allowedDig outClaimDig signed rooted outside arguments decoded callableId idOk names
      fixedMaps romWidths hndRom logBlowup extDegree romLayout ivlsOf hdisj sys θ com pre hdr traces
      hsys hpreHdr hclaims hmsgs hext hnoFail hbal hfixed henables hrowsBound hbudget hromCnt
      hromWidths hmemWidth hshaped hctxEmpty t nodeProbs hLenProbs hNodeBound
  refine ⟨hRec, hAgg, hRom, hObs, hErr, hHolds, ?_⟩
  rcases hChild with hCol | hAll
  · exact Or.inl hCol
  · refine Or.inr ⟨hAll, fun vp hvp claimDigest hcl => ?_⟩
    obtain ⟨proofBytes, hv⟩ := hAll vp (leafChildProofs_subset_childProofs t hvp)
    exact ⟨vp.vkBytes, vp.claimsBytes, proofBytes, hPin vp hvp, hcl, hv⟩

/-- **Compiled-Leaf Sharded Aggregated Root → Set-Theoretic `Ix.Kernel.Model` & No-`False` Theorem
(`compiledLeaf_aggregated_root_sharded_model`):**
Composes:
1. An accepted 19-shape unconditional, unlinked, binding-discharged `CheckEnv` aggregation tree `t`
   (`A = ∅`, `Ax = ∅`, `EvalA = ∅`, `Linked = ∅`, `mode.isBindingDischarged = true`), which
   establishes `sem.Checked`, `sem.Dep`-closure, `t.dynamicLinkDischarges = 0`, and child proof
   `verifyBatchBytes` verification; and
2. A run-scoped compiled-leaf soundness theorem `CompiledLeafSound cfg RunOk Verdict`, a closed
   conditional-shard DAG partition `CompiledClosedPartition cfg b assumed V entries` (tying each
   shard's `seeds` and `asms` to `e.claim` via `ShardClaimSeeds` / `ShardClaimAssumptions`), and
   partition coherence `CompiledPartitionCoherence.{u} Verdict b assumed V entries`,

concluding for EVERY set theory `W : Type u` with `[Ix.Kernel.SetTheory W]`:
- Every root subject `x ∈ S` satisfies `sem.Checked` and `S` is `sem.Dep`-closed;
- **Zero** Shape 18 Mode 3a external dynamic-circuit discharges occurred (`t.dynamicLinkDischarges = 0`);
- Either a child verification hashed a tree collision, or every child proof in `t.childProofs`
  passes `verifyBatchBytes = true`; AND
- There exist accepted leaf-run hashed blob lists `bindBlobs` and `entryBlobs` (satisfying `RunOk`
  in BOTH branches) such that EITHER a run/view-scoped collision `RunOrViewCollision V` occurred
  specifically on `bindBlobs ++ entryBlobs.flatten`, OR those hashed blobs contain valid role-table
  bytes at `b` admitting as a fully-bound `RoleTable` `tRole` and a concrete kernel environment
  `env : Ix.Kernel.Env .anon` storing EVERY seed in `S` via concrete non-vacuous `SeedStoredAt`,
  with **`Nonempty (Ix.Kernel.Model W env)`** and **`Ix.Kernel.Consistent env`**! -/
theorem compiledLeaf_aggregated_root_sharded_model (W : Type u) [Ix.Kernel.SetTheory W]
    {cfg : CompiledLeafConfig}
    {RunOk : Address → List ByteArray → Prop}
    {Verdict : Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {mode : ValidatorMode Address} (hDis : mode.isBindingDischarged = true)
    {b : Address} {assumed : Bool} {V : IxVM.Refinement.View}
    {entries : List CompiledShardEntry} {S : Address → Prop}
    (hLeaf : CompiledLeafSound cfg RunOk Verdict)
    (hPart : CompiledClosedPartition cfg b assumed V entries)
    (hCoh : CompiledPartitionCoherence.{u} Verdict b assumed V entries)
    (hS : ∀ x, S x ↔ x ∈ CompiledShardEntry.allSeeds entries)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    (∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
    (∀ x y, S x → sem.Dep x y → S y) ∧
    t.dynamicLinkDischarges = 0 ∧
    (t.HasTreeCollision ∨
      ∀ vp ∈ t.childProofs, ∃ proofBytes,
        verifyBatchBytes vp.vkBytes vp.claimsBytes proofBytes = true) ∧
    (∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
        (entryBlobs : List (List ByteArray)),
      (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b)) ∧
      RunOk (Address.blake3Pure bindingBytes) bindBlobs ∧
      List.Forall₂ (fun e blobs => RunOk e.claimDigest blobs) entries entryBlobs ∧
      (RunOrViewCollision V (bindBlobs ++ entryBlobs.flatten)
          (bindingBytes :: CompiledShardEntry.allBytes entries) ∨
        ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
          tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
          Address.blake3Pure tblBytes = b ∧
          Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
          tRole.check = .ok () ∧
          IxVM.Consistency.AllBound tRole ∧
          (∀ s, S s → SeedStoredAt tRole (bindBlobs ++ entryBlobs.flatten) env s) ∧
          Nonempty (Ix.Kernel.Model W env) ∧
          Ix.Kernel.Consistent env)) := by
  have hUnl : mode.isLinked = false := by
    cases mode <;> simp [ValidatorMode.isBindingDischarged, ValidatorMode.isLinked] at hDis ⊢
  have hBindCond : mode.bindingCond sem.BindingValid := by
    cases mode <;> simp [ValidatorMode.isBindingDischarged, ValidatorMode.bindingCond] at hDis ⊢
  obtain ⟨hDeriv, hChildOk⟩ := acceptedAggrTree_refines_derivation19 t
  obtain ⟨hChk, hCl, _⟩ := aggrDerivation19_invariant hDeriv
  refine ⟨hChk hBindCond, fun x y hx hDep => (hCl x y hx hDep).elim id False.elim,
    acceptedAggrTree_unlinked_zero_dynamicLinkDischarges hUnl t, hChildOk, ?_⟩
  obtain ⟨bindingBytes, bindBlobs, entryBlobs, hBindDe, hBindRun, hEntryRuns, hRes⟩ :=
    compiledPartition_yields_kernelModel hLeaf hPart hCoh
  refine ⟨bindingBytes, bindBlobs, entryBlobs, hBindDe, hBindRun, hEntryRuns, ?_⟩
  rcases hRes with hCol | hMod
  · exact Or.inl hCol
  · obtain ⟨tblBytes, tRole, env, hmem, hhash, hof, hchk, hall, hcov, hmodel, hcons⟩ :=
      compiledLeafKernelModel_consistent W hMod
    exact Or.inr ⟨tblBytes, tRole, env, hmem, hhash, hof, hchk, hall,
      fun s hs => hcov s ((hS s).mp hs), hmodel, hcons⟩

/-- **Compiled-Leaf Sharded Aggregated Root → Set-Theoretic `Ix.Kernel.Model` via Constructive
Step Gluing (`compiledLeaf_aggregated_root_sharded_model_of_stepGlue`, `A5`):**
Eliminates a monolithic black-box `CompiledPartitionCoherence` premise by constructing it
inductively via `CompiledPartitionCoherence.ofStepGlue hStep` from a step-by-step
`CompiledPartitionStepGlue` witness over `Inv`. -/
theorem compiledLeaf_aggregated_root_sharded_model_of_stepGlue (W : Type u) [Ix.Kernel.SetTheory W]
    {cfg : CompiledLeafConfig}
    {RunOk : Address → List ByteArray → Prop}
    {Verdict : Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {mode : ValidatorMode Address} (hDis : mode.isBindingDischarged = true)
    {b : Address} {assumed : Bool} {V : IxVM.Refinement.View}
    {entries : List CompiledShardEntry} {S : Address → Prop}
    {Inv : Ix.Kernel.RoleTable → Ix.Kernel.Env .anon → Prop}
    (hLeaf : CompiledLeafSound cfg RunOk Verdict)
    (hPart : CompiledClosedPartition cfg b assumed V entries)
    (hStep : CompiledPartitionStepGlue.{u} Verdict b assumed V entries Inv)
    (hS : ∀ x, S x ↔ x ∈ CompiledShardEntry.allSeeds entries)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    (∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
    (∀ x y, S x → sem.Dep x y → S y) ∧
    t.dynamicLinkDischarges = 0 ∧
    (t.HasTreeCollision ∨
      ∀ vp ∈ t.childProofs, ∃ proofBytes,
        verifyBatchBytes vp.vkBytes vp.claimsBytes proofBytes = true) ∧
    (∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
        (entryBlobs : List (List ByteArray)),
      (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b)) ∧
      RunOk (Address.blake3Pure bindingBytes) bindBlobs ∧
      List.Forall₂ (fun e blobs => RunOk e.claimDigest blobs) entries entryBlobs ∧
      (RunOrViewCollision V (bindBlobs ++ entryBlobs.flatten)
          (bindingBytes :: CompiledShardEntry.allBytes entries) ∨
        ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
          tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
          Address.blake3Pure tblBytes = b ∧
          Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
          tRole.check = .ok () ∧
          IxVM.Consistency.AllBound tRole ∧
          (∀ s, S s → SeedStoredAt tRole (bindBlobs ++ entryBlobs.flatten) env s) ∧
          Nonempty (Ix.Kernel.Model W env) ∧
          Ix.Kernel.Consistent env)) :=
  compiledLeaf_aggregated_root_sharded_model W hDis hLeaf hPart
    (CompiledPartitionCoherence.ofStepGlue hStep) hS t

/-- **Compiled-Leaf Unlinked `CheckEnv` Root Soundness (`compiledLeaf_aggregated_root_checkEnv_sound`):**
Specializes `aggregated_root_checkEnv_sound` with compiled-leaf VK pinning. -/
theorem compiledLeaf_aggregated_root_checkEnv_sound
    {cfg : CompiledLeafConfig}
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : Address → (Address → Prop) → Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → Valid b Ax y) → Valid b Ax x)
    {mode : ValidatorMode Address} {S Ax : Address → Prop}
    (hDis : mode.isBindingDischarged = true)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False)))
    (hPin : CompiledLeafVkPinned cfg t) :
    (∀ x, S x → Valid mode.bindingOf Ax x) ∧
    t.dynamicLinkDischarges = 0 ∧
    (t.HasTreeCollision ∨
      (∀ vp ∈ t.childProofs, ∃ proofBytes,
        verifyBatchBytes vp.vkBytes vp.claimsBytes proofBytes = true) ∧
      (∀ vp ∈ leafChildProofs t, ∀ claimDigest,
        cfg.matchesChildClaim claimDigest vp.claimsBytes →
        CompiledLeafAccepted cfg claimDigest)) := by
  obtain ⟨hVal, hZero, hChild⟩ := aggregated_root_checkEnv_sound hWf hStep hDis t
  refine ⟨hVal, hZero, ?_⟩
  rcases hChild with hCol | hAll
  · exact Or.inl hCol
  · refine Or.inr ⟨hAll, fun vp hvp claimDigest hcl => ?_⟩
    obtain ⟨proofBytes, hv⟩ := hAll vp (leafChildProofs_subset_childProofs t hvp)
    exact ⟨vp.vkBytes, vp.claimsBytes, proofBytes, hPin vp hvp, hcl, hv⟩

/-- **Compiled-Leaf Mode 3a Linked `CheckEnv` Root Soundness
(`compiledLeaf_aggregated_root_linked_checkEnv_sound`):**
Specializes `aggregated_root_linked_checkEnv_sound` with compiled-leaf VK pinning. -/
theorem compiledLeaf_aggregated_root_linked_checkEnv_sound
    {cfg : CompiledLeafConfig}
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : Address → (Address → Prop) → (LinkedCircuitEntry → Prop) → Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x)
    {b : Address} {S Ax : Address → Prop} {Linked : LinkedCircuitEntry → Prop}
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked))
    (hPin : CompiledLeafVkPinned cfg t) :
    (∀ x, S x → Valid b Ax Linked x) ∧
    (t.HasTreeCollision ∨
      (∀ vp ∈ t.childProofs, ∃ proofBytes,
        verifyBatchBytes vp.vkBytes vp.claimsBytes proofBytes = true) ∧
      (∀ vp ∈ leafChildProofs t, ∀ claimDigest,
        cfg.matchesChildClaim claimDigest vp.claimsBytes →
        CompiledLeafAccepted cfg claimDigest)) := by
  obtain ⟨hVal, hChild⟩ := aggregated_root_linked_checkEnv_sound hWf hStep t
  refine ⟨hVal, ?_⟩
  rcases hChild with hCol | hAll
  · exact Or.inl hCol
  · refine Or.inr ⟨hAll, fun vp hvp claimDigest hcl => ?_⟩
    obtain ⟨proofBytes, hv⟩ := hAll vp (leafChildProofs_subset_childProofs t hvp)
    exact ⟨vp.vkBytes, vp.claimsBytes, proofBytes, hPin vp hvp, hcl, hv⟩

/-- **Compiled-Leaf `Catalog` Root Soundness (`compiledLeaf_aggregated_root_catalog_sound`, Shape 16):**
Specializes `aggregated_root_catalog_sound` with compiled-leaf VK pinning. -/
theorem compiledLeaf_aggregated_root_catalog_sound
    {cfg : CompiledLeafConfig}
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : Address → (Address → Prop) → Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → Valid b Ax y) → Valid b Ax x)
    {members : (Address × (Address → Prop) × (Address → Prop)) → Prop}
    (t : AcceptedAggrTree sem batchClaim (.catalogStmt members))
    (hPin : CompiledLeafVkPinned cfg t) :
    (∀ b S Ax, members (b, S, Ax) → ∀ x, S x → Valid b Ax x) ∧
    (t.HasTreeCollision ∨
      (∀ vp ∈ t.childProofs, ∃ proofBytes,
        verifyBatchBytes vp.vkBytes vp.claimsBytes proofBytes = true) ∧
      (∀ vp ∈ leafChildProofs t, ∀ claimDigest,
        cfg.matchesChildClaim claimDigest vp.claimsBytes →
        CompiledLeafAccepted cfg claimDigest)) := by
  obtain ⟨hCat, hChild⟩ := aggregated_root_catalog_sound hWf hStep t
  refine ⟨hCat, ?_⟩
  rcases hChild with hCol | hAll
  · exact Or.inl hCol
  · refine Or.inr ⟨hAll, fun vp hvp claimDigest hcl => ?_⟩
    obtain ⟨proofBytes, hv⟩ := hAll vp (leafChildProofs_subset_childProofs t hvp)
    exact ⟨vp.vkBytes, vp.claimsBytes, proofBytes, hPin vp hvp, hcl, hv⟩

/-- **Compiled-Leaf Tier 1 `DynamicLink` Root Soundness
(`compiledLeaf_aggregated_root_dynamicLink_sound`, Shape 17):**
Specializes `aggregated_root_dynamicLink_sound` with compiled-leaf VK pinning. -/
theorem compiledLeaf_aggregated_root_dynamicLink_sound
    {cfg : CompiledLeafConfig}
    {α β : Type} {accepts : TraceRelation}
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {s : DynamicLinkStatement}
    (hDLTrace : sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)
    {encode : α → β → Array UInt64} {R : α → β → Prop} {x : α} {y : β}
    (hEnc : encode x y = s.expectedMultiStarkClaim)
    (hBridge : EvalSound accepts s.circuit.vkDigest s.circuit.entryIdx encode R)
    (t : AcceptedAggrTree sem batchClaim (.dynamicLinkStmt s))
    (hPin : CompiledLeafVkPinned cfg t) :
    R x y ∧
    (t.HasTreeCollision ∨
      (∀ vp ∈ t.childProofs, ∃ proofBytes,
        verifyBatchBytes vp.vkBytes vp.claimsBytes proofBytes = true) ∧
      (∀ vp ∈ leafChildProofs t, ∀ claimDigest,
        cfg.matchesChildClaim claimDigest vp.claimsBytes →
        CompiledLeafAccepted cfg claimDigest)) := by
  obtain ⟨hR, hChild⟩ := aggregated_root_dynamicLink_sound hDLTrace hEnc hBridge t
  refine ⟨hR, ?_⟩
  rcases hChild with hCol | hAll
  · exact Or.inl hCol
  · refine Or.inr ⟨hAll, fun vp hvp claimDigest hcl => ?_⟩
    obtain ⟨proofBytes, hv⟩ := hAll vp (leafChildProofs_subset_childProofs t hvp)
    exact ⟨vp.vkBytes, vp.claimsBytes, proofBytes, hPin vp hvp, hcl, hv⟩

/-- **Compiled-Leaf Monolithic Incremental-Sponge ROM Soundness (`c = 3 / 2`):**
Composes `MonolithicRom.monolithic_sponge_aggrTree_rom_sound` (zero `-log₂ M` penalty across all
`M = t.verificationCount` verification nodes) with compiled-leaf VK pinning. -/
theorem compiledLeaf_monolithic_sponge_aggrTree_rom_sound
    {cfg : CompiledLeafConfig}
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {rootStmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTree sem batchClaim rootStmt)
    (hPin : CompiledLeafVkPinned cfg t)
    {Inst Msg Msg₂ : Type} {Chal : ℕ → Type} {D' T : Type}
    [DecidableEq (SpongeQuery (Inst × Msg) D' (HashQuery T D'))]
    [Fintype D'] [Nonempty D'] [∀ i, Fintype (Chal i)] [∀ i, Nonempty (Chal i)]
    {s₀ : D'} {r : Inst → ℕ} {rMax : ℕ} (hrMax : ∀ inst, r inst ≤ rMax)
    {doomed : Inst → ∀ i, Transcript Msg₂ Chal i → Prop}
    {ε : Inst → ℕ → ℝ} {εmax : ℝ}
    (hsound : MultiRbrSound r doomed ε)
    (hε : ∀ inst, ∀ i < r inst, ε inst i ≤ εmax) (h0 : 0 ≤ εmax)
    {stepDigestsOf : ℕ → Inst × Msg → List D'} {M_dig : ℕ} (hM3 : M_dig ≤ 3)
    (hM : ∀ i < rMax, ∀ im, (stepDigestsOf i im).length ≤ M_dig)
    {read : ℕ → Inst × Msg → (D' → Array CertiFri.Dimensions → ℕ → ℕ → Option (Array T)) → Msg₂}
    (hread : ∀ j im c c', (∀ root ∈ stepDigestsOf j im, c root = c' root) →
      read j im c = read j im c')
    {A B : Type}
    (adv : OracleComp (SpongeMerkleAnswer (Inst × Msg) Chal T D') A)
    {Q M_verif : ℕ} (hadv : adv.QueryBound Q)
    (verifyAll : A → OracleComp (SpongeMerkleAnswer (Inst × Msg) Chal T D') B)
    (hver : ∀ a, (verifyAll a).QueryBound M_verif)
    (NodeForges : B → Fin t.verificationCount →
      Log (SpongeMerkleAnswer (Inst × Msg) Chal T D') → Prop)
    (hExtract : ∀ b l', Outcome (adv.bind verifyAll) [] b l' →
      (∃ k : Fin t.verificationCount, NodeForges b k l') →
      ¬ HasBad (JointHit s₀ stepDigestsOf rMax) l' →
      ∃ (inst : Inst) (tr : Transcript Msg Chal (r inst)) (s : D'),
        doomed inst 0 .nil ∧
        SpongeSupports s₀ l' (tr.mapIdx fun _ m => (inst, m)) s ∧
        ¬ doomed inst (r inst)
            (tr.mapIdx fun j m => read j (inst, m) (spongeCommittedRow l'))) :
    prob (fun b l' => ∃ k : Fin t.verificationCount, NodeForges b k l')
        (adv.bind verifyAll) [] ≤
      ((Q + M_verif : ℕ) : ℝ) * εmax +
        3 * ((Q + M_verif : ℕ) : ℝ) ^ 2 / (2 * (Fintype.card D' : ℝ)) ∧
    AggrNodeHolds sem rootStmt ∧
    (t.HasTreeCollision ∨
      (∀ vp ∈ t.childProofs, ∃ proofBytes,
        verifyBatchBytes vp.vkBytes vp.claimsBytes proofBytes = true) ∧
      (∀ vp ∈ leafChildProofs t, ∀ claimDigest,
        cfg.matchesChildClaim claimDigest vp.claimsBytes →
        CompiledLeafAccepted cfg claimDigest)) := by
  obtain ⟨hRom, hHolds, hChild⟩ :=
    monolithic_sponge_aggrTree_rom_sound t hrMax hsound hε h0 hM3 hM hread adv hadv verifyAll
      hver NodeForges hExtract
  refine ⟨hRom, hHolds, ?_⟩
  rcases hChild with hCol | hAll
  · exact Or.inl hCol
  · refine Or.inr ⟨hAll, fun vp hvp claimDigest hcl => ?_⟩
    obtain ⟨proofBytes, hv⟩ := hAll vp (leafChildProofs_subset_childProofs t hvp)
    exact ⟨vp.vkBytes, vp.claimsBytes, proofBytes, hPin vp hvp, hcl, hv⟩

/-! ## 5. Compiled-Leaf 128-Bit Profile & Static VK Tensor-Cap Discharge -/

/-- Per-circuit worst-case PCS matrix column width across stage-1, stage-2, quotient (`3 * qDeg`),
and preprocessed rounds. -/
def circuitStaticMaxWidth (c : SysCircuit) : Nat :=
  max c.mainWidth (max c.stage2Width (max (3 * c.quotientDegree) c.preprocessedWidth))

/-- Static upper bound on `Fri.maxWidth (shardPcsShape sys p)` across ALL shard proofs `p`
of `sys` (independent of which circuits are active in `p`). -/
def compiledLeafStaticMaxWidth (sys : StarkSystem) : Nat :=
  sys.circuits.foldl (fun acc c => max acc (circuitStaticMaxWidth c))
    (circuitStaticMaxWidth default)

/-- Static upper bound on `Fri.maxOpeningsPerHeight sys.params.logBlowup (shardPcsShape sys p)`
across ALL shard proofs `p` with `p.active.size ≤ sys.circuits.size`:
each active circuit opens at most `2` (stage-1) + `2` (stage-2) + `1` (quotient) = `5` points,
plus at most `2` preprocessed points per circuit when `sys.preprocessedCommit` is present. -/
def compiledLeafStaticMaxOpenings (sys : StarkSystem) : Nat :=
  5 * sys.circuits.size +
    match sys.preprocessedCommit.bind fun cap => cap[0]? with
    | none => 0
    | some _ => 2 * sys.circuits.size

/-- Static VK tensor-challenge cap check (`kCol_static + kOpen_static ≤ 32`, matching
`CertiFri.Stark.defaultTensorChallengeCap`). Whenever a verifying key passes this one-time
static check, EVERY shard proof accepted by `verifyBatch` automatically satisfies
`shardTensorChallengeCapOk sys p = true` (`kCol + kOpen ≤ 32`) with ZERO runtime cap residual! -/
def compiledLeafStaticTensorCapOk (sys : StarkSystem) : Bool :=
  let kCol := Fri.tensorNumChallenges (compiledLeafStaticMaxWidth sys)
  let kOpen := Fri.tensorNumChallenges (compiledLeafStaticMaxOpenings sys)
  decide (kCol + kOpen ≤ 32)

/-- Static wire-format `u16` headroom check for a compiled leaf `StarkSystem`:
non-empty circuit table `< 2^16`, and per-circuit widths/node/zero counts `< 2^16`. -/
def compiledLeafWireU16Ok (sys : StarkSystem) : Bool :=
  0 < sys.circuits.size &&
  sys.circuits.size < 65536 &&
  sys.circuits.all fun c =>
    c.mainWidth < 65536 &&
    c.preprocessedWidth < 65536 &&
    c.stage2Width < 65536 &&
    c.nodes.size < 65536 &&
    c.zeros.size < 65536

private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hlo : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
    have hhi : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
    have hpow : 2 ^ Nat.log2 a < 2 ^ (Nat.log2 b + 1) :=
      Nat.lt_of_le_of_lt (Nat.le_trans hlo h) hhi
    have hlt : Nat.log2 a < Nat.log2 b + 1 :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
    omega

/-- `CertiFri.Fri.tensorNumChallenges` is monotone in the count argument. -/
theorem tensorNumChallenges_mono {a b : Nat} (h : a ≤ b) :
    Fri.tensorNumChallenges a ≤ Fri.tensorNumChallenges b := by
  unfold Fri.tensorNumChallenges
  by_cases ha : a ≤ 1
  · simp [ha]
  · have hb : ¬ b ≤ 1 := by omega
    simp only [ha, hb, ↓reduceIte]
    exact Nat.add_le_add_right (nat_log2_mono (by omega)) 1

private theorem foldr_max_le {α : Type} (f : α → Nat) :
    ∀ (l : List α) (m : Nat), (∀ a ∈ l, f a ≤ m) → (l.map f).foldr max 0 ≤ m
  | [], _, _ => Nat.zero_le _
  | a :: rest, m, h => by
    rw [List.map_cons, List.foldr_cons]
    exact Nat.max_le.mpr ⟨h a List.mem_cons_self,
      foldr_max_le f rest m (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

private theorem foldl_max_ge_init {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat), init ≤ l.foldl (fun acc a => max acc (f a)) init
  | [], _ => Nat.le_refl _
  | a :: rest, init =>
    Nat.le_trans (Nat.le_max_left init (f a))
      (foldl_max_ge_init f rest (max init (f a)))

private theorem foldl_max_ge_mem {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat) (a : α), a ∈ l →
      f a ≤ l.foldl (fun acc x => max acc (f x)) init
  | [], _, _, h => nomatch h
  | b :: rest, init, a, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right init (f a)) (foldl_max_ge_init f rest _)
    · exact foldl_max_ge_mem f rest (max init (f b)) a hmem

private theorem circuitStaticMaxWidth_getD_le (sys : StarkSystem) (ci : Nat) :
    circuitStaticMaxWidth (sys.circuits.getD ci default) ≤ compiledLeafStaticMaxWidth sys := by
  unfold compiledLeafStaticMaxWidth
  rw [← Array.foldl_toList]
  by_cases hlt : ci < sys.circuits.size
  · have hget : sys.circuits.getD ci default = sys.circuits[ci] := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    rw [hget]
    exact foldl_max_ge_mem circuitStaticMaxWidth sys.circuits.toList
      (circuitStaticMaxWidth default) sys.circuits[ci] (Array.getElem_mem_toList hlt)
  · have hget : sys.circuits.getD ci default = default := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hlt)]
    rw [hget]
    exact foldl_max_ge_init circuitStaticMaxWidth sys.circuits.toList (circuitStaticMaxWidth default)

/-- Unconditional width bound: for EVERY shard proof `p`, `Fri.maxWidth (shardPcsShape sys p)`
is bounded above by the static VK bound `compiledLeafStaticMaxWidth sys`. -/
theorem fri_maxWidth_shardPcsShape_le (sys : StarkSystem) (p : ShardProof) :
    Fri.maxWidth (shardPcsShape sys p) ≤ compiledLeafStaticMaxWidth sys := by
  unfold Fri.maxWidth
  apply foldr_max_le
  intro m hm
  unfold shardPcsShape at hm
  dsimp only at hm
  have hbound : ∀ (ci : Nat),
      let c := sys.circuits.getD ci default
      c.mainWidth ≤ compiledLeafStaticMaxWidth sys ∧
      c.stage2Width ≤ compiledLeafStaticMaxWidth sys ∧
      3 * c.quotientDegree ≤ compiledLeafStaticMaxWidth sys ∧
      c.preprocessedWidth ≤ compiledLeafStaticMaxWidth sys := by
    intro ci
    have hle := circuitStaticMaxWidth_getD_le sys ci
    unfold circuitStaticMaxWidth at hle
    exact ⟨Nat.le_trans (Nat.le_max_left ..) hle,
      Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) hle,
      Nat.le_trans (Nat.le_trans (Nat.le_max_left ..)
        (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))) hle,
      Nat.le_trans (Nat.le_trans (Nat.le_max_right ..)
        (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))) hle⟩
  cases hprep : sys.preprocessedCommit.bind fun cap => cap[0]? with
  | none =>
    rw [hprep] at hm
    simp only [List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at hm
    obtain ⟨mats, hmat, hmIn⟩ := hm
    rcases hmat with rfl | rfl | rfl
    · simp only [List.mem_map] at hmIn
      obtain ⟨⟨ci, _⟩, _, rfl⟩ := hmIn
      exact (hbound ci).1
    · simp only [List.mem_map] at hmIn
      obtain ⟨⟨ci, _⟩, _, rfl⟩ := hmIn
      exact (hbound ci).2.1
    · simp only [List.mem_map] at hmIn
      obtain ⟨⟨ci, _⟩, _, rfl⟩ := hmIn
      exact (hbound ci).2.2.1
  | some _ =>
    rw [hprep] at hm
    simp only [List.mem_flatten, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    obtain ⟨mats, hmat, hmIn⟩ := hm
    rcases hmat with rfl | rfl | rfl | rfl
    · simp only [List.mem_map] at hmIn
      obtain ⟨⟨ci, _⟩, _, rfl⟩ := hmIn
      exact (hbound ci).1
    · simp only [List.mem_map] at hmIn
      obtain ⟨⟨ci, _⟩, _, rfl⟩ := hmIn
      exact (hbound ci).2.1
    · simp only [List.mem_map] at hmIn
      obtain ⟨⟨ci, _⟩, _, rfl⟩ := hmIn
      exact (hbound ci).2.2.1
    · obtain ⟨ci, _, hsome⟩ := List.mem_filterMap.mp hmIn
      split at hsome
      · cases hsome
      · cases hidx : ((activeCircuitIndices p.active).toList.idxOf? ci) with
        | none =>
          rw [hidx] at hsome
          cases hsome
          exact (hbound ci).2.2.2
        | some _ =>
          rw [hidx] at hsome
          cases hsome
          exact (hbound ci).2.2.2

private theorem fri_maxOpeningsPerHeight_le_pointRefs_length (logBlowup : Nat)
    (shape : Fri.ClaimShape) :
    Fri.maxOpeningsPerHeight logBlowup shape ≤ (Fri.pointRefs logBlowup shape).length := by
  unfold Fri.maxOpeningsPerHeight
  apply foldr_max_le
  intro _ _
  exact List.length_filter_le _ _

private theorem zipIdx_map_fst {α β : Type} (f : α → β) :
    ∀ (l : List α) (k : Nat), ((l.zipIdx k).map fun p => f p.1) = l.map f
  | [], _ => rfl
  | a :: rest, k => by
    simp only [List.zipIdx_cons, List.map_cons]
    rw [zipIdx_map_fst f rest (k + 1)]

private theorem pointRefs_length_eq (logBlowup : Nat) (shape : Fri.ClaimShape) :
    (Fri.pointRefs logBlowup shape).length =
      (shape.map fun mats => (mats.map (·.numPoints)).sum).sum := by
  unfold Fri.pointRefs
  rw [List.length_flatMap]
  congr 1
  have hinner : ∀ (p : List Fri.MatrixShape × Nat),
      (p.1.zipIdx.flatMap fun (m, matrix) =>
        List.replicate m.numPoints
          (⟨p.2, matrix, m.logDegree + logBlowup, m.width⟩ : Fri.PointRef)).length =
        (p.1.map (·.numPoints)).sum := by
    intro ⟨mats, batch⟩
    rw [List.length_flatMap]
    congr 1
    simpa [List.length_replicate] using zipIdx_map_fst (fun m : Fri.MatrixShape => m.numPoints) mats 0
  have hmap : (shape.zipIdx.map fun p =>
      (p.1.zipIdx.flatMap fun (m, matrix) =>
        List.replicate m.numPoints
          (⟨p.2, matrix, m.logDegree + logBlowup, m.width⟩ : Fri.PointRef)).length) =
      (shape.zipIdx.map fun p => (p.1.map (·.numPoints)).sum) :=
    List.map_congr_left (fun p _ => hinner p)
  rw [hmap]
  exact zipIdx_map_fst (fun mats : List Fri.MatrixShape => (mats.map (·.numPoints)).sum) shape 0

private theorem list_sum_map_le_mul {α : Type} (f : α → Nat) (k : Nat) :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ k) → (l.map f).sum ≤ k * l.length
  | [], _ => by simp
  | a :: rest, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have ha : f a ≤ k := h a List.mem_cons_self
    have hr : (rest.map f).sum ≤ k * rest.length :=
      list_sum_map_le_mul f k rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem length_filterMap_le {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (l.filterMap f).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: rest => by
    simp only [List.filterMap_cons, List.length_cons]
    cases f a with
    | none => exact Nat.le_trans (length_filterMap_le f rest) (Nat.le_succ _)
    | some _ =>
      simp only [List.length_cons]
      exact Nat.succ_le_succ (length_filterMap_le f rest)

private theorem activeCircuitIndices_size_le (active : Array Bool) :
    (activeCircuitIndices active).size ≤ active.size := by
  rw [activeCircuitIndices_size_eq]
  unfold CertiFri.Stark.activeIndices
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])

private theorem sum_numPoints_map_le {α : Type} (f : α → Fri.MatrixShape) (k : Nat)
    (l : List α) (h : ∀ a, (f a).numPoints ≤ k) :
    ((l.map f).map Fri.MatrixShape.numPoints).sum ≤ k * l.length := by
  refine Nat.le_trans (list_sum_map_le_mul Fri.MatrixShape.numPoints k (l.map f) ?_) ?_
  · intro m hm
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    exact h a
  · rw [List.length_map]

/-- Static opening-count bound: for every shard proof `p` with `p.active.size ≤ sys.circuits.size`,
`Fri.maxOpeningsPerHeight sys.params.logBlowup (shardPcsShape sys p)` is bounded above by
`compiledLeafStaticMaxOpenings sys`. -/
theorem fri_maxOpeningsPerHeight_shardPcsShape_le (sys : StarkSystem) (p : ShardProof)
    (hact : p.active.size ≤ sys.circuits.size) :
    Fri.maxOpeningsPerHeight sys.params.logBlowup (shardPcsShape sys p) ≤
      compiledLeafStaticMaxOpenings sys := by
  refine Nat.le_trans (fri_maxOpeningsPerHeight_le_pointRefs_length _ _) ?_
  rw [pointRefs_length_eq]
  have hactLen : (activeCircuitIndices p.active).toList.zipIdx.length ≤ sys.circuits.size := by
    rw [List.length_zipIdx, Array.length_toList]
    exact Nat.le_trans (activeCircuitIndices_size_le p.active) hact
  unfold shardPcsShape compiledLeafStaticMaxOpenings
  dsimp only
  cases hprep : sys.preprocessedCommit.bind fun cap => cap[0]? with
  | none =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    refine Nat.le_trans
      (Nat.add_le_add
        (Nat.le_trans (sum_numPoints_map_le _ 2 _ fun ⟨_, _⟩ => Nat.le_refl 2)
          (Nat.mul_le_mul_left 2 hactLen))
        (Nat.add_le_add
          (Nat.le_trans (sum_numPoints_map_le _ 2 _ fun ⟨_, _⟩ => Nat.le_refl 2)
            (Nat.mul_le_mul_left 2 hactLen))
          (Nat.add_le_add
            (Nat.le_trans (sum_numPoints_map_le _ 1 _ fun ⟨_, _⟩ => Nat.le_refl 1)
              (Nat.mul_le_mul_left 1 hactLen))
            (Nat.le_refl 0)))) ?_
    omega
  | some _ =>
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    refine Nat.le_trans
      (Nat.add_le_add
        (Nat.le_trans (sum_numPoints_map_le _ 2 _ fun ⟨_, _⟩ => Nat.le_refl 2)
          (Nat.mul_le_mul_left 2 hactLen))
        (Nat.add_le_add
          (Nat.le_trans (sum_numPoints_map_le _ 2 _ fun ⟨_, _⟩ => Nat.le_refl 2)
            (Nat.mul_le_mul_left 2 hactLen))
          (Nat.add_le_add
            (Nat.le_trans (sum_numPoints_map_le _ 1 _ fun ⟨_, _⟩ => Nat.le_refl 1)
              (Nat.mul_le_mul_left 1 hactLen))
            (Nat.add_le_add (b := 2 * sys.circuits.size) ?_ (Nat.le_refl 0))))) ?_
    · refine Nat.le_trans (list_sum_map_le_mul Fri.MatrixShape.numPoints 2 _ ?_) ?_
      · intro m hm
        obtain ⟨ci, _, hsome⟩ := List.mem_filterMap.mp hm
        split at hsome
        · cases hsome
        · cases hidx : ((activeCircuitIndices p.active).toList.idxOf? ci) with
          | none =>
            rw [hidx] at hsome
            cases hsome
            exact Nat.le_succ 1
          | some _ =>
            rw [hidx] at hsome
            cases hsome
            exact Nat.le_refl 2
      · refine Nat.mul_le_mul_left 2 (Nat.le_trans (length_filterMap_le _ _) ?_)
        rw [List.length_range]
    · omega

/-- **Static-to-Dynamic Tensor-Cap Discharge (`shardTensorChallengeCapOk_of_staticTensorCap`):**
If a verifying key `sys` passes the static tensor-cap check `compiledLeafStaticTensorCapOk sys = true`,
then EVERY shard proof `p` with `p.active.size ≤ sys.circuits.size` automatically satisfies the
per-shard Tier-2 tensor challenge cap `shardTensorChallengeCapOk sys p = true` (`kCol + kOpen ≤ 32`)! -/
theorem shardTensorChallengeCapOk_of_staticTensorCap {sys : StarkSystem} {p : ShardProof}
    (hstat : compiledLeafStaticTensorCapOk sys = true)
    (hact : p.active.size ≤ sys.circuits.size) :
    shardTensorChallengeCapOk sys p = true := by
  unfold compiledLeafStaticTensorCapOk at hstat
  unfold shardTensorChallengeCapOk
  simp only [decide_eq_true_eq] at hstat ⊢
  have hcol := tensorNumChallenges_mono (fri_maxWidth_shardPcsShape_le sys p)
  have hopen := tensorNumChallenges_mono (fri_maxOpeningsPerHeight_shardPcsShape_le sys p hact)
  omega

private theorem option_bind_eq_some_cl {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : (o >>= f) = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem ite_none_bind_eq_some_cl {c : Prop} [Decidable c] {α β : Type} {f : α → Option β}
    {rest : Option β} {r : β} (h : (if c then (none : Option α) >>= f else rest) = some r) :
    ¬ c ∧ rest = some r := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem ite_false_eq_true_cl {c : Prop} [Decidable c] {rest : Bool}
    (h : (if c then false else rest) = true) : ¬ c ∧ rest = true := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem verifyShardWithOpts_active_size {sys : StarkSystem} {hdr : ShardHeader}
    {s : Nat} {p : ShardProof} {bs : ChallengerState} {beta gamma r : EF}
    (hv : verifyShardWithOpts sys hdr s p bs beta gamma false = some r) :
    p.active.size = sys.circuits.size := by
  unfold verifyShardWithOpts at hv
  dsimp only at hv
  obtain ⟨_, hv⟩ := ite_none_bind_eq_some_cl hv
  obtain ⟨_, hv⟩ := ite_none_bind_eq_some_cl hv
  obtain ⟨⟨_, zeta, _⟩, _, hv⟩ := option_bind_eq_some_cl hv
  obtain ⟨_, hv⟩ := ite_none_bind_eq_some_cl hv
  obtain ⟨⟨_, _, _, _⟩, hpcsIn, _⟩ := option_bind_eq_some_cl hv
  exact (buildPcsInputsWithOpts?_spec hpcsIn).active_size

/-- Every shard proof accepted inside `verifyBatch sys batch maxLogDeg = some claims` has
exact active-mask length `p.active.size = sys.circuits.size`. -/
theorem verifyBatch_active_size {sys : StarkSystem} {batch : BatchProof}
    {maxLogDeg : Nat} {claims : Array (Array F)}
    (hv : verifyBatch sys batch maxLogDeg = some claims) :
    ∀ p ∈ batch.proofs, p.active.size = sys.circuits.size := by
  unfold verifyBatch verifyBatchWithFloor at hv
  dsimp only at hv
  obtain ⟨hpre', hv⟩ := ite_none_bind_eq_some_cl hv
  obtain ⟨⟨bs, beta, gamma⟩, _, hv⟩ := option_bind_eq_some_cl hv
  obtain ⟨_, _, hv⟩ := option_bind_eq_some_cl hv
  obtain ⟨_, hloop, _⟩ := option_bind_eq_some_cl hv
  have hpre : validatePreambleWithFloor sys batch maxLogDeg false false = true := by
    cases hb : validatePreambleWithFloor sys batch maxLogDeg false false
    · exact absurd (by simp [hb]) hpre'
    · rfl
  have hPH : batch.proofs.size = batch.preamble.headers.size := by
    unfold validatePreambleWithFloor at hpre
    obtain ⟨_, hpre⟩ := ite_false_eq_true_cl hpre
    obtain ⟨_, hpre⟩ := ite_false_eq_true_cl hpre
    obtain ⟨h3, _⟩ := ite_false_eq_true_cl hpre
    by_contra hne
    exact h3 (by simp [bne, hne])
  rw [forIn_range_eq_list_range_vr] at hloop
  obtain ⟨_, _, _, hR⟩ := forIn_option_trajectory
    (fun (_ : EF × Array (Array F)) (s : Nat) (_ : EF × Array (Array F)) =>
      ∃ hdr prf res,
        batch.preamble.headers[s]? = some hdr ∧
        batch.proofs[s]? = some prf ∧
        verifyShardWithOpts sys hdr s prf bs beta gamma false = some res)
    _ _ _ _ hloop (by
      intro s acc r hb
      split at hb
      · rename_i hdr hhdr
        split at hb
        · rename_i prf hprf
          obtain ⟨res, hres, hb⟩ := option_bind_eq_some_cl hb
          exact ⟨_, (Option.some.inj hb).symm, hdr, prf, res, hhdr, hprf, hres⟩
        · obtain ⟨_, hn, _⟩ := option_bind_eq_some_cl hb
          cases hn
      · obtain ⟨_, hn, _⟩ := option_bind_eq_some_cl hb
        cases hn)
  intro p hp
  rw [Array.mem_iff_getElem] at hp
  obtain ⟨s, hs, rfl⟩ := hp
  have hsH : s < batch.preamble.headers.size := by omega
  have hRs := hR s (by simpa using hsH)
  simp only [List.getElem_range] at hRs
  obtain ⟨_, prf, _, _, hprf, hvShard⟩ := hRs
  have hget : batch.proofs[s]? = some batch.proofs[s] := Array.getElem?_eq_getElem hs
  rw [hget] at hprf
  cases hprf
  exact verifyShardWithOpts_active_size hvShard

/-- **Zero-Residual Batch Refinement via Static VK Tensor Cap
(`verifyBatch_refines_verifyBatchTensor_of_staticTensorCap`):**
When a verifying key `sys` passes the static tensor-cap check `compiledLeafStaticTensorCapOk sys = true`,
native `verifyBatch` acceptance directly implies `CertiFri.Stark.verifyBatchTensor = true` with
**ZERO** per-shard cap residual! -/
theorem verifyBatch_refines_verifyBatchTensor_of_staticTensorCap
    {sys : StarkSystem} {batch : BatchProof} {maxLogDeg : Nat} {claims : Array (Array F)}
    (hstat : compiledLeafStaticTensorCapOk sys = true)
    (hv : verifyBatch sys batch maxLogDeg = some claims) :
    CertiFri.Stark.verifyBatchTensor (prunedMmcs (baseHasherSep .v6Batch))
      (prunedMmcs (ext3HasherSep .v6Batch)) challenger3V6Batch (v6BatchInit sys)
      sys.toCertiFri batch.toCertiFri = true :=
  verifyBatch_refines_verifyBatchTensor hv fun p hp =>
    shardTensorChallengeCapOk_of_staticTensorCap hstat
      (Nat.le_of_eq (verifyBatch_active_size hv p hp))

/-- **Zero-Residual Byte-Level Refinement via Static VK Tensor Cap
(`verifyBatchBytes_refines_verifyBatchTensor_of_staticTensorCap`):**
Upgrades `verifyBatchBytes = true` (the exact predicate emitted by `aggregated_root_sound*`)
directly to `CertiFri.Stark.verifyBatchTensor = true` whenever the decoded VK satisfies
`compiledLeafStaticTensorCapOk sys = true`. -/
theorem verifyBatchBytes_refines_verifyBatchTensor_of_staticTensorCap
    {vkBytes claimsBytes proofBytes : ByteArray} {maxLogDeg? : Option Nat} {sys : StarkSystem}
    (hvk : StarkSystem.fromBytes vkBytes = .ok sys)
    (hstat : compiledLeafStaticTensorCapOk sys = true)
    (hv : verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true) :
    ∃ batch expected found,
      decodeClaims claimsBytes = .ok expected ∧
      BatchProof.fromBytes proofBytes = .ok batch ∧
      verifyBatch sys batch (maxLogDeg?.getD (32 - sys.params.logBlowup)) = some found ∧
      (found == expected) = true ∧
      CertiFri.Stark.verifyBatchTensor (prunedMmcs (baseHasherSep .v6Batch))
        (prunedMmcs (ext3HasherSep .v6Batch)) challenger3V6Batch (v6BatchInit sys)
        sys.toCertiFri batch.toCertiFri = true := by
  obtain ⟨sys', batch, expected, found, hvk', hcl, hb, hvb, heq, href⟩ :=
    verifyBatchBytes_refines_verifyBatchTensor hv
  rw [hvk] at hvk'
  cases hvk'
  exact ⟨batch, expected, found, hcl, hb, hvb, heq,
    href fun p hp => shardTensorChallengeCapOk_of_staticTensorCap hstat
      (Nat.le_of_eq (verifyBatch_active_size hvb p hp))⟩

/-- **Tree-Wide Child Proof Upgrade to `CertiFri.Stark.verifyBatchTensor`:**
Whenever every child proof's VK in an `AcceptedAggrTree` decodes to a `StarkSystem` satisfying
`compiledLeafStaticTensorCapOk`, collision-free acceptance upgrades EVERY child proof in
`t.childProofs` directly to `CertiFri.Stark.verifyBatchTensor = true` with zero per-shard cap
residual! -/
theorem compiledLeaf_tree_children_refine_verifyBatchTensor
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTree sem batchClaim stmt)
    (hCapAll : ∀ vp ∈ t.childProofs,
      ∃ sys, StarkSystem.fromBytes vp.vkBytes = .ok sys ∧ compiledLeafStaticTensorCapOk sys = true) :
    t.HasTreeCollision ∨
      ∀ vp ∈ t.childProofs, ∃ sys batch expected found,
        StarkSystem.fromBytes vp.vkBytes = .ok sys ∧
        decodeClaims vp.claimsBytes = .ok expected ∧
        verifyBatch sys batch (32 - sys.params.logBlowup) = some found ∧
        (found == expected) = true ∧
        CertiFri.Stark.verifyBatchTensor (prunedMmcs (baseHasherSep .v6Batch))
          (prunedMmcs (ext3HasherSep .v6Batch)) challenger3V6Batch (v6BatchInit sys)
          sys.toCertiFri batch.toCertiFri = true := by
  obtain ⟨_, hChildOk⟩ := acceptedAggrTree_refines_derivation19 t
  rcases hChildOk with hCol | hAll
  · exact Or.inl hCol
  · refine Or.inr fun vp hvp => ?_
    obtain ⟨proofBytes, hv⟩ := hAll vp hvp
    obtain ⟨sys, hvk, hstat⟩ := hCapAll vp hvp
    obtain ⟨batch, expected, found, hcl, _, hvb, heq, htensor⟩ :=
      verifyBatchBytes_refines_verifyBatchTensor_of_staticTensorCap hvk hstat hv
    exact ⟨sys, batch, expected, found, hvk, hcl, hvb, heq, htensor⟩

/-- **Compiled-Leaf 128-Bit Classical Production Cap Check (`CompiledLeafClassical128CapCheck`):**
Matches the production 128-bit classical profile (`Fp^3`, protocol `v6`, 32-byte `BLAKE3-256`,
128-bit UD or finite-`m` Johnson query floor) together with `checkSystem`, static tensor-cap
discharge (`compiledLeafStaticTensorCapOk`), and `u16` wire headroom (`compiledLeafWireU16Ok`). -/
def CompiledLeafClassical128CapCheck (extensionDegree protocolVersion digestBytes : Nat)
    (sys : StarkSystem) (requireUd : Bool) : Prop :=
  Aiur.extensionDegreeV6 ≤ extensionDegree ∧
  Aiur.protocolVersionV6 ≤ protocolVersion ∧
  digestBytesBlake3_256 ≤ digestBytes ∧
  SecurityEnvelopeOk sys.params ∧
  (if requireUd then
    minSecurity128Millibits ≤
      udQueryMillibits sys.params.logBlowup sys.params.numQueries sys.params.queryPowBits
  else
    minSecurity128Millibits ≤
      Aiur.johnsonMillibits (toAiurParams sys.params).1 (toAiurParams sys.params).2) ∧
  checkSystem sys = true ∧
  compiledLeafStaticTensorCapOk sys = true ∧
  compiledLeafWireU16Ok sys = true

/-- **Compiled-Leaf 128-Bit 64-Byte Profile & Static Shape-Cap Kernel Checker
(`CompiledLeaf128CapCheck`):**
Mirrors `Ix.Cert.Aggr.Security128.SecurityEnvelope128Ok` (64-byte `BLAKE2b-512` profile)
combined with full `checkSystem`, static VK tensor-challenge cap (`compiledLeafStaticTensorCapOk`),
and `u16` wire-format headroom (`compiledLeafWireU16Ok`). -/
def CompiledLeaf128CapCheck (extensionDegree protocolVersion digestBytes : Nat)
    (sys : StarkSystem) (requireUd : Bool) : Prop :=
  SecurityEnvelope128Ok extensionDegree protocolVersion digestBytes sys.params requireUd ∧
  checkSystem sys = true ∧
  compiledLeafStaticTensorCapOk sys = true ∧
  compiledLeafWireU16Ok sys = true

/-- Every compiled leaf passing the 64-byte `CompiledLeaf128CapCheck` strictly satisfies the
32-byte production classical `CompiledLeafClassical128CapCheck`. -/
theorem compiledLeaf128CapCheck_implies_classical {ext ver dig : Nat} {sys : StarkSystem}
    {reqUd : Bool} (h : CompiledLeaf128CapCheck ext ver dig sys reqUd) :
    CompiledLeafClassical128CapCheck ext ver dig sys reqUd := by
  rcases h with ⟨⟨hext, hver, hdig, hv5, h128⟩, hsys, hcap, hu16⟩
  exact ⟨hext, hver, Nat.le_trans (by decide : digestBytesBlake3_256 ≤ digestBytesBlake2b512) hdig,
    hv5, h128, hsys, hcap, hu16⟩

/-- **Combined Soundness of `CompiledLeaf128CapCheck` (`compiledLeaf128CapCheck_sound`):**
Any compiled leaf `StarkSystem` passing `CompiledLeaf128CapCheck` satisfies:
1. Full 128-bit `SecurityEnvelopeOk` and `Security128Profile`;
2. Canonical `vkDigest` + per-circuit `Topological`, `checkLookupsPlain`, `LookupsPlain`, and
   `quotientDegree ≤ 2 ^ sys.params.logBlowup`;
3. Zero-residual refinement of EVERY accepted `verifyBatch` proof directly to
   `CertiFri.Stark.verifyBatchTensor = true`! -/
theorem compiledLeaf128CapCheck_sound {ext ver dig : Nat} {sys : StarkSystem} {reqUd : Bool}
    (h : CompiledLeaf128CapCheck ext ver dig sys reqUd) :
    SecurityEnvelopeOk sys.params ∧
    Security128Profile ext ver dig sys.params reqUd ∧
    sys.vkDigest = computeVkDigest sys.circuits ∧
    (∀ c ∈ sys.circuits,
      c.Topological ∧ checkLookupsPlain c = true ∧ c.LookupsPlain ∧
        c.quotientDegree ≤ 2 ^ sys.params.logBlowup) ∧
    (∀ (batch : BatchProof) (maxLogDeg : Nat) (claims : Array (Array F)),
      verifyBatch sys batch maxLogDeg = some claims →
      CertiFri.Stark.verifyBatchTensor (prunedMmcs (baseHasherSep .v6Batch))
        (prunedMmcs (ext3HasherSep .v6Batch)) challenger3V6Batch (v6BatchInit sys)
        sys.toCertiFri batch.toCertiFri = true) := by
  rcases h with ⟨henv, hsys, hcap, _⟩
  obtain ⟨hvk, hcircs⟩ := checkSystem_sound hsys
  exact ⟨securityEnvelope128Ok_implies_v5 henv, (securityEnvelope128Ok_iff_profile ..).mp henv,
    hvk, hcircs, fun _ _ _ hv => verifyBatch_refines_verifyBatchTensor_of_staticTensorCap hcap hv⟩

/-- Companion soundness theorem for the 32-byte production classical profile
(`CompiledLeafClassical128CapCheck`). -/
theorem compiledLeafClassical128CapCheck_sound {ext ver dig : Nat} {sys : StarkSystem}
    {reqUd : Bool} (h : CompiledLeafClassical128CapCheck ext ver dig sys reqUd) :
    SecurityEnvelopeOk sys.params ∧
    sys.vkDigest = computeVkDigest sys.circuits ∧
    (∀ c ∈ sys.circuits,
      c.Topological ∧ checkLookupsPlain c = true ∧ c.LookupsPlain ∧
        c.quotientDegree ≤ 2 ^ sys.params.logBlowup) ∧
    (∀ (batch : BatchProof) (maxLogDeg : Nat) (claims : Array (Array F)),
      verifyBatch sys batch maxLogDeg = some claims →
      CertiFri.Stark.verifyBatchTensor (prunedMmcs (baseHasherSep .v6Batch))
        (prunedMmcs (ext3HasherSep .v6Batch)) challenger3V6Batch (v6BatchInit sys)
        sys.toCertiFri batch.toCertiFri = true) := by
  rcases h with ⟨_, _, _, hv5, _, hsys, hcap, _⟩
  obtain ⟨hvk, hcircs⟩ := checkSystem_sound hsys
  exact ⟨hv5, hvk, hcircs,
    fun _ _ _ hv => verifyBatch_refines_verifyBatchTensor_of_staticTensorCap hcap hv⟩

/-! ## 6. Constructive Positive & Negative Controls -/

/-- Minimal well-formed compiled-leaf `SysCircuit` (`mainWidth = 4`, degree `1`, 0 lookups,
topological, plain lookups, respects `logBlowup ≥ 1`). -/
def sampleCompiledLeafCircuit : SysCircuit :=
  { mainWidth := 4
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 1
    lookupGroupSize := 1
    lookupPrefixLen := 0
    nodes := #[.var .main .current 0]
    zeros := #[0]
    lookups := #[] }

/-- Minimal valid compiled-leaf `StarkSystem` parameterized by `StarkParams`. -/
def mkSampleCompiledLeafSystem (params : StarkParams) : StarkSystem :=
  let cs := #[sampleCompiledLeafCircuit]
  { vkDigest := computeVkDigest cs
    params := params
    circuits := cs
    preprocessedCommit := none
    preprocessedIndices := #[none] }

/-- Oversized-width circuit (`mainWidth = 2 ^ 31`, yielding `kCol = 31`, `kOpen = 3`,
`kCol + kOpen = 34 > 32`) used as a negative control for `compiledLeafStaticTensorCapOk`. -/
def oversizedWidthCircuit : SysCircuit :=
  { sampleCompiledLeafCircuit with mainWidth := 2 ^ 31 }

/-- Oversized-width system rejected by `compiledLeafStaticTensorCapOk` (`31 + 3 = 34 > 32`). -/
def oversizedWidthSystem : StarkSystem :=
  let cs := #[oversizedWidthCircuit]
  { vkDigest := computeVkDigest cs
    params := v6Johnson128Params
    circuits := cs
    preprocessedCommit := none
    preprocessedIndices := #[none] }

/-- Degree-overflow circuit (`maxConstraintDegree = 6` → `quotientDegree = 8 > 4 = 2 ^ 2`)
used as a negative control for `checkSystem` / `CompiledLeaf128CapCheck`. -/
def degreeOverflowCircuit : SysCircuit :=
  { mainWidth := 4
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 6
    lookupGroupSize := 1
    lookupPrefixLen := 0
    nodes := #[.var .main .current 0, .mul 0 0, .mul 1 1, .mul 2 1]
    zeros := #[3]
    lookups := #[] }

/-- Degree-overflow system at `logBlowup = 2` (`quotientDegree = 8 > 2 ^ 2 = 4`). -/
def degreeOverflowSystem : StarkSystem :=
  let cs := #[degreeOverflowCircuit]
  { vkDigest := computeVkDigest cs
    params := v6Johnson128Params
    circuits := cs
    preprocessedCommit := none
    preprocessedIndices := #[none] }

/-- Kernel-proved circuit-level invariants of `sampleCompiledLeafCircuit`:
topological order, `checkLookupsPlain`, `LookupsPlain`, and blowup budget `quotientDegree ≤ 2^2`. -/
theorem sampleCompiledLeafCircuit_invariants :
    checkTopological sampleCompiledLeafCircuit.nodes = true ∧
    sampleCompiledLeafCircuit.Topological ∧
    checkLookupsPlain sampleCompiledLeafCircuit = true ∧
    sampleCompiledLeafCircuit.LookupsPlain ∧
    sampleCompiledLeafCircuit.quotientDegree ≤ 2 ^ 2 := by
  have htopo : checkTopological sampleCompiledLeafCircuit.nodes = true := by
    unfold checkTopological
    rw [allRange_eq_true_iff]
    intro i _ hi
    have hi0 : i = 0 := by simp [sampleCompiledLeafCircuit] at hi; omega
    subst hi0
    rfl
  have hlp : checkLookupsPlain sampleCompiledLeafCircuit = true := by
    unfold checkLookupsPlain
    simp only [Bool.and_eq_true, decide_eq_true_eq, sampleCompiledLeafCircuit,
      Array.size_singleton, Nat.zero_le, true_and]
    refine ⟨(allRange_eq_true_iff 0 0 _).mpr (fun _ _ h => absurd h (Nat.not_lt_zero _)), ?_⟩
    rw [Array.all_eq_true]
    intro _ hi
    simp at hi
  exact ⟨htopo, checkTopological_sound htopo, hlp, checkLookupsPlain_sound hlp, by decide⟩

private theorem compiledLeafWireU16Ok_sample (params : StarkParams) :
    compiledLeafWireU16Ok (mkSampleCompiledLeafSystem params) = true := by
  unfold compiledLeafWireU16Ok mkSampleCompiledLeafSystem
  simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true]
  refine ⟨⟨by decide, by decide⟩, fun i hi => ?_⟩
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  simp only [Array.getElem_singleton]
  decide

/-- **Positive Control:** `mkSampleCompiledLeafSystem` passes ALL static 128-bit profile,
parameter-floor, static tensor-cap (`kCol + kOpen ≤ 32`), `u16` wire headroom, and per-circuit
`Topological`/`LookupsPlain`/blowup invariants under BOTH `v6Ud160Params` (UD 128-bit) and
`v6Johnson128Params` (Johnson 128-bit, 64B and 32B classical), and upgrades to full
`CompiledLeaf128CapCheck` / `CompiledLeafClassical128CapCheck` on `checkSystem = true`
(also verified by executable `#guard` below). -/
theorem posControl_compiledLeaf128CapCheck_ok :
    (SecurityEnvelope128Ok 3 6 64 (mkSampleCompiledLeafSystem v6Ud160Params).params true ∧
      checkParams (mkSampleCompiledLeafSystem v6Ud160Params).params = true ∧
      compiledLeafStaticTensorCapOk (mkSampleCompiledLeafSystem v6Ud160Params) = true ∧
      compiledLeafWireU16Ok (mkSampleCompiledLeafSystem v6Ud160Params) = true) ∧
    (SecurityEnvelope128Ok 3 6 64 (mkSampleCompiledLeafSystem v6Johnson128Params).params false ∧
      checkParams (mkSampleCompiledLeafSystem v6Johnson128Params).params = true ∧
      compiledLeafStaticTensorCapOk (mkSampleCompiledLeafSystem v6Johnson128Params) = true ∧
      compiledLeafWireU16Ok (mkSampleCompiledLeafSystem v6Johnson128Params) = true) ∧
    (checkSystem (mkSampleCompiledLeafSystem v6Ud160Params) = true →
      CompiledLeaf128CapCheck 3 6 64 (mkSampleCompiledLeafSystem v6Ud160Params) true) ∧
    (checkSystem (mkSampleCompiledLeafSystem v6Johnson128Params) = true →
      CompiledLeaf128CapCheck 3 6 64 (mkSampleCompiledLeafSystem v6Johnson128Params) false ∧
      CompiledLeafClassical128CapCheck 3 6 32 (mkSampleCompiledLeafSystem v6Johnson128Params) false) := by
  obtain ⟨hUd, _, hJ128⟩ := v6_shape17_envelopes_ok
  have hParUd : checkParams (mkSampleCompiledLeafSystem v6Ud160Params).params = true := by decide
  have hCapUd : compiledLeafStaticTensorCapOk (mkSampleCompiledLeafSystem v6Ud160Params) = true := by
    decide
  have hU16Ud : compiledLeafWireU16Ok (mkSampleCompiledLeafSystem v6Ud160Params) = true :=
    compiledLeafWireU16Ok_sample v6Ud160Params
  have hParJ : checkParams (mkSampleCompiledLeafSystem v6Johnson128Params).params = true := by decide
  have hCapJ : compiledLeafStaticTensorCapOk (mkSampleCompiledLeafSystem v6Johnson128Params) = true := by
    decide
  have hU16J : compiledLeafWireU16Ok (mkSampleCompiledLeafSystem v6Johnson128Params) = true :=
    compiledLeafWireU16Ok_sample v6Johnson128Params
  refine ⟨⟨hUd, hParUd, hCapUd, hU16Ud⟩, ⟨hJ128, hParJ, hCapJ, hU16J⟩,
    fun hSysUd => ⟨hUd, hSysUd, hCapUd, hU16Ud⟩,
    fun hSysJ => ⟨⟨hJ128, hSysJ, hCapJ, hU16J⟩, ?_⟩⟩
  rcases hJ128 with ⟨hext, hver, _, hv5, h128⟩
  exact ⟨hext, hver, Nat.le_refl _, hv5, h128, hSysJ, hCapJ, hU16J⟩

/-- **Positive Control (Zero-Residual Tensor Refinement):** Every `verifyBatch` proof accepted
against `mkSampleCompiledLeafSystem v6Johnson128Params` automatically refines to
`CertiFri.Stark.verifyBatchTensor = true` with ZERO per-shard cap residual. -/
theorem posControl_sample_refines_verifyBatchTensor
    {batch : BatchProof} {maxLogDeg : Nat} {claims : Array (Array F)}
    (hv : verifyBatch (mkSampleCompiledLeafSystem v6Johnson128Params) batch maxLogDeg = some claims) :
    CertiFri.Stark.verifyBatchTensor (prunedMmcs (baseHasherSep .v6Batch))
      (prunedMmcs (ext3HasherSep .v6Batch)) challenger3V6Batch
      (v6BatchInit (mkSampleCompiledLeafSystem v6Johnson128Params))
      (mkSampleCompiledLeafSystem v6Johnson128Params).toCertiFri batch.toCertiFri = true :=
  verifyBatch_refines_verifyBatchTensor_of_staticTensorCap (by decide) hv

/-- **Negative Control 1:** Oversized-width system (`kCol + kOpen = 31 + 3 = 34 > 32`) is
REJECTED by `compiledLeafStaticTensorCapOk` and `CompiledLeaf128CapCheck`. -/
theorem negControl_compiledLeaf_rejects_tensorCap_overflow (reqUd : Bool) :
    compiledLeafStaticTensorCapOk oversizedWidthSystem = false ∧
    ¬ CompiledLeaf128CapCheck 3 6 64 oversizedWidthSystem reqUd := by
  have hfalse : compiledLeafStaticTensorCapOk oversizedWidthSystem = false := by decide
  refine ⟨hfalse, fun h => ?_⟩
  have hcap : compiledLeafStaticTensorCapOk oversizedWidthSystem = true := h.2.2.1
  rw [hfalse] at hcap
  exact Bool.false_ne_true hcap

/-- **Negative Control 2:** Degree-overflow system (`quotientDegree = 8 > 2 ^ 2 = 4`) is
REJECTED by `checkSystem` and `CompiledLeaf128CapCheck`. -/
theorem negControl_compiledLeaf_rejects_degree_overflow (reqUd : Bool) :
    checkSystem degreeOverflowSystem = false ∧
    ¬ CompiledLeaf128CapCheck 3 6 64 degreeOverflowSystem reqUd := by
  have hne : checkSystem degreeOverflowSystem ≠ true := by
    intro h
    have hq := ((checkSystem_sound h).2 degreeOverflowCircuit (by simp [degreeOverflowSystem])).2.2.2
    have h8 : degreeOverflowCircuit.quotientDegree = 8 := by decide
    have h4 : 2 ^ degreeOverflowSystem.params.logBlowup = 4 := by decide
    omega
  have hfalse : checkSystem degreeOverflowSystem = false := by
    cases hb : checkSystem degreeOverflowSystem with
    | false => rfl
    | true => exact absurd hb hne
  refine ⟨hfalse, fun h => hne h.2.1⟩

/-- **Negative Control 3:** `Fp^2`, `v5` protocol, 32-byte digest (on 64-byte profile), retired
48-byte `BLAKE3-XOF48`, weak external VK, legacy `(2, 100, 0, 20)`, and deceptive `(4, 55, 0, 0)`
are ALL rejected by `CompiledLeaf128CapCheck`. -/
theorem negControl_compiledLeaf_rejects_weak_envelopes (reqUd : Bool) :
    ¬ CompiledLeaf128CapCheck 2 6 64 (mkSampleCompiledLeafSystem v6Ud160Params) reqUd ∧
    ¬ CompiledLeaf128CapCheck 3 5 64 (mkSampleCompiledLeafSystem v6Ud160Params) reqUd ∧
    ¬ CompiledLeaf128CapCheck 3 6 32 (mkSampleCompiledLeafSystem v6Ud160Params) reqUd ∧
    ¬ CompiledLeaf128CapCheck 3 6 48 (mkSampleCompiledLeafSystem v6Ud160Params) reqUd ∧
    ¬ CompiledLeaf128CapCheck 3 6 64 (mkSampleCompiledLeafSystem weakExternalStarkParams) reqUd ∧
    ¬ CompiledLeaf128CapCheck 3 6 64 (mkSampleCompiledLeafSystem v5Default100Params) reqUd ∧
    ¬ CompiledLeaf128CapCheck 3 6 64 (mkSampleCompiledLeafSystem deceptiveHighBlowupParams) reqUd :=
  ⟨fun h => negControl_aggr128_rejects_fp2 reqUd h.1,
   fun h => negControl_aggr128_rejects_v5_protocol reqUd h.1,
   fun h => negControl_aggr128_rejects_32b_digest reqUd h.1,
   fun h => negControl_aggr128_rejects_48b_xof reqUd h.1,
   fun h => negControl_aggr128_rejects_weak_envelope reqUd h.1,
   fun h => negControl_aggr128_rejects_v5_default_100_20 reqUd h.1,
   fun h => negControl_aggr128_rejects_deceptive_4_55_0 reqUd h.1⟩

/-- **Negative Control 4 (`S3` / `A3-F1` non-vacuity of `RunHashedCollision`):**
An empty hashed-blob trace can NEVER witness a `RunHashedCollision` (unlike an existential
over all `ByteArray`), nor can a single blob collide with itself. -/
theorem negControl_runHashedCollision_nil (refs : List ByteArray) :
    ¬ RunHashedCollision [] refs := by
  intro ⟨_, ha, _⟩
  cases ha

theorem negControl_runHashedCollision_singleton (b : ByteArray) :
    ¬ RunHashedCollision [b] [b] := by
  intro ⟨a, ha, c, hc, hne, _⟩
  simp only [List.mem_singleton] at ha
  simp only [List.mem_append, List.mem_singleton, or_self] at hc
  exact hne (ha.trans hc.symm)

/-- **Negative Control 5 (`S3` / `A3-F1` non-vacuity of `RunOrViewCollision`):**
An empty hashed-blob trace can NEVER witness a `RunOrViewCollision` for any view `V`. -/
theorem negControl_runOrViewCollision_nil (V : IxVM.Refinement.View) (refs : List ByteArray) :
    ¬ RunOrViewCollision V [] refs := by
  intro h
  rcases h with ⟨_, ha, _⟩ | ⟨_, ha, _⟩ <;> cases ha

/-- **Negative Control 6 (`S3` / `A3-F2` non-vacuity of `SeedStoredAt`):**
The empty kernel environment `Ix.Kernel.Env.empty` NEVER satisfies `SeedStoredAt` for any
seed address `s`, closing the `CoversSeed := fun _ _ => True` vacuity. -/
theorem negControl_seedStoredAt_empty_false (t : Ix.Kernel.RoleTable)
    (hashedBlobs : List ByteArray) (s : Address) :
    ¬ SeedStoredAt t hashedBlobs Ix.Kernel.Env.empty s := by
  intro h
  rcases h with ⟨ci, hfind⟩ | ⟨_, _, ms, _, _, _, _, hpos, hmem⟩
  · simp [Ix.Kernel.Env.empty, Ix.Kernel.Env.find?] at hfind
  · have h0 : ms[0]? = some (ms[0]'hpos) := Array.getElem?_eq_getElem hpos
    obtain ⟨⟨ci, hfind⟩, _⟩ := hmem 0 (ms[0]'hpos) h0
    simp [Ix.Kernel.Env.empty, Ix.Kernel.Env.find?] at hfind

/-- **Positive Control (`A5`):** `CompiledPartitionCoherence.ofStepGlue` constructively inhabits
`CompiledPartitionCoherence.{u}` on a non-empty 1-shard partition whenever the binding verdict
delivers an admitted `AllBound` `RoleTable` and the shard verdict delivers a model-admitting
kernel environment storing its seed `s` at `IxVM.Consistency.keyOf t s`. -/
theorem posControl_compiledPartitionCoherence_ofStepGlue
    (b s : Address) (assumed : Bool) (V : IxVM.Refinement.View)
    (e₀ : CompiledShardEntry) (hSeeds : e₀.seeds = [s])
    (env₁ : Ix.Kernel.Env .anon)
    (hMod₁ : ∀ (W : Type u) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W env₁))
    (Verdict : Address → ByteArray → Ix.Claim → List ByteArray → Prop)
    (hBindV : ∀ bs sp blobs,
      Verdict (Address.blake3Pure bs) bs (.binding sp b) blobs →
      ∃ tblBytes t,
        tblBytes ∈ blobs ∧
        Address.blake3Pure tblBytes = b ∧
        Ix.Kernel.RoleTable.ofBytes tblBytes = some t ∧
        t.check = .ok () ∧
        IxVM.Consistency.AllBound t ∧
        ∃ ci, env₁.find? (IxVM.Consistency.keyOf t s) = some ci) :
    CompiledPartitionCoherence.{u} Verdict b assumed V [e₀] := by
  let Inv : Ix.Kernel.RoleTable → Ix.Kernel.Env .anon → Prop :=
    fun t env =>
      (env = Ix.Kernel.Env.empty ∨ env = env₁) ∧
      ∃ ci, env₁.find? (IxVM.Consistency.keyOf t s) = some ci
  refine CompiledPartitionCoherence.ofStepGlue (Inv := Inv) ?_
  refine
    { inv_model := fun _ env hInv W _ => by
        rcases hInv.1 with rfl | rfl
        · exact ⟨Ix.Kernel.Model.Model.ofEnvModelM (Ix.Kernel.Model.EnvModelM.empty W .verified)⟩
        · exact hMod₁ W
      bindingStep := fun bindingBytes bindingSpec bindBlobs _ _ hV => by
        obtain ⟨tblBytes, t, hmem, hhash, hof, hchk, hall, hci⟩ := hBindV bindingBytes bindingSpec bindBlobs hV
        exact Or.inr ⟨tblBytes, t, Ix.Kernel.Env.empty, hmem, hhash, hof, hchk, hall, Or.inl rfl, hci⟩
      shardStep := fun _ _ _ _ t _ _ _ _ _ _ k hk env_k hInvK _ _ => by
        have hk0 : k = 0 := by simp only [List.length_singleton] at hk; omega
        subst hk0
        obtain ⟨hEqE, hci⟩ := hInvK
        refine Or.inr ⟨env₁, ⟨Or.inr rfl, hci⟩, ?_, fun s' hs' => ?_⟩
        · rcases hEqE with rfl | rfl
          · intro _ _ hf; exact nomatch hf
          · intro _ ci hf; exact ⟨ci, hf⟩
        · simp only [List.getElem_cons_zero, hSeeds, List.mem_singleton] at hs'
          subst hs'
          exact Or.inl hci }

/-! ## 7. Executable Sanity `#guard`s -/

#guard (compiledLeafClaimWords 7 (Address.blake3Pure ByteArray.empty)).size == 10
#guard (recursiveAggrClaimWords 3 (Address.blake3Pure ByteArray.empty)
  (Address.blake3Pure ByteArray.empty)).size == 18
#guard checkSystem (mkSampleCompiledLeafSystem v6Ud160Params) == true
#guard checkSystem (mkSampleCompiledLeafSystem v6Johnson128Params) == true
#guard compiledLeafStaticTensorCapOk (mkSampleCompiledLeafSystem v6Johnson128Params) == true
#guard compiledLeafWireU16Ok (mkSampleCompiledLeafSystem v6Johnson128Params) == true
#guard compiledLeafStaticTensorCapOk oversizedWidthSystem == false
#guard checkSystem degreeOverflowSystem == false

end Ix.Cert.Aggr.CompiledLeaf

/-! ## 8. Mechanical `#guard_msgs` Axiom Fences -/

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledLeafAccepted_of_tree_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledLeafAccepted_of_tree_leaf

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledPartition_yields_kernelModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledPartition_yields_kernelModel

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sound

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sound_of_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sound_of_lowered

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sound_of_certifri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sound_of_certifri

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sharded_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sharded_model

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sharded_model_of_stepGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sharded_model_of_stepGlue

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_checkEnv_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_checkEnv_sound

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_linked_checkEnv_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_linked_checkEnv_sound

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_catalog_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_catalog_sound

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_dynamicLink_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_dynamicLink_sound

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_monolithic_sponge_aggrTree_rom_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_monolithic_sponge_aggrTree_rom_sound

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.shardTensorChallengeCapOk_of_staticTensorCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.shardTensorChallengeCapOk_of_staticTensorCap

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.verifyBatch_refines_verifyBatchTensor_of_staticTensorCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.verifyBatch_refines_verifyBatchTensor_of_staticTensorCap

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.verifyBatchBytes_refines_verifyBatchTensor_of_staticTensorCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.verifyBatchBytes_refines_verifyBatchTensor_of_staticTensorCap

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_tree_children_refine_verifyBatchTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_tree_children_refine_verifyBatchTensor

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledLeaf128CapCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledLeaf128CapCheck_sound

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.sampleCompiledLeafCircuit_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.sampleCompiledLeafCircuit_invariants

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.posControl_compiledLeaf128CapCheck_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.posControl_compiledLeaf128CapCheck_ok

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.posControl_sample_refines_verifyBatchTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.posControl_sample_refines_verifyBatchTensor

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.negControl_compiledLeaf_rejects_tensorCap_overflow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.negControl_compiledLeaf_rejects_tensorCap_overflow

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.negControl_compiledLeaf_rejects_degree_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.negControl_compiledLeaf_rejects_degree_overflow

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.negControl_compiledLeaf_rejects_weak_envelopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.negControl_compiledLeaf_rejects_weak_envelopes

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.negControl_runHashedCollision_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.negControl_runHashedCollision_nil

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.negControl_runHashedCollision_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.negControl_runHashedCollision_singleton

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.negControl_runOrViewCollision_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.negControl_runOrViewCollision_nil

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.negControl_seedStoredAt_empty_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.negControl_seedStoredAt_empty_false
