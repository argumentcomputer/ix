import Ix.Cert.Aggr.EndToEnd
import Ix.Cert.Aggr.HashAcyclicity
import Ix.Cert.Aggr.Security128Audit
import Ix.Cert.Aggr.MonolithicRom
import Ix.Cert.MultiStark.VerifierRefinement.Batch
import Ix.Aggr.Protocol
import Ix.Cert.IxVMBridge.Digest

/-! # Compiled-Leaf Aggregation Soundness & 128-Bit Static Cap Audit (`Ix.Cert.Aggr.CompiledLeaf`)

Provides the compiled-leaf aggregation soundness instance and static 128-bit verifying-key
shape/tensor-cap checker for compiled `IxVM` leaves feeding into the 19-shape recursive
aggregator (`MultiStark::ix_aggr`):

1. **Compiled-Leaf Public-Claim & VK-Pinning Interface:**
   - Exact 18-word leaf public-claim encoding `[1, verifyIdx, d0..d15]` (`compiledLeafClaimWords`,
     matching `MultiStark/Modules/V7/AggregationV7.lean`) and 34-word recursive child encoding
     `[1, aggrIdx, allowed0..15, out0..15]` (`recursiveAggrClaimWords`);
   - Parametric leaf VK pinning supporting both the 144-byte dynamic allowed-blob mode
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
   - Instantiations `compiledLeaf_aggregated_root_sharded_model` and
     `compiledLeaf_aggregated_root_sharded_model_of_stepGlue`, plus derived tree-order
     conditional (`ConditionalKernelModel`) and mixed `IxVM-A`/`IxVM-C` (`MixedLeafEntry`,
     `MixedLeafSound`, `mixedIxvmAC_treeOrder_conditional_sound`,
     `mixedIxvmAC_treeOrder_unconditional_sound`) kernel-model aggregates.

4. **Compiled-Leaf 128-Bit Profile & Static VK Tensor-Cap Discharge:**
   - Static VK upper bounds (`compiledLeafStaticMaxWidth`, `compiledLeafStaticMaxOpenings`,
     `compiledLeafStaticTensorCapOk`) with a proved static-to-dynamic discharge theorem
     (`shardTensorChallengeCapOk_of_staticTensorCap`) and zero-residual batch refinement
     (`verifyBatch_refines_verifyBatchTensor_of_staticTensorCap`,
     `verifyBatchBytes_refines_verifyBatchTensor_of_staticTensorCap`), upgrading a proof's
     `verifyBatchBytes = true` directly to `Cryptix.CertiFRI.Stark.verifyBatchTensor = true` whenever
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
open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.Security128
open Ix.Cert.MultiStarkRefinement
open Ix.Cert.Aggr
open Ix.Cert.Aggr.Security128
open Ix.Cert.Aggr.MonolithicRom
open Ix.DynamicLink
open _root_.Aggr

/-! ## 1. Compiled-Leaf Public-Claim Layout, VK Pinning, and Soundness Interface -/

/-- Legacy 8-word (`v6`, bytes `0..31`) little-endian 32-bit `Goldilocks` packing of an
`Address` digest, retained for retired `v6` outer-compression compatibility. -/
def packDigest8F (a : Address) : Array F :=
  (Array.range 8).map fun i =>
    let b (k : Nat) : Nat := (a.hash.data.getD k 0).toNat
    Goldilocks.ofUInt64 (UInt64.ofNat
      (b (4 * i) + 256 * b (4 * i + 1) + 65536 * b (4 * i + 2) + 16777216 * b (4 * i + 3)))

/-- Pack all 64 bytes of a 512-bit `B2M16` `Address` digest into 16 little-endian 32-bit
`Goldilocks` field elements, matching `B2M16::pack_digest` and `MultiStark.digestGs`. -/
def packDigest16F (a : Address) : Array F :=
  (Array.range 16).map fun i =>
    let b (k : Nat) : Nat := (a.hash.data.getD k 0).toNat
    Goldilocks.ofUInt64 (UInt64.ofNat
      (b (4 * i) + 256 * b (4 * i + 1) + 65536 * b (4 * i + 2) + 16777216 * b (4 * i + 3)))

/-- Exact 18-word public claim exposed by a compiled leaf proof (`kind = 0`):
`[1, verifyIdx, d0..d15]` (channel `1`, entrypoint index `verifyIdx`, 16 packed-4-LE-byte digest
words covering all 64 bytes of the claim digest). Matches `AggregationV7::aggr_child_check_env_digest`. -/
def compiledLeafClaimWords (verifyIdx : Nat) (claimDigest : Address) : Array F :=
  #[Goldilocks.one, Goldilocks.ofUInt64 (UInt64.ofNat verifyIdx)] ++ packDigest16F claimDigest

/-- Exact 34-word public claim exposed by a recursive `ix_aggr_v7` child proof (`kind = 1`):
`[1, aggrIdx, allowed0..15, out0..15]`. Matches `AggregationV7::aggr_child_check_env_digest`. -/
def recursiveAggrClaimWords (aggrIdx : Nat) (allowedDigest outClaimDigest : Address) : Array F :=
  #[Goldilocks.one, Goldilocks.ofUInt64 (UInt64.ofNat aggrIdx)] ++
    packDigest16F allowedDigest ++ packDigest16F outClaimDigest

theorem packDigest8F_size (a : Address) : (packDigest8F a).size = 8 := by
  simp [packDigest8F]

theorem packDigest16F_size (a : Address) : (packDigest16F a).size = 16 := by
  simp [packDigest16F]

/-- Exact correspondence between `packDigest16F` and `IxVM.Refinement.packDigest`. -/
theorem baseToFp_packDigest16F_eq_packDigest (a : _root_.Address) :
    (packDigest16F a).toList.map Ix.Cert.MultiStark.baseToFp =
      List.ofFn (IxVM.Refinement.packDigest a) := by
  apply List.ext_getElem
  · simp [packDigest16F]
  · intro i hi1 hi2
    simp only [packDigest16F, Array.toList_map, List.map_map, List.getElem_map,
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

/-- Equality of the sixteen public limbs identifies the complete address. -/
theorem packDigest16F_inj {a b : Address} (ha : a.hash.size = 64) (hb : b.hash.size = 64)
    (heq : packDigest16F a = packDigest16F b) : a = b := by
  apply IxVM.Refinement.packDigest_inj ha hb
  apply List.ofFn_injective
  rw [← baseToFp_packDigest16F_eq_packDigest, ← baseToFp_packDigest16F_eq_packDigest, heq]

theorem compiledLeafClaimWords_size (verifyIdx : Nat) (claimDigest : Address) :
    (compiledLeafClaimWords verifyIdx claimDigest).size = 18 := by
  simp [compiledLeafClaimWords, packDigest16F_size]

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
    (recursiveAggrClaimWords aggrIdx allowedDigest outClaimDigest).size = 34 := by
  simp [recursiveAggrClaimWords, packDigest16F_size]

/-- How the aggregator commits to the compiled leaf verifying key:
- `dynamicAllowed`: standard 144-byte allowed-identity blob committing to both the compiled leaf VK
  digest (`verifyIdx`) and the recursive aggregator VK digest (`aggrIdx`);
- `fixedLeafVk`: leaf VK compiled directly into the aggregator circuit (no dynamic leaf VK
  deserialization, same 18-word public-claim interface). -/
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

/-- The 144-byte allowed identity blob when operating in dynamic-VK mode (`none` for fixed-leaf-VK). -/
def CompiledLeafConfig.allowedBlobBytes? (cfg : CompiledLeafConfig) : Option ByteArray :=
  match cfg.vkMode with
  | .dynamicAllowed aggrVkDigest aggrIdx =>
    some (_root_.Aggr.allowedOfDigests cfg.vkDigest.hash cfg.verifyIdx aggrVkDigest.hash aggrIdx)
  | .fixedLeafVk => none

/-- A `vkBytes` blob matches `cfg` iff its canonical BLAKE3 digest equals `cfg.vkDigest`. -/
def CompiledLeafConfig.matchesChildVk (cfg : CompiledLeafConfig) (vkBytes : ByteArray) : Prop :=
  Address.blake3Pure vkBytes = cfg.vkDigest

/-- A `claimsBytes` blob matches `cfg` on `claimDigest` iff it decodes to the singleton 18-word
public claim `#[compiledLeafClaimWords cfg.verifyIdx claimDigest]`. -/
def CompiledLeafConfig.matchesChildClaim (cfg : CompiledLeafConfig) (claimDigest : Address)
    (claimsBytes : ByteArray) : Prop :=
  decodeClaims claimsBytes = .ok #[compiledLeafClaimWords cfg.verifyIdx claimDigest]

/-- Bridge from `Ix.Cert.MultiStark.decodeClaims` (`CompiledLeafConfig.matchesChildClaim`) to
CertiFRI's `Cryptix.CertiFRI.P3.Wire.decodeClaims` via `Ix.Cert.MultiStark.decodeClaims_ok_implies_wire`. -/
theorem CompiledLeafConfig.matchesChildClaim_implies_wire (cfg : CompiledLeafConfig)
    (claimDigest : Address) (claimsBytes : ByteArray)
    (h : cfg.matchesChildClaim claimDigest claimsBytes) :
    Cryptix.CertiFRI.P3.Wire.decodeClaims claimsBytes =
      some #[compiledLeafClaimWords cfg.verifyIdx claimDigest] :=
  Ix.Cert.MultiStark.decodeClaims_ok_implies_wire claimsBytes _ h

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
  | .dischargeEvalViaDynamicLink _ _ _ tC tDL _ _ _ => leafChildProofs tC ++ leafChildProofs tDL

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
public claim digest `claimDigest`. Completely independent of hand-written `IxVM_A.F` call traces. -/
def CompiledLeafAccepted (cfg : CompiledLeafConfig) (claimDigest : Address) : Prop :=
  ∃ (vkBytes claimsBytes proofBytes : ByteArray),
    cfg.matchesChildVk vkBytes ∧
    cfg.matchesChildClaim claimDigest claimsBytes ∧
    verifyBatchBytes vkBytes claimsBytes proofBytes = true

/-- **Run-scoped `B2M16` collision (`RunHashedCollision`):**
A concrete collision witnessed specifically by a byte string `a ∈ hashedBlobs` that the compiled
leaf run(s) actually hashed against either another hashed byte string or a reference byte string
in `refs`, colliding on the full 512-bit `packDigest16F (Address.blake3Pure _)` public claim
digest (every full 64-byte `Address.blake3Pure` collision implies this immediately via
`RunHashedCollision.of_address_eq`). Unlike a global existential over all `ByteArray`, this
predicate is non-vacuous (`¬ RunHashedCollision [] refs`, `¬ RunHashedCollision [b] [b]`). -/
def RunHashedCollision (hashedBlobs refs : List ByteArray) : Prop :=
  ∃ a ∈ hashedBlobs, ∃ b ∈ hashedBlobs ++ refs,
    a ≠ b ∧ packDigest16F (Address.blake3Pure a) = packDigest16F (Address.blake3Pure b)

/-- Any full 64-byte `Address.blake3Pure` (`B2M16`) collision yields `RunHashedCollision`. -/
theorem RunHashedCollision.of_address_eq {hashedBlobs refs : List ByteArray}
    {a b : ByteArray} (ha : a ∈ hashedBlobs) (hb : b ∈ hashedBlobs ++ refs)
    (hne : a ≠ b) (heq : Address.blake3Pure a = Address.blake3Pure b) :
    RunHashedCollision hashedBlobs refs :=
  ⟨a, ha, b, hb, hne, congrArg packDigest16F heq⟩

/-- Every run-scoped collision in packed claim words is a collision of full B2M16 addresses. -/
theorem RunHashedCollision.address_eq {hashedBlobs refs : List ByteArray}
    (h : RunHashedCollision hashedBlobs refs) :
    ∃ a ∈ hashedBlobs, ∃ b ∈ hashedBlobs ++ refs,
      a ≠ b ∧ Address.blake3Pure a = Address.blake3Pure b := by
  obtain ⟨a, ha, b, hb, hne, heq⟩ := h
  exact ⟨a, ha, b, hb, hne,
    packDigest16F_inj (Address.b2m16Pure_size a) (Address.b2m16Pure_size b) heq⟩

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
        dsimp only [CompiledShardEntry.allSeeds] at hs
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

/-! ## 4. Compiled-Leaf Sharded-Model, Conditional, & Mixed `IxVM-A`/`IxVM-C` Aggregates -/

/-- **Compiled-Leaf Sharded Aggregated Root → Set-Theoretic `Ix.Kernel.Model` & No-`False` Theorem
(`compiledLeaf_aggregated_root_sharded_model`):**
Composes:
1. An accepted 19-shape unconditional, unlinked, binding-discharged `CheckEnv` aggregation tree `t`
   (`A = ∅`, `Ax = ∅`, `EvalA = ∅`, `Linked = ∅`, `mode.isBindingDischarged = true`), which
   establishes `sem.Checked`, `sem.Dep`-closure, and `t.dynamicLinkDischarges = 0`; and
2. A run-scoped compiled-leaf soundness theorem `CompiledLeafSound cfg RunOk Verdict`, a closed
   conditional-shard DAG partition `CompiledClosedPartition cfg b assumed V entries` (tying each
   shard's `seeds` and `asms` to `e.claim` via `ShardClaimSeeds` / `ShardClaimAssumptions`), and
   partition coherence `CompiledPartitionCoherence.{u} Verdict b assumed V entries`,

concluding for EVERY set theory `W : Type u` with `[Ix.Kernel.SetTheory W]`:
- Every root subject `x ∈ S` satisfies `sem.Checked` and `S` is `sem.Dep`-closed;
- **Zero** Shape 18 Mode 3a external dynamic-circuit discharges occurred (`t.dynamicLinkDischarges = 0`);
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
  obtain ⟨hChk, hCl, _⟩ := aggrDerivation19_invariant (acceptedAggrTree_refines_derivation19 t)
  refine ⟨hChk hBindCond, fun x y hx hDep => (hCl x y hx hDep).elim id False.elim,
    acceptedAggrTree_unlinked_zero_dynamicLinkDischarges hUnl t, ?_⟩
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

/-! ### Derived Tree-Order Acyclicity, Conditional Kernel-Model Aggregates, & Mixed `IxVM-A`/`IxVM-C` -/

/-- **Derived `dag_closed` from `TreeOrderDischarged` (`compiledClosedPartition_dagClosed_of_treeOrder`):**
Derives the strict left-to-right `dag_closed` field of `CompiledClosedPartition` directly from
`HashAcyclicity.TreeOrderDischarged` at empty root assumptions (`Aroot = ∅`), eliminating assumed
topological order. -/
theorem compiledClosedPartition_dagClosed_of_treeOrder
    (entries : List CompiledShardEntry) {Sroot : Address → Prop}
    (hOrd : HashAcyclicity.TreeOrderDischarged
      (entries.map fun e => ⟨fun x => x ∈ e.seeds, fun x => x ∈ e.asms⟩)
      Sroot (fun _ => False)) :
    ∀ (k : Nat) (hk : k < entries.length),
      ∀ x ∈ entries[k].asms,
        ∃ (j : Nat) (hj : j < entries.length), j < k ∧ x ∈ entries[j].seeds :=
  HashAcyclicity.dagClosed_list_of_treeOrderDischarged entries (·.seeds) (·.asms) hOrd

/-- **Conditional Kernel-Model Conclusion (`ConditionalKernelModel`):**
Semantic meaning of an open (conditional) aggregate root with root subjects `rootSeeds` and open
root assumptions `rootAsms`: the hashed blobs contain an admitted, fully-bound `RoleTable` `t` at
`b`, and for EVERY base environment `env₀` satisfying `Inv t env₀` and covering every open root
assumption `a ∈ rootAsms`, there exists a lookup-preserving extension `env` of `env₀` satisfying
`Inv t env`, storing every root subject `s ∈ rootSeeds` via concrete `SeedStoredAt`, admitting
`Ix.Kernel.Model W env` in every `Ix.Kernel.SetTheory W`, and hence `Ix.Kernel.Consistent env`. -/
def ConditionalKernelModel (b : Address) (hashedBlobs : List ByteArray)
    (rootSeeds rootAsms : List Address)
    (Inv : Ix.Kernel.RoleTable → Ix.Kernel.Env .anon → Prop) : Prop :=
  ∃ (tblBytes : ByteArray) (t : Ix.Kernel.RoleTable) (envBase : Ix.Kernel.Env .anon),
    tblBytes ∈ hashedBlobs ∧
    Address.blake3Pure tblBytes = b ∧
    Ix.Kernel.RoleTable.ofBytes tblBytes = some t ∧
    t.check = .ok () ∧
    IxVM.Consistency.AllBound t ∧
    Inv t envBase ∧
    ∀ (env₀ : Ix.Kernel.Env .anon),
      Inv t env₀ →
      (∀ a ∈ rootAsms, SeedStoredAt t hashedBlobs env₀ a) →
      ∃ (env : Ix.Kernel.Env .anon),
        Inv t env ∧
        (∀ key ci, env₀.find? key = some ci → ∃ ci', env.find? key = some ci') ∧
        (∀ s ∈ rootSeeds, SeedStoredAt t hashedBlobs env s) ∧
        (∀ (W : Type u) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W env))

/-- An unconditional (`rootAsms = []`) `ConditionalKernelModel` specializes directly to
unconditional `CompiledLeafKernelModel.{u}` with zero extra hypotheses. -/
theorem conditionalKernelModel_unconditional
    {b : Address} {hashedBlobs : List ByteArray} {rootSeeds : List Address}
    {Inv : Ix.Kernel.RoleTable → Ix.Kernel.Env .anon → Prop}
    (hCond : ConditionalKernelModel.{u} b hashedBlobs rootSeeds [] Inv) :
    CompiledLeafKernelModel.{u} b hashedBlobs rootSeeds := by
  obtain ⟨tblBytes, t, envBase, hmem, hhash, hof, hchk, hall, hInvB, hExt⟩ := hCond
  obtain ⟨env, _, _, hSeeds, hMod⟩ := hExt envBase hInvB (fun _ ha => by cases ha)
  exact ⟨tblBytes, t, env, hmem, hhash, hof, hchk, hall, hSeeds, hMod⟩

/-- Leaf prover backend tag for mixed `IxVM-A`/`IxVM-C` aggregation trees. -/
inductive LeafBackend where
  | ixvmA
  | ixvmC
  deriving DecidableEq, Repr

/-- A backend-tagged conditional shard entry in a mixed `IxVM-A`/`IxVM-C` aggregation tree. -/
structure MixedLeafEntry where
  backend : LeafBackend
  entry : CompiledShardEntry

/-- Select the `CompiledLeafConfig` for a backend-tagged entry (`ixvmA` vs `ixvmC`). -/
def MixedLeafEntry.cfgOf (cfgA cfgC : CompiledLeafConfig) (m : MixedLeafEntry) :
    CompiledLeafConfig :=
  match m.backend with
  | .ixvmA => cfgA
  | .ixvmC => cfgC

/-- Per-backend leaf soundness pair for mixed `IxVM-A`/`IxVM-C` aggregation trees. -/
structure MixedLeafSound (cfgA cfgC : CompiledLeafConfig)
    (RunOk : LeafBackend → Address → List ByteArray → Prop)
    (Verdict : LeafBackend → Address → ByteArray → Ix.Claim → List ByteArray → Prop) : Prop where
  soundA : CompiledLeafSound cfgA (RunOk .ixvmA) (Verdict .ixvmA)
  soundC : CompiledLeafSound cfgC (RunOk .ixvmC) (Verdict .ixvmC)

/-- **Mixed `IxVM-A`/`IxVM-C` Tree-Order Partition (`MixedTreeOrderPartition`):**
Supports arbitrary interleaving of `IxVM-A` and `IxVM-C` leaves, arbitrary open root assumptions
`rootAsms` (or empty `rootAsms = []`), and duplicate subject ownership (Shapes `6–9`), with
acyclicity derived purely from `HashAcyclicity.TreeOrderDischarged`. -/
structure MixedTreeOrderPartition (cfgA cfgC : CompiledLeafConfig) (b : Address) (assumed : Bool)
    (V : IxVM.Refinement.View) (entries : List MixedLeafEntry)
    (rootSeeds rootAsms : List Address) : Prop where
  binding_exists : ∃ (bindBackend : LeafBackend) (bindingBytes : ByteArray) (bindingSpec : Address),
    Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b) ∧
    CompiledLeafAccepted (match bindBackend with | .ixvmA => cfgA | .ixvmC => cfgC)
      (Address.blake3Pure bindingBytes)
  entries_valid : ∀ m ∈ entries,
    Ix.Claim.de m.entry.claimBytes = .ok m.entry.claim ∧
    InScopeConditionalTyping assumed m.entry.claim ∧
    (∃ ctx, m.entry.claim.context? = some ctx ∧ ctx.binding = b) ∧
    ShardClaimSeeds m.entry.claim V m.entry.seeds ∧
    ShardClaimAssumptions m.entry.claim V m.entry.asms ∧
    CompiledLeafAccepted (m.cfgOf cfgA cfgC) m.entry.claimDigest
  tree_order : HashAcyclicity.TreeOrderDischarged
    (entries.map fun m => ⟨fun x => x ∈ m.entry.seeds, fun x => x ∈ m.entry.asms⟩)
    (fun x => x ∈ rootSeeds) (fun x => x ∈ rootAsms)

/-- **Constructive Step-by-Step Gluing for Mixed `IxVM-A`/`IxVM-C` Conditional/Unconditional Trees
(`MixedPartitionStepGlue`):**
Each leaf `k` may originate from either `IxVM-A` or `IxVM-C`; step gluing preserves `Inv t env`
and lookup-monotonicity (making duplicate subject ownership in Shapes `6–9` idempotent). -/
structure MixedPartitionStepGlue
    (Verdict : LeafBackend → Address → ByteArray → Ix.Claim → List ByteArray → Prop)
    (b : Address) (assumed : Bool) (V : IxVM.Refinement.View)
    (entries : List MixedLeafEntry)
    (Inv : Ix.Kernel.RoleTable → Ix.Kernel.Env .anon → Prop) : Prop where
  inv_model : ∀ t env, Inv t env →
    ∀ (W : Type u) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W env)
  bindingStep :
    ∀ (bindBackend : LeafBackend) (bindingBytes : ByteArray) (bindingSpec : Address)
      (bindBlobs : List ByteArray) (entryBlobs : List (List ByteArray)),
      Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b) →
      Verdict bindBackend (Address.blake3Pure bindingBytes) bindingBytes
        (.binding bindingSpec b) bindBlobs →
      RunOrViewCollision V (bindBlobs ++ entryBlobs.flatten)
          (bindingBytes :: (entries.map fun m => m.entry.claimBytes)) ∨
        ∃ (tblBytes : ByteArray) (t : Ix.Kernel.RoleTable) (envBase : Ix.Kernel.Env .anon),
          tblBytes ∈ bindBlobs ∧
          Address.blake3Pure tblBytes = b ∧
          Ix.Kernel.RoleTable.ofBytes tblBytes = some t ∧
          t.check = .ok () ∧
          IxVM.Consistency.AllBound t ∧
          Inv t envBase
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
        (fun m blobs =>
          Ix.Claim.de m.entry.claimBytes = .ok m.entry.claim ∧
          InScopeConditionalTyping assumed m.entry.claim ∧
          (∃ ctx, m.entry.claim.context? = some ctx ∧ ctx.binding = b) ∧
          ShardClaimSeeds m.entry.claim V m.entry.seeds ∧
          ShardClaimAssumptions m.entry.claim V m.entry.asms ∧
          Verdict m.backend m.entry.claimDigest m.entry.claimBytes m.entry.claim blobs)
        entries entryBlobs →
      ∀ (k : Nat) (hk : k < entries.length) (env_k : Ix.Kernel.Env .anon),
        Inv t env_k →
        (∀ x ∈ entries[k].entry.asms,
          SeedStoredAt t (bindBlobs ++ entryBlobs.flatten) env_k x) →
        RunOrViewCollision V (bindBlobs ++ entryBlobs.flatten)
            (bindingBytes :: (entries.map fun m => m.entry.claimBytes)) ∨
          ∃ (env_next : Ix.Kernel.Env .anon),
            Inv t env_next ∧
            (∀ key ci, env_k.find? key = some ci → ∃ ci', env_next.find? key = some ci') ∧
            (∀ s ∈ entries[k].entry.seeds,
              SeedStoredAt t (bindBlobs ++ entryBlobs.flatten) env_next s)

private theorem forall₂_mixed_collision_or_verdict
    {Verdict : LeafBackend → Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {assumed : Bool} {b : Address} {V : IxVM.Refinement.View}
    {entries : List MixedLeafEntry} {entryBlobs : List (List ByteArray)}
    (h : List.Forall₂
      (fun m blobs =>
        Ix.Claim.de m.entry.claimBytes = .ok m.entry.claim ∧
        InScopeConditionalTyping assumed m.entry.claim ∧
        (∃ ctx, m.entry.claim.context? = some ctx ∧ ctx.binding = b) ∧
        ShardClaimSeeds m.entry.claim V m.entry.seeds ∧
        ShardClaimAssumptions m.entry.claim V m.entry.asms ∧
        (RunHashedCollision blobs [m.entry.claimBytes] ∨
          Verdict m.backend m.entry.claimDigest m.entry.claimBytes m.entry.claim blobs))
      entries entryBlobs) :
    RunHashedCollision entryBlobs.flatten (entries.map fun m => m.entry.claimBytes) ∨
      List.Forall₂
        (fun m blobs =>
          Ix.Claim.de m.entry.claimBytes = .ok m.entry.claim ∧
          InScopeConditionalTyping assumed m.entry.claim ∧
          (∃ ctx, m.entry.claim.context? = some ctx ∧ ctx.binding = b) ∧
          ShardClaimSeeds m.entry.claim V m.entry.seeds ∧
          ShardClaimAssumptions m.entry.claim V m.entry.asms ∧
          Verdict m.backend m.entry.claimDigest m.entry.claimBytes m.entry.claim blobs)
        entries entryBlobs := by
  induction h with
  | nil => exact Or.inr List.Forall₂.nil
  | @cons m blobs rest restBlobs hhead _ ih =>
    obtain ⟨hde, hsc, hctx, hseeds, hasms, hcv⟩ := hhead
    rcases hcv with hcol | hv
    · refine Or.inl (hcol.mono ?_ ?_)
      · intro x hx; exact List.mem_append_left restBlobs.flatten hx
      · intro y hy
        simp only [List.mem_singleton] at hy
        subst hy
        exact List.mem_cons_self
    · rcases ih with hrestCol | hrestV
      · refine Or.inl (hrestCol.mono ?_ ?_)
        · intro x hx; exact List.mem_append_right blobs hx
        · intro y hy; exact List.mem_cons_of_mem m.entry.claimBytes hy
      · exact Or.inr (List.Forall₂.cons ⟨hde, hsc, hctx, hseeds, hasms, hv⟩ hrestV)

/-- **Mixed `IxVM-A`/`IxVM-C` Conditional Tree-Order Soundness (`mixedIxvmAC_treeOrder_conditional_sound`):**
Composes mixed `IxVM-A` and `IxVM-C` leaves in positional tree order (covering flat joins Shapes `2–5`,
structural joins Shapes `6–9` with duplicate ownership, open conditional roots `rootAsms ≠ []`,
and closed roots `rootAsms = []`) with ZERO `WellFounded` assumption:
either a run/view-scoped collision occurred on the concrete hashed blobs, OR
`ConditionalKernelModel.{u}` holds (yielding a lookup-preserving model-admitting extension of EVERY
base environment covering `rootAsms`)! -/
theorem mixedIxvmAC_treeOrder_conditional_sound
    {cfgA cfgC : CompiledLeafConfig}
    {RunOk : LeafBackend → Address → List ByteArray → Prop}
    {Verdict : LeafBackend → Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {b : Address} {assumed : Bool} {V : IxVM.Refinement.View}
    {entries : List MixedLeafEntry} {rootSeeds rootAsms : List Address}
    {Inv : Ix.Kernel.RoleTable → Ix.Kernel.Env .anon → Prop}
    (hSound : MixedLeafSound cfgA cfgC RunOk Verdict)
    (hPart : MixedTreeOrderPartition cfgA cfgC b assumed V entries rootSeeds rootAsms)
    (hStep : MixedPartitionStepGlue.{u} Verdict b assumed V entries Inv) :
    ∃ (bindBackend : LeafBackend) (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
      (entryBlobs : List (List ByteArray)),
      (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b)) ∧
      RunOk bindBackend (Address.blake3Pure bindingBytes) bindBlobs ∧
      List.Forall₂ (fun m blobs => RunOk m.backend m.entry.claimDigest blobs) entries entryBlobs ∧
      (RunOrViewCollision V (bindBlobs ++ entryBlobs.flatten)
          (bindingBytes :: (entries.map fun m => m.entry.claimBytes)) ∨
        ConditionalKernelModel.{u} b (bindBlobs ++ entryBlobs.flatten) rootSeeds rootAsms Inv) := by
  obtain ⟨bindBackend, bindingBytes, bindingSpec, hBindDe, hBindAcc⟩ := hPart.binding_exists
  have hBindSound : ∃ bindBlobs, RunOk bindBackend (Address.blake3Pure bindingBytes) bindBlobs ∧
      (RunHashedCollision bindBlobs [bindingBytes] ∨
        Verdict bindBackend (Address.blake3Pure bindingBytes) bindingBytes
          (.binding bindingSpec b) bindBlobs) := by
    cases bindBackend with
    | ixvmA => exact hSound.soundA.sound _ bindingBytes _ hBindAcc rfl hBindDe
    | ixvmC => exact hSound.soundC.sound _ bindingBytes _ hBindAcc rfl hBindDe
  obtain ⟨bindBlobs, hBindRun, hBindRes⟩ := hBindSound
  have hEntriesEx : ∀ m ∈ entries, ∃ blobs : List ByteArray,
      RunOk m.backend m.entry.claimDigest blobs ∧
      Ix.Claim.de m.entry.claimBytes = .ok m.entry.claim ∧
      InScopeConditionalTyping assumed m.entry.claim ∧
      (∃ ctx, m.entry.claim.context? = some ctx ∧ ctx.binding = b) ∧
      ShardClaimSeeds m.entry.claim V m.entry.seeds ∧
      ShardClaimAssumptions m.entry.claim V m.entry.asms ∧
      (RunHashedCollision blobs [m.entry.claimBytes] ∨
        Verdict m.backend m.entry.claimDigest m.entry.claimBytes m.entry.claim blobs) := by
    intro m hm
    obtain ⟨hde, hsc, hctx, hseeds, hasms, hacc⟩ := hPart.entries_valid m hm
    have hs : ∃ blobs, RunOk m.backend m.entry.claimDigest blobs ∧
        (RunHashedCollision blobs [m.entry.claimBytes] ∨
          Verdict m.backend m.entry.claimDigest m.entry.claimBytes m.entry.claim blobs) := by
      cases hb : m.backend with
      | ixvmA =>
        simp only [MixedLeafEntry.cfgOf, hb] at hacc
        exact hSound.soundA.sound m.entry.claimDigest m.entry.claimBytes m.entry.claim hacc rfl hde
      | ixvmC =>
        simp only [MixedLeafEntry.cfgOf, hb] at hacc
        exact hSound.soundC.sound m.entry.claimDigest m.entry.claimBytes m.entry.claim hacc rfl hde
    obtain ⟨blobs, hrun, hres⟩ := hs
    exact ⟨blobs, hrun, hde, hsc, hctx, hseeds, hasms, hres⟩
  obtain ⟨entryBlobs, hAll⟩ := exists_forall₂_of_forall_mem entries hEntriesEx
  have hEntryRuns := forall₂_imp (fun _ _ h => h.1) hAll
  have hEntryBody := forall₂_imp (fun _ _ h => h.2) hAll
  refine ⟨bindBackend, bindingBytes, bindBlobs, entryBlobs,
    ⟨bindingSpec, hBindDe⟩, hBindRun, hEntryRuns, ?_⟩
  rcases hBindRes with hBindCol | hBindV
  · refine Or.inl (RunOrViewCollision.of_runHashed (hBindCol.mono ?_ ?_))
    · intro x hx; exact List.mem_append_left entryBlobs.flatten hx
    · intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact List.mem_cons_self
  · rcases forall₂_mixed_collision_or_verdict hEntryBody with hEntryCol | hAllV
    · refine Or.inl (RunOrViewCollision.of_runHashed (hEntryCol.mono ?_ ?_))
      · intro x hx; exact List.mem_append_right bindBlobs hx
      · intro y hy; exact List.mem_cons_of_mem bindingBytes hy
    · rcases hStep.bindingStep bindBackend bindingBytes bindingSpec bindBlobs entryBlobs
          hBindDe hBindV with hCol | ⟨tblBytes, t, envBase, htblMem, htblHash, hof, hchk, hall, hInvB⟩
      · exact Or.inl hCol
      · by_cases hColAny : RunOrViewCollision V (bindBlobs ++ entryBlobs.flatten)
            (bindingBytes :: (entries.map fun m => m.entry.claimBytes))
        · exact Or.inl hColAny
        · refine Or.inr ⟨tblBytes, t, envBase, List.mem_append_left _ htblMem, htblHash, hof,
              hchk, hall, hInvB, fun env₀ hInv0 hRootAsms => ?_⟩
          have hFold :
              ∀ (n : Nat) (hn : n ≤ entries.length),
                ∃ env : Ix.Kernel.Env .anon,
                  Inv t env ∧
                  (∀ key ci, env₀.find? key = some ci → ∃ ci', env.find? key = some ci') ∧
                  (∀ (j : Nat) (hj : j < n),
                    ∀ s ∈ (entries[j]'(Nat.lt_of_lt_of_le hj hn)).entry.seeds,
                      SeedStoredAt t (bindBlobs ++ entryBlobs.flatten) env s) := by
            intro n
            induction n with
            | zero =>
              intro _
              exact ⟨env₀, hInv0, fun _ ci hf => ⟨ci, hf⟩,
                fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
            | succ k ih =>
              intro hle
              have hk : k < entries.length := Nat.lt_of_succ_le hle
              obtain ⟨envK, hInvK, hMono0K, hPrevK⟩ := ih (Nat.le_of_lt hk)
              have hAsmsK : ∀ x ∈ entries[k].entry.asms,
                  SeedStoredAt t (bindBlobs ++ entryBlobs.flatten) envK x := by
                intro x hx
                have hkMap : k < (entries.map fun m =>
                    (⟨fun z => z ∈ m.entry.seeds, fun z => z ∈ m.entry.asms⟩ :
                      HashAcyclicity.OrderedLeaf Address)).length := by simpa using hk
                have hxMap : (entries.map fun m =>
                    (⟨fun z => z ∈ m.entry.seeds, fun z => z ∈ m.entry.asms⟩ :
                      HashAcyclicity.OrderedLeaf Address))[k].A x := by simpa using hx
                rcases hPart.tree_order.discharged k hkMap x hxMap with hOpen | ⟨j, hj, hSj⟩
                · exact (hRootAsms x hOpen).mono_env hMono0K
                · have hSj' : x ∈ (entries[j]'(Nat.lt_trans hj hk)).entry.seeds := by
                    simpa using hSj
                  exact hPrevK j hj x hSj'
              rcases hStep.shardStep bindingBytes bindBlobs entryBlobs tblBytes t
                  htblMem htblHash hof hchk hall hAllV k hk envK hInvK hAsmsK with
                hCol | ⟨envNext, hInvNext, hMonoKNext, hSeedsK⟩
              · exact absurd hCol hColAny
              · refine ⟨envNext, hInvNext,
                  fun key ci hf => let ⟨ci1, h1⟩ := hMono0K key ci hf; hMonoKNext key ci1 h1,
                  fun j hj s hs => ?_⟩
                by_cases hjk : j < k
                · exact (hPrevK j hjk s hs).mono_env hMonoKNext
                · have heq : j = k := by omega
                  subst heq
                  exact hSeedsK s hs
          obtain ⟨envFin, hInvFin, hMono0Fin, hAllSeeds⟩ := hFold entries.length (Nat.le_refl _)
          refine ⟨envFin, hInvFin, hMono0Fin, fun s hs => ?_, hStep.inv_model t envFin hInvFin⟩
          obtain ⟨k, hkMap, hSk⟩ := (hPart.tree_order.subjects_iff s).mp hs
          have hk : k < entries.length := by simpa using hkMap
          have hSk' : s ∈ entries[k].entry.seeds := by simpa using hSk
          exact hAllSeeds k hk s hSk'

/-- **Mixed `IxVM-A`/`IxVM-C` Unconditional Tree-Order Soundness
(`mixedIxvmAC_treeOrder_unconditional_sound`):**
Specializes `mixedIxvmAC_treeOrder_conditional_sound` to closed roots (`rootAsms = []`, covering
Shapes `2–9`, Shape `15` cross-binding, and Shape `16` catalog members) to yield concrete
`CompiledLeafKernelModel.{u}`, `Nonempty (Ix.Kernel.Model W env)`, and `Ix.Kernel.Consistent env`
with ZERO `WellFounded` assumption! -/
theorem mixedIxvmAC_treeOrder_unconditional_sound (W : Type u) [Ix.Kernel.SetTheory W]
    {cfgA cfgC : CompiledLeafConfig}
    {RunOk : LeafBackend → Address → List ByteArray → Prop}
    {Verdict : LeafBackend → Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {b : Address} {assumed : Bool} {V : IxVM.Refinement.View}
    {entries : List MixedLeafEntry} {rootSeeds : List Address}
    {Inv : Ix.Kernel.RoleTable → Ix.Kernel.Env .anon → Prop}
    (hSound : MixedLeafSound cfgA cfgC RunOk Verdict)
    (hPart : MixedTreeOrderPartition cfgA cfgC b assumed V entries rootSeeds [])
    (hStep : MixedPartitionStepGlue.{u} Verdict b assumed V entries Inv) :
    ∃ (bindBackend : LeafBackend) (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
      (entryBlobs : List (List ByteArray)),
      (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b)) ∧
      RunOk bindBackend (Address.blake3Pure bindingBytes) bindBlobs ∧
      List.Forall₂ (fun m blobs => RunOk m.backend m.entry.claimDigest blobs) entries entryBlobs ∧
      (RunOrViewCollision V (bindBlobs ++ entryBlobs.flatten)
          (bindingBytes :: (entries.map fun m => m.entry.claimBytes)) ∨
        ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
          tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
          Address.blake3Pure tblBytes = b ∧
          Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
          tRole.check = .ok () ∧
          IxVM.Consistency.AllBound tRole ∧
          (∀ s ∈ rootSeeds, SeedStoredAt tRole (bindBlobs ++ entryBlobs.flatten) env s) ∧
          Nonempty (Ix.Kernel.Model W env) ∧
          Ix.Kernel.Consistent env) := by
  obtain ⟨bindBackend, bindingBytes, bindBlobs, entryBlobs, hDe, hRunB, hRunE, hRes⟩ :=
    mixedIxvmAC_treeOrder_conditional_sound hSound hPart hStep
  refine ⟨bindBackend, bindingBytes, bindBlobs, entryBlobs, hDe, hRunB, hRunE, ?_⟩
  rcases hRes with hCol | hCond
  · exact Or.inl hCol
  · exact Or.inr (compiledLeafKernelModel_consistent W (conditionalKernelModel_unconditional hCond))

/-- **Positive Control (Mixed `IxVM-A`/`IxVM-C` 2-Leaf Cross-Backend Discharge):**
Constructively inhabits `MixedPartitionStepGlue` and `TreeOrderDischarged` on a 2-leaf chain
`[⟨.ixvmA, e₀⟩, ⟨.ixvmC, e₁⟩]` where leaf 0 (`IxVM-A`) proves `s₀` with no assumptions and leaf 1
(`IxVM-C`) assumes `s₀` and proves `s₁`, confirming genuine cross-backend discharge in positional
tree order without `WellFounded`. -/
theorem posControl_mixedIxvmAC_twoLeaf_treeOrder
    (s₀ s₁ : Address) (e₀ e₁ : CompiledShardEntry)
    (hS0 : e₀.seeds = [s₀]) (hA0 : e₀.asms = [])
    (hS1 : e₁.seeds = [s₁]) (hA1 : e₁.asms = [s₀]) :
    HashAcyclicity.TreeOrderDischarged
      (([⟨.ixvmA, e₀⟩, ⟨.ixvmC, e₁⟩] : List MixedLeafEntry).map fun m =>
        ⟨fun x => x ∈ m.entry.seeds, fun x => x ∈ m.entry.asms⟩)
      (fun x => x ∈ [s₀, s₁]) (fun x => x ∈ ([] : List Address)) := by
  have hL := HashAcyclicity.treeOrderDischarged_singleton (fun x => x = s₀) (fun _ => False)
  have hR := HashAcyclicity.treeOrderDischarged_singleton (fun x => x = s₁) (fun x => x = s₀)
  have hJoin : JoinRel (fun x => x = s₀) (fun _ => False) (fun x => x = s₁) (fun x => x = s₀)
      (fun x => x ∈ [s₀, s₁]) (fun x => x ∈ ([] : List Address)) :=
    { subjects_iff := fun x => by simp
      left_preserved := fun _ h => False.elim h
      discharge_right := fun _ h _ => h
      assumptions_sub := fun _ h => by simp at h }
  have hT := HashAcyclicity.treeOrderDischarged_join hL hR hJoin
  have hEq : (([⟨.ixvmA, e₀⟩, ⟨.ixvmC, e₁⟩] : List MixedLeafEntry).map fun m =>
      (⟨fun x => x ∈ m.entry.seeds, fun x => x ∈ m.entry.asms⟩ : HashAcyclicity.OrderedLeaf Address)) =
      [⟨fun x => x = s₀, fun _ => False⟩, ⟨fun x => x = s₁, fun x => x = s₀⟩] := by
    simp only [List.map_cons, List.map_nil, hS0, hA0, hS1, hA1, List.mem_singleton,
      List.not_mem_nil]
  rwa [hEq]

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
`Cryptix.CertiFRI.Stark.defaultTensorChallengeCap`). Whenever a verifying key passes this one-time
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

/-- `Cryptix.CertiFRI.Fri.tensorNumChallenges` is monotone in the count argument. -/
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
  unfold Cryptix.CertiFRI.Stark.activeIndices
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
native `verifyBatch` acceptance directly implies `Cryptix.CertiFRI.Stark.verifyBatchTensor = true` with
**ZERO** per-shard cap residual! -/
theorem verifyBatch_refines_verifyBatchTensor_of_staticTensorCap
    {sys : StarkSystem} {batch : BatchProof} {maxLogDeg : Nat} {claims : Array (Array F)}
    (hstat : compiledLeafStaticTensorCapOk sys = true)
    (hv : verifyBatch sys batch maxLogDeg = some claims) :
    Cryptix.CertiFRI.Stark.verifyBatchTensor (prunedMmcs (baseHasherSep .v6Batch))
      (prunedMmcs (ext3HasherSep .v6Batch)) challenger3V6Batch (v6BatchInit sys)
      sys.toCertiFri batch.toCertiFri = true :=
  verifyBatch_refines_verifyBatchTensor hv fun p hp =>
    shardTensorChallengeCapOk_of_staticTensorCap hstat
      (Nat.le_of_eq (verifyBatch_active_size hv p hp))

/-- **Zero-Residual Byte-Level Refinement via Static VK Tensor Cap
(`verifyBatchBytes_refines_verifyBatchTensor_of_staticTensorCap`):**
Upgrades `verifyBatchBytes = true` (the exact predicate emitted by `aggregated_root_sound*`)
directly to `Cryptix.CertiFRI.Stark.verifyBatchTensor = true` whenever the decoded VK satisfies
`compiledLeafStaticTensorCapOk sys = true`. -/
theorem verifyBatchBytes_refines_verifyBatchTensor_of_staticTensorCap
    {vkBytes claimsBytes proofBytes : ByteArray} {maxLogDeg? : Option Nat} {sys : StarkSystem}
    (hvk : StarkSystem.fromBytes vkBytes = .ok sys)
    (hstat : compiledLeafStaticTensorCapOk sys = true)
    (hv : verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true) :
    ∃ batch expected found,
      decodeClaims claimsBytes = .ok expected ∧
      BatchProof.fromBytes proofBytes = .ok batch ∧
      verifyBatch sys batch (maxLogDeg?.getD sys.unpinnedMaxLogDegree) = some found ∧
      (found == expected) = true ∧
      Cryptix.CertiFRI.Stark.verifyBatchTensor (prunedMmcs (baseHasherSep .v6Batch))
        (prunedMmcs (ext3HasherSep .v6Batch)) challenger3V6Batch (v6BatchInit sys)
        sys.toCertiFri batch.toCertiFri = true := by
  rw [verifyBatchBytes_of_fromBytes_ok hvk] at hv
  obtain ⟨sys', batch, expected, found, hvk', hcl, hb, hvb, heq, _hshards, href⟩ :=
    verifyBatchBytesUnpinned_refines_verifyBatchTensor hv
  rw [hvk] at hvk'
  cases hvk'
  exact ⟨batch, expected, found, hcl, hb, hvb, heq,
    href fun p hp => shardTensorChallengeCapOk_of_staticTensorCap hstat
      (Nat.le_of_eq (verifyBatch_active_size hvb p hp))⟩

/-- **Compiled-Leaf Classical Production Cap Check (`CompiledLeafClassical128CapCheck`):**
Matches the shipped classical profile (`Fp^3`, protocol `v6`, 32-byte `BLAKE3-256` with `127.71b`
ideal-sponge classical ceiling / `124b` single-proof byte-ROM, 128-bit UD or finite-`m` Johnson
query floor) together with `checkSystem`, static tensor-cap discharge
(`compiledLeafStaticTensorCapOk`), and `u16` wire headroom (`compiledLeafWireU16Ok`). -/
def CompiledLeafClassical128CapCheck (extensionDegree protocolVersion digestBytes : Nat)
    (sys : StarkSystem) (requireUd : Bool) : Prop :=
  Aiur.extensionDegreeV6 ≤ extensionDegree ∧
  Aiur.protocolVersionV6 ≤ protocolVersion ∧
  digestBytesBlake3_256 ≤ digestBytes ∧
  Shape17SecurityEnvelopeOk sys.params ∧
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
TOGETHER with the CertiFRI proved inner binary preset (`Aiur.meetsInnerProvedPreset`),
full `checkSystem`, static VK tensor-challenge cap (`compiledLeafStaticTensorCapOk`),
and `u16` wire-format headroom (`compiledLeafWireU16Ok`). -/
def CompiledLeaf128CapCheck (extensionDegree protocolVersion digestBytes : Nat)
    (sys : StarkSystem) (requireUd : Bool) : Prop :=
  SecurityEnvelope128Ok extensionDegree protocolVersion digestBytes sys.params requireUd ∧
  Aiur.meetsInnerProvedPreset (toAiurParams sys.params).1 (toAiurParams sys.params).2 = true ∧
  checkSystem sys = true ∧
  compiledLeafStaticTensorCapOk sys = true ∧
  compiledLeafWireU16Ok sys = true

/-- Every compiled leaf passing the 64-byte `CompiledLeaf128CapCheck` strictly satisfies the
32-byte production classical `CompiledLeafClassical128CapCheck`. -/
theorem compiledLeaf128CapCheck_implies_classical {ext ver dig : Nat} {sys : StarkSystem}
    {reqUd : Bool} (h : CompiledLeaf128CapCheck ext ver dig sys reqUd) :
    CompiledLeafClassical128CapCheck ext ver dig sys reqUd := by
  rcases h with ⟨⟨hext, hver, hdig, hv5, h128⟩, hpreset, hsys, hcap, hu16⟩
  exact ⟨hext, hver, Nat.le_trans (by decide : digestBytesBlake3_256 ≤ Ix.Cert.MultiStark.Security128.digestBytesBlake2b512) hdig,
    ⟨hv5, hpreset⟩, h128, hsys, hcap, hu16⟩

/-- **Combined Soundness of `CompiledLeaf128CapCheck` (`compiledLeaf128CapCheck_sound`):**
Any compiled leaf `StarkSystem` passing `CompiledLeaf128CapCheck` satisfies:
1. Full 128-bit `Shape17SecurityEnvelopeOk` (`SecurityEnvelopeOk ∧ Aiur.meetsInnerProvedPreset`)
   and `Security128Profile`;
2. Canonical `vkDigest` + per-circuit `Topological`, `checkLookupsPlain`, `LookupsPlain`, and
   `quotientDegree ≤ 2 ^ sys.params.logBlowup`;
3. Zero-residual refinement of EVERY accepted `verifyBatch` proof directly to
   `Cryptix.CertiFRI.Stark.verifyBatchTensor = true`! -/
theorem compiledLeaf128CapCheck_sound {ext ver dig : Nat} {sys : StarkSystem} {reqUd : Bool}
    (h : CompiledLeaf128CapCheck ext ver dig sys reqUd) :
    Shape17SecurityEnvelopeOk sys.params ∧
    Security128Profile ext ver dig sys.params reqUd ∧
    sys.vkDigest = computeVkDigest sys.circuits ∧
    (∀ c ∈ sys.circuits,
      c.Topological ∧ checkLookupsPlain c = true ∧ c.LookupsPlain ∧
        c.quotientDegree ≤ 2 ^ sys.params.logBlowup) ∧
    (∀ (batch : BatchProof) (maxLogDeg : Nat) (claims : Array (Array F)),
      verifyBatch sys batch maxLogDeg = some claims →
      Cryptix.CertiFRI.Stark.verifyBatchTensor (prunedMmcs (baseHasherSep .v6Batch))
        (prunedMmcs (ext3HasherSep .v6Batch)) challenger3V6Batch (v6BatchInit sys)
        sys.toCertiFri batch.toCertiFri = true) := by
  rcases h with ⟨henv, hpreset, hsys, hcap, _⟩
  obtain ⟨hvk, hcircs⟩ := checkSystem_sound hsys
  exact ⟨⟨securityEnvelope128Ok_implies_v5 henv, hpreset⟩, (securityEnvelope128Ok_iff_profile ..).mp henv,
    hvk, hcircs, fun _ _ _ hv => verifyBatch_refines_verifyBatchTensor_of_staticTensorCap hcap hv⟩

/-- Companion soundness theorem for the 32-byte production classical profile
(`CompiledLeafClassical128CapCheck`). -/
theorem compiledLeafClassical128CapCheck_sound {ext ver dig : Nat} {sys : StarkSystem}
    {reqUd : Bool} (h : CompiledLeafClassical128CapCheck ext ver dig sys reqUd) :
    Shape17SecurityEnvelopeOk sys.params ∧
    sys.vkDigest = computeVkDigest sys.circuits ∧
    (∀ c ∈ sys.circuits,
      c.Topological ∧ checkLookupsPlain c = true ∧ c.LookupsPlain ∧
        c.quotientDegree ≤ 2 ^ sys.params.logBlowup) ∧
    (∀ (batch : BatchProof) (maxLogDeg : Nat) (claims : Array (Array F)),
      verifyBatch sys batch maxLogDeg = some claims →
      Cryptix.CertiFRI.Stark.verifyBatchTensor (prunedMmcs (baseHasherSep .v6Batch))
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
  have hPreUd : Aiur.meetsInnerProvedPreset
      (toAiurParams (mkSampleCompiledLeafSystem v6Ud160Params).params).1
      (toAiurParams (mkSampleCompiledLeafSystem v6Ud160Params).params).2 = true := by decide
  have hPreJ : Aiur.meetsInnerProvedPreset
      (toAiurParams (mkSampleCompiledLeafSystem v6Johnson128Params).params).1
      (toAiurParams (mkSampleCompiledLeafSystem v6Johnson128Params).params).2 = true := by decide
  refine ⟨⟨hUd, hParUd, hCapUd, hU16Ud⟩, ⟨hJ128, hParJ, hCapJ, hU16J⟩,
    fun hSysUd => ⟨hUd, hPreUd, hSysUd, hCapUd, hU16Ud⟩,
    fun hSysJ => ⟨⟨hJ128, hPreJ, hSysJ, hCapJ, hU16J⟩, ?_⟩⟩
  rcases hJ128 with ⟨hext, hver, _, hv5, h128⟩
  exact ⟨hext, hver, Nat.le_refl _, ⟨hv5, hPreJ⟩, h128, hSysJ, hCapJ, hU16J⟩

/-- **Positive Control (Zero-Residual Tensor Refinement):** Every `verifyBatch` proof accepted
against `mkSampleCompiledLeafSystem v6Johnson128Params` automatically refines to
`Cryptix.CertiFRI.Stark.verifyBatchTensor = true` with ZERO per-shard cap residual. -/
theorem posControl_sample_refines_verifyBatchTensor
    {batch : BatchProof} {maxLogDeg : Nat} {claims : Array (Array F)}
    (hv : verifyBatch (mkSampleCompiledLeafSystem v6Johnson128Params) batch maxLogDeg = some claims) :
    Cryptix.CertiFRI.Stark.verifyBatchTensor (prunedMmcs (baseHasherSep .v6Batch))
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
  have hcap : compiledLeafStaticTensorCapOk oversizedWidthSystem = true := h.2.2.2.1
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
  refine ⟨hfalse, fun h => hne h.2.2.1⟩

/-- Off-preset `logBlowup = 3, numQueries = 78, queryPowBits = 16` parameters that pass the generic
`SecurityEnvelopeOk` floor yet violate `Aiur.meetsInnerProvedPreset` (Finding 21 negative control). -/
def offPresetBlowup3Params : StarkParams :=
  { logBlowup := 3, capHeight := 0, logFinalPolyLen := 0, maxLogArity := 1
    numQueries := 78, commitPowBits := 16, queryPowBits := 16 }

/-- **Negative Control 2b (Finding 21):** Off-preset `logBlowup = 3` parameters pass
`SecurityEnvelopeOk` alone yet are REJECTED by `Shape17SecurityEnvelopeOk`,
`CompiledLeafClassical128CapCheck`, and `CompiledLeaf128CapCheck`! -/
theorem negControl_compiledLeaf_rejects_offPreset_blowup3 (reqUd : Bool) :
    ¬ Shape17SecurityEnvelopeOk offPresetBlowup3Params ∧
    ¬ CompiledLeafClassical128CapCheck 3 6 32 (mkSampleCompiledLeafSystem offPresetBlowup3Params) reqUd ∧
    ¬ CompiledLeaf128CapCheck 3 6 64 (mkSampleCompiledLeafSystem offPresetBlowup3Params) reqUd := by
  have hnot : Aiur.meetsInnerProvedPreset
      (toAiurParams offPresetBlowup3Params).1 (toAiurParams offPresetBlowup3Params).2 = false := by
    decide
  refine ⟨fun h => Bool.false_ne_true (hnot.symm.trans h.2),
    fun h => Bool.false_ne_true (hnot.symm.trans h.2.2.2.1.2),
    fun h => Bool.false_ne_true (hnot.symm.trans h.2.1)⟩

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

/-- **Negative Control (Non-Vacuity of `ConditionalKernelModel`):**
No non-empty `rootSeeds` can ever be satisfied by `Ix.Kernel.Env.empty`, even when `rootAsms = []`. -/
theorem negControl_conditionalKernelModel_emptyEnv_false
    (t : Ix.Kernel.RoleTable) (hashedBlobs : List ByteArray) (s : Address)
    (rest : List Address) :
    ¬ (∀ x ∈ (s :: rest), SeedStoredAt t hashedBlobs Ix.Kernel.Env.empty x) :=
  fun h => negControl_seedStoredAt_empty_false t hashedBlobs s (h s List.mem_cons_self)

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
      env = env₁ ∧
      ∃ ci, env₁.find? (IxVM.Consistency.keyOf t s) = some ci
  refine CompiledPartitionCoherence.ofStepGlue (Inv := Inv) ?_
  refine
    { inv_model := fun _ _ hInv W _ => by
        obtain ⟨hEq, _⟩ := hInv
        rw [hEq]
        exact hMod₁ W
      bindingStep := fun bindingBytes bindingSpec bindBlobs _ _ hV => by
        obtain ⟨tblBytes, t, hmem, hhash, hof, hchk, hall, hci⟩ := hBindV bindingBytes bindingSpec bindBlobs hV
        exact Or.inr ⟨tblBytes, t, env₁, hmem, hhash, hof, hchk, hall, rfl, hci⟩
      shardStep := fun _ _ _ _ _ _ _ _ _ _ _ k hk _ hInvK _ _ => by
        have hk0 : k = 0 := by simp only [List.length_singleton] at hk; omega
        subst hk0
        obtain ⟨hEq, hci⟩ := hInvK
        refine Or.inr ⟨env₁, ⟨rfl, hci⟩, fun _ ci hf => ⟨ci, hEq ▸ hf⟩, fun s' hs' => ?_⟩
        simp only [List.getElem_cons_zero, hSeeds, List.mem_singleton] at hs'
        subst hs'
        exact Or.inl hci }

/-! ## 7. Executable Sanity `#guard`s -/

#guard (compiledLeafClaimWords 7 (Address.blake3Pure ByteArray.empty)).size == 18
#guard (recursiveAggrClaimWords 3 (Address.blake3Pure ByteArray.empty)
  (Address.blake3Pure ByteArray.empty)).size == 34
#guard checkSystem (mkSampleCompiledLeafSystem v6Ud160Params) == true
#guard checkSystem (mkSampleCompiledLeafSystem v6Johnson128Params) == true
#guard compiledLeafStaticTensorCapOk (mkSampleCompiledLeafSystem v6Johnson128Params) == true
#guard compiledLeafWireU16Ok (mkSampleCompiledLeafSystem v6Johnson128Params) == true
#guard compiledLeafStaticTensorCapOk oversizedWidthSystem == false
#guard checkSystem degreeOverflowSystem == false

end Ix.Cert.Aggr.CompiledLeaf

/-! ## 8. Mechanical `#guard_msgs` Axiom Fences -/

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledPartition_yields_kernelModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledPartition_yields_kernelModel

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sharded_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sharded_model

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sharded_model_of_stepGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sharded_model_of_stepGlue

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.compiledClosedPartition_dagClosed_of_treeOrder' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.compiledClosedPartition_dagClosed_of_treeOrder

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.conditionalKernelModel_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.conditionalKernelModel_unconditional

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.mixedIxvmAC_treeOrder_conditional_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.mixedIxvmAC_treeOrder_conditional_sound

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.mixedIxvmAC_treeOrder_unconditional_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.mixedIxvmAC_treeOrder_unconditional_sound

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.posControl_mixedIxvmAC_twoLeaf_treeOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.posControl_mixedIxvmAC_twoLeaf_treeOrder

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.negControl_conditionalKernelModel_emptyEnv_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.negControl_conditionalKernelModel_emptyEnv_false

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.shardTensorChallengeCapOk_of_staticTensorCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.shardTensorChallengeCapOk_of_staticTensorCap

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.verifyBatch_refines_verifyBatchTensor_of_staticTensorCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.verifyBatch_refines_verifyBatchTensor_of_staticTensorCap

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.verifyBatchBytes_refines_verifyBatchTensor_of_staticTensorCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.verifyBatchBytes_refines_verifyBatchTensor_of_staticTensorCap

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

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.negControl_compiledLeaf_rejects_tensorCap_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.negControl_compiledLeaf_rejects_tensorCap_overflow

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.negControl_compiledLeaf_rejects_degree_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.negControl_compiledLeaf_rejects_degree_overflow

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.negControl_compiledLeaf_rejects_weak_envelopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.negControl_compiledLeaf_rejects_weak_envelopes

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.negControl_runHashedCollision_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.negControl_runHashedCollision_nil

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.negControl_runHashedCollision_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.negControl_runHashedCollision_singleton

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.negControl_runOrViewCollision_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.negControl_runOrViewCollision_nil

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig.matchesChildClaim_implies_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig.matchesChildClaim_implies_wire

/-- info: 'Ix.Cert.Aggr.CompiledLeaf.negControl_seedStoredAt_empty_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.CompiledLeaf.negControl_seedStoredAt_empty_false
