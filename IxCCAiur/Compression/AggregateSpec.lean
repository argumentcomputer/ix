import IxCCAiur.Compression.StarkWire
import IxCCAiur.Compression.CompressWrapPure
import IxCCAiur.Compression.CompressWrapSpec
import IxCCAiur.Compression.AggregatePure
import Ix.Cert.Aggr.Shapes
import Ix.Cert.Aggr.ConditionalShard
import Ix.Cert.Aggr.EndToEnd
import Ix.Cert.Aggr.CompiledLeaf
import Ix.Cert.Aggr.HandwrittenConditionalShardBridge
import IxVMRefinement.Endpoint.ConditionalShards
import Aiur.MultiStarkBridge
import IxCCAiur.EvalAbi

/-! # Formal Aggregation Soundness, Concrete `Ix.Kernel.Model` Semantics, & End-to-End Composition (`AggregateSpec`)

Establishes the complete formal specification and soundness chain for
`IxCCAiur/Compression/AggregatePure.lean`, connecting the pure-Lean 19-shape
aggregation circuit directly to `Ix.Cert.Aggr.AcceptedAggrTree`, `Aggr.AggrDerivation19`,
concrete set-theoretic `Ix.Kernel.Model W` via `Ix.Cert.Aggr.CompiledLeaf`,
`Aiur.MultiStarkBridge`, and
`IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionCert`:

1. **Part 1 — Pure-Lean Aggregation Circuit Soundness (`AggregatePure` → `AcceptedAggrTree`):**
   - Exact big-endian 32-byte address order (`aggrAddressOrder_spec`), canonical `0xE2` tree
     verification (`aggrCheckCanonicalTree_sound`), sorted set union (`aggrAssertUnion_sound`),
     disjoint union (`aggrAssertDisjointUnion_sound`), disjointness (`aggrAssertDisjoint_sound`),
     flat cross-discharge (`joinRel_of_aggrPair_checks`), structural Merkle-path discharge
     (`aggrVerifyDischargeChoice_sound`, `aggrAssertStructuralDifference_sound`), and
     single-leaf removal (`aggrExtractRemovedLeaf_sound` → `Aggr.EvalRemoveRel`).
   - Exact 80-byte allowed-blob identity binding (`parseAllowedBlob_sound`) and recursive child
     Multi-STARK verification (`verifyChildBatch_sound`, `verifyChildDigest_sound`) producing
     full `CompressWrapSpec.CompressWrapAccepted` witnesses at every child proof.
   - Exact Shape `10` range-leaf (`verifyShapeRangeLeaf_sound`), Shape `11` range-join
     (`verifyShapeRangeJoin_sound`), and Shape `12` range-root (`verifyShapeRangeRoot_sound`)
     telescoping in `Ix.Cert.MultiStark.K = Fp[X]/(X^3 - X - 1)`.
   - Exact Shape `17` uniform security envelope equivalence (`aggrAssertSecurityEnvelope_iff`)
     connecting directly to `Ix.Cert.Aggr.SecurityEnvelopeOk` and `Aiur.meetsSecurityFloor`.
   - Strict Shape `18` validator isolation (`aggrParseEvalDischargeOut_isolation`,
     `verifyShapeDischargeEval_mode_isolation`, `verifyAggregateStep_shape18_never_standard_validator`):
     Mode 1 (`tag = 227`) is disabled; Mode 2 (`tag = 228`) lands strictly on validators `14`/`15`
     upon full unlinked discharge; Mode 3a (`tag = 232`) always lands on linked validators `12`/`13`;
     and NO Shape `18` execution can EVER produce standard validators `3`, `4`, or `5`.
   - Full step & recursive tree soundness (`verifyAggregateStep_sound`, `verifyAggregateRoot_sound`,
     `verifyAggregateRoot_to_pureAcceptedAggrTree`, `verifyAggregateRoot_to_acceptedAggrTree`).
2. **Part 2 — Concrete `AggrSemantics` Instantiations → `Ix.Kernel.Model W` (Compiled-Leaf & Hand-Written `IxVM`):**
   - **Compiled-Leaf (`Ix.Cert.Aggr.CompiledLeaf`, `ConcreteKernelModelSemantics`):**
     Concretely instantiates `Aggr.AggrSemantics` (`compiledShardedAggrSemantics` and
     `compiledLeafShardedAggrSemantics_withEvalAbi`) over `Ix.Cert.Aggr.CompiledLeaf`
     (`CompiledLeafSound`, `CompiledClosedPartition`, `CompiledPartitionCoherence`,
     `CompiledLeafKernelModel`, `SeedStoredAt`) and proves that an accepted unconditional
     `CheckEnv` aggregation tree (under standard validator `3`, validator `4` discharged via
     Shapes `13`/`14`, or literal-class validator `5`) yields an actual
     `Nonempty (Ix.Kernel.Model W env)` and `Ix.Kernel.Consistent env` in every
     `Ix.Kernel.SetTheory W` (`acceptedAggrTree_compiledLeaf_yields_kernel_model`,
     `acceptedAggrTree_compiledLeaf_vkPinned_yields_kernel_model`).
   - **Hand-Written `IxVM` (`IxVMRefinement.Endpoint.ConditionalShards`, `HandwrittenKernelModelSemantics`, `E1c`):**
     Restored beside the compiled-leaf bridge: discharges `Ix.Cert.Aggr.AcceptedCircuitRun`
     directly from `Aiur.MultiStarkBridge.LoweredSystemSatisfied` for both unsegmented and
     segmented (`MEMSEG = 16`) Goldilocks traces
     (`acceptedCircuitRun_of_loweredSystem_unsegmented`, `acceptedCircuitRun_of_loweredSystem_segmented`),
     instantiates `Aggr.AggrSemantics` (`ixvmShardedAggrSemantics`), and connects an accepted
     aggregation tree to `IxVM.Refinement.Endpoint.circuitShardedComposed` and
     `IxVM.Refinement.Endpoint.circuitComposed` (`acceptedAggrTree_sharded_yields_kernel_model`,
     `acceptedAggrTree_singleRun_yields_kernel_model`,
     `loweredSystem_compressionCert_aggregate_to_kernel_model_handwritten`), yielding
     `Nonempty (Ix.Kernel.Model W (claimedEnv env))` + `SeedsNotFalse` + `SeedsInhabited`
     without requiring an external `CompiledPartitionCoherence` assumption.
   - **Honest `D2` Acceptance-to-Trace Scope Note (`E1c-2`, `E1c-4`):**
     Both the compiled-leaf and hand-written headlines start from trace-level satisfaction
     (`LoweredSystemSatisfied` / `AcceptedCircuitRun` / `CompiledLeafSound`) rather than
     un-extracted raw STARK/FRI proof verification (`verifyBatchBytes = true → LoweredSystemSatisfied`
     is the standard cryptographic soundness boundary; additionally, the outer aggregation step
     and the aggregation tree `t` are conjoined in `loweredSystem_compressionCert_aggregate_to_kernel_model*`
     and linked operationally by the consumer/verifier, rather than extracting `t` from the
     single-step `AggregateStepAccepted` predicate alone).
3. **Part 3 — End-to-End Composition with `CompressionIntrinsicsProof.CompressionCert` + `Aiur.MultiStarkBridge`:**
   - Connects an `IxCCAiur`-compiled `AggregatePure` verifier circuit directly to `CompressionCert`
     over arbitrary prime fields `[Field F] [DecidableEq F]`, concretely over Goldilocks (`GLF`),
     BN254 (`Fr`), and BLS12-381 (`Fr`), and to `Recheck.FrontFir` source evaluation
     (`compressionCert_aggregateStep_{accepted,goldilocks,bn254,bls12381,source_accepted}`).
   - Proves the unified end-to-end chain `loweredSystem_compressionCert_aggregate_to_kernel_model`:
     `LoweredSystemSatisfied` → `Plan.checkMemo` → `SrcEval` → `AggregateStepAccepted` &
     `AcceptedAggrTree` → `Ix.Kernel.Model W` & `Ix.Kernel.Consistent env`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero `partial`/`unsafe`; strictly `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

universe u

namespace AggregateSpec

open StarkWire CompressWrapPure CompressWrapSpec AggregatePure

/-! ## Section 1: Pure Address/Digest Conversions, Big-Endian Order, & `ExtGl` ↔ `K` Bridge -/

/-- Convert a 32-byte `DigestBytes` into an Ixon `Address`. -/
def digestBytesToAddress (d : DigestBytes) : _root_.Address :=
  ⟨ByteArray.mk (digestBytesToUInt8List d).toArray⟩

/-- Convert an `OptAddr` into `Option Address`. -/
def optAddrToOption : OptAddr → Option _root_.Address
  | .none => none
  | .some d => some (digestBytesToAddress d)

/-- Convert a `DigestBytesList` to a standard `List DigestBytes`. -/
def digestBytesListToList : DigestBytesList → List DigestBytes
  | .nil => []
  | .cons x rest => x :: digestBytesListToList rest

/-- Membership predicate on `DigestBytesList`. -/
def digestBytesListMem (x : DigestBytes) (xs : DigestBytesList) : Prop :=
  x ∈ digestBytesListToList xs

/-- Convert a `DigestBytesList` into a list of `Address`es. -/
def digestBytesListToAddresses (xs : DigestBytesList) : List _root_.Address :=
  (digestBytesListToList xs).map digestBytesToAddress

/-- Every element in a `DigestBytesList` has all 32 bytes `< 256`. -/
def ValidDigestList : DigestBytesList → Prop
  | .nil => True
  | .cons x rest => ValidDigestBytes x ∧ ValidDigestList rest

/-- Map `StarkWire.ExtGl` into the mathematical cubic extension `Ix.Cert.MultiStark.K = Fp[X]/(X^3 - X - 1)`. -/
def extGlToK (e : ExtGl) : Ix.Cert.MultiStark.K :=
  ⟨(e.c0 : Ix.Cert.MultiStark.Fp), (e.c1 : Ix.Cert.MultiStark.Fp), (e.c2 : Ix.Cert.MultiStark.Fp)⟩

/-- Convert `StarkWire.SysParams` into `Ix.Cert.MultiStark.StarkParams`. -/
def toStarkParams (p : SysParams) : Ix.Cert.MultiStark.StarkParams :=
  { logBlowup := p.logBlowup
    capHeight := p.capHeight
    logFinalPolyLen := p.logFinalPolyLen
    maxLogArity := p.maxLogArity
    numQueries := p.numQueries
    commitPowBits := p.commitPowBits
    queryPowBits := p.queryPowBits }

/-- Convert a validator code byte (`3, 4, 5, 10, 11, 12, 13, 14, 15`) and binding address into
an `Aggr.ValidatorMode Address`. -/
def validatorModeOf (val : Nat) (b : _root_.Address) : Option (_root_.Aggr.ValidatorMode _root_.Address) :=
  match val with
  | 3 => some (.validated b)
  | 4 => some (.assumedBinding b)
  | 5 => some (.literalClass b)
  | 10 => some (.evalAssumed b)
  | 11 => some (.bindingEvalAssumed b)
  | 12 => some (.linked b)
  | 13 => some (.bindingLinked b)
  | 14 => some (.evalDischarged b)
  | 15 => some (.bindingEvalDischarged b)
  | _ => none

/-- Extract the first `n` shard headers from a `ShardHeaderList`. -/
def shardHeaderListTake : Nat → ShardHeaderList → ShardHeaderList
  | 0, _ => .nil
  | _, .nil => .nil
  | n + 1, .cons h rest => .cons h (shardHeaderListTake n rest)

/-- Extract the `idx`-th `ShardProof`'s final accumulator from a `ShardProofList`. -/
def shardProofListGetAcc : Nat → ShardProofList → ExtGl
  | _, .nil => extZero
  | 0, .cons p _ => lastAcc p.intermediateAccs
  | k + 1, .cons _ rest => shardProofListGetAcc k rest

/-- Per-shard residual function for a Shape 10 range leaf starting at shard `base`. -/
def shardProofResidualAt (proofs : ShardProofList) (base s : Nat) : Ix.Cert.MultiStark.K :=
  if s < base then 0 else extGlToK (shardProofListGetAcc (s - base) proofs)

/-! ### Basic `Digest32Words`, `OptAddr`, `ExtGl → K`, & `Address` Lemmas -/

private theorem ite_nat_eq_one_right {c : Prop} [Decidable c] {a : Nat}
    (h : (if c then 0 else a) = 1) : ¬ c ∧ a = 1 := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

private theorem ite_zero_or_one {c : Prop} [Decidable c] {a : Nat}
    (ha : a = 0 ∨ a = 1) : (if c then 0 else a) = 0 ∨ (if c then 0 else a) = 1 := by
  by_cases hc : c <;> simp [hc, ha]

private theorem ite_both_zero_or_one {c : Prop} [Decidable c] {a b : Nat}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (if c then a else b) = 0 ∨ (if c then a else b) = 1 := by
  by_cases hc : c <;> simp [hc, ha, hb]

private theorem ite_ok_zero_or_one {β : Type*} (okFn : β → Nat) {c : Prop} [Decidable c]
    {b a : β} (hb : okFn b = 0) (ha : okFn a = 0 ∨ okFn a = 1) :
    okFn (if c then b else a) = 0 ∨ okFn (if c then b else a) = 1 := by
  by_cases hc : c <;> simp [hc, hb, ha]

private theorem ite_elim_bad {β : Type*} {c : Prop} [Decidable c] {b a : β}
    {okFn : β → Nat} (hb : okFn b = 0)
    (h : okFn (if c then b else a) = 1) : ¬ c ∧ okFn a = 1 ∧ (if c then b else a) = a := by
  by_cases hc : c
  · simp [hc, hb] at h
  · have hite : (if c then b else a) = a := by simp [hc]
    rw [hite] at h ⊢
    exact ⟨hc, h, rfl⟩

theorem digest32WordsEq_eq_one_iff (a b : Digest32Words) :
    digest32WordsEq a b = 1 ↔ a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  unfold digest32WordsEq
  simp only [Digest32Words.mk.injEq]
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    simp
  · rename_i h
    constructor
    · intro h0; cases h0
    · intro heq
      rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp at h

theorem digest32WordsEq_zero_or_one (a b : Digest32Words) :
    digest32WordsEq a b = 0 ∨ digest32WordsEq a b = 1 := by
  unfold digest32WordsEq; split <;> simp

theorem digestBytesEq_zero_or_one (a b : DigestBytes) :
    digestBytesEq a b = 0 ∨ digestBytesEq a b = 1 := by
  unfold digestBytesEq; split <;> simp

theorem optAddrEq_eq_one_iff (a b : OptAddr) :
    optAddrEq a b = 1 ↔ a = b := by
  cases a <;> cases b <;> simp [optAddrEq, digestBytesEq_eq_one_iff]

theorem optAddrEq_zero_or_one (a b : OptAddr) :
    optAddrEq a b = 0 ∨ optAddrEq a b = 1 := by
  cases a <;> cases b <;> simp [optAddrEq, digestBytesEq_zero_or_one]

theorem digestBytesToAddress_inj {a b : DigestBytes}
    (ha : ValidDigestBytes a) (hb : ValidDigestBytes b)
    (heq : digestBytesToAddress a = digestBytesToAddress b) : a = b := by
  unfold digestBytesToAddress at heq
  have hlist : digestBytesToUInt8List a = digestBytesToUInt8List b := by
    have h1 := congrArg (fun x : _root_.Address => x.hash.data.toList) heq
    simpa using h1
  have hva : ValidBytes (digestBytesOnto a .nil) := by
    unfold digestBytesOnto
    rw [validBytes_u64BytesOnto, validBytes_u64BytesOnto, validBytes_u64BytesOnto, validBytes_u64BytesOnto]
    exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, trivial⟩
  have hvb : ValidBytes (digestBytesOnto b .nil) := by
    unfold digestBytesOnto
    rw [validBytes_u64BytesOnto, validBytes_u64BytesOnto, validBytes_u64BytesOnto, validBytes_u64BytesOnto]
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, trivial⟩
  have hbl := byteList_eq_of_toUInt8List_eq hva hvb hlist
  rcases a with ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7⟩, ⟨a8, a9, a10, a11, a12, a13, a14, a15⟩,
    ⟨a16, a17, a18, a19, a20, a21, a22, a23⟩, ⟨a24, a25, a26, a27, a28, a29, a30, a31⟩⟩
  rcases b with ⟨⟨b0, b1, b2, b3, b4, b5, b6, b7⟩, ⟨b8, b9, b10, b11, b12, b13, b14, b15⟩,
    ⟨b16, b17, b18, b19, b20, b21, b22, b23⟩, ⟨b24, b25, b26, b27, b28, b29, b30, b31⟩⟩
  unfold digestBytesOnto u64BytesOnto at hbl
  injection hbl with h0 hbl; subst h0; injection hbl with h1 hbl; subst h1
  injection hbl with h2 hbl; subst h2; injection hbl with h3 hbl; subst h3
  injection hbl with h4 hbl; subst h4; injection hbl with h5 hbl; subst h5
  injection hbl with h6 hbl; subst h6; injection hbl with h7 hbl; subst h7
  injection hbl with h8 hbl; subst h8; injection hbl with h9 hbl; subst h9
  injection hbl with h10 hbl; subst h10; injection hbl with h11 hbl; subst h11
  injection hbl with h12 hbl; subst h12; injection hbl with h13 hbl; subst h13
  injection hbl with h14 hbl; subst h14; injection hbl with h15 hbl; subst h15
  injection hbl with h16 hbl; subst h16; injection hbl with h17 hbl; subst h17
  injection hbl with h18 hbl; subst h18; injection hbl with h19 hbl; subst h19
  injection hbl with h20 hbl; subst h20; injection hbl with h21 hbl; subst h21
  injection hbl with h22 hbl; subst h22; injection hbl with h23 hbl; subst h23
  injection hbl with h24 hbl; subst h24; injection hbl with h25 hbl; subst h25
  injection hbl with h26 hbl; subst h26; injection hbl with h27 hbl; subst h27
  injection hbl with h28 hbl; subst h28; injection hbl with h29 hbl; subst h29
  injection hbl with h30 hbl; subst h30; injection hbl with h31 _; subst h31
  rfl

theorem packAddress_digest32ToDigestBytes (h : Digest32) :
    packAddress (digest32ToDigestBytes h) = packDigest h := by
  rcases h with ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
  have hpack : ∀ w : UInt32,
      packLe4 (w.toNat % 256) (w.toNat / 256 % 256) (w.toNat / 256 / 256 % 256)
        (w.toNat / 256 / 256 / 256) = w.toNat := by
    intro w
    have hlt : w.toNat < 2 ^ 32 := w.toNat_lt
    unfold packLe4; omega
  simp only [packAddress, digest32ToDigestBytes, u64OfTwoU32, packDigest, Digest32Words.mk.injEq]
  exact ⟨hpack w0, hpack w1, hpack w2, hpack w3, hpack w4, hpack w5, hpack w6, hpack w7⟩

theorem packDigest_eq_iff (a b : Digest32) :
    packDigest a = packDigest b ↔ a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [packDigest, Digest32Words.mk.injEq, Digest32.mk.injEq, UInt32.toNat_inj]

theorem validDigestBytes_bytesToAddr (bs : ByteList) :
    ValidDigestBytes (bytesToAddr bs) :=
  validDigestBytes_digest32ToDigestBytes (blake3HashBytes bs)

theorem validDigestBytes_dummy : ValidDigestBytes dummyDigestBytes :=
  ⟨validU64Bytes_u64Zero, validU64Bytes_u64Zero, validU64Bytes_u64Zero, validU64Bytes_u64Zero⟩

private theorem natCast_fp_eq_iff (a b : Nat) :
    ((a : Ix.Cert.MultiStark.Fp) = (b : Ix.Cert.MultiStark.Fp)) ↔ a % glPrime = b % glPrime := by
  change ((a : ZMod Aiur.Library.U32.Goldilocks.modulus) = (b : ZMod Aiur.Library.U32.Goldilocks.modulus)) ↔ _
  rw [ZMod.natCast_eq_natCast_iff']
  rfl

theorem extGlToK_zero : extGlToK extZero = (0 : Ix.Cert.MultiStark.K) := rfl

theorem extGlToK_add (a b : ExtGl) :
    extGlToK (extAdd a b) = extGlToK a + extGlToK b := by
  rcases a with ⟨a0, a1, a2⟩
  rcases b with ⟨b0, b1, b2⟩
  have hmod : ∀ x y : Nat,
      (((x + y) % glPrime : Nat) : Ix.Cert.MultiStark.Fp) =
        (x : Ix.Cert.MultiStark.Fp) + (y : Ix.Cert.MultiStark.Fp) := by
    intro x y
    rw [← Nat.cast_add, natCast_fp_eq_iff, Nat.mod_mod]
  change CertiFri.P3.Fp3Model.mk (((a0 + b0) % glPrime : Nat) : Ix.Cert.MultiStark.Fp)
    (((a1 + b1) % glPrime : Nat) : Ix.Cert.MultiStark.Fp)
    (((a2 + b2) % glPrime : Nat) : Ix.Cert.MultiStark.Fp) =
    CertiFri.P3.Fp3Model.mk ((a0 : Ix.Cert.MultiStark.Fp) + (b0 : Ix.Cert.MultiStark.Fp))
      ((a1 : Ix.Cert.MultiStark.Fp) + (b1 : Ix.Cert.MultiStark.Fp))
      ((a2 : Ix.Cert.MultiStark.Fp) + (b2 : Ix.Cert.MultiStark.Fp))
  congr 1
  · exact hmod a0 b0
  · exact hmod a1 b1
  · exact hmod a2 b2

theorem extGlToK_eq_iff (a b : ExtGl) :
    extEq a b = 1 ↔ extGlToK a = extGlToK b := by
  rw [extEq_eq_one_iff]
  rcases a with ⟨a0, a1, a2⟩
  rcases b with ⟨b0, b1, b2⟩
  constructor
  · rintro ⟨h0, h1, h2⟩
    change CertiFri.P3.Fp3Model.mk _ _ _ = CertiFri.P3.Fp3Model.mk _ _ _
    congr 1
    · exact (natCast_fp_eq_iff a0 b0).mpr h0
    · exact (natCast_fp_eq_iff a1 b1).mpr h1
    · exact (natCast_fp_eq_iff a2 b2).mpr h2
  · intro h
    injection h with h0 h1 h2
    exact ⟨(natCast_fp_eq_iff a0 b0).mp h0, (natCast_fp_eq_iff a1 b1).mp h1,
      (natCast_fp_eq_iff a2 b2).mp h2⟩

theorem extGlToK_isZero_iff (a : ExtGl) :
    extIsZero a = 1 ↔ extGlToK a = (0 : Ix.Cert.MultiStark.K) := by
  rw [extIsZero_eq_one_iff]
  rcases a with ⟨a0, a1, a2⟩
  have h0 : ∀ x : Nat, ((x : Ix.Cert.MultiStark.Fp) = 0) ↔ x % glPrime = 0 := by
    intro x
    simpa [Nat.zero_mod] using natCast_fp_eq_iff x 0
  constructor
  · rintro ⟨ha0, ha1, ha2⟩
    change CertiFri.P3.Fp3Model.mk _ _ _ = CertiFri.P3.Fp3Model.mk 0 0 0
    congr 1
    · exact (h0 a0).mpr ha0
    · exact (h0 a1).mpr ha1
    · exact (h0 a2).mpr ha2
  · intro h
    injection h with ha0 ha1 ha2
    exact ⟨(h0 a0).mp ha0, (h0 a1).mp ha1, (h0 a2).mp ha2⟩

/-! ### Big-Endian 32-Byte Address Order (`aggrAddressOrder_spec`) -/

/-- Exact 8-word big-endian integer representation of a 32-byte `DigestBytes` (256-bit key). -/
def aggrAddressKey (a : DigestBytes) : Nat :=
  let c0 := packBe4 a.d0.b0 a.d0.b1 a.d0.b2 a.d0.b3
  let c1 := packBe4 a.d0.b4 a.d0.b5 a.d0.b6 a.d0.b7
  let c2 := packBe4 a.d1.b0 a.d1.b1 a.d1.b2 a.d1.b3
  let c3 := packBe4 a.d1.b4 a.d1.b5 a.d1.b6 a.d1.b7
  let c4 := packBe4 a.d2.b0 a.d2.b1 a.d2.b2 a.d2.b3
  let c5 := packBe4 a.d2.b4 a.d2.b5 a.d2.b6 a.d2.b7
  let c6 := packBe4 a.d3.b0 a.d3.b1 a.d3.b2 a.d3.b3
  let c7 := packBe4 a.d3.b4 a.d3.b5 a.d3.b6 a.d3.b7
  c0 * 2 ^ 224 + c1 * 2 ^ 192 + c2 * 2 ^ 160 + c3 * 2 ^ 128 +
  c4 * 2 ^ 96 + c5 * 2 ^ 64 + c6 * 2 ^ 32 + c7

private theorem packBe4_lt {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    packBe4 a b c d < 2 ^ 32 := by
  unfold packBe4; omega

private theorem packBe4_inj {a0 a1 a2 a3 b0 b1 b2 b3 : Nat}
    (_ha0 : a0 < 256) (ha1 : a1 < 256) (ha2 : a2 < 256) (ha3 : a3 < 256)
    (_hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (hb3 : b3 < 256)
    (h : packBe4 a0 a1 a2 a3 = packBe4 b0 b1 b2 b3) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  unfold packBe4 at h
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem lex_step {B a0 b0 a1 b1 : Nat} (ha1 : a1 < B) (hb1 : b1 < B) :
    (a0 * B + a1 < b0 * B + b1 ↔ a0 < b0 ∨ (a0 = b0 ∧ a1 < b1)) ∧
    (a0 * B + a1 = b0 * B + b1 ↔ a0 = b0 ∧ a1 = b1) := by
  constructor
  · constructor
    · intro h
      by_cases hlt : a0 < b0
      · exact Or.inl hlt
      · by_cases heq : a0 = b0
        · subst heq; exact Or.inr ⟨rfl, by omega⟩
        · have hge : b0 + 1 ≤ a0 := by omega
          have hmul : (b0 + 1) * B ≤ a0 * B := Nat.mul_le_mul_right B hge
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
    · rintro (hlt | ⟨rfl, h1⟩)
      · have hle : a0 + 1 ≤ b0 := by omega
        have hmul : (a0 + 1) * B ≤ b0 * B := Nat.mul_le_mul_right B hle
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      · omega
  · constructor
    · intro h
      by_cases hlt : a0 < b0
      · have hle : a0 + 1 ≤ b0 := by omega
        have hmul : (a0 + 1) * B ≤ b0 * B := Nat.mul_le_mul_right B hle
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      · by_cases hgt : b0 < a0
        · have hle : b0 + 1 ≤ a0 := by omega
          have hmul : (b0 + 1) * B ≤ a0 * B := Nat.mul_le_mul_right B hle
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        · have heq : a0 = b0 := by omega
          subst heq; exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, rfl⟩; rfl

private theorem cmpU32_spec (x y : Nat) :
    (cmpU32 x y = 0 ↔ x < y) ∧ (cmpU32 x y = 1 ↔ x = y) ∧ (cmpU32 x y = 2 ↔ y < x) := by
  unfold cmpU32
  by_cases hxy : x = y
  · subst hxy; simp
  · have hbeq : (x == y) = false := beq_false_of_ne hxy
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : x < y
    · simp [hlt]; omega
    · simp [hlt]; omega

private theorem aggrAddressKey_step_lt {c1 c2 c3 c4 c5 c6 c7 : Nat}
    (h1 : c1 < 2^32) (h2 : c2 < 2^32) (h3 : c3 < 2^32)
    (h4 : c4 < 2^32) (h5 : c5 < 2^32) (h6 : c6 < 2^32) (h7 : c7 < 2^32) :
    c1 * 2^192 + (c2 * 2^160 + (c3 * 2^128 + (c4 * 2^96 + (c5 * 2^64 + (c6 * 2^32 + c7))))) < 2^224 ∧
    c2 * 2^160 + (c3 * 2^128 + (c4 * 2^96 + (c5 * 2^64 + (c6 * 2^32 + c7)))) < 2^192 ∧
    c3 * 2^128 + (c4 * 2^96 + (c5 * 2^64 + (c6 * 2^32 + c7))) < 2^160 ∧
    c4 * 2^96 + (c5 * 2^64 + (c6 * 2^32 + c7)) < 2^128 ∧
    c5 * 2^64 + (c6 * 2^32 + c7) < 2^96 ∧
    c6 * 2^32 + c7 < 2^64 := by
  have b6 : c6 * 2^32 + c7 < 2^64 := by
    have : c6 ≤ 2^32 - 1 := by omega
    calc c6 * 2^32 + c7 < (2^32 - 1) * 2^32 + 2^32 := by nlinarith
      _ = 2^64 := by norm_num
  have b5 : c5 * 2^64 + (c6 * 2^32 + c7) < 2^96 := by
    have : c5 ≤ 2^32 - 1 := by omega
    calc c5 * 2^64 + (c6 * 2^32 + c7) < (2^32 - 1) * 2^64 + 2^64 := by nlinarith
      _ = 2^96 := by norm_num
  have b4 : c4 * 2^96 + (c5 * 2^64 + (c6 * 2^32 + c7)) < 2^128 := by
    have : c4 ≤ 2^32 - 1 := by omega
    calc c4 * 2^96 + (c5 * 2^64 + (c6 * 2^32 + c7)) < (2^32 - 1) * 2^96 + 2^96 := by nlinarith
      _ = 2^128 := by norm_num
  have b3 : c3 * 2^128 + (c4 * 2^96 + (c5 * 2^64 + (c6 * 2^32 + c7))) < 2^160 := by
    have : c3 ≤ 2^32 - 1 := by omega
    calc c3 * 2^128 + (c4 * 2^96 + (c5 * 2^64 + (c6 * 2^32 + c7))) < (2^32 - 1) * 2^128 + 2^128 := by nlinarith
      _ = 2^160 := by norm_num
  have b2 : c2 * 2^160 + (c3 * 2^128 + (c4 * 2^96 + (c5 * 2^64 + (c6 * 2^32 + c7)))) < 2^192 := by
    have : c2 ≤ 2^32 - 1 := by omega
    calc c2 * 2^160 + (c3 * 2^128 + (c4 * 2^96 + (c5 * 2^64 + (c6 * 2^32 + c7))))
        < (2^32 - 1) * 2^160 + 2^160 := by nlinarith
      _ = 2^192 := by norm_num
  have b1 : c1 * 2^192 + (c2 * 2^160 + (c3 * 2^128 + (c4 * 2^96 + (c5 * 2^64 + (c6 * 2^32 + c7))))) < 2^224 := by
    have : c1 ≤ 2^32 - 1 := by omega
    calc c1 * 2^192 + (c2 * 2^160 + (c3 * 2^128 + (c4 * 2^96 + (c5 * 2^64 + (c6 * 2^32 + c7)))))
        < (2^32 - 1) * 2^192 + 2^192 := by nlinarith
      _ = 2^224 := by norm_num
  exact ⟨b1, b2, b3, b4, b5, b6⟩

/-- Exact characterization of `aggrAddressOrder` on valid 32-byte addresses:
`0 ↔ key a < key b`, `1 ↔ a = b`, `2 ↔ key b < key a`. -/
theorem aggrAddressOrder_spec {a b : DigestBytes}
    (ha : ValidDigestBytes a) (hb : ValidDigestBytes b) :
    (aggrAddressOrder a b = 0 ↔ aggrAddressKey a < aggrAddressKey b) ∧
    (aggrAddressOrder a b = 1 ↔ a = b) ∧
    (aggrAddressOrder a b = 2 ↔ aggrAddressKey b < aggrAddressKey a) := by
  have ha1 := packBe4_lt ha.1.2.2.2.2.1 ha.1.2.2.2.2.2.1 ha.1.2.2.2.2.2.2.1 ha.1.2.2.2.2.2.2.2
  have ha2 := packBe4_lt ha.2.1.1 ha.2.1.2.1 ha.2.1.2.2.1 ha.2.1.2.2.2.1
  have ha3 := packBe4_lt ha.2.1.2.2.2.2.1 ha.2.1.2.2.2.2.2.1 ha.2.1.2.2.2.2.2.2.1 ha.2.1.2.2.2.2.2.2.2
  have ha4 := packBe4_lt ha.2.2.1.1 ha.2.2.1.2.1 ha.2.2.1.2.2.1 ha.2.2.1.2.2.2.1
  have ha5 := packBe4_lt ha.2.2.1.2.2.2.2.1 ha.2.2.1.2.2.2.2.2.1 ha.2.2.1.2.2.2.2.2.2.1 ha.2.2.1.2.2.2.2.2.2.2
  have ha6 := packBe4_lt ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1
  have ha7 := packBe4_lt ha.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2
  have hb1 := packBe4_lt hb.1.2.2.2.2.1 hb.1.2.2.2.2.2.1 hb.1.2.2.2.2.2.2.1 hb.1.2.2.2.2.2.2.2
  have hb2 := packBe4_lt hb.2.1.1 hb.2.1.2.1 hb.2.1.2.2.1 hb.2.1.2.2.2.1
  have hb3 := packBe4_lt hb.2.1.2.2.2.2.1 hb.2.1.2.2.2.2.2.1 hb.2.1.2.2.2.2.2.2.1 hb.2.1.2.2.2.2.2.2.2
  have hb4 := packBe4_lt hb.2.2.1.1 hb.2.2.1.2.1 hb.2.2.1.2.2.1 hb.2.2.1.2.2.2.1
  have hb5 := packBe4_lt hb.2.2.1.2.2.2.2.1 hb.2.2.1.2.2.2.2.2.1 hb.2.2.1.2.2.2.2.2.2.1 hb.2.2.1.2.2.2.2.2.2.2
  have hb6 := packBe4_lt hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1
  have hb7 := packBe4_lt hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2
  have hba := aggrAddressKey_step_lt ha1 ha2 ha3 ha4 ha5 ha6 ha7
  have hbb := aggrAddressKey_step_lt hb1 hb2 hb3 hb4 hb5 hb6 hb7
  have heqChunks :
      (packBe4 a.d0.b0 a.d0.b1 a.d0.b2 a.d0.b3 = packBe4 b.d0.b0 b.d0.b1 b.d0.b2 b.d0.b3 ∧
       packBe4 a.d0.b4 a.d0.b5 a.d0.b6 a.d0.b7 = packBe4 b.d0.b4 b.d0.b5 b.d0.b6 b.d0.b7 ∧
       packBe4 a.d1.b0 a.d1.b1 a.d1.b2 a.d1.b3 = packBe4 b.d1.b0 b.d1.b1 b.d1.b2 b.d1.b3 ∧
       packBe4 a.d1.b4 a.d1.b5 a.d1.b6 a.d1.b7 = packBe4 b.d1.b4 b.d1.b5 b.d1.b6 b.d1.b7 ∧
       packBe4 a.d2.b0 a.d2.b1 a.d2.b2 a.d2.b3 = packBe4 b.d2.b0 b.d2.b1 b.d2.b2 b.d2.b3 ∧
       packBe4 a.d2.b4 a.d2.b5 a.d2.b6 a.d2.b7 = packBe4 b.d2.b4 b.d2.b5 b.d2.b6 b.d2.b7 ∧
       packBe4 a.d3.b0 a.d3.b1 a.d3.b2 a.d3.b3 = packBe4 b.d3.b0 b.d3.b1 b.d3.b2 b.d3.b3 ∧
       packBe4 a.d3.b4 a.d3.b5 a.d3.b6 a.d3.b7 = packBe4 b.d3.b4 b.d3.b5 b.d3.b6 b.d3.b7) ↔ a = b := by
    constructor
    · rintro ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
      have q0 := packBe4_inj ha.1.1 ha.1.2.1 ha.1.2.2.1 ha.1.2.2.2.1 hb.1.1 hb.1.2.1 hb.1.2.2.1 hb.1.2.2.2.1 e0
      have q1 := packBe4_inj ha.1.2.2.2.2.1 ha.1.2.2.2.2.2.1 ha.1.2.2.2.2.2.2.1 ha.1.2.2.2.2.2.2.2
        hb.1.2.2.2.2.1 hb.1.2.2.2.2.2.1 hb.1.2.2.2.2.2.2.1 hb.1.2.2.2.2.2.2.2 e1
      have q2 := packBe4_inj ha.2.1.1 ha.2.1.2.1 ha.2.1.2.2.1 ha.2.1.2.2.2.1 hb.2.1.1 hb.2.1.2.1 hb.2.1.2.2.1 hb.2.1.2.2.2.1 e2
      have q3 := packBe4_inj ha.2.1.2.2.2.2.1 ha.2.1.2.2.2.2.2.1 ha.2.1.2.2.2.2.2.2.1 ha.2.1.2.2.2.2.2.2.2
        hb.2.1.2.2.2.2.1 hb.2.1.2.2.2.2.2.1 hb.2.1.2.2.2.2.2.2.1 hb.2.1.2.2.2.2.2.2.2 e3
      have q4 := packBe4_inj ha.2.2.1.1 ha.2.2.1.2.1 ha.2.2.1.2.2.1 ha.2.2.1.2.2.2.1
        hb.2.2.1.1 hb.2.2.1.2.1 hb.2.2.1.2.2.1 hb.2.2.1.2.2.2.1 e4
      have q5 := packBe4_inj ha.2.2.1.2.2.2.2.1 ha.2.2.1.2.2.2.2.2.1 ha.2.2.1.2.2.2.2.2.2.1 ha.2.2.1.2.2.2.2.2.2.2
        hb.2.2.1.2.2.2.2.1 hb.2.2.1.2.2.2.2.2.1 hb.2.2.1.2.2.2.2.2.2.1 hb.2.2.1.2.2.2.2.2.2.2 e5
      have q6 := packBe4_inj ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1
        hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 e6
      have q7 := packBe4_inj ha.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2
        hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2 e7
      rcases a with ⟨⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩,
        ⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩⟩
      rcases b with ⟨⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩,
        ⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩⟩
      dsimp only at q0 q1 q2 q3 q4 q5 q6 q7
      rcases q0 with ⟨rfl, rfl, rfl, rfl⟩; rcases q1 with ⟨rfl, rfl, rfl, rfl⟩
      rcases q2 with ⟨rfl, rfl, rfl, rfl⟩; rcases q3 with ⟨rfl, rfl, rfl, rfl⟩
      rcases q4 with ⟨rfl, rfl, rfl, rfl⟩; rcases q5 with ⟨rfl, rfl, rfl, rfl⟩
      rcases q6 with ⟨rfl, rfl, rfl, rfl⟩; rcases q7 with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hstep : ∀ (a0 b0 : Nat) {B a1 b1 r : Nat}, a1 < B → b1 < B →
      ((r = 0 ↔ a1 < b1) ∧ (r = 1 ↔ a1 = b1) ∧ (r = 2 ↔ b1 < a1)) →
      let out := if cmpU32 a0 b0 != 1 then cmpU32 a0 b0 else r
      (out = 0 ↔ a0 * B + a1 < b0 * B + b1) ∧
      (out = 1 ↔ a0 = b0 ∧ a1 = b1) ∧
      (out = 2 ↔ b0 * B + b1 < a0 * B + a1) := by
    intro a0 b0 B a1 b1 r h1 h2 hr
    dsimp only
    have hc := cmpU32_spec a0 b0
    have hl := lex_step (a0 := a0) (b0 := b0) h1 h2
    have hlr := lex_step (a0 := b0) (b0 := a0) h2 h1
    by_cases heq : a0 = b0
    · have h1c : cmpU32 a0 b0 = 1 := hc.2.1.mpr heq
      rw [h1c]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [hl.1, heq]; simp [hr.1]
      · simp [heq, hr.2.1]
      · rw [hlr.1, heq]; simp [hr.2.2]
    · have hne1 : cmpU32 a0 b0 ≠ 1 := fun h => heq (hc.2.1.mp h)
      have hbne : (cmpU32 a0 b0 != 1) = true := bne_iff_ne.mpr hne1
      simp only [hbne, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [hc.1, hl.1]; simp [heq]
      · simp [hne1, heq]
      · rw [hc.2.2, hlr.1]; simp [Ne.symm heq]
  have s7 := cmpU32_spec (packBe4 a.d3.b4 a.d3.b5 a.d3.b6 a.d3.b7) (packBe4 b.d3.b4 b.d3.b5 b.d3.b6 b.d3.b7)
  have s6 := hstep (packBe4 a.d3.b0 a.d3.b1 a.d3.b2 a.d3.b3) (packBe4 b.d3.b0 b.d3.b1 b.d3.b2 b.d3.b3) ha7 hb7 s7
  have s5 := hstep (packBe4 a.d2.b4 a.d2.b5 a.d2.b6 a.d2.b7) (packBe4 b.d2.b4 b.d2.b5 b.d2.b6 b.d2.b7)
    hba.2.2.2.2.2 hbb.2.2.2.2.2 ⟨s6.1, by rw [s6.2.1, (lex_step ha7 hb7).2], s6.2.2⟩
  have s4 := hstep (packBe4 a.d2.b0 a.d2.b1 a.d2.b2 a.d2.b3) (packBe4 b.d2.b0 b.d2.b1 b.d2.b2 b.d2.b3)
    hba.2.2.2.2.1 hbb.2.2.2.2.1 ⟨s5.1, by rw [s5.2.1, (lex_step hba.2.2.2.2.2 hbb.2.2.2.2.2).2], s5.2.2⟩
  have s3 := hstep (packBe4 a.d1.b4 a.d1.b5 a.d1.b6 a.d1.b7) (packBe4 b.d1.b4 b.d1.b5 b.d1.b6 b.d1.b7)
    hba.2.2.2.1 hbb.2.2.2.1 ⟨s4.1, by rw [s4.2.1, (lex_step hba.2.2.2.2.1 hbb.2.2.2.2.1).2], s4.2.2⟩
  have s2 := hstep (packBe4 a.d1.b0 a.d1.b1 a.d1.b2 a.d1.b3) (packBe4 b.d1.b0 b.d1.b1 b.d1.b2 b.d1.b3)
    hba.2.2.1 hbb.2.2.1 ⟨s3.1, by rw [s3.2.1, (lex_step hba.2.2.2.1 hbb.2.2.2.1).2], s3.2.2⟩
  have s1 := hstep (packBe4 a.d0.b4 a.d0.b5 a.d0.b6 a.d0.b7) (packBe4 b.d0.b4 b.d0.b5 b.d0.b6 b.d0.b7)
    hba.2.1 hbb.2.1 ⟨s2.1, by rw [s2.2.1, (lex_step hba.2.2.1 hbb.2.2.1).2], s2.2.2⟩
  have s0 := hstep (packBe4 a.d0.b0 a.d0.b1 a.d0.b2 a.d0.b3) (packBe4 b.d0.b0 b.d0.b1 b.d0.b2 b.d0.b3)
    hba.1 hbb.1 ⟨s1.1, by rw [s1.2.1, (lex_step hba.2.1 hbb.2.1).2], s1.2.2⟩
  have hkeyA : aggrAddressKey a =
      packBe4 a.d0.b0 a.d0.b1 a.d0.b2 a.d0.b3 * 2 ^ 224 +
      (packBe4 a.d0.b4 a.d0.b5 a.d0.b6 a.d0.b7 * 2 ^ 192 +
      (packBe4 a.d1.b0 a.d1.b1 a.d1.b2 a.d1.b3 * 2 ^ 160 +
      (packBe4 a.d1.b4 a.d1.b5 a.d1.b6 a.d1.b7 * 2 ^ 128 +
      (packBe4 a.d2.b0 a.d2.b1 a.d2.b2 a.d2.b3 * 2 ^ 96 +
      (packBe4 a.d2.b4 a.d2.b5 a.d2.b6 a.d2.b7 * 2 ^ 64 +
      (packBe4 a.d3.b0 a.d3.b1 a.d3.b2 a.d3.b3 * 2 ^ 32 +
       packBe4 a.d3.b4 a.d3.b5 a.d3.b6 a.d3.b7)))))) := by
    unfold aggrAddressKey; simp only [Nat.add_assoc]
  have hkeyB : aggrAddressKey b =
      packBe4 b.d0.b0 b.d0.b1 b.d0.b2 b.d0.b3 * 2 ^ 224 +
      (packBe4 b.d0.b4 b.d0.b5 b.d0.b6 b.d0.b7 * 2 ^ 192 +
      (packBe4 b.d1.b0 b.d1.b1 b.d1.b2 b.d1.b3 * 2 ^ 160 +
      (packBe4 b.d1.b4 b.d1.b5 b.d1.b6 b.d1.b7 * 2 ^ 128 +
      (packBe4 b.d2.b0 b.d2.b1 b.d2.b2 b.d2.b3 * 2 ^ 96 +
      (packBe4 b.d2.b4 b.d2.b5 b.d2.b6 b.d2.b7 * 2 ^ 64 +
      (packBe4 b.d3.b0 b.d3.b1 b.d3.b2 b.d3.b3 * 2 ^ 32 +
       packBe4 b.d3.b4 b.d3.b5 b.d3.b6 b.d3.b7)))))) := by
    unfold aggrAddressKey; simp only [Nat.add_assoc]
  have hkeyEq : aggrAddressKey a = aggrAddressKey b ↔ a = b := by
    rw [hkeyA, hkeyB]
    rw [(lex_step hba.1 hbb.1).2, (lex_step hba.2.1 hbb.2.1).2,
        (lex_step hba.2.2.1 hbb.2.2.1).2, (lex_step hba.2.2.2.1 hbb.2.2.2.1).2,
        (lex_step hba.2.2.2.2.1 hbb.2.2.2.2.1).2, (lex_step hba.2.2.2.2.2 hbb.2.2.2.2.2).2,
        (lex_step ha7 hb7).2]
    exact heqChunks
  have h1eq : aggrAddressOrder a b = 1 ↔ aggrAddressKey a = aggrAddressKey b := by
    rw [hkeyA, hkeyB, (lex_step hba.1 hbb.1).2]
    exact s0.2.1
  exact ⟨by rw [hkeyA, hkeyB]; exact s0.1, h1eq.trans hkeyEq, by rw [hkeyA, hkeyB]; exact s0.2.2⟩

theorem aggrAddressKey_inj {a b : DigestBytes}
    (ha : ValidDigestBytes a) (hb : ValidDigestBytes b)
    (h : aggrAddressKey a = aggrAddressKey b) : a = b := by
  have hs := aggrAddressOrder_spec ha hb
  have hne0 : aggrAddressOrder a b ≠ 0 := by
    intro h0; have hlt := hs.1.mp h0; rw [h] at hlt; exact Nat.lt_irrefl _ hlt
  have hne2 : aggrAddressOrder a b ≠ 2 := by
    intro h2; have hlt := hs.2.2.mp h2; rw [h] at hlt; exact Nat.lt_irrefl _ hlt
  have h012 : aggrAddressOrder a b = 0 ∨ aggrAddressOrder a b = 1 ∨ aggrAddressOrder a b = 2 := by
    have hc : ∀ x y, cmpU32 x y = 0 ∨ cmpU32 x y = 1 ∨ cmpU32 x y = 2 := fun x y => by
      unfold cmpU32; split <;> [exact Or.inr (Or.inl rfl); (split <;> simp)]
    unfold aggrAddressOrder
    extract_lets
    split; · exact hc _ _
    split; · exact hc _ _
    split; · exact hc _ _
    split; · exact hc _ _
    split; · exact hc _ _
    split; · exact hc _ _
    split; · exact hc _ _
    exact hc _ _
  rcases h012 with h0 | h1 | h2
  · exact absurd h0 hne0
  · exact hs.2.1.mp h1
  · exact absurd h2 hne2

/-! ## Section 2: Canonical Trees, Sorted Set Operations, Allowed Blob, & Shape Soundness -/

/-- Strictly ascending order on `DigestBytesList` under `aggrAddressKey`. -/
def StrictSorted : DigestBytesList → Prop
  | .nil => True
  | .cons a rest =>
    (∀ b, digestBytesListMem b rest → aggrAddressKey a < aggrAddressKey b) ∧ StrictSorted rest

theorem validDigestList_mem {xs : DigestBytesList} {x : DigestBytes}
    (hv : ValidDigestList xs) (hm : digestBytesListMem x xs) : ValidDigestBytes x := by
  induction xs with
  | nil => cases hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with rfl | htl
    · exact hv.1
    · exact ih hv.2 htl

theorem validDigestList_append {xs ys : DigestBytesList}
    (hx : ValidDigestList xs) (hy : ValidDigestList ys) :
    ValidDigestList (digestBytesListAppend xs ys) := by
  induction xs with
  | nil => exact hy
  | cons a rest ih => exact ⟨hx.1, ih hx.2⟩

theorem aggrAssertStrictSorted_sound :
    ∀ (xs : DigestBytesList), ValidDigestList xs → aggrAssertStrictSorted xs = 1 → StrictSorted xs
  | .nil, _, _ => trivial
  | .cons a .nil, _, _ => ⟨(fun _ h => by cases h), trivial⟩
  | .cons a (.cons b rest), hv, hok => by
    unfold aggrAssertStrictSorted at hok
    by_cases hab : aggrAddressOrder a b = 0
    · simp only [hab, beq_self_eq_true, ↓reduceIte] at hok
      have hsr := aggrAssertStrictSorted_sound (.cons b rest) hv.2 hok
      have hlt : aggrAddressKey a < aggrAddressKey b := (aggrAddressOrder_spec hv.1 hv.2.1).1.mp hab
      refine ⟨fun c hc => ?_, hsr⟩
      rcases List.mem_cons.mp hc with rfl | htl
      · exact hlt
      · exact Nat.lt_trans hlt (hsr.1 c htl)
    · have hbf : (aggrAddressOrder a b == 0) = false := beq_false_of_ne hab
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hok; cases hok

private theorem aggrParseTreeBodyFuel_ok_01 :
    ∀ k bs, (aggrParseTreeBodyFuel k bs).ok = 0 ∨ (aggrParseTreeBodyFuel k bs).ok = 1
  | 0, _ => Or.inl rfl
  | _ + 1, bs => by
    unfold aggrParseTreeBodyFuel; dsimp only
    split
    · exact Or.inl rfl
    · split
      · split <;> [exact Or.inl rfl; exact Or.inr rfl]
      · split
        · exact Or.inr rfl
        · split
          · split
            · exact Or.inl rfl
            · split <;> [exact Or.inl rfl; exact Or.inr rfl]
          · exact Or.inl rfl

theorem aggrParseTreeBodyFuel_valid :
    ∀ (fuel : Nat) (s : ByteList),
      (aggrParseTreeBodyFuel fuel s).ok = 1 →
      ValidDigestList (aggrParseTreeBodyFuel fuel s).val
  | 0, _, hok => by simp [aggrParseTreeBodyFuel] at hok
  | fuel + 1, s, hok => by
    unfold aggrParseTreeBodyFuel at hok ⊢; dsimp only at hok ⊢
    by_cases ht0 : (readU8 s).ok = 0
    · simp [ht0] at hok
    · have ht0f : ((readU8 s).ok == 0) = false := beq_false_of_ne ht0
      simp only [ht0f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases hv0 : (readU8 s).val = 0
      · simp only [hv0, beq_self_eq_true, ↓reduceIte] at hok ⊢
        by_cases ha0 : (readDigest (readU8 s).rest).ok = 0
        · simp [ha0] at hok
        · have ha1 := (readDigest_ok_zero_or_one _).resolve_left ha0
          have ha0f : ((readDigest (readU8 s).rest).ok == 0) = false := beq_false_of_ne ha0
          simp only [ha0f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          exact ⟨(readDigest_sound _ ha1).1, trivial⟩
      · have hv0f : ((readU8 s).val == 0) = false := beq_false_of_ne hv0
        simp only [hv0f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        by_cases hv1 : (readU8 s).val = 1
        · simp only [hv1, beq_self_eq_true, ↓reduceIte] at hok ⊢; trivial
        · have hv1f : ((readU8 s).val == 1) = false := beq_false_of_ne hv1
          simp only [hv1f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          by_cases hv2 : (readU8 s).val = 2
          · simp only [hv2, beq_self_eq_true, ↓reduceIte] at hok ⊢
            by_cases hl0 : (aggrParseTreeBodyFuel fuel (readU8 s).rest).ok = 0
            · simp [hl0] at hok
            · have hl0f : ((aggrParseTreeBodyFuel fuel (readU8 s).rest).ok == 0) = false := beq_false_of_ne hl0
              simp only [hl0f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              by_cases hr0 : (aggrParseTreeBodyFuel fuel (aggrParseTreeBodyFuel fuel (readU8 s).rest).rest).ok = 0
              · simp [hr0] at hok
              · have hr0f : ((aggrParseTreeBodyFuel fuel (aggrParseTreeBodyFuel fuel (readU8 s).rest).rest).ok == 0) = false :=
                  beq_false_of_ne hr0
                simp only [hr0f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                exact validDigestList_append
                  (aggrParseTreeBodyFuel_valid fuel _ ((aggrParseTreeBodyFuel_ok_01 _ _).resolve_left hl0))
                  (aggrParseTreeBodyFuel_valid fuel _ ((aggrParseTreeBodyFuel_ok_01 _ _).resolve_left hr0))
          · have hv2f : ((readU8 s).val == 2) = false := beq_false_of_ne hv2
            simp only [hv2f, Bool.false_eq_true, ↓reduceIte] at hok; cases hok

/-- Soundness of `aggrCheckCanonicalTree`: returns a non-empty, valid, strictly sorted leaf list
whose canonical Merkle root equals `root`. -/
theorem aggrCheckCanonicalTree_sound (root : DigestBytes) (treeBytes : ByteList)
    (hok : (aggrCheckCanonicalTree root treeBytes).ok = 1) :
    let r := aggrCheckCanonicalTree root treeBytes
    r.val ≠ .nil ∧ ValidDigestList r.val ∧ StrictSorted r.val ∧
    aggrCanonicalRoot r.val = root := by
  unfold aggrCheckCanonicalTree at hok ⊢; dsimp only at hok ⊢
  split at hok
  · cases hok
  · rename_i ht; rw [ite_eq_right ht]
    split at hok
    · cases hok
    · rename_i hrb0; rw [ite_eq_right hrb0]
      have hrbOk := (aggrParseTreeBodyFuel_ok_01 _ _).resolve_left (by simpa [beq_iff_eq] using hrb0)
      have hvalid := aggrParseTreeBodyFuel_valid _ _ hrbOk
      cases hrest : (aggrParseTreeBodyFuel (byteListLen (readU8 treeBytes).rest + 1) (readU8 treeBytes).rest).rest with
      | cons _ _ => simp [hrest] at hok
      | nil =>
        simp only [hrest] at hok ⊢
        cases hval : (aggrParseTreeBodyFuel (byteListLen (readU8 treeBytes).rest + 1) (readU8 treeBytes).rest).val with
        | nil => simp [hval] at hok
        | cons hd tl =>
          simp only [hval] at hok hvalid ⊢
          split at hok
          · cases hok
          · rename_i hsort; rw [ite_eq_right hsort]
            split at hok
            · cases hok
            · rename_i hroot; rw [ite_eq_right hroot]
              have hsort01 : ∀ xs, aggrAssertStrictSorted xs = 0 ∨ aggrAssertStrictSorted xs = 1 := by
                intro xs; induction xs with
                | nil => exact Or.inr rfl
                | cons a r ih =>
                  cases r with
                  | nil => exact Or.inr rfl
                  | cons b r' =>
                    unfold aggrAssertStrictSorted; dsimp only
                    split
                    · exact ih
                    · exact Or.inl rfl
              have hsort1 := (hsort01 _).resolve_left (by simpa [beq_iff_eq] using hsort)
              have hroot1 := (digestBytesEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hroot)
              exact ⟨by simp, hvalid, aggrAssertStrictSorted_sound _ hvalid hsort1,
                (digestBytesEq_eq_one_iff _ _).mp hroot1⟩

theorem aggrCheckOptionalTree_sound (optRoot : OptAddr) (treeBytes : ByteList)
    (hok : (aggrCheckOptionalTree optRoot treeBytes).ok = 1) :
    let r := aggrCheckOptionalTree optRoot treeBytes
    ValidDigestList r.val ∧ StrictSorted r.val ∧
    (optRoot = .none → r.val = .nil) ∧
    (∀ root, optRoot = .some root → r.val ≠ .nil ∧ aggrCanonicalRoot r.val = root) := by
  cases optRoot with
  | none => exact ⟨trivial, trivial, (fun _ => rfl), (fun _ h => by cases h)⟩
  | some root =>
    obtain ⟨hne, hv, hs, hr⟩ := aggrCheckCanonicalTree_sound root treeBytes hok
    exact ⟨hv, hs, (fun h => by cases h), (fun _ h => by injection h with h; subst h; exact ⟨hne, hr⟩)⟩

theorem aggrAssertSameList_eq_one_iff (a b : DigestBytesList) :
    aggrAssertSameList a b = 1 ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [aggrAssertSameList]
  | cons x ar ih =>
    cases b with
    | nil => simp [aggrAssertSameList]
    | cons y br =>
      unfold aggrAssertSameList
      by_cases hxy : digestBytesEq x y = 1
      · simp only [hxy, beq_self_eq_true, ↓reduceIte, ih, DigestBytesList.cons.injEq]
        rw [(digestBytesEq_eq_one_iff x y).mp hxy]; simp
      · have hbf : (digestBytesEq x y == 1) = false := beq_false_of_ne hxy
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, DigestBytesList.cons.injEq]
        exact ⟨(fun h => by cases h), fun ⟨heq, _⟩ => absurd ((digestBytesEq_eq_one_iff x y).mpr heq) hxy⟩

theorem aggrAssertUnionFuel_sound :
    ∀ (fuel : Nat) (left right output : DigestBytesList),
      ValidDigestList left → ValidDigestList right →
      aggrAssertUnionFuel fuel left right output = 1 →
      ∀ x, digestBytesListMem x output ↔ digestBytesListMem x left ∨ digestBytesListMem x right
  | 0, _, _, _, _, _, hok => by simp [aggrAssertUnionFuel] at hok
  | fuel + 1, .nil, right, output, _, _, hok => by
    unfold aggrAssertUnionFuel at hok
    have heq := (aggrAssertSameList_eq_one_iff right output).mp hok; subst heq
    intro x; simp [digestBytesListMem, digestBytesListToList]
  | fuel + 1, .cons a ar, .nil, output, _, _, hok => by
    unfold aggrAssertUnionFuel at hok
    have heq := (aggrAssertSameList_eq_one_iff (.cons a ar) output).mp hok; subst heq
    intro x; simp [digestBytesListMem, digestBytesListToList]
  | fuel + 1, .cons _ _, .cons _ _, .nil, _, _, hok => by simp [aggrAssertUnionFuel] at hok
  | fuel + 1, .cons a ar, .cons b br, .cons o or_, hvL, hvR, hok => by
    unfold aggrAssertUnionFuel at hok; dsimp only at hok
    by_cases h0 : aggrAddressOrder a b = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte] at hok
      by_cases hao : digestBytesEq a o = 1
      · simp only [hao, beq_self_eq_true, ↓reduceIte] at hok
        have hEqAO := (digestBytesEq_eq_one_iff a o).mp hao; subst hEqAO
        have ih := aggrAssertUnionFuel_sound fuel ar (.cons b br) or_ hvL.2 hvR hok
        intro x; simp only [digestBytesListMem, digestBytesListToList, List.mem_cons] at ih ⊢
        rw [ih x]; tauto
      · have hf : (digestBytesEq a o == 1) = false := beq_false_of_ne hao
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok; cases hok
    · have h0f : (aggrAddressOrder a b == 0) = false := beq_false_of_ne h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h1 : aggrAddressOrder a b = 1
      · simp only [h1, beq_self_eq_true, ↓reduceIte] at hok
        have hab := (aggrAddressOrder_spec hvL.1 hvR.1).2.1.mp h1; subst hab
        by_cases hao : digestBytesEq a o = 1
        · simp only [hao, beq_self_eq_true, ↓reduceIte] at hok
          have hEqAO := (digestBytesEq_eq_one_iff a o).mp hao; subst hEqAO
          have ih := aggrAssertUnionFuel_sound fuel ar br or_ hvL.2 hvR.2 hok
          intro x; simp only [digestBytesListMem, digestBytesListToList, List.mem_cons] at ih ⊢
          rw [ih x]; tauto
        · have hf : (digestBytesEq a o == 1) = false := beq_false_of_ne hao
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok; cases hok
      · have h1f : (aggrAddressOrder a b == 1) = false := beq_false_of_ne h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hbo : digestBytesEq b o = 1
        · simp only [hbo, beq_self_eq_true, ↓reduceIte] at hok
          have hEqBO := (digestBytesEq_eq_one_iff b o).mp hbo; subst hEqBO
          have ih := aggrAssertUnionFuel_sound fuel (.cons a ar) br or_ hvL hvR.2 hok
          intro x; simp only [digestBytesListMem, digestBytesListToList, List.mem_cons] at ih ⊢
          rw [ih x]; tauto
        · have hf : (digestBytesEq b o == 1) = false := beq_false_of_ne hbo
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok; cases hok

theorem aggrAssertUnion_sound {left right output : DigestBytesList}
    (hvL : ValidDigestList left) (hvR : ValidDigestList right)
    (hok : aggrAssertUnion left right output = 1) :
    ∀ x, digestBytesListMem x output ↔ digestBytesListMem x left ∨ digestBytesListMem x right :=
  aggrAssertUnionFuel_sound _ left right output hvL hvR hok

theorem aggrAssertDisjointUnionFuel_sound :
    ∀ (fuel : Nat) (left right output : DigestBytesList),
      ValidDigestList left → ValidDigestList right →
      StrictSorted left → StrictSorted right →
      aggrAssertDisjointUnionFuel fuel left right output = 1 →
      (∀ x, digestBytesListMem x left → ¬ digestBytesListMem x right) ∧
      (∀ x, digestBytesListMem x output ↔ digestBytesListMem x left ∨ digestBytesListMem x right)
  | 0, _, _, _, _, _, _, _, hok => by simp [aggrAssertDisjointUnionFuel] at hok
  | fuel + 1, .nil, right, output, _, _, _, _, hok => by
    unfold aggrAssertDisjointUnionFuel at hok
    have heq := (aggrAssertSameList_eq_one_iff right output).mp hok; subst heq
    exact ⟨(fun _ h => by cases h), (fun x => by simp [digestBytesListMem, digestBytesListToList])⟩
  | fuel + 1, .cons a ar, .nil, output, _, _, _, _, hok => by
    unfold aggrAssertDisjointUnionFuel at hok
    have heq := (aggrAssertSameList_eq_one_iff (.cons a ar) output).mp hok; subst heq
    exact ⟨(fun _ _ h => by cases h), (fun x => by simp [digestBytesListMem, digestBytesListToList])⟩
  | fuel + 1, .cons _ _, .cons _ _, .nil, _, _, _, _, hok => by simp [aggrAssertDisjointUnionFuel] at hok
  | fuel + 1, .cons a ar, .cons b br, .cons o or_, hvL, hvR, hsL, hsR, hok => by
    unfold aggrAssertDisjointUnionFuel at hok; dsimp only at hok
    by_cases h0 : aggrAddressOrder a b = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte] at hok
      have hlt := (aggrAddressOrder_spec hvL.1 hvR.1).1.mp h0
      by_cases hao : digestBytesEq a o = 1
      · simp only [hao, beq_self_eq_true, ↓reduceIte] at hok
        have hEqAO := (digestBytesEq_eq_one_iff a o).mp hao; subst hEqAO
        obtain ⟨hdisj, hunion⟩ := aggrAssertDisjointUnionFuel_sound fuel ar (.cons b br) or_
          hvL.2 hvR hsL.2 hsR hok
        refine ⟨fun x hxL hxR => ?_, fun x => ?_⟩
        · rcases List.mem_cons.mp hxL with rfl | htl
          · rcases List.mem_cons.mp hxR with rfl | htr
            · exact Nat.lt_irrefl _ hlt
            · exact Nat.lt_irrefl _ (Nat.lt_trans hlt (hsR.1 x htr))
          · exact hdisj x htl hxR
        · simp only [digestBytesListMem, digestBytesListToList, List.mem_cons] at hunion ⊢
          rw [hunion x]; tauto
      · have hf : (digestBytesEq a o == 1) = false := beq_false_of_ne hao
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok; cases hok
    · have h0f : (aggrAddressOrder a b == 0) = false := beq_false_of_ne h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h1 : aggrAddressOrder a b = 1
      · simp [h1] at hok
      · have h1f : (aggrAddressOrder a b == 1) = false := beq_false_of_ne h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hok
        have hgt : aggrAddressKey b < aggrAddressKey a := by
          have hs := aggrAddressOrder_spec hvL.1 hvR.1
          rcases Nat.lt_trichotomy (aggrAddressKey a) (aggrAddressKey b) with hlt | heq | hgt
          · exact absurd (hs.1.mpr hlt) h0
          · exact absurd (hs.2.1.mpr (aggrAddressKey_inj hvL.1 hvR.1 heq)) h1
          · exact hgt
        by_cases hbo : digestBytesEq b o = 1
        · simp only [hbo, beq_self_eq_true, ↓reduceIte] at hok
          have hEqBO := (digestBytesEq_eq_one_iff b o).mp hbo; subst hEqBO
          obtain ⟨hdisj, hunion⟩ := aggrAssertDisjointUnionFuel_sound fuel (.cons a ar) br or_
            hvL hvR.2 hsL hsR.2 hok
          refine ⟨fun x hxL hxR => ?_, fun x => ?_⟩
          · rcases List.mem_cons.mp hxR with rfl | htr
            · rcases List.mem_cons.mp hxL with rfl | htl
              · exact Nat.lt_irrefl _ hgt
              · exact Nat.lt_irrefl _ (Nat.lt_trans hgt (hsL.1 x htl))
            · exact hdisj x hxL htr
          · simp only [digestBytesListMem, digestBytesListToList, List.mem_cons] at hunion ⊢
            rw [hunion x]; tauto
        · have hf : (digestBytesEq b o == 1) = false := beq_false_of_ne hbo
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok; cases hok

theorem aggrAssertDisjointUnion_sound {left right output : DigestBytesList}
    (hvL : ValidDigestList left) (hvR : ValidDigestList right)
    (hsL : StrictSorted left) (hsR : StrictSorted right)
    (hok : aggrAssertDisjointUnion left right output = 1) :
    (∀ x, digestBytesListMem x left → ¬ digestBytesListMem x right) ∧
    (∀ x, digestBytesListMem x output ↔ digestBytesListMem x left ∨ digestBytesListMem x right) :=
  aggrAssertDisjointUnionFuel_sound _ left right output hvL hvR hsL hsR hok

theorem aggrAssertDisjointFuel_sound :
    ∀ (fuel : Nat) (left right : DigestBytesList),
      ValidDigestList left → ValidDigestList right →
      StrictSorted left → StrictSorted right →
      aggrAssertDisjointFuel fuel left right = 1 →
      ∀ x, digestBytesListMem x left → ¬ digestBytesListMem x right
  | 0, _, _, _, _, _, _, hok => by simp [aggrAssertDisjointFuel] at hok
  | _ + 1, .nil, _, _, _, _, _, _ => fun _ h => by cases h
  | _ + 1, .cons _ _, .nil, _, _, _, _, _ => fun _ _ h => by cases h
  | fuel + 1, .cons a ar, .cons b br, hvL, hvR, hsL, hsR, hok => by
    unfold aggrAssertDisjointFuel at hok; dsimp only at hok
    by_cases h0 : aggrAddressOrder a b = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte] at hok
      have hlt := (aggrAddressOrder_spec hvL.1 hvR.1).1.mp h0
      have ih := aggrAssertDisjointFuel_sound fuel ar (.cons b br) hvL.2 hvR hsL.2 hsR hok
      intro x hxL hxR
      rcases List.mem_cons.mp hxL with rfl | htl
      · rcases List.mem_cons.mp hxR with rfl | htr
        · exact Nat.lt_irrefl _ hlt
        · exact Nat.lt_irrefl _ (Nat.lt_trans hlt (hsR.1 x htr))
      · exact ih x htl hxR
    · have h0f : (aggrAddressOrder a b == 0) = false := beq_false_of_ne h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h1 : aggrAddressOrder a b = 1
      · simp [h1] at hok
      · have h1f : (aggrAddressOrder a b == 1) = false := beq_false_of_ne h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hok
        have hgt : aggrAddressKey b < aggrAddressKey a := by
          have hs := aggrAddressOrder_spec hvL.1 hvR.1
          rcases Nat.lt_trichotomy (aggrAddressKey a) (aggrAddressKey b) with hlt | heq | hgt
          · exact absurd (hs.1.mpr hlt) h0
          · exact absurd (hs.2.1.mpr (aggrAddressKey_inj hvL.1 hvR.1 heq)) h1
          · exact hgt
        have ih := aggrAssertDisjointFuel_sound fuel (.cons a ar) br hvL hvR.2 hsL hsR.2 hok
        intro x hxL hxR
        rcases List.mem_cons.mp hxR with rfl | htr
        · rcases List.mem_cons.mp hxL with rfl | htl
          · exact Nat.lt_irrefl _ hgt
          · exact Nat.lt_irrefl _ (Nat.lt_trans hgt (hsL.1 x htl))
        · exact ih x hxL htr

theorem aggrAssertDisjoint_sound {left right : DigestBytesList}
    (hvL : ValidDigestList left) (hvR : ValidDigestList right)
    (hsL : StrictSorted left) (hsR : StrictSorted right)
    (hok : aggrAssertDisjoint left right = 1) :
    ∀ x, digestBytesListMem x left → ¬ digestBytesListMem x right :=
  aggrAssertDisjointFuel_sound _ left right hvL hvR hsL hsR hok

theorem aggrSeekSubject_sound (target : DigestBytes) (ht : ValidDigestBytes target) :
    ∀ (subjects : DigestBytesList), ValidDigestList subjects → StrictSorted subjects →
      let sk := aggrSeekSubject target subjects
      ValidDigestList sk.rest ∧ StrictSorted sk.rest ∧
      (sk.found = 1 → digestBytesListMem target subjects) ∧
      (∀ x, digestBytesListMem x sk.rest → digestBytesListMem x subjects)
  | .nil, _, _ => ⟨trivial, trivial, (fun h => by cases h), fun _ h => h⟩
  | .cons subj rest, hv, hs => by
    unfold aggrSeekSubject; dsimp only
    by_cases h0 : aggrAddressOrder subj target = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      obtain ⟨hvr, hsr, hfd, hsub⟩ := aggrSeekSubject_sound target ht rest hv.2 hs.2
      exact ⟨hvr, hsr, fun h1 => List.mem_cons_of_mem _ (hfd h1),
        fun x hx => List.mem_cons_of_mem _ (hsub x hx)⟩
    · have h0f : (aggrAddressOrder subj target == 0) = false := beq_false_of_ne h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : aggrAddressOrder subj target = 1
      · simp only [h1, beq_self_eq_true, ↓reduceIte]
        have heq := (aggrAddressOrder_spec hv.1 ht).2.1.mp h1; subst heq
        exact ⟨hv.2, hs.2, fun _ => List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩
      · have h1f : (aggrAddressOrder subj target == 1) = false := beq_false_of_ne h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hv, hs, (fun h => by cases h), fun _ h => h⟩

theorem aggrNextAssumption_spec {left right : DigestBytesList}
    (hvL : ValidDigestList left) (hvR : ValidDigestList right)
    (hsL : StrictSorted left) (hsR : StrictSorted right) :
    match aggrNextAssumption left right with
    | .done => left = .nil ∧ right = .nil
    | .more cand src lr rr =>
      ValidDigestBytes cand ∧ ValidDigestList lr ∧ ValidDigestList rr ∧
      StrictSorted lr ∧ StrictSorted rr ∧
      (∀ x, digestBytesListMem x left ↔ (((src = 0 ∨ src = 1) ∧ x = cand) ∨ digestBytesListMem x lr)) ∧
      (∀ x, digestBytesListMem x right ↔ (((src = 1 ∨ src = 2) ∧ x = cand) ∨ digestBytesListMem x rr)) ∧
      (∀ x, (digestBytesListMem x left ∨ digestBytesListMem x right) ↔
        x = cand ∨ digestBytesListMem x lr ∨ digestBytesListMem x rr) := by
  cases left with
  | nil =>
    cases right with
    | nil => exact ⟨rfl, rfl⟩
    | cons b br =>
      refine ⟨hvR.1, trivial, hvR.2, trivial, hsR.2,
        fun x => by simp [digestBytesListMem, digestBytesListToList],
        fun x => by simp [digestBytesListMem, digestBytesListToList],
        fun x => by simp [digestBytesListMem, digestBytesListToList]⟩
  | cons a ar =>
    cases right with
    | nil =>
      refine ⟨hvL.1, hvL.2, trivial, hsL.2, trivial,
        fun x => by simp [digestBytesListMem, digestBytesListToList],
        fun x => by simp [digestBytesListMem, digestBytesListToList],
        fun x => by simp [digestBytesListMem, digestBytesListToList]⟩
    | cons b br =>
      unfold aggrNextAssumption; dsimp only
      by_cases h0 : aggrAddressOrder a b = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte]
        refine ⟨hvL.1, hvL.2, hvR, hsL.2, hsR,
          fun x => by simp [digestBytesListMem, digestBytesListToList],
          fun x => by simp [digestBytesListMem, digestBytesListToList],
          fun x => by simp only [digestBytesListMem, digestBytesListToList, List.mem_cons]; tauto⟩
      · have h0f : (aggrAddressOrder a b == 0) = false := beq_false_of_ne h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : aggrAddressOrder a b = 1
        · simp only [h1, beq_self_eq_true, ↓reduceIte]
          have hab := (aggrAddressOrder_spec hvL.1 hvR.1).2.1.mp h1; subst hab
          refine ⟨hvL.1, hvL.2, hvR.2, hsL.2, hsR.2,
            fun x => by simp [digestBytesListMem, digestBytesListToList],
            fun x => by simp [digestBytesListMem, digestBytesListToList],
            fun x => by simp only [digestBytesListMem, digestBytesListToList, List.mem_cons]; tauto⟩
        · have h1f : (aggrAddressOrder a b == 1) = false := beq_false_of_ne h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hvR.1, hvL, hvR.2, hsL, hsR.2,
            fun x => by simp [digestBytesListMem, digestBytesListToList],
            fun x => by simp [digestBytesListMem, digestBytesListToList],
            fun x => by simp only [digestBytesListMem, digestBytesListToList, List.mem_cons]; tauto⟩

theorem aggrAssertDifferenceFuel_sound :
    ∀ (fuel : Nat) (left right subjects output : DigestBytesList),
      ValidDigestList left → ValidDigestList right → ValidDigestList subjects →
      StrictSorted left → StrictSorted right → StrictSorted subjects →
      aggrAssertDifferenceFuel fuel left right subjects output = 1 →
      (∀ x, (digestBytesListMem x left ∨ digestBytesListMem x right) →
        ¬ digestBytesListMem x output → digestBytesListMem x subjects) ∧
      (∀ x, digestBytesListMem x output →
        digestBytesListMem x left ∨ digestBytesListMem x right)
  | 0, _, _, _, _, _, _, _, _, _, _, hok => by simp [aggrAssertDifferenceFuel] at hok
  | fuel + 1, left, right, subjects, output, hvL, hvR, hvS, hsL, hsR, hsS, hok => by
    unfold aggrAssertDifferenceFuel at hok
    have hnext := aggrNextAssumption_spec hvL hvR hsL hsR
    cases hna : aggrNextAssumption left right with
    | done =>
      rw [hna] at hok hnext; obtain ⟨rfl, rfl⟩ := hnext
      cases output with
      | nil => exact ⟨(fun _ h => by rcases h with h | h <;> cases h), (fun _ h => by cases h)⟩
      | cons _ _ => simp at hok
    | more cand src lr rr =>
      rw [hna] at hok hnext
      obtain ⟨hvc, hvlr, hvrr, hslr, hsrr, _, _, hiff⟩ := hnext
      dsimp only at hok
      have hsk := aggrSeekSubject_sound cand hvc subjects hvS hsS
      by_cases hfd : (aggrSeekSubject cand subjects).found = 1
      · simp only [hfd, beq_self_eq_true, ↓reduceIte] at hok
        obtain ⟨hdisc, hsub⟩ := aggrAssertDifferenceFuel_sound fuel lr rr
          (aggrSeekSubject cand subjects).rest output hvlr hvrr hsk.1 hslr hsrr hsk.2.1 hok
        refine ⟨fun x hx hxOut => ?_, fun x hxOut => (hiff x).mpr (Or.inr (hsub x hxOut))⟩
        rcases (hiff x).mp hx with rfl | hxRest
        · exact hsk.2.2.1 hfd
        · exact hsk.2.2.2 x (hdisc x hxRest hxOut)
      · have hfdf : ((aggrSeekSubject cand subjects).found == 1) = false := beq_false_of_ne hfd
        simp only [hfdf, Bool.false_eq_true, ↓reduceIte] at hok
        cases output with
        | nil => cases hok
        | cons actual outRest =>
          by_cases heq : digestBytesEq cand actual = 1
          · simp only [heq, beq_self_eq_true, ↓reduceIte] at hok
            have hca := (digestBytesEq_eq_one_iff cand actual).mp heq; subst hca
            obtain ⟨hdisc, hsub⟩ := aggrAssertDifferenceFuel_sound fuel lr rr
              (aggrSeekSubject cand subjects).rest outRest hvlr hvrr hsk.1 hslr hsrr hsk.2.1 hok
            refine ⟨fun x hx hxOut => ?_, fun x hxOut => ?_⟩
            · rcases (hiff x).mp hx with rfl | hxRest
              · exact absurd List.mem_cons_self hxOut
              · exact hsk.2.2.2 x (hdisc x hxRest (fun hm => hxOut (List.mem_cons_of_mem _ hm)))
            · rcases List.mem_cons.mp hxOut with rfl | htl
              · exact (hiff x).mpr (Or.inl rfl)
              · exact (hiff x).mpr (Or.inr (hsub x htl))
          · have hf : (digestBytesEq cand actual == 1) = false := beq_false_of_ne heq
            simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok; cases hok

/-- **Flat Pair Cross-Discharge → `Aggr.JoinRel`:**
The four checks in `verifyShapePairFlat` establish `Aggr.JoinRel` directly. -/
theorem joinRel_of_aggrPair_checks
    {SL AL SR AR Sout Aout : DigestBytesList}
    (hvSL : ValidDigestList SL) (hvAL : ValidDigestList AL)
    (hvSR : ValidDigestList SR) (hvAR : ValidDigestList AR)
    (hvSout : ValidDigestList Sout)
    (hsSL : StrictSorted SL) (hsAL : StrictSorted AL)
    (hsSR : StrictSorted SR) (hsAR : StrictSorted AR)
    (hsSout : StrictSorted Sout)
    (hDisjL : aggrAssertDisjoint SL AL = 1)
    (hDisjR : aggrAssertDisjoint SR AR = 1)
    (hUnion : aggrAssertDisjointUnion SL SR Sout = 1)
    (hDiff : aggrAssertDifference AL AR Sout Aout = 1) :
    _root_.Aggr.JoinRel
      (fun x => digestBytesListMem x SL) (fun x => digestBytesListMem x AL)
      (fun x => digestBytesListMem x SR) (fun x => digestBytesListMem x AR)
      (fun x => digestBytesListMem x Sout) (fun x => digestBytesListMem x Aout) := by
  have hdl := aggrAssertDisjoint_sound hvSL hvAL hsSL hsAL hDisjL
  have hdr := aggrAssertDisjoint_sound hvSR hvAR hsSR hsAR hDisjR
  obtain ⟨_, hSubj⟩ := aggrAssertDisjointUnion_sound hvSL hvSR hsSL hsSR hUnion
  obtain ⟨hDisc, hSub⟩ := aggrAssertDifferenceFuel_sound _ AL AR Sout Aout hvAL hvAR hvSout hsAL hsAR hsSout hDiff
  exact
    { subjects_iff := hSubj
      discharge_left := fun x hxAL hxNotOut => by
        rcases (hSubj x).mp (hDisc x (Or.inl hxAL) hxNotOut) with hxSL | hxSR
        · exact absurd hxAL (hdl x hxSL)
        · exact hxSR
      discharge_right := fun x hxAR hxNotOut => by
        rcases (hSubj x).mp (hDisc x (Or.inr hxAR) hxNotOut) with hxSL | hxSR
        · exact hxSL
        · exact absurd hxAR (hdr x hxSR)
      assumptions_sub := hSub }

/-- Merkle inclusion path witness produced by `aggrFoldPath`. -/
inductive AggrMerklePathTo (root : DigestBytes) : DigestBytes → Prop where
  | refl : AggrMerklePathTo root root
  | stepLeft {h sib : DigestBytes} :
      ValidDigestBytes sib →
      AggrMerklePathTo root (aggrNodeHash sib h) →
      AggrMerklePathTo root h
  | stepRight {h sib : DigestBytes} :
      ValidDigestBytes sib →
      AggrMerklePathTo root (aggrNodeHash h sib) →
      AggrMerklePathTo root h

theorem aggrFoldPath_sound :
    ∀ (rem : Nat) (h : DigestBytes) (s : ByteList),
      (aggrFoldPath h rem s).ok = 1 →
      AggrMerklePathTo (aggrFoldPath h rem s).val h
  | 0, _, _, _ => .refl
  | rem + 1, h, s, hok => by
    unfold aggrFoldPath at hok ⊢; dsimp only at hok ⊢
    split at hok
    · cases hok
    · rename_i hside; rw [ite_eq_right hside]
      split at hok
      · cases hok
      · rename_i hsib; rw [ite_eq_right hsib]
        have hsib1 := (readDigest_ok_zero_or_one _).resolve_left (by simpa [beq_iff_eq] using hsib)
        have hvsib := (readDigest_sound _ hsib1).1
        have ih := aggrFoldPath_sound rem _ _ hok
        by_cases h0 : (readU8 s).val = 0
        · simp only [h0, beq_self_eq_true, ↓reduceIte] at ih ⊢
          exact .stepLeft hvsib ih
        · have h0f : ((readU8 s).val == 0) = false := beq_false_of_ne h0
          simp only [h0f, Bool.false_eq_true, ↓reduceIte] at ih ⊢
          exact .stepRight hvsib ih

/-- Soundness of `aggrVerifyDischargeChoice`: shared assumptions (`source = 1`) can never be
discharged; any discharge (`val = 1`) proves a valid `AggrMerklePathTo` into the opposite root. -/
theorem aggrVerifyDischargeChoice_sound (cand : DigestBytes) (source : Nat)
    (leftRoot rightRoot : DigestBytes) (choiceBytes : ByteList)
    (hok : (aggrVerifyDischargeChoice cand source leftRoot rightRoot choiceBytes).ok = 1) :
    let r := aggrVerifyDischargeChoice cand source leftRoot rightRoot choiceBytes
    (r.val = 0) ∨
    (r.val = 1 ∧
      ((source = 0 ∧ AggrMerklePathTo rightRoot (aggrLeafHash cand)) ∨
       (source = 2 ∧ AggrMerklePathTo leftRoot (aggrLeafHash cand)))) := by
  unfold aggrVerifyDischargeChoice at hok ⊢; dsimp only at hok ⊢
  split at hok
  · cases hok
  · rename_i hrc; rw [ite_eq_right hrc]
    split at hok
    · rename_i hc0; rw [ite_eq_left hc0]
      cases hr : (readU8 choiceBytes).rest with
      | cons _ _ => simp [hr] at hok
      | nil => exact Or.inl rfl
    · rename_i hc0; rw [ite_eq_right hc0]
      split at hok
      · cases hok
      · rename_i hcnt; rw [ite_eq_right hcnt]
        split at hok
        · cases hok
        · rename_i hfold; rw [ite_eq_right hfold]
          have hfold01 : ∀ n h bs, (aggrFoldPath h n bs).ok = 0 ∨ (aggrFoldPath h n bs).ok = 1 := by
            intro n; induction n with
            | zero => intro _ _; exact Or.inr rfl
            | succ n ih =>
              intro h bs; unfold aggrFoldPath; dsimp only
              split
              · exact Or.inl rfl
              · split
                · exact Or.inl rfl
                · exact ih _ _
          have hfold1 := (hfold01 _ _ _).resolve_left (by simpa [beq_iff_eq] using hfold)
          have hpath := aggrFoldPath_sound _ _ _ hfold1
          split at hok
          · cases hok
          · rename_i hls; rw [ite_eq_right hls]
            split at hok
            · cases hok
            · rename_i hlsib; rw [ite_eq_right hlsib]
              cases hrest : (readDigest (readU8 (aggrFoldPath (aggrLeafHash cand)
                  ((readU8 (readU8 choiceBytes).rest).val - 1)
                  (readU8 (readU8 choiceBytes).rest).rest).rest).rest).rest with
              | cons _ _ => simp [hrest] at hok
              | nil =>
                simp only [hrest] at hok ⊢
                split at hok
                · rename_i hs0; rw [ite_eq_left hs0]
                  split at hok
                  · rename_i hchk; rw [ite_eq_left hchk]
                    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                    rw [(digestBytesEq_eq_one_iff _ _).mp hchk.2] at hpath
                    exact Or.inr ⟨rfl, Or.inl ⟨by simpa [beq_iff_eq] using hs0, hpath⟩⟩
                  · cases hok
                · rename_i hs0; rw [ite_eq_right hs0]
                  split at hok
                  · rename_i hs2; rw [ite_eq_left hs2]
                    split at hok
                    · rename_i hchk; rw [ite_eq_left hchk]
                      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                      rw [(digestBytesEq_eq_one_iff _ _).mp hchk.2] at hpath
                      exact Or.inr ⟨rfl, Or.inr ⟨by simpa [beq_iff_eq] using hs2, hpath⟩⟩
                    · cases hok
                  · cases hok

/-- Soundness of `aggrAssertStructuralDifferenceFuel`: every discharged left assumption carries
a Merkle path to `rightRoot`, every discharged right assumption carries a Merkle path to `leftRoot`,
and `output ⊆ left ∪ right`. -/
theorem aggrAssertStructuralDifferenceFuel_sound :
    ∀ (fuel : Nat) (left right : DigestBytesList) (leftRoot rightRoot : DigestBytes)
      (output : DigestBytesList) (paths : PathTable),
      ValidDigestList left → ValidDigestList right →
      StrictSorted left → StrictSorted right →
      aggrAssertStructuralDifferenceFuel fuel left right leftRoot rightRoot output paths = 1 →
      (∀ x, digestBytesListMem x left → ¬ digestBytesListMem x output →
        AggrMerklePathTo rightRoot (aggrLeafHash x)) ∧
      (∀ x, digestBytesListMem x right → ¬ digestBytesListMem x output →
        AggrMerklePathTo leftRoot (aggrLeafHash x)) ∧
      (∀ x, digestBytesListMem x output →
        digestBytesListMem x left ∨ digestBytesListMem x right)
  | 0, _, _, _, _, _, _, _, _, _, _, hok => by simp [aggrAssertStructuralDifferenceFuel] at hok
  | fuel + 1, left, right, leftRoot, rightRoot, output, paths, hvL, hvR, hsL, hsR, hok => by
    unfold aggrAssertStructuralDifferenceFuel at hok
    have hnext := aggrNextAssumption_spec hvL hvR hsL hsR
    cases hna : aggrNextAssumption left right with
    | done =>
      rw [hna] at hok hnext; obtain ⟨rfl, rfl⟩ := hnext
      cases output with
      | nil => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
      | cons _ _ => simp at hok
    | more cand src lr rr =>
      rw [hna] at hok hnext
      obtain ⟨_, hvlr, hvrr, hslr, hsrr, hleftIff, hrightIff, hiff⟩ := hnext
      dsimp only at hok
      have hdc01 : ∀ c sr l r bs, (aggrVerifyDischargeChoice c sr l r bs).ok = 0 ∨
          (aggrVerifyDischargeChoice c sr l r bs).ok = 1 := by
        intro c sr l r bs; unfold aggrVerifyDischargeChoice; dsimp only
        split; · exact Or.inl rfl
        split
        · split
          · exact Or.inr rfl
          · exact Or.inl rfl
        · split; · exact Or.inl rfl
          split; · exact Or.inl rfl
          split; · exact Or.inl rfl
          split; · exact Or.inl rfl
          split
          · exact Or.inl rfl
          · split
            · split
              · exact Or.inr rfl
              · exact Or.inl rfl
            · split
              · split
                · exact Or.inr rfl
                · exact Or.inl rfl
              · exact Or.inl rfl
      by_cases hdc0 : (aggrVerifyDischargeChoice cand src leftRoot rightRoot (pathTableLookup paths cand)).ok = 0
      · simp [hdc0] at hok
      · have hdc1 := (hdc01 _ _ _ _ _).resolve_left hdc0
        have hdcSpec := aggrVerifyDischargeChoice_sound cand src leftRoot rightRoot
          (pathTableLookup paths cand) hdc1
        have hdc0f : ((aggrVerifyDischargeChoice cand src leftRoot rightRoot
            (pathTableLookup paths cand)).ok == 0) = false := beq_false_of_ne hdc0
        simp only [hdc0f, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hval1 : (aggrVerifyDischargeChoice cand src leftRoot rightRoot (pathTableLookup paths cand)).val = 1
        · simp only [hval1, beq_self_eq_true, ↓reduceIte] at hok
          obtain ⟨hDL, hDR, hSub⟩ := aggrAssertStructuralDifferenceFuel_sound fuel lr rr leftRoot rightRoot
            output paths hvlr hvrr hslr hsrr hok
          rcases hdcSpec with hv0 | ⟨_, ⟨rfl, hpathR⟩ | ⟨rfl, hpathL⟩⟩
          · rw [hv0] at hval1; cases hval1
          · refine ⟨fun x hxL hxOut => ?_, fun x hxR hxOut => ?_, fun x hxOut => (hiff x).mpr (Or.inr (hSub x hxOut))⟩
            · rcases (hleftIff x).mp hxL with ⟨_, rfl⟩ | hxlr
              · exact hpathR
              · exact hDL x hxlr hxOut
            · rcases (hrightIff x).mp hxR with ⟨hbad, _⟩ | hxrr
              · rcases hbad with h | h <;> cases h
              · exact hDR x hxrr hxOut
          · refine ⟨fun x hxL hxOut => ?_, fun x hxR hxOut => ?_, fun x hxOut => (hiff x).mpr (Or.inr (hSub x hxOut))⟩
            · rcases (hleftIff x).mp hxL with ⟨hbad, _⟩ | hxlr
              · rcases hbad with h | h <;> cases h
              · exact hDL x hxlr hxOut
            · rcases (hrightIff x).mp hxR with ⟨_, rfl⟩ | hxrr
              · exact hpathL
              · exact hDR x hxrr hxOut
        · have hv1f : ((aggrVerifyDischargeChoice cand src leftRoot rightRoot
              (pathTableLookup paths cand)).val == 1) = false := beq_false_of_ne hval1
          simp only [hv1f, Bool.false_eq_true, ↓reduceIte] at hok
          cases output with
          | nil => cases hok
          | cons actual outRest =>
            by_cases heq : digestBytesEq cand actual = 1
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at hok
              have hca := (digestBytesEq_eq_one_iff cand actual).mp heq; subst hca
              obtain ⟨hDL, hDR, hSub⟩ := aggrAssertStructuralDifferenceFuel_sound fuel lr rr leftRoot rightRoot
                outRest paths hvlr hvrr hslr hsrr hok
              refine ⟨fun x hxL hxOut => ?_, fun x hxR hxOut => ?_, fun x hxOut => ?_⟩
              · rcases (hleftIff x).mp hxL with ⟨_, rfl⟩ | hxlr
                · exact absurd List.mem_cons_self hxOut
                · exact hDL x hxlr (fun hm => hxOut (List.mem_cons_of_mem _ hm))
              · rcases (hrightIff x).mp hxR with ⟨_, rfl⟩ | hxrr
                · exact absurd List.mem_cons_self hxOut
                · exact hDR x hxrr (fun hm => hxOut (List.mem_cons_of_mem _ hm))
              · rcases List.mem_cons.mp hxOut with rfl | htl
                · exact (hiff x).mpr (Or.inl rfl)
                · exact (hiff x).mpr (Or.inr (hSub x htl))
            · have hf : (digestBytesEq cand actual == 1) = false := beq_false_of_ne heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok; cases hok

theorem aggrAssertStructuralDifference_sound {left right : DigestBytesList}
    {leftRoot rightRoot : DigestBytes} {output : DigestBytesList} {paths : PathTable}
    (hvL : ValidDigestList left) (hvR : ValidDigestList right)
    (hsL : StrictSorted left) (hsR : StrictSorted right)
    (hok : aggrAssertStructuralDifference left right leftRoot rightRoot output paths = 1) :
    (∀ x, digestBytesListMem x left → ¬ digestBytesListMem x output →
      AggrMerklePathTo rightRoot (aggrLeafHash x)) ∧
    (∀ x, digestBytesListMem x right → ¬ digestBytesListMem x output →
      AggrMerklePathTo leftRoot (aggrLeafHash x)) ∧
    (∀ x, digestBytesListMem x output →
      digestBytesListMem x left ∨ digestBytesListMem x right) :=
  aggrAssertStructuralDifferenceFuel_sound _ left right leftRoot rightRoot output paths hvL hvR hsL hsR hok

/-! ### Witness-Local Finite Preimage Tables & Table-Scoped Merkle Paths -/

/-- Convert a `ByteArray` to a canonical `ValidBytes` `ByteList`. -/
def byteArrayToByteList (ba : ByteArray) : ByteList :=
  ofUInt8List ba.data.toList

/-- 33-byte Merkle leaf preimage `0x00 ‖ d` hashed by `aggrLeafHash d`. -/
def aggrLeafPreimage (d : DigestBytes) : ByteArray :=
  byteListToByteArray (.cons 0 (digestBytesOnto d .nil))

/-- 65-byte Merkle internal-node preimage `0x01 ‖ l ‖ r` hashed by `aggrNodeHash l r`. -/
def aggrNodePreimage (l r : DigestBytes) : ByteArray :=
  byteListToByteArray (.cons 1 (digestBytesOnto l (digestBytesOnto r .nil)))

/-- All internal-node preimages hashed during one `aggrPairHashes` pass. -/
def aggrPairHashesPreimages : DigestBytesList → List ByteArray
  | .nil => []
  | .cons l .nil => [aggrNodePreimage l dummyDigestBytes]
  | .cons l (.cons r tail) => aggrNodePreimage l r :: aggrPairHashesPreimages tail

/-- All internal-node preimages hashed during `aggrReduceHashesFuel`. -/
def aggrReduceHashesPreimages : Nat → DigestBytesList → List ByteArray
  | 0, _ => []
  | _ + 1, .nil => []
  | _ + 1, .cons _ .nil => []
  | fuel + 1, .cons a (.cons b tail) =>
      aggrPairHashesPreimages (.cons a (.cons b tail)) ++
        aggrReduceHashesPreimages fuel (aggrPairHashes (.cons a (.cons b tail)))

/-- All 33-byte leaf preimages hashed during `aggrLeafHashes`. -/
def aggrLeafHashesPreimages : DigestBytesList → List ByteArray
  | .nil => []
  | .cons d rest => aggrLeafPreimage d :: aggrLeafHashesPreimages rest

/-- Complete finite list of 33- and 65-byte Merkle preimages hashed by `aggrCanonicalRoot leaves`. -/
def aggrCanonicalTreePreimages (leaves : DigestBytesList) : List ByteArray :=
  aggrLeafHashesPreimages leaves ++
    aggrReduceHashesPreimages (digestBytesListLen leaves + 1) (aggrLeafHashes leaves)

/-- Parse the leaf list from a serialized `0xE2` canonical tree independently of the target root. -/
def aggrTreeBytesLeaves (treeBytes : ByteList) : DigestBytesList :=
  let rt := readU8 treeBytes
  if rt.ok == 0 || rt.val != 226 then .nil
  else
    let rb := aggrParseTreeBodyFuel (byteListLen rt.rest + 1) rt.rest
    if rb.ok == 0 then .nil else rb.val

theorem aggrCheckCanonicalTree_val_eq_leaves {root : DigestBytes} {treeBytes : ByteList}
    (hok : (aggrCheckCanonicalTree root treeBytes).ok = 1) :
    (aggrCheckCanonicalTree root treeBytes).val = aggrTreeBytesLeaves treeBytes := by
  unfold aggrCheckCanonicalTree at hok ⊢
  unfold aggrTreeBytesLeaves
  dsimp only at hok ⊢
  split at hok
  · cases hok
  · rename_i h1
    split at hok
    · cases hok
    · rename_i h2
      cases hrest : (aggrParseTreeBodyFuel (byteListLen (readU8 treeBytes).rest + 1)
          (readU8 treeBytes).rest).rest with
      | cons _ _ => rw [hrest] at hok; cases hok
      | nil =>
        simp only [hrest] at hok
        cases hval : (aggrParseTreeBodyFuel (byteListLen (readU8 treeBytes).rest + 1)
            (readU8 treeBytes).rest).val with
        | nil => rw [hval] at hok; cases hok
        | cons hd tl =>
          simp only [hval] at hok
          split at hok
          · cases hok
          · rename_i h3
            split at hok
            · cases hok
            · rename_i h4
              simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]

/-- Finite list of 65-byte node preimages hashed by `aggrFoldPath hash remaining s`. -/
def aggrFoldPathPreimages (hash : DigestBytes) : Nat → ByteList → List ByteArray
  | 0, _ => []
  | rem' + 1, s =>
    let rside := readU8 s
    if rside.ok == 0 || rside.val ≥ 2 then []
    else
      let rsib := readDigest rside.rest
      if rsib.ok == 0 then []
      else
        if rside.val == 0 then
          aggrNodePreimage rsib.val hash ::
            aggrFoldPathPreimages (aggrNodeHash rsib.val hash) rem' rsib.rest
        else
          aggrNodePreimage hash rsib.val ::
            aggrFoldPathPreimages (aggrNodeHash hash rsib.val) rem' rsib.rest

/-- Finite list of leaf and node preimages hashed by `aggrVerifyDischargeChoice`. -/
def aggrDischargeChoicePreimages (candidate : DigestBytes) (choiceBytes : ByteList) :
    List ByteArray :=
  let rc := readU8 choiceBytes
  if rc.ok == 0 || rc.val ≥ 2 then []
  else if rc.val == 0 then []
  else
    let rcnt := readU8 rc.rest
    if rcnt.ok == 0 || rcnt.val == 0 || rcnt.val ≥ 65 then []
    else
      aggrLeafPreimage candidate ::
        aggrFoldPathPreimages (aggrLeafHash candidate) (rcnt.val - 1) rcnt.rest

/-- Finite list of all discharge-path preimages across every entry in a `PathTable`. -/
def aggrPathTablePreimages : PathTable → List ByteArray
  | .nil => []
  | .cons entry rest =>
      aggrDischargeChoicePreimages entry.candidate entry.bytes ++ aggrPathTablePreimages rest

/-- Canonical 210-byte serialization (`0xE8 0x0F ...`) of a `LinkedCircuitEntry` hashed by
`aggrLinkedEntryAddr`. -/
def aggrLinkedEntryBytes (vkDigest : DigestBytes) (entryIdx codec : U64Bytes)
    (targetConst certConst evalType spec binding : DigestBytes) : ByteList :=
  let s7 := digestBytesOnto binding .nil
  let s6 := digestBytesOnto spec s7
  let s5 := digestBytesOnto evalType s6
  let s4 := digestBytesOnto certConst s5
  let s3 := digestBytesOnto targetConst s4
  let s2 := u64BytesOnto codec s3
  let s1 := u64BytesOnto entryIdx s2
  let s0 := digestBytesOnto vkDigest s1
  .cons 232 (.cons 15 s0)

/-- 210-byte `ByteArray` preimage of `aggrLinkedEntryAddr`. -/
def aggrLinkedEntryPreimage (vkDigest : DigestBytes) (entryIdx codec : U64Bytes)
    (targetConst certConst evalType spec binding : DigestBytes) : ByteArray :=
  byteListToByteArray
    (aggrLinkedEntryBytes vkDigest entryIdx codec targetConst certConst evalType spec binding)

/-- Subtable inclusion between finite preimage lists. -/
abbrev PreimagesIn (sub tbl : List ByteArray) : Prop :=
  ∀ x ∈ sub, x ∈ tbl

theorem preimagesIn_refl (tbl : List ByteArray) : PreimagesIn tbl tbl := fun _ h => h

theorem preimagesIn_trans {a b c : List ByteArray}
    (h1 : PreimagesIn a b) (h2 : PreimagesIn b c) : PreimagesIn a c :=
  fun x hx => h2 x (h1 x hx)

theorem preimagesIn_append_left {a b tbl : List ByteArray}
    (h : PreimagesIn (a ++ b) tbl) : PreimagesIn a tbl :=
  fun x hx => h x (List.mem_append_left b hx)

theorem preimagesIn_append_right {a b tbl : List ByteArray}
    (h : PreimagesIn (a ++ b) tbl) : PreimagesIn b tbl :=
  fun x hx => h x (List.mem_append_right a hx)

/-- `HasEvalPreimageIn tbl d` asserts that the finite witness table `tbl` contains a canonical
`0xE8 0x0E` `EvalAssumption` serialization whose BLAKE3 digest equals `digestBytesToAddress d`. -/
def HasEvalPreimageIn (tbl : List ByteArray) (d : DigestBytes) : Prop :=
  ∃ ba ∈ tbl, _root_.Address.blake3Pure ba = digestBytesToAddress d ∧
    (aggrParseEvalAssumption (byteArrayToByteList ba)).ok = 1

/-- Merkle inclusion path witness whose node preimages all belong to the finite table `tbl`. -/
inductive AggrMerklePathToOn (tbl : List ByteArray) (root : DigestBytes) : DigestBytes → Prop where
  | refl : AggrMerklePathToOn tbl root root
  | stepLeft {h sib : DigestBytes} :
      ValidDigestBytes sib →
      aggrNodePreimage sib h ∈ tbl →
      AggrMerklePathToOn tbl root (aggrNodeHash sib h) →
      AggrMerklePathToOn tbl root h
  | stepRight {h sib : DigestBytes} :
      ValidDigestBytes sib →
      aggrNodePreimage h sib ∈ tbl →
      AggrMerklePathToOn tbl root (aggrNodeHash h sib) →
      AggrMerklePathToOn tbl root h

theorem aggrFoldPath_soundOn {tbl : List ByteArray} :
    ∀ (rem : Nat) (h : DigestBytes) (s : ByteList),
      (aggrFoldPath h rem s).ok = 1 →
      PreimagesIn (aggrFoldPathPreimages h rem s) tbl →
      AggrMerklePathToOn tbl (aggrFoldPath h rem s).val h
  | 0, _, _, _, _ => .refl
  | rem + 1, h, s, hok, hsub => by
    unfold aggrFoldPath at hok ⊢; dsimp only at hok ⊢
    unfold aggrFoldPathPreimages at hsub; dsimp only at hsub
    split at hok
    · cases hok
    · rename_i hside; rw [ite_eq_right hside] at hsub ⊢
      split at hok
      · cases hok
      · rename_i hsib; rw [ite_eq_right hsib] at hsub ⊢
        have hsib1 := (readDigest_ok_zero_or_one _).resolve_left (by simpa [beq_iff_eq] using hsib)
        have hvsib := (readDigest_sound _ hsib1).1
        by_cases h0 : (readU8 s).val = 0
        · simp only [h0, beq_self_eq_true, ↓reduceIte] at hok hsub ⊢
          have hmem : aggrNodePreimage (readDigest (readU8 s).rest).val h ∈ tbl :=
            hsub _ List.mem_cons_self
          have hrest : PreimagesIn (aggrFoldPathPreimages
              (aggrNodeHash (readDigest (readU8 s).rest).val h) rem
              (readDigest (readU8 s).rest).rest) tbl :=
            fun x hx => hsub x (List.mem_cons_of_mem _ hx)
          exact .stepLeft hvsib hmem (aggrFoldPath_soundOn rem _ _ hok hrest)
        · have h0f : ((readU8 s).val == 0) = false := beq_false_of_ne h0
          simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hok hsub ⊢
          have hmem : aggrNodePreimage h (readDigest (readU8 s).rest).val ∈ tbl :=
            hsub _ List.mem_cons_self
          have hrest : PreimagesIn (aggrFoldPathPreimages
              (aggrNodeHash h (readDigest (readU8 s).rest).val) rem
              (readDigest (readU8 s).rest).rest) tbl :=
            fun x hx => hsub x (List.mem_cons_of_mem _ hx)
          exact .stepRight hvsib hmem (aggrFoldPath_soundOn rem _ _ hok hrest)

theorem aggrVerifyDischargeChoice_soundOn {tbl : List ByteArray}
    (cand : DigestBytes) (source : Nat) (leftRoot rightRoot : DigestBytes)
    (choiceBytes : ByteList)
    (hok : (aggrVerifyDischargeChoice cand source leftRoot rightRoot choiceBytes).ok = 1)
    (hsub : PreimagesIn (aggrDischargeChoicePreimages cand choiceBytes) tbl) :
    let r := aggrVerifyDischargeChoice cand source leftRoot rightRoot choiceBytes
    (r.val = 0) ∨
    (r.val = 1 ∧ aggrLeafPreimage cand ∈ tbl ∧
      ((source = 0 ∧ AggrMerklePathToOn tbl rightRoot (aggrLeafHash cand)) ∨
       (source = 2 ∧ AggrMerklePathToOn tbl leftRoot (aggrLeafHash cand)))) := by
  unfold aggrVerifyDischargeChoice at hok ⊢; dsimp only at hok ⊢
  unfold aggrDischargeChoicePreimages at hsub; dsimp only at hsub
  split at hok
  · cases hok
  · rename_i hrc; rw [ite_eq_right hrc] at hsub ⊢
    split at hok
    · rename_i hc0; rw [ite_eq_left hc0]
      cases hr : (readU8 choiceBytes).rest with
      | cons _ _ => simp [hr] at hok
      | nil => exact Or.inl rfl
    · rename_i hc0; rw [ite_eq_right hc0] at hsub ⊢
      split at hok
      · cases hok
      · rename_i hcnt; rw [ite_eq_right hcnt] at hsub ⊢
        have hleaf : aggrLeafPreimage cand ∈ tbl := hsub _ List.mem_cons_self
        have hfoldSub : PreimagesIn (aggrFoldPathPreimages (aggrLeafHash cand)
            ((readU8 (readU8 choiceBytes).rest).val - 1) (readU8 (readU8 choiceBytes).rest).rest) tbl :=
          fun x hx => hsub x (List.mem_cons_of_mem _ hx)
        split at hok
        · cases hok
        · rename_i hfold; rw [ite_eq_right hfold]
          have hfold01 : ∀ n h bs, (aggrFoldPath h n bs).ok = 0 ∨ (aggrFoldPath h n bs).ok = 1 := by
            intro n; induction n with
            | zero => intro _ _; exact Or.inr rfl
            | succ n ih =>
              intro h bs; unfold aggrFoldPath; dsimp only
              split
              · exact Or.inl rfl
              · split
                · exact Or.inl rfl
                · exact ih _ _
          have hfold1 := (hfold01 _ _ _).resolve_left (by simpa [beq_iff_eq] using hfold)
          have hpath := aggrFoldPath_soundOn _ _ _ hfold1 hfoldSub
          split at hok
          · cases hok
          · rename_i hls; rw [ite_eq_right hls]
            split at hok
            · cases hok
            · rename_i hlsib; rw [ite_eq_right hlsib]
              cases hrest : (readDigest (readU8 (aggrFoldPath (aggrLeafHash cand)
                  ((readU8 (readU8 choiceBytes).rest).val - 1)
                  (readU8 (readU8 choiceBytes).rest).rest).rest).rest).rest with
              | cons _ _ => simp [hrest] at hok
              | nil =>
                simp only [hrest] at hok ⊢
                split at hok
                · rename_i hs0; rw [ite_eq_left hs0]
                  split at hok
                  · rename_i hchk; rw [ite_eq_left hchk]
                    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                    rw [(digestBytesEq_eq_one_iff _ _).mp hchk.2] at hpath
                    exact Or.inr ⟨rfl, hleaf, Or.inl ⟨by simpa [beq_iff_eq] using hs0, hpath⟩⟩
                  · cases hok
                · rename_i hs0; rw [ite_eq_right hs0]
                  split at hok
                  · rename_i hs2; rw [ite_eq_left hs2]
                    split at hok
                    · rename_i hchk; rw [ite_eq_left hchk]
                      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                      rw [(digestBytesEq_eq_one_iff _ _).mp hchk.2] at hpath
                      exact Or.inr ⟨rfl, hleaf, Or.inr ⟨by simpa [beq_iff_eq] using hs2, hpath⟩⟩
                    · cases hok
                  · cases hok

theorem pathTableLookup_preimages_sub (paths : PathTable) (cand : DigestBytes) :
    PreimagesIn (aggrDischargeChoicePreimages cand (pathTableLookup paths cand))
      (aggrPathTablePreimages paths) := by
  induction paths with
  | nil =>
    intro x hx
    simp [pathTableLookup, aggrDischargeChoicePreimages, readU8, readLeNatAux] at hx
  | cons entry rest ih =>
    unfold pathTableLookup aggrPathTablePreimages
    by_cases heq : digestBytesEq entry.candidate cand = 1
    · simp only [heq, beq_self_eq_true, ↓reduceIte]
      have hce := (digestBytesEq_eq_one_iff entry.candidate cand).mp heq
      rw [← hce]
      exact fun x hx => List.mem_append_left _ hx
    · have hf : (digestBytesEq entry.candidate cand == 1) = false := beq_false_of_ne heq
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact fun x hx => List.mem_append_right _ (ih x hx)

theorem aggrAssertStructuralDifferenceFuel_soundOn {tbl : List ByteArray} :
    ∀ (fuel : Nat) (left right : DigestBytesList) (leftRoot rightRoot : DigestBytes)
      (output : DigestBytesList) (paths : PathTable),
      ValidDigestList left → ValidDigestList right →
      StrictSorted left → StrictSorted right →
      PreimagesIn (aggrPathTablePreimages paths) tbl →
      aggrAssertStructuralDifferenceFuel fuel left right leftRoot rightRoot output paths = 1 →
      (∀ x, digestBytesListMem x left → ¬ digestBytesListMem x output →
        aggrLeafPreimage x ∈ tbl ∧ AggrMerklePathToOn tbl rightRoot (aggrLeafHash x)) ∧
      (∀ x, digestBytesListMem x right → ¬ digestBytesListMem x output →
        aggrLeafPreimage x ∈ tbl ∧ AggrMerklePathToOn tbl leftRoot (aggrLeafHash x)) ∧
      (∀ x, digestBytesListMem x output →
        digestBytesListMem x left ∨ digestBytesListMem x right)
  | 0, _, _, _, _, _, _, _, _, _, _, _, hok => by simp [aggrAssertStructuralDifferenceFuel] at hok
  | fuel + 1, left, right, leftRoot, rightRoot, output, paths, hvL, hvR, hsL, hsR, hsubP, hok => by
    unfold aggrAssertStructuralDifferenceFuel at hok
    have hnext := aggrNextAssumption_spec hvL hvR hsL hsR
    cases hna : aggrNextAssumption left right with
    | done =>
      rw [hna] at hok hnext; obtain ⟨rfl, rfl⟩ := hnext
      cases output with
      | nil => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
      | cons _ _ => simp at hok
    | more cand src lr rr =>
      rw [hna] at hok hnext
      obtain ⟨_, hvlr, hvrr, hslr, hsrr, hleftIff, hrightIff, hiff⟩ := hnext
      dsimp only at hok
      have hdc01 : ∀ c sr l r bs, (aggrVerifyDischargeChoice c sr l r bs).ok = 0 ∨
          (aggrVerifyDischargeChoice c sr l r bs).ok = 1 := by
        intro c sr l r bs; unfold aggrVerifyDischargeChoice; dsimp only
        split; · exact Or.inl rfl
        split
        · split
          · exact Or.inr rfl
          · exact Or.inl rfl
        · split; · exact Or.inl rfl
          split; · exact Or.inl rfl
          split; · exact Or.inl rfl
          split; · exact Or.inl rfl
          split
          · exact Or.inl rfl
          · split
            · split
              · exact Or.inr rfl
              · exact Or.inl rfl
            · split
              · split
                · exact Or.inr rfl
                · exact Or.inl rfl
              · exact Or.inl rfl
      by_cases hdc0 : (aggrVerifyDischargeChoice cand src leftRoot rightRoot (pathTableLookup paths cand)).ok = 0
      · simp [hdc0] at hok
      · have hdc1 := (hdc01 _ _ _ _ _).resolve_left hdc0
        have hdcSpec := aggrVerifyDischargeChoice_soundOn cand src leftRoot rightRoot
          (pathTableLookup paths cand) hdc1
          (preimagesIn_trans (pathTableLookup_preimages_sub paths cand) hsubP)
        have hdc0f : ((aggrVerifyDischargeChoice cand src leftRoot rightRoot
            (pathTableLookup paths cand)).ok == 0) = false := beq_false_of_ne hdc0
        simp only [hdc0f, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hval1 : (aggrVerifyDischargeChoice cand src leftRoot rightRoot (pathTableLookup paths cand)).val = 1
        · simp only [hval1, beq_self_eq_true, ↓reduceIte] at hok
          obtain ⟨hDL, hDR, hSub⟩ := aggrAssertStructuralDifferenceFuel_soundOn fuel lr rr leftRoot rightRoot
            output paths hvlr hvrr hslr hsrr hsubP hok
          rcases hdcSpec with hv0 | ⟨_, hleaf, ⟨rfl, hpathR⟩ | ⟨rfl, hpathL⟩⟩
          · rw [hv0] at hval1; cases hval1
          · refine ⟨fun x hxL hxOut => ?_, fun x hxR hxOut => ?_, fun x hxOut => (hiff x).mpr (Or.inr (hSub x hxOut))⟩
            · rcases (hleftIff x).mp hxL with ⟨_, rfl⟩ | hxlr
              · exact ⟨hleaf, hpathR⟩
              · exact hDL x hxlr hxOut
            · rcases (hrightIff x).mp hxR with ⟨hbad, _⟩ | hxrr
              · rcases hbad with h | h <;> cases h
              · exact hDR x hxrr hxOut
          · refine ⟨fun x hxL hxOut => ?_, fun x hxR hxOut => ?_, fun x hxOut => (hiff x).mpr (Or.inr (hSub x hxOut))⟩
            · rcases (hleftIff x).mp hxL with ⟨hbad, _⟩ | hxlr
              · rcases hbad with h | h <;> cases h
              · exact hDL x hxlr hxOut
            · rcases (hrightIff x).mp hxR with ⟨_, rfl⟩ | hxrr
              · exact ⟨hleaf, hpathL⟩
              · exact hDR x hxrr hxOut
        · have hv1f : ((aggrVerifyDischargeChoice cand src leftRoot rightRoot
              (pathTableLookup paths cand)).val == 1) = false := beq_false_of_ne hval1
          simp only [hv1f, Bool.false_eq_true, ↓reduceIte] at hok
          cases output with
          | nil => cases hok
          | cons actual outRest =>
            by_cases heq : digestBytesEq cand actual = 1
            · simp only [heq, beq_self_eq_true, ↓reduceIte] at hok
              have hca := (digestBytesEq_eq_one_iff cand actual).mp heq; subst hca
              obtain ⟨hDL, hDR, hSub⟩ := aggrAssertStructuralDifferenceFuel_soundOn fuel lr rr leftRoot rightRoot
                outRest paths hvlr hvrr hslr hsrr hsubP hok
              refine ⟨fun x hxL hxOut => ?_, fun x hxR hxOut => ?_, fun x hxOut => ?_⟩
              · rcases (hleftIff x).mp hxL with ⟨_, rfl⟩ | hxlr
                · exact absurd List.mem_cons_self hxOut
                · exact hDL x hxlr (fun hm => hxOut (List.mem_cons_of_mem _ hm))
              · rcases (hrightIff x).mp hxR with ⟨_, rfl⟩ | hxrr
                · exact absurd List.mem_cons_self hxOut
                · exact hDR x hxrr (fun hm => hxOut (List.mem_cons_of_mem _ hm))
              · rcases List.mem_cons.mp hxOut with rfl | htl
                · exact (hiff x).mpr (Or.inl rfl)
                · exact (hiff x).mpr (Or.inr (hSub x htl))
            · have hf : (digestBytesEq cand actual == 1) = false := beq_false_of_ne heq
              simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok; cases hok

theorem aggrAssertStructuralDifference_soundOn {tbl : List ByteArray}
    {left right : DigestBytesList}
    {leftRoot rightRoot : DigestBytes} {output : DigestBytesList} {paths : PathTable}
    (hvL : ValidDigestList left) (hvR : ValidDigestList right)
    (hsL : StrictSorted left) (hsR : StrictSorted right)
    (hsubP : PreimagesIn (aggrPathTablePreimages paths) tbl)
    (hok : aggrAssertStructuralDifference left right leftRoot rightRoot output paths = 1) :
    (∀ x, digestBytesListMem x left → ¬ digestBytesListMem x output →
      aggrLeafPreimage x ∈ tbl ∧ AggrMerklePathToOn tbl rightRoot (aggrLeafHash x)) ∧
    (∀ x, digestBytesListMem x right → ¬ digestBytesListMem x output →
      aggrLeafPreimage x ∈ tbl ∧ AggrMerklePathToOn tbl leftRoot (aggrLeafHash x)) ∧
    (∀ x, digestBytesListMem x output →
      digestBytesListMem x left ∨ digestBytesListMem x right) :=
  aggrAssertStructuralDifferenceFuel_soundOn _ left right leftRoot rightRoot output paths
    hvL hvR hsL hsR hsubP hok

/-- Optional Shape 18 Mode 3a linked-entry preimages (210-byte `0xE8 0x0F` entry serialization
plus its 33-byte Merkle leaf preimage) hashed by step `s`. -/
def aggrStepLinkedEntryPreimages (s : AggrStepWitness) : List ByteArray :=
  let pDL := aggrParseDynamicLink s.child1Preimage
  let pLeaf := aggrParseEvalAssumption s.extraPreimage0
  match pDL.bridge with
  | .noBridge => []
  | .someBridge dlSpec dlBind tgtConst codec certConst =>
      let entryAddr := aggrLinkedEntryAddr pDL.vkDigest pDL.entryIdx codec tgtConst certConst
        pLeaf.typ dlSpec dlBind
      [aggrLinkedEntryPreimage pDL.vkDigest pDL.entryIdx codec tgtConst certConst
         pLeaf.typ dlSpec dlBind,
       aggrLeafPreimage entryAddr]

/-- Complete finite list of BLAKE3 preimages hashed during a single aggregation step `s`. -/
def aggrStepPreimages (s : AggrStepWitness) : List ByteArray :=
  [byteListToByteArray s.child0Preimage,
   byteListToByteArray s.child1Preimage,
   byteListToByteArray s.outputBytes,
   byteListToByteArray s.extraPreimage0,
   aggrNodePreimage (aggrParseCheckEnv s.child0Preimage).root
     (aggrParseCheckEnv s.child1Preimage).root] ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.leftSubjTreeBytes) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.rightSubjTreeBytes) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.outSubjTreeBytes) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.leftAsmTreeBytes) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.rightAsmTreeBytes) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.outAsmTreeBytes) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.leftAxTreeBytes) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.rightAxTreeBytes) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.outAxTreeBytes) ++
  aggrPathTablePreimages s.structuralPaths ++
  aggrStepLinkedEntryPreimages s

/-- Complete finite list of BLAKE3 preimages hashed across an entire `AggrTreeWitness`. -/
def aggrTreePreimages : AggrTreeWitness → List ByteArray
  | .step0 s => aggrStepPreimages s
  | .step1 s sub => aggrStepPreimages s ++ aggrTreePreimages sub
  | .step2 s sub0 sub1 => aggrStepPreimages s ++ aggrTreePreimages sub0 ++ aggrTreePreimages sub1

/-- For any Shape `18` step `s`, every leaf in `s`'s `evalAssumptions` tree has its canonical
`0xE8 0x0E` preimage present in `tbl`. Trivially `True` for all shapes `0..17`. -/
def StepEvalPreimagesIn (tbl : List ByteArray) (s : AggrStepWitness) : Prop :=
  s.shape = 18 →
    ∀ d, digestBytesListMem d (aggrTreeBytesLeaves s.leftSubjTreeBytes) →
      HasEvalPreimageIn tbl d

/-- Witness-local preimage coverage for a single aggregation step `s`. -/
def AggrStepCovered (tbl : List ByteArray) (s : AggrStepWitness) : Prop :=
  PreimagesIn (aggrStepPreimages s) tbl ∧ StepEvalPreimagesIn tbl s

/-- Witness-local preimage coverage for an entire `AggrTreeWitness`. -/
def AggrTreeCovered (tbl : List ByteArray) : AggrTreeWitness → Prop
  | .step0 s => AggrStepCovered tbl s
  | .step1 s sub => AggrStepCovered tbl s ∧ AggrTreeCovered tbl sub
  | .step2 s sub0 sub1 =>
      AggrStepCovered tbl s ∧ AggrTreeCovered tbl sub0 ∧ AggrTreeCovered tbl sub1

namespace AggrStepCovered

theorem child0Preimage {tbl s} (h : AggrStepCovered tbl s) :
    byteListToByteArray s.child0Preimage ∈ tbl := by
  exact h.1 _ (by simp [aggrStepPreimages])

theorem child1Preimage {tbl s} (h : AggrStepCovered tbl s) :
    byteListToByteArray s.child1Preimage ∈ tbl := by
  exact h.1 _ (by simp [aggrStepPreimages])

theorem outputBytes {tbl s} (h : AggrStepCovered tbl s) :
    byteListToByteArray s.outputBytes ∈ tbl := by
  exact h.1 _ (by simp [aggrStepPreimages])

theorem extraPreimage0 {tbl s} (h : AggrStepCovered tbl s) :
    byteListToByteArray s.extraPreimage0 ∈ tbl := by
  exact h.1 _ (by simp [aggrStepPreimages])

theorem structuralNode {tbl s} (h : AggrStepCovered tbl s) :
    aggrNodePreimage (aggrParseCheckEnv s.child0Preimage).root
      (aggrParseCheckEnv s.child1Preimage).root ∈ tbl := by
  exact h.1 _ (by simp [aggrStepPreimages])

theorem leftSubjTree {tbl s} (h : AggrStepCovered tbl s) :
    PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.leftSubjTreeBytes)) tbl :=
  fun x hx => h.1 x (by simp [aggrStepPreimages, hx])

theorem rightSubjTree {tbl s} (h : AggrStepCovered tbl s) :
    PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.rightSubjTreeBytes)) tbl :=
  fun x hx => h.1 x (by simp [aggrStepPreimages, hx])

theorem outSubjTree {tbl s} (h : AggrStepCovered tbl s) :
    PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.outSubjTreeBytes)) tbl :=
  fun x hx => h.1 x (by simp [aggrStepPreimages, hx])

theorem leftAsmTree {tbl s} (h : AggrStepCovered tbl s) :
    PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.leftAsmTreeBytes)) tbl :=
  fun x hx => h.1 x (by simp [aggrStepPreimages, hx])

theorem rightAsmTree {tbl s} (h : AggrStepCovered tbl s) :
    PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.rightAsmTreeBytes)) tbl :=
  fun x hx => h.1 x (by simp [aggrStepPreimages, hx])

theorem outAsmTree {tbl s} (h : AggrStepCovered tbl s) :
    PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.outAsmTreeBytes)) tbl :=
  fun x hx => h.1 x (by simp [aggrStepPreimages, hx])

theorem leftAxTree {tbl s} (h : AggrStepCovered tbl s) :
    PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.leftAxTreeBytes)) tbl :=
  fun x hx => h.1 x (by simp [aggrStepPreimages, hx])

theorem rightAxTree {tbl s} (h : AggrStepCovered tbl s) :
    PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.rightAxTreeBytes)) tbl :=
  fun x hx => h.1 x (by simp [aggrStepPreimages, hx])

theorem outAxTree {tbl s} (h : AggrStepCovered tbl s) :
    PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves s.outAxTreeBytes)) tbl :=
  fun x hx => h.1 x (by simp [aggrStepPreimages, hx])

theorem structuralPaths {tbl s} (h : AggrStepCovered tbl s) :
    PreimagesIn (aggrPathTablePreimages s.structuralPaths) tbl :=
  fun x hx => h.1 x (by simp [aggrStepPreimages, hx])

theorem linkedEntry {tbl s dlSpec dlBind tgtConst codec certConst}
    (h : AggrStepCovered tbl s)
    (hbr : (aggrParseDynamicLink s.child1Preimage).bridge =
      .someBridge dlSpec dlBind tgtConst codec certConst) :
    let pDL := aggrParseDynamicLink s.child1Preimage
    let pLeaf := aggrParseEvalAssumption s.extraPreimage0
    aggrLinkedEntryPreimage pDL.vkDigest pDL.entryIdx codec tgtConst certConst
      pLeaf.typ dlSpec dlBind ∈ tbl ∧
    aggrLeafPreimage (aggrLinkedEntryAddr pDL.vkDigest pDL.entryIdx codec tgtConst certConst
      pLeaf.typ dlSpec dlBind) ∈ tbl := by
  refine ⟨h.1 _ ?_, h.1 _ ?_⟩
  · simp [aggrStepPreimages, aggrStepLinkedEntryPreimages, hbr]
  · simp [aggrStepPreimages, aggrStepLinkedEntryPreimages, hbr]

end AggrStepCovered

theorem aggrTreeCovered_mono {tbl₁ tbl₂ : List ByteArray}
    (hsub : PreimagesIn tbl₁ tbl₂) :
    ∀ {t : AggrTreeWitness}, AggrTreeCovered tbl₁ t → AggrTreeCovered tbl₂ t
  | .step0 _, ⟨hp, hev⟩ =>
      ⟨preimagesIn_trans hp hsub, fun h18 d hd =>
        let ⟨ba, hba, h1, h2⟩ := hev h18 d hd
        ⟨ba, hsub ba hba, h1, h2⟩⟩
  | .step1 _ _, ⟨⟨hp, hev⟩, hsubT⟩ =>
      ⟨⟨preimagesIn_trans hp hsub, fun h18 d hd =>
        let ⟨ba, hba, h1, h2⟩ := hev h18 d hd
        ⟨ba, hsub ba hba, h1, h2⟩⟩, aggrTreeCovered_mono hsub hsubT⟩
  | .step2 _ _ _, ⟨⟨hp, hev⟩, hsub0, hsub1⟩ =>
      ⟨⟨preimagesIn_trans hp hsub, fun h18 d hd =>
        let ⟨ba, hba, h1, h2⟩ := hev h18 d hd
        ⟨ba, hsub ba hba, h1, h2⟩⟩,
       aggrTreeCovered_mono hsub hsub0, aggrTreeCovered_mono hsub hsub1⟩

/-- **Single-Leaf Removal Soundness (`aggrExtractRemovedLeaf_sound` → `Aggr.EvalRemoveRel`):**
On strictly sorted lists `before`, `after`, `aggrExtractRemovedLeaf` returning `ok = 1`
establishes exact `Aggr.EvalRemoveRel`! -/
theorem aggrExtractRemovedLeaf_sound :
    ∀ (before after : DigestBytesList),
      StrictSorted before →
      (aggrExtractRemovedLeaf before after).ok = 1 →
      _root_.Aggr.EvalRemoveRel
        (fun x => digestBytesListMem x before)
        (fun x => digestBytesListMem x after)
        (aggrExtractRemovedLeaf before after).removed
  | .nil, _, _, hok => by simp [aggrExtractRemovedLeaf] at hok
  | .cons a ar, .nil, _, hok => by
    unfold aggrExtractRemovedLeaf at hok ⊢
    cases ar with
    | cons _ _ => simp at hok
    | nil =>
      exact
        { removed_mem := List.mem_cons_self
          removed_not_after := fun h => by cases h
          before_iff := fun x => by simp [digestBytesListMem, digestBytesListToList] }
  | .cons a ar, .cons b br, hsB, hok => by
    unfold aggrExtractRemovedLeaf at hok ⊢; dsimp only at hok ⊢
    by_cases hab : digestBytesEq a b = 1
    · simp only [hab, beq_self_eq_true, ↓reduceIte] at hok ⊢
      have hEqAB := (digestBytesEq_eq_one_iff a b).mp hab; subst hEqAB
      have ih := aggrExtractRemovedLeaf_sound ar br hsB.2 hok
      exact
        { removed_mem := List.mem_cons_of_mem _ ih.removed_mem
          removed_not_after := fun hm => by
            rcases List.mem_cons.mp hm with heq | htl
            · exact Nat.lt_irrefl _ (heq ▸ hsB.1 _ ih.removed_mem)
            · exact ih.removed_not_after htl
          before_iff := fun x => by
            have h := ih.before_iff x
            simp only [digestBytesListMem, digestBytesListToList, List.mem_cons] at h ⊢
            rw [h]; tauto }
    · have habf : (digestBytesEq a b == 1) = false := beq_false_of_ne hab
      simp only [habf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases hsame : aggrAssertSameList ar (.cons b br) = 1
      · simp only [hsame, beq_self_eq_true, ↓reduceIte] at hok ⊢
        have hEqAr := (aggrAssertSameList_eq_one_iff ar (.cons b br)).mp hsame
        exact
          { removed_mem := List.mem_cons_self
            removed_not_after := fun hm => by
              rw [← hEqAr] at hm
              exact Nat.lt_irrefl _ (hsB.1 a hm)
            before_iff := fun x => by
              simp [digestBytesListMem, digestBytesListToList, hEqAr] }
      · have hf : (aggrAssertSameList ar (.cons b br) == 1) = false := beq_false_of_ne hsame
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok; cases hok

/-! ### Allowed-Blob Identity Pin & Child Proof Verification Soundness -/

/-- Complete mathematical postcondition of `parseAllowedBlob`: exact 80-byte valid byte stream,
BLAKE3 digest match against `allowedDigest`, and canonical `(ixvmVkDigest, verifyIdx, selfVkDigest, aggrIdx)`. -/
structure AllowedBlobAccepted (allowedDigest : Digest32Words) (allowedBytes : ByteList)
    (ap : AllowedParams) : Prop where
  len_eq_80 : byteListLen allowedBytes = 80
  valid_bytes : ValidBytes allowedBytes
  digest_eq : packDigest (blake3HashBytes allowedBytes) = allowedDigest
  pure_blake3_eq : digest32ToBytes (blake3HashBytes allowedBytes) =
    Blake3.Pure.digest (byteListToUInt8List allowedBytes)
  fields : ∃ (ixvmAddr : DigestBytes) (verifyIdxLimb : U64Bytes)
      (selfAddr : DigestBytes) (aggrIdxLimb : U64Bytes),
    allowedBytes =
      digestBytesOnto ixvmAddr (u64BytesOnto verifyIdxLimb
        (digestBytesOnto selfAddr (u64BytesOnto aggrIdxLimb .nil))) ∧
    ValidDigestBytes ixvmAddr ∧
    ValidDigestBytes selfAddr ∧
    u64BytesToNat verifyIdxLimb < glPrime ∧
    u64BytesToNat aggrIdxLimb < glPrime ∧
    ap =
      { ixvmVkDigest := packAddress ixvmAddr
        verifyIdx := u64BytesToNat verifyIdxLimb
        selfVkDigest := packAddress selfAddr
        aggrIdx := u64BytesToNat aggrIdxLimb }

theorem parseAllowedBlob_sound {allowedDigest : Digest32Words} {allowedBytes : ByteList}
    (hok : (parseAllowedBlob allowedDigest allowedBytes).ok = 1) :
    AllowedBlobAccepted allowedDigest allowedBytes (parseAllowedBlob allowedDigest allowedBytes).val := by
  unfold parseAllowedBlob at hok ⊢; dsimp only at hok ⊢
  split at hok
  · cases hok
  · rename_i hlen; rw [ite_eq_right hlen]
    have hlen80 : byteListLen allowedBytes = 80 := by simpa [bne_iff_ne] using hlen
    split at hok
    · cases hok
    · rename_i hdig; rw [ite_eq_right hdig]
      have hdig1 := (digest32WordsEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hdig)
      have hdigEq := (digest32WordsEq_eq_one_iff _ _).mp hdig1
      split at hok
      · cases hok
      · rename_i hix0; rw [ite_eq_right hix0]
        have hix1 := (readDigest_ok_zero_or_one _).resolve_left (by simpa [beq_iff_eq] using hix0)
        obtain ⟨hvIx, hsIx, _⟩ := readDigest_sound allowedBytes hix1
        split at hok
        · cases hok
        · rename_i hvidx0; rw [ite_eq_right hvidx0]
          have hvidxCond : (readU64LE (readDigest allowedBytes).rest).ok ≠ 0 ∧
              glLtPBytes (readU64LE (readDigest allowedBytes).rest).val ≠ 0 := by
            simpa [Bool.or_eq_true, beq_iff_eq, not_or] using hvidx0
          have hvidx1 := (readU64LE_ok_zero_or_one _).resolve_left hvidxCond.1
          have hvidxLt1 := (glLtPBytes_zero_or_one _).resolve_left hvidxCond.2
          obtain ⟨hvV, hsV, _⟩ := readU64LE_sound _ hvidx1
          obtain ⟨hvalV, _⟩ := glValBytes_of_ltP hvV hvidxLt1
          split at hok
          · cases hok
          · rename_i hself0; rw [ite_eq_right hself0]
            have hself1 := (readDigest_ok_zero_or_one _).resolve_left (by simpa [beq_iff_eq] using hself0)
            obtain ⟨hvSelf, hsSelf, _⟩ := readDigest_sound _ hself1
            split at hok
            · cases hok
            · rename_i haidx0; rw [ite_eq_right haidx0]
              have haidxCond : (readU64LE (readDigest (readU64LE (readDigest allowedBytes).rest).rest).rest).ok ≠ 0 ∧
                  glLtPBytes (readU64LE (readDigest (readU64LE (readDigest allowedBytes).rest).rest).rest).val ≠ 0 := by
                simpa [Bool.or_eq_true, beq_iff_eq, not_or] using haidx0
              have haidx1 := (readU64LE_ok_zero_or_one _).resolve_left haidxCond.1
              have haidxLt1 := (glLtPBytes_zero_or_one _).resolve_left haidxCond.2
              obtain ⟨hvA, hsA, _⟩ := readU64LE_sound _ haidx1
              obtain ⟨hvalA, _⟩ := glValBytes_of_ltP hvA haidxLt1
              cases hrest : (readU64LE (readDigest (readU64LE (readDigest allowedBytes).rest).rest).rest).rest with
              | cons _ _ => simp [hrest] at hok
              | nil =>
                simp only [hrest] at hsA ⊢
                have hbytesEq : allowedBytes =
                    digestBytesOnto (readDigest allowedBytes).val
                      (u64BytesOnto (readU64LE (readDigest allowedBytes).rest).val
                        (digestBytesOnto (readDigest (readU64LE (readDigest allowedBytes).rest).rest).val
                          (u64BytesOnto (readU64LE (readDigest (readU64LE (readDigest allowedBytes).rest).rest).rest).val .nil))) :=
                  hsIx.trans (congrArg _ (hsV.trans (congrArg _ (hsSelf.trans (congrArg _ hsA)))))
                have hvalidBytes : ValidBytes allowedBytes := by
                  rw [hbytesEq]
                  unfold digestBytesOnto
                  repeat rw [validBytes_u64BytesOnto]
                  exact ⟨hvIx.1, hvIx.2.1, hvIx.2.2.1, hvIx.2.2.2, hvV,
                    hvSelf.1, hvSelf.2.1, hvSelf.2.2.1, hvSelf.2.2.2, hvA, trivial⟩
                exact
                  { len_eq_80 := hlen80
                    valid_bytes := hvalidBytes
                    digest_eq := hdigEq
                    pure_blake3_eq := blake3HashBytes_eq_pure hvalidBytes (by omega)
                    fields := ⟨(readDigest allowedBytes).val,
                      (readU64LE (readDigest allowedBytes).rest).val,
                      (readDigest (readU64LE (readDigest allowedBytes).rest).rest).val,
                      (readU64LE (readDigest (readU64LE (readDigest allowedBytes).rest).rest).rest).val,
                      hbytesEq, hvIx, hvSelf,
                      (glLtPBytes_eq_one_iff hvV).mp hvidxLt1,
                      (glLtPBytes_eq_one_iff hvA).mp haidxLt1,
                      by rw [hvalV, hvalA]⟩ }

private theorem assertSameClaims_zero_or_one (a b : U64ListList) :
    assertSameClaims a b = 0 ∨ assertSameClaims a b = 1 := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Or.inr rfl
    | cons _ _ => exact Or.inl rfl
  | cons x ra ih =>
    cases b with
    | nil => exact Or.inl rfl
    | cons y rb =>
      unfold assertSameClaims; dsimp only
      split
      · exact ih rb
      · exact Or.inl rfl

private theorem verifyRootBytesWithFloor_zero_or_one (ef : Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) :
    verifyRootBytesWithFloor ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes = 0 ∨
    verifyRootBytesWithFloor ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes = 1 := by
  unfold verifyRootBytesWithFloor
  extract_lets stmt pSys pClaims pBatch vb
  clear_value stmt pSys pClaims pBatch vb
  repeat apply ite_zero_or_one
  exact assertSameClaims_zero_or_one _ _

/-- Complete postcondition of a verified child Multi-STARK proof (`verifyChildBatchWithFloor 1`),
wrapping `CompressWrapSpec.CompressWrapAccepted` directly! -/
structure PureVerifiedChild (w : ChildProofWitness) : Prop where
  accepted :
    let stmt := computeStatementDigest w.vkBytes w.claimsBytes
    CompressWrapAccepted 0 0 0 0 0 0 0 0
      stmt.w0 stmt.w1 stmt.w2 stmt.w3 stmt.w4 stmt.w5 stmt.w6 stmt.w7
      w.vkBytes w.claimsBytes w.proofBytes
  root_ok :
    let stmt := computeStatementDigest w.vkBytes w.claimsBytes
    verifyRootBytesWithFloor 1 0 0 0 0 0 0 0 0
      stmt.w0 stmt.w1 stmt.w2 stmt.w3 stmt.w4 stmt.w5 stmt.w6 stmt.w7
      w.vkBytes w.claimsBytes w.proofBytes = 1

/-- **Child Batch Proof Soundness (`verifyChildBatch_sound`):**
Every child Multi-STARK batch verified inside `AggregatePure` produces a complete
`CompressWrapSpec.CompressWrapAccepted` proof! -/
theorem verifyChildBatch_sound {w : ChildProofWitness}
    (hok : (verifyChildBatchWithFloor 1 w).ok = 1) :
    PureVerifiedChild w ∧
    (verifyChildBatchWithFloor 1 w).val = (readClaims w.claimsBytes).val := by
  revert hok
  unfold verifyChildBatchWithFloor
  extract_lets stmt ok pClaims
  have hokDef : ok = verifyRootBytes 0 0 0 0 0 0 0 0
      stmt.w0 stmt.w1 stmt.w2 stmt.w3 stmt.w4 stmt.w5 stmt.w6 stmt.w7
      w.vkBytes w.claimsBytes w.proofBytes := rfl
  have hpClaimsDef : pClaims = readClaims w.claimsBytes := rfl
  clear_value ok pClaims
  intro hok
  by_cases h0 : ok = 0
  · simp [h0] at hok
  · have h0f : (ok == 0) = false := beq_false_of_ne h0
    have hvr01 : ok = 0 ∨ ok = 1 := by
      rw [hokDef]; exact verifyRootBytesWithFloor_zero_or_one 1 0 0 0 0 0 0 0 0
        stmt.w0 stmt.w1 stmt.w2 stmt.w3 stmt.w4 stmt.w5 stmt.w6 stmt.w7
        w.vkBytes w.claimsBytes w.proofBytes
    have hvr1 : verifyRootBytes 0 0 0 0 0 0 0 0
        stmt.w0 stmt.w1 stmt.w2 stmt.w3 stmt.w4 stmt.w5 stmt.w6 stmt.w7
        w.vkBytes w.claimsBytes w.proofBytes = 1 := hokDef ▸ hvr01.resolve_left h0
    refine ⟨⟨verifyRootBytes_sound hvr1, hvr1⟩, ?_⟩
    simp only [h0f, Bool.false_eq_true, ↓reduceIte, hpClaimsDef]

/-- Complete postcondition of `verifyChildDigestWithFloor 1` for an IxVM (`kind = 0`) or
recursive `ix_aggr` (`kind = 1`) child proof. -/
structure ChildDigestAccepted (kind : Nat) (ap : AllowedParams)
    (allowedDigest : Digest32Words) (w : ChildProofWitness) (digest : Digest32Words) : Prop where
  child : PureVerifiedChild w
  vk_pin : packDigest (blake3HashBytes w.vkBytes) = if kind = 0 then ap.ixvmVkDigest else ap.selfVkDigest
  single_claim : ∃ c, (readClaims w.claimsBytes).val = .cons c .nil ∧
    aggrClaimField c 0 = 1 ∧
    (kind = 0 → u64ListLen c = 10 ∧ aggrClaimField c 1 = ap.verifyIdx ∧ digest = aggrClaimDigest c 2) ∧
    (kind ≠ 0 → u64ListLen c = 18 ∧ aggrClaimField c 1 = ap.aggrIdx ∧
      aggrClaimDigest c 2 = allowedDigest ∧ digest = aggrClaimDigest c 10)

private theorem verifyChildBatchWithFloor_ok_01 (ef : Nat) (w : ChildProofWitness) :
    (verifyChildBatchWithFloor ef w).ok = 0 ∨ (verifyChildBatchWithFloor ef w).ok = 1 := by
  unfold verifyChildBatchWithFloor
  extract_lets stmt ok pClaims
  have hpClaims : pClaims = readClaims w.claimsBytes := rfl
  clear_value stmt ok pClaims
  apply ite_ok_zero_or_one ParseU64ListList.ok rfl
  rw [hpClaims]
  exact readClaims_ok_zero_or_one w.claimsBytes

private def verifyChildDigestCore (kind : Nat) (ap : AllowedParams) (allowedDigest : Digest32Words)
    (vkDig expectedVk : Digest32Words) (vc : ParseU64ListList) : VerifyChildDigestOut :=
  let bad : VerifyChildDigestOut := { ok := 0, digest := zeroDigest32Words }
  if digest32WordsEq vkDig expectedVk == 0 then bad
  else if vc.ok == 0 then bad
  else
    let oc := aggrOnlyClaim vc.val
    if oc.ok == 0 then bad
    else if aggrClaimField oc.claim 0 != 1 then bad
    else if kind == 0 then
      if u64ListLen oc.claim != 10 then bad
      else if aggrClaimField oc.claim 1 != ap.verifyIdx then bad
      else { ok := 1, digest := aggrClaimDigest oc.claim 2 }
    else
      if u64ListLen oc.claim != 18 then bad
      else if aggrClaimField oc.claim 1 != ap.aggrIdx then bad
      else if digest32WordsEq (aggrClaimDigest oc.claim 2) allowedDigest == 0 then bad
      else { ok := 1, digest := aggrClaimDigest oc.claim 10 }

private theorem verifyChildDigest_eq_core (ef kind : Nat) (ap : AllowedParams)
    (allowedDigest : Digest32Words) (w : ChildProofWitness) :
    verifyChildDigestWithFloor ef kind ap allowedDigest w =
      verifyChildDigestCore kind ap allowedDigest
        (packDigest (blake3HashBytes w.vkBytes))
        (if kind == 0 then ap.ixvmVkDigest else ap.selfVkDigest)
        (verifyChildBatchWithFloor ef w) := rfl

private theorem verifyChildDigestCore_sound (kind : Nat) (ap : AllowedParams)
    (allowedDigest vkDig expectedVk : Digest32Words) (vc : ParseU64ListList)
    (hok : (verifyChildDigestCore kind ap allowedDigest vkDig expectedVk vc).ok = 1) :
    digest32WordsEq vkDig expectedVk = 1 ∧
    vc.ok ≠ 0 ∧
    ∃ c, vc.val = .cons c .nil ∧ aggrClaimField c 0 = 1 ∧
      (kind = 0 → u64ListLen c = 10 ∧ aggrClaimField c 1 = ap.verifyIdx ∧
        (verifyChildDigestCore kind ap allowedDigest vkDig expectedVk vc).digest = aggrClaimDigest c 2) ∧
      (kind ≠ 0 → u64ListLen c = 18 ∧ aggrClaimField c 1 = ap.aggrIdx ∧
        digest32WordsEq (aggrClaimDigest c 2) allowedDigest = 1 ∧
        (verifyChildDigestCore kind ap allowedDigest vkDig expectedVk vc).digest = aggrClaimDigest c 10) := by
  unfold verifyChildDigestCore at hok ⊢
  dsimp only at hok ⊢
  by_cases hvk : digest32WordsEq vkDig expectedVk = 0
  · simp [hvk] at hok
  · have hvk1 : digest32WordsEq vkDig expectedVk = 1 :=
      (digest32WordsEq_zero_or_one _ _).resolve_left hvk
    simp only [hvk1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hvc0 : vc.ok = 0
    · simp [hvc0] at hok
    · have hvcf : (vc.ok == 0) = false := beq_false_of_ne hvc0
      simp only [hvcf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      cases hcl : vc.val with
      | nil => simp [hcl, aggrOnlyClaim] at hok
      | cons c rest =>
        cases rest with
        | cons _ _ => simp [hcl, aggrOnlyClaim] at hok
        | nil =>
          rw [hcl] at hok
          dsimp only [aggrOnlyClaim] at hok ⊢
          simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          by_cases hch : aggrClaimField c 0 = 1
          · simp only [hch, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok ⊢
            refine ⟨trivial, hvc0, c, rfl, hch, ?_, ?_⟩
            · intro hk0
              simp only [hk0, beq_self_eq_true, ↓reduceIte] at hok ⊢
              by_cases h10 : u64ListLen c = 10
              · simp only [h10, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                by_cases hvi : aggrClaimField c 1 = ap.verifyIdx
                · simp only [hvi, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨trivial, trivial, trivial⟩
                · simp [hvi] at hok
              · simp [h10] at hok
            · intro hkne
              have hk0f : (kind == 0) = false := beq_false_of_ne hkne
              simp only [hk0f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              by_cases h18 : u64ListLen c = 18
              · simp only [h18, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                by_cases hai : aggrClaimField c 1 = ap.aggrIdx
                · simp only [hai, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                  by_cases hal : digest32WordsEq (aggrClaimDigest c 2) allowedDigest = 0
                  · simp [hal] at hok
                  · have hal1 : digest32WordsEq (aggrClaimDigest c 2) allowedDigest = 1 :=
                      (digest32WordsEq_zero_or_one _ _).resolve_left hal
                    simp only [hal1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨trivial, trivial, trivial, trivial⟩
                · simp [hai] at hok
              · simp [h18] at hok
          · simp [hch] at hok

theorem verifyChildDigest_sound {kind : Nat} {ap : AllowedParams}
    {allowedDigest : Digest32Words} {w : ChildProofWitness}
    (hok : (verifyChildDigestWithFloor 1 kind ap allowedDigest w).ok = 1) :
    ChildDigestAccepted kind ap allowedDigest w
      (verifyChildDigestWithFloor 1 kind ap allowedDigest w).digest := by
  rw [verifyChildDigest_eq_core] at hok ⊢
  obtain ⟨hvk1, hvc0, c, hcl, hch1, hk0, hkne⟩ :=
    verifyChildDigestCore_sound kind ap allowedDigest _ _ _ hok
  have hvkEq := (digest32WordsEq_eq_one_iff _ _).mp hvk1
  have hvkPin : packDigest (blake3HashBytes w.vkBytes) =
      if kind = 0 then ap.ixvmVkDigest else ap.selfVkDigest := by
    by_cases hk : kind = 0
    · simpa [hk] using hvkEq
    · have hbf : (kind == 0) = false := beq_false_of_ne hk
      simpa [hk, hbf] using hvkEq
  have hvc1 : (verifyChildBatchWithFloor 1 w).ok = 1 :=
    (verifyChildBatchWithFloor_ok_01 1 w).resolve_left hvc0
  obtain ⟨hchild, hvalEq⟩ := verifyChildBatch_sound hvc1
  have hrcVal : (readClaims w.claimsBytes).val = .cons c .nil := by
    rw [← hvalEq, hcl]
  exact ⟨hchild, hvkPin, c, hrcVal, hch1, hk0, fun hne =>
    let ⟨h18, hai, hal1, hdig⟩ := hkne hne
    ⟨h18, hai, (digest32WordsEq_eq_one_iff _ _).mp hal1, hdig⟩⟩

/-- Extracted recursive child claim digest equals `digest` whenever `verifyChildDigestWithFloor 1 1` succeeds. -/
theorem extractRecursiveChildDigest_eq {ap : AllowedParams} {allowedDigest : Digest32Words}
    {w : ChildProofWitness}
    (hok : (verifyChildDigestWithFloor 1 1 ap allowedDigest w).ok = 1) :
    extractRecursiveChildDigest w.claimsBytes =
      (verifyChildDigestWithFloor 1 1 ap allowedDigest w).digest := by
  have hacc := verifyChildDigest_sound hok
  obtain ⟨c, hcl, _, _, h1⟩ := hacc.single_claim
  obtain ⟨_, _, _, hdig⟩ := h1 (by decide)
  unfold extractRecursiveChildDigest
  have hrcOk : (readClaims w.claimsBytes).ok = 1 := hacc.child.accepted.claims_ok
  simp only [hrcOk, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hcl,
    aggrOnlyClaim, hdig]

/-! ### Shape 10 Range Leaf & Shapes 11–12 Telescoping Soundness in `K` -/

private theorem rangeSumAux_congr_local {f g : Nat → Ix.Cert.MultiStark.K} {lo n : Nat}
    (h : ∀ k, lo ≤ k → k < lo + n → f k = g k) :
    _root_.Aggr.rangeSumAux Ix.Cert.Aggr.kResidualMonoid f lo n =
      _root_.Aggr.rangeSumAux Ix.Cert.Aggr.kResidualMonoid g lo n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [_root_.Aggr.rangeSumAux]
    rw [h lo (Nat.le_refl _) (by omega),
        ih (fun k h1 h2 => h k (by omega) (by omega))]

/-- **Shape 10 Range Loop Soundness (`aggrVerifyRange_sound`):**
Every shard `s ∈ [shard, shard + n)` satisfies `CompressWrapSpec.ShardAccepted` AND the
accumulated residual equals `extGlToK acc + rangeSum kResidualMonoid (shardProofResidualAt proofs shard) shard (shard + n)`. -/
theorem aggrVerifyRange_sound (sys : SysKey) :
    ∀ (n : Nat) (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound)
      (shard : Nat) (input : ByteList) (lch fch z0 acc : ExtGl),
      (aggrVerifyRangeWithFloor 1 sys headers proofs pinned shard n input lch fch z0 acc).ok = 1 →
      shardProofListLen proofs = n ∧
      ShardsAllAccepted sys (shardHeaderListTake n headers) proofs pinned shard input lch fch z0 ∧
      extGlToK (aggrVerifyRangeWithFloor 1 sys headers proofs pinned shard n input lch fch z0 acc).residual =
        extGlToK acc +
          _root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid
            (shardProofResidualAt proofs shard) shard (shard + n)
  | 0, _, proofs, _, shard, _, _, _, _, acc, hok => by
    cases proofs with
    | cons _ _ => simp [aggrVerifyRangeWithFloor] at hok
    | nil =>
      refine ⟨rfl, trivial, ?_⟩
      change extGlToK acc = extGlToK acc + _root_.Aggr.rangeSumAux Ix.Cert.Aggr.kResidualMonoid _ shard (shard + 0 - shard)
      have h0 : shard + 0 - shard = 0 := by omega
      rw [h0]; simp [_root_.Aggr.rangeSumAux, Ix.Cert.Aggr.kResidualMonoid]
  | n + 1, headers, proofs, pinned, shard, input, lch, fch, z0, acc, hok => by
    cases headers with
    | nil => simp [aggrVerifyRangeWithFloor] at hok
    | cons h hrest =>
      cases proofs with
      | nil => simp [aggrVerifyRangeWithFloor] at hok
      | cons p prest =>
        unfold aggrVerifyRangeWithFloor at hok ⊢; dsimp only at hok ⊢
        by_cases hr0 : (verifyShardWithFloor 1 sys h shard p input lch fch z0 (nextPins pinned)).ok = 0
        · simp [hr0] at hok
        · have hr1 : (verifyShard sys h shard p input lch fch z0 (nextPins pinned)).ok = 1 :=
            (verifyShardWithFloor_ok_zero_or_one 1 sys h shard p input lch fch z0 (nextPins pinned)).resolve_left hr0
          have hr0f : ((verifyShardWithFloor 1 sys h shard p input lch fch z0 (nextPins pinned)).ok == 0) = false := beq_false_of_ne hr0
          simp only [hr0f, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          have hsa := verifyShard_sound hr1
          obtain ⟨hlen, hrestAcc, hsum⟩ :=
            aggrVerifyRange_sound sys n hrest prest (restPins pinned) (shard + 1) input lch fch z0
              (extAdd acc (verifyShardWithFloor 1 sys h shard p input lch fch z0 (nextPins pinned)).lastAcc) hok
          refine ⟨by simp [shardProofListLen, hlen]; omega, ⟨hsa, hrestAcc⟩, ?_⟩
          rw [hsum, extGlToK_add]
          have hlast : (verifyShardWithFloor 1 sys h shard p input lch fch z0 (nextPins pinned)).lastAcc = lastAcc p.intermediateAccs :=
            hsa.lastAcc_eq
          rw [hlast]
          unfold _root_.Aggr.rangeSum
          have hd1 : shard + (n + 1) - shard = n + 1 := by omega
          have hd2 : shard + 1 + n - (shard + 1) = n := by omega
          rw [hd1, hd2]
          simp only [_root_.Aggr.rangeSumAux]
          have h0 : shardProofResidualAt (.cons p prest) shard shard = extGlToK (lastAcc p.intermediateAccs) := by
            unfold shardProofResidualAt
            simp [shardProofListGetAcc]
          have hcongr :
              _root_.Aggr.rangeSumAux Ix.Cert.Aggr.kResidualMonoid (shardProofResidualAt prest (shard + 1)) (shard + 1) n =
              _root_.Aggr.rangeSumAux Ix.Cert.Aggr.kResidualMonoid (shardProofResidualAt (.cons p prest) shard) (shard + 1) n := by
            apply rangeSumAux_congr_local
            intro k hk1 _
            unfold shardProofResidualAt
            have hn1 : ¬ k < shard + 1 := by omega
            have hn2 : ¬ k < shard := by omega
            have hsub : k - shard = (k - (shard + 1)) + 1 := by omega
            simp [hn1, hn2, hsub, shardProofListGetAcc]
          rw [h0, hcongr]
          change extGlToK acc + extGlToK (lastAcc p.intermediateAccs) + _ =
            extGlToK acc + (extGlToK (lastAcc p.intermediateAccs) + _)
          rw [add_assoc]

/-- Additive shift law for `messagesAcc` in `Ix.Cert.MultiStark.K`. -/
theorem messagesAcc_add_spec (acc : ExtGl) (ms : BatchMessageList) (lch fch : ExtGl) :
    (messagesAcc acc ms lch fch).ok = (messagesAcc extZero ms lch fch).ok ∧
    ((messagesAcc acc ms lch fch).ok = 1 →
      extGlToK (messagesAcc acc ms lch fch).lastAcc =
        extGlToK (messagesAcc extZero ms lch fch).lastAcc + extGlToK acc) := by
  induction ms generalizing acc with
  | nil =>
    exact ⟨rfl, fun _ => by simp [messagesAcc, extGlToK_zero]⟩
  | cons m rest ih =>
    unfold messagesAcc; dsimp only
    by_cases hz : extIsZero (extAdd lch (fingerprintVals fch m.args)) = 1
    · simp [hz]
    · have hzf : (extIsZero (extAdd lch (fingerprintVals fch m.args)) == 1) = false := beq_false_of_ne hz
      simp only [hzf, Bool.false_eq_true, ↓reduceIte]
      set term := extScale (extInvDirect (extAdd lch (fingerprintVals fch m.args))) (glValBytes m.multiplicity)
      have h1 := ih (extAdd acc term)
      have h2 := ih (extAdd extZero term)
      refine ⟨h1.1.trans h2.1.symm, fun hok => ?_⟩
      have hok2 : (messagesAcc (extAdd extZero term) rest lch fch).ok = 1 := by
        rw [h2.1, ← h1.1]; exact hok
      rw [h1.2 hok, h2.2 hok2, extGlToK_add, extGlToK_add, extGlToK_zero, zero_add]
      ring

/-! ### Shape 17 Uniform Security Envelope & Shape 18 Validator Isolation -/

/-- **Shape 17 Uniform Security Envelope Equivalence (`aggrAssertSecurityEnvelope_iff`):**
`aggrAssertSecurityEnvelope p = 1` holds iff `Ix.Cert.Aggr.SecurityEnvelopeOk (toStarkParams p)` holds
(which by `Ix.Cert.Aggr.securityEnvelopeOk_iff` implies BOTH `Ix.Cert.MultiStark.checkParams = true`
AND `Aiur.meetsSecurityFloor = true`!). -/
theorem aggrAssertSecurityEnvelope_iff (p : SysParams) :
    aggrAssertSecurityEnvelope p = 1 ↔ Ix.Cert.Aggr.SecurityEnvelopeOk (toStarkParams p) := by
  constructor
  · intro hok
    unfold aggrAssertSecurityEnvelope at hok
    obtain ⟨hcap, hok⟩ := ite_nat_eq_one_right hok
    obtain ⟨hfin, hok⟩ := ite_nat_eq_one_right hok
    obtain ⟨har, hok⟩ := ite_nat_eq_one_right hok
    have hs := checkSecurityFloor_sound hok
    have hcap0 : p.capHeight = 0 := by simpa [bne_iff_ne] using hcap
    have hfin0 : p.logFinalPolyLen = 0 := by simpa [bne_iff_ne] using hfin
    have har1 : p.maxLogArity = 1 := by simpa [bne_iff_ne] using har
    have hudEq : Ix.Cert.Aggr.udMillibitsPerQuery p.logBlowup = udMillibitsOf p.logBlowup := by
      have hlb : p.logBlowup = 1 ∨ p.logBlowup = 2 ∨ p.logBlowup = 3 ∨ p.logBlowup = 4 := by
        have := hs.logBlowup_ge; have := hs.logBlowup_le; omega
      rcases hlb with h | h | h | h <;> rw [h] <;> rfl
    exact ⟨hcap0, hfin0, har1, hs.logBlowup_ge, hs.logBlowup_le, hs.numQueries_pos,
      hs.commitPow_le, hs.queryPow_le, hs.conjectured_ge_220,
      by simpa [Ix.Cert.Aggr.minProvableUdMillibits, Ix.Cert.Aggr.udQueryMillibits, toStarkParams, hudEq] using hs.ud_ge_80000,
      by simpa [Ix.Cert.Aggr.minJohnson128Millibits, Ix.Cert.Aggr.johnsonQueryMillibits, toStarkParams] using hs.johnson_ge_128000⟩
  · rintro ⟨hcap, hfin, har, hlb1, hlb4, hnq, hcp, hqp, hconj, hud, hj⟩
    unfold aggrAssertSecurityEnvelope checkSecurityFloor
    simp only [toStarkParams, Ix.Cert.Aggr.minProvableUdMillibits, Ix.Cert.Aggr.udQueryMillibits,
      Ix.Cert.Aggr.minJohnson128Millibits, Ix.Cert.Aggr.johnsonQueryMillibits,
      Aiur.maxProofOfWorkBits, Aiur.minConjecturedSecurityBits] at *
    have hcapB : (p.capHeight != 0) = false := by simp [hcap]
    have hfinB : (p.logFinalPolyLen != 0) = false := by simp [hfin]
    have harB : (p.maxLogArity != 1) = false := by simp [har]
    simp only [hcapB, hfinB, harB, Bool.false_eq_true, ↓reduceIte]
    have h1 : (decide (p.logBlowup < 1) || decide (p.logBlowup > 4)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have h2 : ¬ p.numQueries < 1 := by omega
    have h3 : (decide (p.commitPowBits > 32) || decide (p.queryPowBits > 32)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have h4 : ¬ p.logBlowup * p.numQueries + p.queryPowBits < 220 := by omega
    simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
    have hlbCases : p.logBlowup = 1 ∨ p.logBlowup = 2 ∨ p.logBlowup = 3 ∨ p.logBlowup = 4 := by omega
    rcases hlbCases with hlb | hlb | hlb | hlb <;>
    · rw [hlb] at hud hj ⊢
      simp only [Ix.Cert.Aggr.udMillibitsPerQuery] at hud
      simp only [show (1 == 1) = true from rfl, show (2 == 1) = false from rfl,
        show (2 == 2) = true from rfl, show (3 == 1) = false from rfl,
        show (3 == 2) = false from rfl, show (3 == 3) = true from rfl,
        show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
        show (4 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      split; · omega
      split; · omega
      rfl

/-- Exact validator characterization of `aggrParseEvalAssumed` (Shape 18 child 0):
admits ONLY validators `∈ {10, 11, 12, 13}` (never `3`/`4`/`5`/`14`/`15`), and
`linked = .none ↔ validator ∈ {10, 11}`. -/
theorem aggrParseEvalAssumed_valid {bs : ByteList}
    (hok : (aggrParseEvalAssumed bs).ok = 1) :
    let p := aggrParseEvalAssumed bs
    (p.tag = 228 ∨ p.tag = 229) ∧
    ((p.ctx.validator = 10 ∨ p.ctx.validator = 11) ∧ p.linked = .none ∨
     (p.ctx.validator = 12 ∨ p.ctx.validator = 13) ∧ ∃ r, p.linked = .some r) := by
  dsimp only
  revert hok
  unfold aggrParseEvalAssumed
  extract_lets bad rTag rFmt rVal rSpec rBind rAx rTgt rAsm ctx rEval rEvalOpt rLnk
  have hbad : bad.ok = 0 := rfl
  have hctx : ctx = { spec := rSpec.val, binding := rBind.val, axioms := rAx.val, validator := rVal.val } := rfl
  clear_value bad rTag rFmt rVal rSpec rBind rAx rTgt rAsm ctx rEval rEvalOpt rLnk
  intro hok
  obtain ⟨htag, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalAssumedOut.ok) hbad hok; rw [heq]
  have htagOk : rTag.val = 228 ∨ rTag.val = 229 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_and] at htag
    by_cases h228 : rTag.val = 228
    · exact Or.inl h228
    · exact Or.inr (by_contra fun h229 => htag.2 h228 h229)
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalAssumedOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalAssumedOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalAssumedOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalAssumedOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalAssumedOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalAssumedOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalAssumedOut.ok) hbad hok; rw [heq]
  by_cases h1011 : (rVal.val == 10 || rVal.val == 11) = true
  · rw [ite_eq_left h1011] at hok ⊢
    obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalAssumedOut.ok) hbad hok; rw [heq]
    cases hr : rEval.rest with
    | cons _ _ => rw [hr] at hok; dsimp only at hok; rw [hbad] at hok; cases hok
    | nil =>
      dsimp only
      simp only [Bool.or_eq_true, beq_iff_eq] at h1011
      rw [hctx]
      exact ⟨htagOk, Or.inl ⟨h1011, rfl⟩⟩
  · rw [ite_eq_right h1011] at hok ⊢
    by_cases h1213 : (rVal.val == 12 || rVal.val == 13) = true
    · rw [ite_eq_left h1213] at hok ⊢
      obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalAssumedOut.ok) hbad hok; rw [heq]
      cases hv : rEvalOpt.val with
      | none => rw [hv] at hok; dsimp only at hok; rw [hbad] at hok; cases hok
      | some evalRoot =>
        rw [hv] at hok; dsimp only at hok ⊢
        obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalAssumedOut.ok) hbad hok; rw [heq]
        cases hr : rLnk.rest with
        | cons _ _ => rw [hr] at hok; dsimp only at hok; rw [hbad] at hok; cases hok
        | nil =>
          dsimp only
          simp only [Bool.or_eq_true, beq_iff_eq] at h1213
          rw [hctx]
          exact ⟨htagOk, Or.inr ⟨h1213, _, rfl⟩⟩
    · rw [ite_eq_right h1213] at hok; rw [hbad] at hok; cases hok

/-- **Strict Shape 18 Validator Isolation (`aggrParseEvalDischargeOut_isolation`):**
Any output accepted by `aggrParseEvalDischargeOut` satisfies ALL four isolation invariants:
1. `outVal ∈ {10, 11, 12, 13, 14, 15}` — **NEVER standard validator `3`, `4`, or `5`!**
2. If `c0Val ∈ {12, 13}`, then `outVal = c0Val` and `linkedOpt = .some _` (linked claims can NEVER drop links).
3. If `linkedOpt = .some _`, then `(c0Val ∈ {10, 12} ∧ outVal = 12) ∨ (c0Val ∈ {11, 13} ∧ outVal = 13)`.
4. If `evalOpt = .none ∧ linkedOpt = .none`, then `(c0Val = 10 ∧ outVal = 14) ∨ (c0Val = 11 ∧ outVal = 15)`! -/
theorem aggrParseEvalDischargeOut_isolation {bs : ByteList} {expectedTag c0Val : Nat}
    (hok : (aggrParseEvalDischargeOut bs expectedTag c0Val).ok = 1) :
    let p := aggrParseEvalDischargeOut bs expectedTag c0Val
    (p.ctx.validator ≠ 3 ∧ p.ctx.validator ≠ 4 ∧ p.ctx.validator ≠ 5) ∧
    (p.ctx.validator = 10 ∨ p.ctx.validator = 11 ∨ p.ctx.validator = 12 ∨
     p.ctx.validator = 13 ∨ p.ctx.validator = 14 ∨ p.ctx.validator = 15) ∧
    ((c0Val = 12 ∨ c0Val = 13) → p.ctx.validator = c0Val ∧ ∃ r, p.linkedOpt = .some r) ∧
    ((∃ r, p.linkedOpt = .some r) →
      ((c0Val = 10 ∨ c0Val = 12) ∧ p.ctx.validator = 12) ∨
      ((c0Val = 11 ∨ c0Val = 13) ∧ p.ctx.validator = 13)) ∧
    (p.evalOpt = .none ∧ p.linkedOpt = .none →
      (c0Val = 10 ∧ p.ctx.validator = 14) ∨ (c0Val = 11 ∧ p.ctx.validator = 15)) ∧
    ((∃ r, p.evalOpt = .some r) ∧ p.linkedOpt = .none →
      (c0Val = 10 ∨ c0Val = 11) ∧ p.ctx.validator = c0Val) := by
  dsimp only
  revert hok
  unfold aggrParseEvalDischargeOut
  extract_lets bad rTag rFmt rVal rSpec rBind rAx rTgt rAsm outVal ctx linkedVal rEvalOpt rLnk rEval
  have hbad : bad.ok = 0 := rfl
  have hctx : ctx = { spec := rSpec.val, binding := rBind.val, axioms := rAx.val, validator := outVal } := rfl
  have hlvDef : linkedVal = if (c0Val == 10 || c0Val == 12) = true then 12 else 13 := rfl
  clear_value bad rTag rFmt rVal rSpec rBind rAx rTgt rAsm outVal ctx linkedVal rEvalOpt rLnk rEval
  intro hok
  obtain ⟨hc0, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  have hc0Cases : c0Val = 10 ∨ c0Val = 11 ∨ c0Val = 12 ∨ c0Val = 13 := by
    simp only [Bool.and_eq_true, bne_iff_ne] at hc0
    by_cases h10 : c0Val = 10; · exact Or.inl h10
    by_cases h11 : c0Val = 11; · exact Or.inr (Or.inl h11)
    by_cases h12 : c0Val = 12; · exact Or.inr (Or.inr (Or.inl h12))
    by_cases h13 : c0Val = 13; · exact Or.inr (Or.inr (Or.inr h13))
    exact absurd ⟨⟨⟨h10, h11⟩, h12⟩, h13⟩ hc0
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  by_cases hlv : (outVal == linkedVal) = true
  · rw [ite_eq_left hlv] at hok ⊢
    obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
    obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
    cases hr : rLnk.rest with
    | cons _ _ => rw [hr] at hok; dsimp only at hok; rw [hbad] at hok; cases hok
    | nil =>
      rw [hctx]; dsimp only
      have hlvEq : outVal = if (c0Val == 10 || c0Val == 12) = true then 12 else 13 := by
        rw [← hlvDef]; simpa [beq_iff_eq] using hlv
      rcases hc0Cases with rfl | rfl | rfl | rfl <;>
      · simp at hlvEq
        refine ⟨by omega, by omega, ?_, ?_, (fun ⟨_, hn⟩ => by cases hn), (fun ⟨_, hn⟩ => by cases hn)⟩
        · intro h1213; rcases h1213 with h | h <;> first | omega | exact ⟨hlvEq, _, rfl⟩
        · intro _; first | exact Or.inl ⟨by omega, hlvEq⟩ | exact Or.inr ⟨by omega, hlvEq⟩
  · rw [ite_eq_right hlv] at hok ⊢
    by_cases h1011 : (c0Val == 10 || c0Val == 11) = true
    · rw [ite_eq_left h1011] at hok ⊢
      simp only [Bool.or_eq_true, beq_iff_eq] at h1011
      by_cases hsame : (outVal == c0Val) = true
      · rw [ite_eq_left hsame] at hok ⊢
        obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
        cases hr : rEval.rest with
        | cons _ _ => rw [hr] at hok; dsimp only at hok; rw [hbad] at hok; cases hok
        | nil =>
          rw [hctx]; dsimp only
          have hvalEq : outVal = c0Val := by simpa [beq_iff_eq] using hsame
          rcases h1011 with rfl | rfl <;>
          exact ⟨by omega, by omega, (fun h => by omega), (fun ⟨_, hn⟩ => by cases hn),
            (fun ⟨hn, _⟩ => by cases hn), fun _ => ⟨by omega, hvalEq⟩⟩
      · rw [ite_eq_right hsame] at hok ⊢
        by_cases hplus4 : (outVal == c0Val + 4) = true
        · rw [ite_eq_left hplus4] at hok ⊢
          cases hr : rAsm.rest with
          | cons _ _ => rw [hr] at hok; dsimp only at hok; rw [hbad] at hok; cases hok
          | nil =>
            rw [hctx]; dsimp only
            have hvalEq : outVal = c0Val + 4 := by simpa [beq_iff_eq] using hplus4
            rcases h1011 with rfl | rfl <;>
            exact ⟨by omega, by omega, (fun h => by omega), (fun ⟨_, hn⟩ => by cases hn),
              (fun _ => by omega), fun ⟨⟨_, hn⟩, _⟩ => by cases hn⟩
        · rw [ite_eq_right hplus4] at hok; rw [hbad] at hok; cases hok
    · rw [ite_eq_right h1011] at hok; rw [hbad] at hok; cases hok

private theorem verifyChildDigest_ok_01 (k : Nat) (ap : AllowedParams) (ad : Digest32Words)
    (w : ChildProofWitness) :
    (verifyChildDigestWithFloor 1 k ap ad w).ok = 0 ∨
    (verifyChildDigestWithFloor 1 k ap ad w).ok = 1 := by
  unfold verifyChildDigestWithFloor
  extract_lets bad vkDig expectedVk vc oc
  have hb0 : bad.ok = 0 := rfl
  clear_value bad vkDig expectedVk vc oc
  repeat apply ite_ok_zero_or_one VerifyChildDigestOut.ok hb0
  split
  · repeat apply ite_ok_zero_or_one VerifyChildDigestOut.ok hb0
    exact Or.inr rfl
  · repeat apply ite_ok_zero_or_one VerifyChildDigestOut.ok hb0
    exact Or.inr rfl

private theorem parseAllowedBlob_ok_01 (ad : Digest32Words) (bs : ByteList) :
    (parseAllowedBlob ad bs).ok = 0 ∨ (parseAllowedBlob ad bs).ok = 1 := by
  unfold parseAllowedBlob
  extract_lets bad rIxvm rVidx rSelf rAidx
  have hb0 : bad.ok = 0 := rfl
  clear_value bad rIxvm rVidx rSelf rAidx
  repeat apply ite_ok_zero_or_one ParseAllowedOut.ok hb0
  split
  · exact Or.inl hb0
  · exact Or.inr rfl

private theorem aggrParseEvalAssumed_ok_01 (bs : ByteList) :
    (aggrParseEvalAssumed bs).ok = 0 ∨ (aggrParseEvalAssumed bs).ok = 1 := by
  unfold aggrParseEvalAssumed
  extract_lets bad rTag rFmt rVal rSpec rBind rAx rTgt rAsm ctx rEval rEvalOpt rLnk
  have hb0 : bad.ok = 0 := rfl
  clear_value bad rTag rFmt rVal rSpec rBind rAx rTgt rAsm ctx rEval rEvalOpt rLnk
  repeat apply ite_ok_zero_or_one ParseEvalAssumedOut.ok hb0
  split
  · apply ite_ok_zero_or_one ParseEvalAssumedOut.ok hb0
    split
    · exact Or.inl hb0
    · exact Or.inr rfl
  · split
    · apply ite_ok_zero_or_one ParseEvalAssumedOut.ok hb0
      split
      · exact Or.inl hb0
      · apply ite_ok_zero_or_one ParseEvalAssumedOut.ok hb0
        split
        · exact Or.inl hb0
        · exact Or.inr rfl
    · exact Or.inl hb0

private theorem aggrParseEvalDischargeOut_ok_01 (bs : ByteList) (t c0 : Nat) :
    (aggrParseEvalDischargeOut bs t c0).ok = 0 ∨ (aggrParseEvalDischargeOut bs t c0).ok = 1 := by
  unfold aggrParseEvalDischargeOut
  extract_lets bad rTag rFmt rVal rSpec rBind rAx rTgt rAsm outVal ctx linkedVal rEvalOpt rLnk rEval
  have hb0 : bad.ok = 0 := rfl
  clear_value bad rTag rFmt rVal rSpec rBind rAx rTgt rAsm outVal ctx linkedVal rEvalOpt rLnk rEval
  repeat apply ite_ok_zero_or_one ParseEvalDischargeOut.ok hb0
  split
  · repeat apply ite_ok_zero_or_one ParseEvalDischargeOut.ok hb0
    split
    · exact Or.inl hb0
    · exact Or.inr rfl
  · split
    · split
      · apply ite_ok_zero_or_one ParseEvalDischargeOut.ok hb0
        split
        · exact Or.inl hb0
        · exact Or.inr rfl
      · split
        · split
          · exact Or.inl hb0
          · exact Or.inr rfl
        · exact Or.inl hb0
    · exact Or.inl hb0

private theorem aggrParseEvalDischargeOut_validator_eq {bs : ByteList} {t c0 : Nat}
    (hok : (aggrParseEvalDischargeOut bs t c0).ok = 1) :
    (readU8 (readU8 (readU8 bs).rest).rest).val =
      (aggrParseEvalDischargeOut bs t c0).ctx.validator := by
  revert hok
  unfold aggrParseEvalDischargeOut
  extract_lets bad rTag rFmt rVal rSpec rBind rAx rTgt rAsm outVal ctx linkedVal rEvalOpt rLnk rEval
  have hbad : bad.ok = 0 := rfl
  have hEq : (readU8 (readU8 (readU8 bs).rest).rest).val = ctx.validator := rfl
  clear_value bad rTag rFmt rVal rSpec rBind rAx rTgt rAsm outVal ctx linkedVal rEvalOpt rLnk rEval
  intro hok
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
  by_cases hlv : (outVal == linkedVal) = true
  · rw [ite_eq_left hlv] at hok ⊢
    obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
    obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
    cases hr : rLnk.rest with
    | cons _ _ => rw [hr] at hok; dsimp only at hok; rw [hbad] at hok; cases hok
    | nil => exact hEq
  · rw [ite_eq_right hlv] at hok ⊢
    by_cases h1011 : (c0 == 10 || c0 == 11) = true
    · rw [ite_eq_left h1011] at hok ⊢
      by_cases hsame : (outVal == c0) = true
      · rw [ite_eq_left hsame] at hok ⊢
        obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseEvalDischargeOut.ok) hbad hok; rw [heq]
        cases hr : rEval.rest with
        | cons _ _ => rw [hr] at hok; dsimp only at hok; rw [hbad] at hok; cases hok
        | nil => exact hEq
      · rw [ite_eq_right hsame] at hok ⊢
        by_cases hplus4 : (outVal == c0 + 4) = true
        · rw [ite_eq_left hplus4] at hok ⊢
          cases hr : rAsm.rest with
          | cons _ _ => rw [hr] at hok; dsimp only at hok; rw [hbad] at hok; cases hok
          | nil => exact hEq
        · rw [ite_eq_right hplus4] at hok; rw [hbad] at hok; cases hok
    · rw [ite_eq_right h1011] at hok; rw [hbad] at hok; cases hok

/-- **Headline Shape 18 Mode Isolation Theorem (`verifyShapeDischargeEval_mode_isolation`):**
In ANY accepted Shape 18 step:
1. Both child 0 and child 1 satisfy `ChildDigestAccepted` (with `CompressWrapAccepted`),
2. Output validator is strictly in `{10, 11, 12, 13, 14, 15}` — **NEVER `3`, `4`, or `5`**,
3. Mode 1 (`tag = 227`) is impossible; child 1 tag is strictly `228` (Mode 2) or `232` (Mode 3a),
4. In Mode 2 (`tag = 228`), full unlinked discharge lands strictly on validator `14`/`15`
   (`ValidatorMode.dischargeAllEvals`) with `linkedOpt = .none`,
5. In Mode 3a (`tag = 232`), output ALWAYS commits a non-empty `linkedOpt = .some _` under
   linked validator `12`/`13` (`ValidatorMode.toLinkedMode`)! -/
theorem verifyShapeDischargeEval_mode_isolation
    {ap : AllowedParams} {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hok : verifyShapeDischargeEval 1 ap allowedDigest outClaimDigest w = 1) :
    let p0 := aggrParseEvalAssumed w.child0Preimage
    let pOut := aggrParseEvalDischargeOut w.outputBytes p0.tag p0.ctx.validator
    (w.auxKind0 = 0 ∨ w.auxKind0 = 1) ∧
    (w.auxKind1 = 0 ∨ w.auxKind1 = 1) ∧
    ChildDigestAccepted w.auxKind0 ap allowedDigest w.child0
      (verifyChildDigestWithFloor 1 w.auxKind0 ap allowedDigest w.child0).digest ∧
    ChildDigestAccepted w.auxKind1 ap allowedDigest w.child1
      (verifyChildDigestWithFloor 1 w.auxKind1 ap allowedDigest w.child1).digest ∧
    p0.ok = 1 ∧ pOut.ok = 1 ∧
    (pOut.ctx.validator ≠ 3 ∧ pOut.ctx.validator ≠ 4 ∧ pOut.ctx.validator ≠ 5) ∧
    ((readU8 w.child1Preimage).val = 228 ∨
     ((readU8 w.child1Preimage).val = 232 ∧ w.auxKind1 = 1 ∧
       (pOut.ctx.validator = 12 ∨ pOut.ctx.validator = 13) ∧ ∃ r, pOut.linkedOpt = .some r)) := by
  dsimp only
  unfold verifyShapeDischargeEval at hok
  obtain ⟨hk, hok⟩ := ite_nat_eq_one_right hok
  have hk0 : w.auxKind0 = 0 ∨ w.auxKind0 = 1 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, not_or, not_and] at hk
    by_cases h0 : w.auxKind0 = 0; · exact Or.inl h0
    · exact Or.inr (by_contra fun h1 => hk.1 h0 h1)
  have hk1 : w.auxKind1 = 0 ∨ w.auxKind1 = 1 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, not_or, not_and] at hk
    by_cases h0 : w.auxKind1 = 0; · exact Or.inl h0
    · exact Or.inr (by_contra fun h1 => hk.2 h0 h1)
  generalize hc0Def : verifyChildDigestWithFloor 1 w.auxKind0 ap allowedDigest w.child0 = c0 at hok
  obtain ⟨hc0_0, hok⟩ := ite_nat_eq_one_right hok
  generalize hc1Def : verifyChildDigestWithFloor 1 w.auxKind1 ap allowedDigest w.child1 = c1 at hok
  obtain ⟨hc1_0, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  generalize hp0Def : aggrParseEvalAssumed w.child0Preimage = p0 at hok
  obtain ⟨hp0_0, hok⟩ := ite_nat_eq_one_right hok
  generalize hpOutDef : aggrParseEvalDischargeOut w.outputBytes p0.tag p0.ctx.validator = pOut at hok
  obtain ⟨hpOut_0, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  generalize ht0 : aggrCheckCanonicalTree p0.evalRoot w.leftSubjTreeBytes = tEval0 at hok
  generalize ht1 : aggrCheckOptionalTree pOut.evalOpt w.rightSubjTreeBytes = tEvalOut at hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  generalize hrem : aggrExtractRemovedLeaf tEval0.val tEvalOut.val = rem at hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  generalize hpLeaf : aggrParseEvalAssumption w.extraPreimage0 = pLeaf at hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  generalize hrC1Def : readU8 w.child1Preimage = rC1Tag at hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  have hc0_1 : (verifyChildDigestWithFloor 1 w.auxKind0 ap allowedDigest w.child0).ok = 1 :=
    (verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hc0Def]; simpa [beq_iff_eq] using hc0_0)
  have hc1_1 : (verifyChildDigestWithFloor 1 w.auxKind1 ap allowedDigest w.child1).ok = 1 :=
    (verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hc1Def]; simpa [beq_iff_eq] using hc1_0)
  have hp0_1 : (aggrParseEvalAssumed w.child0Preimage).ok = 1 :=
    (aggrParseEvalAssumed_ok_01 _).resolve_left (by rw [hp0Def]; simpa [beq_iff_eq] using hp0_0)
  have hpOut_1 : (aggrParseEvalDischargeOut w.outputBytes
      (aggrParseEvalAssumed w.child0Preimage).tag
      (aggrParseEvalAssumed w.child0Preimage).ctx.validator).ok = 1 :=
    (aggrParseEvalDischargeOut_ok_01 _ _ _).resolve_left
      (by rw [hp0Def, hpOutDef]; simpa [beq_iff_eq] using hpOut_0)
  have hiso := aggrParseEvalDischargeOut_isolation hpOut_1
  refine ⟨hk0, hk1,
    by rw [← hc0Def]; exact verifyChildDigest_sound hc0_1,
    by rw [← hc1Def]; exact verifyChildDigest_sound hc1_1,
    by rw [← hp0Def]; exact hp0_1,
    by rw [← hpOutDef, ← hp0Def]; exact hpOut_1,
    by rw [← hpOutDef, ← hp0Def]; exact hiso.1, ?_⟩
  by_cases h228 : rC1Tag.val = 228
  · exact Or.inl h228
  · have h228f : ¬ ((rC1Tag.val == 228) = true) := by simpa [beq_iff_eq] using h228
    rw [ite_eq_right h228f] at hok
    by_cases h232 : rC1Tag.val = 232
    · have h232t : (rC1Tag.val == 232) = true := by simp [h232]
      rw [ite_eq_left h232t] at hok
      obtain ⟨hk1ne, hok⟩ := ite_nat_eq_one_right hok
      have hk1eq : w.auxKind1 = 1 := by simpa [bne_iff_ne] using hk1ne
      generalize hpDL : aggrParseDynamicLink w.child1Preimage = pDL at hok
      obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
      cases hcirc : pLeaf.circuit with
      | noCircuitRef => rw [hcirc] at hok; cases hok
      | someCircuitRef _ _ =>
        rw [hcirc] at hok
        cases hbr : pDL.bridge with
        | noBridge => rw [hbr] at hok; cases hok
        | someBridge dlSpec dlBind tgtConst codec certConst =>
          rw [hbr] at hok; dsimp only at hok
          obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
          obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
          obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
          obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
          obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
          obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
          obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
          generalize hentry : aggrLinkedEntryAddr pDL.vkDigest pDL.entryIdx codec tgtConst certConst
            pLeaf.typ dlSpec dlBind = entryAddr at hok
          obtain ⟨hlnk, _⟩ := ite_nat_eq_one_right hok
          have hsomeLnk : ∃ r, (aggrParseEvalDischargeOut w.outputBytes
              (aggrParseEvalAssumed w.child0Preimage).tag
              (aggrParseEvalAssumed w.child0Preimage).ctx.validator).linkedOpt = .some r := by
            rw [hp0Def, hpOutDef]
            cases hlo : pOut.linkedOpt with
            | none => simp [hlo, aggrAssertLinkedMerge] at hlnk
            | some r => exact ⟨r, rfl⟩
          have h1213 : (aggrParseEvalDischargeOut w.outputBytes
              (aggrParseEvalAssumed w.child0Preimage).tag
              (aggrParseEvalAssumed w.child0Preimage).ctx.validator).ctx.validator = 12 ∨
            (aggrParseEvalDischargeOut w.outputBytes
              (aggrParseEvalAssumed w.child0Preimage).tag
              (aggrParseEvalAssumed w.child0Preimage).ctx.validator).ctx.validator = 13 := by
            rcases hiso.2.2.2.1 hsomeLnk with ⟨_, h12⟩ | ⟨_, h13⟩
            · exact Or.inl h12
            · exact Or.inr h13
          exact Or.inr ⟨h232, hk1eq,
            by rw [← hpOutDef, ← hp0Def]; exact h1213,
            by rw [← hpOutDef, ← hp0Def]; exact hsomeLnk⟩
    · have h232f : ¬ ((rC1Tag.val == 232) = true) := by simpa [beq_iff_eq] using h232
      rw [ite_eq_right h232f] at hok; cases hok

/-- **Headline Standard-Validator Non-Aliasing (`verifyAggregateStep_shape18_never_standard_validator`):**
No accepted Shape 18 (`w.shape = 18`) aggregation step can EVER emit an output claim with
standard validator `3`, `4`, or `5` — Mode 2 equality-reflection roots are strictly segregated
onto validators `14`/`15`, and Mode 3a linked roots onto `12`/`13`! -/
theorem verifyAggregateStep_shape18_never_standard_validator
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hshape : w.shape = 18)
    (hok : verifyAggregateStep allowedDigest outClaimDigest w = 1) :
    let p0 := aggrParseEvalAssumed w.child0Preimage
    let pOut := aggrParseEvalDischargeOut w.outputBytes p0.tag p0.ctx.validator
    pOut.ok = 1 ∧
    pOut.ctx.validator ≠ 3 ∧ pOut.ctx.validator ≠ 4 ∧ pOut.ctx.validator ≠ 5 ∧
    (aggrParseCheckEnv w.outputBytes).ok = 0 ∧
    (aggrParseCheck w.outputBytes).ok = 0 := by
  dsimp only
  unfold verifyAggregateStep verifyAggregateStepWithFloor at hok
  generalize hpa : parseAllowedBlob allowedDigest w.allowedBytes = pa at hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  simp only [hshape, show (18 == 0) = false from rfl, show (18 == 1) = false from rfl,
    show (18 == 2) = false from rfl, show (18 == 3) = false from rfl, show (18 == 4) = false from rfl,
    show (18 == 5) = false from rfl, show (18 == 6) = false from rfl, show (18 == 7) = false from rfl,
    show (18 == 8) = false from rfl, show (18 == 9) = false from rfl, show (18 == 10) = false from rfl,
    show (18 == 11) = false from rfl, show (18 == 12) = false from rfl, show (18 == 13) = false from rfl,
    show (18 == 14) = false from rfl, show (18 == 15) = false from rfl, show (18 == 16) = false from rfl,
    show (18 == 17) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
  have hm := verifyShapeDischargeEval_mode_isolation hok
  obtain ⟨_, _, _, _, _, hpOut, ⟨hn3, hn4, hn5⟩, _⟩ := hm
  have hvalEq := aggrParseEvalDischargeOut_validator_eq hpOut
  have hce0 : (aggrParseCheckEnv w.outputBytes).ok = 0 := by
    unfold aggrParseCheckEnv
    generalize hrTag : readU8 w.outputBytes = rTag
    by_cases h1 : (rTag.ok == 0 || rTag.val != 229) = true
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      generalize hrFmt : readU8 rTag.rest = rFmt
      by_cases h2 : (rFmt.ok == 0 || rFmt.val != 4) = true
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2]
        generalize hrVal : readU8 rFmt.rest = rVal
        have h3 : (rVal.ok == 0 || (rVal.val != 3 && rVal.val != 4 && rVal.val != 5)) = true := by
          rw [← hrVal, ← hrFmt, ← hrTag, hvalEq]; simp [hn3, hn4, hn5]
        rw [ite_eq_left h3]
  have hc0 : (aggrParseCheck w.outputBytes).ok = 0 := by
    unfold aggrParseCheck
    generalize hrTag : readU8 w.outputBytes = rTag
    by_cases h1 : (rTag.ok == 0 || rTag.val != 228) = true
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      generalize hrFmt : readU8 rTag.rest = rFmt
      by_cases h2 : (rFmt.ok == 0 || rFmt.val != 4) = true
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2]
        generalize hrVal : readU8 rFmt.rest = rVal
        have h3 : (rVal.ok == 0 || (rVal.val != 3 && rVal.val != 4)) = true := by
          rw [← hrVal, ← hrFmt, ← hrTag, hvalEq]; simp [hn3, hn4]
        rw [ite_eq_left h3]
  exact ⟨hpOut, hn3, hn4, hn5, hce0, hc0⟩

/-! ## Section 3: Part 1 Headline — `AggregatePure` → `PureAcceptedAggrTree` & `Ix.Cert.Aggr.AcceptedAggrTree` -/

/-- Complete shape-by-shape mathematical postcondition of `verifyAggregateStep allowedDigest outClaimDigest w = 1`
across ALL 19 aggregation shapes (`0..18`). -/
structure AggregateStepAccepted (allowedDigest outClaimDigest : Digest32Words)
    (w : AggrStepWitness) : Prop where
  allowed_ok : AllowedBlobAccepted allowedDigest w.allowedBytes
    (parseAllowedBlob allowedDigest w.allowedBytes).val
  shape_lt_19 : w.shape < 19
  shape_post :
    let ap := (parseAllowedBlob allowedDigest w.allowedBytes).val
    match w.shape with
    | 0 => ChildDigestAccepted 0 ap allowedDigest w.child0 outClaimDigest
    | 1 => ChildDigestAccepted 1 ap allowedDigest w.child0 outClaimDigest
    | 2 => verifyShapePairFlat 1 0 0 ap allowedDigest outClaimDigest w = 1 ∧
        ChildDigestAccepted 0 ap allowedDigest w.child0
          (verifyChildDigestWithFloor 1 0 ap allowedDigest w.child0).digest ∧
        ChildDigestAccepted 0 ap allowedDigest w.child1
          (verifyChildDigestWithFloor 1 0 ap allowedDigest w.child1).digest
    | 3 => verifyShapePairFlat 1 0 1 ap allowedDigest outClaimDigest w = 1 ∧
        ChildDigestAccepted 0 ap allowedDigest w.child0
          (verifyChildDigestWithFloor 1 0 ap allowedDigest w.child0).digest ∧
        ChildDigestAccepted 1 ap allowedDigest w.child1
          (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1).digest
    | 4 => verifyShapePairFlat 1 1 0 ap allowedDigest outClaimDigest w = 1 ∧
        ChildDigestAccepted 1 ap allowedDigest w.child0
          (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0).digest ∧
        ChildDigestAccepted 0 ap allowedDigest w.child1
          (verifyChildDigestWithFloor 1 0 ap allowedDigest w.child1).digest
    | 5 => verifyShapePairFlat 1 1 1 ap allowedDigest outClaimDigest w = 1 ∧
        ChildDigestAccepted 1 ap allowedDigest w.child0
          (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0).digest ∧
        ChildDigestAccepted 1 ap allowedDigest w.child1
          (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1).digest
    | 6 => verifyShapePairStructural 1 0 0 ap allowedDigest outClaimDigest w = 1 ∧
        ChildDigestAccepted 0 ap allowedDigest w.child0
          (verifyChildDigestWithFloor 1 0 ap allowedDigest w.child0).digest ∧
        ChildDigestAccepted 0 ap allowedDigest w.child1
          (verifyChildDigestWithFloor 1 0 ap allowedDigest w.child1).digest
    | 7 => verifyShapePairStructural 1 0 1 ap allowedDigest outClaimDigest w = 1 ∧
        ChildDigestAccepted 0 ap allowedDigest w.child0
          (verifyChildDigestWithFloor 1 0 ap allowedDigest w.child0).digest ∧
        ChildDigestAccepted 1 ap allowedDigest w.child1
          (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1).digest
    | 8 => verifyShapePairStructural 1 1 0 ap allowedDigest outClaimDigest w = 1 ∧
        ChildDigestAccepted 1 ap allowedDigest w.child0
          (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0).digest ∧
        ChildDigestAccepted 0 ap allowedDigest w.child1
          (verifyChildDigestWithFloor 1 0 ap allowedDigest w.child1).digest
    | 9 => verifyShapePairStructural 1 1 1 ap allowedDigest outClaimDigest w = 1 ∧
        ChildDigestAccepted 1 ap allowedDigest w.child0
          (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0).digest ∧
        ChildDigestAccepted 1 ap allowedDigest w.child1
          (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1).digest
    | 10 => verifyShapeRangeLeaf 1 ap outClaimDigest w = 1 ∧
        packDigest (blake3HashBytes w.rangeVkBytes) = ap.ixvmVkDigest ∧
        (readSystem w.rangeVkBytes).ok = 1 ∧
        let pRng := aggrParseRange w.outputBytes
        let lo := glValBytes pRng.lo
        let hi := glValBytes pRng.hi
        lo ≤ hi ∧
        let rCnt := readCount w.rangeShardProofsBytes
        let rPrfs := readShardProofVecN rCnt.rest (hi - lo)
        shardProofListLen rPrfs.val = hi - lo ∧
        extGlToK pRng.residual =
          _root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardProofResidualAt rPrfs.val lo) lo hi
    | 11 => verifyShapeRangeJoin 1 ap allowedDigest outClaimDigest w = 1 ∧
        ChildDigestAccepted 1 ap allowedDigest w.child0
          (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0).digest ∧
        ChildDigestAccepted 1 ap allowedDigest w.child1
          (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1).digest ∧
        extGlToK (aggrParseRange w.child0Preimage).residual +
          extGlToK (aggrParseRange w.child1Preimage).residual =
          extGlToK (aggrParseRange w.outputBytes).residual
    | 12 => verifyShapeRangeRoot 1 ap allowedDigest outClaimDigest w = 1 ∧
        ChildDigestAccepted 1 ap allowedDigest w.child0
          (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0).digest ∧
        packDigest (blake3HashBytes w.rangeVkBytes) = ap.ixvmVkDigest ∧
        (readSystem w.rangeVkBytes).ok = 1
    | 13 => verifyShapeDischargeBinding 1 0 ap allowedDigest outClaimDigest w = 1 ∧
        ChildDigestAccepted 0 ap allowedDigest w.child0
          (verifyChildDigestWithFloor 1 0 ap allowedDigest w.child0).digest ∧
        ChildDigestAccepted 0 ap allowedDigest w.child1
          (verifyChildDigestWithFloor 1 0 ap allowedDigest w.child1).digest ∧
        (aggrParseCheckEnv w.child0Preimage).ctx.validator = 4 ∧
        (aggrParseCheckEnv w.outputBytes).ctx.validator = 3
    | 14 => verifyShapeDischargeBinding 1 1 ap allowedDigest outClaimDigest w = 1 ∧
        ChildDigestAccepted 1 ap allowedDigest w.child0
          (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0).digest ∧
        ChildDigestAccepted 0 ap allowedDigest w.child1
          (verifyChildDigestWithFloor 1 0 ap allowedDigest w.child1).digest ∧
        (aggrParseCheckEnv w.child0Preimage).ctx.validator = 4 ∧
        (aggrParseCheckEnv w.outputBytes).ctx.validator = 3
    | 15 => verifyShapeCrossBinding 1 ap allowedDigest outClaimDigest w = 1 ∧
        ChildDigestAccepted 1 ap allowedDigest w.child0
          (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0).digest ∧
        ChildDigestAccepted 1 ap allowedDigest w.child1
          (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1).digest ∧
        (aggrParseCheckEnv w.outputBytes).ctx.validator = 5
    | 16 => verifyShapeCatalogJoin 1 ap allowedDigest outClaimDigest w = 1 ∧
        ChildDigestAccepted 1 ap allowedDigest w.child0
          (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0).digest ∧
        ChildDigestAccepted 1 ap allowedDigest w.child1
          (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1).digest
    | 17 => verifyShapeDynamicLink 1 ap allowedDigest outClaimDigest w = 1 ∧
        PureVerifiedChild w.child0 ∧
        Ix.Cert.Aggr.SecurityEnvelopeOk (toStarkParams (readSystem w.child0.vkBytes).val.params)
    | 18 => verifyShapeDischargeEval 1 ap allowedDigest outClaimDigest w = 1 ∧
        let p0 := aggrParseEvalAssumed w.child0Preimage
        let pOut := aggrParseEvalDischargeOut w.outputBytes p0.tag p0.ctx.validator
        pOut.ok = 1 ∧
        pOut.ctx.validator ≠ 3 ∧ pOut.ctx.validator ≠ 4 ∧ pOut.ctx.validator ≠ 5
    | _ => False

private theorem aggrAssertSameContext_validator_eq {a b : CheckEnvCtx}
    (h : ¬ (aggrAssertSameContext a b == 0) = true) : a.validator = b.validator := by
  have hne : aggrAssertSameContext a b ≠ 0 := by simpa [beq_iff_eq] using h
  unfold aggrAssertSameContext aggrAssertSameContextBase at hne
  split at hne
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.2
  · exact absurd rfl hne

private theorem aggrParseRange_valid {bs : ByteList}
    (hok : ¬ ((aggrParseRange bs).ok == 0) = true) :
    ValidU64Bytes (aggrParseRange bs).lo ∧
    ValidU64Bytes (aggrParseRange bs).hi ∧
    glLtPBytes (aggrParseRange bs).lo = 1 ∧
    glLtPBytes (aggrParseRange bs).hi = 1 := by
  revert hok
  unfold aggrParseRange
  extract_lets bad rTag rd rLo rHi r0 r1 r2
  have hbad : bad.ok = 0 := rfl
  have hrLo : rLo = readU64LE rd.rest := rfl
  have hrHi : rHi = readU64LE rLo.rest := rfl
  clear_value bad rTag rd rLo rHi r0 r1 r2
  split; · intro h; rw [hbad] at h; exact absurd rfl h
  split; · intro h; rw [hbad] at h; exact absurd rfl h
  split; · intro h; rw [hbad] at h; exact absurd rfl h
  rename_i h3
  split; · intro h; rw [hbad] at h; exact absurd rfl h
  rename_i h4
  split; · intro h; rw [hbad] at h; exact absurd rfl h
  split; · intro h; rw [hbad] at h; exact absurd rfl h
  split; · intro h; rw [hbad] at h; exact absurd rfl h
  cases r2.rest with
  | cons _ _ => intro h; rw [hbad] at h; exact absurd rfl h
  | nil =>
    intro _
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h3 h4
    have hloOk : (readU64LE rd.rest).ok = 1 :=
      (readU64LE_ok_zero_or_one rd.rest).resolve_left (by rw [← hrLo]; exact h3.1)
    have hhiOk : (readU64LE rLo.rest).ok = 1 :=
      (readU64LE_ok_zero_or_one rLo.rest).resolve_left (by rw [← hrHi]; exact h4.1)
    have hvLo : ValidU64Bytes rLo.val := by rw [hrLo]; exact (readU64LE_sound rd.rest hloOk).1
    have hvHi : ValidU64Bytes rHi.val := by rw [hrHi]; exact (readU64LE_sound rLo.rest hhiOk).1
    exact ⟨hvLo, hvHi,
      (glLtPBytes_zero_or_one _).resolve_left h3.2,
      (glLtPBytes_zero_or_one _).resolve_left h4.2⟩

private theorem u64BytesLe_zero_or_one (x y : U64Bytes) :
    u64BytesLe x y = 0 ∨ u64BytesLe x y = 1 := by
  unfold u64BytesLe
  split; · (split <;> simp)
  split; · (split <;> simp)
  split; · (split <;> simp)
  split; · (split <;> simp)
  split; · (split <;> simp)
  split; · (split <;> simp)
  split; · (split <;> simp)
  split <;> simp

private theorem aggrVerifyRangeWithFloor_ok_01 (sys : SysKey) :
    ∀ (n : Nat) (hs : ShardHeaderList) (ps : ShardProofList) (pd : OpenedRound) (s : Nat)
      (inp : ByteList) (l f z a : ExtGl),
      (aggrVerifyRangeWithFloor 1 sys hs ps pd s n inp l f z a).ok = 0 ∨
      (aggrVerifyRangeWithFloor 1 sys hs ps pd s n inp l f z a).ok = 1
  | 0, _, ps, _, _, _, _, _, _, _ => by
    cases ps with
    | nil => exact Or.inr rfl
    | cons _ _ => exact Or.inl rfl
  | n + 1, hs, ps, pd, s, inp, l, f, z, a => by
    cases hs with
    | nil => exact Or.inl rfl
    | cons h hrest =>
      cases ps with
      | nil => exact Or.inl rfl
      | cons p prest =>
        unfold aggrVerifyRangeWithFloor; dsimp only
        split
        · exact Or.inl rfl
        · exact aggrVerifyRangeWithFloor_ok_01 sys n hrest prest _ (s + 1) inp l f z _

private theorem verifyShapeRangeLeaf_sound {ap : AllowedParams}
    {outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hok : verifyShapeRangeLeaf 1 ap outClaimDigest w = 1) :
    packDigest (blake3HashBytes w.rangeVkBytes) = ap.ixvmVkDigest ∧
    (readSystem w.rangeVkBytes).ok = 1 ∧
    let sys := (readSystem w.rangeVkBytes).val
    let pRng := aggrParseRange w.outputBytes
    let pPre := aggrCheckPreamble pRng.batchDigest sys.params.pinning w.rangePreambleBytes
    let bfs := batchChallenges sys pPre.headers pPre.messages pPre.pinned
    let lo := glValBytes pRng.lo
    let hi := glValBytes pRng.hi
    lo ≤ hi ∧
    let rCnt := readCount w.rangeShardProofsBytes
    let rPrfs := readShardProofVecN rCnt.rest (hi - lo)
    shardProofListLen rPrfs.val = hi - lo ∧
    ShardsAllAccepted sys (shardHeaderListTake (hi - lo) (shardHeaderListDrop lo pPre.headers))
      rPrfs.val (openedRoundDrop lo pPre.pinned) lo bfs.input bfs.lch bfs.fch bfs.z0 ∧
    extGlToK pRng.residual =
      _root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardProofResidualAt rPrfs.val lo) lo hi := by
  dsimp only
  unfold verifyShapeRangeLeaf at hok
  obtain ⟨hvk, hok⟩ := ite_nat_eq_one_right hok
  have hvkEq := (digest32WordsEq_eq_one_iff _ _).mp
    ((digest32WordsEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hvk))
  generalize hpSys : readSystem w.rangeVkBytes = pSys at hok ⊢
  obtain ⟨hsys, hok⟩ := ite_nat_eq_one_right hok
  have hsys1 : pSys.ok = 1 := by
    rw [← hpSys]; exact (readSystem_ok_zero_or_one w.rangeVkBytes).resolve_left (by rw [hpSys]; simpa [beq_iff_eq] using hsys)
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  generalize hpRng : aggrParseRange w.outputBytes = pRng at hok ⊢
  obtain ⟨hrng, hok⟩ := ite_nat_eq_one_right hok
  have hrngValid : ValidU64Bytes pRng.lo ∧ ValidU64Bytes pRng.hi ∧
      glLtPBytes pRng.lo = 1 ∧ glLtPBytes pRng.hi = 1 := by
    rw [← hpRng]; exact aggrParseRange_valid (by rw [hpRng]; exact hrng)
  generalize hpPre : aggrCheckPreamble pRng.batchDigest pSys.val.params.pinning w.rangePreambleBytes = pPre at hok ⊢
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  generalize hbfs : batchChallenges pSys.val pPre.headers pPre.messages pPre.pinned = bfs at hok ⊢
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨hle0, hok⟩ := ite_nat_eq_one_right hok
  have hle1 : u64BytesLe pRng.lo pRng.hi = 1 :=
    (u64BytesLe_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hle0)
  have hloLeHi : glValBytes pRng.lo ≤ glValBytes pRng.hi := by
    rw [(glValBytes_of_ltP hrngValid.1 hrngValid.2.2.1).1,
        (glValBytes_of_ltP hrngValid.2.1 hrngValid.2.2.2).1]
    exact (u64BytesLe_eq_one_iff hrngValid.1 hrngValid.2.1).mp hle1
  generalize hlo : glValBytes pRng.lo = lo at hok hloLeHi ⊢
  generalize hhi : glValBytes pRng.hi = hi at hok hloLeHi ⊢
  generalize hrCnt : readCount w.rangeShardProofsBytes = rCnt at hok ⊢
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  generalize hrPrfs : readShardProofVecN rCnt.rest (hi - lo) = rPrfs at hok ⊢
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  cases hrest : rPrfs.rest with
  | cons _ _ => rw [hrest] at hok; cases hok
  | nil =>
    rw [hrest] at hok
    generalize hvr : aggrVerifyRangeWithFloor 1 pSys.val
      (shardHeaderListDrop lo pPre.headers) rPrfs.val (openedRoundDrop lo pPre.pinned) lo (hi - lo)
        bfs.input bfs.lch bfs.fch bfs.z0 extZero = vr at hok
    dsimp only at hok
    obtain ⟨hvr0, hEqRes⟩ := ite_nat_eq_one_right hok
    have hvr1 : (aggrVerifyRangeWithFloor 1 pSys.val
        (shardHeaderListDrop lo pPre.headers) rPrfs.val (openedRoundDrop lo pPre.pinned) lo (hi - lo)
        bfs.input bfs.lch bfs.fch bfs.z0 extZero).ok = 1 :=
      (aggrVerifyRangeWithFloor_ok_01 _ _ _ _ _ _ _ _ _ _ _).resolve_left
        (by rw [hvr]; simpa [beq_iff_eq] using hvr0)
    obtain ⟨hplen, hShards, hsum⟩ := aggrVerifyRange_sound _ _ _ _ _ _ _ _ _ _ _ hvr1
    have hResEq := (extGlToK_eq_iff _ _).mp hEqRes
    have hhiEq : lo + (hi - lo) = hi := by omega
    rw [hvr, extGlToK_zero, zero_add, hhiEq] at hsum
    have hfinal : extGlToK pRng.residual =
        _root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardProofResidualAt rPrfs.val lo) lo hi :=
      hResEq.symm.trans hsum
    exact ⟨hvkEq, hsys1, hloLeHi, hplen, hShards, hfinal⟩

private theorem verifyShapeWrap_sound {k : Nat} {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hp : verifyShapeWrap 1 k ap allowedDigest outClaimDigest w = 1) :
    ChildDigestAccepted k ap allowedDigest w.child0 outClaimDigest := by
  unfold verifyShapeWrap at hp
  generalize hcDef : verifyChildDigestWithFloor 1 k ap allowedDigest w.child0 = c at hp
  obtain ⟨h0, hEq⟩ := ite_nat_eq_one_right hp
  have hc := verifyChildDigest_sound
    ((verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hcDef]; simpa [beq_iff_eq] using h0))
  have hdig : c.digest = outClaimDigest := (digest32WordsEq_eq_one_iff _ _).mp hEq
  rw [hcDef, hdig] at hc
  exact hc

private theorem verifyShapePairFlat_sound {lk rk : Nat} {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hp : verifyShapePairFlat 1 lk rk ap allowedDigest outClaimDigest w = 1) :
    ChildDigestAccepted lk ap allowedDigest w.child0
      (verifyChildDigestWithFloor 1 lk ap allowedDigest w.child0).digest ∧
    ChildDigestAccepted rk ap allowedDigest w.child1
      (verifyChildDigestWithFloor 1 rk ap allowedDigest w.child1).digest := by
  unfold verifyShapePairFlat at hp
  generalize hcL : verifyChildDigestWithFloor 1 lk ap allowedDigest w.child0 = cL at hp
  obtain ⟨h0, hp⟩ := ite_nat_eq_one_right hp
  generalize hcR : verifyChildDigestWithFloor 1 rk ap allowedDigest w.child1 = cR at hp
  obtain ⟨h1, _⟩ := ite_nat_eq_one_right hp
  exact ⟨by rw [← hcL]; exact verifyChildDigest_sound ((verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hcL]; simpa [beq_iff_eq] using h0)),
         by rw [← hcR]; exact verifyChildDigest_sound ((verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hcR]; simpa [beq_iff_eq] using h1))⟩

private theorem verifyShapePairStructural_sound {lk rk : Nat} {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hp : verifyShapePairStructural 1 lk rk ap allowedDigest outClaimDigest w = 1) :
    ChildDigestAccepted lk ap allowedDigest w.child0
      (verifyChildDigestWithFloor 1 lk ap allowedDigest w.child0).digest ∧
    ChildDigestAccepted rk ap allowedDigest w.child1
      (verifyChildDigestWithFloor 1 rk ap allowedDigest w.child1).digest := by
  unfold verifyShapePairStructural at hp
  generalize hcL : verifyChildDigestWithFloor 1 lk ap allowedDigest w.child0 = cL at hp
  obtain ⟨h0, hp⟩ := ite_nat_eq_one_right hp
  generalize hcR : verifyChildDigestWithFloor 1 rk ap allowedDigest w.child1 = cR at hp
  obtain ⟨h1, _⟩ := ite_nat_eq_one_right hp
  exact ⟨by rw [← hcL]; exact verifyChildDigest_sound ((verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hcL]; simpa [beq_iff_eq] using h0)),
         by rw [← hcR]; exact verifyChildDigest_sound ((verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hcR]; simpa [beq_iff_eq] using h1))⟩

private theorem verifyShapeRangeJoin_sound {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hp : verifyShapeRangeJoin 1 ap allowedDigest outClaimDigest w = 1) :
    ChildDigestAccepted 1 ap allowedDigest w.child0
      (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0).digest ∧
    ChildDigestAccepted 1 ap allowedDigest w.child1
      (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1).digest ∧
    extGlToK (aggrParseRange w.child0Preimage).residual +
      extGlToK (aggrParseRange w.child1Preimage).residual =
      extGlToK (aggrParseRange w.outputBytes).residual := by
  unfold verifyShapeRangeJoin at hp
  generalize hcL : verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0 = cL at hp
  obtain ⟨h0, hp⟩ := ite_nat_eq_one_right hp
  generalize hcR : verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1 = cR at hp
  obtain ⟨h1, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hpL : aggrParseRange w.child0Preimage = pL at hp
  generalize hpR : aggrParseRange w.child1Preimage = pR at hp
  generalize hpO : aggrParseRange w.outputBytes = pO at hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hEq⟩ := ite_nat_eq_one_right hp
  have hsum : extGlToK pL.residual + extGlToK pR.residual = extGlToK pO.residual := by
    rw [← extGlToK_add]; exact (extGlToK_eq_iff _ _).mp hEq
  exact ⟨by rw [← hcL]; exact verifyChildDigest_sound ((verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hcL]; simpa [beq_iff_eq] using h0)),
         by rw [← hcR]; exact verifyChildDigest_sound ((verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hcR]; simpa [beq_iff_eq] using h1)),
         hsum⟩

private theorem verifyShapeRangeRoot_sound {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hp : verifyShapeRangeRoot 1 ap allowedDigest outClaimDigest w = 1) :
    ChildDigestAccepted 1 ap allowedDigest w.child0
      (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0).digest ∧
    packDigest (blake3HashBytes w.rangeVkBytes) = ap.ixvmVkDigest ∧
    (readSystem w.rangeVkBytes).ok = 1 := by
  unfold verifyShapeRangeRoot at hp
  generalize hc0 : verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0 = c0 at hp
  obtain ⟨h0, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hpRng : aggrParseRange w.child0Preimage = pRng at hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hvk, hp⟩ := ite_nat_eq_one_right hp
  generalize hpSys : readSystem w.rangeVkBytes = pSys at hp
  obtain ⟨hsys, _⟩ := ite_nat_eq_one_right hp
  have hvkEq := (digest32WordsEq_eq_one_iff _ _).mp
    ((digest32WordsEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hvk))
  have hsys1 : pSys.ok = 1 := by
    rw [← hpSys]; exact (readSystem_ok_zero_or_one w.rangeVkBytes).resolve_left
      (by rw [hpSys]; simpa [beq_iff_eq] using hsys)
  exact ⟨by rw [← hc0]; exact verifyChildDigest_sound ((verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hc0]; simpa [beq_iff_eq] using h0)),
         hvkEq, hsys1⟩

private theorem verifyShapeDischargeBinding_sound {k : Nat} {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hp : verifyShapeDischargeBinding 1 k ap allowedDigest outClaimDigest w = 1) :
    ChildDigestAccepted k ap allowedDigest w.child0
      (verifyChildDigestWithFloor 1 k ap allowedDigest w.child0).digest ∧
    ChildDigestAccepted 0 ap allowedDigest w.child1
      (verifyChildDigestWithFloor 1 0 ap allowedDigest w.child1).digest ∧
    (aggrParseCheckEnv w.child0Preimage).ctx.validator = 4 ∧
    (aggrParseCheckEnv w.outputBytes).ctx.validator = 3 := by
  unfold verifyShapeDischargeBinding at hp
  generalize hc0 : verifyChildDigestWithFloor 1 k ap allowedDigest w.child0 = c0 at hp
  obtain ⟨h0, hp⟩ := ite_nat_eq_one_right hp
  generalize hcB : verifyChildDigestWithFloor 1 0 ap allowedDigest w.child1 = cB at hp
  obtain ⟨h1, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hpC : aggrParseCheckEnv w.child0Preimage = pC at hp
  obtain ⟨hpc, hp⟩ := ite_nat_eq_one_right hp
  generalize hpB : aggrParseBinding w.child1Preimage = pB at hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hpO : aggrParseCheckEnv w.outputBytes = pO at hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hsame, _⟩ := ite_nat_eq_one_right hp
  have hv4 : pC.ctx.validator = 4 := by
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_not] at hpc
    exact hpc.2
  have hctx3 : pO.ctx.validator = 3 :=
    (aggrAssertSameContext_validator_eq hsame).symm
  exact ⟨by rw [← hc0]; exact verifyChildDigest_sound ((verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hc0]; simpa [beq_iff_eq] using h0)),
         by rw [← hcB]; exact verifyChildDigest_sound ((verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hcB]; simpa [beq_iff_eq] using h1)),
         hv4, hctx3⟩

private theorem verifyShapeCrossBinding_sound {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hp : verifyShapeCrossBinding 1 ap allowedDigest outClaimDigest w = 1) :
    ChildDigestAccepted 1 ap allowedDigest w.child0
      (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0).digest ∧
    ChildDigestAccepted 1 ap allowedDigest w.child1
      (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1).digest ∧
    (aggrParseCheckEnv w.outputBytes).ctx.validator = 5 := by
  unfold verifyShapeCrossBinding at hp
  generalize hcL : verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0 = cL at hp
  obtain ⟨h0, hp⟩ := ite_nat_eq_one_right hp
  generalize hcR : verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1 = cR at hp
  obtain ⟨h1, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hpL : aggrParseCheckEnv w.child0Preimage = pL at hp
  generalize hpR : aggrParseCheckEnv w.child1Preimage = pR at hp
  generalize hpO : aggrParseCheckEnv w.outputBytes = pO at hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hclsL : aggrContextClass pL.ctx w.extraPreimage0 = clsL at hp
  generalize hclsR : aggrContextClass pR.ctx w.extraPreimage1 = clsR at hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hsame, _⟩ := ite_nat_eq_one_right hp
  have hv5 : pO.ctx.validator = 5 := by
    unfold aggrAssertSameContextBase at hsame
    split at hsame
    · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2.symm
    · exact absurd rfl hsame
  exact ⟨by rw [← hcL]; exact verifyChildDigest_sound ((verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hcL]; simpa [beq_iff_eq] using h0)),
         by rw [← hcR]; exact verifyChildDigest_sound ((verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hcR]; simpa [beq_iff_eq] using h1)),
         hv5⟩

private theorem verifyShapeCatalogJoin_sound {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hp : verifyShapeCatalogJoin 1 ap allowedDigest outClaimDigest w = 1) :
    ChildDigestAccepted 1 ap allowedDigest w.child0
      (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0).digest ∧
    ChildDigestAccepted 1 ap allowedDigest w.child1
      (verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1).digest := by
  unfold verifyShapeCatalogJoin at hp
  generalize hcL : verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0 = cL at hp
  obtain ⟨h0, hp⟩ := ite_nat_eq_one_right hp
  generalize hcR : verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1 = cR at hp
  obtain ⟨h1, _⟩ := ite_nat_eq_one_right hp
  exact ⟨by rw [← hcL]; exact verifyChildDigest_sound ((verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hcL]; simpa [beq_iff_eq] using h0)),
         by rw [← hcR]; exact verifyChildDigest_sound ((verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hcR]; simpa [beq_iff_eq] using h1))⟩

private theorem verifyShapeDynamicLink_sound {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hp : verifyShapeDynamicLink 1 ap allowedDigest outClaimDigest w = 1) :
    PureVerifiedChild w.child0 ∧
    Ix.Cert.Aggr.SecurityEnvelopeOk (toStarkParams (readSystem w.child0.vkBytes).val.params) := by
  unfold verifyShapeDynamicLink at hp
  generalize hext : bytesToAddr w.child0.vkBytes = extVkAddr at hp
  generalize hpSys : readSystem w.child0.vkBytes = pSys at hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨henv, hp⟩ := ite_nat_eq_one_right hp
  generalize hvc : verifyChildBatchWithFloor 1 w.child0 = vc at hp
  obtain ⟨hvc0, _⟩ := ite_nat_eq_one_right hp
  have henv01 : ∀ p, aggrAssertSecurityEnvelope p = 0 ∨ aggrAssertSecurityEnvelope p = 1 := fun p => by
    unfold aggrAssertSecurityEnvelope
    split; · exact Or.inl rfl
    split; · exact Or.inl rfl
    split; · exact Or.inl rfl
    exact checkSecurityFloor_zero_or_one p
  have henv1 : aggrAssertSecurityEnvelope pSys.val.params = 1 := by
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and] at henv
    exact (henv01 _).resolve_left (henv (by decide))
  have hvc1 := (verifyChildBatchWithFloor_ok_01 1 w.child0).resolve_left
    (by rw [hvc]; simpa [beq_iff_eq] using hvc0)
  exact ⟨(verifyChildBatch_sound hvc1).1, (aggrAssertSecurityEnvelope_iff _).mp henv1⟩

/-- **Headline Single-Step Soundness (`verifyAggregateStep_sound`):**
Any input accepted by `AggregatePure.verifyAggregateStep` satisfies the complete 19-shape
mathematical postcondition `AggregateStepAccepted` (including exact 80-byte allowed-blob pin,
`CompressWrapAccepted` on every child proof, Shape 10 range-leaf `ShardAccepted` & `K` sum,
Shape 17 `SecurityEnvelopeOk`, and Shape 18 validator `14`/`15` & `12`/`13` isolation)! -/
theorem verifyAggregateStep_sound
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hok : verifyAggregateStep allowedDigest outClaimDigest w = 1) :
    AggregateStepAccepted allowedDigest outClaimDigest w := by
  unfold verifyAggregateStep verifyAggregateStepWithFloor at hok
  generalize hpa : parseAllowedBlob allowedDigest w.allowedBytes = pa at hok
  obtain ⟨hpa0, hok⟩ := ite_nat_eq_one_right hok
  have hpa1 := (parseAllowedBlob_ok_01 allowedDigest w.allowedBytes).resolve_left
    (by rw [hpa]; simpa [beq_iff_eq] using hpa0)
  have hAllow := parseAllowedBlob_sound hpa1
  rw [← hpa] at hok
  -- Case split on `w.shape` across all 19 shapes `0..18`
  rcases hsh : w.shape with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n'
  · -- Shape 0: wrap IxVM
    simp only [hsh, beq_self_eq_true, ↓reduceIte] at hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact verifyShapeWrap_sound hok⟩
  · -- Shape 1: wrap Aggr
    simp only [hsh, show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact verifyShapeWrap_sound hok⟩
  · -- Shape 2: pairFlat 0 0
    simp only [hsh, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hp := verifyShapePairFlat_sound hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact ⟨hok, hp.1, hp.2⟩⟩
  · -- Shape 3: pairFlat 0 1
    simp only [hsh, show (3 == 0) = false from rfl, show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hp := verifyShapePairFlat_sound hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact ⟨hok, hp.1, hp.2⟩⟩
  · -- Shape 4: pairFlat 1 0
    simp only [hsh, show (4 == 0) = false from rfl, show (4 == 1) = false from rfl, show (4 == 2) = false from rfl, show (4 == 3) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hp := verifyShapePairFlat_sound hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact ⟨hok, hp.1, hp.2⟩⟩
  · -- Shape 5: pairFlat 1 1
    simp only [hsh, show (5 == 0) = false from rfl, show (5 == 1) = false from rfl, show (5 == 2) = false from rfl, show (5 == 3) = false from rfl, show (5 == 4) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hp := verifyShapePairFlat_sound hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact ⟨hok, hp.1, hp.2⟩⟩
  · -- Shape 6: pairStructural 0 0
    simp only [hsh, show (6 == 0) = false from rfl, show (6 == 1) = false from rfl, show (6 == 2) = false from rfl, show (6 == 3) = false from rfl, show (6 == 4) = false from rfl, show (6 == 5) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hp := verifyShapePairStructural_sound hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact ⟨hok, hp.1, hp.2⟩⟩
  · -- Shape 7: pairStructural 0 1
    simp only [hsh, show (7 == 0) = false from rfl, show (7 == 1) = false from rfl, show (7 == 2) = false from rfl, show (7 == 3) = false from rfl, show (7 == 4) = false from rfl, show (7 == 5) = false from rfl, show (7 == 6) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hp := verifyShapePairStructural_sound hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact ⟨hok, hp.1, hp.2⟩⟩
  · -- Shape 8: pairStructural 1 0
    simp only [hsh, show (8 == 0) = false from rfl, show (8 == 1) = false from rfl, show (8 == 2) = false from rfl, show (8 == 3) = false from rfl, show (8 == 4) = false from rfl, show (8 == 5) = false from rfl, show (8 == 6) = false from rfl, show (8 == 7) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hp := verifyShapePairStructural_sound hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact ⟨hok, hp.1, hp.2⟩⟩
  · -- Shape 9: pairStructural 1 1
    simp only [hsh, show (9 == 0) = false from rfl, show (9 == 1) = false from rfl, show (9 == 2) = false from rfl, show (9 == 3) = false from rfl, show (9 == 4) = false from rfl, show (9 == 5) = false from rfl, show (9 == 6) = false from rfl, show (9 == 7) = false from rfl, show (9 == 8) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hp := verifyShapePairStructural_sound hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact ⟨hok, hp.1, hp.2⟩⟩
  · -- Shape 10: rangeLeaf
    simp only [hsh, show (10 == 0) = false from rfl, show (10 == 1) = false from rfl, show (10 == 2) = false from rfl, show (10 == 3) = false from rfl, show (10 == 4) = false from rfl, show (10 == 5) = false from rfl, show (10 == 6) = false from rfl, show (10 == 7) = false from rfl, show (10 == 8) = false from rfl, show (10 == 9) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    obtain ⟨hvkEq, hsys1, hloLeHi, hplen, _, hsum⟩ := verifyShapeRangeLeaf_sound hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact ⟨hok, hvkEq, hsys1, hloLeHi, hplen, hsum⟩⟩
  · -- Shape 11: rangeJoin
    simp only [hsh, show (11 == 0) = false from rfl, show (11 == 1) = false from rfl, show (11 == 2) = false from rfl, show (11 == 3) = false from rfl, show (11 == 4) = false from rfl, show (11 == 5) = false from rfl, show (11 == 6) = false from rfl, show (11 == 7) = false from rfl, show (11 == 8) = false from rfl, show (11 == 9) = false from rfl, show (11 == 10) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    obtain ⟨h0, h1, hsum⟩ := verifyShapeRangeJoin_sound hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact ⟨hok, h0, h1, hsum⟩⟩
  · -- Shape 12: rangeRoot
    simp only [hsh, show (12 == 0) = false from rfl, show (12 == 1) = false from rfl, show (12 == 2) = false from rfl, show (12 == 3) = false from rfl, show (12 == 4) = false from rfl, show (12 == 5) = false from rfl, show (12 == 6) = false from rfl, show (12 == 7) = false from rfl, show (12 == 8) = false from rfl, show (12 == 9) = false from rfl, show (12 == 10) = false from rfl, show (12 == 11) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    obtain ⟨h0, hvkEq, hsys1⟩ := verifyShapeRangeRoot_sound hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact ⟨hok, h0, hvkEq, hsys1⟩⟩
  · -- Shape 13: dischargeBinding 0
    simp only [hsh, show (13 == 0) = false from rfl, show (13 == 1) = false from rfl, show (13 == 2) = false from rfl, show (13 == 3) = false from rfl, show (13 == 4) = false from rfl, show (13 == 5) = false from rfl, show (13 == 6) = false from rfl, show (13 == 7) = false from rfl, show (13 == 8) = false from rfl, show (13 == 9) = false from rfl, show (13 == 10) = false from rfl, show (13 == 11) = false from rfl, show (13 == 12) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    obtain ⟨h0, h1, hv4, hv3⟩ := verifyShapeDischargeBinding_sound hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact ⟨hok, h0, h1, hv4, hv3⟩⟩
  · -- Shape 14: dischargeBinding 1
    simp only [hsh, show (14 == 0) = false from rfl, show (14 == 1) = false from rfl, show (14 == 2) = false from rfl, show (14 == 3) = false from rfl, show (14 == 4) = false from rfl, show (14 == 5) = false from rfl, show (14 == 6) = false from rfl, show (14 == 7) = false from rfl, show (14 == 8) = false from rfl, show (14 == 9) = false from rfl, show (14 == 10) = false from rfl, show (14 == 11) = false from rfl, show (14 == 12) = false from rfl, show (14 == 13) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    obtain ⟨h0, h1, hv4, hv3⟩ := verifyShapeDischargeBinding_sound hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact ⟨hok, h0, h1, hv4, hv3⟩⟩
  · -- Shape 15: crossBinding
    simp only [hsh, show (15 == 0) = false from rfl, show (15 == 1) = false from rfl, show (15 == 2) = false from rfl, show (15 == 3) = false from rfl, show (15 == 4) = false from rfl, show (15 == 5) = false from rfl, show (15 == 6) = false from rfl, show (15 == 7) = false from rfl, show (15 == 8) = false from rfl, show (15 == 9) = false from rfl, show (15 == 10) = false from rfl, show (15 == 11) = false from rfl, show (15 == 12) = false from rfl, show (15 == 13) = false from rfl, show (15 == 14) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    obtain ⟨h0, h1, hv5⟩ := verifyShapeCrossBinding_sound hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact ⟨hok, h0, h1, hv5⟩⟩
  · -- Shape 16: catalogJoin
    simp only [hsh, show (16 == 0) = false from rfl, show (16 == 1) = false from rfl, show (16 == 2) = false from rfl, show (16 == 3) = false from rfl, show (16 == 4) = false from rfl, show (16 == 5) = false from rfl, show (16 == 6) = false from rfl, show (16 == 7) = false from rfl, show (16 == 8) = false from rfl, show (16 == 9) = false from rfl, show (16 == 10) = false from rfl, show (16 == 11) = false from rfl, show (16 == 12) = false from rfl, show (16 == 13) = false from rfl, show (16 == 14) = false from rfl, show (16 == 15) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    obtain ⟨h0, h1⟩ := verifyShapeCatalogJoin_sound hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact ⟨hok, h0, h1⟩⟩
  · -- Shape 17: dynamicLink
    simp only [hsh, show (17 == 0) = false from rfl, show (17 == 1) = false from rfl, show (17 == 2) = false from rfl, show (17 == 3) = false from rfl, show (17 == 4) = false from rfl, show (17 == 5) = false from rfl, show (17 == 6) = false from rfl, show (17 == 7) = false from rfl, show (17 == 8) = false from rfl, show (17 == 9) = false from rfl, show (17 == 10) = false from rfl, show (17 == 11) = false from rfl, show (17 == 12) = false from rfl, show (17 == 13) = false from rfl, show (17 == 14) = false from rfl, show (17 == 15) = false from rfl, show (17 == 16) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    obtain ⟨hvc, henv⟩ := verifyShapeDynamicLink_sound hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact ⟨hok, hvc, henv⟩⟩
  · -- Shape 18: dischargeEval
    simp only [hsh, show (18 == 0) = false from rfl, show (18 == 1) = false from rfl, show (18 == 2) = false from rfl, show (18 == 3) = false from rfl, show (18 == 4) = false from rfl, show (18 == 5) = false from rfl, show (18 == 6) = false from rfl, show (18 == 7) = false from rfl, show (18 == 8) = false from rfl, show (18 == 9) = false from rfl, show (18 == 10) = false from rfl, show (18 == 11) = false from rfl, show (18 == 12) = false from rfl, show (18 == 13) = false from rfl, show (18 == 14) = false from rfl, show (18 == 15) = false from rfl, show (18 == 16) = false from rfl, show (18 == 17) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hm := verifyShapeDischargeEval_mode_isolation hok
    exact ⟨hAllow, by omega, by simp [hsh]; exact ⟨hok, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1⟩⟩
  · -- Shape ≥ 19: rejected!
    simp only [hsh] at hok
    have hne : ∀ k < 19, (n' + 19 == k) = false := fun k hk => beq_false_of_ne (by omega)
    simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
      hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega),
      hne 8 (by omega), hne 9 (by omega), hne 10 (by omega), hne 11 (by omega),
      hne 12 (by omega), hne 13 (by omega), hne 14 (by omega), hne 15 (by omega),
      hne 16 (by omega), hne 17 (by omega), hne 18 (by omega),
      Bool.false_eq_true, ↓reduceIte] at hok
    cases hok

/-- Inductive recursive soundness postcondition for a full `AggrTreeWitness`:
every node passes `AggregateStepAccepted` at the EXACT same pinned `allowedDigest`, and every
recursive child subtree is verified at the EXACT claim digest extracted from its parent! -/
inductive AggregateRootAccepted (allowedDigest : Digest32Words) :
    Digest32Words → AggrTreeWitness → Prop where
  | step0 {outDig s} :
      stepHasRecChild0 s = 0 → stepHasRecChild1 s = 0 →
      AggregateStepAccepted allowedDigest outDig s →
      AggregateRootAccepted allowedDigest outDig (.step0 s)
  | step1Left {outDig s sub} :
      stepHasRecChild0 s = 1 → stepHasRecChild1 s = 0 →
      AggregateStepAccepted allowedDigest outDig s →
      AggregateRootAccepted allowedDigest (extractRecursiveChildDigest s.child0.claimsBytes) sub →
      AggregateRootAccepted allowedDigest outDig (.step1 s sub)
  | step1Right {outDig s sub} :
      stepHasRecChild0 s = 0 → stepHasRecChild1 s = 1 →
      AggregateStepAccepted allowedDigest outDig s →
      AggregateRootAccepted allowedDigest (extractRecursiveChildDigest s.child1.claimsBytes) sub →
      AggregateRootAccepted allowedDigest outDig (.step1 s sub)
  | step2 {outDig s sub0 sub1} :
      stepHasRecChild0 s = 1 → stepHasRecChild1 s = 1 →
      AggregateStepAccepted allowedDigest outDig s →
      AggregateRootAccepted allowedDigest (extractRecursiveChildDigest s.child0.claimsBytes) sub0 →
      AggregateRootAccepted allowedDigest (extractRecursiveChildDigest s.child1.claimsBytes) sub1 →
      AggregateRootAccepted allowedDigest outDig (.step2 s sub0 sub1)

private theorem aggrAssertSameList_ok_01 (a b : DigestBytesList) :
    aggrAssertSameList a b = 0 ∨ aggrAssertSameList a b = 1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [aggrAssertSameList]
  | cons _ _ ih =>
    cases b with
    | nil => exact Or.inl rfl
    | cons _ _ =>
      unfold aggrAssertSameList; dsimp only
      split
      · exact ih _
      · exact Or.inl rfl

private theorem aggrAssertUnionFuel_ok_01 :
    ∀ f l r o, aggrAssertUnionFuel f l r o = 0 ∨ aggrAssertUnionFuel f l r o = 1
  | 0, _, _, _ => Or.inl rfl
  | f + 1, .nil, r, o => aggrAssertSameList_ok_01 r o
  | f + 1, .cons a ar, .nil, o => aggrAssertSameList_ok_01 (.cons a ar) o
  | f + 1, .cons _ _, .cons _ _, .nil => Or.inl rfl
  | f + 1, .cons a ar, .cons b br, .cons o or_ => by
    unfold aggrAssertUnionFuel; dsimp only
    split
    · split
      · exact aggrAssertUnionFuel_ok_01 f ar (.cons b br) or_
      · exact Or.inl rfl
    · split
      · split
        · exact aggrAssertUnionFuel_ok_01 f ar br or_
        · exact Or.inl rfl
      · split
        · exact aggrAssertUnionFuel_ok_01 f (.cons a ar) br or_
        · exact Or.inl rfl

private theorem aggrAssertDifferenceFuel_ok_01 :
    ∀ f l r s o, aggrAssertDifferenceFuel f l r s o = 0 ∨ aggrAssertDifferenceFuel f l r s o = 1
  | 0, _, _, _, _ => Or.inl rfl
  | f + 1, l, r, s, o => by
    unfold aggrAssertDifferenceFuel
    cases aggrNextAssumption l r with
    | done => cases o <;> simp
    | more _ _ _ _ =>
      dsimp only; split
      · exact aggrAssertDifferenceFuel_ok_01 f _ _ _ _
      · cases o with
        | nil => exact Or.inl rfl
        | cons _ _ =>
          dsimp only; split
          · exact aggrAssertDifferenceFuel_ok_01 f _ _ _ _
          · exact Or.inl rfl

private theorem aggrAssertStructuralDifferenceFuel_ok_01 :
    ∀ f l r lr rr o p,
      aggrAssertStructuralDifferenceFuel f l r lr rr o p = 0 ∨
      aggrAssertStructuralDifferenceFuel f l r lr rr o p = 1
  | 0, _, _, _, _, _, _ => Or.inl rfl
  | f + 1, l, r, lr, rr, o, p => by
    unfold aggrAssertStructuralDifferenceFuel
    cases aggrNextAssumption l r with
    | done => cases o <;> simp
    | more _ _ _ _ =>
      dsimp only
      apply ite_zero_or_one
      split
      · exact aggrAssertStructuralDifferenceFuel_ok_01 f _ _ _ _ _ _
      · cases o with
        | nil => exact Or.inl rfl
        | cons _ _ =>
          dsimp only; split
          · exact aggrAssertStructuralDifferenceFuel_ok_01 f _ _ _ _ _ _
          · exact Or.inl rfl

private theorem aggrAssertAxiomsMerge_ok_01 (l r o : OptAddr) (a b c : ByteList) :
    aggrAssertAxiomsMerge l r o a b c = 0 ∨ aggrAssertAxiomsMerge l r o a b c = 1 := by
  unfold aggrAssertAxiomsMerge
  cases l with
  | none => exact optAddrEq_zero_or_one r o
  | some _ =>
    cases r with
    | none => exact optAddrEq_zero_or_one _ o
    | some _ =>
      dsimp only
      split
      · exact optAddrEq_zero_or_one _ o
      · cases o with
        | none => exact Or.inl rfl
        | some _ =>
          dsimp only
          split
          · exact aggrAssertUnionFuel_ok_01 _ _ _ _
          · exact Or.inl rfl

private theorem extEq_ok_01 (a b : ExtGl) : extEq a b = 0 ∨ extEq a b = 1 := by
  have hgl : ∀ x y, glEq x y = 0 ∨ glEq x y = 1 := fun x y => by unfold glEq; split <;> simp
  unfold extEq
  split
  · split
    · exact hgl _ _
    · exact Or.inl rfl
  · exact Or.inl rfl

private theorem aggrVerifyBridgeCert_ok_01 (ef : Nat) (bSpec bBind certConst : DigestBytes)
    (ap : AllowedParams) (ad : Digest32Words) (w : AggrStepWitness) :
    aggrVerifyBridgeCert ef bSpec bBind certConst ap ad w = 0 ∨
    aggrVerifyBridgeCert ef bSpec bBind certConst ap ad w = 1 := by
  unfold aggrVerifyBridgeCert
  extract_lets cCert certClaimAddr rTag pC1 pC2
  clear_value cCert certClaimAddr rTag pC1 pC2
  repeat apply ite_zero_or_one
  apply ite_both_zero_or_one
  · repeat apply ite_zero_or_one
    apply ite_both_zero_or_one (Or.inr rfl) (Or.inl rfl)
  · apply ite_both_zero_or_one
    · repeat apply ite_zero_or_one
      exact digestBytesEq_zero_or_one _ _
    · exact Or.inl rfl

private theorem verifyShapeDynamicLink_ok_01 (ef : Nat) (ap : AllowedParams)
    (ad od : Digest32Words) (w : AggrStepWitness) :
    verifyShapeDynamicLink ef ap ad od w = 0 ∨ verifyShapeDynamicLink ef ap ad od w = 1 := by
  unfold verifyShapeDynamicLink
  extract_lets extVkAddr pSys vc oc pDL expectedClaim
  clear_value extVkAddr pSys vc oc pDL expectedClaim
  repeat apply ite_zero_or_one
  cases pDL.bridge with
  | noBridge => exact Or.inr rfl
  | someBridge _ _ _ _ _ =>
    apply ite_zero_or_one
    exact aggrVerifyBridgeCert_ok_01 _ _ _ _ _ _ _

private theorem verifyShapeDischargeEval_ok_01 (ef : Nat) (ap : AllowedParams)
    (ad od : Digest32Words) (w : AggrStepWitness) :
    verifyShapeDischargeEval ef ap ad od w = 0 ∨ verifyShapeDischargeEval ef ap ad od w = 1 := by
  unfold verifyShapeDischargeEval
  apply ite_zero_or_one
  generalize verifyChildDigestWithFloor ef w.auxKind0 ap ad w.child0 = c0
  apply ite_zero_or_one
  generalize verifyChildDigestWithFloor ef w.auxKind1 ap ad w.child1 = c1
  apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one
  generalize aggrParseEvalAssumed w.child0Preimage = p0
  apply ite_zero_or_one
  generalize aggrParseEvalDischargeOut w.outputBytes p0.tag p0.ctx.validator = pOut
  apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one
  generalize aggrCheckCanonicalTree p0.evalRoot w.leftSubjTreeBytes = tEval0
  generalize aggrCheckOptionalTree pOut.evalOpt w.rightSubjTreeBytes = tEvalOut
  apply ite_zero_or_one
  generalize aggrExtractRemovedLeaf tEval0.val tEvalOut.val = rem
  apply ite_zero_or_one; apply ite_zero_or_one
  generalize aggrParseEvalAssumption w.extraPreimage0 = pLeaf
  apply ite_zero_or_one
  generalize readU8 w.child1Preimage = rC1Tag
  apply ite_zero_or_one
  apply ite_both_zero_or_one
  · generalize aggrParseCheck w.child1Preimage = pC1
    repeat apply ite_zero_or_one
    exact aggrAssertAxiomsMerge_ok_01 _ _ _ _ _ _
  · apply ite_both_zero_or_one
    · apply ite_zero_or_one
      generalize aggrParseDynamicLink w.child1Preimage = pDL
      apply ite_zero_or_one
      cases pLeaf.circuit with
      | noCircuitRef => exact Or.inl rfl
      | someCircuitRef _ _ =>
        cases pDL.bridge with
        | noBridge => exact Or.inl rfl
        | someBridge dlSpec dlBind tgtConst codec certConst =>
          dsimp (config := { zeta := false }) only
          apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one
          apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one
          generalize aggrLinkedEntryAddr pDL.vkDigest pDL.entryIdx codec tgtConst certConst
            pLeaf.typ dlSpec dlBind = entryAddr
          apply ite_zero_or_one
          exact aggrAssertAxiomsMerge_ok_01 _ _ _ _ _ _
    · exact Or.inl rfl

private theorem verifyShapeWrap_ok_01 (ef k : Nat) (ap : AllowedParams)
    (ad od : Digest32Words) (w : AggrStepWitness) :
    verifyShapeWrap ef k ap ad od w = 0 ∨ verifyShapeWrap ef k ap ad od w = 1 := by
  unfold verifyShapeWrap
  generalize verifyChildDigestWithFloor ef k ap ad w.child0 = c
  apply ite_zero_or_one
  exact digest32WordsEq_zero_or_one _ _

private theorem verifyShapePairFlat_ok_01 (ef lk rk : Nat) (ap : AllowedParams)
    (ad od : Digest32Words) (w : AggrStepWitness) :
    verifyShapePairFlat ef lk rk ap ad od w = 0 ∨ verifyShapePairFlat ef lk rk ap ad od w = 1 := by
  unfold verifyShapePairFlat
  generalize verifyChildDigestWithFloor ef lk ap ad w.child0 = cL
  apply ite_zero_or_one
  generalize verifyChildDigestWithFloor ef rk ap ad w.child1 = cR
  apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one
  generalize aggrParseCheckEnv w.child0Preimage = pL
  generalize aggrParseCheckEnv w.child1Preimage = pR
  generalize aggrParseCheckEnv w.outputBytes = pO
  apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one
  generalize aggrCheckCanonicalTree pL.root w.leftSubjTreeBytes = tLS
  generalize aggrCheckCanonicalTree pR.root w.rightSubjTreeBytes = tRS
  generalize aggrCheckOptionalTree pL.assumptions w.leftAsmTreeBytes = tLA
  generalize aggrCheckOptionalTree pR.assumptions w.rightAsmTreeBytes = tRA
  generalize aggrCheckCanonicalTree pO.root w.outSubjTreeBytes = tOS
  generalize aggrCheckOptionalTree pO.assumptions w.outAsmTreeBytes = tOA
  repeat apply ite_zero_or_one
  exact aggrAssertDifferenceFuel_ok_01 _ _ _ _ _

private theorem verifyShapePairStructural_ok_01 (ef lk rk : Nat) (ap : AllowedParams)
    (ad od : Digest32Words) (w : AggrStepWitness) :
    verifyShapePairStructural ef lk rk ap ad od w = 0 ∨ verifyShapePairStructural ef lk rk ap ad od w = 1 := by
  unfold verifyShapePairStructural
  generalize verifyChildDigestWithFloor ef lk ap ad w.child0 = cL
  apply ite_zero_or_one
  generalize verifyChildDigestWithFloor ef rk ap ad w.child1 = cR
  apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one
  generalize aggrParseCheckEnv w.child0Preimage = pL
  generalize aggrParseCheckEnv w.child1Preimage = pR
  generalize aggrParseCheckEnv w.outputBytes = pO
  apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one
  apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one
  generalize aggrCheckOptionalTree pL.assumptions w.leftAsmTreeBytes = tLA
  generalize aggrCheckOptionalTree pR.assumptions w.rightAsmTreeBytes = tRA
  generalize aggrCheckOptionalTree pO.assumptions w.outAsmTreeBytes = tOA
  apply ite_zero_or_one
  exact aggrAssertStructuralDifferenceFuel_ok_01 _ _ _ _ _ _ _

private theorem verifyShapeRangeLeaf_ok_01 (ef : Nat) (ap : AllowedParams)
    (od : Digest32Words) (w : AggrStepWitness) :
    verifyShapeRangeLeaf ef ap od w = 0 ∨ verifyShapeRangeLeaf ef ap od w = 1 := by
  unfold verifyShapeRangeLeaf
  apply ite_zero_or_one
  generalize readSystem w.rangeVkBytes = pSys
  apply ite_zero_or_one; apply ite_zero_or_one
  generalize aggrParseRange w.outputBytes = pRng
  apply ite_zero_or_one
  generalize aggrCheckPreamble pRng.batchDigest pSys.val.params.pinning w.rangePreambleBytes = pPre
  apply ite_zero_or_one
  generalize batchChallenges pSys.val pPre.headers pPre.messages pPre.pinned = bfs
  apply ite_zero_or_one; apply ite_zero_or_one
  generalize glValBytes pRng.lo = lo
  generalize glValBytes pRng.hi = hi
  generalize readCount w.rangeShardProofsBytes = rCnt
  apply ite_zero_or_one
  generalize readShardProofVecN rCnt.rest (hi - lo) = rPrfs
  apply ite_zero_or_one
  cases rPrfs.rest with
  | cons _ _ => exact Or.inl rfl
  | nil =>
    generalize aggrVerifyRangeWithFloor ef pSys.val
      (shardHeaderListDrop lo pPre.headers) rPrfs.val (openedRoundDrop lo pPre.pinned) lo (hi - lo)
        bfs.input bfs.lch bfs.fch bfs.z0 extZero = vr
    dsimp only
    apply ite_zero_or_one
    exact extEq_ok_01 _ _

private theorem verifyShapeRangeJoin_ok_01 (ef : Nat) (ap : AllowedParams)
    (ad od : Digest32Words) (w : AggrStepWitness) :
    verifyShapeRangeJoin ef ap ad od w = 0 ∨ verifyShapeRangeJoin ef ap ad od w = 1 := by
  unfold verifyShapeRangeJoin
  generalize verifyChildDigestWithFloor ef 1 ap ad w.child0 = cL
  apply ite_zero_or_one
  generalize verifyChildDigestWithFloor ef 1 ap ad w.child1 = cR
  apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one
  generalize aggrParseRange w.child0Preimage = pL
  generalize aggrParseRange w.child1Preimage = pR
  generalize aggrParseRange w.outputBytes = pO
  repeat apply ite_zero_or_one
  exact extEq_ok_01 _ _

private theorem verifyShapeRangeRoot_ok_01 (ef : Nat) (ap : AllowedParams)
    (ad od : Digest32Words) (w : AggrStepWitness) :
    verifyShapeRangeRoot ef ap ad od w = 0 ∨ verifyShapeRangeRoot ef ap ad od w = 1 := by
  unfold verifyShapeRangeRoot
  generalize verifyChildDigestWithFloor ef 1 ap ad w.child0 = c0
  apply ite_zero_or_one; apply ite_zero_or_one
  generalize aggrParseRange w.child0Preimage = pRng
  apply ite_zero_or_one; apply ite_zero_or_one
  generalize readSystem w.rangeVkBytes = pSys
  apply ite_zero_or_one
  generalize aggrCheckPreamble pRng.batchDigest pSys.val.params.pinning w.rangePreambleBytes = pPre
  apply ite_zero_or_one
  generalize shardHeaderListLen pPre.headers = k
  apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one
  generalize systemRomWidths pSys.val.circuits = romWidths
  generalize assertClosureWidthsLoop pPre.messages romWidths 0 = cw
  apply ite_zero_or_one
  generalize batchChallenges pSys.val pPre.headers pPre.messages pPre.pinned = bfs
  apply ite_zero_or_one
  generalize messagesAcc pRng.residual pPre.messages bfs.lch bfs.fch = total
  apply ite_zero_or_one
  generalize aggrOnlyClaim (batchClaims pPre.headers) = oc
  repeat apply ite_zero_or_one
  exact digest32WordsEq_zero_or_one _ _

private theorem verifyShapeDischargeBinding_ok_01 (ef k : Nat) (ap : AllowedParams)
    (ad od : Digest32Words) (w : AggrStepWitness) :
    verifyShapeDischargeBinding ef k ap ad od w = 0 ∨ verifyShapeDischargeBinding ef k ap ad od w = 1 := by
  unfold verifyShapeDischargeBinding
  generalize verifyChildDigestWithFloor ef k ap ad w.child0 = c0
  apply ite_zero_or_one
  generalize verifyChildDigestWithFloor ef 0 ap ad w.child1 = cB
  apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one
  generalize aggrParseCheckEnv w.child0Preimage = pC
  apply ite_zero_or_one
  generalize aggrParseBinding w.child1Preimage = pB
  apply ite_zero_or_one; apply ite_zero_or_one
  generalize aggrParseCheckEnv w.outputBytes = pO
  repeat apply ite_zero_or_one
  exact optAddrEq_zero_or_one _ _

private theorem verifyShapeCrossBinding_ok_01 (ef : Nat) (ap : AllowedParams)
    (ad od : Digest32Words) (w : AggrStepWitness) :
    verifyShapeCrossBinding ef ap ad od w = 0 ∨ verifyShapeCrossBinding ef ap ad od w = 1 := by
  unfold verifyShapeCrossBinding
  generalize verifyChildDigestWithFloor ef 1 ap ad w.child0 = cL
  apply ite_zero_or_one
  generalize verifyChildDigestWithFloor ef 1 ap ad w.child1 = cR
  apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one
  generalize aggrParseCheckEnv w.child0Preimage = pL
  generalize aggrParseCheckEnv w.child1Preimage = pR
  generalize aggrParseCheckEnv w.outputBytes = pO
  apply ite_zero_or_one
  generalize aggrContextClass pL.ctx w.extraPreimage0 = clsL
  generalize aggrContextClass pR.ctx w.extraPreimage1 = clsR
  apply ite_zero_or_one; apply ite_zero_or_one
  apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one; apply ite_zero_or_one
  generalize aggrCheckOptionalTree pL.assumptions w.leftAsmTreeBytes = tLA
  generalize aggrCheckOptionalTree pR.assumptions w.rightAsmTreeBytes = tRA
  generalize aggrCheckOptionalTree pO.assumptions w.outAsmTreeBytes = tOA
  apply ite_zero_or_one
  exact aggrAssertStructuralDifferenceFuel_ok_01 _ _ _ _ _ _ _

private theorem verifyShapeCatalogJoin_ok_01 (ef : Nat) (ap : AllowedParams)
    (ad od : Digest32Words) (w : AggrStepWitness) :
    verifyShapeCatalogJoin ef ap ad od w = 0 ∨ verifyShapeCatalogJoin ef ap ad od w = 1 := by
  unfold verifyShapeCatalogJoin
  generalize verifyChildDigestWithFloor ef 1 ap ad w.child0 = cL
  apply ite_zero_or_one
  generalize verifyChildDigestWithFloor ef 1 ap ad w.child1 = cR
  apply ite_zero_or_one
  generalize aggrCatalogPart cL.digest w.child0Preimage w.leftSubjTreeBytes = left
  generalize aggrCatalogPart cR.digest w.child1Preimage w.rightSubjTreeBytes = right
  apply ite_zero_or_one; apply ite_zero_or_one
  generalize aggrParseCatalog w.outputBytes = pOut
  apply ite_zero_or_one
  generalize aggrCheckCanonicalTree pOut.members w.outSubjTreeBytes = outTree
  apply ite_zero_or_one
  exact aggrAssertUnionFuel_ok_01 _ _ _ _

private theorem verifyAggregateStepWithFloor_ok_01 (ef : Nat) (ad od : Digest32Words) (w : AggrStepWitness) :
    verifyAggregateStepWithFloor ef ad od w = 0 ∨ verifyAggregateStepWithFloor ef ad od w = 1 := by
  unfold verifyAggregateStepWithFloor
  generalize parseAllowedBlob ad w.allowedBytes = pA
  apply ite_zero_or_one
  apply ite_both_zero_or_one (verifyShapeWrap_ok_01 _ _ _ _ _ _)
  apply ite_both_zero_or_one (verifyShapeWrap_ok_01 _ _ _ _ _ _)
  apply ite_both_zero_or_one (verifyShapePairFlat_ok_01 _ _ _ _ _ _ _)
  apply ite_both_zero_or_one (verifyShapePairFlat_ok_01 _ _ _ _ _ _ _)
  apply ite_both_zero_or_one (verifyShapePairFlat_ok_01 _ _ _ _ _ _ _)
  apply ite_both_zero_or_one (verifyShapePairFlat_ok_01 _ _ _ _ _ _ _)
  apply ite_both_zero_or_one (verifyShapePairStructural_ok_01 _ _ _ _ _ _ _)
  apply ite_both_zero_or_one (verifyShapePairStructural_ok_01 _ _ _ _ _ _ _)
  apply ite_both_zero_or_one (verifyShapePairStructural_ok_01 _ _ _ _ _ _ _)
  apply ite_both_zero_or_one (verifyShapePairStructural_ok_01 _ _ _ _ _ _ _)
  apply ite_both_zero_or_one (verifyShapeRangeLeaf_ok_01 _ _ _ _)
  apply ite_both_zero_or_one (verifyShapeRangeJoin_ok_01 _ _ _ _ _)
  apply ite_both_zero_or_one (verifyShapeRangeRoot_ok_01 _ _ _ _ _)
  apply ite_both_zero_or_one (verifyShapeDischargeBinding_ok_01 _ _ _ _ _ _)
  apply ite_both_zero_or_one (verifyShapeDischargeBinding_ok_01 _ _ _ _ _ _)
  apply ite_both_zero_or_one (verifyShapeCrossBinding_ok_01 _ _ _ _ _)
  apply ite_both_zero_or_one (verifyShapeCatalogJoin_ok_01 _ _ _ _ _)
  apply ite_both_zero_or_one (verifyShapeDynamicLink_ok_01 _ _ _ _ _)
  apply ite_both_zero_or_one (verifyShapeDischargeEval_ok_01 _ _ _ _ _)
  exact Or.inl rfl

private theorem verifyAggregateRootWithFloor_ok_01 (ef : Nat) (ad : Digest32Words) :
    ∀ (od : Digest32Words) (t : AggrTreeWitness),
      verifyAggregateRootWithFloor ef ad od t = 0 ∨ verifyAggregateRootWithFloor ef ad od t = 1
  | od, .step0 s => by
    unfold verifyAggregateRootWithFloor
    apply ite_zero_or_one
    exact verifyAggregateStepWithFloor_ok_01 ef ad od s
  | od, .step1 s sub => by
    unfold verifyAggregateRootWithFloor; dsimp only
    split
    · apply ite_zero_or_one
      exact verifyAggregateRootWithFloor_ok_01 ef ad _ sub
    · split
      · apply ite_zero_or_one
        exact verifyAggregateRootWithFloor_ok_01 ef ad _ sub
      · exact Or.inl rfl
  | od, .step2 s sub0 sub1 => by
    unfold verifyAggregateRootWithFloor; dsimp only
    repeat apply ite_zero_or_one
    exact verifyAggregateRootWithFloor_ok_01 ef ad _ sub1

/-- **Headline Recursive Tree Soundness (`verifyAggregateRoot_sound`):**
`AggregatePure.verifyAggregateRoot allowedDigest outClaimDigest t = 1` establishes
`AggregateRootAccepted allowedDigest outClaimDigest t` inductively across EVERY node in `t`,
preserving exact `allowedDigest` pinning and recursive child claim digest matching! -/
theorem verifyAggregateRoot_sound (allowedDigest : Digest32Words) :
    ∀ {outClaimDigest : Digest32Words} {t : AggrTreeWitness},
      verifyAggregateRoot allowedDigest outClaimDigest t = 1 →
      AggregateRootAccepted allowedDigest outClaimDigest t
  | outDig, .step0 s, hok => by
    unfold verifyAggregateRoot verifyAggregateRootWithFloor at hok
    obtain ⟨hrec, hstep⟩ := ite_nat_eq_one_right hok
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hrec
    exact .step0 hrec.1 hrec.2 (verifyAggregateStep_sound hstep)
  | outDig, .step1 s sub, hok => by
    unfold verifyAggregateRoot verifyAggregateRootWithFloor at hok
    by_cases h10 : stepHasRecChild0 s = 1 ∧ stepHasRecChild1 s = 0
    · have hb : (stepHasRecChild0 s == 1 && stepHasRecChild1 s == 0) = true := by
        simp [h10.1, h10.2]
      simp only [hb, ↓reduceIte] at hok
      obtain ⟨hs0, hsub⟩ := ite_nat_eq_one_right hok
      have hs1 : verifyAggregateStep allowedDigest outDig s = 1 :=
        (verifyAggregateStepWithFloor_ok_01 1 allowedDigest outDig s).resolve_left (by simpa [beq_iff_eq] using hs0)
      exact .step1Left h10.1 h10.2 (verifyAggregateStep_sound hs1)
        (verifyAggregateRoot_sound allowedDigest hsub)
    · have hbf : (stepHasRecChild0 s == 1 && stepHasRecChild1 s == 0) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; tauto
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h01 : stepHasRecChild0 s = 0 ∧ stepHasRecChild1 s = 1
      · have hb : (stepHasRecChild0 s == 0 && stepHasRecChild1 s == 1) = true := by
          simp [h01.1, h01.2]
        simp only [hb, ↓reduceIte] at hok
        obtain ⟨hs0, hsub⟩ := ite_nat_eq_one_right hok
        have hs1 : verifyAggregateStep allowedDigest outDig s = 1 :=
          (verifyAggregateStepWithFloor_ok_01 1 allowedDigest outDig s).resolve_left (by simpa [beq_iff_eq] using hs0)
        exact .step1Right h01.1 h01.2 (verifyAggregateStep_sound hs1)
          (verifyAggregateRoot_sound allowedDigest hsub)
      · have hbf2 : (stepHasRecChild0 s == 0 && stepHasRecChild1 s == 1) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; tauto
        simp only [hbf2, Bool.false_eq_true, ↓reduceIte] at hok; cases hok
  | outDig, .step2 s sub0 sub1, hok => by
    unfold verifyAggregateRoot verifyAggregateRootWithFloor at hok
    obtain ⟨hrec, hok⟩ := ite_nat_eq_one_right hok
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hrec
    obtain ⟨hs0, hok⟩ := ite_nat_eq_one_right hok
    obtain ⟨hsub0_0, hsub1⟩ := ite_nat_eq_one_right hok
    have hs1 : verifyAggregateStep allowedDigest outDig s = 1 :=
      (verifyAggregateStepWithFloor_ok_01 1 allowedDigest outDig s).resolve_left (by simpa [beq_iff_eq] using hs0)
    have hsub0_1 : verifyAggregateRoot allowedDigest (extractRecursiveChildDigest s.child0.claimsBytes) sub0 = 1 :=
      (verifyAggregateRootWithFloor_ok_01 1 allowedDigest _ sub0).resolve_left (by simpa [beq_iff_eq] using hsub0_0)
    exact .step2 hrec.1 hrec.2 (verifyAggregateStep_sound hs1)
      (verifyAggregateRoot_sound allowedDigest hsub0_1)
      (verifyAggregateRoot_sound allowedDigest hsub1)

/-! ### `PureAcceptedAggrTree` (Backed Directly by `CompressWrapAccepted`) & Functorial Lift to `Ix.Cert.Aggr.AcceptedAggrTree` -/

/-- Pure-Lean inductive 19-shape accepted aggregation tree carrying genuine
`PureVerifiedChild` (`CompressWrapSpec.CompressWrapAccepted`) at every child proof and
exact `hi - lo` `CompressWrapSpec.ShardAccepted` witnesses at every Shape `10` range leaf,
with ZERO `RecursionExecutionRefines` assumptions! -/
inductive PureAcceptedAggrTree
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop) :
    _root_.Aggr.AggrNodeStmt _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry → Type where
  | leaf {mode S A Ax EvalA} {w : ChildProofWitness} :
      PureVerifiedChild w →
      _root_.Aggr.LeafValid19 sem mode S A Ax EvalA →
      PureAcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax EvalA (fun _ => False))
  | bindingLeaf {b : _root_.Address} {w : ChildProofWitness} :
      PureVerifiedChild w →
      sem.BindingValid b →
      PureAcceptedAggrTree sem batchClaim (.bindingStmt b)
  | evalDischargerLeaf {b : _root_.Address} {Ax : _root_.Address → Prop}
      {e : Ix.DynamicLink.EvalAssumption} {w : ChildProofWitness} :
      PureVerifiedChild w →
      sem.EvalValid b Ax e →
      PureAcceptedAggrTree sem batchClaim (.evalDischargerStmt b Ax e)
  | wrap {stmt} {w : ChildProofWitness} :
      (isAggrChild : Bool) →
      PureVerifiedChild w →
      PureAcceptedAggrTree sem batchClaim stmt →
      PureAcceptedAggrTree sem batchClaim stmt
  | pairFlat {mode SL AL AxL SR AR AxR Sout Aout AxOut} {wL wR : ChildProofWitness} :
      (leftIsAggr rightIsAggr : Bool) →
      mode.isLinked = false →
      PureVerifiedChild wL → PureVerifiedChild wR →
      PureAcceptedAggrTree sem batchClaim (.checkEnv mode SL AL AxL (fun _ => False) (fun _ => False)) →
      PureAcceptedAggrTree sem batchClaim (.checkEnv mode SR AR AxR (fun _ => False) (fun _ => False)) →
      _root_.Aggr.JoinRel SL AL SR AR Sout Aout →
      _root_.Aggr.AxiomMergeRel AxL AxR AxOut →
      PureAcceptedAggrTree sem batchClaim (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False))
  | pairStructural {mode SL AL AxL SR AR AxR Sout Aout AxOut} {wL wR : ChildProofWitness} :
      (leftIsAggr rightIsAggr : Bool) →
      mode.isLinked = false →
      PureVerifiedChild wL → PureVerifiedChild wR →
      PureAcceptedAggrTree sem batchClaim (.checkEnv mode SL AL AxL (fun _ => False) (fun _ => False)) →
      PureAcceptedAggrTree sem batchClaim (.checkEnv mode SR AR AxR (fun _ => False) (fun _ => False)) →
      _root_.Aggr.StructuralJoinRel SL AL SR AR Sout Aout →
      _root_.Aggr.AxiomMergeRel AxL AxR AxOut →
      PureAcceptedAggrTree sem batchClaim (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False))
  | rangeLeaf {batchId lo hi : Nat} {sys : SysKey} {headers : ShardHeaderList}
      {proofs : ShardProofList} {pinned : OpenedRound} {input : ByteList} {lch fch z0 : ExtGl} :
      lo ≤ hi →
      shardProofListLen proofs = hi - lo →
      ShardsAllAccepted sys (shardHeaderListTake (hi - lo) headers) proofs pinned lo input lch fch z0 →
      PureAcceptedAggrTree sem batchClaim
        (.rangeStmt batchId lo hi
          (_root_.Aggr.rangeSum sem.residualMonoid (sem.shardResidual batchId) lo hi))
  | rangeJoin {batchId lo mid hi : Nat} {rL rR : Ix.Cert.MultiStark.K} {wL wR : ChildProofWitness} :
      PureVerifiedChild wL → PureVerifiedChild wR →
      PureAcceptedAggrTree sem batchClaim (.rangeStmt batchId lo mid rL) →
      PureAcceptedAggrTree sem batchClaim (.rangeStmt batchId mid hi rR) →
      PureAcceptedAggrTree sem batchClaim
        (.rangeStmt batchId lo hi (sem.residualMonoid.add rL rR))
  | rangeRoot {batchId : Nat} {r : Ix.Cert.MultiStark.K} {mode S A Ax EvalA} {w : ChildProofWitness} :
      mode.isLinked = false →
      PureVerifiedChild w →
      PureAcceptedAggrTree sem batchClaim (.rangeStmt batchId 0 (sem.shardCount batchId) r) →
      sem.residualMonoid.add (sem.messagesAcc batchId) r = sem.residualMonoid.zero →
      batchClaim batchId mode S A Ax EvalA →
      PureAcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax EvalA (fun _ => False))
  | dischargeBinding {b S A Ax} {wC wB : ChildProofWitness} :
      (isAggrChild : Bool) →
      PureVerifiedChild wC → PureVerifiedChild wB →
      PureAcceptedAggrTree sem batchClaim (.checkEnv (.assumedBinding b) S A Ax (fun _ => False) (fun _ => False)) →
      PureAcceptedAggrTree sem batchClaim (.bindingStmt b) →
      PureAcceptedAggrTree sem batchClaim (.checkEnv (.validated b) S A Ax (fun _ => False) (fun _ => False))
  | crossBinding {modeL modeR : _root_.Aggr.ValidatorMode _root_.Address} {k : _root_.Address}
      {SL AL AxL SR AR AxR Sout Aout AxOut} {wL wR : ChildProofWitness} :
      PureVerifiedChild wL → PureVerifiedChild wR →
      PureAcceptedAggrTree sem batchClaim (.checkEnv modeL SL AL AxL (fun _ => False) (fun _ => False)) →
      PureAcceptedAggrTree sem batchClaim (.checkEnv modeR SR AR AxR (fun _ => False) (fun _ => False)) →
      modeL.isBindingDischarged = true →
      modeR.isBindingDischarged = true →
      (modeL = .literalClass k ∨ sem.LiteralClassOf modeL.bindingOf k) →
      (modeR = .literalClass k ∨ sem.LiteralClassOf modeR.bindingOf k) →
      _root_.Aggr.StructuralJoinRel SL AL SR AR Sout Aout →
      _root_.Aggr.AxiomMergeRel AxL AxR AxOut →
      PureAcceptedAggrTree sem batchClaim (.checkEnv (.literalClass k) Sout Aout AxOut (fun _ => False) (fun _ => False))
  | catalogJoin {membersL membersR membersOut :
        (_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) → Prop}
      {stmtL stmtR} {wL wR : ChildProofWitness} :
      PureVerifiedChild wL → PureVerifiedChild wR →
      PureAcceptedAggrTree sem batchClaim stmtL →
      PureAcceptedAggrTree sem batchClaim stmtR →
      ((∃ mode S Ax, stmtL = .checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False) ∧
          mode.isBindingDischarged = true ∧
          ∀ m, membersL m ↔ m = (mode.bindingOf, S, Ax)) ∨
        stmtL = .catalogStmt membersL) →
      ((∃ mode S Ax, stmtR = .checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False) ∧
          mode.isBindingDischarged = true ∧
          ∀ m, membersR m ↔ m = (mode.bindingOf, S, Ax)) ∨
        stmtR = .catalogStmt membersR) →
      (∀ m, membersOut m ↔ membersL m ∨ membersR m) →
      PureAcceptedAggrTree sem batchClaim (.catalogStmt membersOut)
  | dynamicLink {stmt : Ix.DynamicLink.DynamicLinkStatement} {wExt : ChildProofWitness} :
      PureVerifiedChild wExt →
      Ix.Cert.Aggr.SecurityEnvelopeOk (toStarkParams (readSystem wExt.vkBytes).val.params) →
      digestBytesToAddress (bytesToAddr wExt.vkBytes) = stmt.circuit.vkDigest →
      (bridgeCert? : Option { wB : ChildProofWitness // PureVerifiedChild wB }) →
      (stmt.bridge?.isSome → bridgeCert?.isSome) →
      sem.DynamicLinkValid stmt →
      PureAcceptedAggrTree sem batchClaim (.dynamicLinkStmt stmt)
  | dischargeEvalStep {mode : _root_.Aggr.ValidatorMode _root_.Address}
      {S A Ax₀ Ax₁ AxOut EvalBefore EvalAfter Linked e₀} {wC wD : ChildProofWitness} :
      PureVerifiedChild wC → PureVerifiedChild wD →
      mode.canDischargeEval = true →
      PureAcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax₀ EvalBefore Linked) →
      PureAcceptedAggrTree sem batchClaim (.evalDischargerStmt mode.bindingOf Ax₁ e₀) →
      _root_.Aggr.EvalRemoveRel EvalBefore EvalAfter e₀ →
      _root_.Aggr.AxiomMergeRel Ax₀ Ax₁ AxOut →
      PureAcceptedAggrTree sem batchClaim (.checkEnv mode S A AxOut EvalAfter Linked)
  | dischargeEvalAll {mode outMode : _root_.Aggr.ValidatorMode _root_.Address}
      {S A Ax₀ Ax₁ AxOut EvalBefore e₀} {wC wD : ChildProofWitness} :
      PureVerifiedChild wC → PureVerifiedChild wD →
      mode.dischargeAllEvals = some outMode →
      PureAcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax₀ EvalBefore (fun _ => False)) →
      PureAcceptedAggrTree sem batchClaim (.evalDischargerStmt mode.bindingOf Ax₁ e₀) →
      _root_.Aggr.EvalRemoveRel EvalBefore (fun _ => False) e₀ →
      _root_.Aggr.AxiomMergeRel Ax₀ Ax₁ AxOut →
      PureAcceptedAggrTree sem batchClaim (.checkEnv outMode S A AxOut (fun _ => False) (fun _ => False))
  | dischargeEvalLinkedFinal {mode : _root_.Aggr.ValidatorMode _root_.Address}
      {S A Ax₀ Ax₁ AxOut EvalBefore Linked e₀} {wC wD : ChildProofWitness} :
      PureVerifiedChild wC → PureVerifiedChild wD →
      mode.isLinked = true →
      PureAcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax₀ EvalBefore Linked) →
      PureAcceptedAggrTree sem batchClaim (.evalDischargerStmt mode.bindingOf Ax₁ e₀) →
      _root_.Aggr.EvalRemoveRel EvalBefore (fun _ => False) e₀ →
      _root_.Aggr.AxiomMergeRel Ax₀ Ax₁ AxOut →
      PureAcceptedAggrTree sem batchClaim (.checkEnv mode S A AxOut (fun _ => False) Linked)
  | dischargeEvalViaDynamicLink {mode outMode : _root_.Aggr.ValidatorMode _root_.Address}
      {S A Ax EvalBefore EvalAfter LinkedBefore LinkedAfter stmt e₀ entry} {wC wDL : ChildProofWitness} :
      PureVerifiedChild wC → PureVerifiedChild wDL →
      mode.toLinkedMode = some outMode →
      PureAcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax EvalBefore LinkedBefore) →
      PureAcceptedAggrTree sem batchClaim (.dynamicLinkStmt stmt) →
      _root_.Aggr.EvalRemoveRel EvalBefore EvalAfter e₀ →
      sem.LinkedRecords stmt mode.bindingOf e₀ entry →
      _root_.Aggr.LinkedMergeRel LinkedBefore entry LinkedAfter →
      PureAcceptedAggrTree sem batchClaim (.checkEnv outMode S A Ax EvalAfter LinkedAfter)

/-- Count of Shape 18 Mode 3a external dynamic-link discharge steps in a `PureAcceptedAggrTree`. -/
def PureAcceptedAggrTree.dynamicLinkDischarges
    {sem batchClaim stmt} : PureAcceptedAggrTree sem batchClaim stmt → Nat
  | .leaf _ _ | .bindingLeaf _ _ | .evalDischargerLeaf _ _ | .rangeLeaf _ _ _ | .dynamicLink _ _ _ _ _ _ => 0
  | .wrap _ _ t | .rangeRoot _ _ t _ _ => t.dynamicLinkDischarges
  | .pairFlat _ _ _ _ _ tL tR _ _ | .pairStructural _ _ _ _ _ tL tR _ _
  | .rangeJoin _ _ tL tR | .dischargeBinding _ _ _ tL tR
  | .crossBinding _ _ tL tR _ _ _ _ _ _ | .catalogJoin _ _ tL tR _ _ _
  | .dischargeEvalStep _ _ _ tL tR _ _ | .dischargeEvalAll _ _ _ tL tR _ _
  | .dischargeEvalLinkedFinal _ _ _ tL tR _ _ =>
      tL.dynamicLinkDischarges + tR.dynamicLinkDischarges
  | .dischargeEvalViaDynamicLink _ _ _ tC tDL _ _ _ =>
      1 + tC.dynamicLinkDischarges + tDL.dynamicLinkDischarges

/-- **Unconditional Refinement (`PureAcceptedAggrTree.toDerivation19`):**
Every `PureAcceptedAggrTree` refines unconditionally into `Aggr.AggrDerivation19` (and hence
satisfies `Aggr.AggrNodeHolds`) with ZERO extra hypotheses! -/
theorem PureAcceptedAggrTree.toDerivation19
    {sem batchClaim stmt} (t : PureAcceptedAggrTree sem batchClaim stmt) :
    _root_.Aggr.AggrDerivation19 sem batchClaim stmt := by
  induction t with
  | leaf _ hL => exact .leaf hL
  | bindingLeaf _ hB => exact .bindingLeaf hB
  | evalDischargerLeaf _ hE => exact .evalDischargerLeaf hE
  | wrap _ _ _ ih => exact .wrap ih
  | pairFlat _ _ hUnl _ _ _ _ hJ hA ihL ihR => exact .pairFlat hUnl ihL ihR hJ hA
  | pairStructural _ _ hUnl _ _ _ _ hJ hA ihL ihR => exact .pairStructural hUnl ihL ihR hJ hA
  | rangeLeaf hle _ _ => exact .rangeLeaf hle
  | rangeJoin _ _ _ _ ihL ihR => exact .rangeJoin ihL ihR
  | rangeRoot hUnl _ _ hZ hC ih => exact .rangeRoot hUnl ih hZ hC
  | dischargeBinding _ _ _ _ _ ihC ihB => exact .dischargeBinding ihC ihB
  | crossBinding _ _ _ _ hDL hDR hCL hCR hJ hA ihL ihR =>
      exact .crossBinding ihL ihR hDL hDR hCL hCR hJ hA
  | catalogJoin _ _ _ _ hSL hSR hU ihL ihR => exact .catalogJoin ihL ihR hSL hSR hU
  | dynamicLink _ _ _ _ _ hDL => exact .dynamicLink hDL
  | dischargeEvalStep _ _ hM _ _ hR hA ihC ihD => exact .dischargeEvalStep hM ihC ihD hR hA
  | dischargeEvalAll _ _ hM _ _ hR hA ihC ihD => exact .dischargeEvalAll hM ihC ihD hR hA
  | dischargeEvalLinkedFinal _ _ hLnk _ _ hR hA ihC ihD =>
      exact .dischargeEvalLinkedFinal hLnk ihC ihD hR hA
  | dischargeEvalViaDynamicLink _ _ hToLnk _ _ hR hRec hMerge ihC ihDL =>
      exact .dischargeEvalViaDynamicLink hToLnk ihC ihDL hR hRec hMerge

private def pureStmtIsUnlinked :
    _root_.Aggr.AggrNodeStmt _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry → Prop
  | .checkEnv mode _ _ _ _ _ => mode.isLinked = false
  | _ => True

private theorem pureAcceptedAggrTree_unlinked_zero_aux {sem batchClaim stmt}
    (t : PureAcceptedAggrTree sem batchClaim stmt) :
    pureStmtIsUnlinked stmt → t.dynamicLinkDischarges = 0 := by
  induction t with
  | leaf _ _ | bindingLeaf _ _ | evalDischargerLeaf _ _ | rangeLeaf _ _ _ | dynamicLink _ _ _ _ _ _ =>
    intro _; rfl
  | wrap _ _ _ ih => intro h; exact ih h
  | pairFlat _ _ hUnl _ _ _ _ _ _ ihL ihR =>
    intro _; simp [PureAcceptedAggrTree.dynamicLinkDischarges, ihL hUnl, ihR hUnl]
  | pairStructural _ _ hUnl _ _ _ _ _ _ ihL ihR =>
    intro _; simp [PureAcceptedAggrTree.dynamicLinkDischarges, ihL hUnl, ihR hUnl]
  | rangeJoin _ _ _ _ ihL ihR =>
    intro _; simp [PureAcceptedAggrTree.dynamicLinkDischarges, ihL trivial, ihR trivial]
  | rangeRoot _ _ _ _ _ ih => intro _; exact ih trivial
  | dischargeBinding _ _ _ _ _ ihC ihB =>
    intro _; simp [PureAcceptedAggrTree.dynamicLinkDischarges, ihC rfl, ihB trivial]
  | crossBinding _ _ _ _ hDL hDR _ _ _ _ ihL ihR =>
    intro _
    have hUL : ∀ m : _root_.Aggr.ValidatorMode _root_.Address, m.isBindingDischarged = true → m.isLinked = false := by
      intro m hm; cases m <;> simp [_root_.Aggr.ValidatorMode.isBindingDischarged, _root_.Aggr.ValidatorMode.isLinked] at hm ⊢
    simp [PureAcceptedAggrTree.dynamicLinkDischarges, ihL (hUL _ hDL), ihR (hUL _ hDR)]
  | @catalogJoin _ _ _ stmtL stmtR _ _ _ _ _ _ hSL hSR _ ihL ihR =>
    intro _
    have hUL : ∀ m : _root_.Aggr.ValidatorMode _root_.Address, m.isBindingDischarged = true → m.isLinked = false := by
      intro m hm; cases m <;> simp [_root_.Aggr.ValidatorMode.isBindingDischarged, _root_.Aggr.ValidatorMode.isLinked] at hm ⊢
    have hL : pureStmtIsUnlinked stmtL := by
      rcases hSL with ⟨_, _, _, rfl, hDis, _⟩ | rfl
      · exact hUL _ hDis
      · trivial
    have hR : pureStmtIsUnlinked stmtR := by
      rcases hSR with ⟨_, _, _, rfl, hDis, _⟩ | rfl
      · exact hUL _ hDis
      · trivial
    simp [PureAcceptedAggrTree.dynamicLinkDischarges, ihL hL, ihR hR]
  | dischargeEvalStep _ _ _ _ _ _ _ ihC ihD =>
    intro hUnl; simp [PureAcceptedAggrTree.dynamicLinkDischarges, ihC hUnl, ihD trivial]
  | dischargeEvalAll _ _ hTrans _ _ _ _ ihC ihD =>
    intro _
    have hUnl := (_root_.Aggr.validatorMode_dischargeAllEvals_unlinked hTrans).1
    simp [PureAcceptedAggrTree.dynamicLinkDischarges, ihC hUnl, ihD trivial]
  | dischargeEvalLinkedFinal _ _ hLnk _ _ _ _ _ _ =>
    intro hUnl; change _ = false at hUnl; rw [hLnk] at hUnl; cases hUnl
  | dischargeEvalViaDynamicLink _ _ hToLnk _ _ _ _ _ _ _ =>
    intro hUnl
    have hLnk := (_root_.Aggr.validatorMode_toLinkedMode_props hToLnk).1
    change _ = false at hUnl; rw [hLnk] at hUnl; cases hUnl

/-- **Unlinked Zero-External-Circuit Guarantee (`PureAcceptedAggrTree.unlinked_zero_dynamicLinkDischarges`):**
Every `PureAcceptedAggrTree` rooted at an unlinked validator (`3, 4, 5, 10, 11, 14, 15`)
contains ZERO Shape 18 Mode 3a external dynamic-circuit discharges! -/
theorem PureAcceptedAggrTree.unlinked_zero_dynamicLinkDischarges
    {sem batchClaim mode S A Ax EvalA Linked}
    (hUnl : mode.isLinked = false)
    (t : PureAcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax EvalA Linked)) :
    t.dynamicLinkDischarges = 0 :=
  pureAcceptedAggrTree_unlinked_zero_aux t hUnl


/-- Collect every `ChildProofWitness` appearing in a `PureAcceptedAggrTree`. -/
def PureAcceptedAggrTree.childWitnesses
    {sem batchClaim stmt} : PureAcceptedAggrTree sem batchClaim stmt → List ChildProofWitness
  | @PureAcceptedAggrTree.leaf _ _ _ _ _ _ _ w _ _ => [w]
  | @PureAcceptedAggrTree.bindingLeaf _ _ _ w _ _ => [w]
  | @PureAcceptedAggrTree.evalDischargerLeaf _ _ _ _ _ w _ _ => [w]
  | @PureAcceptedAggrTree.wrap _ _ _ w _ _ sub => w :: sub.childWitnesses
  | @PureAcceptedAggrTree.pairFlat _ _ _ _ _ _ _ _ _ _ _ _ wL wR _ _ _ _ _ tL tR _ _ =>
      wL :: wR :: tL.childWitnesses ++ tR.childWitnesses
  | @PureAcceptedAggrTree.pairStructural _ _ _ _ _ _ _ _ _ _ _ _ wL wR _ _ _ _ _ tL tR _ _ =>
      wL :: wR :: tL.childWitnesses ++ tR.childWitnesses
  | .rangeLeaf _ _ _ => []
  | @PureAcceptedAggrTree.rangeJoin _ _ _ _ _ _ _ _ wL wR _ _ tL tR =>
      wL :: wR :: tL.childWitnesses ++ tR.childWitnesses
  | @PureAcceptedAggrTree.rangeRoot _ _ _ _ _ _ _ _ _ w _ _ sub _ _ =>
      w :: sub.childWitnesses
  | @PureAcceptedAggrTree.dischargeBinding _ _ _ _ _ _ wC wB _ _ _ tC tB =>
      wC :: wB :: tC.childWitnesses ++ tB.childWitnesses
  | @PureAcceptedAggrTree.crossBinding _ _ _ _ _ _ _ _ _ _ _ _ _ _ wL wR _ _ tL tR _ _ _ _ _ _ =>
      wL :: wR :: tL.childWitnesses ++ tR.childWitnesses
  | @PureAcceptedAggrTree.catalogJoin _ _ _ _ _ _ _ wL wR _ _ tL tR _ _ _ =>
      wL :: wR :: tL.childWitnesses ++ tR.childWitnesses
  | @PureAcceptedAggrTree.dynamicLink _ _ _ wExt _ _ _ br? _ _ =>
      match br? with
      | none => [wExt]
      | some b => [wExt, b.1]
  | @PureAcceptedAggrTree.dischargeEvalStep _ _ _ _ _ _ _ _ _ _ _ _ wC wD _ _ _ tC tD _ _ =>
      wC :: wD :: tC.childWitnesses ++ tD.childWitnesses
  | @PureAcceptedAggrTree.dischargeEvalAll _ _ _ _ _ _ _ _ _ _ _ wC wD _ _ _ tC tD _ _ =>
      wC :: wD :: tC.childWitnesses ++ tD.childWitnesses
  | @PureAcceptedAggrTree.dischargeEvalLinkedFinal _ _ _ _ _ _ _ _ _ _ _ wC wD _ _ _ tC tD _ _ =>
      wC :: wD :: tC.childWitnesses ++ tD.childWitnesses
  | @PureAcceptedAggrTree.dischargeEvalViaDynamicLink _ _ _ _ _ _ _ _ _ _ _ _ _ _ wC wDL _ _ _ tC tDL _ _ _ =>
      wC :: wDL :: tC.childWitnesses ++ tDL.childWitnesses


/-! ### Per-Shape Algebraic & Circuit Extraction Lemmas (`0..18`) -/

/-- Total validator-mode decoder matching `validatorModeOf` on all valid codes
(`3, 4, 5, 10, 11, 12, 13, 14, 15`). -/
def checkEnvModeOf (val : Nat) (b : _root_.Address) : _root_.Aggr.ValidatorMode _root_.Address :=
  match val with
  | 3 => .validated b
  | 4 => .assumedBinding b
  | 5 => .literalClass b
  | 10 => .evalAssumed b
  | 11 => .bindingEvalAssumed b
  | 12 => .linked b
  | 13 => .bindingLinked b
  | 14 => .evalDischarged b
  | 15 => .bindingEvalDischarged b
  | _ => .validated b

/-- Optional address-set decoding from an `OptAddr`. -/
def optAddrSet (S : DigestBytes → (_root_.Address → Prop)) : OptAddr → (_root_.Address → Prop)
  | .none => fun _ => False
  | .some r => S r

/-- Optional `EvalAssumption`-set decoding from an `OptAddr`. -/
def optEvalSet (E : DigestBytes → (Ix.DynamicLink.EvalAssumption → Prop)) :
    OptAddr → (Ix.DynamicLink.EvalAssumption → Prop)
  | .none => fun _ => False
  | .some r => E r

/-- Optional `LinkedCircuitEntry`-set decoding from an `OptAddr`. -/
def optLinkedSet (L : DigestBytes → (Ix.DynamicLink.LinkedCircuitEntry → Prop)) :
    OptAddr → (Ix.DynamicLink.LinkedCircuitEntry → Prop)
  | .none => fun _ => False
  | .some r => L r

private theorem checkEnvModeOf_unlinked_of_345 {v : Nat} {b : _root_.Address}
    (hv : v = 3 ∨ v = 4 ∨ v = 5) : (checkEnvModeOf v b).isLinked = false := by
  rcases hv with rfl | rfl | rfl <;> rfl

private theorem checkEnvModeOf_bindingOf_eval {v : Nat} {b : _root_.Address}
    (hv : v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13) : (checkEnvModeOf v b).bindingOf = b := by
  rcases hv with rfl | rfl | rfl | rfl <;> rfl

private theorem checkEnvModeOf_canDischargeEval {v : Nat} {b : _root_.Address}
    (hv : v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13) : (checkEnvModeOf v b).canDischargeEval = true := by
  rcases hv with rfl | rfl | rfl | rfl <;> rfl

private theorem checkEnvModeOf_dischargeAllEvals {v : Nat} {b : _root_.Address}
    (hv : v = 10 ∨ v = 11) :
    (checkEnvModeOf v b).dischargeAllEvals = some (checkEnvModeOf (v + 4) b) := by
  rcases hv with rfl | rfl <;> rfl

private theorem checkEnvModeOf_isLinked_1213 {v : Nat} {b : _root_.Address}
    (hv : v = 12 ∨ v = 13) : (checkEnvModeOf v b).isLinked = true := by
  rcases hv with rfl | rfl <;> rfl

private theorem checkEnvModeOf_toLinkedMode {v : Nat} {b : _root_.Address}
    (hv : v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13) :
    (checkEnvModeOf v b).toLinkedMode =
      some (checkEnvModeOf (if v = 10 ∨ v = 12 then 12 else 13) b) := by
  rcases hv with rfl | rfl | rfl | rfl <;> rfl

private theorem extractRecursiveChildDigest_of_accepted {ap : AllowedParams}
    {allowedDigest dig : Digest32Words} {w : ChildProofWitness}
    (hacc : ChildDigestAccepted 1 ap allowedDigest w dig) :
    extractRecursiveChildDigest w.claimsBytes = dig := by
  obtain ⟨c, hcl, _, _, h1⟩ := hacc.single_claim
  obtain ⟨_, _, _, hdig⟩ := h1 (by decide)
  unfold extractRecursiveChildDigest
  have hrcOk : (readClaims w.claimsBytes).ok = 1 := hacc.child.accepted.claims_ok
  simp only [hrcOk, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hcl,
    aggrOnlyClaim, hdig]

private theorem checkPreimageDigest_eq_one_iff (expected : Digest32Words) (bs : ByteList) :
    checkPreimageDigest expected bs = 1 ↔ packDigest (blake3HashBytes bs) = expected := by
  unfold checkPreimageDigest
  exact digest32WordsEq_eq_one_iff _ _

private theorem checkPreimageDigest_of_ne_zero {expected : Digest32Words} {bs : ByteList}
    (h : ¬ (checkPreimageDigest expected bs == 0) = true) :
    packDigest (blake3HashBytes bs) = expected := by
  unfold checkPreimageDigest at h
  have h1 := (digest32WordsEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using h)
  exact (digest32WordsEq_eq_one_iff _ _).mp h1

private theorem aggrAssertSameContextBase_sound {a b : CheckEnvCtx}
    (h : ¬ (aggrAssertSameContextBase a b == 0) = true) :
    a.spec = b.spec ∧ a.binding = b.binding ∧ a.validator = b.validator := by
  unfold aggrAssertSameContextBase at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨(digestBytesEq_eq_one_iff _ _).mp hc.1.1, (digestBytesEq_eq_one_iff _ _).mp hc.1.2, hc.2⟩
  · exact absurd rfl h

private theorem aggrAssertSameContext_sound {a b : CheckEnvCtx}
    (h : ¬ (aggrAssertSameContext a b == 0) = true) :
    a.spec = b.spec ∧ a.binding = b.binding ∧ a.validator = b.validator ∧ a.axioms = b.axioms := by
  unfold aggrAssertSameContext at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hbase := aggrAssertSameContextBase_sound (a := a) (b := b) (by rw [hc.1]; decide)
    exact ⟨hbase.1, hbase.2.1, hbase.2.2, (optAddrEq_eq_one_iff _ _).mp hc.2⟩
  · exact absurd rfl h

private theorem aggrCheckCanonicalTree_ok_01 (root : DigestBytes) (bs : ByteList) :
    (aggrCheckCanonicalTree root bs).ok = 0 ∨ (aggrCheckCanonicalTree root bs).ok = 1 := by
  unfold aggrCheckCanonicalTree
  apply ite_ok_zero_or_one ParseDigestList.ok rfl
  apply ite_ok_zero_or_one ParseDigestList.ok rfl
  cases (aggrParseTreeBodyFuel (byteListLen (readU8 bs).rest + 1) (readU8 bs).rest).rest with
  | cons _ _ => exact Or.inl rfl
  | nil =>
    cases (aggrParseTreeBodyFuel (byteListLen (readU8 bs).rest + 1) (readU8 bs).rest).val with
    | nil => exact Or.inl rfl
    | cons _ _ =>
      apply ite_ok_zero_or_one ParseDigestList.ok rfl
      apply ite_ok_zero_or_one ParseDigestList.ok rfl
      exact Or.inr rfl

private theorem aggrCheckOptionalTree_ok_01 (opt : OptAddr) (bs : ByteList) :
    (aggrCheckOptionalTree opt bs).ok = 0 ∨ (aggrCheckOptionalTree opt bs).ok = 1 := by
  cases opt with
  | none => exact Or.inr rfl
  | some r => exact aggrCheckCanonicalTree_ok_01 r bs

private theorem aggrParseCheckEnv_ok_01 (bs : ByteList) :
    (aggrParseCheckEnv bs).ok = 0 ∨ (aggrParseCheckEnv bs).ok = 1 := by
  unfold aggrParseCheckEnv
  repeat (apply ite_ok_zero_or_one ParseCheckEnvOut.ok rfl)
  cases (readOptAddr (readDigest (readOptAddr (readDigest (readDigest (readU8 (readU8 (readU8 bs).rest).rest).rest).rest).rest).rest).rest).rest with
  | cons _ _ => exact Or.inl rfl
  | nil => exact Or.inr rfl

private theorem aggrParseCheckEnv_valid {bs : ByteList}
    (hok : (aggrParseCheckEnv bs).ok = 1) :
    let p := aggrParseCheckEnv bs
    p.ctx.validator = 3 ∨ p.ctx.validator = 4 ∨ p.ctx.validator = 5 := by
  dsimp only
  revert hok
  unfold aggrParseCheckEnv
  extract_lets bad rTag rFmt rVal rSpec rBind rAx rRoot rAsm
  have hbad : bad.ok = 0 := rfl
  clear_value bad rTag rFmt rVal rSpec rBind rAx rRoot rAsm
  intro hok
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseCheckEnvOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseCheckEnvOut.ok) hbad hok; rw [heq]
  obtain ⟨hval, hok, heq⟩ := ite_elim_bad (okFn := ParseCheckEnvOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseCheckEnvOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseCheckEnvOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseCheckEnvOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseCheckEnvOut.ok) hbad hok; rw [heq]
  obtain ⟨_, hok, heq⟩ := ite_elim_bad (okFn := ParseCheckEnvOut.ok) hbad hok; rw [heq]
  cases hr : rAsm.rest with
  | cons _ _ => rw [hr] at hok; rw [hbad] at hok; cases hok
  | nil =>
    dsimp only
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_and] at hval
    by_cases h3 : rVal.val = 3; · exact Or.inl h3
    by_cases h4 : rVal.val = 4; · exact Or.inr (Or.inl h4)
    exact Or.inr (Or.inr (by_contra fun h5 => hval.2 ⟨h3, h4⟩ h5))

private theorem aggrParseCheck_ok_01 (bs : ByteList) :
    (aggrParseCheck bs).ok = 0 ∨ (aggrParseCheck bs).ok = 1 := by
  unfold aggrParseCheck
  repeat (apply ite_ok_zero_or_one ParseCheckEnvOut.ok rfl)
  cases (readOptAddr (readDigest (readOptAddr (readDigest (readDigest (readU8 (readU8 (readU8 bs).rest).rest).rest).rest).rest).rest).rest).rest with
  | cons _ _ => exact Or.inl rfl
  | nil => exact Or.inr rfl

private theorem aggrParseBinding_ok_01 (bs : ByteList) :
    (aggrParseBinding bs).ok = 0 ∨ (aggrParseBinding bs).ok = 1 := by
  unfold aggrParseBinding
  repeat (apply ite_ok_zero_or_one ParseBindingOut.ok rfl)
  cases (readDigest (readDigest (readU8 (readU8 (readU8 (readU8 bs).rest).rest).rest).rest).rest).rest with
  | cons _ _ => exact Or.inl rfl
  | nil => exact Or.inr rfl

private theorem aggrParseCatalog_ok_01 (bs : ByteList) :
    (aggrParseCatalog bs).ok = 0 ∨ (aggrParseCatalog bs).ok = 1 := by
  unfold aggrParseCatalog
  repeat (apply ite_ok_zero_or_one ParseCatalogOut.ok rfl)
  cases (readDigest (readU8 (readU8 (readU8 (readU8 bs).rest).rest).rest).rest).rest with
  | cons _ _ => exact Or.inl rfl
  | nil => exact Or.inr rfl

private theorem aggrParseRange_ok_01 (bs : ByteList) :
    (aggrParseRange bs).ok = 0 ∨ (aggrParseRange bs).ok = 1 := by
  unfold aggrParseRange
  repeat (apply ite_ok_zero_or_one ParseRangeOut.ok rfl)
  cases (readU64LE (readU64LE (readU64LE (readU64LE (readU64LE (readDigest (readU8 bs).rest).rest).rest).rest).rest).rest).rest with
  | cons _ _ => exact Or.inl rfl
  | nil => exact Or.inr rfl

private theorem aggrParseDynamicLink_ok_01 (bs : ByteList) :
    (aggrParseDynamicLink bs).ok = 0 ∨ (aggrParseDynamicLink bs).ok = 1 := by
  unfold aggrParseDynamicLink
  extract_lets bad r0 r1 rVk rEntry rNin rIn rNout rOut rBtag
  have hbad : bad.ok = 0 := rfl
  clear_value bad r0 r1 rVk rEntry rNin rIn rNout rOut rBtag
  repeat (apply ite_ok_zero_or_one ParseDynamicLinkOut.ok hbad)
  by_cases hb0 : (rBtag.val == 0) = true
  · rw [ite_eq_left hb0]
    cases rBtag.rest with
    | cons _ _ => exact Or.inl hbad
    | nil => exact Or.inr rfl
  · rw [ite_eq_right hb0]
    by_cases hb1 : (rBtag.val == 1) = true
    · rw [ite_eq_left hb1]
      repeat (apply ite_ok_zero_or_one ParseDynamicLinkOut.ok hbad)
      cases (readDigest (readU64LE (readDigest (readDigest (readDigest rBtag.rest).rest).rest).rest).rest).rest with
      | cons _ _ => exact Or.inl hbad
      | nil => exact Or.inr rfl
    · rw [ite_eq_right hb1]; exact Or.inl hbad

private theorem aggrParseEvalAssumption_ok_01 (bs : ByteList) :
    (aggrParseEvalAssumption bs).ok = 0 ∨ (aggrParseEvalAssumption bs).ok = 1 := by
  unfold aggrParseEvalAssumption
  extract_lets bad r0 r1 rLhs rRhs rTyp rCtag
  have hbad : bad.ok = 0 := rfl
  clear_value bad r0 r1 rLhs rRhs rTyp rCtag
  repeat (apply ite_ok_zero_or_one ParseEvalAssumptionOut.ok hbad)
  by_cases hc0 : (rCtag.val == 0) = true
  · rw [ite_eq_left hc0]
    cases rCtag.rest with
    | cons _ _ => exact Or.inl hbad
    | nil => exact Or.inr rfl
  · rw [ite_eq_right hc0]
    by_cases hc1 : (rCtag.val == 1) = true
    · rw [ite_eq_left hc1]
      repeat (apply ite_ok_zero_or_one ParseEvalAssumptionOut.ok hbad)
      cases (readU64LE (readDigest rCtag.rest).rest).rest with
      | cons _ _ => exact Or.inl hbad
      | nil => exact Or.inr rfl
    · rw [ite_eq_right hc1]; exact Or.inl hbad

private theorem aggrExtractRemovedLeaf_ok_01 :
    ∀ (before after : DigestBytesList),
      (aggrExtractRemovedLeaf before after).ok = 0 ∨ (aggrExtractRemovedLeaf before after).ok = 1
  | .nil, _ => Or.inl rfl
  | .cons _ .nil, .nil => Or.inr rfl
  | .cons _ (.cons _ _), .nil => Or.inl rfl
  | .cons a ar, .cons b br => by
    unfold aggrExtractRemovedLeaf; dsimp only
    split
    · exact aggrExtractRemovedLeaf_ok_01 ar br
    · split
      · exact Or.inr rfl
      · exact Or.inl rfl

private theorem aggrBindingClass_ok_01 (b : DigestBytes) (bs : ByteList) :
    (aggrBindingClass b bs).ok = 0 ∨ (aggrBindingClass b bs).ok = 1 := by
  unfold aggrBindingClass
  repeat (apply ite_ok_zero_or_one BindingClassOut.ok rfl)
  exact Or.inr rfl

private theorem aggrContextClass_ok_01 (ctx : CheckEnvCtx) (bs : ByteList) :
    (aggrContextClass ctx bs).ok = 0 ∨ (aggrContextClass ctx bs).ok = 1 := by
  unfold aggrContextClass
  split
  · exact Or.inr rfl
  · split
    · exact aggrBindingClass_ok_01 ctx.binding bs
    · exact Or.inl rfl

private theorem aggrCatalogPart_ok_01 (dig : Digest32Words) (pre tree : ByteList) :
    (aggrCatalogPart dig pre tree).ok = 0 ∨ (aggrCatalogPart dig pre tree).ok = 1 := by
  unfold aggrCatalogPart
  apply ite_ok_zero_or_one ParseDigestList.ok rfl
  apply ite_ok_zero_or_one ParseDigestList.ok rfl
  split
  · repeat (apply ite_ok_zero_or_one ParseDigestList.ok rfl)
    exact Or.inr rfl
  · apply ite_ok_zero_or_one ParseDigestList.ok rfl
    exact aggrCheckCanonicalTree_ok_01 _ _

private theorem aggrAssertAxiomsMerge_sound {tbl : List ByteArray}
    {S : DigestBytes → (_root_.Address → Prop)}
    (hCan : ∀ {r bs}, (aggrCheckCanonicalTree r bs).ok = 1 →
      PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) tbl →
      ∀ x, S r x ↔ ∃ d, digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧ digestBytesToAddress d = x)
    {l r o : OptAddr} {lt rt ot : ByteList}
    (hLt : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves lt)) tbl)
    (hRt : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves rt)) tbl)
    (hOt : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves ot)) tbl)
    (hok : aggrAssertAxiomsMerge l r o lt rt ot = 1) :
    _root_.Aggr.AxiomMergeRel (optAddrSet S l) (optAddrSet S r) (optAddrSet S o) := by
  unfold aggrAssertAxiomsMerge at hok
  cases l with
  | none =>
    have heq := (optAddrEq_eq_one_iff r o).mp hok
    subst heq
    intro x; simp [optAddrSet]
  | some la =>
    cases r with
    | none =>
      have heq := (optAddrEq_eq_one_iff (.some la) o).mp hok
      subst heq
      intro x; simp [optAddrSet]
    | some ra =>
      dsimp only at hok
      by_cases hlr : digestBytesEq la ra = 1
      · simp only [hlr, beq_self_eq_true, ↓reduceIte] at hok
        have hra := (digestBytesEq_eq_one_iff la ra).mp hlr; subst hra
        have ho := (optAddrEq_eq_one_iff (.some la) o).mp hok; subst ho
        intro x; simp [optAddrSet]
      · have hlrf : (digestBytesEq la ra == 1) = false := beq_false_of_ne hlr
        simp only [hlrf, Bool.false_eq_true, ↓reduceIte] at hok
        cases o with
        | none => cases hok
        | some oa =>
          dsimp only at hok
          split at hok
          · rename_i htrees
            simp only [Bool.and_eq_true, beq_iff_eq] at htrees
            obtain ⟨⟨hlt, hrt⟩, hot⟩ := htrees
            have hvl := (aggrCheckCanonicalTree_sound la lt hlt).2.1
            have hvr := (aggrCheckCanonicalTree_sound ra rt hrt).2.1
            have hun := aggrAssertUnion_sound hvl hvr hok
            have hcL := hCan hlt (by rw [aggrCheckCanonicalTree_val_eq_leaves hlt]; exact hLt)
            have hcR := hCan hrt (by rw [aggrCheckCanonicalTree_val_eq_leaves hrt]; exact hRt)
            have hcO := hCan hot (by rw [aggrCheckCanonicalTree_val_eq_leaves hot]; exact hOt)
            intro x
            simp only [optAddrSet, hcL, hcR, hcO]
            constructor
            · rintro ⟨d, hd, rfl⟩
              rcases (hun d).mp hd with hdl | hdr
              · exact Or.inl ⟨d, hdl, rfl⟩
              · exact Or.inr ⟨d, hdr, rfl⟩
            · rintro (⟨d, hdl, rfl⟩ | ⟨d, hdr, rfl⟩)
              · exact ⟨d, (hun d).mpr (Or.inl hdl), rfl⟩
              · exact ⟨d, (hun d).mpr (Or.inr hdr), rfl⟩
          · cases hok

private theorem aggrAssertLinkedMerge_none_sound {prev out : OptAddr} {pt ot : ByteList}
    (hok : aggrAssertLinkedMerge prev .none out pt ot = 1) : prev = out :=
  (optAddrEq_eq_one_iff prev out).mp hok

private theorem aggrAssertLinkedMerge_some_sound {tbl : List ByteArray}
    {L : DigestBytes → (Ix.DynamicLink.LinkedCircuitEntry → Prop)}
    {entryOf : DigestBytes → Ix.DynamicLink.LinkedCircuitEntry}
    (hLeaf : ∀ e x, aggrLeafPreimage e ∈ tbl → (L (aggrLeafHash e) x ↔ x = entryOf e))
    (hCan : ∀ {r bs}, (aggrCheckCanonicalTree r bs).ok = 1 →
      PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) tbl →
      ∀ x, L r x ↔ ∃ d, digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧ entryOf d = x)
    {prev out : OptAddr} {e : DigestBytes} {pt ot : ByteList}
    (hvE : ValidDigestBytes e)
    (heLeaf : aggrLeafPreimage e ∈ tbl)
    (hPt : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves pt)) tbl)
    (hOt : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves ot)) tbl)
    (hok : aggrAssertLinkedMerge prev (.some e) out pt ot = 1) :
    _root_.Aggr.LinkedMergeRel (optLinkedSet L prev) (entryOf e) (optLinkedSet L out) := by
  unfold aggrAssertLinkedMerge at hok
  cases out with
  | none => cases hok
  | some outRoot =>
    dsimp only at hok
    cases prev with
    | none =>
      have heq := (digestBytesEq_eq_one_iff (aggrLeafHash e) outRoot).mp hok
      subst heq
      intro x; simp [optLinkedSet, hLeaf e x heLeaf]
    | some prevRoot =>
      dsimp only at hok
      by_cases hps : digestBytesEq prevRoot (aggrLeafHash e) = 1
      · simp only [hps, beq_self_eq_true, ↓reduceIte] at hok
        have hp1 := (digestBytesEq_eq_one_iff prevRoot (aggrLeafHash e)).mp hps
        have hp2 := (digestBytesEq_eq_one_iff prevRoot outRoot).mp hok
        subst hp1; subst hp2
        intro x; simp [optLinkedSet, hLeaf e x heLeaf]
      · have hpsf : (digestBytesEq prevRoot (aggrLeafHash e) == 1) = false := beq_false_of_ne hps
        simp only [hpsf, Bool.false_eq_true, ↓reduceIte] at hok
        split at hok
        · rename_i hts
          simp only [Bool.and_eq_true, beq_iff_eq] at hts
          obtain ⟨hpt, hot⟩ := hts
          have hvp := (aggrCheckCanonicalTree_sound prevRoot pt hpt).2.1
          have hun := aggrAssertUnion_sound hvp (show ValidDigestList (.cons e .nil) from ⟨hvE, trivial⟩) hok
          have hcP := hCan hpt (by rw [aggrCheckCanonicalTree_val_eq_leaves hpt]; exact hPt)
          have hcO := hCan hot (by rw [aggrCheckCanonicalTree_val_eq_leaves hot]; exact hOt)
          intro x
          simp only [optLinkedSet, hcP, hcO]
          constructor
          · rintro ⟨d, hd, rfl⟩
            rcases (hun d).mp hd with hdp | hde
            · exact Or.inl ⟨d, hdp, rfl⟩
            · simp only [digestBytesListMem, digestBytesListToList, List.mem_singleton] at hde
              subst hde; exact Or.inr rfl
          · rintro (⟨d, hdp, rfl⟩ | rfl)
            · exact ⟨d, (hun d).mpr (Or.inl hdp), rfl⟩
            · exact ⟨e, (hun e).mpr (Or.inr List.mem_cons_self), rfl⟩
        · cases hok

private theorem aggrAssertLinkedMerge_ok_01 (p a o : OptAddr) (pt ot : ByteList) :
    aggrAssertLinkedMerge p a o pt ot = 0 ∨ aggrAssertLinkedMerge p a o pt ot = 1 := by
  unfold aggrAssertLinkedMerge
  cases a with
  | none => exact optAddrEq_zero_or_one p o
  | some e =>
    cases o with
    | none => exact Or.inl rfl
    | some outRoot =>
      dsimp only
      cases p with
      | none => exact digestBytesEq_zero_or_one _ _
      | some prevRoot =>
        dsimp only
        split
        · exact digestBytesEq_zero_or_one _ _
        · split
          · exact aggrAssertUnionFuel_ok_01 _ _ _ _
          · exact Or.inl rfl

private theorem joinRel_of_canonical_addrSet {tbl : List ByteArray}
    {S : DigestBytes → (_root_.Address → Prop)}
    (hCan : ∀ {r bs}, (aggrCheckCanonicalTree r bs).ok = 1 →
      PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) tbl →
      ∀ x, S r x ↔ ∃ d, digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧ digestBytesToAddress d = x)
    {rLS rRS rOS : DigestBytes} {oLA oRA oOA : OptAddr}
    {bLS bRS bLA bRA bOS bOA : ByteList}
    (hLS : (aggrCheckCanonicalTree rLS bLS).ok = 1)
    (hRS : (aggrCheckCanonicalTree rRS bRS).ok = 1)
    (hLA : (aggrCheckOptionalTree oLA bLA).ok = 1)
    (hRA : (aggrCheckOptionalTree oRA bRA).ok = 1)
    (hOS : (aggrCheckCanonicalTree rOS bOS).ok = 1)
    (hOA : (aggrCheckOptionalTree oOA bOA).ok = 1)
    (hcLS : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves bLS)) tbl)
    (hcRS : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves bRS)) tbl)
    (hcLA : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves bLA)) tbl)
    (hcRA : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves bRA)) tbl)
    (hcOS : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves bOS)) tbl)
    (hcOA : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves bOA)) tbl)
    (hDisjL : aggrAssertDisjoint (aggrCheckCanonicalTree rLS bLS).val (aggrCheckOptionalTree oLA bLA).val = 1)
    (hDisjR : aggrAssertDisjoint (aggrCheckCanonicalTree rRS bRS).val (aggrCheckOptionalTree oRA bRA).val = 1)
    (hUnion : aggrAssertDisjointUnion (aggrCheckCanonicalTree rLS bLS).val (aggrCheckCanonicalTree rRS bRS).val
      (aggrCheckCanonicalTree rOS bOS).val = 1)
    (hDiff : aggrAssertDifference (aggrCheckOptionalTree oLA bLA).val (aggrCheckOptionalTree oRA bRA).val
      (aggrCheckCanonicalTree rOS bOS).val (aggrCheckOptionalTree oOA bOA).val = 1) :
    _root_.Aggr.JoinRel (S rLS) (optAddrSet S oLA) (S rRS) (optAddrSet S oRA)
      (S rOS) (optAddrSet S oOA) := by
  have hOpt : ∀ {o : OptAddr} {bs : ByteList} (hok : (aggrCheckOptionalTree o bs).ok = 1),
      PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves bs)) tbl →
      ∀ x, optAddrSet S o x ↔ ∃ d, digestBytesListMem d (aggrCheckOptionalTree o bs).val ∧ digestBytesToAddress d = x := by
    intro o bs hok hc x
    cases o with
    | none => simp [optAddrSet, aggrCheckOptionalTree, digestBytesListMem, digestBytesListToList]
    | some r => exact hCan hok (by rw [aggrCheckCanonicalTree_val_eq_leaves hok]; exact hc) x
  have hLSi := hCan hLS (by rw [aggrCheckCanonicalTree_val_eq_leaves hLS]; exact hcLS)
  have hRSi := hCan hRS (by rw [aggrCheckCanonicalTree_val_eq_leaves hRS]; exact hcRS)
  have hOSi := hCan hOS (by rw [aggrCheckCanonicalTree_val_eq_leaves hOS]; exact hcOS)
  obtain ⟨_, hvLS, hsLS, _⟩ := aggrCheckCanonicalTree_sound rLS bLS hLS
  obtain ⟨_, hvRS, hsRS, _⟩ := aggrCheckCanonicalTree_sound rRS bRS hRS
  obtain ⟨hvLA, hsLA, _, _⟩ := aggrCheckOptionalTree_sound oLA bLA hLA
  obtain ⟨hvRA, hsRA, _, _⟩ := aggrCheckOptionalTree_sound oRA bRA hRA
  obtain ⟨_, hvOS, hsOS, _⟩ := aggrCheckCanonicalTree_sound rOS bOS hOS
  obtain ⟨hvOA, _, _, _⟩ := aggrCheckOptionalTree_sound oOA bOA hOA
  have hJ := joinRel_of_aggrPair_checks hvLS hvLA hvRS hvRA hvOS hsLS hsLA hsRS hsRA hsOS
    hDisjL hDisjR hUnion hDiff
  refine
    { subjects_iff := fun x => by
        rw [hOSi, hLSi, hRSi]
        constructor
        · rintro ⟨d, hd, rfl⟩
          rcases (hJ.subjects_iff d).mp hd with hL | hR
          · exact Or.inl ⟨d, hL, rfl⟩
          · exact Or.inr ⟨d, hR, rfl⟩
        · rintro (⟨d, hL, rfl⟩ | ⟨d, hR, rfl⟩)
          · exact ⟨d, (hJ.subjects_iff d).mpr (Or.inl hL), rfl⟩
          · exact ⟨d, (hJ.subjects_iff d).mpr (Or.inr hR), rfl⟩
      discharge_left := fun x hxLA hxNotOA => by
        rcases (hOpt hLA hcLA x).mp hxLA with ⟨d, hdLA, rfl⟩
        have hNotOA : ¬ digestBytesListMem d (aggrCheckOptionalTree oOA bOA).val := fun hmem =>
          hxNotOA ((hOpt hOA hcOA _).mpr ⟨d, hmem, rfl⟩)
        exact (hRSi _).mpr ⟨d, hJ.discharge_left d hdLA hNotOA, rfl⟩
      discharge_right := fun x hxRA hxNotOA => by
        rcases (hOpt hRA hcRA x).mp hxRA with ⟨d, hdRA, rfl⟩
        have hNotOA : ¬ digestBytesListMem d (aggrCheckOptionalTree oOA bOA).val := fun hmem =>
          hxNotOA ((hOpt hOA hcOA _).mpr ⟨d, hmem, rfl⟩)
        exact (hLSi _).mpr ⟨d, hJ.discharge_right d hdRA hNotOA, rfl⟩
      assumptions_sub := fun x hxOA => by
        rcases (hOpt hOA hcOA x).mp hxOA with ⟨d, hdOA, rfl⟩
        rcases hJ.assumptions_sub d hdOA with hL | hR
        · exact Or.inl ((hOpt hLA hcLA _).mpr ⟨d, hL, rfl⟩)
        · exact Or.inr ((hOpt hRA hcRA _).mpr ⟨d, hR, rfl⟩) }

private theorem structuralJoinRel_of_checks {tbl : List ByteArray}
    {S : DigestBytes → (_root_.Address → Prop)}
    (hCan : ∀ {r bs}, (aggrCheckCanonicalTree r bs).ok = 1 →
      PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) tbl →
      ∀ x, S r x ↔ ∃ d, digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧ digestBytesToAddress d = x)
    (hNode : ∀ {l r x}, aggrNodePreimage l r ∈ tbl → (S (aggrNodeHash l r) x ↔ S l x ∨ S r x))
    (hPath : ∀ {r d}, aggrLeafPreimage d ∈ tbl → AggrMerklePathToOn tbl r (aggrLeafHash d) →
      S r (digestBytesToAddress d))
    {rL rR rO : DigestBytes} {oLA oRA oOA : OptAddr} {bLA bRA bOA : ByteList} {paths : PathTable}
    (hNodeMem : aggrNodePreimage rL rR ∈ tbl)
    (hO : rO = aggrNodeHash rL rR)
    (hLA : (aggrCheckOptionalTree oLA bLA).ok = 1)
    (hRA : (aggrCheckOptionalTree oRA bRA).ok = 1)
    (hOA : (aggrCheckOptionalTree oOA bOA).ok = 1)
    (hcLA : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves bLA)) tbl)
    (hcRA : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves bRA)) tbl)
    (hcOA : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves bOA)) tbl)
    (hsubP : PreimagesIn (aggrPathTablePreimages paths) tbl)
    (hDiff : aggrAssertStructuralDifference
      (aggrCheckOptionalTree oLA bLA).val (aggrCheckOptionalTree oRA bRA).val rL rR
      (aggrCheckOptionalTree oOA bOA).val paths = 1) :
    _root_.Aggr.StructuralJoinRel (S rL) (optAddrSet S oLA) (S rR) (optAddrSet S oRA)
      (S rO) (optAddrSet S oOA) := by
  have hOpt : ∀ {o : OptAddr} {bs : ByteList} (hok : (aggrCheckOptionalTree o bs).ok = 1),
      PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves bs)) tbl →
      ∀ x, optAddrSet S o x ↔ ∃ d, digestBytesListMem d (aggrCheckOptionalTree o bs).val ∧ digestBytesToAddress d = x := by
    intro o bs hok hc x
    cases o with
    | none => simp [optAddrSet, aggrCheckOptionalTree, digestBytesListMem, digestBytesListToList]
    | some r => exact hCan hok (by rw [aggrCheckCanonicalTree_val_eq_leaves hok]; exact hc) x
  obtain ⟨hvLA, hsLA, _, _⟩ := aggrCheckOptionalTree_sound oLA bLA hLA
  obtain ⟨hvRA, hsRA, _, _⟩ := aggrCheckOptionalTree_sound oRA bRA hRA
  obtain ⟨hDL, hDR, hSub⟩ := aggrAssertStructuralDifference_soundOn hvLA hvRA hsLA hsRA hsubP hDiff
  refine
    { subjects_iff := fun x => by rw [hO]; exact hNode hNodeMem
      discharge_left := fun x hxLA hxNotOA => by
        rcases (hOpt hLA hcLA x).mp hxLA with ⟨d, hdLA, rfl⟩
        have hNotOA : ¬ digestBytesListMem d (aggrCheckOptionalTree oOA bOA).val := fun hmem =>
          hxNotOA ((hOpt hOA hcOA _).mpr ⟨d, hmem, rfl⟩)
        obtain ⟨hleaf, hp⟩ := hDL d hdLA hNotOA
        exact hPath hleaf hp
      discharge_right := fun x hxRA hxNotOA => by
        rcases (hOpt hRA hcRA x).mp hxRA with ⟨d, hdRA, rfl⟩
        have hNotOA : ¬ digestBytesListMem d (aggrCheckOptionalTree oOA bOA).val := fun hmem =>
          hxNotOA ((hOpt hOA hcOA _).mpr ⟨d, hmem, rfl⟩)
        obtain ⟨hleaf, hp⟩ := hDR d hdRA hNotOA
        exact hPath hleaf hp
      assumptions_sub := fun x hxOA => by
        rcases (hOpt hOA hcOA x).mp hxOA with ⟨d, hdOA, rfl⟩
        rcases hSub d hdOA with hL | hR
        · exact Or.inl ((hOpt hLA hcLA _).mpr ⟨d, hL, rfl⟩)
        · exact Or.inr ((hOpt hRA hcRA _).mpr ⟨d, hR, rfl⟩) }

private theorem nat_mul_ne_zero_left {a b : Nat} (h : ¬ (a * b == 0) = true) : a ≠ 0 ∧ b ≠ 0 := by
  have hm : a * b ≠ 0 := by simpa [beq_iff_eq] using h
  exact Nat.mul_ne_zero_iff.mp hm

private theorem verifyShapePairFlat_extract {lk rk : Nat} {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hp : verifyShapePairFlat 1 lk rk ap allowedDigest outClaimDigest w = 1) :
    let cL := verifyChildDigestWithFloor 1 lk ap allowedDigest w.child0
    let cR := verifyChildDigestWithFloor 1 rk ap allowedDigest w.child1
    let pL := aggrParseCheckEnv w.child0Preimage
    let pR := aggrParseCheckEnv w.child1Preimage
    let pO := aggrParseCheckEnv w.outputBytes
    packDigest (blake3HashBytes w.child0Preimage) = cL.digest ∧
    packDigest (blake3HashBytes w.child1Preimage) = cR.digest ∧
    packDigest (blake3HashBytes w.outputBytes) = outClaimDigest ∧
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    pL.ctx.binding = pR.ctx.binding ∧ pL.ctx.validator = pR.ctx.validator ∧
    pL.ctx.binding = pO.ctx.binding ∧ pL.ctx.validator = pO.ctx.validator ∧
    aggrAssertAxiomsMerge pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
      w.leftAxTreeBytes w.rightAxTreeBytes w.outAxTreeBytes = 1 ∧
    (aggrCheckCanonicalTree pL.root w.leftSubjTreeBytes).ok = 1 ∧
    (aggrCheckCanonicalTree pR.root w.rightSubjTreeBytes).ok = 1 ∧
    (aggrCheckOptionalTree pL.assumptions w.leftAsmTreeBytes).ok = 1 ∧
    (aggrCheckOptionalTree pR.assumptions w.rightAsmTreeBytes).ok = 1 ∧
    (aggrCheckCanonicalTree pO.root w.outSubjTreeBytes).ok = 1 ∧
    (aggrCheckOptionalTree pO.assumptions w.outAsmTreeBytes).ok = 1 ∧
    aggrAssertDisjoint (aggrCheckCanonicalTree pL.root w.leftSubjTreeBytes).val
      (aggrCheckOptionalTree pL.assumptions w.leftAsmTreeBytes).val = 1 ∧
    aggrAssertDisjoint (aggrCheckCanonicalTree pR.root w.rightSubjTreeBytes).val
      (aggrCheckOptionalTree pR.assumptions w.rightAsmTreeBytes).val = 1 ∧
    aggrAssertDisjointUnion (aggrCheckCanonicalTree pL.root w.leftSubjTreeBytes).val
      (aggrCheckCanonicalTree pR.root w.rightSubjTreeBytes).val
      (aggrCheckCanonicalTree pO.root w.outSubjTreeBytes).val = 1 ∧
    aggrAssertDifference (aggrCheckOptionalTree pL.assumptions w.leftAsmTreeBytes).val
      (aggrCheckOptionalTree pR.assumptions w.rightAsmTreeBytes).val
      (aggrCheckCanonicalTree pO.root w.outSubjTreeBytes).val
      (aggrCheckOptionalTree pO.assumptions w.outAsmTreeBytes).val = 1 := by
  dsimp only
  unfold verifyShapePairFlat at hp
  generalize hcL : verifyChildDigestWithFloor 1 lk ap allowedDigest w.child0 = cL at hp ⊢
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hcR : verifyChildDigestWithFloor 1 rk ap allowedDigest w.child1 = cR at hp ⊢
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpre0, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpre1, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpreO, hp⟩ := ite_nat_eq_one_right hp
  generalize hpL : aggrParseCheckEnv w.child0Preimage = pL at hp ⊢
  generalize hpR : aggrParseCheckEnv w.child1Preimage = pR at hp ⊢
  generalize hpO : aggrParseCheckEnv w.outputBytes = pO at hp ⊢
  obtain ⟨hpok, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hsLR, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hsLO, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hax, hp⟩ := ite_nat_eq_one_right hp
  generalize htLS : aggrCheckCanonicalTree pL.root w.leftSubjTreeBytes = tLS at hp ⊢
  generalize htRS : aggrCheckCanonicalTree pR.root w.rightSubjTreeBytes = tRS at hp ⊢
  generalize htLA : aggrCheckOptionalTree pL.assumptions w.leftAsmTreeBytes = tLA at hp ⊢
  generalize htRA : aggrCheckOptionalTree pR.assumptions w.rightAsmTreeBytes = tRA at hp ⊢
  generalize htOS : aggrCheckCanonicalTree pO.root w.outSubjTreeBytes = tOS at hp ⊢
  generalize htOA : aggrCheckOptionalTree pO.assumptions w.outAsmTreeBytes = tOA at hp ⊢
  obtain ⟨htok, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hdL, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hdR, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hdu, hdiff⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpLR, hpO0⟩ := nat_mul_ne_zero_left hpok
  obtain ⟨hpL0, hpR0⟩ := Nat.mul_ne_zero_iff.mp hpLR
  have hpL1 : pL.ok = 1 := by rw [← hpL]; exact (aggrParseCheckEnv_ok_01 _).resolve_left (by rw [hpL]; exact hpL0)
  have hpR1 : pR.ok = 1 := by rw [← hpR]; exact (aggrParseCheckEnv_ok_01 _).resolve_left (by rw [hpR]; exact hpR0)
  have hpO1 : pO.ok = 1 := by rw [← hpO]; exact (aggrParseCheckEnv_ok_01 _).resolve_left (by rw [hpO]; exact hpO0)
  have hbaseLR := aggrAssertSameContextBase_sound hsLR
  have hbaseLO := aggrAssertSameContextBase_sound hsLO
  have hax1 : aggrAssertAxiomsMerge pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
      w.leftAxTreeBytes w.rightAxTreeBytes w.outAxTreeBytes = 1 :=
    (aggrAssertAxiomsMerge_ok_01 _ _ _ _ _ _).resolve_left (by simpa [beq_iff_eq] using hax)
  obtain ⟨ht5, htOA0⟩ := nat_mul_ne_zero_left htok
  obtain ⟨ht4, htOS0⟩ := Nat.mul_ne_zero_iff.mp ht5
  obtain ⟨ht3, htRA0⟩ := Nat.mul_ne_zero_iff.mp ht4
  obtain ⟨ht2, htLA0⟩ := Nat.mul_ne_zero_iff.mp ht3
  obtain ⟨htLS0, htRS0⟩ := Nat.mul_ne_zero_iff.mp ht2
  have htLS1 : tLS.ok = 1 := by rw [← htLS]; exact (aggrCheckCanonicalTree_ok_01 _ _).resolve_left (by rw [htLS]; exact htLS0)
  have htRS1 : tRS.ok = 1 := by rw [← htRS]; exact (aggrCheckCanonicalTree_ok_01 _ _).resolve_left (by rw [htRS]; exact htRS0)
  have htLA1 : tLA.ok = 1 := by rw [← htLA]; exact (aggrCheckOptionalTree_ok_01 _ _).resolve_left (by rw [htLA]; exact htLA0)
  have htRA1 : tRA.ok = 1 := by rw [← htRA]; exact (aggrCheckOptionalTree_ok_01 _ _).resolve_left (by rw [htRA]; exact htRA0)
  have htOS1 : tOS.ok = 1 := by rw [← htOS]; exact (aggrCheckCanonicalTree_ok_01 _ _).resolve_left (by rw [htOS]; exact htOS0)
  have htOA1 : tOA.ok = 1 := by rw [← htOA]; exact (aggrCheckOptionalTree_ok_01 _ _).resolve_left (by rw [htOA]; exact htOA0)
  have hdisj01 : ∀ a b, aggrAssertDisjoint a b = 0 ∨ aggrAssertDisjoint a b = 1 := fun a b => by
    unfold aggrAssertDisjoint
    generalize (digestBytesListLen a + digestBytesListLen b + 1) = f
    induction f generalizing a b with
    | zero => exact Or.inl rfl
    | succ f ih =>
      cases a with
      | nil => exact Or.inr rfl
      | cons x ar =>
        cases b with
        | nil => exact Or.inr rfl
        | cons y br =>
          unfold aggrAssertDisjointFuel; dsimp only
          split
          · exact ih ar (.cons y br)
          · split
            · exact Or.inl rfl
            · exact ih (.cons x ar) br
  have hdu01 : ∀ a b c, aggrAssertDisjointUnion a b c = 0 ∨ aggrAssertDisjointUnion a b c = 1 := fun a b c => by
    unfold aggrAssertDisjointUnion
    generalize (digestBytesListLen a + digestBytesListLen b + 1) = f
    induction f generalizing a b c with
    | zero => exact Or.inl rfl
    | succ f ih =>
      cases a with
      | nil => exact aggrAssertSameList_ok_01 b c
      | cons x ar =>
        cases b with
        | nil => exact aggrAssertSameList_ok_01 (.cons x ar) c
        | cons y br =>
          cases c with
          | nil => exact Or.inl rfl
          | cons o or_ =>
            unfold aggrAssertDisjointUnionFuel; dsimp only
            split
            · split
              · exact ih ar (.cons y br) or_
              · exact Or.inl rfl
            · split
              · exact Or.inl rfl
              · split
                · exact ih (.cons x ar) br or_
                · exact Or.inl rfl
  exact ⟨checkPreimageDigest_of_ne_zero hpre0, checkPreimageDigest_of_ne_zero hpre1,
    checkPreimageDigest_of_ne_zero hpreO, hpL1, hpR1, hpO1,
    hbaseLR.2.1, hbaseLR.2.2, hbaseLO.2.1, hbaseLO.2.2, hax1,
    htLS1, htRS1, htLA1, htRA1, htOS1, htOA1,
    (hdisj01 _ _).resolve_left (by simpa [beq_iff_eq] using hdL),
    (hdisj01 _ _).resolve_left (by simpa [beq_iff_eq] using hdR),
    (hdu01 _ _ _).resolve_left (by simpa [beq_iff_eq] using hdu), hdiff⟩

private theorem verifyShapePairStructural_extract {lk rk : Nat} {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hp : verifyShapePairStructural 1 lk rk ap allowedDigest outClaimDigest w = 1) :
    let cL := verifyChildDigestWithFloor 1 lk ap allowedDigest w.child0
    let cR := verifyChildDigestWithFloor 1 rk ap allowedDigest w.child1
    let pL := aggrParseCheckEnv w.child0Preimage
    let pR := aggrParseCheckEnv w.child1Preimage
    let pO := aggrParseCheckEnv w.outputBytes
    packDigest (blake3HashBytes w.child0Preimage) = cL.digest ∧
    packDigest (blake3HashBytes w.child1Preimage) = cR.digest ∧
    packDigest (blake3HashBytes w.outputBytes) = outClaimDigest ∧
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    pL.ctx.binding = pR.ctx.binding ∧ pL.ctx.validator = pR.ctx.validator ∧
    pL.ctx.binding = pO.ctx.binding ∧ pL.ctx.validator = pO.ctx.validator ∧
    aggrAssertAxiomsMerge pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
      w.leftAxTreeBytes w.rightAxTreeBytes w.outAxTreeBytes = 1 ∧
    pL.root ≠ pR.root ∧ pO.root = aggrNodeHash pL.root pR.root ∧
    (aggrCheckOptionalTree pL.assumptions w.leftAsmTreeBytes).ok = 1 ∧
    (aggrCheckOptionalTree pR.assumptions w.rightAsmTreeBytes).ok = 1 ∧
    (aggrCheckOptionalTree pO.assumptions w.outAsmTreeBytes).ok = 1 ∧
    aggrAssertStructuralDifference
      (aggrCheckOptionalTree pL.assumptions w.leftAsmTreeBytes).val
      (aggrCheckOptionalTree pR.assumptions w.rightAsmTreeBytes).val
      pL.root pR.root
      (aggrCheckOptionalTree pO.assumptions w.outAsmTreeBytes).val w.structuralPaths = 1 := by
  dsimp only
  unfold verifyShapePairStructural at hp
  generalize hcL : verifyChildDigestWithFloor 1 lk ap allowedDigest w.child0 = cL at hp ⊢
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hcR : verifyChildDigestWithFloor 1 rk ap allowedDigest w.child1 = cR at hp ⊢
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpre0, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpre1, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpreO, hp⟩ := ite_nat_eq_one_right hp
  generalize hpL : aggrParseCheckEnv w.child0Preimage = pL at hp ⊢
  generalize hpR : aggrParseCheckEnv w.child1Preimage = pR at hp ⊢
  generalize hpO : aggrParseCheckEnv w.outputBytes = pO at hp ⊢
  obtain ⟨hpok, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hsLR, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hsLO, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hax, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hne, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hnode, hp⟩ := ite_nat_eq_one_right hp
  generalize htLA : aggrCheckOptionalTree pL.assumptions w.leftAsmTreeBytes = tLA at hp ⊢
  generalize htRA : aggrCheckOptionalTree pR.assumptions w.rightAsmTreeBytes = tRA at hp ⊢
  generalize htOA : aggrCheckOptionalTree pO.assumptions w.outAsmTreeBytes = tOA at hp ⊢
  obtain ⟨htok, hdiff⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpLR, hpO0⟩ := nat_mul_ne_zero_left hpok
  obtain ⟨hpL0, hpR0⟩ := Nat.mul_ne_zero_iff.mp hpLR
  have hpL1 : pL.ok = 1 := by rw [← hpL]; exact (aggrParseCheckEnv_ok_01 _).resolve_left (by rw [hpL]; exact hpL0)
  have hpR1 : pR.ok = 1 := by rw [← hpR]; exact (aggrParseCheckEnv_ok_01 _).resolve_left (by rw [hpR]; exact hpR0)
  have hpO1 : pO.ok = 1 := by rw [← hpO]; exact (aggrParseCheckEnv_ok_01 _).resolve_left (by rw [hpO]; exact hpO0)
  have hbaseLR := aggrAssertSameContextBase_sound hsLR
  have hbaseLO := aggrAssertSameContextBase_sound hsLO
  have hax1 := (aggrAssertAxiomsMerge_ok_01 _ _ _ _ _ _).resolve_left (by simpa [beq_iff_eq] using hax)
  have hne' : pL.root ≠ pR.root := fun h => hne (by simp [(digestBytesEq_eq_one_iff _ _).mpr h])
  have hnode' : pO.root = aggrNodeHash pL.root pR.root :=
    (digestBytesEq_eq_one_iff _ _).mp ((digestBytesEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hnode))
  obtain ⟨ht2, htOA0⟩ := nat_mul_ne_zero_left htok
  obtain ⟨htLA0, htRA0⟩ := Nat.mul_ne_zero_iff.mp ht2
  have htLA1 : tLA.ok = 1 := by rw [← htLA]; exact (aggrCheckOptionalTree_ok_01 _ _).resolve_left (by rw [htLA]; exact htLA0)
  have htRA1 : tRA.ok = 1 := by rw [← htRA]; exact (aggrCheckOptionalTree_ok_01 _ _).resolve_left (by rw [htRA]; exact htRA0)
  have htOA1 : tOA.ok = 1 := by rw [← htOA]; exact (aggrCheckOptionalTree_ok_01 _ _).resolve_left (by rw [htOA]; exact htOA0)
  exact ⟨checkPreimageDigest_of_ne_zero hpre0, checkPreimageDigest_of_ne_zero hpre1,
    checkPreimageDigest_of_ne_zero hpreO, hpL1, hpR1, hpO1,
    hbaseLR.2.1, hbaseLR.2.2, hbaseLO.2.1, hbaseLO.2.2, hax1, hne', hnode',
    htLA1, htRA1, htOA1, hdiff⟩

private theorem verifyShapeRangeLeaf_preimage {ap : AllowedParams}
    {outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hok : verifyShapeRangeLeaf 1 ap outClaimDigest w = 1) :
    packDigest (blake3HashBytes w.outputBytes) = outClaimDigest ∧
    (aggrParseRange w.outputBytes).ok = 1 := by
  unfold verifyShapeRangeLeaf at hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  generalize hpSys : readSystem w.rangeVkBytes = pSys at hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨hpre, hok⟩ := ite_nat_eq_one_right hok
  generalize hpRng : aggrParseRange w.outputBytes = pRng at hok
  obtain ⟨hrng, _⟩ := ite_nat_eq_one_right hok
  have hrng' : (aggrParseRange w.outputBytes).ok ≠ 0 := by
    rw [hpRng]; simpa [beq_iff_eq] using hrng
  exact ⟨checkPreimageDigest_of_ne_zero hpre,
    by rw [← hpRng]; exact (aggrParseRange_ok_01 _).resolve_left hrng'⟩

private theorem verifyShapeRangeJoin_extract {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hp : verifyShapeRangeJoin 1 ap allowedDigest outClaimDigest w = 1) :
    let cL := verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0
    let cR := verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1
    let pL := aggrParseRange w.child0Preimage
    let pR := aggrParseRange w.child1Preimage
    let pO := aggrParseRange w.outputBytes
    packDigest (blake3HashBytes w.child0Preimage) = cL.digest ∧
    packDigest (blake3HashBytes w.child1Preimage) = cR.digest ∧
    packDigest (blake3HashBytes w.outputBytes) = outClaimDigest ∧
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    pL.batchDigest = pR.batchDigest ∧ pO.batchDigest = pL.batchDigest ∧
    glValBytes pL.hi = glValBytes pR.lo ∧
    glValBytes pO.lo = glValBytes pL.lo ∧
    glValBytes pO.hi = glValBytes pR.hi ∧
    extGlToK pL.residual + extGlToK pR.residual = extGlToK pO.residual := by
  dsimp only
  unfold verifyShapeRangeJoin at hp
  generalize hcL : verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0 = cL at hp ⊢
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hcR : verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1 = cR at hp ⊢
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpre0, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpre1, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpreO, hp⟩ := ite_nat_eq_one_right hp
  generalize hpL : aggrParseRange w.child0Preimage = pL at hp ⊢
  generalize hpR : aggrParseRange w.child1Preimage = pR at hp ⊢
  generalize hpO : aggrParseRange w.outputBytes = pO at hp ⊢
  obtain ⟨hpok, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hbdLR, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hbdOL, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hmid, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hlo, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hhi, hres⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpLR, hpO0⟩ := nat_mul_ne_zero_left hpok
  obtain ⟨hpL0, hpR0⟩ := Nat.mul_ne_zero_iff.mp hpLR
  have hpL1 : pL.ok = 1 := by rw [← hpL]; exact (aggrParseRange_ok_01 _).resolve_left (by rw [hpL]; exact hpL0)
  have hpR1 : pR.ok = 1 := by rw [← hpR]; exact (aggrParseRange_ok_01 _).resolve_left (by rw [hpR]; exact hpR0)
  have hpO1 : pO.ok = 1 := by rw [← hpO]; exact (aggrParseRange_ok_01 _).resolve_left (by rw [hpO]; exact hpO0)
  exact ⟨checkPreimageDigest_of_ne_zero hpre0, checkPreimageDigest_of_ne_zero hpre1,
    checkPreimageDigest_of_ne_zero hpreO, hpL1, hpR1, hpO1,
    (digestBytesEq_eq_one_iff _ _).mp ((digestBytesEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hbdLR)),
    (digestBytesEq_eq_one_iff _ _).mp ((digestBytesEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hbdOL)),
    by simpa [bne_iff_ne] using hmid, by simpa [bne_iff_ne] using hlo, by simpa [bne_iff_ne] using hhi,
    by rw [← extGlToK_add]; exact (extGlToK_eq_iff _ _).mp hres⟩

private theorem verifyShapeRangeRoot_extract {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hp : verifyShapeRangeRoot 1 ap allowedDigest outClaimDigest w = 1) :
    let c0 := verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0
    let pRng := aggrParseRange w.child0Preimage
    let pSys := readSystem w.rangeVkBytes
    let pPre := aggrCheckPreamble pRng.batchDigest pSys.val.params.pinning w.rangePreambleBytes
    let bfs := batchChallenges pSys.val pPre.headers pPre.messages pPre.pinned
    packDigest (blake3HashBytes w.child0Preimage) = c0.digest ∧
    pRng.ok = 1 ∧
    glValBytes pRng.lo = 0 ∧
    glValBytes pRng.hi = shardHeaderListLen pPre.headers ∧
    extGlToK (messagesAcc extZero pPre.messages bfs.lch bfs.fch).lastAcc +
      extGlToK pRng.residual = (0 : Ix.Cert.MultiStark.K) := by
  dsimp only
  unfold verifyShapeRangeRoot at hp
  generalize hc0 : verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0 = c0 at hp ⊢
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpre0, hp⟩ := ite_nat_eq_one_right hp
  generalize hpRng : aggrParseRange w.child0Preimage = pRng at hp ⊢
  obtain ⟨hrng, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hpSys : readSystem w.rangeVkBytes = pSys at hp ⊢
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hpPre : aggrCheckPreamble pRng.batchDigest pSys.val.params.pinning w.rangePreambleBytes = pPre at hp ⊢
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hbounds, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hbfs : batchChallenges pSys.val pPre.headers pPre.messages pPre.pinned = bfs at hp ⊢
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize htot : messagesAcc pRng.residual pPre.messages bfs.lch bfs.fch = total at hp
  obtain ⟨htotOk, _⟩ := ite_nat_eq_one_right hp
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hbounds
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at htotOk
  have hma01 : ∀ acc ms l f, (messagesAcc acc ms l f).ok = 0 ∨ (messagesAcc acc ms l f).ok = 1 := by
    intro acc ms l f; induction ms generalizing acc with
    | nil => exact Or.inr rfl
    | cons _ _ ih =>
      unfold messagesAcc; dsimp only
      split
      · exact Or.inl rfl
      · exact ih _
  have htot1 : (messagesAcc pRng.residual pPre.messages bfs.lch bfs.fch).ok = 1 :=
    (hma01 _ _ _ _).resolve_left (by rw [htot]; exact htotOk.1)
  have hiz01 : ∀ e, extIsZero e = 0 ∨ extIsZero e = 1 := fun e => by
    have hgl : ∀ x, glIsZero x = 0 ∨ glIsZero x = 1 := fun x => by unfold glIsZero; split <;> simp
    unfold extIsZero
    rcases hgl e.c0 with h0 | h0 <;> rcases hgl e.c1 with h1 | h1 <;> simp [h0, h1]
    exact hgl e.c2
  have hiz1 : extIsZero total.lastAcc = 1 := (hiz01 _).resolve_left htotOk.2
  have hadd := (messagesAcc_add_spec pRng.residual pPre.messages bfs.lch bfs.fch).2 htot1
  rw [htot] at hadd
  have hzero : extGlToK total.lastAcc = 0 := (extGlToK_isZero_iff _).mp hiz1
  have hrng1 : pRng.ok = 1 := by
    have hrng' : (aggrParseRange w.child0Preimage).ok ≠ 0 := by
      rw [hpRng]; simpa [beq_iff_eq] using hrng
    rw [← hpRng]; exact (aggrParseRange_ok_01 _).resolve_left hrng'
  exact ⟨checkPreimageDigest_of_ne_zero hpre0, hrng1, hbounds.1, hbounds.2, hadd.symm.trans hzero⟩

private theorem verifyShapeDischargeBinding_extract {k : Nat} {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hp : verifyShapeDischargeBinding 1 k ap allowedDigest outClaimDigest w = 1) :
    let c0 := verifyChildDigestWithFloor 1 k ap allowedDigest w.child0
    let cB := verifyChildDigestWithFloor 1 0 ap allowedDigest w.child1
    let pC := aggrParseCheckEnv w.child0Preimage
    let pB := aggrParseBinding w.child1Preimage
    let pO := aggrParseCheckEnv w.outputBytes
    packDigest (blake3HashBytes w.child0Preimage) = c0.digest ∧
    packDigest (blake3HashBytes w.child1Preimage) = cB.digest ∧
    packDigest (blake3HashBytes w.outputBytes) = outClaimDigest ∧
    pC.ok = 1 ∧ pB.ok = 1 ∧ pO.ok = 1 ∧
    pC.ctx.validator = 4 ∧ pO.ctx.validator = 3 ∧
    pC.ctx.binding = pB.binding ∧ pC.ctx.binding = pO.ctx.binding ∧
    pC.ctx.axioms = pO.ctx.axioms ∧ pC.root = pO.root ∧ pC.assumptions = pO.assumptions := by
  dsimp only
  unfold verifyShapeDischargeBinding at hp
  generalize hc0 : verifyChildDigestWithFloor 1 k ap allowedDigest w.child0 = c0 at hp ⊢
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hcB : verifyChildDigestWithFloor 1 0 ap allowedDigest w.child1 = cB at hp ⊢
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpre0, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpre1, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpreO, hp⟩ := ite_nat_eq_one_right hp
  generalize hpC : aggrParseCheckEnv w.child0Preimage = pC at hp ⊢
  obtain ⟨hpCok, hp⟩ := ite_nat_eq_one_right hp
  generalize hpB : aggrParseBinding w.child1Preimage = pB at hp ⊢
  obtain ⟨hpBok, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hbind, hp⟩ := ite_nat_eq_one_right hp
  generalize hpO : aggrParseCheckEnv w.outputBytes = pO at hp ⊢
  obtain ⟨hpOok, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hsame, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hroot, hasm⟩ := ite_nat_eq_one_right hp
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_not] at hpCok hbind
  have hpC1 : pC.ok = 1 := by rw [← hpC]; exact (aggrParseCheckEnv_ok_01 _).resolve_left (by rw [hpC]; exact hpCok.1)
  have hpB1 : pB.ok = 1 := by rw [← hpB]; exact (aggrParseBinding_ok_01 _).resolve_left (by rw [hpB]; simpa [beq_iff_eq] using hpBok)
  have hpO1 : pO.ok = 1 := by rw [← hpO]; exact (aggrParseCheckEnv_ok_01 _).resolve_left (by rw [hpO]; simpa [beq_iff_eq] using hpOok)
  have hsc := aggrAssertSameContext_sound hsame
  have hcb : pC.ctx.binding = pB.binding :=
    (digestBytesEq_eq_one_iff _ _).mp ((digestBytesEq_zero_or_one _ _).resolve_left hbind.2)
  have hrt : pC.root = pO.root :=
    (digestBytesEq_eq_one_iff _ _).mp ((digestBytesEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hroot))
  exact ⟨checkPreimageDigest_of_ne_zero hpre0, checkPreimageDigest_of_ne_zero hpre1,
    checkPreimageDigest_of_ne_zero hpreO, hpC1, hpB1, hpO1,
    hpCok.2, hsc.2.2.1.symm, hcb, hsc.2.1, hsc.2.2.2, hrt, (optAddrEq_eq_one_iff _ _).mp hasm⟩

private theorem verifyShapeCrossBinding_extract {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hp : verifyShapeCrossBinding 1 ap allowedDigest outClaimDigest w = 1) :
    let cL := verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0
    let cR := verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1
    let pL := aggrParseCheckEnv w.child0Preimage
    let pR := aggrParseCheckEnv w.child1Preimage
    let pO := aggrParseCheckEnv w.outputBytes
    let clsL := aggrContextClass pL.ctx w.extraPreimage0
    let clsR := aggrContextClass pR.ctx w.extraPreimage1
    packDigest (blake3HashBytes w.child0Preimage) = cL.digest ∧
    packDigest (blake3HashBytes w.child1Preimage) = cR.digest ∧
    packDigest (blake3HashBytes w.outputBytes) = outClaimDigest ∧
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    clsL.ok = 1 ∧ clsR.ok = 1 ∧
    clsL.cls = pO.ctx.binding ∧ clsR.cls = pO.ctx.binding ∧
    pO.ctx.validator = 5 ∧
    aggrAssertAxiomsMerge pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
      w.leftAxTreeBytes w.rightAxTreeBytes w.outAxTreeBytes = 1 ∧
    pL.root ≠ pR.root ∧ pO.root = aggrNodeHash pL.root pR.root ∧
    (aggrCheckOptionalTree pL.assumptions w.leftAsmTreeBytes).ok = 1 ∧
    (aggrCheckOptionalTree pR.assumptions w.rightAsmTreeBytes).ok = 1 ∧
    (aggrCheckOptionalTree pO.assumptions w.outAsmTreeBytes).ok = 1 ∧
    aggrAssertStructuralDifference
      (aggrCheckOptionalTree pL.assumptions w.leftAsmTreeBytes).val
      (aggrCheckOptionalTree pR.assumptions w.rightAsmTreeBytes).val
      pL.root pR.root
      (aggrCheckOptionalTree pO.assumptions w.outAsmTreeBytes).val w.structuralPaths = 1 := by
  dsimp only
  unfold verifyShapeCrossBinding at hp
  generalize hcL : verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0 = cL at hp ⊢
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hcR : verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1 = cR at hp ⊢
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpre0, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpre1, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpreO, hp⟩ := ite_nat_eq_one_right hp
  generalize hpL : aggrParseCheckEnv w.child0Preimage = pL at hp ⊢
  generalize hpR : aggrParseCheckEnv w.child1Preimage = pR at hp ⊢
  generalize hpO : aggrParseCheckEnv w.outputBytes = pO at hp ⊢
  obtain ⟨hpok, hp⟩ := ite_nat_eq_one_right hp
  generalize hclsL : aggrContextClass pL.ctx w.extraPreimage0 = clsL at hp ⊢
  generalize hclsR : aggrContextClass pR.ctx w.extraPreimage1 = clsR at hp ⊢
  obtain ⟨hclsOk, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hclsEq, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hsL, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hsR, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hax, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hne, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hnode, hp⟩ := ite_nat_eq_one_right hp
  generalize htLA : aggrCheckOptionalTree pL.assumptions w.leftAsmTreeBytes = tLA at hp ⊢
  generalize htRA : aggrCheckOptionalTree pR.assumptions w.rightAsmTreeBytes = tRA at hp ⊢
  generalize htOA : aggrCheckOptionalTree pO.assumptions w.outAsmTreeBytes = tOA at hp ⊢
  obtain ⟨htok, hdiff⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpLR, hpO0⟩ := nat_mul_ne_zero_left hpok
  obtain ⟨hpL0, hpR0⟩ := Nat.mul_ne_zero_iff.mp hpLR
  have hpL1 : pL.ok = 1 := by rw [← hpL]; exact (aggrParseCheckEnv_ok_01 _).resolve_left (by rw [hpL]; exact hpL0)
  have hpR1 : pR.ok = 1 := by rw [← hpR]; exact (aggrParseCheckEnv_ok_01 _).resolve_left (by rw [hpR]; exact hpR0)
  have hpO1 : pO.ok = 1 := by rw [← hpO]; exact (aggrParseCheckEnv_ok_01 _).resolve_left (by rw [hpO]; exact hpO0)
  obtain ⟨hclsL0, hclsR0⟩ := nat_mul_ne_zero_left hclsOk
  have hclsL1 : clsL.ok = 1 := by rw [← hclsL]; exact (aggrContextClass_ok_01 _ _).resolve_left (by rw [hclsL]; exact hclsL0)
  have hclsR1 : clsR.ok = 1 := by rw [← hclsR]; exact (aggrContextClass_ok_01 _ _).resolve_left (by rw [hclsR]; exact hclsR0)
  have hbaseL := aggrAssertSameContextBase_sound hsL
  have hbaseR := aggrAssertSameContextBase_sound hsR
  have hax1 := (aggrAssertAxiomsMerge_ok_01 _ _ _ _ _ _).resolve_left (by simpa [beq_iff_eq] using hax)
  have hne' : pL.root ≠ pR.root := fun h => hne (by simp [(digestBytesEq_eq_one_iff _ _).mpr h])
  have hnode' : pO.root = aggrNodeHash pL.root pR.root :=
    (digestBytesEq_eq_one_iff _ _).mp ((digestBytesEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hnode))
  obtain ⟨ht2, htOA0⟩ := nat_mul_ne_zero_left htok
  obtain ⟨htLA0, htRA0⟩ := Nat.mul_ne_zero_iff.mp ht2
  have htLA1 : tLA.ok = 1 := by rw [← htLA]; exact (aggrCheckOptionalTree_ok_01 _ _).resolve_left (by rw [htLA]; exact htLA0)
  have htRA1 : tRA.ok = 1 := by rw [← htRA]; exact (aggrCheckOptionalTree_ok_01 _ _).resolve_left (by rw [htRA]; exact htRA0)
  have htOA1 : tOA.ok = 1 := by rw [← htOA]; exact (aggrCheckOptionalTree_ok_01 _ _).resolve_left (by rw [htOA]; exact htOA0)
  exact ⟨checkPreimageDigest_of_ne_zero hpre0, checkPreimageDigest_of_ne_zero hpre1,
    checkPreimageDigest_of_ne_zero hpreO, hpL1, hpR1, hpO1, hclsL1, hclsR1,
    hbaseL.2.1, hbaseR.2.1, hbaseL.2.2.symm, hax1, hne', hnode', htLA1, htRA1, htOA1, hdiff⟩

private theorem aggrContextClass_cases {ctx : CheckEnvCtx} {bs : ByteList}
    (hok : (aggrContextClass ctx bs).ok = 1) :
    (ctx.validator = 5 ∧ (aggrContextClass ctx bs).cls = ctx.binding) ∨
    (ctx.validator = 3 ∧ (aggrBindingClass ctx.binding bs).ok = 1 ∧
      (aggrContextClass ctx bs).cls = (aggrBindingClass ctx.binding bs).cls) := by
  unfold aggrContextClass at hok ⊢
  split at hok
  · rename_i h5
    rw [ite_eq_left h5]
    exact Or.inl ⟨by simpa [beq_iff_eq] using h5, rfl⟩
  · rename_i h5
    rw [ite_eq_right h5]
    split at hok
    · rename_i h3
      rw [ite_eq_left h3]
      exact Or.inr ⟨by simpa [beq_iff_eq] using h3, hok, rfl⟩
    · cases hok

private theorem aggrCatalogPart_extract {dig : Digest32Words} {pre tree : ByteList}
    (hok : (aggrCatalogPart dig pre tree).ok = 1) :
    packDigest (blake3HashBytes pre) = dig ∧
    ValidDigestList (aggrCatalogPart dig pre tree).val ∧
    (((aggrParseCheckEnv pre).ok = 1 ∧
      ((aggrParseCheckEnv pre).ctx.validator = 3 ∨ (aggrParseCheckEnv pre).ctx.validator = 5) ∧
      (aggrParseCheckEnv pre).assumptions = .none ∧
      (aggrCatalogPart dig pre tree).val = .cons (bytesToAddr pre) .nil) ∨
     ((aggrParseCatalog pre).ok = 1 ∧
      (aggrCheckCanonicalTree (aggrParseCatalog pre).members tree).ok = 1 ∧
      (aggrCatalogPart dig pre tree).val =
        (aggrCheckCanonicalTree (aggrParseCatalog pre).members tree).val)) := by
  unfold aggrCatalogPart at hok ⊢
  dsimp only at hok ⊢
  split at hok; · cases hok
  rename_i hpre; rw [ite_eq_right hpre]
  split at hok; · cases hok
  rename_i hrt; rw [ite_eq_right hrt]
  refine ⟨checkPreimageDigest_of_ne_zero hpre, ?_⟩
  split at hok
  · rename_i h229; rw [ite_eq_left h229]
    split at hok; · cases hok
    rename_i hpCok; rw [ite_eq_right hpCok]
    split at hok; · cases hok
    rename_i hval; rw [ite_eq_right hval]
    split at hok; · cases hok
    rename_i hasm; rw [ite_eq_right hasm]
    have hpC1 : (aggrParseCheckEnv pre).ok = 1 :=
      (aggrParseCheckEnv_ok_01 pre).resolve_left (by simpa [beq_iff_eq] using hpCok)
    have hval35 : (aggrParseCheckEnv pre).ctx.validator = 3 ∨ (aggrParseCheckEnv pre).ctx.validator = 5 := by
      simp only [Bool.and_eq_true, bne_iff_ne, not_and] at hval
      by_cases h3 : (aggrParseCheckEnv pre).ctx.validator = 3; · exact Or.inl h3
      exact Or.inr (by_contra fun h5 => hval h3 h5)
    have hasmNone : (aggrParseCheckEnv pre).assumptions = .none :=
      (optAddrEq_eq_one_iff _ _).mp ((optAddrEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hasm))
    exact ⟨⟨validDigestBytes_bytesToAddr pre, trivial⟩, Or.inl ⟨hpC1, hval35, hasmNone, rfl⟩⟩
  · rename_i h229; rw [ite_eq_right h229]
    split at hok; · cases hok
    rename_i hpCatOk; rw [ite_eq_right hpCatOk]
    have hpCat1 : (aggrParseCatalog pre).ok = 1 :=
      (aggrParseCatalog_ok_01 pre).resolve_left (by simpa [beq_iff_eq] using hpCatOk)
    have hvalid := (aggrCheckCanonicalTree_sound (aggrParseCatalog pre).members tree hok).2.1
    exact ⟨hvalid, Or.inr ⟨hpCat1, hok, rfl⟩⟩

private theorem verifyShapeCatalogJoin_extract {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hp : verifyShapeCatalogJoin 1 ap allowedDigest outClaimDigest w = 1) :
    let cL := verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0
    let cR := verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1
    let left := aggrCatalogPart cL.digest w.child0Preimage w.leftSubjTreeBytes
    let right := aggrCatalogPart cR.digest w.child1Preimage w.rightSubjTreeBytes
    let pOut := aggrParseCatalog w.outputBytes
    let outTree := aggrCheckCanonicalTree pOut.members w.outSubjTreeBytes
    left.ok = 1 ∧ right.ok = 1 ∧
    packDigest (blake3HashBytes w.outputBytes) = outClaimDigest ∧
    pOut.ok = 1 ∧ outTree.ok = 1 ∧
    aggrAssertUnion left.val right.val outTree.val = 1 := by
  dsimp only
  unfold verifyShapeCatalogJoin at hp
  generalize hcL : verifyChildDigestWithFloor 1 1 ap allowedDigest w.child0 = cL at hp ⊢
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hcR : verifyChildDigestWithFloor 1 1 ap allowedDigest w.child1 = cR at hp ⊢
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hL : aggrCatalogPart cL.digest w.child0Preimage w.leftSubjTreeBytes = left at hp ⊢
  generalize hR : aggrCatalogPart cR.digest w.child1Preimage w.rightSubjTreeBytes = right at hp ⊢
  obtain ⟨hlrok, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpreO, hp⟩ := ite_nat_eq_one_right hp
  generalize hpOut : aggrParseCatalog w.outputBytes = pOut at hp ⊢
  obtain ⟨hpOutOk, hp⟩ := ite_nat_eq_one_right hp
  generalize hOT : aggrCheckCanonicalTree pOut.members w.outSubjTreeBytes = outTree at hp ⊢
  obtain ⟨hOTok, hun⟩ := ite_nat_eq_one_right hp
  obtain ⟨hL0, hR0⟩ := nat_mul_ne_zero_left hlrok
  have hL1 : left.ok = 1 := by rw [← hL]; exact (aggrCatalogPart_ok_01 _ _ _).resolve_left (by rw [hL]; exact hL0)
  have hR1 : right.ok = 1 := by rw [← hR]; exact (aggrCatalogPart_ok_01 _ _ _).resolve_left (by rw [hR]; exact hR0)
  have hpOut1 : pOut.ok = 1 := by rw [← hpOut]; exact (aggrParseCatalog_ok_01 _).resolve_left (by rw [hpOut]; simpa [beq_iff_eq] using hpOutOk)
  have hOT1 : outTree.ok = 1 := by rw [← hOT]; exact (aggrCheckCanonicalTree_ok_01 _ _).resolve_left (by rw [hOT]; simpa [beq_iff_eq] using hOTok)
  exact ⟨hL1, hR1, checkPreimageDigest_of_ne_zero hpreO, hpOut1, hOT1, hun⟩

private theorem aggrVerifyBridgeCert_extract {bSpec bBind certConst : DigestBytes}
    {ap : AllowedParams} {allowedDigest : Digest32Words} {w : AggrStepWitness}
    (hok : aggrVerifyBridgeCert 1 bSpec bBind certConst ap allowedDigest w = 1) :
    PureVerifiedChild w.child1 := by
  unfold aggrVerifyBridgeCert at hok
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  generalize hcC : verifyChildDigestWithFloor 1 w.auxKind0 ap allowedDigest w.child1 = cCert at hok
  obtain ⟨hc0, _⟩ := ite_nat_eq_one_right hok
  have hc1 := (verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hcC]; simpa [beq_iff_eq] using hc0)
  exact (verifyChildDigest_sound hc1).child

private theorem verifyShapeDynamicLink_extract {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hp : verifyShapeDynamicLink 1 ap allowedDigest outClaimDigest w = 1) :
    let pDL := aggrParseDynamicLink w.outputBytes
    packDigest (blake3HashBytes w.outputBytes) = outClaimDigest ∧
    pDL.ok = 1 ∧
    pDL.vkDigest = bytesToAddr w.child0.vkBytes ∧
    (∀ bSpec bBind tgtConst codec certConst,
      pDL.bridge = .someBridge bSpec bBind tgtConst codec certConst →
      PureVerifiedChild w.child1) := by
  dsimp only
  unfold verifyShapeDynamicLink at hp
  generalize hext : bytesToAddr w.child0.vkBytes = extVkAddr at hp ⊢
  generalize hpSys : readSystem w.child0.vkBytes = pSys at hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hvc : verifyChildBatchWithFloor 1 w.child0 = vc at hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  generalize hoc : aggrOnlyClaim vc.val = oc at hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hpreO, hp⟩ := ite_nat_eq_one_right hp
  generalize hpDL : aggrParseDynamicLink w.outputBytes = pDL at hp ⊢
  obtain ⟨hpDLok, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨hvk, hp⟩ := ite_nat_eq_one_right hp
  obtain ⟨_, hp⟩ := ite_nat_eq_one_right hp
  have hpDL1 : pDL.ok = 1 := by
    rw [← hpDL]; exact (aggrParseDynamicLink_ok_01 _).resolve_left (by rw [hpDL]; simpa [beq_iff_eq] using hpDLok)
  have hvkEq : pDL.vkDigest = extVkAddr :=
    (digestBytesEq_eq_one_iff _ _).mp ((digestBytesEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hvk))
  refine ⟨checkPreimageDigest_of_ne_zero hpreO, hpDL1, hvkEq, ?_⟩
  intro bSpec bBind tgtConst codec certConst hbr
  rw [hbr] at hp
  obtain ⟨_, hcert⟩ := ite_nat_eq_one_right hp
  exact aggrVerifyBridgeCert_extract hcert

private theorem aggrVerifyEqCheckRecord_ok_01
    (constAddr binding leafLhs leafRhs leafTyp : DigestBytes)
    (bindingBytes recBytes : ByteList) :
    aggrVerifyEqCheckRecord constAddr binding leafLhs leafRhs leafTyp bindingBytes recBytes = 0 ∨
    aggrVerifyEqCheckRecord constAddr binding leafLhs leafRhs leafTyp bindingBytes recBytes = 1 := by
  unfold aggrVerifyEqCheckRecord
  generalize readU8 = fU8
  generalize readDigest = fDig
  dsimp only
  repeat apply ite_zero_or_one
  split <;> simp

private theorem verifyShapeDischargeEval_extract {ap : AllowedParams}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hok : verifyShapeDischargeEval 1 ap allowedDigest outClaimDigest w = 1) :
    let c0 := verifyChildDigestWithFloor 1 w.auxKind0 ap allowedDigest w.child0
    let c1 := verifyChildDigestWithFloor 1 w.auxKind1 ap allowedDigest w.child1
    let p0 := aggrParseEvalAssumed w.child0Preimage
    let pOut := aggrParseEvalDischargeOut w.outputBytes p0.tag p0.ctx.validator
    let tEval0 := aggrCheckCanonicalTree p0.evalRoot w.leftSubjTreeBytes
    let tEvalOut := aggrCheckOptionalTree pOut.evalOpt w.rightSubjTreeBytes
    let rem := aggrExtractRemovedLeaf tEval0.val tEvalOut.val
    let pLeaf := aggrParseEvalAssumption w.extraPreimage0
    (w.auxKind0 = 0 ∨ w.auxKind0 = 1) ∧
    (w.auxKind1 = 0 ∨ w.auxKind1 = 1) ∧
    ChildDigestAccepted w.auxKind0 ap allowedDigest w.child0 c0.digest ∧
    ChildDigestAccepted w.auxKind1 ap allowedDigest w.child1 c1.digest ∧
    packDigest (blake3HashBytes w.child0Preimage) = c0.digest ∧
    packDigest (blake3HashBytes w.child1Preimage) = c1.digest ∧
    packDigest (blake3HashBytes w.outputBytes) = outClaimDigest ∧
    p0.ok = 1 ∧ pOut.ok = 1 ∧
    p0.ctx.spec = pOut.ctx.spec ∧ p0.ctx.binding = pOut.ctx.binding ∧
    p0.target = pOut.target ∧ p0.assumptions = pOut.assumptions ∧
    tEval0.ok = 1 ∧ tEvalOut.ok = 1 ∧ rem.ok = 1 ∧
    packDigest (blake3HashBytes w.extraPreimage0) = packAddress rem.removed ∧
    pLeaf.ok = 1 ∧
    (((readU8 w.child1Preimage).val = 228 ∧
      let pC1 := aggrParseCheck w.child1Preimage
      pC1.ok = 1 ∧ pC1.ctx.validator = 3 ∧
      p0.ctx.spec = pC1.ctx.spec ∧ p0.ctx.binding = pC1.ctx.binding ∧
      pC1.assumptions = .none ∧
      aggrVerifyEqCheckRecord pC1.root p0.ctx.binding pLeaf.lhs pLeaf.rhs pLeaf.typ
        w.extraPreimage1 w.extraPreimage2 = 1 ∧
      p0.linked = pOut.linkedOpt ∧
      aggrAssertAxiomsMerge p0.ctx.axioms pC1.ctx.axioms pOut.ctx.axioms
        w.leftAxTreeBytes w.rightAxTreeBytes w.outAxTreeBytes = 1) ∨
     ((readU8 w.child1Preimage).val = 232 ∧ w.auxKind1 = 1 ∧
      let pDL := aggrParseDynamicLink w.child1Preimage
      pDL.ok = 1 ∧
      ∃ leafVk leafEntry dlSpec dlBind tgtConst codec certConst,
        pLeaf.circuit = .someCircuitRef leafVk leafEntry ∧
        pDL.bridge = .someBridge dlSpec dlBind tgtConst codec certConst ∧
        pDL.vkDigest = leafVk ∧ pDL.entryIdx = leafEntry ∧
        dlSpec = p0.ctx.spec ∧ dlBind = p0.ctx.binding ∧
        codec = u64BytesOfU32 1 ∧
        aggrAssertPackedAddrU64s pDL.pubInputs pLeaf.lhs = 1 ∧
        aggrAssertPackedAddrU64s pDL.pubOutputs pLeaf.rhs = 1 ∧
        aggrAssertLinkedMerge p0.linked
          (.some (aggrLinkedEntryAddr pDL.vkDigest pDL.entryIdx codec tgtConst certConst
            pLeaf.typ dlSpec dlBind))
          pOut.linkedOpt w.leftAsmTreeBytes w.rightAsmTreeBytes = 1 ∧
        aggrAssertAxiomsMerge p0.ctx.axioms .none pOut.ctx.axioms
          w.leftAxTreeBytes w.rightAxTreeBytes w.outAxTreeBytes = 1)) := by
  dsimp only
  unfold verifyShapeDischargeEval at hok
  obtain ⟨hk, hok⟩ := ite_nat_eq_one_right hok
  have hk0 : w.auxKind0 = 0 ∨ w.auxKind0 = 1 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, not_or, not_and] at hk
    by_cases h0 : w.auxKind0 = 0; · exact Or.inl h0
    · exact Or.inr (by_contra fun h1 => hk.1 h0 h1)
  have hk1 : w.auxKind1 = 0 ∨ w.auxKind1 = 1 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, not_or, not_and] at hk
    by_cases h0 : w.auxKind1 = 0; · exact Or.inl h0
    · exact Or.inr (by_contra fun h1 => hk.2 h0 h1)
  generalize hc0Def : verifyChildDigestWithFloor 1 w.auxKind0 ap allowedDigest w.child0 = c0 at hok ⊢
  obtain ⟨hc0_0, hok⟩ := ite_nat_eq_one_right hok
  generalize hc1Def : verifyChildDigestWithFloor 1 w.auxKind1 ap allowedDigest w.child1 = c1 at hok ⊢
  obtain ⟨hc1_0, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨hpre0, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨hpre1, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨hpreO, hok⟩ := ite_nat_eq_one_right hok
  generalize hp0Def : aggrParseEvalAssumed w.child0Preimage = p0 at hok ⊢
  obtain ⟨hp0_0, hok⟩ := ite_nat_eq_one_right hok
  generalize hpOutDef : aggrParseEvalDischargeOut w.outputBytes p0.tag p0.ctx.validator = pOut at hok ⊢
  obtain ⟨hpOut_0, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨hspec, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨hbind, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨htgt, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨hasm, hok⟩ := ite_nat_eq_one_right hok
  generalize ht0 : aggrCheckCanonicalTree p0.evalRoot w.leftSubjTreeBytes = tEval0 at hok ⊢
  generalize ht1 : aggrCheckOptionalTree pOut.evalOpt w.rightSubjTreeBytes = tEvalOut at hok ⊢
  obtain ⟨htok, hok⟩ := ite_nat_eq_one_right hok
  generalize hrem : aggrExtractRemovedLeaf tEval0.val tEvalOut.val = rem at hok ⊢
  obtain ⟨hrem0, hok⟩ := ite_nat_eq_one_right hok
  obtain ⟨hpreLeaf, hok⟩ := ite_nat_eq_one_right hok
  generalize hpLeaf : aggrParseEvalAssumption w.extraPreimage0 = pLeaf at hok ⊢
  obtain ⟨hpLeaf0, hok⟩ := ite_nat_eq_one_right hok
  generalize hrC1Def : readU8 w.child1Preimage = rC1Tag at hok ⊢
  obtain ⟨_, hok⟩ := ite_nat_eq_one_right hok
  have hc0_1 : (verifyChildDigestWithFloor 1 w.auxKind0 ap allowedDigest w.child0).ok = 1 :=
    (verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hc0Def]; simpa [beq_iff_eq] using hc0_0)
  have hc1_1 : (verifyChildDigestWithFloor 1 w.auxKind1 ap allowedDigest w.child1).ok = 1 :=
    (verifyChildDigest_ok_01 _ _ _ _).resolve_left (by rw [hc1Def]; simpa [beq_iff_eq] using hc1_0)
  have hp0_1 : p0.ok = 1 := by rw [← hp0Def]; exact (aggrParseEvalAssumed_ok_01 _).resolve_left (by rw [hp0Def]; simpa [beq_iff_eq] using hp0_0)
  have hpOut_1 : pOut.ok = 1 := by rw [← hpOutDef]; exact (aggrParseEvalDischargeOut_ok_01 _ _ _).resolve_left (by rw [hpOutDef]; simpa [beq_iff_eq] using hpOut_0)
  obtain ⟨ht0_0, ht1_0⟩ := nat_mul_ne_zero_left htok
  have ht0_1 : tEval0.ok = 1 := by rw [← ht0]; exact (aggrCheckCanonicalTree_ok_01 _ _).resolve_left (by rw [ht0]; exact ht0_0)
  have ht1_1 : tEvalOut.ok = 1 := by rw [← ht1]; exact (aggrCheckOptionalTree_ok_01 _ _).resolve_left (by rw [ht1]; exact ht1_0)
  have hrem1 : rem.ok = 1 := by rw [← hrem]; exact (aggrExtractRemovedLeaf_ok_01 _ _).resolve_left (by rw [hrem]; simpa [beq_iff_eq] using hrem0)
  have hpLeaf1 : pLeaf.ok = 1 := by rw [← hpLeaf]; exact (aggrParseEvalAssumption_ok_01 _).resolve_left (by rw [hpLeaf]; simpa [beq_iff_eq] using hpLeaf0)
  refine ⟨hk0, hk1,
    by rw [← hc0Def]; exact verifyChildDigest_sound hc0_1,
    by rw [← hc1Def]; exact verifyChildDigest_sound hc1_1,
    checkPreimageDigest_of_ne_zero hpre0, checkPreimageDigest_of_ne_zero hpre1,
    checkPreimageDigest_of_ne_zero hpreO, hp0_1, hpOut_1,
    (digestBytesEq_eq_one_iff _ _).mp ((digestBytesEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hspec)),
    (digestBytesEq_eq_one_iff _ _).mp ((digestBytesEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hbind)),
    (digestBytesEq_eq_one_iff _ _).mp ((digestBytesEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using htgt)),
    (optAddrEq_eq_one_iff _ _).mp ((optAddrEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hasm)),
    ht0_1, ht1_1, hrem1, checkPreimageDigest_of_ne_zero hpreLeaf, hpLeaf1, ?_⟩
  by_cases h228 : rC1Tag.val = 228
  · simp only [h228, beq_self_eq_true, ↓reduceIte] at hok
    generalize hpC1 : aggrParseCheck w.child1Preimage = pC1 at hok ⊢
    obtain ⟨hpC1_0, hok⟩ := ite_nat_eq_one_right hok
    obtain ⟨hv3, hok⟩ := ite_nat_eq_one_right hok
    obtain ⟨hsp1, hok⟩ := ite_nat_eq_one_right hok
    obtain ⟨hbd1, hok⟩ := ite_nat_eq_one_right hok
    obtain ⟨hasm1, hok⟩ := ite_nat_eq_one_right hok
    obtain ⟨heqRec, hok⟩ := ite_nat_eq_one_right hok
    obtain ⟨hlnk, hax⟩ := ite_nat_eq_one_right hok
    have hpC1_1 : pC1.ok = 1 := by rw [← hpC1]; exact (aggrParseCheck_ok_01 _).resolve_left (by rw [hpC1]; simpa [beq_iff_eq] using hpC1_0)
    have heqRec01 := aggrVerifyEqCheckRecord_ok_01 pC1.root p0.ctx.binding pLeaf.lhs pLeaf.rhs
      pLeaf.typ w.extraPreimage1 w.extraPreimage2
    have heqRec1 := heqRec01.resolve_left (by simpa [beq_iff_eq] using heqRec)
    have hlnk1 := (aggrAssertLinkedMerge_ok_01 _ _ _ _ _).resolve_left (by simpa [beq_iff_eq] using hlnk)
    exact Or.inl ⟨h228, hpC1_1, by simpa [bne_iff_ne] using hv3,
      (digestBytesEq_eq_one_iff _ _).mp ((digestBytesEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hsp1)),
      (digestBytesEq_eq_one_iff _ _).mp ((digestBytesEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hbd1)),
      (optAddrEq_eq_one_iff _ _).mp ((optAddrEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hasm1)),
      heqRec1, aggrAssertLinkedMerge_none_sound hlnk1, hax⟩
  · have h228f : (rC1Tag.val == 228) = false := beq_false_of_ne h228
    simp only [h228f, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h232 : rC1Tag.val = 232
    · simp only [h232, beq_self_eq_true, ↓reduceIte] at hok
      obtain ⟨hk1ne, hok⟩ := ite_nat_eq_one_right hok
      have hk1eq : w.auxKind1 = 1 := by simpa [bne_iff_ne] using hk1ne
      generalize hpDL : aggrParseDynamicLink w.child1Preimage = pDL at hok ⊢
      obtain ⟨hpDL0, hok⟩ := ite_nat_eq_one_right hok
      have hpDL1 : pDL.ok = 1 := by rw [← hpDL]; exact (aggrParseDynamicLink_ok_01 _).resolve_left (by rw [hpDL]; simpa [beq_iff_eq] using hpDL0)
      cases hcirc : pLeaf.circuit with
      | noCircuitRef => rw [hcirc] at hok; cases hok
      | someCircuitRef leafVk leafEntry =>
        rw [hcirc] at hok
        cases hbr : pDL.bridge with
        | noBridge => rw [hbr] at hok; cases hok
        | someBridge dlSpec dlBind tgtConst codec certConst =>
          rw [hbr] at hok; dsimp only at hok
          obtain ⟨hvk, hok⟩ := ite_nat_eq_one_right hok
          obtain ⟨hent, hok⟩ := ite_nat_eq_one_right hok
          obtain ⟨hsp, hok⟩ := ite_nat_eq_one_right hok
          obtain ⟨hbd, hok⟩ := ite_nat_eq_one_right hok
          obtain ⟨hcod, hok⟩ := ite_nat_eq_one_right hok
          obtain ⟨hpin, hok⟩ := ite_nat_eq_one_right hok
          obtain ⟨hpout, hok⟩ := ite_nat_eq_one_right hok
          obtain ⟨hlnk, hax⟩ := ite_nat_eq_one_right hok
          have hu64_01 : ∀ a b, u64BytesEq a b = 0 ∨ u64BytesEq a b = 1 := fun a b => by
            unfold u64BytesEq; split <;> simp
          have hu64_iff : ∀ a b, u64BytesEq a b = 1 ↔ a = b := fun a b => by
            cases a; cases b; unfold u64BytesEq; split
            · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
              rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
              subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; simp
            · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
              constructor
              · intro hc; cases hc
              · intro heq; injection heq with h0 h1 h2 h3 h4 h5 h6 h7
                exact absurd ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ h
          have hpack_01 : ∀ ws ad, aggrAssertPackedAddrU64s ws ad = 0 ∨ aggrAssertPackedAddrU64s ws ad = 1 := by
            intro ws ad; unfold aggrAssertPackedAddrU64s
            cases ws with
            | nil => exact Or.inl rfl
            | cons _ r1 => cases r1 with
              | nil => exact Or.inl rfl
              | cons _ r2 => cases r2 with
                | nil => exact Or.inl rfl
                | cons _ r3 => cases r3 with
                  | nil => exact Or.inl rfl
                  | cons _ r4 => cases r4 with
                    | nil => exact Or.inl rfl
                    | cons _ r5 => cases r5 with
                      | nil => exact Or.inl rfl
                      | cons _ r6 => cases r6 with
                        | nil => exact Or.inl rfl
                        | cons _ r7 => cases r7 with
                          | nil => exact Or.inl rfl
                          | cons _ r8 => cases r8 with
                            | cons _ _ => exact Or.inl rfl
                            | nil => dsimp only; split <;> simp
          exact Or.inr ⟨h232, hk1eq, hpDL1, leafVk, leafEntry, dlSpec, dlBind, tgtConst, codec, certConst,
            rfl, rfl,
            (digestBytesEq_eq_one_iff _ _).mp ((digestBytesEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hvk)),
            (hu64_iff _ _).mp ((hu64_01 _ _).resolve_left (by simpa [beq_iff_eq] using hent)),
            (digestBytesEq_eq_one_iff _ _).mp ((digestBytesEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hsp)),
            (digestBytesEq_eq_one_iff _ _).mp ((digestBytesEq_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hbd)),
            (hu64_iff _ _).mp ((hu64_01 _ _).resolve_left (by simpa [beq_iff_eq] using hcod)),
            (hpack_01 _ _).resolve_left (by simpa [beq_iff_eq] using hpin),
            (hpack_01 _ _).resolve_left (by simpa [beq_iff_eq] using hpout),
            (aggrAssertLinkedMerge_ok_01 _ _ _ _ _).resolve_left (by simpa [beq_iff_eq] using hlnk), hax⟩
    · have h232f : (rC1Tag.val == 232) = false := beq_false_of_ne h232
      simp only [h232f, Bool.false_eq_true, ↓reduceIte] at hok; cases hok

/-! ### Concrete 19-Shape Recursive Tree Builder (`buildPureAcceptedAggrTree`) & Headlines

The headlines below hold for every `ctx : AggrTreeBuildCtx`; nothing in the tree constructs one
(see `Refine/AggrTreePinned.lean` for what its fields assume). -/

/-- Base-leaf semantic fact for a non-recursive (`kind = 0`) IxVM child proof: ONLY the three
base-leaf judgments of `AggrDerivation19` (`LeafValid19`, `BindingValid`, `EvalValid`), with
no recursive constructors. -/
inductive IxvmLeafFact
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry) :
    _root_.Aggr.AggrNodeStmt _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry → Prop where
  | checkEnv {mode S A Ax EvalA} :
      _root_.Aggr.LeafValid19 sem mode S A Ax EvalA →
      IxvmLeafFact sem (.checkEnv mode S A Ax EvalA (fun _ => False))
  | bindingLeaf {b} :
      sem.BindingValid b →
      IxvmLeafFact sem (.bindingStmt b)
  | evalDischargerLeaf {b Ax e} :
      sem.EvalValid b Ax e →
      IxvmLeafFact sem (.evalDischargerStmt b Ax e)

private noncomputable def ixvmLeafFactToPureTree
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    {w : ChildProofWitness} {stmt}
    (hc : PureVerifiedChild w) (hf : IxvmLeafFact sem stmt) :
    { t : PureAcceptedAggrTree sem batchClaim stmt // ∀ x ∈ t.childWitnesses, x = w } :=
  Classical.choice (by
    cases hf with
    | checkEnv hL =>
      exact ⟨⟨.leaf hc hL, fun _ hx => by simpa [PureAcceptedAggrTree.childWitnesses] using hx⟩⟩
    | bindingLeaf hB =>
      exact ⟨⟨.bindingLeaf hc hB, fun _ hx => by simpa [PureAcceptedAggrTree.childWitnesses] using hx⟩⟩
    | evalDischargerLeaf hE =>
      exact ⟨⟨.evalDischargerLeaf hc hE, fun _ hx => by simpa [PureAcceptedAggrTree.childWitnesses] using hx⟩⟩)

/-- Semantic decoding maps from canonical serialized claims and Merkle roots checked by
`AggregatePure` into `Aggr.AggrNodeStmt` components. -/
structure AggrTreeDecoders where
  /-- Semantic statement attached to a claim digest `d : Digest32Words`. -/
  stmtOfDigest : Digest32Words →
    _root_.Aggr.AggrNodeStmt _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry
  /-- Subject/assumption/axiom address set committed by a Merkle root `r`. -/
  addrSet : DigestBytes → (_root_.Address → Prop)
  /-- Subject set of a Shape 18 claim (`tag = 228` or `229`). -/
  evalTargetSet : Nat → DigestBytes → (_root_.Address → Prop)
  /-- `EvalAssumption` set committed by a canonical `0xE2` Merkle root. -/
  evalSet : DigestBytes → (Ix.DynamicLink.EvalAssumption → Prop)
  /-- `LinkedCircuitEntry` set committed by a canonical `0xE2` Merkle root. -/
  linkedSet : DigestBytes → (Ix.DynamicLink.LinkedCircuitEntry → Prop)
  /-- Catalog member set committed by a catalog Merkle root. -/
  catalogSet : DigestBytes → ((_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) → Prop)
  /-- Range batch identifier for a batch preamble digest. -/
  batchIdOf : DigestBytes → Nat
  /-- Decode a parsed Shape 17 `DynamicLinkStatement`. -/
  dynLinkOf : ParseDynamicLinkOut → Ix.DynamicLink.DynamicLinkStatement
  /-- Decode an `EvalAssumption` leaf address. -/
  evalLeafOf : DigestBytes → Ix.DynamicLink.EvalAssumption
  /-- Decode a `LinkedCircuitEntry` leaf address. -/
  linkedEntryOf : DigestBytes → Ix.DynamicLink.LinkedCircuitEntry
  /-- Decode a catalog member claim address into `(binding, S, Ax)`. -/
  catalogMemberOf : DigestBytes → (_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop))

/-- Witness-local canonical Merkle-tree and structural-node commitment soundness for
`AggrTreeDecoders`, scoped to a finite preimage table `tbl : List ByteArray`.
Unlike an unbounded universal predicate over all `> 2^256` trees, `AggrTreeCommitments tbl dec`
is genuinely inhabitable over concrete `Address.blake3Pure` whenever `tbl` is collision-free and
does not hash a 33/65-byte Merkle preimage to `0^32`. -/
structure AggrTreeCommitments (tbl : List ByteArray) (dec : AggrTreeDecoders) : Prop where
  addrSet_canonical : ∀ {r bs}, (aggrCheckCanonicalTree r bs).ok = 1 →
    PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) tbl →
    ∀ x, dec.addrSet r x ↔ ∃ d, digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧ digestBytesToAddress d = x
  addrSet_nodeHash : ∀ {l r x}, aggrNodePreimage l r ∈ tbl →
    (dec.addrSet (aggrNodeHash l r) x ↔ dec.addrSet l x ∨ dec.addrSet r x)
  addrSet_merklePath : ∀ {r d}, aggrLeafPreimage d ∈ tbl →
    AggrMerklePathToOn tbl r (aggrLeafHash d) → dec.addrSet r (digestBytesToAddress d)
  evalSet_canonical : ∀ {r bs}, (aggrCheckCanonicalTree r bs).ok = 1 →
    PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) tbl →
    ∀ e, dec.evalSet r e ↔ ∃ d, digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧ dec.evalLeafOf d = e
  evalLeafOf_inj : ∀ {d₁ d₂}, ValidDigestBytes d₁ → ValidDigestBytes d₂ →
    HasEvalPreimageIn tbl d₁ → HasEvalPreimageIn tbl d₂ →
    dec.evalLeafOf d₁ = dec.evalLeafOf d₂ → d₁ = d₂
  linkedSet_leaf : ∀ e x, aggrLeafPreimage e ∈ tbl →
    (dec.linkedSet (aggrLeafHash e) x ↔ x = dec.linkedEntryOf e)
  linkedSet_canonical : ∀ {r bs}, (aggrCheckCanonicalTree r bs).ok = 1 →
    PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) tbl →
    ∀ x, dec.linkedSet r x ↔ ∃ d, digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧ dec.linkedEntryOf d = x
  catalogSet_canonical : ∀ {r bs}, (aggrCheckCanonicalTree r bs).ok = 1 →
    PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) tbl →
    ∀ m, dec.catalogSet r m ↔ ∃ d, digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧ dec.catalogMemberOf d = m
  catalogMemberOf_checkEnv : ∀ {bs}, (aggrParseCheckEnv bs).ok = 1 →
    byteListToByteArray bs ∈ tbl →
    let p := aggrParseCheckEnv bs
    dec.catalogMemberOf (bytesToAddr bs) =
      (digestBytesToAddress p.ctx.binding, dec.addrSet p.root, optAddrSet dec.addrSet p.ctx.axioms)

/-- Witness-local wire-format agreement for `dec.stmtOfDigest` on each pairwise-disjoint
serialized claim tag appearing in the finite preimage table `tbl`. -/
structure AggrTreeWireStmts (tbl : List ByteArray) (dec : AggrTreeDecoders) : Prop where
  stmt_checkEnv : ∀ {bs}, (aggrParseCheckEnv bs).ok = 1 →
    byteListToByteArray bs ∈ tbl →
    let p := aggrParseCheckEnv bs
    dec.stmtOfDigest (packDigest (blake3HashBytes bs)) =
      .checkEnv (checkEnvModeOf p.ctx.validator (digestBytesToAddress p.ctx.binding))
        (dec.addrSet p.root) (optAddrSet dec.addrSet p.assumptions) (optAddrSet dec.addrSet p.ctx.axioms)
        (fun _ => False) (fun _ => False)
  stmt_check : ∀ {bs}, (aggrParseCheck bs).ok = 1 →
    byteListToByteArray bs ∈ tbl →
    let p := aggrParseCheck bs
    dec.stmtOfDigest (packDigest (blake3HashBytes bs)) =
      .checkEnv (checkEnvModeOf p.ctx.validator (digestBytesToAddress p.ctx.binding))
        (fun x => x = digestBytesToAddress p.root) (optAddrSet dec.addrSet p.assumptions)
        (optAddrSet dec.addrSet p.ctx.axioms) (fun _ => False) (fun _ => False)
  stmt_range : ∀ {bs}, (aggrParseRange bs).ok = 1 →
    byteListToByteArray bs ∈ tbl →
    let p := aggrParseRange bs
    dec.stmtOfDigest (packDigest (blake3HashBytes bs)) =
      .rangeStmt (dec.batchIdOf p.batchDigest) (glValBytes p.lo) (glValBytes p.hi) (extGlToK p.residual)
  stmt_binding : ∀ {bs}, (aggrParseBinding bs).ok = 1 →
    byteListToByteArray bs ∈ tbl →
    let p := aggrParseBinding bs
    dec.stmtOfDigest (packDigest (blake3HashBytes bs)) =
      .bindingStmt (digestBytesToAddress p.binding)
  stmt_catalog : ∀ {bs}, (aggrParseCatalog bs).ok = 1 →
    byteListToByteArray bs ∈ tbl →
    let p := aggrParseCatalog bs
    dec.stmtOfDigest (packDigest (blake3HashBytes bs)) =
      .catalogStmt (dec.catalogSet p.members)
  stmt_dynamicLink : ∀ {bs}, (aggrParseDynamicLink bs).ok = 1 →
    byteListToByteArray bs ∈ tbl →
    let p := aggrParseDynamicLink bs
    dec.stmtOfDigest (packDigest (blake3HashBytes bs)) =
      .dynamicLinkStmt (dec.dynLinkOf p)
  stmt_evalAssumed : ∀ {bs}, (aggrParseEvalAssumed bs).ok = 1 →
    byteListToByteArray bs ∈ tbl →
    let p := aggrParseEvalAssumed bs
    dec.stmtOfDigest (packDigest (blake3HashBytes bs)) =
      .checkEnv (checkEnvModeOf p.ctx.validator (digestBytesToAddress p.ctx.binding))
        (dec.evalTargetSet p.tag p.target) (optAddrSet dec.addrSet p.assumptions)
        (optAddrSet dec.addrSet p.ctx.axioms) (dec.evalSet p.evalRoot) (optLinkedSet dec.linkedSet p.linked)
  stmt_evalDischargeOut : ∀ {bs t c0}, (aggrParseEvalDischargeOut bs t c0).ok = 1 →
    byteListToByteArray bs ∈ tbl →
    let p := aggrParseEvalDischargeOut bs t c0
    dec.stmtOfDigest (packDigest (blake3HashBytes bs)) =
      .checkEnv (checkEnvModeOf p.ctx.validator (digestBytesToAddress p.ctx.binding))
        (dec.evalTargetSet t p.target) (optAddrSet dec.addrSet p.assumptions)
        (optAddrSet dec.addrSet p.ctx.axioms) (optEvalSet dec.evalSet p.evalOpt)
        (optLinkedSet dec.linkedSet p.linkedOpt)

/-- Shard count read from a Shape 12 range-root witness preamble. -/
def rangeRootShardCount (w : AggrStepWitness) : Nat :=
  let pRng := aggrParseRange w.child0Preimage
  let pSys := readSystem w.rangeVkBytes
  let pPre := aggrCheckPreamble pRng.batchDigest pSys.val.params.pinning w.rangePreambleBytes
  shardHeaderListLen pPre.headers

/-- Initial message accumulator read from a Shape 12 range-root witness preamble. -/
def rangeRootMessagesAcc (w : AggrStepWitness) : Ix.Cert.MultiStark.K :=
  let pRng := aggrParseRange w.child0Preimage
  let pSys := readSystem w.rangeVkBytes
  let pPre := aggrCheckPreamble pRng.batchDigest pSys.val.params.pinning w.rangePreambleBytes
  let bfs := batchChallenges pSys.val pPre.headers pPre.messages pPre.pinned
  extGlToK (messagesAcc extZero pPre.messages bfs.lch bfs.fch).lastAcc

/-- Propositional base-leaf (`kind = 0`) soundness and range/external semantic links (never recursive `kind = 1`). -/
structure AggrTreeLeafProps
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (allowedDigest : Digest32Words) (tbl : List ByteArray) (dec : AggrTreeDecoders) : Prop where
  residualMonoid_eq : sem.residualMonoid = Ix.Cert.Aggr.kResidualMonoid
  ixvmLeaf_sound : ∀ {ap w dig},
    ChildDigestAccepted 0 ap allowedDigest w dig →
    IxvmLeafFact sem (dec.stmtOfDigest dig)
  eqCheck_to_evalValid : ∀ {binding constAddr remLeaf : DigestBytes} {Ax : _root_.Address → Prop}
    {leafBytes bindBytes recBytes : ByteList},
    let pLeaf := aggrParseEvalAssumption leafBytes
    byteListToByteArray leafBytes ∈ tbl →
    packDigest (blake3HashBytes leafBytes) = packAddress remLeaf →
    pLeaf.ok = 1 →
    aggrVerifyEqCheckRecord constAddr binding pLeaf.lhs pLeaf.rhs pLeaf.typ bindBytes recBytes = 1 →
    sem.Checked (digestBytesToAddress binding) Ax (fun _ => False) (fun _ => False)
      (digestBytesToAddress constAddr) →
    sem.EvalValid (digestBytesToAddress binding) Ax (dec.evalLeafOf remLeaf)
  rangeLeaf_residual : ∀ {ap outDig w},
    verifyShapeRangeLeaf 1 ap outDig w = 1 →
    let pRng := aggrParseRange w.outputBytes
    let lo := glValBytes pRng.lo
    let hi := glValBytes pRng.hi
    let rPrfs := readShardProofVecN (readCount w.rangeShardProofsBytes).rest (hi - lo)
    ∀ s, lo ≤ s → s < hi →
      sem.shardResidual (dec.batchIdOf pRng.batchDigest) s = shardProofResidualAt rPrfs.val lo s
  rangeRoot_batch : ∀ {ap outDig w},
    verifyShapeRangeRoot 1 ap allowedDigest outDig w = 1 →
    let bid := dec.batchIdOf (aggrParseRange w.child0Preimage).batchDigest
    sem.shardCount bid = rangeRootShardCount w ∧
    sem.messagesAcc bid = rangeRootMessagesAcc w ∧
    ∃ mode S A Ax EvalA,
      mode.isLinked = false ∧
      dec.stmtOfDigest outDig = .checkEnv mode S A Ax EvalA (fun _ => False) ∧
      batchClaim bid mode S A Ax EvalA
  bindingClass_sound : ∀ {binding bindingBytes},
    (aggrBindingClass binding bindingBytes).ok = 1 →
    sem.LiteralClassOf (digestBytesToAddress binding)
      (digestBytesToAddress (aggrBindingClass binding bindingBytes).cls)
  dynLink_bridge_isSome : ∀ {pDL},
    (dec.dynLinkOf pDL).bridge?.isSome →
    ∃ bSpec bBind tgtConst codec certConst,
      pDL.bridge = .someBridge bSpec bBind tgtConst codec certConst
  dynLink_vkDigest : ∀ {pDL},
    (dec.dynLinkOf pDL).circuit.vkDigest = digestBytesToAddress pDL.vkDigest
  dynLink_valid : ∀ {ap outDig w},
    verifyShapeDynamicLink 1 ap allowedDigest outDig w = 1 →
    sem.DynamicLinkValid (dec.dynLinkOf (aggrParseDynamicLink w.outputBytes))
  linkedRecords_sound : ∀ {p0 : ParseEvalAssumedOut} {pDL : ParseDynamicLinkOut}
    {pLeaf : ParseEvalAssumptionOut} {remLeaf dlSpec dlBind tgtConst certConst leafVk : DigestBytes}
    {codec leafEntry : U64Bytes} {leafBytes : ByteList},
    byteListToByteArray leafBytes ∈ tbl →
    aggrLinkedEntryPreimage pDL.vkDigest pDL.entryIdx codec tgtConst certConst
      pLeaf.typ dlSpec dlBind ∈ tbl →
    packDigest (blake3HashBytes leafBytes) = packAddress remLeaf →
    aggrParseEvalAssumption leafBytes = pLeaf →
    pLeaf.ok = 1 →
    pLeaf.circuit = .someCircuitRef leafVk leafEntry →
    pDL.bridge = .someBridge dlSpec dlBind tgtConst codec certConst →
    pDL.vkDigest = leafVk →
    pDL.entryIdx = leafEntry →
    dlSpec = p0.ctx.spec →
    dlBind = p0.ctx.binding →
    codec = u64BytesOfU32 1 →
    aggrAssertPackedAddrU64s pDL.pubInputs pLeaf.lhs = 1 →
    aggrAssertPackedAddrU64s pDL.pubOutputs pLeaf.rhs = 1 →
    sem.LinkedRecords (dec.dynLinkOf pDL) (digestBytesToAddress p0.ctx.binding)
      (dec.evalLeafOf remLeaf)
      (dec.linkedEntryOf (aggrLinkedEntryAddr pDL.vkDigest pDL.entryIdx codec tgtConst certConst
        pLeaf.typ dlSpec dlBind))

/-- Concrete semantic bridge context mapping canonical serialized claims and Merkle roots
checked by `AggregatePure` over a finite preimage table `tbl` into `Aggr.AggrNodeStmt` and
supplying base-leaf (`kind = 0`) soundness. Every recursive (`kind = 1`) aggregation step across
all 19 shapes (`0..18`) is constructed structurally by `buildPureAcceptedAggrTree` from the
circuit checks alone. -/
structure AggrTreeBuildCtx
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (allowedDigest : Digest32Words) (tbl : List ByteArray) : Type where
  dec : AggrTreeDecoders
  com : AggrTreeCommitments tbl dec
  stmts : AggrTreeWireStmts tbl dec
  props : AggrTreeLeafProps sem batchClaim allowedDigest tbl dec

namespace AggrTreeBuildCtx
variable {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
  _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
  Ix.DynamicLink.LinkedCircuitEntry}
variable {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
  (_root_.Address → Prop) → (_root_.Address → Prop) →
  (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
variable {allowedDigest : Digest32Words} {tbl : List ByteArray}

abbrev stmtOfDigest (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) := ctx.dec.stmtOfDigest
abbrev addrSet (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) := ctx.dec.addrSet
abbrev evalTargetSet (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) := ctx.dec.evalTargetSet
abbrev evalSet (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) := ctx.dec.evalSet
abbrev linkedSet (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) := ctx.dec.linkedSet
abbrev catalogSet (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) := ctx.dec.catalogSet
abbrev batchIdOf (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) := ctx.dec.batchIdOf
abbrev dynLinkOf (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) := ctx.dec.dynLinkOf
abbrev evalLeafOf (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) := ctx.dec.evalLeafOf
abbrev linkedEntryOf (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) := ctx.dec.linkedEntryOf
abbrev catalogMemberOf (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) := ctx.dec.catalogMemberOf

theorem addrSet_canonical (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {r bs}
    (h : (aggrCheckCanonicalTree r bs).ok = 1)
    (hpre : PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) tbl) :
    ∀ x, ctx.addrSet r x ↔ ∃ d, digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧ digestBytesToAddress d = x :=
  ctx.com.addrSet_canonical h hpre

theorem addrSet_nodeHash (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {l r x}
    (hpre : aggrNodePreimage l r ∈ tbl) :
    ctx.addrSet (aggrNodeHash l r) x ↔ ctx.addrSet l x ∨ ctx.addrSet r x :=
  ctx.com.addrSet_nodeHash hpre

theorem addrSet_merklePath (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {r d}
    (hleaf : aggrLeafPreimage d ∈ tbl) (h : AggrMerklePathToOn tbl r (aggrLeafHash d)) :
    ctx.addrSet r (digestBytesToAddress d) :=
  ctx.com.addrSet_merklePath hleaf h

theorem evalSet_canonical (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {r bs}
    (h : (aggrCheckCanonicalTree r bs).ok = 1)
    (hpre : PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) tbl) :
    ∀ e, ctx.evalSet r e ↔ ∃ d, digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧ ctx.evalLeafOf d = e :=
  ctx.com.evalSet_canonical h hpre

theorem evalLeafOf_inj (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {d₁ d₂}
    (h₁ : ValidDigestBytes d₁) (h₂ : ValidDigestBytes d₂)
    (he₁ : HasEvalPreimageIn tbl d₁) (he₂ : HasEvalPreimageIn tbl d₂)
    (heq : ctx.evalLeafOf d₁ = ctx.evalLeafOf d₂) :
    d₁ = d₂ :=
  ctx.com.evalLeafOf_inj h₁ h₂ he₁ he₂ heq

theorem linkedSet_leaf (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) (e x)
    (hleaf : aggrLeafPreimage e ∈ tbl) :
    ctx.linkedSet (aggrLeafHash e) x ↔ x = ctx.linkedEntryOf e :=
  ctx.com.linkedSet_leaf e x hleaf

theorem linkedSet_canonical (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {r bs}
    (h : (aggrCheckCanonicalTree r bs).ok = 1)
    (hpre : PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) tbl) :
    ∀ x, ctx.linkedSet r x ↔ ∃ d, digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧ ctx.linkedEntryOf d = x :=
  ctx.com.linkedSet_canonical h hpre

theorem catalogSet_canonical (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {r bs}
    (h : (aggrCheckCanonicalTree r bs).ok = 1)
    (hpre : PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) tbl) :
    ∀ m, ctx.catalogSet r m ↔ ∃ d, digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧ ctx.catalogMemberOf d = m :=
  ctx.com.catalogSet_canonical h hpre

theorem catalogMemberOf_checkEnv (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {bs}
    (h : (aggrParseCheckEnv bs).ok = 1) (hpre : byteListToByteArray bs ∈ tbl) :
    let p := aggrParseCheckEnv bs
    ctx.catalogMemberOf (bytesToAddr bs) =
      (digestBytesToAddress p.ctx.binding, ctx.addrSet p.root, optAddrSet ctx.addrSet p.ctx.axioms) :=
  ctx.com.catalogMemberOf_checkEnv h hpre

theorem stmt_checkEnv (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {bs}
    (h : (aggrParseCheckEnv bs).ok = 1) (hpre : byteListToByteArray bs ∈ tbl) :
    let p := aggrParseCheckEnv bs
    ctx.stmtOfDigest (packDigest (blake3HashBytes bs)) =
      .checkEnv (checkEnvModeOf p.ctx.validator (digestBytesToAddress p.ctx.binding))
        (ctx.addrSet p.root) (optAddrSet ctx.addrSet p.assumptions) (optAddrSet ctx.addrSet p.ctx.axioms)
        (fun _ => False) (fun _ => False) :=
  ctx.stmts.stmt_checkEnv h hpre

theorem stmt_check (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {bs}
    (h : (aggrParseCheck bs).ok = 1) (hpre : byteListToByteArray bs ∈ tbl) :
    let p := aggrParseCheck bs
    ctx.stmtOfDigest (packDigest (blake3HashBytes bs)) =
      .checkEnv (checkEnvModeOf p.ctx.validator (digestBytesToAddress p.ctx.binding))
        (fun x => x = digestBytesToAddress p.root) (optAddrSet ctx.addrSet p.assumptions)
        (optAddrSet ctx.addrSet p.ctx.axioms) (fun _ => False) (fun _ => False) :=
  ctx.stmts.stmt_check h hpre

theorem stmt_range (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {bs}
    (h : (aggrParseRange bs).ok = 1) (hpre : byteListToByteArray bs ∈ tbl) :
    let p := aggrParseRange bs
    ctx.stmtOfDigest (packDigest (blake3HashBytes bs)) =
      .rangeStmt (ctx.batchIdOf p.batchDigest) (glValBytes p.lo) (glValBytes p.hi) (extGlToK p.residual) :=
  ctx.stmts.stmt_range h hpre

theorem stmt_binding (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {bs}
    (h : (aggrParseBinding bs).ok = 1) (hpre : byteListToByteArray bs ∈ tbl) :
    let p := aggrParseBinding bs
    ctx.stmtOfDigest (packDigest (blake3HashBytes bs)) =
      .bindingStmt (digestBytesToAddress p.binding) :=
  ctx.stmts.stmt_binding h hpre

theorem stmt_catalog (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {bs}
    (h : (aggrParseCatalog bs).ok = 1) (hpre : byteListToByteArray bs ∈ tbl) :
    let p := aggrParseCatalog bs
    ctx.stmtOfDigest (packDigest (blake3HashBytes bs)) =
      .catalogStmt (ctx.catalogSet p.members) :=
  ctx.stmts.stmt_catalog h hpre

theorem stmt_dynamicLink (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {bs}
    (h : (aggrParseDynamicLink bs).ok = 1) (hpre : byteListToByteArray bs ∈ tbl) :
    let p := aggrParseDynamicLink bs
    ctx.stmtOfDigest (packDigest (blake3HashBytes bs)) =
      .dynamicLinkStmt (ctx.dynLinkOf p) :=
  ctx.stmts.stmt_dynamicLink h hpre

theorem stmt_evalAssumed (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {bs}
    (h : (aggrParseEvalAssumed bs).ok = 1) (hpre : byteListToByteArray bs ∈ tbl) :
    let p := aggrParseEvalAssumed bs
    ctx.stmtOfDigest (packDigest (blake3HashBytes bs)) =
      .checkEnv (checkEnvModeOf p.ctx.validator (digestBytesToAddress p.ctx.binding))
        (ctx.evalTargetSet p.tag p.target) (optAddrSet ctx.addrSet p.assumptions)
        (optAddrSet ctx.addrSet p.ctx.axioms) (ctx.evalSet p.evalRoot) (optLinkedSet ctx.linkedSet p.linked) :=
  ctx.stmts.stmt_evalAssumed h hpre

theorem stmt_evalDischargeOut (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {bs t c0}
    (h : (aggrParseEvalDischargeOut bs t c0).ok = 1) (hpre : byteListToByteArray bs ∈ tbl) :
    let p := aggrParseEvalDischargeOut bs t c0
    ctx.stmtOfDigest (packDigest (blake3HashBytes bs)) =
      .checkEnv (checkEnvModeOf p.ctx.validator (digestBytesToAddress p.ctx.binding))
        (ctx.evalTargetSet t p.target) (optAddrSet ctx.addrSet p.assumptions)
        (optAddrSet ctx.addrSet p.ctx.axioms) (optEvalSet ctx.evalSet p.evalOpt)
        (optLinkedSet ctx.linkedSet p.linkedOpt) :=
  ctx.stmts.stmt_evalDischargeOut h hpre

theorem residualMonoid_eq (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) :
    sem.residualMonoid = Ix.Cert.Aggr.kResidualMonoid :=
  ctx.props.residualMonoid_eq

theorem ixvmLeaf_sound (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {ap w dig}
    (h : ChildDigestAccepted 0 ap allowedDigest w dig) :
    IxvmLeafFact sem (ctx.stmtOfDigest dig) :=
  ctx.props.ixvmLeaf_sound h

theorem eqCheck_to_evalValid (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    {binding constAddr remLeaf : DigestBytes} {Ax : _root_.Address → Prop}
    {leafBytes bindBytes recBytes : ByteList}
    (hmem : byteListToByteArray leafBytes ∈ tbl)
    (h1 : packDigest (blake3HashBytes leafBytes) = packAddress remLeaf)
    (h2 : (aggrParseEvalAssumption leafBytes).ok = 1)
    (h3 : aggrVerifyEqCheckRecord constAddr binding (aggrParseEvalAssumption leafBytes).lhs
      (aggrParseEvalAssumption leafBytes).rhs (aggrParseEvalAssumption leafBytes).typ bindBytes recBytes = 1)
    (h4 : sem.Checked (digestBytesToAddress binding) Ax (fun _ => False) (fun _ => False)
      (digestBytesToAddress constAddr)) :
    sem.EvalValid (digestBytesToAddress binding) Ax (ctx.evalLeafOf remLeaf) :=
  ctx.props.eqCheck_to_evalValid hmem h1 h2 h3 h4

theorem rangeLeaf_residual (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {ap outDig w}
    (h : verifyShapeRangeLeaf 1 ap outDig w = 1) :
    let pRng := aggrParseRange w.outputBytes
    let lo := glValBytes pRng.lo
    let hi := glValBytes pRng.hi
    let rPrfs := readShardProofVecN (readCount w.rangeShardProofsBytes).rest (hi - lo)
    ∀ s, lo ≤ s → s < hi →
      sem.shardResidual (ctx.batchIdOf pRng.batchDigest) s = shardProofResidualAt rPrfs.val lo s :=
  ctx.props.rangeLeaf_residual h

theorem rangeRoot_batch (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {ap outDig w}
    (h : verifyShapeRangeRoot 1 ap allowedDigest outDig w = 1) :
    let bid := ctx.batchIdOf (aggrParseRange w.child0Preimage).batchDigest
    sem.shardCount bid = rangeRootShardCount w ∧
    sem.messagesAcc bid = rangeRootMessagesAcc w ∧
    ∃ mode S A Ax EvalA,
      mode.isLinked = false ∧
      ctx.stmtOfDigest outDig = .checkEnv mode S A Ax EvalA (fun _ => False) ∧
      batchClaim bid mode S A Ax EvalA :=
  ctx.props.rangeRoot_batch h

theorem bindingClass_sound (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {binding bindingBytes}
    (h : (aggrBindingClass binding bindingBytes).ok = 1) :
    sem.LiteralClassOf (digestBytesToAddress binding)
      (digestBytesToAddress (aggrBindingClass binding bindingBytes).cls) :=
  ctx.props.bindingClass_sound h

theorem dynLink_bridge_isSome (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {pDL}
    (h : (ctx.dynLinkOf pDL).bridge?.isSome) :
    ∃ bSpec bBind tgtConst codec certConst,
      pDL.bridge = .someBridge bSpec bBind tgtConst codec certConst :=
  ctx.props.dynLink_bridge_isSome h

theorem dynLink_vkDigest (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {pDL} :
    (ctx.dynLinkOf pDL).circuit.vkDigest = digestBytesToAddress pDL.vkDigest :=
  ctx.props.dynLink_vkDigest

theorem dynLink_valid (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) {ap outDig w}
    (h : verifyShapeDynamicLink 1 ap allowedDigest outDig w = 1) :
    sem.DynamicLinkValid (ctx.dynLinkOf (aggrParseDynamicLink w.outputBytes)) :=
  ctx.props.dynLink_valid h

theorem linkedRecords_sound (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    {p0 : ParseEvalAssumedOut} {pDL : ParseDynamicLinkOut}
    {pLeaf : ParseEvalAssumptionOut} {remLeaf dlSpec dlBind tgtConst certConst leafVk : DigestBytes}
    {codec leafEntry : U64Bytes} {leafBytes : ByteList}
    (hmemL : byteListToByteArray leafBytes ∈ tbl)
    (hmemE : aggrLinkedEntryPreimage pDL.vkDigest pDL.entryIdx codec tgtConst certConst
      pLeaf.typ dlSpec dlBind ∈ tbl)
    (h1 : packDigest (blake3HashBytes leafBytes) = packAddress remLeaf)
    (h2 : aggrParseEvalAssumption leafBytes = pLeaf)
    (h3 : pLeaf.ok = 1)
    (h4 : pLeaf.circuit = .someCircuitRef leafVk leafEntry)
    (h5 : pDL.bridge = .someBridge dlSpec dlBind tgtConst codec certConst)
    (h6 : pDL.vkDigest = leafVk)
    (h7 : pDL.entryIdx = leafEntry)
    (h8 : dlSpec = p0.ctx.spec)
    (h9 : dlBind = p0.ctx.binding)
    (h10 : codec = u64BytesOfU32 1)
    (h11 : aggrAssertPackedAddrU64s pDL.pubInputs pLeaf.lhs = 1)
    (h12 : aggrAssertPackedAddrU64s pDL.pubOutputs pLeaf.rhs = 1) :
    sem.LinkedRecords (ctx.dynLinkOf pDL) (digestBytesToAddress p0.ctx.binding)
      (ctx.evalLeafOf remLeaf)
      (ctx.linkedEntryOf (aggrLinkedEntryAddr pDL.vkDigest pDL.entryIdx codec tgtConst certConst
        pLeaf.typ dlSpec dlBind)) :=
  ctx.props.linkedRecords_sound hmemL hmemE h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

end AggrTreeBuildCtx

/-- Which child proof witnesses a step witness `s` directly invokes according to its shape. -/
def StepUsesChild (s : AggrStepWitness) (w : ChildProofWitness) : Prop :=
  match s.shape with
  | 0 | 1 | 12 => w = s.child0
  | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 11 | 13 | 14 | 15 | 16 | 18 =>
      w = s.child0 ∨ w = s.child1
  | 10 => False
  | 17 => w = s.child0 ∨
      ((aggrParseDynamicLink s.outputBytes).bridge ≠ .noBridge ∧ w = s.child1)
  | _ => False

/-- Every child Multi-STARK proof witness invoked anywhere in an `AggrTreeWitness`. -/
def TreeUsesChild : AggrTreeWitness → ChildProofWitness → Prop
  | .step0 s, w => StepUsesChild s w
  | .step1 s sub, w => StepUsesChild s w ∨ TreeUsesChild sub w
  | .step2 s sub0 sub1, w => StepUsesChild s w ∨ TreeUsesChild sub0 w ∨ TreeUsesChild sub1 w

private theorem evalRemoveRel_of_canonical {tbl : List ByteArray}
    {E : DigestBytes → (Ix.DynamicLink.EvalAssumption → Prop)}
    {leafOf : DigestBytes → Ix.DynamicLink.EvalAssumption}
    (hCan : ∀ {r bs}, (aggrCheckCanonicalTree r bs).ok = 1 →
      PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) tbl →
      ∀ e, E r e ↔ ∃ d, digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧ leafOf d = e)
    (hInj : ∀ {d₁ d₂}, ValidDigestBytes d₁ → ValidDigestBytes d₂ →
      HasEvalPreimageIn tbl d₁ → HasEvalPreimageIn tbl d₂ → leafOf d₁ = leafOf d₂ → d₁ = d₂)
    {r0 : DigestBytes} {o1 : OptAddr} {b0 b1 : ByteList}
    (ht0 : (aggrCheckCanonicalTree r0 b0).ok = 1)
    (ht1 : (aggrCheckOptionalTree o1 b1).ok = 1)
    (hc0 : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves b0)) tbl)
    (hc1 : PreimagesIn (aggrCanonicalTreePreimages (aggrTreeBytesLeaves b1)) tbl)
    (hEv0 : ∀ d, digestBytesListMem d (aggrTreeBytesLeaves b0) → HasEvalPreimageIn tbl d)
    (hrem : (aggrExtractRemovedLeaf (aggrCheckCanonicalTree r0 b0).val
      (aggrCheckOptionalTree o1 b1).val).ok = 1) :
    _root_.Aggr.EvalRemoveRel (E r0) (optEvalSet E o1)
      (leafOf (aggrExtractRemovedLeaf (aggrCheckCanonicalTree r0 b0).val
        (aggrCheckOptionalTree o1 b1).val).removed) := by
  have hCan0 := hCan ht0 (by rw [aggrCheckCanonicalTree_val_eq_leaves ht0]; exact hc0)
  have hOpt : ∀ e, optEvalSet E o1 e ↔
      ∃ d, digestBytesListMem d (aggrCheckOptionalTree o1 b1).val ∧ leafOf d = e := by
    intro e
    cases o1 with
    | none => simp [optEvalSet, aggrCheckOptionalTree, digestBytesListMem, digestBytesListToList]
    | some r => exact hCan ht1 (by rw [aggrCheckCanonicalTree_val_eq_leaves ht1]; exact hc1) e
  obtain ⟨_, hv0, hs0, _⟩ := aggrCheckCanonicalTree_sound r0 b0 ht0
  obtain ⟨hv1, _, _, _⟩ := aggrCheckOptionalTree_sound o1 b1 ht1
  have hR := aggrExtractRemovedLeaf_sound _ _ hs0 hrem
  set rem := (aggrExtractRemovedLeaf (aggrCheckCanonicalTree r0 b0).val
    (aggrCheckOptionalTree o1 b1).val).removed
  have hvRem : ValidDigestBytes rem := validDigestList_mem hv0 hR.removed_mem
  have hEvRem : HasEvalPreimageIn tbl rem := by
    apply hEv0
    rw [← aggrCheckCanonicalTree_val_eq_leaves ht0]
    exact hR.removed_mem
  refine
    { removed_mem := (hCan0 _).mpr ⟨rem, hR.removed_mem, rfl⟩
      removed_not_after := fun hmem => by
        rcases (hOpt _).mp hmem with ⟨d, hd, hEq⟩
        have hvD : ValidDigestBytes d := validDigestList_mem hv1 hd
        have hEvD : HasEvalPreimageIn tbl d := by
          apply hEv0
          rw [← aggrCheckCanonicalTree_val_eq_leaves ht0]
          exact (hR.before_iff d).mpr (Or.inr hd)
        have hdEq : d = rem := hInj hvD hvRem hEvD hEvRem hEq
        subst hdEq
        exact hR.removed_not_after hd
      before_iff := fun e => by
        rw [hCan0, hOpt]
        constructor
        · rintro ⟨d, hd, rfl⟩
          rcases (hR.before_iff d).mp hd with rfl | hd1
          · exact Or.inl rfl
          · exact Or.inr ⟨d, hd1, rfl⟩
        · rintro (rfl | ⟨d, hd1, rfl⟩)
          · exact ⟨rem, hR.removed_mem, rfl⟩
          · exact ⟨d, (hR.before_iff d).mpr (Or.inr hd1), rfl⟩ }

private def castPureTree
    {sem batchClaim} {stmt₁ stmt₂} (h : stmt₁ = stmt₂)
    (t : PureAcceptedAggrTree sem batchClaim stmt₁) :
    PureAcceptedAggrTree sem batchClaim stmt₂ :=
  h ▸ t

private theorem castPureTree_childWitnesses
    {sem batchClaim} {stmt₁ stmt₂} (h : stmt₁ = stmt₂)
    (t : PureAcceptedAggrTree sem batchClaim stmt₁) :
    (castPureTree h t).childWitnesses = t.childWitnesses := by
  subst h; rfl

private def buildPairFlatStep
    {sem batchClaim allowedDigest outDig} {tbl : List ByteArray}
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    {lk rk : Nat} {s : AggrStepWitness}
    (hcov : AggrStepCovered tbl s)
    (hp : verifyShapePairFlat 1 lk rk (parseAllowedBlob allowedDigest s.allowedBytes).val
      allowedDigest outDig s = 1)
    (hcL : ChildDigestAccepted lk (parseAllowedBlob allowedDigest s.allowedBytes).val
      allowedDigest s.child0
      (verifyChildDigestWithFloor 1 lk (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child0).digest)
    (hcR : ChildDigestAccepted rk (parseAllowedBlob allowedDigest s.allowedBytes).val
      allowedDigest s.child1
      (verifyChildDigestWithFloor 1 rk (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child1).digest)
    (buildL : PureAcceptedAggrTree sem batchClaim
      (ctx.stmtOfDigest (verifyChildDigestWithFloor 1 lk
        (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child0).digest))
    (buildR : PureAcceptedAggrTree sem batchClaim
      (ctx.stmtOfDigest (verifyChildDigestWithFloor 1 rk
        (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child1).digest)) :
    { t : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outDig) //
      t.childWitnesses = s.child0 :: s.child1 :: buildL.childWitnesses ++ buildR.childWitnesses } := by
  obtain ⟨hpre0, hpre1, hpreO, hpL, hpR, hpO, hbLR, hvLR, hbLO, hvLO, hax,
    htLS, htRS, htLA, htRA, htOS, htOA, hdL, hdR, hdu, hdiff⟩ := verifyShapePairFlat_extract hp
  set pL := aggrParseCheckEnv s.child0Preimage
  set pR := aggrParseCheckEnv s.child1Preimage
  set pO := aggrParseCheckEnv s.outputBytes
  have hUnl : (checkEnvModeOf pL.ctx.validator (digestBytesToAddress pL.ctx.binding)).isLinked = false :=
    checkEnvModeOf_unlinked_of_345 (aggrParseCheckEnv_valid hpL)
  have hStmtL : ctx.stmtOfDigest
      (verifyChildDigestWithFloor 1 lk (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child0).digest =
      .checkEnv (checkEnvModeOf pL.ctx.validator (digestBytesToAddress pL.ctx.binding))
        (ctx.addrSet pL.root) (optAddrSet ctx.addrSet pL.assumptions)
        (optAddrSet ctx.addrSet pL.ctx.axioms) (fun _ => False) (fun _ => False) := by
    rw [← hpre0]; exact ctx.stmt_checkEnv hpL hcov.child0Preimage
  have hStmtR : ctx.stmtOfDigest
      (verifyChildDigestWithFloor 1 rk (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child1).digest =
      .checkEnv (checkEnvModeOf pL.ctx.validator (digestBytesToAddress pL.ctx.binding))
        (ctx.addrSet pR.root) (optAddrSet ctx.addrSet pR.assumptions)
        (optAddrSet ctx.addrSet pR.ctx.axioms) (fun _ => False) (fun _ => False) := by
    rw [← hpre1, hbLR, hvLR]; exact ctx.stmt_checkEnv hpR hcov.child1Preimage
  have hStmtO :
      .checkEnv (checkEnvModeOf pL.ctx.validator (digestBytesToAddress pL.ctx.binding))
        (ctx.addrSet pO.root) (optAddrSet ctx.addrSet pO.assumptions)
        (optAddrSet ctx.addrSet pO.ctx.axioms) (fun _ => False) (fun _ => False) =
      ctx.stmtOfDigest outDig := by
    rw [← hpreO, hbLO, hvLO]; exact (ctx.stmt_checkEnv hpO hcov.outputBytes).symm
  have hJoin := joinRel_of_canonical_addrSet ctx.addrSet_canonical
    htLS htRS htLA htRA htOS htOA
    hcov.leftSubjTree hcov.rightSubjTree hcov.leftAsmTree hcov.rightAsmTree
    hcov.outSubjTree hcov.outAsmTree hdL hdR hdu hdiff
  have hAx := aggrAssertAxiomsMerge_sound ctx.addrSet_canonical
    hcov.leftAxTree hcov.rightAxTree hcov.outAxTree hax
  refine ⟨castPureTree hStmtO
    (.pairFlat (lk == 1) (rk == 1) hUnl hcL.child hcR.child
      (castPureTree hStmtL buildL) (castPureTree hStmtR buildR) hJoin hAx), ?_⟩
  simp only [castPureTree_childWitnesses, PureAcceptedAggrTree.childWitnesses]

private def buildPairStructuralStep
    {sem batchClaim allowedDigest outDig} {tbl : List ByteArray}
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    {lk rk : Nat} {s : AggrStepWitness}
    (hcov : AggrStepCovered tbl s)
    (hp : verifyShapePairStructural 1 lk rk (parseAllowedBlob allowedDigest s.allowedBytes).val
      allowedDigest outDig s = 1)
    (hcL : ChildDigestAccepted lk (parseAllowedBlob allowedDigest s.allowedBytes).val
      allowedDigest s.child0
      (verifyChildDigestWithFloor 1 lk (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child0).digest)
    (hcR : ChildDigestAccepted rk (parseAllowedBlob allowedDigest s.allowedBytes).val
      allowedDigest s.child1
      (verifyChildDigestWithFloor 1 rk (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child1).digest)
    (buildL : PureAcceptedAggrTree sem batchClaim
      (ctx.stmtOfDigest (verifyChildDigestWithFloor 1 lk
        (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child0).digest))
    (buildR : PureAcceptedAggrTree sem batchClaim
      (ctx.stmtOfDigest (verifyChildDigestWithFloor 1 rk
        (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child1).digest)) :
    { t : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outDig) //
      t.childWitnesses = s.child0 :: s.child1 :: buildL.childWitnesses ++ buildR.childWitnesses } := by
  obtain ⟨hpre0, hpre1, hpreO, hpL, hpR, hpO, hbLR, hvLR, hbLO, hvLO, hax,
    -, hnode, htLA, htRA, htOA, hdiff⟩ := verifyShapePairStructural_extract hp
  set pL := aggrParseCheckEnv s.child0Preimage
  set pR := aggrParseCheckEnv s.child1Preimage
  set pO := aggrParseCheckEnv s.outputBytes
  have hUnl : (checkEnvModeOf pL.ctx.validator (digestBytesToAddress pL.ctx.binding)).isLinked = false :=
    checkEnvModeOf_unlinked_of_345 (aggrParseCheckEnv_valid hpL)
  have hStmtL : ctx.stmtOfDigest
      (verifyChildDigestWithFloor 1 lk (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child0).digest =
      .checkEnv (checkEnvModeOf pL.ctx.validator (digestBytesToAddress pL.ctx.binding))
        (ctx.addrSet pL.root) (optAddrSet ctx.addrSet pL.assumptions)
        (optAddrSet ctx.addrSet pL.ctx.axioms) (fun _ => False) (fun _ => False) := by
    rw [← hpre0]; exact ctx.stmt_checkEnv hpL hcov.child0Preimage
  have hStmtR : ctx.stmtOfDigest
      (verifyChildDigestWithFloor 1 rk (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child1).digest =
      .checkEnv (checkEnvModeOf pL.ctx.validator (digestBytesToAddress pL.ctx.binding))
        (ctx.addrSet pR.root) (optAddrSet ctx.addrSet pR.assumptions)
        (optAddrSet ctx.addrSet pR.ctx.axioms) (fun _ => False) (fun _ => False) := by
    rw [← hpre1, hbLR, hvLR]; exact ctx.stmt_checkEnv hpR hcov.child1Preimage
  have hStmtO :
      .checkEnv (checkEnvModeOf pL.ctx.validator (digestBytesToAddress pL.ctx.binding))
        (ctx.addrSet pO.root) (optAddrSet ctx.addrSet pO.assumptions)
        (optAddrSet ctx.addrSet pO.ctx.axioms) (fun _ => False) (fun _ => False) =
      ctx.stmtOfDigest outDig := by
    rw [← hpreO, hbLO, hvLO]; exact (ctx.stmt_checkEnv hpO hcov.outputBytes).symm
  have hStruct := structuralJoinRel_of_checks ctx.addrSet_canonical ctx.addrSet_nodeHash
    ctx.addrSet_merklePath hcov.structuralNode hnode htLA htRA htOA
    hcov.leftAsmTree hcov.rightAsmTree hcov.outAsmTree hcov.structuralPaths hdiff
  have hAx := aggrAssertAxiomsMerge_sound ctx.addrSet_canonical
    hcov.leftAxTree hcov.rightAxTree hcov.outAxTree hax
  refine ⟨castPureTree hStmtO
    (.pairStructural (lk == 1) (rk == 1) hUnl hcL.child hcR.child
      (castPureTree hStmtL buildL) (castPureTree hStmtR buildR) hStruct hAx), ?_⟩
  simp only [castPureTree_childWitnesses, PureAcceptedAggrTree.childWitnesses]

private noncomputable def buildDischargeBindingStep
    {sem batchClaim allowedDigest outDig} {tbl : List ByteArray}
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    {k : Nat} {s : AggrStepWitness}
    (hcov : AggrStepCovered tbl s)
    (hp : verifyShapeDischargeBinding 1 k (parseAllowedBlob allowedDigest s.allowedBytes).val
      allowedDigest outDig s = 1)
    (hc0 : ChildDigestAccepted k (parseAllowedBlob allowedDigest s.allowedBytes).val
      allowedDigest s.child0
      (verifyChildDigestWithFloor 1 k (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child0).digest)
    (hcB : ChildDigestAccepted 0 (parseAllowedBlob allowedDigest s.allowedBytes).val
      allowedDigest s.child1
      (verifyChildDigestWithFloor 1 0 (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child1).digest)
    (buildC : PureAcceptedAggrTree sem batchClaim
      (ctx.stmtOfDigest (verifyChildDigestWithFloor 1 k
        (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child0).digest)) :
    { t : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outDig) //
      ∀ w ∈ t.childWitnesses, w = s.child0 ∨ w = s.child1 ∨ w ∈ buildC.childWitnesses } := by
  obtain ⟨hpre0, hpre1, hpreO, hpC, hpB, hpO, hv4, hv3, hcb, hco, hax, hrt, hasm⟩ :=
    verifyShapeDischargeBinding_extract hp
  set pC := aggrParseCheckEnv s.child0Preimage
  set pB := aggrParseBinding s.child1Preimage
  set pO := aggrParseCheckEnv s.outputBytes
  have hStmtC : ctx.stmtOfDigest
      (verifyChildDigestWithFloor 1 k (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child0).digest =
      .checkEnv (.assumedBinding (digestBytesToAddress pC.ctx.binding))
        (ctx.addrSet pC.root) (optAddrSet ctx.addrSet pC.assumptions)
        (optAddrSet ctx.addrSet pC.ctx.axioms) (fun _ => False) (fun _ => False) := by
    have h := ctx.stmt_checkEnv hpC hcov.child0Preimage; dsimp only at h; rw [hv4] at h
    rw [← hpre0]; exact h
  have hStmtB : ctx.stmtOfDigest
      (verifyChildDigestWithFloor 1 0 (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child1).digest =
      .bindingStmt (digestBytesToAddress pC.ctx.binding) := by
    rw [← hpre1, hcb]; exact ctx.stmt_binding hpB hcov.child1Preimage
  have hStmtO :
      .checkEnv (.validated (digestBytesToAddress pC.ctx.binding))
        (ctx.addrSet pC.root) (optAddrSet ctx.addrSet pC.assumptions)
        (optAddrSet ctx.addrSet pC.ctx.axioms) (fun _ => False) (fun _ => False) =
      ctx.stmtOfDigest outDig := by
    have h := ctx.stmt_checkEnv hpO hcov.outputBytes; dsimp only at h; rw [hv3] at h
    rw [← hpreO, hco, hrt, hasm, hax]; exact h.symm
  let tB := ixvmLeafFactToPureTree batchClaim hcB.child (ctx.ixvmLeaf_sound hcB)
  refine ⟨castPureTree hStmtO
    (.dischargeBinding (k == 1) hc0.child hcB.child
      (castPureTree hStmtC buildC) (castPureTree hStmtB tB.1)), fun w hw => ?_⟩
  simp only [castPureTree_childWitnesses, PureAcceptedAggrTree.childWitnesses,
    List.cons_append, List.mem_cons, List.mem_append] at hw
  rcases hw with rfl | rfl | hC | hB
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr hC)
  · exact Or.inr (Or.inl (tB.2 w hB))

private def buildRangeLeafStep
    {sem batchClaim allowedDigest outDig} {tbl : List ByteArray}
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    {s : AggrStepWitness}
    (hcov : AggrStepCovered tbl s)
    (hrl : verifyShapeRangeLeaf 1 (parseAllowedBlob allowedDigest s.allowedBytes).val outDig s = 1) :
    { t : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outDig) //
      t.childWitnesses = [] } := by
  obtain ⟨hpreO, hpRng⟩ := verifyShapeRangeLeaf_preimage hrl
  obtain ⟨_, _, hloLeHi, hplen, hShards, hsum⟩ := verifyShapeRangeLeaf_sound hrl
  have hResEq : _root_.Aggr.rangeSum sem.residualMonoid
      (sem.shardResidual (ctx.batchIdOf (aggrParseRange s.outputBytes).batchDigest))
      (glValBytes (aggrParseRange s.outputBytes).lo)
      (glValBytes (aggrParseRange s.outputBytes).hi) =
      extGlToK (aggrParseRange s.outputBytes).residual := by
    rw [ctx.residualMonoid_eq, hsum]
    unfold _root_.Aggr.rangeSum
    exact rangeSumAux_congr_local fun k hlo hhi =>
      ctx.rangeLeaf_residual hrl k hlo (by omega)
  have hStmt :
      .rangeStmt (ctx.batchIdOf (aggrParseRange s.outputBytes).batchDigest)
        (glValBytes (aggrParseRange s.outputBytes).lo)
        (glValBytes (aggrParseRange s.outputBytes).hi)
        (_root_.Aggr.rangeSum sem.residualMonoid
          (sem.shardResidual (ctx.batchIdOf (aggrParseRange s.outputBytes).batchDigest))
          (glValBytes (aggrParseRange s.outputBytes).lo)
          (glValBytes (aggrParseRange s.outputBytes).hi)) =
      ctx.stmtOfDigest outDig := by
    rw [hResEq, ← hpreO]; exact (ctx.stmt_range hpRng hcov.outputBytes).symm
  refine ⟨castPureTree hStmt (.rangeLeaf hloLeHi hplen hShards), ?_⟩
  rw [castPureTree_childWitnesses]; rfl

private def buildRangeJoinStep
    {sem batchClaim allowedDigest outDig} {tbl : List ByteArray}
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    {s : AggrStepWitness}
    (hcov : AggrStepCovered tbl s)
    (hrj : verifyShapeRangeJoin 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest outDig s = 1)
    (hcL : ChildDigestAccepted 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child0
      (verifyChildDigestWithFloor 1 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child0).digest)
    (hcR : ChildDigestAccepted 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child1
      (verifyChildDigestWithFloor 1 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child1).digest)
    (subL : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest (extractRecursiveChildDigest s.child0.claimsBytes)))
    (subR : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest (extractRecursiveChildDigest s.child1.claimsBytes))) :
    { t : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outDig) //
      t.childWitnesses = s.child0 :: s.child1 :: subL.childWitnesses ++ subR.childWitnesses } := by
  obtain ⟨hpre0, hpre1, hpreO, hpL, hpR, hpO, hbdLR, hbdOL, hmid, hlo, hhi, hres⟩ :=
    verifyShapeRangeJoin_extract hrj
  set pL := aggrParseRange s.child0Preimage
  set pR := aggrParseRange s.child1Preimage
  set pO := aggrParseRange s.outputBytes
  have hStmtL : ctx.stmtOfDigest (extractRecursiveChildDigest s.child0.claimsBytes) =
      .rangeStmt (ctx.batchIdOf pL.batchDigest) (glValBytes pL.lo) (glValBytes pL.hi)
        (extGlToK pL.residual) := by
    rw [extractRecursiveChildDigest_of_accepted hcL, ← hpre0]; exact ctx.stmt_range hpL hcov.child0Preimage
  have hStmtR : ctx.stmtOfDigest (extractRecursiveChildDigest s.child1.claimsBytes) =
      .rangeStmt (ctx.batchIdOf pL.batchDigest) (glValBytes pL.hi) (glValBytes pR.hi)
        (extGlToK pR.residual) := by
    rw [extractRecursiveChildDigest_of_accepted hcR, ← hpre1, hbdLR, hmid]; exact ctx.stmt_range hpR hcov.child1Preimage
  have hStmtO :
      .rangeStmt (ctx.batchIdOf pL.batchDigest) (glValBytes pL.lo) (glValBytes pR.hi)
        (sem.residualMonoid.add (extGlToK pL.residual) (extGlToK pR.residual)) =
      ctx.stmtOfDigest outDig := by
    rw [ctx.residualMonoid_eq]
    change _root_.Aggr.AggrNodeStmt.rangeStmt _ _ _ (extGlToK pL.residual + extGlToK pR.residual) = _
    rw [hres, ← hpreO, ← hbdOL, ← hlo, ← hhi]
    exact (ctx.stmt_range hpO hcov.outputBytes).symm
  refine ⟨castPureTree hStmtO
    (.rangeJoin hcL.child hcR.child (castPureTree hStmtL subL) (castPureTree hStmtR subR)), ?_⟩
  simp only [castPureTree_childWitnesses, PureAcceptedAggrTree.childWitnesses]

private noncomputable def buildRangeRootStep
    {sem batchClaim allowedDigest outDig} {tbl : List ByteArray}
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    {s : AggrStepWitness}
    (hcov : AggrStepCovered tbl s)
    (hrr : verifyShapeRangeRoot 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest outDig s = 1)
    (hc0 : ChildDigestAccepted 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child0
      (verifyChildDigestWithFloor 1 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child0).digest)
    (sub0 : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest (extractRecursiveChildDigest s.child0.claimsBytes))) :
    { t : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outDig) //
      t.childWitnesses = s.child0 :: sub0.childWitnesses } :=
  Classical.choice (by
    obtain ⟨hpre0, hpRng, hlo0, hhiK, hzero⟩ := verifyShapeRangeRoot_extract hrr
    obtain ⟨hCnt, hMacc, mode, S, A, Ax, EvalA, hUnl, hStmtO, hBatch⟩ := ctx.rangeRoot_batch hrr
    set pRng := aggrParseRange s.child0Preimage
    have hStmtC : ctx.stmtOfDigest (extractRecursiveChildDigest s.child0.claimsBytes) =
        .rangeStmt (ctx.batchIdOf pRng.batchDigest) 0
          (sem.shardCount (ctx.batchIdOf pRng.batchDigest)) (extGlToK pRng.residual) := by
      rw [extractRecursiveChildDigest_of_accepted hc0, ← hpre0, hCnt]
      unfold rangeRootShardCount
      rw [← hlo0, ← hhiK]
      exact ctx.stmt_range hpRng hcov.child0Preimage
    have hZ : sem.residualMonoid.add (sem.messagesAcc (ctx.batchIdOf pRng.batchDigest))
        (extGlToK pRng.residual) = sem.residualMonoid.zero := by
      rw [ctx.residualMonoid_eq, hMacc]
      unfold rangeRootMessagesAcc
      exact hzero
    refine ⟨⟨castPureTree hStmtO.symm
      (.rangeRoot hUnl hc0.child (castPureTree hStmtC sub0) hZ hBatch), ?_⟩⟩
    simp only [castPureTree_childWitnesses, PureAcceptedAggrTree.childWitnesses])

private def buildCrossBindingStep
    {sem batchClaim allowedDigest outDig} {tbl : List ByteArray}
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    {s : AggrStepWitness}
    (hcov : AggrStepCovered tbl s)
    (hcb : verifyShapeCrossBinding 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest outDig s = 1)
    (hcL : ChildDigestAccepted 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child0
      (verifyChildDigestWithFloor 1 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child0).digest)
    (hcR : ChildDigestAccepted 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child1
      (verifyChildDigestWithFloor 1 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child1).digest)
    (subL : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest (extractRecursiveChildDigest s.child0.claimsBytes)))
    (subR : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest (extractRecursiveChildDigest s.child1.claimsBytes))) :
    { t : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outDig) //
      t.childWitnesses = s.child0 :: s.child1 :: subL.childWitnesses ++ subR.childWitnesses } := by
  obtain ⟨hpre0, hpre1, hpreO, hpL, hpR, hpO, hclsL, hclsR, hcLO, hcRO, hv5, hax,
    -, hnode, htLA, htRA, htOA, hdiff⟩ := verifyShapeCrossBinding_extract hcb
  set pL := aggrParseCheckEnv s.child0Preimage
  set pR := aggrParseCheckEnv s.child1Preimage
  set pO := aggrParseCheckEnv s.outputBytes
  set modeL := checkEnvModeOf pL.ctx.validator (digestBytesToAddress pL.ctx.binding)
  set modeR := checkEnvModeOf pR.ctx.validator (digestBytesToAddress pR.ctx.binding)
  set k := digestBytesToAddress pO.ctx.binding
  have hDisL : modeL.isBindingDischarged = true ∧ (modeL = .literalClass k ∨ sem.LiteralClassOf modeL.bindingOf k) := by
    rcases aggrContextClass_cases hclsL with ⟨hv, hcl⟩ | ⟨hv, hbc, hcl⟩
    · refine ⟨by simp [modeL, hv, checkEnvModeOf, _root_.Aggr.ValidatorMode.isBindingDischarged],
        Or.inl ?_⟩
      simp [modeL, hv, checkEnvModeOf, k, ← hcLO, hcl]
    · refine ⟨by simp [modeL, hv, checkEnvModeOf, _root_.Aggr.ValidatorMode.isBindingDischarged],
        Or.inr ?_⟩
      simpa [modeL, hv, checkEnvModeOf, _root_.Aggr.ValidatorMode.bindingOf, k, ← hcLO, hcl] using
        ctx.bindingClass_sound hbc
  have hDisR : modeR.isBindingDischarged = true ∧ (modeR = .literalClass k ∨ sem.LiteralClassOf modeR.bindingOf k) := by
    rcases aggrContextClass_cases hclsR with ⟨hv, hcl⟩ | ⟨hv, hbc, hcl⟩
    · refine ⟨by simp [modeR, hv, checkEnvModeOf, _root_.Aggr.ValidatorMode.isBindingDischarged],
        Or.inl ?_⟩
      simp [modeR, hv, checkEnvModeOf, k, ← hcRO, hcl]
    · refine ⟨by simp [modeR, hv, checkEnvModeOf, _root_.Aggr.ValidatorMode.isBindingDischarged],
        Or.inr ?_⟩
      simpa [modeR, hv, checkEnvModeOf, _root_.Aggr.ValidatorMode.bindingOf, k, ← hcRO, hcl] using
        ctx.bindingClass_sound hbc
  have hStmtL : ctx.stmtOfDigest (extractRecursiveChildDigest s.child0.claimsBytes) =
      .checkEnv modeL (ctx.addrSet pL.root) (optAddrSet ctx.addrSet pL.assumptions)
        (optAddrSet ctx.addrSet pL.ctx.axioms) (fun _ => False) (fun _ => False) := by
    rw [extractRecursiveChildDigest_of_accepted hcL, ← hpre0]; exact ctx.stmt_checkEnv hpL hcov.child0Preimage
  have hStmtR : ctx.stmtOfDigest (extractRecursiveChildDigest s.child1.claimsBytes) =
      .checkEnv modeR (ctx.addrSet pR.root) (optAddrSet ctx.addrSet pR.assumptions)
        (optAddrSet ctx.addrSet pR.ctx.axioms) (fun _ => False) (fun _ => False) := by
    rw [extractRecursiveChildDigest_of_accepted hcR, ← hpre1]; exact ctx.stmt_checkEnv hpR hcov.child1Preimage
  have hStmtO :
      .checkEnv (.literalClass k) (ctx.addrSet pO.root) (optAddrSet ctx.addrSet pO.assumptions)
        (optAddrSet ctx.addrSet pO.ctx.axioms) (fun _ => False) (fun _ => False) =
      ctx.stmtOfDigest outDig := by
    have h := ctx.stmt_checkEnv hpO hcov.outputBytes; dsimp only at h; rw [hv5] at h
    rw [← hpreO]; exact h.symm
  have hStruct := structuralJoinRel_of_checks ctx.addrSet_canonical ctx.addrSet_nodeHash
    ctx.addrSet_merklePath hcov.structuralNode hnode htLA htRA htOA
    hcov.leftAsmTree hcov.rightAsmTree hcov.outAsmTree hcov.structuralPaths hdiff
  have hAx := aggrAssertAxiomsMerge_sound ctx.addrSet_canonical
    hcov.leftAxTree hcov.rightAxTree hcov.outAxTree hax
  refine ⟨castPureTree hStmtO
    (.crossBinding hcL.child hcR.child
      (castPureTree hStmtL subL) (castPureTree hStmtR subR)
      hDisL.1 hDisR.1 hDisL.2 hDisR.2 hStruct hAx), ?_⟩
  simp only [castPureTree_childWitnesses, PureAcceptedAggrTree.childWitnesses]

private def buildCatalogJoinStep
    {sem batchClaim allowedDigest outDig} {tbl : List ByteArray}
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    {s : AggrStepWitness}
    (hcov : AggrStepCovered tbl s)
    (hcj : verifyShapeCatalogJoin 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest outDig s = 1)
    (hcL : ChildDigestAccepted 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child0
      (verifyChildDigestWithFloor 1 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child0).digest)
    (hcR : ChildDigestAccepted 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child1
      (verifyChildDigestWithFloor 1 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest s.child1).digest)
    (subL : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest (extractRecursiveChildDigest s.child0.claimsBytes)))
    (subR : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest (extractRecursiveChildDigest s.child1.claimsBytes))) :
    { t : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outDig) //
      t.childWitnesses = s.child0 :: s.child1 :: subL.childWitnesses ++ subR.childWitnesses } := by
  obtain ⟨hL1, hR1, hpreO, hpOut, hOT, hun⟩ := verifyShapeCatalogJoin_extract hcj
  obtain ⟨hpreL, hvL, hcasesL⟩ := aggrCatalogPart_extract hL1
  obtain ⟨hpreR, hvR, hcasesR⟩ := aggrCatalogPart_extract hR1
  set leftP := aggrCatalogPart
    (verifyChildDigestWithFloor 1 1 (parseAllowedBlob allowedDigest s.allowedBytes).val
      allowedDigest s.child0).digest s.child0Preimage s.leftSubjTreeBytes
  set rightP := aggrCatalogPart
    (verifyChildDigestWithFloor 1 1 (parseAllowedBlob allowedDigest s.allowedBytes).val
      allowedDigest s.child1).digest s.child1Preimage s.rightSubjTreeBytes
  let memL := fun m => ∃ d, digestBytesListMem d leftP.val ∧ ctx.catalogMemberOf d = m
  let memR := fun m => ∃ d, digestBytesListMem d rightP.val ∧ ctx.catalogMemberOf d = m
  have hSL : (∃ mode S Ax,
      ctx.stmtOfDigest (extractRecursiveChildDigest s.child0.claimsBytes) =
        .checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False) ∧
      mode.isBindingDischarged = true ∧
      ∀ m, memL m ↔ m = (mode.bindingOf, S, Ax)) ∨
      ctx.stmtOfDigest (extractRecursiveChildDigest s.child0.claimsBytes) = .catalogStmt memL := by
    rcases hcasesL with ⟨hpC, hv35, hasm, hval⟩ | ⟨hpCat, htr, hval⟩
    · left
      set pC := aggrParseCheckEnv s.child0Preimage
      refine ⟨checkEnvModeOf pC.ctx.validator (digestBytesToAddress pC.ctx.binding),
        ctx.addrSet pC.root, optAddrSet ctx.addrSet pC.ctx.axioms, ?_, ?_, ?_⟩
      · have h := ctx.stmt_checkEnv hpC hcov.child0Preimage; dsimp only at h; rw [hasm] at h
        rw [extractRecursiveChildDigest_of_accepted hcL, ← hpreL]; exact h
      · rcases hv35 with h | h <;> simp [pC, h, checkEnvModeOf, _root_.Aggr.ValidatorMode.isBindingDischarged]
      · intro m
        have hbindEq : (checkEnvModeOf pC.ctx.validator (digestBytesToAddress pC.ctx.binding)).bindingOf =
            digestBytesToAddress pC.ctx.binding := by
          rcases hv35 with h | h <;> simp [pC, h, checkEnvModeOf, _root_.Aggr.ValidatorMode.bindingOf]
        simp only [memL, hval, digestBytesListMem, digestBytesListToList, List.mem_singleton,
          exists_eq_left, hbindEq, ctx.catalogMemberOf_checkEnv hpC hcov.child0Preimage]
        exact eq_comm
    · right
      rw [extractRecursiveChildDigest_of_accepted hcL, ← hpreL, ctx.stmt_catalog hpCat hcov.child0Preimage]
      congr 1; funext m
      rw [propext (ctx.catalogSet_canonical htr
        (by rw [aggrCheckCanonicalTree_val_eq_leaves htr]; exact hcov.leftSubjTree) m)]
      simp [memL, hval]
  have hSR : (∃ mode S Ax,
      ctx.stmtOfDigest (extractRecursiveChildDigest s.child1.claimsBytes) =
        .checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False) ∧
      mode.isBindingDischarged = true ∧
      ∀ m, memR m ↔ m = (mode.bindingOf, S, Ax)) ∨
      ctx.stmtOfDigest (extractRecursiveChildDigest s.child1.claimsBytes) = .catalogStmt memR := by
    rcases hcasesR with ⟨hpC, hv35, hasm, hval⟩ | ⟨hpCat, htr, hval⟩
    · left
      set pC := aggrParseCheckEnv s.child1Preimage
      refine ⟨checkEnvModeOf pC.ctx.validator (digestBytesToAddress pC.ctx.binding),
        ctx.addrSet pC.root, optAddrSet ctx.addrSet pC.ctx.axioms, ?_, ?_, ?_⟩
      · have h := ctx.stmt_checkEnv hpC hcov.child1Preimage; dsimp only at h; rw [hasm] at h
        rw [extractRecursiveChildDigest_of_accepted hcR, ← hpreR]; exact h
      · rcases hv35 with h | h <;> simp [pC, h, checkEnvModeOf, _root_.Aggr.ValidatorMode.isBindingDischarged]
      · intro m
        have hbindEq : (checkEnvModeOf pC.ctx.validator (digestBytesToAddress pC.ctx.binding)).bindingOf =
            digestBytesToAddress pC.ctx.binding := by
          rcases hv35 with h | h <;> simp [pC, h, checkEnvModeOf, _root_.Aggr.ValidatorMode.bindingOf]
        simp only [memR, hval, digestBytesListMem, digestBytesListToList, List.mem_singleton,
          exists_eq_left, hbindEq, ctx.catalogMemberOf_checkEnv hpC hcov.child1Preimage]
        exact eq_comm
    · right
      rw [extractRecursiveChildDigest_of_accepted hcR, ← hpreR, ctx.stmt_catalog hpCat hcov.child1Preimage]
      congr 1; funext m
      rw [propext (ctx.catalogSet_canonical htr
        (by rw [aggrCheckCanonicalTree_val_eq_leaves htr]; exact hcov.rightSubjTree) m)]
      simp [memR, hval]
  have hUnion : ∀ m, ctx.catalogSet (aggrParseCatalog s.outputBytes).members m ↔ memL m ∨ memR m := by
    have hu := aggrAssertUnion_sound hvL hvR hun
    intro m
    rw [ctx.catalogSet_canonical hOT
      (by rw [aggrCheckCanonicalTree_val_eq_leaves hOT]; exact hcov.outSubjTree)]
    constructor
    · rintro ⟨d, hd, rfl⟩
      rcases (hu d).mp hd with hdl | hdr
      · exact Or.inl ⟨d, hdl, rfl⟩
      · exact Or.inr ⟨d, hdr, rfl⟩
    · rintro (⟨d, hdl, rfl⟩ | ⟨d, hdr, rfl⟩)
      · exact ⟨d, (hu d).mpr (Or.inl hdl), rfl⟩
      · exact ⟨d, (hu d).mpr (Or.inr hdr), rfl⟩
  have hStmtO : .catalogStmt (ctx.catalogSet (aggrParseCatalog s.outputBytes).members) =
      ctx.stmtOfDigest outDig := by
    rw [← hpreO]; exact (ctx.stmt_catalog hpOut hcov.outputBytes).symm
  refine ⟨castPureTree hStmtO (.catalogJoin hcL.child hcR.child subL subR hSL hSR hUnion), ?_⟩
  simp only [castPureTree_childWitnesses, PureAcceptedAggrTree.childWitnesses]

private def buildDynamicLinkStep
    {sem batchClaim allowedDigest outDig} {tbl : List ByteArray}
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    {s : AggrStepWitness}
    (hcov : AggrStepCovered tbl s)
    (hdl : verifyShapeDynamicLink 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest outDig s = 1)
    (hExt : PureVerifiedChild s.child0)
    (hEnv : Ix.Cert.Aggr.SecurityEnvelopeOk (toStarkParams (readSystem s.child0.vkBytes).val.params)) :
    { t : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outDig) //
      ∀ w ∈ t.childWitnesses,
        w = s.child0 ∨ ((aggrParseDynamicLink s.outputBytes).bridge ≠ .noBridge ∧ w = s.child1) } := by
  obtain ⟨hpreO, hpDL, hvkEq, hBrCert⟩ := verifyShapeDynamicLink_extract hdl
  set pDL := aggrParseDynamicLink s.outputBytes
  have hVk : digestBytesToAddress (bytesToAddr s.child0.vkBytes) =
      (ctx.dynLinkOf pDL).circuit.vkDigest := by
    rw [ctx.dynLink_vkDigest, hvkEq]
  have hStmtO : .dynamicLinkStmt (ctx.dynLinkOf pDL) = ctx.stmtOfDigest outDig := by
    rw [← hpreO]; exact (ctx.stmt_dynamicLink hpDL hcov.outputBytes).symm
  cases hbr : pDL.bridge with
  | noBridge =>
    have hNoBr : (ctx.dynLinkOf pDL).bridge?.isSome → (none : Option { wB : ChildProofWitness // PureVerifiedChild wB }).isSome := by
      intro hsome
      obtain ⟨bSpec, bBind, tgtConst, codec, certConst, hEq⟩ := ctx.dynLink_bridge_isSome hsome
      rw [hbr] at hEq; cases hEq
    let tree : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outDig) := castPureTree hStmtO
      (.dynamicLink hExt hEnv hVk none hNoBr (ctx.dynLink_valid hdl))
    refine ⟨tree, fun w hw => ?_⟩
    simp only [tree, castPureTree_childWitnesses, PureAcceptedAggrTree.childWitnesses,
      List.mem_singleton] at hw
    exact Or.inl hw
  | someBridge bSpec bBind tgtConst codec certConst =>
    have hCert := hBrCert bSpec bBind tgtConst codec certConst hbr
    let tree : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outDig) := castPureTree hStmtO
      (.dynamicLink hExt hEnv hVk (some ⟨s.child1, hCert⟩) (fun _ => rfl) (ctx.dynLink_valid hdl))
    refine ⟨tree, fun w hw => ?_⟩
    simp only [tree, castPureTree_childWitnesses, PureAcceptedAggrTree.childWitnesses,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨by simp, rfl⟩

private noncomputable def buildDischargeEvalMode2Step
    {sem batchClaim allowedDigest outDig} {tbl : List ByteArray}
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    {s : AggrStepWitness}
    (hcov : AggrStepCovered tbl s)
    (hsh : s.shape = 18)
    (rec0 : stepHasRecChild0 s = 1 →
      { t : PureAcceptedAggrTree sem batchClaim
          (ctx.stmtOfDigest (extractRecursiveChildDigest s.child0.claimsBytes)) //
        ∀ w ∈ t.childWitnesses, w ∈ t.childWitnesses })
    (rec1 : stepHasRecChild1 s = 1 →
      { t : PureAcceptedAggrTree sem batchClaim
          (ctx.stmtOfDigest (extractRecursiveChildDigest s.child1.claimsBytes)) //
        ∀ w ∈ t.childWitnesses, w ∈ t.childWitnesses })
    (hk1 : s.auxKind1 = 0 ∨ s.auxKind1 = 1)
    (hc0 : ChildDigestAccepted s.auxKind0 (parseAllowedBlob allowedDigest s.allowedBytes).val
      allowedDigest s.child0
      (verifyChildDigestWithFloor 1 s.auxKind0 (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child0).digest)
    (hc1 : ChildDigestAccepted s.auxKind1 (parseAllowedBlob allowedDigest s.allowedBytes).val
      allowedDigest s.child1
      (verifyChildDigestWithFloor 1 s.auxKind1 (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child1).digest)
    (hpre1 : packDigest (blake3HashBytes s.child1Preimage) =
      (verifyChildDigestWithFloor 1 s.auxKind1 (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child1).digest)
    (hpreO : packDigest (blake3HashBytes s.outputBytes) = outDig)
    (hp0 : (aggrParseEvalAssumed s.child0Preimage).ok = 1)
    (hpOut : (aggrParseEvalDischargeOut s.outputBytes (aggrParseEvalAssumed s.child0Preimage).tag
      (aggrParseEvalAssumed s.child0Preimage).ctx.validator).ok = 1)
    (hbind : (aggrParseEvalAssumed s.child0Preimage).ctx.binding =
      (aggrParseEvalDischargeOut s.outputBytes (aggrParseEvalAssumed s.child0Preimage).tag
        (aggrParseEvalAssumed s.child0Preimage).ctx.validator).ctx.binding)
    (htgt : (aggrParseEvalAssumed s.child0Preimage).target =
      (aggrParseEvalDischargeOut s.outputBytes (aggrParseEvalAssumed s.child0Preimage).tag
        (aggrParseEvalAssumed s.child0Preimage).ctx.validator).target)
    (hasm : (aggrParseEvalAssumed s.child0Preimage).assumptions =
      (aggrParseEvalDischargeOut s.outputBytes (aggrParseEvalAssumed s.child0Preimage).tag
        (aggrParseEvalAssumed s.child0Preimage).ctx.validator).assumptions)
    (hpreLeaf : packDigest (blake3HashBytes s.extraPreimage0) =
      packAddress (aggrExtractRemovedLeaf
        (aggrCheckCanonicalTree (aggrParseEvalAssumed s.child0Preimage).evalRoot s.leftSubjTreeBytes).val
        (aggrCheckOptionalTree (aggrParseEvalDischargeOut s.outputBytes
          (aggrParseEvalAssumed s.child0Preimage).tag
          (aggrParseEvalAssumed s.child0Preimage).ctx.validator).evalOpt s.rightSubjTreeBytes).val).removed)
    (hpLeaf : (aggrParseEvalAssumption s.extraPreimage0).ok = 1)
    (hv0Cases : (aggrParseEvalAssumed s.child0Preimage).ctx.validator = 10 ∨
      (aggrParseEvalAssumed s.child0Preimage).ctx.validator = 11 ∨
      (aggrParseEvalAssumed s.child0Preimage).ctx.validator = 12 ∨
      (aggrParseEvalAssumed s.child0Preimage).ctx.validator = 13)
    (hSub0 : { t : PureAcceptedAggrTree sem batchClaim
        (.checkEnv (checkEnvModeOf (aggrParseEvalAssumed s.child0Preimage).ctx.validator
            (digestBytesToAddress (aggrParseEvalAssumed s.child0Preimage).ctx.binding))
          (ctx.evalTargetSet (aggrParseEvalAssumed s.child0Preimage).tag (aggrParseEvalAssumed s.child0Preimage).target)
          (optAddrSet ctx.addrSet (aggrParseEvalAssumed s.child0Preimage).assumptions)
          (optAddrSet ctx.addrSet (aggrParseEvalAssumed s.child0Preimage).ctx.axioms)
          (ctx.evalSet (aggrParseEvalAssumed s.child0Preimage).evalRoot)
          (optLinkedSet ctx.linkedSet (aggrParseEvalAssumed s.child0Preimage).linked)) //
        ∀ w ∈ t.childWitnesses, w = s.child0 ∨
          (∃ h : stepHasRecChild0 s = 1, w ∈ (rec0 h).1.childWitnesses) })
    (hRemRel : _root_.Aggr.EvalRemoveRel
      (ctx.evalSet (aggrParseEvalAssumed s.child0Preimage).evalRoot)
      (optEvalSet ctx.evalSet (aggrParseEvalDischargeOut s.outputBytes
        (aggrParseEvalAssumed s.child0Preimage).tag
        (aggrParseEvalAssumed s.child0Preimage).ctx.validator).evalOpt)
      (ctx.evalLeafOf (aggrExtractRemovedLeaf
        (aggrCheckCanonicalTree (aggrParseEvalAssumed s.child0Preimage).evalRoot s.leftSubjTreeBytes).val
        (aggrCheckOptionalTree (aggrParseEvalDischargeOut s.outputBytes
          (aggrParseEvalAssumed s.child0Preimage).tag
          (aggrParseEvalAssumed s.child0Preimage).ctx.validator).evalOpt s.rightSubjTreeBytes).val).removed))
    (hpC1 : (aggrParseCheck s.child1Preimage).ok = 1)
    (hv3 : (aggrParseCheck s.child1Preimage).ctx.validator = 3)
    (hbd1 : (aggrParseEvalAssumed s.child0Preimage).ctx.binding = (aggrParseCheck s.child1Preimage).ctx.binding)
    (hasm1 : (aggrParseCheck s.child1Preimage).assumptions = .none)
    (heqRec : aggrVerifyEqCheckRecord (aggrParseCheck s.child1Preimage).root
      (aggrParseEvalAssumed s.child0Preimage).ctx.binding
      (aggrParseEvalAssumption s.extraPreimage0).lhs
      (aggrParseEvalAssumption s.extraPreimage0).rhs
      (aggrParseEvalAssumption s.extraPreimage0).typ
      s.extraPreimage1 s.extraPreimage2 = 1)
    (hlnkEq : (aggrParseEvalAssumed s.child0Preimage).linked =
      (aggrParseEvalDischargeOut s.outputBytes (aggrParseEvalAssumed s.child0Preimage).tag
        (aggrParseEvalAssumed s.child0Preimage).ctx.validator).linkedOpt)
    (hax : aggrAssertAxiomsMerge (aggrParseEvalAssumed s.child0Preimage).ctx.axioms
      (aggrParseCheck s.child1Preimage).ctx.axioms
      (aggrParseEvalDischargeOut s.outputBytes (aggrParseEvalAssumed s.child0Preimage).tag
        (aggrParseEvalAssumed s.child0Preimage).ctx.validator).ctx.axioms
      s.leftAxTreeBytes s.rightAxTreeBytes s.outAxTreeBytes = 1) :
    { t : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outDig) //
      ∀ w ∈ t.childWitnesses,
        w = s.child0 ∨ w = s.child1 ∨
        (∃ h : stepHasRecChild0 s = 1, w ∈ (rec0 h).1.childWitnesses) } := by
  set p0 := aggrParseEvalAssumed s.child0Preimage
  set pOut := aggrParseEvalDischargeOut s.outputBytes p0.tag p0.ctx.validator
  set tEval0 := aggrCheckCanonicalTree p0.evalRoot s.leftSubjTreeBytes
  set tEvalOut := aggrCheckOptionalTree pOut.evalOpt s.rightSubjTreeBytes
  set rem := aggrExtractRemovedLeaf tEval0.val tEvalOut.val
  set mode0 := checkEnvModeOf p0.ctx.validator (digestBytesToAddress p0.ctx.binding)
  set pC1 := aggrParseCheck s.child1Preimage
  have hiso := aggrParseEvalDischargeOut_isolation hpOut
  have hStmtC1 : ctx.stmtOfDigest
      (verifyChildDigestWithFloor 1 s.auxKind1 (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child1).digest =
      .checkEnv (.validated (digestBytesToAddress p0.ctx.binding))
        (fun x => x = digestBytesToAddress pC1.root) (fun _ => False)
        (optAddrSet ctx.addrSet pC1.ctx.axioms) (fun _ => False) (fun _ => False) := by
    have h := ctx.stmt_check hpC1 hcov.child1Preimage; dsimp only at h; rw [hv3, hasm1, ← hbd1] at h
    rw [← hpre1]; exact h
  have hEvalValid : sem.EvalValid mode0.bindingOf
      (optAddrSet ctx.addrSet pC1.ctx.axioms) (ctx.evalLeafOf rem.removed) := by
    have hSub1 : PureAcceptedAggrTree sem batchClaim
        (.checkEnv (.validated (digestBytesToAddress p0.ctx.binding))
          (fun x => x = digestBytesToAddress pC1.root) (fun _ => False)
          (optAddrSet ctx.addrSet pC1.ctx.axioms) (fun _ => False) (fun _ => False)) := by
      by_cases h1 : s.auxKind1 = 0
      · have hc1' : ChildDigestAccepted 0 (parseAllowedBlob allowedDigest s.allowedBytes).val
            allowedDigest s.child1
            (verifyChildDigestWithFloor 1 s.auxKind1 (parseAllowedBlob allowedDigest s.allowedBytes).val
              allowedDigest s.child1).digest := by
          simpa [h1] using hc1
        exact castPureTree hStmtC1 (ixvmLeafFactToPureTree batchClaim hc1'.child (ctx.ixvmLeaf_sound hc1')).1
      · have h1' : s.auxKind1 = 1 := hk1.resolve_left h1
        have hr1 : stepHasRecChild1 s = 1 := by simp [stepHasRecChild1, hsh, h1']
        have hc1' : ChildDigestAccepted 1 (parseAllowedBlob allowedDigest s.allowedBytes).val
            allowedDigest s.child1
            (verifyChildDigestWithFloor 1 s.auxKind1 (parseAllowedBlob allowedDigest s.allowedBytes).val
              allowedDigest s.child1).digest := by
          simpa [h1'] using hc1
        have hEq := (congrArg ctx.stmtOfDigest (extractRecursiveChildDigest_of_accepted hc1')).trans hStmtC1
        exact castPureTree hEq (rec1 hr1).1
    have hHolds := _root_.Aggr.aggrDerivation19_invariant hSub1.toDerivation19
    have hChk : sem.Checked (digestBytesToAddress p0.ctx.binding)
        (optAddrSet ctx.addrSet pC1.ctx.axioms) (fun _ => False) (fun _ => False)
        (digestBytesToAddress pC1.root) :=
      hHolds.1 trivial (digestBytesToAddress pC1.root) rfl
    rw [checkEnvModeOf_bindingOf_eval hv0Cases]
    exact ctx.eqCheck_to_evalValid hcov.extraPreimage0 hpreLeaf hpLeaf heqRec hChk
  let tD : PureAcceptedAggrTree sem batchClaim
      (.evalDischargerStmt mode0.bindingOf (optAddrSet ctx.addrSet pC1.ctx.axioms)
        (ctx.evalLeafOf rem.removed)) := .evalDischargerLeaf hc1.child hEvalValid
  have hAx := aggrAssertAxiomsMerge_sound ctx.addrSet_canonical
    hcov.leftAxTree hcov.rightAxTree hcov.outAxTree hax
  cases heval : pOut.evalOpt with
  | some evalAfter =>
    have hvalEq : pOut.ctx.validator = p0.ctx.validator := by
      rcases (aggrParseEvalAssumed_valid hp0).2 with ⟨_, hnone⟩ | ⟨h1213, _⟩
      · have hlo : pOut.linkedOpt = .none := hlnkEq.symm.trans hnone
        exact (hiso.2.2.2.2.2 ⟨⟨evalAfter, heval⟩, hlo⟩).2
      · exact (hiso.2.2.1 h1213).1
    have hStmtOut :
        .checkEnv mode0 (ctx.evalTargetSet p0.tag p0.target) (optAddrSet ctx.addrSet p0.assumptions)
          (optAddrSet ctx.addrSet pOut.ctx.axioms) (optEvalSet ctx.evalSet pOut.evalOpt)
          (optLinkedSet ctx.linkedSet p0.linked) =
        ctx.stmtOfDigest outDig := by
      have h := ctx.stmt_evalDischargeOut hpOut hcov.outputBytes; dsimp only at h
      rw [hvalEq, ← hbind, ← htgt, ← hasm, ← hlnkEq] at h
      rw [← hpreO]; exact h.symm
    let tree := castPureTree hStmtOut
      (.dischargeEvalStep hc0.child hc1.child (checkEnvModeOf_canDischargeEval hv0Cases)
        hSub0.1 tD hRemRel hAx)
    refine ⟨tree, fun w hw => ?_⟩
    simp only [tree, tD, castPureTree_childWitnesses, PureAcceptedAggrTree.childWitnesses,
      List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | h0 | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rcases hSub0.2 w h0 with rfl | hrec
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hrec)
    · exact Or.inr (Or.inl rfl)
  | none =>
    have hRemNone : _root_.Aggr.EvalRemoveRel (ctx.evalSet p0.evalRoot) (fun _ => False)
        (ctx.evalLeafOf rem.removed) := by
      simpa [heval, optEvalSet] using hRemRel
    by_cases h1011 : p0.ctx.validator = 10 ∨ p0.ctx.validator = 11
    · have hnone : p0.linked = .none := by
        rcases (aggrParseEvalAssumed_valid hp0).2 with ⟨_, hn⟩ | ⟨h1213, _⟩
        · exact hn
        · dsimp only [p0] at h1011
          rcases h1011 with h | h <;> rcases h1213 with h' | h' <;> omega
      have hlo : pOut.linkedOpt = .none := hlnkEq.symm.trans hnone
      have h1415 := hiso.2.2.2.2.1 ⟨heval, hlo⟩
      have hvOut : pOut.ctx.validator = p0.ctx.validator + 4 := by
        rcases h1415 with ⟨h10, h14⟩ | ⟨h11, h15⟩
        · change (aggrParseEvalDischargeOut s.outputBytes p0.tag p0.ctx.validator).ctx.validator = p0.ctx.validator + 4
          rw [h14, h10]
        · change (aggrParseEvalDischargeOut s.outputBytes p0.tag p0.ctx.validator).ctx.validator = p0.ctx.validator + 4
          rw [h15, h11]
      have hSub0Eq :
          (_root_.Aggr.AggrNodeStmt.checkEnv mode0 (ctx.evalTargetSet p0.tag p0.target)
            (optAddrSet ctx.addrSet p0.assumptions)
            (optAddrSet ctx.addrSet p0.ctx.axioms) (ctx.evalSet p0.evalRoot)
            (optLinkedSet ctx.linkedSet p0.linked) :
            _root_.Aggr.AggrNodeStmt _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
              _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
              Ix.DynamicLink.LinkedCircuitEntry) =
          .checkEnv mode0 (ctx.evalTargetSet p0.tag p0.target)
            (optAddrSet ctx.addrSet p0.assumptions)
            (optAddrSet ctx.addrSet p0.ctx.axioms) (ctx.evalSet p0.evalRoot) (fun _ => False) := by
        rw [hnone]; rfl
      let hSub0' := castPureTree hSub0Eq hSub0.1
      have hStmtOut :
          .checkEnv (checkEnvModeOf (p0.ctx.validator + 4) (digestBytesToAddress p0.ctx.binding))
            (ctx.evalTargetSet p0.tag p0.target) (optAddrSet ctx.addrSet p0.assumptions)
            (optAddrSet ctx.addrSet pOut.ctx.axioms) (fun _ => False) (fun _ => False) =
          ctx.stmtOfDigest outDig := by
        have h := ctx.stmt_evalDischargeOut hpOut hcov.outputBytes; dsimp only at h
        rw [hvOut, heval, hlo, ← hbind, ← htgt, ← hasm] at h
        rw [← hpreO]; exact h.symm
      let tree := castPureTree hStmtOut
        (.dischargeEvalAll hc0.child hc1.child (checkEnvModeOf_dischargeAllEvals h1011)
          hSub0' tD hRemNone hAx)
      refine ⟨tree, fun w hw => ?_⟩
      simp only [tree, tD, hSub0', castPureTree_childWitnesses, PureAcceptedAggrTree.childWitnesses,
        List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | h0 | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases hSub0.2 w h0 with rfl | hrec
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hrec)
      · exact Or.inr (Or.inl rfl)
    · have h1213 : p0.ctx.validator = 12 ∨ p0.ctx.validator = 13 := by
        rcases (aggrParseEvalAssumed_valid hp0).2 with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h h1011
        · exact h
      have hvEq : pOut.ctx.validator = p0.ctx.validator := (hiso.2.2.1 h1213).1
      have hStmtOut :
          .checkEnv mode0 (ctx.evalTargetSet p0.tag p0.target) (optAddrSet ctx.addrSet p0.assumptions)
            (optAddrSet ctx.addrSet pOut.ctx.axioms) (fun _ => False)
            (optLinkedSet ctx.linkedSet p0.linked) =
          ctx.stmtOfDigest outDig := by
        have h := ctx.stmt_evalDischargeOut hpOut hcov.outputBytes; dsimp only at h
        rw [hvEq, heval, ← hbind, ← htgt, ← hasm, ← hlnkEq] at h
        rw [← hpreO]; exact h.symm
      let tree := castPureTree hStmtOut
        (.dischargeEvalLinkedFinal hc0.child hc1.child (checkEnvModeOf_isLinked_1213 h1213)
          hSub0.1 tD hRemNone hAx)
      refine ⟨tree, fun w hw => ?_⟩
      simp only [tree, tD, castPureTree_childWitnesses, PureAcceptedAggrTree.childWitnesses,
        List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | h0 | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases hSub0.2 w h0 with rfl | hrec
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hrec)
      · exact Or.inr (Or.inl rfl)

private noncomputable def buildDischargeEvalStep
    {sem batchClaim allowedDigest outDig} {tbl : List ByteArray}
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    {s : AggrStepWitness}
    (hcov : AggrStepCovered tbl s)
    (hsh : s.shape = 18)
    (hde : verifyShapeDischargeEval 1 (parseAllowedBlob allowedDigest s.allowedBytes).val allowedDigest outDig s = 1)
    (rec0 : stepHasRecChild0 s = 1 →
      { t : PureAcceptedAggrTree sem batchClaim
          (ctx.stmtOfDigest (extractRecursiveChildDigest s.child0.claimsBytes)) //
        ∀ w ∈ t.childWitnesses, w ∈ t.childWitnesses })
    (rec1 : stepHasRecChild1 s = 1 →
      { t : PureAcceptedAggrTree sem batchClaim
          (ctx.stmtOfDigest (extractRecursiveChildDigest s.child1.claimsBytes)) //
        ∀ w ∈ t.childWitnesses, w ∈ t.childWitnesses }) :
    { t : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outDig) //
      ∀ w ∈ t.childWitnesses,
        w = s.child0 ∨ w = s.child1 ∨
        (∃ h : stepHasRecChild0 s = 1, w ∈ (rec0 h).1.childWitnesses) ∨
        (∃ h : stepHasRecChild1 s = 1, w ∈ (rec1 h).1.childWitnesses) } := by
  obtain ⟨hk0, hk1, hc0, hc1, hpre0, hpre1, hpreO, hp0, hpOut,
    _, hbind, htgt, hasm, ht0, ht1, hrem, hpreLeaf, hpLeaf, hmodes⟩ :=
    verifyShapeDischargeEval_extract hde
  set p0 := aggrParseEvalAssumed s.child0Preimage
  set pOut := aggrParseEvalDischargeOut s.outputBytes p0.tag p0.ctx.validator
  set tEval0 := aggrCheckCanonicalTree p0.evalRoot s.leftSubjTreeBytes
  set tEvalOut := aggrCheckOptionalTree pOut.evalOpt s.rightSubjTreeBytes
  set rem := aggrExtractRemovedLeaf tEval0.val tEvalOut.val
  set pLeaf := aggrParseEvalAssumption s.extraPreimage0
  set mode0 := checkEnvModeOf p0.ctx.validator (digestBytesToAddress p0.ctx.binding)
  have hv0Cases : p0.ctx.validator = 10 ∨ p0.ctx.validator = 11 ∨
      p0.ctx.validator = 12 ∨ p0.ctx.validator = 13 := by
    rcases (aggrParseEvalAssumed_valid hp0).2 with ⟨h1011, _⟩ | ⟨h1213, _⟩
    · rcases h1011 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases h1213 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  have hStmt0 : ctx.stmtOfDigest
      (verifyChildDigestWithFloor 1 s.auxKind0 (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child0).digest =
      .checkEnv mode0 (ctx.evalTargetSet p0.tag p0.target) (optAddrSet ctx.addrSet p0.assumptions)
        (optAddrSet ctx.addrSet p0.ctx.axioms) (ctx.evalSet p0.evalRoot)
        (optLinkedSet ctx.linkedSet p0.linked) := by
    rw [← hpre0]; exact ctx.stmt_evalAssumed hp0 hcov.child0Preimage
  have hSub0 : { t : PureAcceptedAggrTree sem batchClaim
      (.checkEnv mode0 (ctx.evalTargetSet p0.tag p0.target) (optAddrSet ctx.addrSet p0.assumptions)
        (optAddrSet ctx.addrSet p0.ctx.axioms) (ctx.evalSet p0.evalRoot)
        (optLinkedSet ctx.linkedSet p0.linked)) //
      ∀ w ∈ t.childWitnesses, w = s.child0 ∨
        (∃ h : stepHasRecChild0 s = 1, w ∈ (rec0 h).1.childWitnesses) } := by
    by_cases h0 : s.auxKind0 = 0
    · have hc0' : ChildDigestAccepted 0 (parseAllowedBlob allowedDigest s.allowedBytes).val
          allowedDigest s.child0
          (verifyChildDigestWithFloor 1 s.auxKind0 (parseAllowedBlob allowedDigest s.allowedBytes).val
            allowedDigest s.child0).digest := by
        simpa [h0] using hc0
      let lf := ixvmLeafFactToPureTree batchClaim hc0'.child (ctx.ixvmLeaf_sound hc0')
      refine ⟨castPureTree hStmt0 lf.1, fun w hw => ?_⟩
      rw [castPureTree_childWitnesses] at hw
      exact Or.inl (lf.2 w hw)
    · have h1 : s.auxKind0 = 1 := hk0.resolve_left h0
      have hr0 : stepHasRecChild0 s = 1 := by simp [stepHasRecChild0, hsh, h1]
      have hc0' : ChildDigestAccepted 1 (parseAllowedBlob allowedDigest s.allowedBytes).val
          allowedDigest s.child0
          (verifyChildDigestWithFloor 1 s.auxKind0 (parseAllowedBlob allowedDigest s.allowedBytes).val
            allowedDigest s.child0).digest := by
        simpa [h1] using hc0
      have hEq : ctx.stmtOfDigest (extractRecursiveChildDigest s.child0.claimsBytes) =
          .checkEnv mode0 (ctx.evalTargetSet p0.tag p0.target) (optAddrSet ctx.addrSet p0.assumptions)
            (optAddrSet ctx.addrSet p0.ctx.axioms) (ctx.evalSet p0.evalRoot)
            (optLinkedSet ctx.linkedSet p0.linked) := by
        rw [extractRecursiveChildDigest_of_accepted hc0']; exact hStmt0
      refine ⟨castPureTree hEq (rec0 hr0).1, fun w hw => ?_⟩
      rw [castPureTree_childWitnesses] at hw
      exact Or.inr ⟨hr0, hw⟩
  have hRemRel := evalRemoveRel_of_canonical ctx.evalSet_canonical ctx.evalLeafOf_inj ht0 ht1
    hcov.leftSubjTree hcov.rightSubjTree (hcov.2 hsh) hrem
  have hiso := aggrParseEvalDischargeOut_isolation hpOut
  by_cases h228 : (readU8 s.child1Preimage).val = 228
  · have hm2 := hmodes.resolve_right fun h => by rw [h228] at h; cases h.1
    obtain ⟨_, hpC1, hv3, _, hbd1, hasm1, heqRec, hlnkEq, hax⟩ := hm2
    let res := buildDischargeEvalMode2Step ctx hcov hsh rec0 rec1 hk1 hc0 hc1 hpre1 hpreO hp0 hpOut
      hbind htgt hasm hpreLeaf hpLeaf hv0Cases hSub0 hRemRel hpC1 hv3 hbd1 hasm1 heqRec hlnkEq hax
    refine ⟨res.1, fun w hw => ?_⟩
    rcases res.2 w hw with rfl | rfl | h0
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl h0))
  · have hm3 := hmodes.resolve_left fun h => h228 h.1
    set pDL := aggrParseDynamicLink s.child1Preimage
    have hk1eq : s.auxKind1 = 1 := hm3.2.1
    have hpDL : pDL.ok = 1 := hm3.2.2.1
    have hr1 : stepHasRecChild1 s = 1 := by simp [stepHasRecChild1, hsh, hk1eq]
    have hc1' : ChildDigestAccepted 1 (parseAllowedBlob allowedDigest s.allowedBytes).val
        allowedDigest s.child1
        (verifyChildDigestWithFloor 1 s.auxKind1 (parseAllowedBlob allowedDigest s.allowedBytes).val
          allowedDigest s.child1).digest := by
      simpa [hk1eq] using hc1
    have hStmtDL : ctx.stmtOfDigest (extractRecursiveChildDigest s.child1.claimsBytes) =
        .dynamicLinkStmt (ctx.dynLinkOf pDL) := by
      rw [extractRecursiveChildDigest_of_accepted hc1', ← hpre1]; exact ctx.stmt_dynamicLink hpDL hcov.child1Preimage
    have hAxEq : p0.ctx.axioms = pOut.ctx.axioms := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hax⟩ := hm3.2.2.2
      unfold aggrAssertAxiomsMerge at hax
      cases ha0 : p0.ctx.axioms with
      | none => rw [ha0] at hax; exact (optAddrEq_eq_one_iff .none pOut.ctx.axioms).mp hax
      | some a => rw [ha0] at hax; exact (optAddrEq_eq_one_iff (.some a) pOut.ctx.axioms).mp hax
    have hSomeLnk : ∃ r, pOut.linkedOpt = .some r := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlnkMerge, _⟩ := hm3.2.2.2
      cases hlo : pOut.linkedOpt with
      | none => simp [hlo, aggrAssertLinkedMerge] at hlnkMerge
      | some r => exact ⟨r, rfl⟩
    have hvOut : pOut.ctx.validator = if p0.ctx.validator = 10 ∨ p0.ctx.validator = 12 then 12 else 13 := by
      rcases hiso.2.2.2.1 hSomeLnk with ⟨h1012, h12⟩ | ⟨h1113, h13⟩
      · simp only [pOut, h1012, h12, ↓reduceIte]
      · have hnot : ¬ (p0.ctx.validator = 10 ∨ p0.ctx.validator = 12) := by
          rcases h1113 with h | h <;> simp [p0, h]
        simp only [pOut, hnot, h13, ↓reduceIte]
    cases hbr : pDL.bridge with
    | noBridge =>
      exfalso
      obtain ⟨_, _, _, _, _, _, _, _, hbr', _⟩ := hm3.2.2.2
      rw [hbr] at hbr'; cases hbr'
    | someBridge dlSpec dlBind tgtConst codec certConst =>
      set entryAddr := aggrLinkedEntryAddr pDL.vkDigest pDL.entryIdx codec tgtConst certConst
        pLeaf.typ dlSpec dlBind
      obtain ⟨hMemEntry, hMemEntryLeaf⟩ := hcov.linkedEntry hbr
      have hRecAndLnk : sem.LinkedRecords (ctx.dynLinkOf pDL) mode0.bindingOf
          (ctx.evalLeafOf rem.removed) (ctx.linkedEntryOf entryAddr) ∧
          _root_.Aggr.LinkedMergeRel (optLinkedSet ctx.linkedSet p0.linked)
            (ctx.linkedEntryOf entryAddr) (optLinkedSet ctx.linkedSet pOut.linkedOpt) := by
        obtain ⟨leafVk, leafEntry, dlSpec', dlBind', tgtConst', codec', certConst',
          hcirc, hbr', hvk, hent, hsp, hbd, hcod, hpin, hpout, hlnkMerge, _⟩ := hm3.2.2.2
        rw [hbr] at hbr'
        injection hbr' with e1 e2 e3 e4 e5
        subst e1; subst e2; subst e3; subst e4; subst e5
        refine ⟨?_, aggrAssertLinkedMerge_some_sound ctx.linkedSet_leaf ctx.linkedSet_canonical
          (validDigestBytes_bytesToAddr _) hMemEntryLeaf hcov.leftAsmTree hcov.rightAsmTree hlnkMerge⟩
        rw [checkEnvModeOf_bindingOf_eval hv0Cases]
        exact ctx.linkedRecords_sound hcov.extraPreimage0 hMemEntry hpreLeaf rfl hpLeaf hcirc hbr
          hvk hent hsp hbd hcod hpin hpout
      have hStmtOut :
          .checkEnv (checkEnvModeOf (if p0.ctx.validator = 10 ∨ p0.ctx.validator = 12 then 12 else 13)
              (digestBytesToAddress p0.ctx.binding))
            (ctx.evalTargetSet p0.tag p0.target) (optAddrSet ctx.addrSet p0.assumptions)
            (optAddrSet ctx.addrSet p0.ctx.axioms) (optEvalSet ctx.evalSet pOut.evalOpt)
            (optLinkedSet ctx.linkedSet pOut.linkedOpt) =
          ctx.stmtOfDigest outDig := by
        have h := ctx.stmt_evalDischargeOut hpOut hcov.outputBytes; dsimp only at h
        rw [hvOut, ← hbind, ← htgt, ← hasm, ← hAxEq] at h
        rw [← hpreO]; exact h.symm
      let tree := castPureTree hStmtOut
        (.dischargeEvalViaDynamicLink hc0.child hc1.child (checkEnvModeOf_toLinkedMode hv0Cases)
          hSub0.1 (castPureTree hStmtDL (rec1 hr1).1) hRemRel hRecAndLnk.1 hRecAndLnk.2)
      refine ⟨tree, fun w hw => ?_⟩
      simp only [tree, castPureTree_childWitnesses, PureAcceptedAggrTree.childWitnesses,
        List.cons_append, List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | rfl | h0 | h1
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases hSub0.2 w h0 with rfl | hrec
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl hrec))
      · exact Or.inr (Or.inr (Or.inr ⟨hr1, h1⟩))

/-- Single-step concrete 19-shape builder: given `AggregateStepAccepted allowedDigest outDig s`,
witness-local coverage `AggrStepCovered tbl s`, and recursive tree builders `rec0`/`rec1` for any
`kind = 1` children of `s`, constructs `PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outDig)`
together with child-witness provenance across all 19 shapes (`0..18`). -/
private noncomputable def buildStepPureWithWitnesses
    {sem batchClaim allowedDigest outDig} {tbl : List ByteArray}
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    {s : AggrStepWitness}
    (hcov : AggrStepCovered tbl s)
    (hstep : AggregateStepAccepted allowedDigest outDig s)
    (rec0 : stepHasRecChild0 s = 1 →
      { t : PureAcceptedAggrTree sem batchClaim
          (ctx.stmtOfDigest (extractRecursiveChildDigest s.child0.claimsBytes)) //
        ∀ w ∈ t.childWitnesses, w ∈ t.childWitnesses })
    (rec1 : stepHasRecChild1 s = 1 →
      { t : PureAcceptedAggrTree sem batchClaim
          (ctx.stmtOfDigest (extractRecursiveChildDigest s.child1.claimsBytes)) //
        ∀ w ∈ t.childWitnesses, w ∈ t.childWitnesses }) :
    { t : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outDig) //
      ∀ w ∈ t.childWitnesses,
        StepUsesChild s w ∨
        (∃ h : stepHasRecChild0 s = 1, w ∈ (rec0 h).1.childWitnesses) ∨
        (∃ h : stepHasRecChild1 s = 1, w ∈ (rec1 h).1.childWitnesses) } := by
  have hp := hstep.shape_post
  have hlt := hstep.shape_lt_19
  match hsh : s.shape with
  | 0 =>
    simp only [hsh] at hp
    let leaf := ixvmLeafFactToPureTree batchClaim hp.child (ctx.ixvmLeaf_sound hp)
    refine ⟨.wrap false hp.child leaf.1, fun w hw => ?_⟩
    simp only [PureAcceptedAggrTree.childWitnesses, List.mem_cons] at hw
    rcases hw with rfl | hmem
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh, leaf.2 w hmem])
  | 1 =>
    simp only [hsh] at hp
    have hr0 : stepHasRecChild0 s = 1 := by simp [stepHasRecChild0, hsh]
    let sub := (rec0 hr0).1
    refine ⟨.wrap true hp.child (castPureTree (congrArg ctx.stmtOfDigest (extractRecursiveChildDigest_of_accepted hp)) sub), fun w hw => ?_⟩
    simp only [PureAcceptedAggrTree.childWitnesses, castPureTree_childWitnesses, List.mem_cons] at hw
    rcases hw with rfl | hmem
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inr (Or.inl ⟨hr0, hmem⟩)
  | 2 =>
    simp only [hsh] at hp; obtain ⟨hpf, hcL, hcR⟩ := hp
    let lTree := ixvmLeafFactToPureTree batchClaim hcL.child (ctx.ixvmLeaf_sound hcL)
    let rTree := ixvmLeafFactToPureTree batchClaim hcR.child (ctx.ixvmLeaf_sound hcR)
    let res := buildPairFlatStep ctx hcov hpf hcL hcR lTree.1 rTree.1
    refine ⟨res.1, fun w hw => ?_⟩
    rw [res.2] at hw; simp only [List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | rfl | hL | hR
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh, lTree.2 w hL])
    · exact Or.inl (by simp [StepUsesChild, hsh, rTree.2 w hR])
  | 3 =>
    simp only [hsh] at hp; obtain ⟨hpf, hcL, hcR⟩ := hp
    have hr1 : stepHasRecChild1 s = 1 := by simp [stepHasRecChild1, hsh]
    let lTree := ixvmLeafFactToPureTree batchClaim hcL.child (ctx.ixvmLeaf_sound hcL)
    let rTree := castPureTree (congrArg ctx.stmtOfDigest (extractRecursiveChildDigest_of_accepted hcR)) (rec1 hr1).1
    let res := buildPairFlatStep ctx hcov hpf hcL hcR lTree.1 rTree
    refine ⟨res.1, fun w hw => ?_⟩
    rw [res.2] at hw; simp only [rTree, castPureTree_childWitnesses, List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | rfl | hL | hR
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh, lTree.2 w hL])
    · exact Or.inr (Or.inr ⟨hr1, hR⟩)
  | 4 =>
    simp only [hsh] at hp; obtain ⟨hpf, hcL, hcR⟩ := hp
    have hr0 : stepHasRecChild0 s = 1 := by simp [stepHasRecChild0, hsh]
    let lTree := castPureTree (congrArg ctx.stmtOfDigest (extractRecursiveChildDigest_of_accepted hcL)) (rec0 hr0).1
    let rTree := ixvmLeafFactToPureTree batchClaim hcR.child (ctx.ixvmLeaf_sound hcR)
    let res := buildPairFlatStep ctx hcov hpf hcL hcR lTree rTree.1
    refine ⟨res.1, fun w hw => ?_⟩
    rw [res.2] at hw; simp only [lTree, castPureTree_childWitnesses, List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | rfl | hL | hR
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inr (Or.inl ⟨hr0, hL⟩)
    · exact Or.inl (by simp [StepUsesChild, hsh, rTree.2 w hR])
  | 5 =>
    simp only [hsh] at hp; obtain ⟨hpf, hcL, hcR⟩ := hp
    have hr0 : stepHasRecChild0 s = 1 := by simp [stepHasRecChild0, hsh]
    have hr1 : stepHasRecChild1 s = 1 := by simp [stepHasRecChild1, hsh]
    let lTree := castPureTree (congrArg ctx.stmtOfDigest (extractRecursiveChildDigest_of_accepted hcL)) (rec0 hr0).1
    let rTree := castPureTree (congrArg ctx.stmtOfDigest (extractRecursiveChildDigest_of_accepted hcR)) (rec1 hr1).1
    let res := buildPairFlatStep ctx hcov hpf hcL hcR lTree rTree
    refine ⟨res.1, fun w hw => ?_⟩
    rw [res.2] at hw; simp only [lTree, rTree, castPureTree_childWitnesses, List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | rfl | hL | hR
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inr (Or.inl ⟨hr0, hL⟩)
    · exact Or.inr (Or.inr ⟨hr1, hR⟩)
  | 6 =>
    simp only [hsh] at hp; obtain ⟨hps, hcL, hcR⟩ := hp
    let lTree := ixvmLeafFactToPureTree batchClaim hcL.child (ctx.ixvmLeaf_sound hcL)
    let rTree := ixvmLeafFactToPureTree batchClaim hcR.child (ctx.ixvmLeaf_sound hcR)
    let res := buildPairStructuralStep ctx hcov hps hcL hcR lTree.1 rTree.1
    refine ⟨res.1, fun w hw => ?_⟩
    rw [res.2] at hw; simp only [List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | rfl | hL | hR
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh, lTree.2 w hL])
    · exact Or.inl (by simp [StepUsesChild, hsh, rTree.2 w hR])
  | 7 =>
    simp only [hsh] at hp; obtain ⟨hps, hcL, hcR⟩ := hp
    have hr1 : stepHasRecChild1 s = 1 := by simp [stepHasRecChild1, hsh]
    let lTree := ixvmLeafFactToPureTree batchClaim hcL.child (ctx.ixvmLeaf_sound hcL)
    let rTree := castPureTree (congrArg ctx.stmtOfDigest (extractRecursiveChildDigest_of_accepted hcR)) (rec1 hr1).1
    let res := buildPairStructuralStep ctx hcov hps hcL hcR lTree.1 rTree
    refine ⟨res.1, fun w hw => ?_⟩
    rw [res.2] at hw; simp only [rTree, castPureTree_childWitnesses, List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | rfl | hL | hR
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh, lTree.2 w hL])
    · exact Or.inr (Or.inr ⟨hr1, hR⟩)
  | 8 =>
    simp only [hsh] at hp; obtain ⟨hps, hcL, hcR⟩ := hp
    have hr0 : stepHasRecChild0 s = 1 := by simp [stepHasRecChild0, hsh]
    let lTree := castPureTree (congrArg ctx.stmtOfDigest (extractRecursiveChildDigest_of_accepted hcL)) (rec0 hr0).1
    let rTree := ixvmLeafFactToPureTree batchClaim hcR.child (ctx.ixvmLeaf_sound hcR)
    let res := buildPairStructuralStep ctx hcov hps hcL hcR lTree rTree.1
    refine ⟨res.1, fun w hw => ?_⟩
    rw [res.2] at hw; simp only [lTree, castPureTree_childWitnesses, List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | rfl | hL | hR
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inr (Or.inl ⟨hr0, hL⟩)
    · exact Or.inl (by simp [StepUsesChild, hsh, rTree.2 w hR])
  | 9 =>
    simp only [hsh] at hp; obtain ⟨hps, hcL, hcR⟩ := hp
    have hr0 : stepHasRecChild0 s = 1 := by simp [stepHasRecChild0, hsh]
    have hr1 : stepHasRecChild1 s = 1 := by simp [stepHasRecChild1, hsh]
    let lTree := castPureTree (congrArg ctx.stmtOfDigest (extractRecursiveChildDigest_of_accepted hcL)) (rec0 hr0).1
    let rTree := castPureTree (congrArg ctx.stmtOfDigest (extractRecursiveChildDigest_of_accepted hcR)) (rec1 hr1).1
    let res := buildPairStructuralStep ctx hcov hps hcL hcR lTree rTree
    refine ⟨res.1, fun w hw => ?_⟩
    rw [res.2] at hw; simp only [lTree, rTree, castPureTree_childWitnesses, List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | rfl | hL | hR
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inr (Or.inl ⟨hr0, hL⟩)
    · exact Or.inr (Or.inr ⟨hr1, hR⟩)
  | 10 =>
    simp only [hsh] at hp; obtain ⟨hrl, _, _, _, _, _⟩ := hp
    let res := buildRangeLeafStep ctx hcov hrl
    refine ⟨res.1, fun w hw => ?_⟩
    rw [res.2] at hw; cases hw
  | 11 =>
    simp only [hsh] at hp; obtain ⟨hrj, hcL, hcR, _⟩ := hp
    have hr0 : stepHasRecChild0 s = 1 := by simp [stepHasRecChild0, hsh]
    have hr1 : stepHasRecChild1 s = 1 := by simp [stepHasRecChild1, hsh]
    let res := buildRangeJoinStep ctx hcov hrj hcL hcR (rec0 hr0).1 (rec1 hr1).1
    refine ⟨res.1, fun w hw => ?_⟩
    rw [res.2] at hw; simp only [List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | rfl | hL | hR
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inr (Or.inl ⟨hr0, hL⟩)
    · exact Or.inr (Or.inr ⟨hr1, hR⟩)
  | 12 =>
    simp only [hsh] at hp; obtain ⟨hrr, hc0, _, _⟩ := hp
    have hr0 : stepHasRecChild0 s = 1 := by simp [stepHasRecChild0, hsh]
    let res := buildRangeRootStep ctx hcov hrr hc0 (rec0 hr0).1
    refine ⟨res.1, fun w hw => ?_⟩
    rw [res.2] at hw; simp only [List.mem_cons] at hw
    rcases hw with rfl | hSub
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inr (Or.inl ⟨hr0, hSub⟩)
  | 13 =>
    simp only [hsh] at hp; obtain ⟨hdb, hc0, hcB, _, _⟩ := hp
    let tC := ixvmLeafFactToPureTree batchClaim hc0.child (ctx.ixvmLeaf_sound hc0)
    let res := buildDischargeBindingStep ctx hcov hdb hc0 hcB tC.1
    refine ⟨res.1, fun w hw => ?_⟩
    rcases res.2 w hw with rfl | rfl | hC
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh, tC.2 w hC])
  | 14 =>
    simp only [hsh] at hp; obtain ⟨hdb, hc0, hcB, _, _⟩ := hp
    have hr0 : stepHasRecChild0 s = 1 := by simp [stepHasRecChild0, hsh]
    let tC := castPureTree (congrArg ctx.stmtOfDigest (extractRecursiveChildDigest_of_accepted hc0)) (rec0 hr0).1
    let res := buildDischargeBindingStep ctx hcov hdb hc0 hcB tC
    refine ⟨res.1, fun w hw => ?_⟩
    rcases res.2 w hw with rfl | rfl | hC
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · rw [castPureTree_childWitnesses] at hC; exact Or.inr (Or.inl ⟨hr0, hC⟩)
  | 15 =>
    simp only [hsh] at hp; obtain ⟨hcb, hcL, hcR, _⟩ := hp
    have hr0 : stepHasRecChild0 s = 1 := by simp [stepHasRecChild0, hsh]
    have hr1 : stepHasRecChild1 s = 1 := by simp [stepHasRecChild1, hsh]
    let res := buildCrossBindingStep ctx hcov hcb hcL hcR (rec0 hr0).1 (rec1 hr1).1
    refine ⟨res.1, fun w hw => ?_⟩
    rw [res.2] at hw; simp only [List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | rfl | hL | hR
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inr (Or.inl ⟨hr0, hL⟩)
    · exact Or.inr (Or.inr ⟨hr1, hR⟩)
  | 16 =>
    simp only [hsh] at hp; obtain ⟨hcj, hcL, hcR⟩ := hp
    have hr0 : stepHasRecChild0 s = 1 := by simp [stepHasRecChild0, hsh]
    have hr1 : stepHasRecChild1 s = 1 := by simp [stepHasRecChild1, hsh]
    let res := buildCatalogJoinStep ctx hcov hcj hcL hcR (rec0 hr0).1 (rec1 hr1).1
    refine ⟨res.1, fun w hw => ?_⟩
    rw [res.2] at hw; simp only [List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | rfl | hL | hR
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inr (Or.inl ⟨hr0, hL⟩)
    · exact Or.inr (Or.inr ⟨hr1, hR⟩)
  | 17 =>
    simp only [hsh] at hp; obtain ⟨hdl, hExt, hEnv⟩ := hp
    let res := buildDynamicLinkStep ctx hcov hdl hExt hEnv
    refine ⟨res.1, fun w hw => ?_⟩
    exact Or.inl (by simpa [StepUsesChild, hsh] using res.2 w hw)
  | 18 =>
    simp only [hsh] at hp; obtain ⟨hde, _, _, _, _⟩ := hp
    let res := buildDischargeEvalStep ctx hcov hsh hde rec0 rec1
    refine ⟨res.1, fun w hw => ?_⟩
    rcases res.2 w hw with rfl | rfl | h0 | h1
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inl (by simp [StepUsesChild, hsh])
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr h1)
  | _ + 19 => exact absurd hlt (by omega)

private theorem aggregateRootAccepted_step0_inv {ad od s}
    (h : AggregateRootAccepted ad od (.step0 s)) :
    stepHasRecChild0 s = 0 ∧ stepHasRecChild1 s = 0 ∧ AggregateStepAccepted ad od s := by
  cases h with
  | step0 hr0 hr1 hs => exact ⟨hr0, hr1, hs⟩

private theorem aggregateRootAccepted_step1_inv {ad od s sub}
    (h : AggregateRootAccepted ad od (.step1 s sub)) :
    AggregateStepAccepted ad od s ∧
    ((stepHasRecChild0 s = 1 ∧ stepHasRecChild1 s = 0 ∧
        AggregateRootAccepted ad (extractRecursiveChildDigest s.child0.claimsBytes) sub) ∨
     (stepHasRecChild0 s = 0 ∧ stepHasRecChild1 s = 1 ∧
        AggregateRootAccepted ad (extractRecursiveChildDigest s.child1.claimsBytes) sub)) := by
  cases h with
  | step1Left hr0 hr1 hs hsub => exact ⟨hs, Or.inl ⟨hr0, hr1, hsub⟩⟩
  | step1Right hr0 hr1 hs hsub => exact ⟨hs, Or.inr ⟨hr0, hr1, hsub⟩⟩

private theorem aggregateRootAccepted_step2_inv {ad od s sub0 sub1}
    (h : AggregateRootAccepted ad od (.step2 s sub0 sub1)) :
    stepHasRecChild0 s = 1 ∧ stepHasRecChild1 s = 1 ∧ AggregateStepAccepted ad od s ∧
    AggregateRootAccepted ad (extractRecursiveChildDigest s.child0.claimsBytes) sub0 ∧
    AggregateRootAccepted ad (extractRecursiveChildDigest s.child1.claimsBytes) sub1 := by
  cases h with
  | step2 hr0 hr1 hs h0 h1 => exact ⟨hr0, hr1, hs, h0, h1⟩

private noncomputable def buildPureWithWitnesses
    {sem batchClaim allowedDigest} {tbl : List ByteArray}
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl) :
    ∀ {outDig : Digest32Words} {t : AggrTreeWitness},
      AggregateRootAccepted allowedDigest outDig t →
      AggrTreeCovered tbl t →
      { tree : PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outDig) //
        ∀ w ∈ tree.childWitnesses, TreeUsesChild t w }
  | _, .step0 s, hacc, hcov =>
      have hinv := aggregateRootAccepted_step0_inv hacc
      let res := buildStepPureWithWitnesses ctx hcov hinv.2.2
        (fun h => by rw [hinv.1] at h; cases h)
        (fun h => by rw [hinv.2.1] at h; cases h)
      ⟨res.1, fun w hw => by
        rcases res.2 w hw with hstepW | ⟨h, _⟩ | ⟨h, _⟩
        · exact hstepW
        · rw [hinv.1] at h; cases h
        · rw [hinv.2.1] at h; cases h⟩
  | _, .step1 s sub, hacc, hcov =>
      have hinv := aggregateRootAccepted_step1_inv hacc
      if hr0 : stepHasRecChild0 s = 1 then
        have hleft := hinv.2.resolve_right (fun h => by rw [hr0] at h; cases h.1)
        let subRes := buildPureWithWitnesses ctx hleft.2.2 hcov.2
        let res := buildStepPureWithWitnesses ctx hcov.1 hinv.1
          (fun _ => ⟨subRes.1, fun _ h => h⟩)
          (fun h => by rw [hleft.2.1] at h; cases h)
        ⟨res.1, fun w hw => by
          rcases res.2 w hw with hstepW | ⟨_, hsubW⟩ | ⟨h, _⟩
          · exact Or.inl hstepW
          · exact Or.inr (subRes.2 w hsubW)
          · rw [hleft.2.1] at h; cases h⟩
      else
        have hright := hinv.2.resolve_left (fun h => hr0 h.1)
        let subRes := buildPureWithWitnesses ctx hright.2.2 hcov.2
        let res := buildStepPureWithWitnesses ctx hcov.1 hinv.1
          (fun h => absurd h hr0)
          (fun _ => ⟨subRes.1, fun _ h => h⟩)
        ⟨res.1, fun w hw => by
          rcases res.2 w hw with hstepW | ⟨h, _⟩ | ⟨_, hsubW⟩
          · exact Or.inl hstepW
          · exact absurd h hr0
          · exact Or.inr (subRes.2 w hsubW)⟩
  | _, .step2 s sub0 sub1, hacc, hcov =>
      have hinv := aggregateRootAccepted_step2_inv hacc
      let sub0Res := buildPureWithWitnesses ctx hinv.2.2.2.1 hcov.2.1
      let sub1Res := buildPureWithWitnesses ctx hinv.2.2.2.2 hcov.2.2
      let res := buildStepPureWithWitnesses ctx hcov.1 hinv.2.2.1
        (fun _ => ⟨sub0Res.1, fun _ h => h⟩)
        (fun _ => ⟨sub1Res.1, fun _ h => h⟩)
      ⟨res.1, fun w hw => by
        rcases res.2 w hw with hstepW | ⟨_, h0W⟩ | ⟨_, h1W⟩
        · exact Or.inl hstepW
        · exact Or.inr (Or.inl (sub0Res.2 w h0W))
        · exact Or.inr (Or.inr (sub1Res.2 w h1W))⟩

/-- **Concrete Structural 19-Shape Recursive Builder (`buildPureAcceptedAggrTree`):**
Constructs a `PureAcceptedAggrTree` directly by structural recursion on `t : AggrTreeWitness`,
discharging every shape's checks (`0..18`) from `AggregateRootAccepted` and witness-local
preimage coverage `AggrTreeCovered tbl t`. -/
noncomputable def buildPureAcceptedAggrTree
    {sem batchClaim allowedDigest outDig} {tbl : List ByteArray}
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    {t : AggrTreeWitness}
    (hacc : AggregateRootAccepted allowedDigest outDig t)
    (hcov : AggrTreeCovered tbl t) :
    PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outDig) :=
  (buildPureWithWitnesses ctx hacc hcov).1

/-- Every `ChildProofWitness` carried in `buildPureAcceptedAggrTree ctx hacc hcov` comes from
a step in `t` (`TreeUsesChild t w`). -/
theorem buildPureAcceptedAggrTree_childWitnesses
    {sem batchClaim allowedDigest outDig} {tbl : List ByteArray}
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    {t : AggrTreeWitness}
    (hacc : AggregateRootAccepted allowedDigest outDig t)
    (hcov : AggrTreeCovered tbl t) :
    ∀ w ∈ (buildPureAcceptedAggrTree ctx hacc hcov).childWitnesses, TreeUsesChild t w :=
  (buildPureWithWitnesses ctx hacc hcov).2

/-- **Concrete Pure Aggregation Tree Soundness (`verifyAggregateRoot_to_pureAcceptedAggrTree`):**
Given `verifyAggregateRoot allowedDigest outClaimDigest t = 1`, witness-local preimage coverage
`AggrTreeCovered tbl t`, and the semantic bridge context `ctx`, structurally builds
`PureAcceptedAggrTree` across all 19 shapes (`0..18`) and derives `Aggr.AggrDerivation19`
and `Aggr.AggrNodeHolds`. -/
theorem verifyAggregateRoot_to_pureAcceptedAggrTree
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {allowedDigest outClaimDigest : Digest32Words} {t : AggrTreeWitness} {tbl : List ByteArray}
    (hok : verifyAggregateRoot allowedDigest outClaimDigest t = 1)
    (ctx : AggrTreeBuildCtx sem batchClaim allowedDigest tbl)
    (hcov : AggrTreeCovered tbl t) :
    AggregateRootAccepted allowedDigest outClaimDigest t ∧
    Nonempty (PureAcceptedAggrTree sem batchClaim (ctx.stmtOfDigest outClaimDigest)) ∧
    _root_.Aggr.AggrDerivation19 sem batchClaim (ctx.stmtOfDigest outClaimDigest) ∧
    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest outClaimDigest) := by
  have hacc := verifyAggregateRoot_sound allowedDigest hok
  let htree := buildPureAcceptedAggrTree ctx hacc hcov
  have hderiv := htree.toDerivation19
  exact ⟨hacc, ⟨htree⟩, hderiv, _root_.Aggr.aggrDerivation19_invariant hderiv⟩

/-- Direct constructor building a `PureAcceptedAggrTree.leaf` + `wrap` for a Shape `0` (`wrapIxvm`)
step accepted by `verifyAggregateStep`. -/
def pureAcceptedAggrTree_of_shape0_wrap
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hshape : w.shape = 0)
    (hok : verifyAggregateStep allowedDigest outClaimDigest w = 1)
    {mode S A Ax EvalA}
    (hLeaf : _root_.Aggr.LeafValid19 sem mode S A Ax EvalA) :
    PureAcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax EvalA (fun _ => False)) := by
  have hacc := verifyAggregateStep_sound hok
  have hc : ChildDigestAccepted 0 (parseAllowedBlob allowedDigest w.allowedBytes).val
      allowedDigest w.child0 outClaimDigest := by
    have hp := hacc.shape_post
    simp only [hshape] at hp
    exact hp
  exact .wrap false hc.child (.leaf hc.child hLeaf)

/-- Direct constructor building a `PureAcceptedAggrTree.dischargeBinding` node for Shape `13`
(`validator 4 → 3`) accepted by `verifyAggregateStep`. -/
def pureAcceptedAggrTree_of_shape13_dischargeBinding
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hshape : w.shape = 13)
    (hok : verifyAggregateStep allowedDigest outClaimDigest w = 1)
    {b S A Ax}
    (hLeafC : _root_.Aggr.LeafValid19 sem (.assumedBinding b) S A Ax (fun _ => False))
    (hLeafB : sem.BindingValid b) :
    PureAcceptedAggrTree sem batchClaim
      (.checkEnv (.validated b) S A Ax (fun _ => False) (fun _ => False)) := by
  have hacc := verifyAggregateStep_sound hok
  have hp := hacc.shape_post
  simp only [hshape] at hp
  exact .dischargeBinding false hp.2.1.child hp.2.2.1.child
    (.leaf hp.2.1.child hLeafC) (.bindingLeaf hp.2.2.1.child hLeafB)

/-- Direct constructor building a `PureAcceptedAggrTree.pairFlat` node for Shape `2`
(`aggr_pair 0 0`) accepted by `verifyAggregateStep`. -/
def pureAcceptedAggrTree_of_shape2_pairFlat
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hshape : w.shape = 2)
    (hok : verifyAggregateStep allowedDigest outClaimDigest w = 1)
    {mode : _root_.Aggr.ValidatorMode _root_.Address} (hUnl : mode.isLinked = false)
    {SL AL AxL SR AR AxR Sout Aout AxOut}
    (hLeafL : _root_.Aggr.LeafValid19 sem mode SL AL AxL (fun _ => False))
    (hLeafR : _root_.Aggr.LeafValid19 sem mode SR AR AxR (fun _ => False))
    (hJoin : _root_.Aggr.JoinRel SL AL SR AR Sout Aout)
    (hAx : _root_.Aggr.AxiomMergeRel AxL AxR AxOut) :
    PureAcceptedAggrTree sem batchClaim
      (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False)) := by
  have hacc := verifyAggregateStep_sound hok
  have hp := hacc.shape_post
  simp only [hshape] at hp
  exact .pairFlat false false hUnl hp.2.1.child hp.2.2.child
    (.leaf hp.2.1.child hLeafL) (.leaf hp.2.2.child hLeafR) hJoin hAx

/-- Direct constructor building a `PureAcceptedAggrTree.rangeLeaf` node for Shape `10`
(`aggr_range_leaf`) accepted by `verifyAggregateStep`. -/
theorem pureAcceptedAggrTree_of_shape10_rangeLeaf
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hshape : w.shape = 10)
    (hok : verifyAggregateStep allowedDigest outClaimDigest w = 1)
    (batchId : Nat) :
    let pRng := aggrParseRange w.outputBytes
    let lo := glValBytes pRng.lo
    let hi := glValBytes pRng.hi
    lo ≤ hi ∧
    Nonempty (PureAcceptedAggrTree sem batchClaim
      (.rangeStmt batchId lo hi
        (_root_.Aggr.rangeSum sem.residualMonoid (sem.shardResidual batchId) lo hi))) := by
  have hacc := verifyAggregateStep_sound hok
  have hp := hacc.shape_post
  simp only [hshape] at hp
  obtain ⟨hrl, _, _, _, _, _⟩ := hp
  obtain ⟨_, _, hloLeHi, hplen, hShards, _⟩ := verifyShapeRangeLeaf_sound hrl
  exact ⟨hloLeHi, ⟨.rangeLeaf hloLeHi hplen hShards⟩⟩


/-! ## Section 4: Part 2 Headline — Concrete `AggrSemantics` from `Ix.Cert.Aggr.CompiledLeaf` → `Ix.Kernel.Model W` -/

section ConcreteKernelModelSemantics

open Ix.Cert.Aggr Ix.Cert.Aggr.CompiledLeaf

/-- **Unified Compiled-Leaf Set-Theoretic Model Postcondition (`CompiledShardedKernelModel`):**
States that either a run/view-scoped BLAKE3 collision occurred on `(hashedBlobs, refs)` against
the shared view `V`, OR `hashedBlobs` contains valid role-table bytes at `b` admitting as a
well-formed, fully-bound `Ix.Kernel.RoleTable` `tRole` and there exists a kernel environment
`env : Ix.Kernel.Env .anon` storing EVERY constant in `seeds` via concrete `SeedStoredAt` with:
1. **`Nonempty (Ix.Kernel.Model W env)`** for EVERY `W : Type u` with `[Ix.Kernel.SetTheory W]`,
2. **`Ix.Kernel.Consistent env`** (no constant in `env.consts` has type `False`), and
3. every stored constant's type inhabited in every model! -/
abbrev CompiledShardedKernelModel
    (V : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b : _root_.Address) (seeds : List _root_.Address) : Prop :=
  RunOrViewCollision V hashedBlobs refs ∨
    CompiledLeafKernelModel.{u} b hashedBlobs seeds

/-- **Concrete `Aggr.AggrSemantics` Instantiation (`compiledShardedAggrSemantics`):**
Concretely instantiates ALL fields and ALL 6 semantic laws of `Aggr.AggrSemantics` over
`Ix.Cert.Aggr.CompiledLeaf.compiledLeafShardedAggrSemantics`:
- `TargetValid b x`: requires that under `b = b₀` (or literal class `k` containing `b₀`) and
  `x ∈ seeds`, the compiled-leaf set-theoretic model property `CompiledShardedKernelModel.{u}` holds!
- `Checked`: `Ix.Cert.Aggr.ConditionalCheckedWithLinks` tracking user axioms `Ax`, Tier 2
  `evalAssumptions`, and Mode 3a `linkedCircuits`!
- `BindingValid b`: `b = b₀`!
- `residualMonoid`: concrete `Ix.Cert.Aggr.kResidualMonoid` over `K = Fp[X]/(X^3 - X - 1)`! -/
def compiledShardedAggrSemantics
    (cfg : CompiledLeafConfig)
    (V : IxVM.Refinement.View)
    (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (seeds : List _root_.Address)
    (Dep : _root_.Address → _root_.Address → Prop)
    (AxHolds : _root_.Address → _root_.Address → Prop)
    (EvalHolds : _root_.Address → Ix.DynamicLink.EvalAssumption → Prop)
    (LinkHolds : _root_.Address → Ix.DynamicLink.LinkedCircuitEntry → Prop)
    (LiteralClassOf : _root_.Address → _root_.Address → Prop)
    (DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop)
    (LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → _root_.Address →
      Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop)
    (hLinkSound : ∀ {stmt b e₀ entry},
      DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀)
    (hClassAx : ∀ {b k a}, LiteralClassOf b k → AxHolds k a → AxHolds b a)
    (hClassEval : ∀ {b k e}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e)
    (hClassLink : ∀ {b k l}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l)
    (shardCount : Nat → Nat)
    (shardResidual : Nat → Nat → Ix.Cert.MultiStark.K)
    (messagesAccFn : Nat → Ix.Cert.MultiStark.K)
    (hBatchSound : ∀ (batchId : Nat) (mode : _root_.Aggr.ValidatorMode _root_.Address)
      (S A Ax : _root_.Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop),
      Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId)
        (_root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) =
        Ix.Cert.Aggr.kResidualMonoid.zero →
      (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
        (_root_.Address → Prop) → (_root_.Address → Prop) →
        (Ix.DynamicLink.EvalAssumption → Prop) → Prop) →
      batchClaim batchId mode S A Ax EvalA →
      ((mode.bindingCond (fun b => b = b₀) → ∀ x, S x →
          ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
            (fun _ x => x ∈ seeds → CompiledShardedKernelModel.{u} V hashedBlobs refs b₀ seeds)
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S x → Dep x y → S y ∨ A y))) :
    _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry :=
  compiledLeafShardedAggrSemantics.{u} cfg V hashedBlobs refs b₀ seeds
    Dep AxHolds EvalHolds LinkHolds LiteralClassOf DynamicLinkValid LinkedRecords
    hLinkSound hClassAx hClassEval hClassLink
    shardCount shardResidual messagesAccFn hBatchSound

/-- **Part 2 Headline Theorem (`acceptedAggrTree_compiledLeaf_yields_kernel_model`):**
Composes an accepted unconditional `CheckEnv` aggregation tree (under standard binding-discharged
validator `3` `.validated b` or literal-class validator `5` `.literalClass k`, with `A = ∅`,
`Ax = ∅`, `EvalA = ∅`, `Linked = ∅`) with a compiled-leaf soundness theorem `CompiledLeafSound`,
a closed conditional-shard DAG partition `CompiledClosedPartition`, and partition coherence
`CompiledPartitionCoherence` via `Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sharded_model`!

Concludes for EVERY set theory `W : Type u` with `[Ix.Kernel.SetTheory W]`:
1. Zero Shape 18 Mode 3a external dynamic-circuit discharges occurred (`t.dynamicLinkDischarges = 0`);
2. Every subject `x ∈ S` satisfies `sem.Checked` and `S` is `sem.Dep`-closed;
3. There exist accepted leaf-run hashed blob lists `bindBlobs` and `entryBlobs` (satisfying `RunOk`
   in BOTH branches) such that EITHER a run/view-scoped collision `RunOrViewCollision V` occurred,
   OR `bindBlobs ++ entryBlobs.flatten` contains valid role-table bytes at `b` admitting as a
   fully-bound `RoleTable` `tRole` and a concrete kernel environment `env` storing EVERY seed in `S`
   via `SeedStoredAt` with **`Nonempty (Ix.Kernel.Model W env)`** and **`Ix.Kernel.Consistent env`**! -/
theorem acceptedAggrTree_compiledLeaf_yields_kernel_model (W : Type u) [Ix.Kernel.SetTheory W]
    {cfg : CompiledLeafConfig}
    {RunOk : _root_.Address → List ByteArray → Prop}
    {Verdict : _root_.Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {mode : _root_.Aggr.ValidatorMode _root_.Address} (hDis : mode.isBindingDischarged = true)
    {b : _root_.Address} {assumed : Bool} {V : IxVM.Refinement.View}
    {entries : List CompiledShardEntry} {S : _root_.Address → Prop}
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
      RunOk (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
      List.Forall₂ (fun e blobs => RunOk e.claimDigest blobs) entries entryBlobs ∧
      (RunOrViewCollision V (bindBlobs ++ entryBlobs.flatten)
          (bindingBytes :: CompiledShardEntry.allBytes entries) ∨
        ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
          tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
          _root_.Address.blake3Pure tblBytes = b ∧
          Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
          tRole.check = .ok () ∧
          IxVM.Consistency.AllBound tRole ∧
          (∀ s, S s → SeedStoredAt tRole (bindBlobs ++ entryBlobs.flatten) env s) ∧
          Nonempty (Ix.Kernel.Model W env) ∧
          Ix.Kernel.Consistent env)) :=
  compiledLeaf_aggregated_root_sharded_model W hDis hLeaf hPart hCoh hS t

/-- **VK-Pinned Compiled-Leaf Corollary (`acceptedAggrTree_compiledLeaf_vkPinned_yields_kernel_model`):**
Same conclusion as `acceptedAggrTree_compiledLeaf_yields_kernel_model`. The tree-wide compiled-leaf
VK pinning `CompiledLeafVkPinned cfg t` no longer contributes a conclusion: the per-leaf
`CompiledLeafAccepted` it used to add was derived only from the existential child acceptance removed
under ruling S6. -/
theorem acceptedAggrTree_compiledLeaf_vkPinned_yields_kernel_model (W : Type u) [Ix.Kernel.SetTheory W]
    {cfg : CompiledLeafConfig}
    {RunOk : _root_.Address → List ByteArray → Prop}
    {Verdict : _root_.Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {mode : _root_.Aggr.ValidatorMode _root_.Address} (hDis : mode.isBindingDischarged = true)
    {b : _root_.Address} {assumed : Bool} {V : IxVM.Refinement.View}
    {entries : List CompiledShardEntry} {S : _root_.Address → Prop}
    (hLeaf : CompiledLeafSound cfg RunOk Verdict)
    (hPart : CompiledClosedPartition cfg b assumed V entries)
    (hCoh : CompiledPartitionCoherence.{u} Verdict b assumed V entries)
    (hS : ∀ x, S x ↔ x ∈ CompiledShardEntry.allSeeds entries)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)))
    (_hPin : CompiledLeafVkPinned cfg t) :
    (∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
    (∀ x y, S x → sem.Dep x y → S y) ∧
    t.dynamicLinkDischarges = 0 ∧
    (∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
        (entryBlobs : List (List ByteArray)),
      (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b)) ∧
      RunOk (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
      List.Forall₂ (fun e blobs => RunOk e.claimDigest blobs) entries entryBlobs ∧
      (RunOrViewCollision V (bindBlobs ++ entryBlobs.flatten)
          (bindingBytes :: CompiledShardEntry.allBytes entries) ∨
        ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
          tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
          _root_.Address.blake3Pure tblBytes = b ∧
          Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
          tRole.check = .ok () ∧
          IxVM.Consistency.AllBound tRole ∧
          (∀ s, S s → SeedStoredAt tRole (bindBlobs ++ entryBlobs.flatten) env s) ∧
          Nonempty (Ix.Kernel.Model W env) ∧
          Ix.Kernel.Consistent env)) :=
  compiledLeaf_aggregated_root_sharded_model W hDis hLeaf hPart hCoh hS t

end ConcreteKernelModelSemantics

/-! ## Section 4a: Restored Hand-Written `IxVM` Headline (`ConditionalShards` + `circuitShardedComposed` + `MultiStarkBridge` → `Ix.Kernel.Model W`, `E1c`) -/

section HandwrittenKernelModelSemantics

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open IxVM.Consistency IxVM.Refinement IxVM.Refinement.Endpoint
open Ix.Cert.Aggr

/-- **Discharging `Ix.Cert.Aggr.AcceptedCircuitRun` from `Aiur.MultiStarkBridge.LoweredSystemSatisfied`
(Unsegmented Goldilocks):**
Given an unsegmented lowered Multi-STARK trace family for `IxVM.source` at entry `verifyClaim`
satisfying `LoweredSystemSatisfied`, `physical.checkDepthPlan = true`, lookup budget `< 2 ^ 63`,
and ROM size `≤ 2 ^ 39`, constructs a full `Ix.Cert.Aggr.AcceptedCircuitRun d` (discharging
`DepthCertified`, `cfg.bits ≤ 24`, `WellFormedActivation`, `rom.Valid`, `wrows.length ≤ 2 ^ 39`,
and `plan.checkMemo = .ok ()` automatically via `Aiur.MultiStarkBridge`).

**Honest `D2` scope note:** Assumes trace-level `LoweredSystemSatisfied` (not raw FRI/STARK
proof-byte extraction from `verifyBatchBytes = true`). -/
noncomputable def acceptedCircuitRun_of_loweredSystem_unsegmented
    {d : IxVM.Refinement.Digest}
    {id : String → Except String Nat}
    (specialized : Aiur.Generic.Specialized IxVM.source [IxVM.Refinement.verifyClaim])
    (compiled : Aiur.Optimized.GenericArtifact specialized)
    (physical : Aiur.Optimized.Physical.Prepared compiled.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (plan : Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    {measures : Aiur.Optimized.Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.inlined.program cfg measures plan = true)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (wires : List (Aiur.WireValue IxVM.F)) (output : Aiur.WireValue IxVM.F)
    (result : Aiur.Value IxVM.F)
    (signed : Erasure.Signed compiled.system
      { channel := IxVM.Refinement.verifyClaim, args := wires, result := output })
    (root : Circuit.Message IxVM.F)
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Erasure.message compiled.system
        { channel := IxVM.Refinement.verifyClaim, args := wires, result := output })
    (outside : root.channel ∉ cfg.names)
    (arguments : DecodesValues specialized.program.enums wires
      (entryValues [IxVM.Refinement.digestValue d]))
    (decoded : WireValue.decode specialized.program.enums output = some result)
    (traces : List (CircuitTrace IxVM.F))
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromSmall : (extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)).entries.length ≤ 2 ^ 39)
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system)
      (Aiur.Tiling.Grouped.allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext
      (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    AcceptedCircuitRun d :=
  let hbridge := lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_goldilocks
    compiled physical plan certOK callableId idOk names fixedMaps romWidths hndRom
    logBlowup extDegree romLayout root traces hsat hrowsBound hbudget hromCap
    hromWidths hmemWidth hshaped hctxEmpty
  let wrows := Classical.choose hbridge.2.2
  let hwSpec := Classical.choose_spec hbridge.2.2
  { id := id
    specialized := specialized
    compiled := compiled
    physical := physical
    cfg := cfg
    certified := hbridge.1.1
    bits := hbridge.1.2.1
    plan := plan
    activated := hbridge.1.2.2
    rom := extractWidthROM romWidths romLayout (romTracesOf callableId plan fixedMaps logBlowup traces)
    valid := hbridge.2.1
    small := hromSmall
    wires := wires
    output := output
    result := result
    signed := signed
    root := root
    rooted := rooted
    outside := outside
    rows := wrows
    bound := hwSpec.1
    checked := hwSpec.2
    arguments := arguments
    decoded := decoded }

/-- **Discharging `Ix.Cert.Aggr.AcceptedCircuitRun` from `Aiur.MultiStarkBridge.LoweredSystemSatisfied`
(Segmented Goldilocks with `MEMSEG = 16` Interval Balance):**
Discharges `rom.Valid` via `extractWidthROM_valid_segmented_zmod` and `plan.checkMemo = .ok ()`
via `lowerFullSystem_satisfied_implies_checkMemo`.

**Honest `D2` scope note:** Assumes trace-level `LoweredSystemSatisfied` (not raw FRI/STARK
proof-byte extraction from `verifyBatchBytes = true`). -/
noncomputable def acceptedCircuitRun_of_loweredSystem_segmented
    {d : IxVM.Refinement.Digest}
    {id : String → Except String Nat}
    (specialized : Aiur.Generic.Specialized IxVM.source [IxVM.Refinement.verifyClaim])
    (compiled : Aiur.Optimized.GenericArtifact specialized)
    (physical : Aiur.Optimized.Physical.Prepared compiled.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (plan : Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    {measures : Aiur.Optimized.Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.inlined.program cfg measures plan = true)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w))
    (wires : List (Aiur.WireValue IxVM.F)) (output : Aiur.WireValue IxVM.F)
    (result : Aiur.Value IxVM.F)
    (signed : Erasure.Signed compiled.system
      { channel := IxVM.Refinement.verifyClaim, args := wires, result := output })
    (root : Circuit.Message IxVM.F)
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Erasure.message compiled.system
        { channel := IxVM.Refinement.verifyClaim, args := wires, result := output })
    (outside : root.channel ∉ cfg.names)
    (arguments : DecodesValues specialized.program.enums wires
      (entryValues [IxVM.Refinement.digestValue d]))
    (decoded : WireValue.decode specialized.program.enums output = some result)
    (traces : List (CircuitTrace IxVM.F))
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf) traces)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < 2 ^ 63)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromSmall : (extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)).entries.length ≤ 2 ^ 39)
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system)
      (Aiur.Tiling.Grouped.allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext
      (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    AcceptedCircuitRun d :=
  have hplan := Aiur.Optimized.Physical.Prepared.checkDepthPlan_sound certOK
  have hp16 : 16 < Aiur.Library.U32.Goldilocks.modulus := by norm_num [Aiur.Library.U32.Goldilocks.modulus]
  have h63lt : 2 ^ 63 < Aiur.Library.U32.Goldilocks.modulus := by norm_num [Aiur.Library.U32.Goldilocks.modulus]
  have hromValid : (extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)).Valid :=
    extractWidthROM_valid_segmented_zmod hp16 callableId idOk plan fixedMaps romWidths hndRom
      (fun w hw => lt_trans (hromWidths w hw) h63lt) logBlowup extDegree romLayout root ivlsOf
      hdisj traces hsat hromCnt
  have hctx : (Aiur.Optimized.Depth.system cfg physical.system).checkContext
      (Erasure.rawROM (extractWidthROM romWidths romLayout
        (romTracesOf callableId plan fixedMaps logBlowup traces))) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := Circuit.System.checkContext_iff.mp hctxEmpty
    exact Circuit.System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hromValid, hwf⟩
  have hmemo := lowerFullSystem_satisfied_implies_checkMemo callableId idOk plan hplan.2.2 names
    fixedMaps romWidths logBlowup true extDegree romLayout root
    (memsegPreambleLedger romWidths ivlsOf) traces hsat goldilocks_smallCast_63
    goldilocks_sixteen_lt_63 hbudget hromWidths hmemWidth hshaped hctx
  let wrows := Classical.choose hmemo
  let hwSpec := Classical.choose_spec hmemo
  { id := id
    specialized := specialized
    compiled := compiled
    physical := physical
    cfg := cfg
    certified := hplan.1
    bits := hplan.2.1
    plan := plan
    activated := hplan.2.2
    rom := extractWidthROM romWidths romLayout (romTracesOf callableId plan fixedMaps logBlowup traces)
    valid := hromValid
    small := hromSmall
    wires := wires
    output := output
    result := result
    signed := signed
    root := root
    rooted := rooted
    outside := outside
    rows := wrows
    bound := hwSpec.1.trans hrowsBound
    checked := hwSpec.2
    arguments := arguments
    decoded := decoded }

/-- **Unified Hand-Written `IxVM` Set-Theoretic Model Postcondition (`ShardedKernelModel`):**
States that either a BLAKE3 collision occurred across the shard + binding runs, OR the binding
table `tRole` admits at `b` (`AllBound`, `TableShape`) and there exists a consistent kernel
environment `env` extending `envT` covering EVERY constant in `seeds` such that:
1. **`Nonempty (Ix.Kernel.Model W (claimedEnv env))`** for EVERY `W : Type u` with `[Ix.Kernel.SetTheory W]`,
2. **`SeedsNotFalse`** (no constant in `seeds` has type `False`), and
3. **`SeedsInhabited`** (every constant's stored type in `seeds` is inhabited in every model). -/
def ShardedKernelModel
    (allCalls callsB : List (Aiur.Generic.SourceSemantics.Call IxVM.F))
    (shardBytes : List ByteArray) (bytesB : ByteArray)
    (V : IxVM.Refinement.View) (b : _root_.Address) (seeds : List _root_.Address) : Prop :=
  V.HashedCollision (shardBytes ++ bytesB :: committedFootprint) (allCalls ++ callsB) ∨
    ComposedWith.{u}
      (fun tRole R envT =>
        (∃ (E₀ : Ixon.Env) (env : Ix.Kernel.Env .anon),
          LoadedBy allCalls E₀ ∧
          (∀ ci ∈ envT.consts, ci ∈ env.consts) ∧
          (∀ s ∈ seeds, ∀ s', SeedConstant E₀ s s' →
            ∃ ci, env.find? (keyOf tRole s') = some ci ∧
              (PinnedBasis ci ∨ KeptIn tRole (storeOver E₀ R) (blobOver E₀ R) s' ci)) ∧
          (∀ (W : Type u) [Ix.Kernel.SetTheory W],
            Nonempty (Ix.Kernel.Model W (claimedEnv env)))) ∧
        (∀ (W : Type u) [Ix.Kernel.SetTheory W], SeedsNotFalse allCalls tRole R seeds) ∧
        SeedsInhabited.{u} allCalls tRole R seeds)
      callsB b

theorem shardedKernelModel_of_shardedModelConclusion
    {allCalls callsB : List (Aiur.Generic.SourceSemantics.Call IxVM.F)}
    {shardBytes : List ByteArray} {bytesB : ByteArray}
    {V : IxVM.Refinement.View} {b : _root_.Address} {seeds : List _root_.Address}
    (h : ShardedModelConclusion.{u} allCalls callsB shardBytes bytesB V b seeds) :
    ShardedKernelModel.{u} allCalls callsB shardBytes bytesB V b seeds := by
  rcases h with hcol | ⟨tb, tRole, R, envT, htb, ht, hall, hload, hshape, hread⟩
  · exact Or.inl hcol
  · have hread' := hread
    obtain ⟨E₀, env, hloadE, _, hsub, _, hcov, hmod⟩ := hread'
    exact Or.inr ⟨tb, tRole, R, envT, htb, ht, hall, hload, hshape,
      ⟨E₀, env, hloadE, hsub, hcov, hmod⟩,
      fun W _ => ConsistentReadOver.seeds_not_false W hread,
      ConsistentReadOver.seeds_inhabited hread⟩

/-- **Hand-Written `IxVM` Concrete `Aggr.AggrSemantics` Instantiation (`ixvmShardedAggrSemantics`):**
Concretely instantiates ALL fields and ALL 6 semantic laws of `Aggr.AggrSemantics` over
`IxVMRefinement.Endpoint.ConditionalShards` (retained beside `compiledShardedAggrSemantics` so the
unconditional hand-written `circuitShardedComposed` path remains available in `AggregateSpec`). -/
def ixvmShardedAggrSemantics
    (allCalls callsB : List (Aiur.Generic.SourceSemantics.Call IxVM.F))
    (shardBytes : List ByteArray) (bytesB : ByteArray)
    (V : IxVM.Refinement.View) (b₀ : _root_.Address) (seeds : List _root_.Address)
    (Dep : _root_.Address → _root_.Address → Prop)
    (AxHolds : _root_.Address → _root_.Address → Prop)
    (EvalHolds : _root_.Address → Ix.DynamicLink.EvalAssumption → Prop)
    (LinkHolds : _root_.Address → Ix.DynamicLink.LinkedCircuitEntry → Prop)
    (LiteralClassOf : _root_.Address → _root_.Address → Prop)
    (DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop)
    (LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → _root_.Address →
      Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop)
    (hLinkSound : ∀ {stmt b e₀ entry},
      DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀)
    (hClassAx : ∀ {b k a}, LiteralClassOf b k → AxHolds k a → AxHolds b a)
    (hClassEval : ∀ {b k e}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e)
    (hClassLink : ∀ {b k l}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l)
    (shardCount : Nat → Nat)
    (shardResidual : Nat → Nat → Ix.Cert.MultiStark.K)
    (messagesAccFn : Nat → Ix.Cert.MultiStark.K)
    (hBatchSound : ∀ (batchId : Nat) (mode : _root_.Aggr.ValidatorMode _root_.Address)
      (S A Ax : _root_.Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop),
      Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId)
        (_root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) =
        Ix.Cert.Aggr.kResidualMonoid.zero →
      (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
        (_root_.Address → Prop) → (_root_.Address → Prop) →
        (Ix.DynamicLink.EvalAssumption → Prop) → Prop) →
      batchClaim batchId mode S A Ax EvalA →
      ((mode.bindingCond (fun b => b = b₀) → ∀ x, S x →
          ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
            (fun _ x => x ∈ seeds → ShardedKernelModel.{u} allCalls callsB shardBytes bytesB V b₀ seeds)
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S x → Dep x y → S y ∨ A y))) :
    _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry where
  Checked := ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
    (fun _ x => x ∈ seeds → ShardedKernelModel.{u} allCalls callsB shardBytes bytesB V b₀ seeds)
  Dep := Dep
  BindingValid := fun b => b = b₀
  LiteralClassOf := LiteralClassOf
  EvalValid := ConditionalEvalValid AxHolds EvalHolds
  DynamicLinkValid := DynamicLinkValid
  LinkedRecords := LinkedRecords
  residualMonoid := Ix.Cert.Aggr.kResidualMonoid
  shardCount := shardCount
  shardResidual := shardResidual
  messagesAcc := messagesAccFn
  checked_mono_ax := fun hSub hC hAx hEv hLnk => hC (fun a ha => hAx a (hSub a ha)) hEv hLnk
  checked_discharge_eval := fun hRem hE hC hAx hAfter hLnk =>
    hC hAx (fun e he => by
      rcases (hRem.before_iff e).mp he with rfl | hm
      · exact hE hAx
      · exact hAfter e hm) hLnk
  checked_discharge_eval_via_link := fun hRem hDL hRec hMerge hC =>
    conditionalCheckedWithLinks_discharge_via_link hRem hMerge (hLinkSound hDL hRec) hC
  evalValid_mono_ax := fun hSub hE => conditionalEvalValid_mono_ax hSub hE
  checked_to_class := fun hCls hC hAxK hEvK hLnkK =>
    hC (fun a ha => hClassAx hCls (hAxK a ha))
       (fun e he => hClassEval hCls (hEvK e he))
       (fun l hl => hClassLink hCls (hLnkK l hl))
  batch_balance_sound := hBatchSound

/-- **Hand-Written `IxVM` Sharded Headline Theorem (`acceptedAggrTree_sharded_yields_kernel_model`, `E1c`):**
Conjoins an accepted unconditional `CheckEnv` aggregation tree (under standard binding-discharged
validator `3` `.validated b` or literal-class validator `5` `.literalClass k`, with `A = ∅`,
`Ax = ∅`, `EvalA = ∅`, `Linked = ∅`) with an accepted `binding spec b` circuit run `runB` and
a finite closed DAG partition `shardRuns` of conditional hand-written `IxVM` shard runs via
`IxVM.Refinement.Endpoint.circuitShardedComposed` (`ConditionalShards.lean`) — discharging
sharded gluing unconditionally with zero external `CompiledPartitionCoherence` assumption!

**Honest `D2` scope note:** Assumes `AcceptedCircuitRun` (trace-level `checkMemo` satisfaction)
for `runB` and `shardRuns`, and conjoins the tree invariants of `t` with `circuitShardedComposed`
rather than extracting `shardRuns` from `t`'s opaque `verifyBatchBytes` child proofs. -/
theorem acceptedAggrTree_sharded_yields_kernel_model (W : Type u) [Ix.Kernel.SetTheory W]
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {mode : _root_.Aggr.ValidatorMode _root_.Address} (hDis : mode.isBindingDischarged = true)
    {b : _root_.Address} {S : _root_.Address → Prop}
    {dB : IxVM.Refinement.Digest} (runB : AcceptedCircuitRun dB)
    {bytesB : ByteArray} {spec : _root_.Address}
    (hdeB : Ix.Claim.de bytesB = .ok (.binding spec b))
    (hdB : IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesB) = dB)
    (shardRuns : List (Sigma AcceptedCircuitRun))
    (hSumRom : (shardRuns.map fun r => r.2.rom.entries.length).sum ≤ 2 ^ 39)
    {assumed : Bool} {V : IxVM.Refinement.View} {entries : List ShardClaimEntry}
    (hPart : ClosedShardPartition (shardRuns.map (·.1)) b assumed V entries)
    (hS : ∀ x, S x ↔ x ∈ ShardClaimEntry.allSeeds entries)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    ∃ (callsB : List (Aiur.Generic.SourceSemantics.Call IxVM.F))
      (shardCalls : List (List (Aiur.Generic.SourceSemantics.Call IxVM.F))),
      (∃ vB hB, Aiur.Generic.SourceSemantics.ObsFn IxVM.source.world IxVM.Refinement.verifyClaim
          [IxVM.Refinement.digestValue dB] [] vB hB callsB ∧
        Aiur.Generic.SourceSemantics.CallsInROM (runB.compiled.traceROM runB.rom) callsB) ∧
      List.Forall₂ (fun (run : Sigma AcceptedCircuitRun) calls =>
        ∃ v h, Aiur.Generic.SourceSemantics.ObsFn IxVM.source.world IxVM.Refinement.verifyClaim
            [IxVM.Refinement.digestValue run.1] [] v h calls ∧
          Aiur.Generic.SourceSemantics.CallsInROM (run.2.compiled.traceROM run.2.rom) calls)
        shardRuns shardCalls ∧
      (NoBlockAssumedRef shardCalls.flatten (ShardClaimEntry.allAsms entries) →
        (∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
        (∀ x y, S x → sem.Dep x y → S y) ∧
        t.dynamicLinkDischarges = 0 ∧
        (V.HashedCollision (ShardClaimEntry.allBytes entries ++ bytesB :: committedFootprint)
            (shardCalls.flatten ++ callsB) ∨
          ComposedWith.{u}
            (fun tRole R envT =>
              (∃ (E₀ : Ixon.Env) (env : Ix.Kernel.Env .anon),
                LoadedBy shardCalls.flatten E₀ ∧
                (∀ ci ∈ envT.consts, ci ∈ env.consts) ∧
                (∀ s, S s → ∀ s', SeedConstant E₀ s s' →
                  ∃ ci, env.find? (keyOf tRole s') = some ci ∧
                    (PinnedBasis ci ∨ KeptIn tRole (storeOver E₀ R) (blobOver E₀ R) s' ci)) ∧
                Nonempty (Ix.Kernel.Model W (claimedEnv env))) ∧
              SeedsNotFalse shardCalls.flatten tRole R (ShardClaimEntry.allSeeds entries) ∧
              SeedsInhabited.{u} shardCalls.flatten tRole R (ShardClaimEntry.allSeeds entries))
            callsB b)) := by
  have hUnl : mode.isLinked = false := by
    cases mode <;> simp [_root_.Aggr.ValidatorMode.isBindingDischarged, _root_.Aggr.ValidatorMode.isLinked] at hDis ⊢
  have hBindCond : mode.bindingCond sem.BindingValid := by
    cases mode <;> simp [_root_.Aggr.ValidatorMode.isBindingDischarged, _root_.Aggr.ValidatorMode.bindingCond] at hDis ⊢
  obtain ⟨hChk, hCl, _⟩ := _root_.Aggr.aggrDerivation19_invariant (acceptedAggrTree_refines_derivation19 t)
  obtain ⟨vB, hB, callsB, hObsB, hCarB, hShards⟩ :=
    circuitShardedComposed.{u} runB.compiled runB.physical runB.certified runB.bits runB.plan
      runB.activated runB.valid runB.small dB runB.signed runB.rooted runB.outside runB.bound
      runB.checked runB.arguments runB.decoded
  obtain ⟨shardCalls, hCarShards, hSpec⟩ := hShards shardRuns hSumRom
  refine ⟨callsB, shardCalls, ⟨vB, hB, hObsB, hCarB⟩, hCarShards, fun hNoBlk => ?_⟩
  refine ⟨hChk hBindCond, fun x y hx hDep => (hCl x y hx hDep).elim id False.elim,
    acceptedAggrTree_unlinked_zero_dynamicLinkDischarges hUnl t, ?_⟩
  have hMod := shardedModelConclusion_of_shardedComposedSpec hSpec hdeB hdB hPart hNoBlk
  rcases shardedKernelModel_of_shardedModelConclusion hMod with hCol | hOk
  · exact Or.inl hCol
  · refine Or.inr (ComposedWith.imp (fun tRole R envT ⟨⟨E₀, env, hE₀, hSub, hCov, hM⟩, hNF, hInh⟩ => ?_) hOk)
    exact ⟨⟨E₀, env, hE₀, hSub, fun s hs => hCov s ((hS s).mp hs), hM W⟩, hNF W, hInh⟩

/-- **Single-Run Hand-Written `circuitComposed` Corollary (`acceptedAggrTree_singleRun_yields_kernel_model`, `E1c`):**
Conjoins an accepted unconditional `CheckEnv` aggregation tree (under standard validator `3`)
with a single `InScopeTyping` run `runA` and `binding` run `runB` via
`IxVM.Refinement.Endpoint.circuitComposed` to an actual `Nonempty (Ix.Kernel.Model W (claimedEnv env))`. -/
theorem acceptedAggrTree_singleRun_yields_kernel_model (W : Type u) [Ix.Kernel.SetTheory W]
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {b : _root_.Address} {S : _root_.Address → Prop}
    {dB dA : IxVM.Refinement.Digest}
    (runB : AcceptedCircuitRun dB) (runA : AcceptedCircuitRun dA)
    {bytesB : ByteArray} {spec : _root_.Address}
    (hdeB : Ix.Claim.de bytesB = .ok (.binding spec b))
    (hdB : IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesB) = dB)
    {bytesA : ByteArray} {cA : Ix.Claim}
    (hdeA : Ix.Claim.de bytesA = .ok cA)
    (hdA : IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesA) = dA)
    (hsc : InScopeTyping cA)
    {ctx : Ix.ClaimContext} (hctx : cA.context? = some ctx) (hba : ctx.binding = b)
    {V : IxVM.Refinement.View} {seeds : List _root_.Address} (hseeds : ClaimSeeds cA V seeds)
    (hS : ∀ x, S x ↔ x ∈ seeds)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv (.validated b) S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    ∃ (callsB callsA : List (Aiur.Generic.SourceSemantics.Call IxVM.F)),
      t.dynamicLinkDischarges = 0 ∧
      (V.HashedCollision (bytesA :: bytesB :: committedFootprint) (callsA ++ callsB) ∨
        ComposedWith.{u}
          (fun tRole R envT =>
            (∃ (E₀ : Ixon.Env) (env : Ix.Kernel.Env .anon),
              LoadedBy callsA E₀ ∧
              (∀ ci ∈ envT.consts, ci ∈ env.consts) ∧
              (∀ s, S s → ∀ s', SeedConstant E₀ s s' →
                ∃ ci, env.find? (keyOf tRole s') = some ci ∧
                  (PinnedBasis ci ∨ KeptIn tRole (storeOver E₀ R) (blobOver E₀ R) s' ci)) ∧
              Nonempty (Ix.Kernel.Model W (claimedEnv env))) ∧
            SeedsNotFalse callsA tRole R seeds ∧
            SeedsInhabited.{u} callsA tRole R seeds)
          callsB b) := by
  obtain ⟨_, _, callsB, _, _, hA⟩ :=
    circuitComposed.{u} runB.compiled runB.physical runB.certified runB.bits runB.plan
      runB.activated runB.valid runB.small dB runB.signed runB.rooted runB.outside runB.bound
      runB.checked runB.arguments runB.decoded
  obtain ⟨_, _, callsA, _, _, hComp⟩ :=
    hA runA.compiled runA.physical runA.certified runA.bits runA.plan
      runA.activated runA.valid runA.small dA runA.signed runA.rooted runA.outside runA.bound
      runA.checked runA.arguments runA.decoded
  refine ⟨callsB, callsA, acceptedAggrTree_unlinked_zero_dynamicLinkDischarges rfl t, ?_⟩
  rcases hComp.apply hdeB hdB hdeA hdA hsc hctx hba hseeds with hCol | hOk
  · exact Or.inl hCol
  · refine Or.inr (ComposedWith.imp (fun tRole R envT hread => ?_) hOk)
    have hread' := hread
    obtain ⟨E₀, env, hloadE, _, hsub, _, hcov, hmod⟩ := hread'
    exact ⟨⟨E₀, env, hloadE, hsub, fun s hs => hcov s ((hS s).mp hs), hmod W⟩,
      ConsistentReadOver.seeds_not_false W hread,
      ConsistentReadOver.seeds_inhabited hread⟩

end HandwrittenKernelModelSemantics

/-! ## Section 4b: `EvalAbi → hLinkSound` Bridge & Dynamically Linked Roots -/

section EvalAbiDynamicLinkBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open IxCC.AiurBackend.EvalAbi
open Ix.Cert.Aggr Ix.Cert.Aggr.CompiledLeaf

private abbrev EvalGL := IxCC.AiurBackend.Claim.G

/-- Embed a typed 32-byte `IxCC.Ixon.Address` into root `_root_.Address`. -/
def ixonAddrToRoot (a : IxCC.Ixon.Address) : _root_.Address := ⟨a.hash⟩

/-- `ixonAddrToRoot` is injective (`IxCC.Ixon.Address` equality is extensional in `hash`). -/
theorem ixonAddrToRoot_inj : Function.Injective ixonAddrToRoot := by
  intro a b h
  cases a; cases b
  cases h
  rfl

/-- `ixonAddrToRoot` commutes definitionally with pure BLAKE3 hashing (`Blake3.Pure.hash`). -/
theorem ixonAddrToRoot_blake3Pure (x : ByteArray) :
    ixonAddrToRoot (IxCC.Ixon.Address.blake3Pure x) = _root_.Address.blake3Pure x := rfl

/-- **Discharging `EvalAbi.EvalAbiAccepted` from `Aiur.MultiStarkBridge.LoweredSystemSatisfied`:**
Any unsegmented Goldilocks Multi-STARK trace family satisfying `LoweredSystemSatisfied` on a
depth-plan-certified `EvalAbi` wrapper (`physical.checkDepthPlan = true`, lookup budget `< 2^63`,
entry resolving to `wrapperEntry`, public input `pack32Fields G inAddr`, public output
`pack32Fields G outAddr`) directly establishes `EvalAbiAccepted prepared wrapperEntry inAddr outAddr`! -/
theorem evalAbiAccepted_of_loweredSystem_unsegmented
    {moduleProg : Aiur.Modules.Program EvalGL}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {wrapperEntry : String} {inAddr outAddr : IxCC.Ixon.Address}
    {id : String → Except String Nat}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (plan : Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    {measures : Aiur.Optimized.Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true)
    (external : String)
    (entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances)
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = wrapperEntry)
    (wires : List (Aiur.WireValue EvalGL)) (output : Aiur.WireValue EvalGL)
    (signed : Erasure.Signed compiled.circuit.system
      { channel := entry.resolved.name, args := wires, result := output })
    (root : Circuit.Message EvalGL)
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Erasure.message compiled.circuit.system
        { channel := entry.resolved.name, args := wires, result := output })
    (outside : root.channel ∉ dcfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires
      (entryValues ((pack32Fields EvalGL inAddr).map Aiur.Value.field)))
    (decoded : WireValue.decode compiled.specialized.program.enums output =
      some (Aiur.Value.tuple ((pack32Fields EvalGL outAddr).map Aiur.Value.field)))
    (callableId : String → Nat) (idOk : ∀ x n, id x = Except.ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace EvalGL))
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system dcfg physical.system)
      (Aiur.Tiling.Grouped.allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system dcfg physical.system).checkContext
      (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) root = Except.ok ()) :
    EvalAbiAccepted prepared wrapperEntry inAddr outAddr := by
  obtain ⟨⟨hCert, hBits, hAct⟩, hRomValid, wrows, hBound, hChecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_goldilocks
      compiled.circuit physical plan certOK callableId idOk names fixedMaps romWidths hndRom
      logBlowup extDegree romLayout root traces hsat hrowsBound hbudget hromCap hromWidths
      hmemWidth hshaped hctxEmpty
  exact ⟨id, compiled, physical, dcfg, plan, external, entry,
    extractWidthROM romWidths romLayout (romTracesOf callableId plan fixedMaps logBlowup traces),
    wires, output, root, wrows,
    hCert, hBits, hAct, selected, hname, hRomValid, signed, rooted, outside,
    hBound, hChecked, arguments, decoded⟩

/-- **Concrete Shape 18 Mode 3a `LinkedRecords` Predicate (`EvalAbiLinkedRecords`):**
Exact semantic counterpart of the circuit checks enforced by `AggregatePure.verifyShapeDischargeEval`
in Mode 3a (`tag = 232`, `DynamicLinkStatement`):
1. `e₀.circuit? = some stmt.circuit` (the eval assumption pins the exact `(vkDigest, entryIdx)`),
2. `stmt.bridge? = some br` with `br.binding = b`, `br.codec = .ixonAddrPair` (`codec = 1`),
   and `stmt.linkedEntry? e₀.typ = some entry` (recording the exact `LinkedCircuitEntry` leaf),
3. `stmt.pubInputs = pack32 inAddr` and `stmt.pubOutputs = pack32 outAddr` where
   `ixonAddrToRoot inAddr = e₀.lhs` and `ixonAddrToRoot outAddr = e₀.rhs`, and
4. `entry.targetConst = ixonAddrToRoot tgtAddr` is a valid 32-byte Ixon target address. -/
structure EvalAbiLinkedRecords
    (stmt : Ix.DynamicLink.DynamicLinkStatement)
    (b : _root_.Address)
    (e₀ : Ix.DynamicLink.EvalAssumption)
    (entry : Ix.DynamicLink.LinkedCircuitEntry) : Prop where
  circuitMatch : e₀.circuit? = some stmt.circuit
  bridgeSome : ∃ br : Ix.DynamicLink.BridgeBinding,
    stmt.bridge? = some br ∧
    br.binding = b ∧
    br.codec = .ixonAddrPair ∧
    stmt.linkedEntry? e₀.typ = some entry
  lhsAddr : ∃ inAddr : IxCC.Ixon.Address,
    ixonAddrToRoot inAddr = e₀.lhs ∧
    stmt.pubInputs = pack32 inAddr
  rhsAddr : ∃ outAddr : IxCC.Ixon.Address,
    ixonAddrToRoot outAddr = e₀.rhs ∧
    stmt.pubOutputs = pack32 outAddr
  targetAddr32 : ∃ tgtAddr : IxCC.Ixon.Address,
    ixonAddrToRoot tgtAddr = entry.targetConst

/-- Every `EvalAbiLinkedRecords` witness aligns `entry` with `stmt.circuit`, `b`, `e₀.typ`, and
`.ixonAddrPair`, and binds `stmt.expectedMultiStarkClaim` to the exact 18-word
`EvalAbi.ixonAddrPairClaim`. -/
theorem EvalAbiLinkedRecords.aligns
    {stmt : Ix.DynamicLink.DynamicLinkStatement} {b : _root_.Address}
    {e₀ : Ix.DynamicLink.EvalAssumption} {entry : Ix.DynamicLink.LinkedCircuitEntry}
    (hRec : EvalAbiLinkedRecords stmt b e₀ entry) :
    entry.vkDigest = stmt.circuit.vkDigest ∧
    entry.entryIdx = stmt.circuit.entryIdx ∧
    entry.codec = .ixonAddrPair ∧
    entry.evalType = e₀.typ ∧
    entry.binding = b ∧
    ∃ (inAddr outAddr tgtAddr : IxCC.Ixon.Address),
      ixonAddrToRoot inAddr = e₀.lhs ∧
      ixonAddrToRoot outAddr = e₀.rhs ∧
      ixonAddrToRoot tgtAddr = entry.targetConst ∧
      stmt.pubInputs = pack32 inAddr ∧
      stmt.pubOutputs = pack32 outAddr ∧
      stmt.expectedMultiStarkClaim = ixonAddrPairClaim stmt.circuit.entryIdx inAddr outAddr := by
  obtain ⟨br, hBr, hBind, hCodec, hEntry⟩ := hRec.bridgeSome
  obtain ⟨inAddr, hInRoot, hInPack⟩ := hRec.lhsAddr
  obtain ⟨outAddr, hOutRoot, hOutPack⟩ := hRec.rhsAddr
  obtain ⟨tgtAddr, hTgtRoot⟩ := hRec.targetAddr32
  have hEntryEq : entry =
      { vkDigest := stmt.circuit.vkDigest
        entryIdx := stmt.circuit.entryIdx
        codec := br.codec
        targetConst := br.targetConst
        certConst := br.certConst
        evalType := e₀.typ
        spec := br.spec
        binding := br.binding } := by
    simp [Ix.DynamicLink.DynamicLinkStatement.linkedEntry?, hBr] at hEntry
    exact hEntry.symm
  subst hEntryEq
  refine ⟨rfl, rfl, hCodec, rfl, hBind, inAddr, outAddr, tgtAddr,
    hInRoot, hOutRoot, hTgtRoot, hInPack, hOutPack, ?_⟩
  simp [Ix.DynamicLink.DynamicLinkStatement.expectedMultiStarkClaim, ixonAddrPairClaim,
    evalAbiCallChannel, hInPack, hOutPack]

/-- **Allowlisted `EvalAbi`-Wrapped `TypedCert` Circuit Entry (`EvalAbiAllowlistEntry`):**
A consumer policy pins, for a committed `LinkedCircuitEntry` under binding `b`,
1. a certified `TypedEvalAbiCert targetAddr` (bundling `Recheck.runFir`, `CompiledCert.TypedCert`,
   `Progress.checkShape`, `StarkIO`/`KzgIO`, `checkBlake3World`, and `evalAbiWrapperBody`),
2. a cryptographic Multi-STARK → `EvalAbiAccepted` refinement link for `(entry.vkDigest, entry.entryIdx)`
   (dischargeable concretely from `evalAbiAccepted_of_loweredSystem_unsegmented`), and
3. a semantic bridge from `EvalAbiPairConclusion` (`WellFormedEvalPair` + `SrcEvalNatRel` up to a
   BLAKE3 collision with the run's input stream) to the target `EvalHolds b e₀` predicate (e.g.,
   `EvalAbiEvalHolds` or kernel `EvalLeafSound` / `GroundedEval`). -/
structure EvalAbiAllowlistEntry
    (DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop)
    (EvalHolds : _root_.Address → Ix.DynamicLink.EvalAssumption → Prop)
    (b : _root_.Address) (entry : Ix.DynamicLink.LinkedCircuitEntry) where
  targetAddr : IxCC.Ixon.Address
  targetEq : ixonAddrToRoot targetAddr = entry.targetConst
  cert : TypedEvalAbiCert targetAddr
  dynamicLinkToAccepted :
    ∀ {stmt : Ix.DynamicLink.DynamicLinkStatement} {inAddr outAddr : IxCC.Ixon.Address},
      DynamicLinkValid stmt →
      stmt.circuit.vkDigest = entry.vkDigest →
      stmt.circuit.entryIdx = entry.entryIdx →
      stmt.pubInputs = pack32 inAddr →
      stmt.pubOutputs = pack32 outAddr →
      EvalAbiAccepted cert.prepared cert.wrapperEntry inAddr outAddr
  conclusionToEval :
    ∀ {e₀ : Ix.DynamicLink.EvalAssumption} {inAddr outAddr : IxCC.Ixon.Address},
      ixonAddrToRoot inAddr = e₀.lhs →
      ixonAddrToRoot outAddr = e₀.rhs →
      entry.evalType = e₀.typ →
      entry.binding = b →
      EvalAbiPairConclusion cert inAddr outAddr →
      EvalHolds b e₀

/-- Consumer allowlist policy mapping `(b, entry)` to a verified `EvalAbi`-wrapped `TypedCert`
circuit certificate (`EvalAbiAllowlistEntry`). -/
structure EvalAbiAllowlist
    (DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop)
    (EvalHolds : _root_.Address → Ix.DynamicLink.EvalAssumption → Prop) where
  Admits : _root_.Address → Ix.DynamicLink.LinkedCircuitEntry → Prop
  certOf : ∀ {b entry}, Admits b entry →
    Nonempty (EvalAbiAllowlistEntry DynamicLinkValid EvalHolds b entry)

/-- **Headline Bridge Theorem (`evalAbi_discharges_hLinkSound`):**
Unconditionally discharges the `hLinkSound` hypothesis of `compiledShardedAggrSemantics` directly
from `EvalAbi.evalAbi_sound_typedCert` whenever a consumer allowlist (`EvalAbiAllowlist`) pins
a verified `EvalAbi`-wrapped `TypedCert` circuit for `(b, entry)`! -/
theorem evalAbi_discharges_hLinkSound
    {DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop}
    {EvalHolds : _root_.Address → Ix.DynamicLink.EvalAssumption → Prop}
    (allowlist : EvalAbiAllowlist DynamicLinkValid EvalHolds)
    {stmt : Ix.DynamicLink.DynamicLinkStatement} {b : _root_.Address}
    {e₀ : Ix.DynamicLink.EvalAssumption} {entry : Ix.DynamicLink.LinkedCircuitEntry}
    (hDL : DynamicLinkValid stmt)
    (hRec : EvalAbiLinkedRecords stmt b e₀ entry)
    (hAdmit : allowlist.Admits b entry) :
    EvalHolds b e₀ := by
  obtain ⟨hVk, hIdx, _, hTyp, hBind, inAddr, outAddr, _, hInRoot, hOutRoot, _, hInPack, hOutPack, _⟩ :=
    hRec.aligns
  obtain ⟨ent⟩ := allowlist.certOf hAdmit
  have hAcc : EvalAbiAccepted ent.cert.prepared ent.cert.wrapperEntry inAddr outAddr :=
    ent.dynamicLinkToAccepted hDL hVk.symm hIdx.symm hInPack hOutPack
  have hConc : EvalAbiPairConclusion ent.cert inAddr outAddr :=
    ent.cert.pairConclusion_of_accepted hAcc
  exact ent.conclusionToEval hInRoot hOutRoot hTyp hBind hConc

/-- **Zero-Grounding-Hypothesis Concrete Registry (`EvalAbiCircuitRegistry`):**
Directly maps each pinned `(vkDigest, entryIdx)` circuit identity to its certified
`TypedEvalAbiCert`, without requiring any abstract `EvalHolds` grounding assumption. -/
structure EvalAbiCircuitRegistry where
  Entry : Ix.DynamicLink.LinkedCircuitEntry → Prop
  pinnedTarget : ∀ {entry}, Entry entry → IxCC.Ixon.Address
  pinnedTarget_eq : ∀ {entry} (h : Entry entry), ixonAddrToRoot (pinnedTarget h) = entry.targetConst
  pinnedCert : ∀ {entry} (h : Entry entry), TypedEvalAbiCert (pinnedTarget h)
  /-- Circuit identity uniqueness: any two allowlisted entries sharing `(vkDigest, entryIdx)`
  pin the exact same compiled `EvalAbi` wrapper `(prepared, wrapperEntry)`. -/
  vkUnique : ∀ {e₁ e₂ : Ix.DynamicLink.LinkedCircuitEntry}
    (h₁ : Entry e₁) (h₂ : Entry e₂),
    e₁.vkDigest = e₂.vkDigest → e₁.entryIdx = e₂.entryIdx →
    ∀ inAddr outAddr,
      EvalAbiAccepted (pinnedCert h₁).prepared (pinnedCert h₁).wrapperEntry inAddr outAddr →
      EvalAbiAccepted (pinnedCert h₂).prepared (pinnedCert h₂).wrapperEntry inAddr outAddr

/-- Concrete `DynamicLinkValid` predicate for an `EvalAbiCircuitRegistry`: `stmt` is accepted
by a registered `EvalAbi`-wrapped circuit on its exact packed `(inAddr, outAddr)` words. -/
def EvalAbiDynamicLinkValid (reg : EvalAbiCircuitRegistry)
    (stmt : Ix.DynamicLink.DynamicLinkStatement) : Prop :=
  ∃ (entry : Ix.DynamicLink.LinkedCircuitEntry) (hE : reg.Entry entry)
    (inAddr outAddr : IxCC.Ixon.Address),
    stmt.circuit.vkDigest = entry.vkDigest ∧
    stmt.circuit.entryIdx = entry.entryIdx ∧
    stmt.pubInputs = pack32 inAddr ∧
    stmt.pubOutputs = pack32 outAddr ∧
    EvalAbiAccepted (reg.pinnedCert hE).prepared (reg.pinnedCert hE).wrapperEntry inAddr outAddr

/-- Concrete `EvalHolds` predicate discharged directly by `EvalAbi.evalAbi_sound_typedCert`:
there exists a registered `TypedEvalAbiCert` matching `e₀`'s `(lhs, rhs, typ)` and binding `b`
whose `EvalAbiPairConclusion` holds (the run read witness streams hashing to `e₀.lhs` and
`e₀.rhs`, and for every committed `bytesInRef` hashing to `e₀.lhs`, either the read input stream
and `bytesInRef` are a BLAKE3 collision OR `WellFormedEvalPair` + `SrcEvalNatRel` holds). -/
def EvalAbiEvalHolds (reg : EvalAbiCircuitRegistry)
    (b : _root_.Address) (e₀ : Ix.DynamicLink.EvalAssumption) : Prop :=
  ∃ (entry : Ix.DynamicLink.LinkedCircuitEntry) (hE : reg.Entry entry)
    (inAddr outAddr : IxCC.Ixon.Address),
    ixonAddrToRoot inAddr = e₀.lhs ∧
    ixonAddrToRoot outAddr = e₀.rhs ∧
    entry.evalType = e₀.typ ∧
    entry.binding = b ∧
    EvalAbiPairConclusion (reg.pinnedCert hE) inAddr outAddr

/-- Construct an `EvalAbiAllowlist` directly from any `EvalAbiCircuitRegistry`, discharging
both `dynamicLinkToAccepted` (via `pack32_inj` + `vkUnique`) and `conclusionToEval` cleanly. -/
def EvalAbiCircuitRegistry.toAllowlist (reg : EvalAbiCircuitRegistry) :
    EvalAbiAllowlist (EvalAbiDynamicLinkValid reg) (EvalAbiEvalHolds reg) where
  Admits _ entry := reg.Entry entry
  certOf := fun hEntry =>
    ⟨{ targetAddr := reg.pinnedTarget hEntry
       targetEq := reg.pinnedTarget_eq hEntry
       cert := reg.pinnedCert hEntry
       dynamicLinkToAccepted := fun hDL hVk hIdx hIn hOut => by
         obtain ⟨entry', hE', inAddr', outAddr', hVk', hIdx', hIn', hOut', hAcc'⟩ := hDL
         have hinEq : inAddr' = _ := pack32_inj (hIn'.symm.trans hIn)
         have houtEq : outAddr' = _ := pack32_inj (hOut'.symm.trans hOut)
         subst hinEq; subst houtEq
         exact reg.vkUnique hE' hEntry (hVk'.symm.trans hVk) (hIdx'.symm.trans hIdx) _ _ hAcc'
       conclusionToEval := fun hInRoot hOutRoot hTyp hBind hConc =>
         ⟨_, hEntry, _, _, hInRoot, hOutRoot, hTyp, hBind, hConc⟩ }⟩

/-- **Concrete Zero-Hypothesis Discharge (`evalAbi_discharges_hLinkSound_concrete`):**
Discharges `hLinkSound` purely from `EvalAbi.evalAbi_sound_typedCert` with ZERO external
grounding hypothesis! -/
theorem evalAbi_discharges_hLinkSound_concrete (reg : EvalAbiCircuitRegistry)
    {stmt : Ix.DynamicLink.DynamicLinkStatement} {b : _root_.Address}
    {e₀ : Ix.DynamicLink.EvalAssumption} {entry : Ix.DynamicLink.LinkedCircuitEntry}
    (hDL : EvalAbiDynamicLinkValid reg stmt)
    (hRec : EvalAbiLinkedRecords stmt b e₀ entry)
    (hEntry : reg.Entry entry) :
    EvalAbiEvalHolds reg b e₀ :=
  evalAbi_discharges_hLinkSound reg.toAllowlist hDL hRec hEntry

/-- **Concrete `Aggr.AggrSemantics` with `hLinkSound` Discharged via `EvalAbi.evalAbi_sound_typedCert`
(`compiledLeafShardedAggrSemantics_withEvalAbi`):**
Instantiates `compiledShardedAggrSemantics` with `LinkedRecords := EvalAbiLinkedRecords`,
`LinkHolds := allowlist.Admits`, and `hLinkSound := evalAbi_discharges_hLinkSound allowlist` —
eliminating the undischarged `hLinkSound` parameter completely! -/
def compiledLeafShardedAggrSemantics_withEvalAbi
    (cfg : CompiledLeafConfig)
    (V : IxVM.Refinement.View)
    (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (seeds : List _root_.Address)
    (Dep : _root_.Address → _root_.Address → Prop)
    (AxHolds : _root_.Address → _root_.Address → Prop)
    (EvalHolds : _root_.Address → Ix.DynamicLink.EvalAssumption → Prop)
    (LiteralClassOf : _root_.Address → _root_.Address → Prop)
    (DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop)
    (allowlist : EvalAbiAllowlist DynamicLinkValid EvalHolds)
    (hClassAx : ∀ {b k a}, LiteralClassOf b k → AxHolds k a → AxHolds b a)
    (hClassEval : ∀ {b k e}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e)
    (hClassLink : ∀ {b k l}, LiteralClassOf b k → allowlist.Admits k l → allowlist.Admits b l)
    (shardCount : Nat → Nat)
    (shardResidual : Nat → Nat → Ix.Cert.MultiStark.K)
    (messagesAccFn : Nat → Ix.Cert.MultiStark.K)
    (hBatchSound : ∀ (batchId : Nat) (mode : _root_.Aggr.ValidatorMode _root_.Address)
      (S A Ax : _root_.Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop),
      Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId)
        (_root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) =
        Ix.Cert.Aggr.kResidualMonoid.zero →
      (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
        (_root_.Address → Prop) → (_root_.Address → Prop) →
        (Ix.DynamicLink.EvalAssumption → Prop) → Prop) →
      batchClaim batchId mode S A Ax EvalA →
      ((mode.bindingCond (fun b => b = b₀) → ∀ x, S x →
          ConditionalCheckedWithLinks AxHolds EvalHolds allowlist.Admits
            (fun _ x => x ∈ seeds → CompiledShardedKernelModel.{u} V hashedBlobs refs b₀ seeds)
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S x → Dep x y → S y ∨ A y))) :
    _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry :=
  compiledShardedAggrSemantics.{u} cfg V hashedBlobs refs b₀ seeds
    Dep AxHolds EvalHolds allowlist.Admits LiteralClassOf DynamicLinkValid EvalAbiLinkedRecords
    (evalAbi_discharges_hLinkSound allowlist) hClassAx hClassEval hClassLink
    shardCount shardResidual messagesAccFn hBatchSound

/-- **Dynamically Linked Root Soundness (`acceptedAggrTree_linked_evalAbi_sound`):**
Covers dynamically linked aggregation roots (`validator = 12` `.linked b₀` OR `validator = 13`
`.bindingLinked b₀`, with `A = ∅`, `EvalA = ∅`, explicit `Ax`, and explicit committed `Linked`)
over `compiledLeafShardedAggrSemantics_withEvalAbi` — with **ZERO undischarged `hLinkSound` hypothesis**!

Whenever every user axiom `a ∈ Ax` satisfies `AxHolds b₀ a` and every committed external circuit
`l ∈ Linked` is admitted by the consumer allowlist (`allowlist.Admits b₀ l`, pinned to a
`TypedEvalAbiCert` via `EvalAbi.evalAbi_sound_typedCert`):
1. Every subject `x ∈ S` satisfies `x ∈ seeds → CompiledShardedKernelModel.{u}` — yielding an
   ACTUAL `Nonempty (Ix.Kernel.Model W env)` and `Ix.Kernel.Consistent env` (for every
   `[Ix.Kernel.SetTheory W]`) storing every seed via concrete `SeedStoredAt` (barring a
   run/view-scoped BLAKE3 collision `RunOrViewCollision V`)!
2. `S` is `Dep`-closed (`∀ x y, S x → Dep x y → S y`); AND
3. Every linked circuit `l ∈ Linked` is backed by an explicit `EvalAbiAllowlistEntry` (`TypedEvalAbiCert`). -/
theorem acceptedAggrTree_linked_evalAbi_sound (W : Type u) [Ix.Kernel.SetTheory W]
    {cfg : CompiledLeafConfig}
    {V : IxVM.Refinement.View}
    {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {seeds : List _root_.Address}
    {Dep : _root_.Address → _root_.Address → Prop}
    {AxHolds : _root_.Address → _root_.Address → Prop}
    {EvalHolds : _root_.Address → Ix.DynamicLink.EvalAssumption → Prop}
    {LiteralClassOf : _root_.Address → _root_.Address → Prop}
    {DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop}
    {allowlist : EvalAbiAllowlist DynamicLinkValid EvalHolds}
    {hClassAx : ∀ {b k a}, LiteralClassOf b k → AxHolds k a → AxHolds b a}
    {hClassEval : ∀ {b k e}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e}
    {hClassLink : ∀ {b k l}, LiteralClassOf b k → allowlist.Admits k l → allowlist.Admits b l}
    {shardCount : Nat → Nat}
    {shardResidual : Nat → Nat → Ix.Cert.MultiStark.K}
    {messagesAccFn : Nat → Ix.Cert.MultiStark.K}
    {hBatchSound : ∀ (batchId : Nat) (mode : _root_.Aggr.ValidatorMode _root_.Address)
      (S A Ax : _root_.Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop),
      Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId)
        (_root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) =
        Ix.Cert.Aggr.kResidualMonoid.zero →
      (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
        (_root_.Address → Prop) → (_root_.Address → Prop) →
        (Ix.DynamicLink.EvalAssumption → Prop) → Prop) →
      batchClaim batchId mode S A Ax EvalA →
      ((mode.bindingCond (fun b => b = b₀) → ∀ x, S x →
          ConditionalCheckedWithLinks AxHolds EvalHolds allowlist.Admits
            (fun _ x => x ∈ seeds → CompiledShardedKernelModel.{u} V hashedBlobs refs b₀ seeds)
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S x → Dep x y → S y ∨ A y))}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {mode : _root_.Aggr.ValidatorMode _root_.Address}
    (hLinkedMode : mode = .linked b₀ ∨ mode = .bindingLinked b₀)
    {S Ax : _root_.Address → Prop} {Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop}
    (hAx : ∀ a, Ax a → AxHolds b₀ a)
    (hAllow : ∀ l, Linked l → allowlist.Admits b₀ l)
    (t : AcceptedAggrTree
      (compiledLeafShardedAggrSemantics_withEvalAbi.{u} cfg V hashedBlobs refs b₀ seeds
        Dep AxHolds EvalHolds LiteralClassOf DynamicLinkValid allowlist
        hClassAx hClassEval hClassLink shardCount shardResidual messagesAccFn hBatchSound)
      batchClaim
      (.checkEnv mode S (fun _ => False) Ax (fun _ => False) Linked)) :
    (∀ x, S x → x ∈ seeds →
      RunOrViewCollision V hashedBlobs refs ∨
        ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
          tblBytes ∈ hashedBlobs ∧
          _root_.Address.blake3Pure tblBytes = b₀ ∧
          Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
          tRole.check = .ok () ∧
          IxVM.Consistency.AllBound tRole ∧
          (∀ s ∈ seeds, SeedStoredAt tRole hashedBlobs env s) ∧
          Nonempty (Ix.Kernel.Model W env) ∧
          Ix.Kernel.Consistent env) ∧
    (∀ x y, S x → Dep x y → S y) ∧
    (∀ l, Linked l → Nonempty (EvalAbiAllowlistEntry DynamicLinkValid EvalHolds b₀ l)) := by
  obtain ⟨hChk, hCl, _⟩ := _root_.Aggr.aggrDerivation19_invariant (acceptedAggrTree_refines_derivation19 t)
  have hBindCond : mode.bindingCond (fun b => b = b₀) := by
    rcases hLinkedMode with rfl | rfl
    · exact trivial
    · exact rfl
  have hBindOf : mode.bindingOf = b₀ := by
    rcases hLinkedMode with rfl | rfl <;> rfl
  have hModel : ∀ x, S x → x ∈ seeds →
      CompiledShardedKernelModel.{u} V hashedBlobs refs b₀ seeds := by
    intro x hx hxs
    have hc := hChk hBindCond x hx
    rw [hBindOf] at hc
    exact hc hAx (fun _ h => h.elim) hAllow hxs
  refine ⟨?_, fun x y hx hDep => (hCl x y hx hDep).elim id False.elim,
    fun l hl => allowlist.certOf (hAllow l hl)⟩
  intro x hx hxs
  rcases hModel x hx hxs with hCol | hOk
  · exact Or.inl hCol
  · exact Or.inr (compiledLeafKernelModel_consistent W hOk)

end EvalAbiDynamicLinkBridge

/-! ## Section 5: Part 3 Headline — End-to-End Composition with `CompressionCert` + `Aiur.MultiStarkBridge` -/

section EndToEndCompressionAndMultiStarkBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open IxCC IxCC.AiurBackend
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower (qualified qualifyExprF hasDoubleColon entryName natLimit)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.TypedRep (Rep)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedWorld (checkTypedWorld)
open IxCC.AiurBackend.Progress (checkShape)
open IxCC.AiurBackend.WitnessIO
  (ByteStreamRel StarkIOWorld KzgIOWorld
   WitnessChannelKind witnessVarName witnessWrapperBody)
open IxCC.AiurBackend.CompressionIntrinsics (CompressionConfig)
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (GLF CompressionLowerBridge CompressionCert
   compressionCert_witness_goldilocks compressionCert_witness_bn254 compressionCert_witness_bls12381)
open Ix.Cert.Aggr Ix.Cert.Aggr.CompiledLeaf

/-- Canonical 16-word public input vector `[allowed0..7, outClaim0..7]` for `MultiStark::ix_aggr`,
embedded into an arbitrary field `F` via `SourceValue.field (n : F)`. -/
def aggregatePubVals (F : Type) [Field F]
    (allowedDigest outClaimDigest : Digest32Words) : List (SourceValue F) :=
  [allowedDigest.w0, allowedDigest.w1, allowedDigest.w2, allowedDigest.w3,
   allowedDigest.w4, allowedDigest.w5, allowedDigest.w6, allowedDigest.w7,
   outClaimDigest.w0, outClaimDigest.w1, outClaimDigest.w2, outClaimDigest.w3,
   outClaimDigest.w4, outClaimDigest.w5, outClaimDigest.w6, outClaimDigest.w7].map
    (fun n => .field (n : F))

/-- Pre-intrinsic functional refinement contract linking the lowered aggregator verifier
`checkFnName` in `wOrig` to `AggregatePure.verifyAggregateStep` over `k` `ByteStreamRel`-linked
witness byte streams deserialized via `decodeWitness`. -/
def VerifyAggregateStepEvalSound {F : Type} [Field F] [DecidableEq F]
    (wOrig : World F) (checkFnName : String) (numChannels : Nat)
    (decodeWitness : List (List UInt8) → AggrStepWitness)
    (allowedDigest outClaimDigest : Digest32Words) : Prop :=
  ∀ (h1 h2 : Heap F) (wPtrs : List (SourceValue F)) (ws : List (List UInt8)),
    ws.length = numChannels →
    List.Forall₂ (ByteStreamRel h1) ws wPtrs →
    EvalFn wOrig checkFnName (aggregatePubVals F allowedDigest outClaimDigest ++ wPtrs) h1 (.field 1) h2 →
    verifyAggregateStep allowedDigest outClaimDigest (decodeWitness ws) = 1

/-- Witness-wrapper postcondition predicate passed to `CompressionCert.accepted_witness_assertOk_sound`. -/
def AggregateStepWitnessSpec {F : Type} [Field F]
    (numChannels : Nat) (decodeWitness : List (List UInt8) → AggrStepWitness)
    (allowedDigest outClaimDigest : Digest32Words)
    (pub : List (SourceValue F)) (ws : List (List UInt8)) : Prop :=
  pub = aggregatePubVals F allowedDigest outClaimDigest →
  ws.length = numChannels →
  AggregateStepAccepted allowedDigest outClaimDigest (decodeWitness ws)

private theorem verifyAggregateStepEvalSound_to_witnessSpec {F : Type} [Field F] [DecidableEq F]
    {wOrig : World F} {checkFnName : String} {numChannels : Nat}
    {decodeWitness : List (List UInt8) → AggrStepWitness}
    {allowedDigest outClaimDigest : Digest32Words}
    (href : VerifyAggregateStepEvalSound wOrig checkFnName numChannels decodeWitness
      allowedDigest outClaimDigest) :
    ∀ (pubArgs : List (SourceValue F)) (h1 h2 : Heap F)
      (wPtrs : List (SourceValue F)) (ws : List (List UInt8)),
      List.Forall₂ (ByteStreamRel h1) ws wPtrs →
      EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
      AggregateStepWitnessSpec numChannels decodeWitness allowedDigest outClaimDigest pubArgs ws := by
  intro pubArgs h1 h2 wPtrs ws hRel ev hpub hlen
  subst hpub
  exact verifyAggregateStep_sound (href h1 h2 wPtrs ws hlen hRel ev)

/-- **Part 3 Headline (`compressionCert_aggregateStep_accepted`, Arbitrary Prime Field `F`):**
Any accepted trace (`cert.plan.checkMemo = .ok ()`) of an `IxCCAiur`-compiled `--assert-ok`
`AggregatePure` step circuit over `[Field F] [DecidableEq F]` yields finite witness streams
satisfying full `AggregateStepAccepted` (including exact 80-byte allowed-blob pin,
`CompressWrapAccepted` on every child, Shape 10 `ShardAccepted` & `K` sum, Shape 17
`SecurityEnvelopeOk`, and Shape 18 validator `14`/`15` & `12`/`13` isolation)! -/
theorem compressionCert_aggregateStep_accepted {F : Type} [Field F] [DecidableEq F]
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program F} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : F) ≠ 0)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : Aiur.Generic.SourceSemantics.World F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF F (witnessWrapperBody pubParams channels checkFnName false)))
    (decodeWitness : List (List UInt8) → AggrStepWitness)
    {allowedDigest outClaimDigest : Digest32Words}
    (href : VerifyAggregateStepEvalSound wOrig checkFnName channels.length decodeWitness
      allowedDigest outClaimDigest)
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (aggregatePubVals F allowedDigest outClaimDigest)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])) :
    ∃ ws : List (List UInt8),
      ws.length = channels.length ∧
      AggregateStepAccepted allowedDigest outClaimDigest (decodeWitness ws) := by
  obtain ⟨ws, hwsLen, _, hspec⟩ :=
    cert.accepted_witness_assertOk_sound characteristic hAssert hsio hkio bridge
      hchkQual hnd hwrap (verifyAggregateStepEvalSound_to_witnessSpec href)
      valid signed rooted outside bound checked arguments decoded
  exact ⟨ws, hwsLen, hspec rfl hwsLen⟩

/-- **Goldilocks (`p_G`) Specialization (`compressionCert_aggregateStep_goldilocks`):** -/
theorem compressionCert_aggregateStep_goldilocks
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GLF} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : Aiur.Generic.SourceSemantics.World GLF}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF GLF (witnessWrapperBody pubParams channels checkFnName false)))
    (decodeWitness : List (List UInt8) → AggrStepWitness)
    {allowedDigest outClaimDigest : Digest32Words}
    (href : VerifyAggregateStepEvalSound wOrig checkFnName channels.length decodeWitness
      allowedDigest outClaimDigest)
    {rom : Aiur.WidthROM GLF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GLF)} {output : Aiur.WireValue GLF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GLF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GLF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (aggregatePubVals GLF allowedDigest outClaimDigest)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])) :
    ∃ ws : List (List UInt8),
      ws.length = channels.length ∧
      AggregateStepAccepted allowedDigest outClaimDigest (decodeWitness ws) := by
  obtain ⟨ws, hwsLen, _, hspec⟩ :=
    compressionCert_witness_goldilocks cert hAssert hsio hkio bridge
      hchkQual hnd hwrap (verifyAggregateStepEvalSound_to_witnessSpec href)
      valid signed rooted outside bound checked arguments decoded
  exact ⟨ws, hwsLen, hspec rfl hwsLen⟩

/-- **BN254 (`Fr`) Specialization (`compressionCert_aggregateStep_bn254`):** -/
theorem compressionCert_aggregateStep_bn254
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : Aiur.Generic.SourceSemantics.World Aiur.Library.Field.BN254.F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF Aiur.Library.Field.BN254.F (witnessWrapperBody pubParams channels checkFnName false)))
    (decodeWitness : List (List UInt8) → AggrStepWitness)
    {allowedDigest outClaimDigest : Digest32Words}
    (href : VerifyAggregateStepEvalSound wOrig checkFnName channels.length decodeWitness
      allowedDigest outClaimDigest)
    {rom : Aiur.WidthROM Aiur.Library.Field.BN254.F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BN254.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BN254.F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.Field.BN254.F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BN254.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (aggregatePubVals Aiur.Library.Field.BN254.F allowedDigest outClaimDigest)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])) :
    ∃ ws : List (List UInt8),
      ws.length = channels.length ∧
      AggregateStepAccepted allowedDigest outClaimDigest (decodeWitness ws) := by
  obtain ⟨ws, hwsLen, _, hspec⟩ :=
    compressionCert_witness_bn254 cert hAssert hsio hkio bridge
      hchkQual hnd hwrap (verifyAggregateStepEvalSound_to_witnessSpec href)
      valid signed rooted outside bound checked arguments decoded
  exact ⟨ws, hwsLen, hspec rfl hwsLen⟩

/-- **BLS12-381 (`Fr`) Specialization (`compressionCert_aggregateStep_bls12381`):** -/
theorem compressionCert_aggregateStep_bls12381
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : Aiur.Generic.SourceSemantics.World Aiur.Library.Field.BLS12381.F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF Aiur.Library.Field.BLS12381.F (witnessWrapperBody pubParams channels checkFnName false)))
    (decodeWitness : List (List UInt8) → AggrStepWitness)
    {allowedDigest outClaimDigest : Digest32Words}
    (href : VerifyAggregateStepEvalSound wOrig checkFnName channels.length decodeWitness
      allowedDigest outClaimDigest)
    {rom : Aiur.WidthROM Aiur.Library.Field.BLS12381.F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BLS12381.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BLS12381.F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.Field.BLS12381.F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BLS12381.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (aggregatePubVals Aiur.Library.Field.BLS12381.F allowedDigest outClaimDigest)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])) :
    ∃ ws : List (List UInt8),
      ws.length = channels.length ∧
      AggregateStepAccepted allowedDigest outClaimDigest (decodeWitness ws) := by
  obtain ⟨ws, hwsLen, _, hspec⟩ :=
    compressionCert_witness_bls12381 cert hAssert hsio hkio bridge
      hchkQual hnd hwrap (verifyAggregateStepEvalSound_to_witnessSpec href)
      valid signed rooted outside bound checked arguments decoded
  exact ⟨ws, hwsLen, hspec rfl hwsLen⟩

/-- **Source-Level `Recheck.FrontFir` Composition (`compressionCert_aggregateStep_source_accepted`):**
Composes `CompressionCert.accepted_assertOk_source` directly with `verifyAggregateStep_sound`
(`plan.checkMemo` → `Sem.Lang.run = .ok v ∧ obs v = some (.nat 1)` → `AggregateStepAccepted`)! -/
theorem compressionCert_aggregateStep_source_accepted {p : Nat} [Fact (Nat.Prime p)]
    (fc : FieldCompatible64 (ZMod p))
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : ZMod p) ≠ 0)
    (hnat : natLimit ≤ p)
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program (ZMod p)} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : CompressionCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source (ZMod p)} (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions sOrig.world)
    {as : List (ZMod p)}
    {rom : Aiur.WidthROM (ZMod p)} (valid : rom.Valid)
    {wires : List (Aiur.WireValue (ZMod p))} {output : Aiur.WireValue (ZMod p)}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message (ZMod p)}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow (ZMod p))} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Aiur.Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true)
    {allowedDigest outClaimDigest : Digest32Words} {w : AggrStepWitness}
    (hSrcRefine :
      (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1)) →
      verifyAggregateStep allowedDigest outClaimDigest w = 1) :
    AggregateStepAccepted allowedDigest outClaimDigest w :=
  verifyAggregateStep_sound <| hSrcRefine <|
    cert.accepted_assertOk_source fc characteristic hnat hf hAssert hexp hret hfn
      hwOrig bridge valid signed rooted outside bound checked arguments decoded hcov hshape

/-- **Full `MultiStarkBridge` + `CompressionCert` + `AggregatePure` Bridge (Goldilocks):**
Starts directly from `Aiur.MultiStarkBridge.LoweredSystemSatisfied` on the compiled `AggregatePure`
verifier circuit (discharging BOTH `rom.Valid` AND `cert.plan.checkMemo = .ok ()` automatically
via `Aiur.MultiStarkBridge.lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_goldilocks`!),
and reaches `AggregateStepAccepted` via `CompressionCert`! -/
theorem loweredSystem_compressionCert_aggregateStep_goldilocks
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GLF} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : Aiur.Generic.SourceSemantics.World GLF}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF GLF (witnessWrapperBody pubParams channels checkFnName false)))
    (decodeWitness : List (List UInt8) → AggrStepWitness)
    {allowedDigest outClaimDigest : Digest32Words}
    (href : VerifyAggregateStepEvalSound wOrig checkFnName channels.length decodeWitness
      allowedDigest outClaimDigest)
    {wires : List (Aiur.WireValue GLF)} {output : Aiur.WireValue GLF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GLF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (aggregatePubVals GLF allowedDigest outClaimDigest)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace GLF))
    (hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check
      (Aiur.Optimized.Depth.system cert.dcfg cert.physical.system)
      (Aiur.Tiling.Grouped.allChips cert.plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system cert.dcfg cert.physical.system).checkContext
      (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    ∃ ws : List (List UInt8),
      ws.length = channels.length ∧
      AggregateStepAccepted allowedDigest outClaimDigest (decodeWitness ws) := by
  obtain ⟨_, hromValid, wrows, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_goldilocks
      cert.compiled.circuit cert.physical cert.plan cert.depthPlanOk callableId idOk names
      fixedMaps romWidths hndRom logBlowup extDegree romLayout root traces hsat hrowsBound
      hbudget hromCap hromWidths hmemWidth hshaped hctxEmpty
  exact compressionCert_aggregateStep_goldilocks cert hAssert hsio hkio bridge hchkQual hnd hwrap
    decodeWitness href hromValid signed rooted outside hbound hchecked arguments decoded

/-- **UNIFIED END-TO-END CROWN-JEWEL THEOREM (`loweredSystem_compressionCert_aggregate_to_kernel_model`):**
Composes ALL stages of the pure-Lean certified stack in ONE unbroken theorem:
1. `Aiur.MultiStarkBridge.LoweredSystemSatisfied` on the `IxCCAiur`-compiled `AggregatePure`
   circuit (`cert : CompressionCert` over `GLF`) → `cert.plan.checkMemo = .ok ()` →
   `CompressionCert` (`SrcEval`) → `AggregateStepAccepted` (exact allowed-blob pin,
   `CompressWrapAccepted` children, Shape 18 Mode 2 `14`/`15` isolation);
2. `AcceptedAggrTree` rooted at an unconditional binding-discharged `CheckEnv` (`validator ∈ {3, 5}`,
   `A = ∅`, `Ax = ∅`, `EvalA = ∅`, `Linked = ∅`) → `AggrDerivation19`, `AggrNodeHolds`, and
   `t.dynamicLinkDischarges = 0`;
3. `CompiledLeafSound` + `CompiledClosedPartition` + `CompiledPartitionCoherence` →
   `Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sharded_model` →
   an ACTUAL set-theoretic **`Nonempty (Ix.Kernel.Model W env)`** + **`Ix.Kernel.Consistent env`**
   storing every seed in `S` via `SeedStoredAt` in EVERY `Ix.Kernel.SetTheory W`! -/
theorem loweredSystem_compressionCert_aggregate_to_kernel_model (W : Type u) [Ix.Kernel.SetTheory W]
    -- 1. Outer `IxCCAiur`-compiled `AggregatePure` circuit (`LoweredSystemSatisfied` → `CompressionCert`)
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GLF} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : Aiur.Generic.SourceSemantics.World GLF}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF GLF (witnessWrapperBody pubParams channels checkFnName false)))
    (decodeWitness : List (List UInt8) → AggrStepWitness)
    {allowedDigest outClaimDigest : Digest32Words}
    (href : VerifyAggregateStepEvalSound wOrig checkFnName channels.length decodeWitness
      allowedDigest outClaimDigest)
    {wires : List (Aiur.WireValue GLF)} {output : Aiur.WireValue GLF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GLF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (aggregatePubVals GLF allowedDigest outClaimDigest)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace GLF))
    (hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check
      (Aiur.Optimized.Depth.system cert.dcfg cert.physical.system)
      (Aiur.Tiling.Grouped.allChips cert.plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system cert.dcfg cert.physical.system).checkContext
      (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ())
    -- 2. Accepted aggregation tree & compiled-leaf sharded partition (`Ix.Cert.Aggr.CompiledLeaf`)
    {cfg : CompiledLeafConfig}
    {RunOk : _root_.Address → List ByteArray → Prop}
    {Verdict : _root_.Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {mode : _root_.Aggr.ValidatorMode _root_.Address} (hDis : mode.isBindingDischarged = true)
    {b : _root_.Address} {assumed : Bool} {V : IxVM.Refinement.View}
    {entries : List CompiledShardEntry} {S : _root_.Address → Prop}
    (hLeaf : CompiledLeafSound cfg RunOk Verdict)
    (hPart : CompiledClosedPartition cfg b assumed V entries)
    (hCoh : CompiledPartitionCoherence.{u} Verdict b assumed V entries)
    (hS : ∀ x, S x ↔ x ∈ CompiledShardEntry.allSeeds entries)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    (∃ ws : List (List UInt8),
      ws.length = channels.length ∧
      AggregateStepAccepted allowedDigest outClaimDigest (decodeWitness ws)) ∧
    ((∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
     (∀ x y, S x → sem.Dep x y → S y) ∧
     t.dynamicLinkDischarges = 0 ∧
     (∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
         (entryBlobs : List (List ByteArray)),
       (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b)) ∧
       RunOk (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
       List.Forall₂ (fun e blobs => RunOk e.claimDigest blobs) entries entryBlobs ∧
       (RunOrViewCollision V (bindBlobs ++ entryBlobs.flatten)
           (bindingBytes :: CompiledShardEntry.allBytes entries) ∨
         ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
           tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
           _root_.Address.blake3Pure tblBytes = b ∧
           Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
           tRole.check = .ok () ∧
           IxVM.Consistency.AllBound tRole ∧
           (∀ s, S s → SeedStoredAt tRole (bindBlobs ++ entryBlobs.flatten) env s) ∧
           Nonempty (Ix.Kernel.Model W env) ∧
           Ix.Kernel.Consistent env))) :=
  ⟨loweredSystem_compressionCert_aggregateStep_goldilocks cert hAssert hsio hkio bridge
      hchkQual hnd hwrap decodeWitness href signed rooted outside arguments decoded
      callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout
      traces hsat hrowsBound hbudget hromCap hromWidths hmemWidth hshaped hctxEmpty,
    acceptedAggrTree_compiledLeaf_yields_kernel_model W hDis hLeaf hPart hCoh hS t⟩

section HandwrittenEndToEnd

open IxVM.Consistency IxVM.Refinement IxVM.Refinement.Endpoint

/-- **Restored Hand-Written `IxVM` End-to-End Composition Theorem (`loweredSystem_compressionCert_aggregate_to_kernel_model_handwritten`, `E1c`):**
Retained beside the compiled-leaf `loweredSystem_compressionCert_aggregate_to_kernel_model` so
both the compiled-leaf path (`Ix.Cert.Aggr.CompiledLeaf`) and the unconditional hand-written
`circuitShardedComposed` path (`IxVMRefinement.Endpoint.ConditionalShards`) coexist in `AggregateSpec`.

Conjoins:
1. Outer `IxCCAiur`-compiled `AggregatePure` circuit (`LoweredSystemSatisfied` → `CompressionCert`
   → `AggregateStepAccepted`), and
2. Accepted 19-shape aggregation tree `t` + hand-written `IxVM` `binding` run `runB` + closed
   sharded partition `shardRuns` (`circuitShardedComposed` → `Nonempty (Ix.Kernel.Model W (claimedEnv env))`
   + `SeedsNotFalse` + `SeedsInhabited`, barring a BLAKE3 collision).

**Honest `D2` scope note:** Both conjuncts take trace-level satisfaction (`LoweredSystemSatisfied`
/ `AcceptedCircuitRun`), and the outer `AggregateStepAccepted` and tree `t` are conjoined rather
than extracting `t` / `shardRuns` from raw STARK proof bytes (`verifyBatchBytes`). -/
theorem loweredSystem_compressionCert_aggregate_to_kernel_model_handwritten (W : Type u)
    [Ix.Kernel.SetTheory W]
    -- 1. Outer `IxCCAiur`-compiled `AggregatePure` circuit (`LoweredSystemSatisfied` → `CompressionCert`)
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GLF} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : Aiur.Generic.SourceSemantics.World GLF}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF GLF (witnessWrapperBody pubParams channels checkFnName false)))
    (decodeWitness : List (List UInt8) → AggrStepWitness)
    {allowedDigest outClaimDigest : Digest32Words}
    (href : VerifyAggregateStepEvalSound wOrig checkFnName channels.length decodeWitness
      allowedDigest outClaimDigest)
    {wires : List (Aiur.WireValue GLF)} {output : Aiur.WireValue GLF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GLF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (aggregatePubVals GLF allowedDigest outClaimDigest)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace GLF))
    (hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check
      (Aiur.Optimized.Depth.system cert.dcfg cert.physical.system)
      (Aiur.Tiling.Grouped.allChips cert.plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system cert.dcfg cert.physical.system).checkContext
      (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ())
    -- 2. Accepted aggregation tree & hand-written sharded IxVM runs (`ConditionalShards.lean`)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {mode : _root_.Aggr.ValidatorMode _root_.Address} (hDis : mode.isBindingDischarged = true)
    {b : _root_.Address} {S : _root_.Address → Prop}
    {dB : IxVM.Refinement.Digest} (runB : AcceptedCircuitRun dB)
    {bytesB : ByteArray} {spec : _root_.Address}
    (hdeB : Ix.Claim.de bytesB = .ok (.binding spec b))
    (hdB : IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesB) = dB)
    (shardRuns : List (Sigma AcceptedCircuitRun))
    (hSumRom : (shardRuns.map fun r => r.2.rom.entries.length).sum ≤ 2 ^ 39)
    {assumed : Bool} {V : IxVM.Refinement.View} {entries : List ShardClaimEntry}
    (hPart : ClosedShardPartition (shardRuns.map (·.1)) b assumed V entries)
    (hS : ∀ x, S x ↔ x ∈ ShardClaimEntry.allSeeds entries)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    (∃ ws : List (List UInt8),
      ws.length = channels.length ∧
      AggregateStepAccepted allowedDigest outClaimDigest (decodeWitness ws)) ∧
    (∃ (callsB : List (Aiur.Generic.SourceSemantics.Call IxVM.F))
      (shardCalls : List (List (Aiur.Generic.SourceSemantics.Call IxVM.F))),
      (∃ vB hB, Aiur.Generic.SourceSemantics.ObsFn IxVM.source.world IxVM.Refinement.verifyClaim
          [IxVM.Refinement.digestValue dB] [] vB hB callsB ∧
        Aiur.Generic.SourceSemantics.CallsInROM (runB.compiled.traceROM runB.rom) callsB) ∧
      List.Forall₂ (fun (run : Sigma AcceptedCircuitRun) calls =>
        ∃ v h, Aiur.Generic.SourceSemantics.ObsFn IxVM.source.world IxVM.Refinement.verifyClaim
            [IxVM.Refinement.digestValue run.1] [] v h calls ∧
          Aiur.Generic.SourceSemantics.CallsInROM (run.2.compiled.traceROM run.2.rom) calls)
        shardRuns shardCalls ∧
      (NoBlockAssumedRef shardCalls.flatten (ShardClaimEntry.allAsms entries) →
        (∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
        (∀ x y, S x → sem.Dep x y → S y) ∧
        t.dynamicLinkDischarges = 0 ∧
        (V.HashedCollision (ShardClaimEntry.allBytes entries ++ bytesB :: committedFootprint)
            (shardCalls.flatten ++ callsB) ∨
          ComposedWith.{u}
            (fun tRole R envT =>
              (∃ (E₀ : Ixon.Env) (env : Ix.Kernel.Env .anon),
                LoadedBy shardCalls.flatten E₀ ∧
                (∀ ci ∈ envT.consts, ci ∈ env.consts) ∧
                (∀ s, S s → ∀ s', SeedConstant E₀ s s' →
                  ∃ ci, env.find? (keyOf tRole s') = some ci ∧
                    (PinnedBasis ci ∨ KeptIn tRole (storeOver E₀ R) (blobOver E₀ R) s' ci)) ∧
                Nonempty (Ix.Kernel.Model W (claimedEnv env))) ∧
              SeedsNotFalse shardCalls.flatten tRole R (ShardClaimEntry.allSeeds entries) ∧
              SeedsInhabited.{u} shardCalls.flatten tRole R (ShardClaimEntry.allSeeds entries))
            callsB b))) :=
  ⟨loweredSystem_compressionCert_aggregateStep_goldilocks cert hAssert hsio hkio bridge
      hchkQual hnd hwrap decodeWitness href signed rooted outside arguments decoded
      callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout
      traces hsat hrowsBound hbudget hromCap hromWidths hmemWidth hshaped hctxEmpty,
    acceptedAggrTree_sharded_yields_kernel_model W hDis runB hdeB hdB shardRuns hSumRom hPart hS t⟩

end HandwrittenEndToEnd

/-- **UNIFIED DYNAMICALLY-LINKED END-TO-END THEOREM (`loweredSystem_compressionCert_linked_aggregate_to_kernel_model`):**
Extends `loweredSystem_compressionCert_aggregate_to_kernel_model` to dynamically linked roots
(`validator = 12` `.linked b₀` or `validator = 13` `.bindingLinked b₀`) with `hLinkSound`
discharged unconditionally from `EvalAbi.evalAbi_sound_typedCert` via `EvalAbiAllowlist`!

Composes in ONE unbroken theorem:
1. Outer `IxCCAiur`-compiled `AggregatePure` circuit (`LoweredSystemSatisfied` → `CompressionCert` →
   `AggregateStepAccepted`),
2. Accepted 19-shape aggregation tree `t` rooted at a dynamically linked `.linked b₀` / `.bindingLinked b₀`
   claim over `compiledLeafShardedAggrSemantics_withEvalAbi` (ZERO undischarged `hLinkSound` hypothesis!),
3. Consumer allowlist admitting every committed `l ∈ Linked` (backed by `TypedEvalAbiCert`),
concluding `AggregateStepAccepted`, `Dep`-closure, per-entry
`EvalAbiAllowlistEntry` backing, and actual set-theoretic `Nonempty (Ix.Kernel.Model W env)`
+ `Ix.Kernel.Consistent env` (barring a run/view-scoped BLAKE3 collision) for every `x ∈ S ∩ seeds`! -/
theorem loweredSystem_compressionCert_linked_aggregate_to_kernel_model (W : Type u)
    [Ix.Kernel.SetTheory W]
    -- 1. Outer `IxCCAiur`-compiled `AggregatePure` circuit (`LoweredSystemSatisfied` → `CompressionCert`)
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GLF} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : Aiur.Generic.SourceSemantics.World GLF}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF GLF (witnessWrapperBody pubParams channels checkFnName false)))
    (decodeWitness : List (List UInt8) → AggrStepWitness)
    {allowedDigest outClaimDigest : Digest32Words}
    (href : VerifyAggregateStepEvalSound wOrig checkFnName channels.length decodeWitness
      allowedDigest outClaimDigest)
    {wires : List (Aiur.WireValue GLF)} {output : Aiur.WireValue GLF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GLF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (aggregatePubVals GLF allowedDigest outClaimDigest)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace GLF))
    (hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check
      (Aiur.Optimized.Depth.system cert.dcfg cert.physical.system)
      (Aiur.Tiling.Grouped.allChips cert.plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system cert.dcfg cert.physical.system).checkContext
      (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ())
    -- 2. Dynamically linked aggregation tree with `EvalAbi`-discharged `hLinkSound`
    {cfg : CompiledLeafConfig}
    {V : IxVM.Refinement.View}
    {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {seeds : List _root_.Address}
    {Dep : _root_.Address → _root_.Address → Prop}
    {AxHolds : _root_.Address → _root_.Address → Prop}
    {EvalHolds : _root_.Address → Ix.DynamicLink.EvalAssumption → Prop}
    {LiteralClassOf : _root_.Address → _root_.Address → Prop}
    {DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop}
    {allowlist : EvalAbiAllowlist DynamicLinkValid EvalHolds}
    {hClassAx : ∀ {b k a}, LiteralClassOf b k → AxHolds k a → AxHolds b a}
    {hClassEval : ∀ {b k e}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e}
    {hClassLink : ∀ {b k l}, LiteralClassOf b k → allowlist.Admits k l → allowlist.Admits b l}
    {shardCount : Nat → Nat}
    {shardResidual : Nat → Nat → Ix.Cert.MultiStark.K}
    {messagesAccFn : Nat → Ix.Cert.MultiStark.K}
    {hBatchSound : ∀ (batchId : Nat) (mode : _root_.Aggr.ValidatorMode _root_.Address)
      (S A Ax : _root_.Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop),
      Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId)
        (_root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) =
        Ix.Cert.Aggr.kResidualMonoid.zero →
      (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
        (_root_.Address → Prop) → (_root_.Address → Prop) →
        (Ix.DynamicLink.EvalAssumption → Prop) → Prop) →
      batchClaim batchId mode S A Ax EvalA →
      ((mode.bindingCond (fun b => b = b₀) → ∀ x, S x →
          ConditionalCheckedWithLinks AxHolds EvalHolds allowlist.Admits
            (fun _ x => x ∈ seeds → CompiledShardedKernelModel.{u} V hashedBlobs refs b₀ seeds)
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S x → Dep x y → S y ∨ A y))}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {mode : _root_.Aggr.ValidatorMode _root_.Address}
    (hLinkedMode : mode = .linked b₀ ∨ mode = .bindingLinked b₀)
    {S Ax : _root_.Address → Prop} {Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop}
    (hAx : ∀ a, Ax a → AxHolds b₀ a)
    (hAllow : ∀ l, Linked l → allowlist.Admits b₀ l)
    (t : AcceptedAggrTree
      (compiledLeafShardedAggrSemantics_withEvalAbi.{u} cfg V hashedBlobs refs b₀ seeds
        Dep AxHolds EvalHolds LiteralClassOf DynamicLinkValid allowlist
        hClassAx hClassEval hClassLink shardCount shardResidual messagesAccFn hBatchSound)
      batchClaim
      (.checkEnv mode S (fun _ => False) Ax (fun _ => False) Linked)) :
    (∃ ws : List (List UInt8),
      ws.length = channels.length ∧
      AggregateStepAccepted allowedDigest outClaimDigest (decodeWitness ws)) ∧
    ((∀ x, S x → x ∈ seeds →
      RunOrViewCollision V hashedBlobs refs ∨
        ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
          tblBytes ∈ hashedBlobs ∧
          _root_.Address.blake3Pure tblBytes = b₀ ∧
          Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
          tRole.check = .ok () ∧
          IxVM.Consistency.AllBound tRole ∧
          (∀ s ∈ seeds, SeedStoredAt tRole hashedBlobs env s) ∧
          Nonempty (Ix.Kernel.Model W env) ∧
          Ix.Kernel.Consistent env) ∧
    (∀ x y, S x → Dep x y → S y) ∧
    (∀ l, Linked l → Nonempty (EvalAbiAllowlistEntry DynamicLinkValid EvalHolds b₀ l))) :=
  ⟨loweredSystem_compressionCert_aggregateStep_goldilocks cert hAssert hsio hkio bridge
      hchkQual hnd hwrap decodeWitness href signed rooted outside arguments decoded
      callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout
      traces hsat hrowsBound hbudget hromCap hromWidths hmemWidth hshaped hctxEmpty,
    acceptedAggrTree_linked_evalAbi_sound W hLinkedMode hAx hAllow t⟩

end EndToEndCompressionAndMultiStarkBridge

/-! ## Section 6: Kernel-Checked Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

section AxiomFences

-- Section 1 & 2: Address Order, Canonical Trees, Set Ops, Allowed Blob, Range & Shape 17/18 Isolation
/-- info: 'AggregateSpec.aggrAddressOrder_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.aggrAddressOrder_spec

/-- info: 'AggregateSpec.aggrCheckCanonicalTree_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.aggrCheckCanonicalTree_sound

/-- info: 'AggregateSpec.aggrAssertUnion_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.aggrAssertUnion_sound

/-- info: 'AggregateSpec.joinRel_of_aggrPair_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.joinRel_of_aggrPair_checks

/-- info: 'AggregateSpec.aggrAssertStructuralDifference_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.aggrAssertStructuralDifference_sound

/-- info: 'AggregateSpec.aggrExtractRemovedLeaf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.aggrExtractRemovedLeaf_sound

/-- info: 'AggregateSpec.parseAllowedBlob_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.parseAllowedBlob_sound

/-- info: 'AggregateSpec.verifyChildBatch_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.verifyChildBatch_sound

/-- info: 'AggregateSpec.verifyChildDigest_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.verifyChildDigest_sound

/-- info: 'AggregateSpec.aggrVerifyRange_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.aggrVerifyRange_sound

/-- info: 'AggregateSpec.aggrAssertSecurityEnvelope_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.aggrAssertSecurityEnvelope_iff

/-- info: 'AggregateSpec.aggrParseEvalDischargeOut_isolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.aggrParseEvalDischargeOut_isolation

/-- info: 'AggregateSpec.verifyShapeDischargeEval_mode_isolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.verifyShapeDischargeEval_mode_isolation

/-- info: 'AggregateSpec.verifyAggregateStep_shape18_never_standard_validator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.verifyAggregateStep_shape18_never_standard_validator

-- Section 3: Pure-Lean Circuit → `AcceptedAggrTree` & `AggrDerivation19`
/-- info: 'AggregateSpec.verifyAggregateStep_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.verifyAggregateStep_sound

/-- info: 'AggregateSpec.verifyAggregateRoot_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.verifyAggregateRoot_sound

/-- info: 'AggregateSpec.PureAcceptedAggrTree.toDerivation19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.PureAcceptedAggrTree.toDerivation19

/-- info: 'AggregateSpec.PureAcceptedAggrTree.unlinked_zero_dynamicLinkDischarges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.PureAcceptedAggrTree.unlinked_zero_dynamicLinkDischarges

/-- info: 'AggregateSpec.buildPureAcceptedAggrTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.buildPureAcceptedAggrTree

/-- info: 'AggregateSpec.buildPureAcceptedAggrTree_childWitnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.buildPureAcceptedAggrTree_childWitnesses

/-- info: 'AggregateSpec.verifyAggregateRoot_to_pureAcceptedAggrTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.verifyAggregateRoot_to_pureAcceptedAggrTree

-- Section 4: Concrete `AggrSemantics` from `Ix.Cert.Aggr.CompiledLeaf` → `Ix.Kernel.Model W`
/-- info: 'AggregateSpec.compiledShardedAggrSemantics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.compiledShardedAggrSemantics

/-- info: 'AggregateSpec.acceptedAggrTree_compiledLeaf_yields_kernel_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.acceptedAggrTree_compiledLeaf_yields_kernel_model

/-- info: 'AggregateSpec.acceptedAggrTree_compiledLeaf_vkPinned_yields_kernel_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.acceptedAggrTree_compiledLeaf_vkPinned_yields_kernel_model

-- Section 4a: Restored Hand-Written `IxVM` Headline (`ConditionalShards` + `circuitShardedComposed` + `MultiStarkBridge`)
/-- info: 'AggregateSpec.acceptedCircuitRun_of_loweredSystem_unsegmented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.acceptedCircuitRun_of_loweredSystem_unsegmented

/-- info: 'AggregateSpec.acceptedCircuitRun_of_loweredSystem_segmented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.acceptedCircuitRun_of_loweredSystem_segmented

/-- info: 'AggregateSpec.ixvmShardedAggrSemantics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.ixvmShardedAggrSemantics

/-- info: 'AggregateSpec.acceptedAggrTree_sharded_yields_kernel_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.acceptedAggrTree_sharded_yields_kernel_model

/-- info: 'AggregateSpec.acceptedAggrTree_singleRun_yields_kernel_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.acceptedAggrTree_singleRun_yields_kernel_model

-- Section 5: End-to-End Composition with `CompressionCert` + `Aiur.MultiStarkBridge`
/-- info: 'AggregateSpec.compressionCert_aggregateStep_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.compressionCert_aggregateStep_accepted

/-- info: 'AggregateSpec.compressionCert_aggregateStep_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.compressionCert_aggregateStep_goldilocks

/-- info: 'AggregateSpec.compressionCert_aggregateStep_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.compressionCert_aggregateStep_bn254

/-- info: 'AggregateSpec.compressionCert_aggregateStep_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.compressionCert_aggregateStep_bls12381

/-- info: 'AggregateSpec.compressionCert_aggregateStep_source_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.compressionCert_aggregateStep_source_accepted

/-- info: 'AggregateSpec.loweredSystem_compressionCert_aggregateStep_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.loweredSystem_compressionCert_aggregateStep_goldilocks

/-- info: 'AggregateSpec.loweredSystem_compressionCert_aggregate_to_kernel_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.loweredSystem_compressionCert_aggregate_to_kernel_model

/-- info: 'AggregateSpec.loweredSystem_compressionCert_aggregate_to_kernel_model_handwritten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.loweredSystem_compressionCert_aggregate_to_kernel_model_handwritten

-- Section 4b & 5b: `EvalAbi → hLinkSound` Bridge & Dynamically Linked Roots
/-- info: 'AggregateSpec.evalAbiAccepted_of_loweredSystem_unsegmented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.evalAbiAccepted_of_loweredSystem_unsegmented

/-- info: 'AggregateSpec.EvalAbiLinkedRecords.aligns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.EvalAbiLinkedRecords.aligns

/-- info: 'AggregateSpec.evalAbi_discharges_hLinkSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.evalAbi_discharges_hLinkSound

/-- info: 'AggregateSpec.evalAbi_discharges_hLinkSound_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.evalAbi_discharges_hLinkSound_concrete

/-- info: 'AggregateSpec.compiledLeafShardedAggrSemantics_withEvalAbi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.compiledLeafShardedAggrSemantics_withEvalAbi

/-- info: 'AggregateSpec.acceptedAggrTree_linked_evalAbi_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.acceptedAggrTree_linked_evalAbi_sound

/-- info: 'AggregateSpec.loweredSystem_compressionCert_linked_aggregate_to_kernel_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AggregateSpec.loweredSystem_compressionCert_linked_aggregate_to_kernel_model

end AxiomFences

end AggregateSpec
