/-
  `Ix.Zkml.LayerMerkle`: `B2M16`-Topology Layer-Boundary Merkle Tree & Domain-Separation Registry.

  Commits an ordered sequence of `L + 1` deterministic layer boundary digests
  `[h_0, h_1, ..., h_L]` (where each `h_i = Ix.Address.B2M16.root a_i` hashes the raw
  layer-`i` activation tensor) into a single 64-byte `layerMerkleRoot` using the exact
  `B2M16` `leftSplit` binary tree topology (`leftSplit n = 2 ^ floor(log2(n - 1))`).

  Design & security invariants:
  - Dedicated 16-byte RFC 7693 `BLAKE2b-512` `personal` tags (`ix/zkml/*/v1`), proven
    pairwise disjoint from each other and from all 56 `Cryptix.CertiBlake2b` tags
    (62 distinct 16-byte parameter blocks total).
  - Leaf salt binds `(leafIdx : u64_le || totalLeaves : u32_le || isRoot : u32_le)` and
    internal node salt binds `(leftCount : u64_le || rightCount : u32_le || isRoot : u32_le)`,
    eliminating length-extension, leaf-duplication, and cross-depth replay attacks.
  - Zero prover freedom in inclusion verification: the path geometry and subtree counts
    are uniquely derived from `(totalLeaves, leafIdx)`; an opening carries only the
    ordered sibling `Digest64` list (at most `⌈log2(L + 1)⌉` digests).
  - Strictly `[propext, Classical.choice, Quot.sound]`; zero `sorry`, `native_decide`,
    `bv_decide`, or Mathlib dependencies.
-/

module

public import Ix.Version
public import Ix.TagRegistry
public import Ix.Crypto.Blake2b512
public import Ix.Address.B2M16

set_option autoImplicit false

@[expose] public section

namespace Ix.Zkml

open Ix.Crypto.Blake2b512

/-! ## Dedicated `Ix.Zkml` RFC 7693 `BLAKE2b-512` Domain-Separation Tags -/

/-- Six dedicated 16-byte `/v1` RFC 7693 `BLAKE2b-512` `personal` tags for `Ix.Zkml`:
- Strict per-tier receipt signing/MAC separation (`fullZkReceipt`, `bisectReceipt`, `slpReceipt`);
- `B2M16`-topology layer boundary Merkle tree (`layerMerkleLeaf`, `layerMerkleNode`);
- `Ix-SLP` commit-before-challenge Fiat-Shamir sampler (`slpChallenge`). -/
inductive ZkmlDomainTag where
  | fullZkReceipt    -- "ix/zkml/fzk/v1\0\0"
  | bisectReceipt    -- "ix/zkml/bis/v1\0\0"
  | slpReceipt       -- "ix/zkml/slp/v1\0\0"
  | layerMerkleLeaf  -- "ix/zkml/mlf/v1\0\0"
  | layerMerkleNode  -- "ix/zkml/mnd/v1\0\0"
  | slpChallenge     -- "ix/zkml/chs/v1\0\0"
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace ZkmlDomainTag

/-- All 6 `Ix.Zkml` domain tags in canonical order. -/
def all : List ZkmlDomainTag :=
  [.fullZkReceipt, .bisectReceipt, .slpReceipt, .layerMerkleLeaf, .layerMerkleNode, .slpChallenge]

/-- Exact 16-byte ASCII `/v1` `personal` parameter block as a `List UInt8`. -/
def personalList : ZkmlDomainTag → List UInt8
  | .fullZkReceipt =>
    -- "ix/zkml/fzk/v1\0\0"
    [0x69, 0x78, 0x2F, 0x7A, 0x6B, 0x6D, 0x6C, 0x2F, 0x66, 0x7A, 0x6B, 0x2F, 0x76, 0x31, 0x00, 0x00]
  | .bisectReceipt =>
    -- "ix/zkml/bis/v1\0\0"
    [0x69, 0x78, 0x2F, 0x7A, 0x6B, 0x6D, 0x6C, 0x2F, 0x62, 0x69, 0x73, 0x2F, 0x76, 0x31, 0x00, 0x00]
  | .slpReceipt =>
    -- "ix/zkml/slp/v1\0\0"
    [0x69, 0x78, 0x2F, 0x7A, 0x6B, 0x6D, 0x6C, 0x2F, 0x73, 0x6C, 0x70, 0x2F, 0x76, 0x31, 0x00, 0x00]
  | .layerMerkleLeaf =>
    -- "ix/zkml/mlf/v1\0\0"
    [0x69, 0x78, 0x2F, 0x7A, 0x6B, 0x6D, 0x6C, 0x2F, 0x6D, 0x6C, 0x66, 0x2F, 0x76, 0x31, 0x00, 0x00]
  | .layerMerkleNode =>
    -- "ix/zkml/mnd/v1\0\0"
    [0x69, 0x78, 0x2F, 0x7A, 0x6B, 0x6D, 0x6C, 0x2F, 0x6D, 0x6E, 0x64, 0x2F, 0x76, 0x31, 0x00, 0x00]
  | .slpChallenge =>
    -- "ix/zkml/chs/v1\0\0"
    [0x69, 0x78, 0x2F, 0x7A, 0x6B, 0x6D, 0x6C, 0x2F, 0x63, 0x68, 0x73, 0x2F, 0x76, 0x31, 0x00, 0x00]

/-- Exact 16-byte `personal` parameter block as a `ByteArray`. -/
def personal (t : ZkmlDomainTag) : ByteArray :=
  ByteArray.mk t.personalList.toArray

/-- Initial `BLAKE2b-512` state for this tag (unkeyed, zero salt). -/
def initState (t : ZkmlDomainTag) : Digest64 :=
  Ix.Crypto.Blake2b512.initState 64 0 ByteArray.empty t.personal

/-- Kernel-checked: every `Ix.Zkml` `personal` tag is exactly 16 bytes. -/
theorem all_zkml_personal_exact_16_bytes :
    ZkmlDomainTag.all.all (fun t => t.personalList.length == 16) = true := by
  decide

/-- Kernel-checked: every `Ix.Zkml` `personal` tag binds `/v1` major schema only. -/
theorem all_zkml_tags_bind_v1_major_only :
    ZkmlDomainTag.all.all (fun t => endsWithV1 t.personalList) = true := by
  decide

/-- Kernel-checked: all 6 `Ix.Zkml` tags + 31 `Ix` tags + 15 `CertiFRI v7` tags + 10 `CertiWHIR`
tags (`62` total) are pairwise distinct 16-byte RFC 7693 `personal` blocks. -/
theorem all_62_personal_pairwise_disjoint :
    let allTags :=
      ZkmlDomainTag.all.map ZkmlDomainTag.personalList ++
      DomainTag.all.map DomainTag.personalList ++
      certifriV7PersonalLists ++
      certiwhirPersonalLists
    allTags.length = 62 ∧ allTags.length == allTags.eraseDups.length := by
  decide

/-- Kernel-checked: distinct `ZkmlDomainTag`s produce distinct `BLAKE2b-512` initial states. -/
theorem initState_injective :
    ∀ a b : ZkmlDomainTag, a.initState = b.initState → a = b := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

end ZkmlDomainTag

/-! ## `log2Ceil` and `B2M16.leftSplit` Structural Arithmetic -/

/-- Exact integer ceiling base-2 logarithm: `log2Ceil 0 = 0`, `log2Ceil 1 = 0`,
and `log2Ceil n = 1 + log2Ceil ((n + 1) / 2)` for `n ≥ 2`.
Matches the exact worst-case round count `⌈log2 L⌉` of `Ix-Bisect`. -/
def log2Ceil (n : Nat) : Nat :=
  if _h : n ≤ 1 then 0
  else 1 + log2Ceil ((n + 1) / 2)
termination_by n
decreasing_by omega

theorem log2Ceil_zero : log2Ceil 0 = 0 := by unfold log2Ceil; rfl
theorem log2Ceil_one : log2Ceil 1 = 0 := by unfold log2Ceil; rfl

theorem log2Ceil_of_gt_one {n : Nat} (h : 1 < n) :
    log2Ceil n = 1 + log2Ceil ((n + 1) / 2) := by
  rw [log2Ceil]
  have hn : ¬ (n ≤ 1) := by omega
  simp [hn]

theorem log2Ceil_mono {a b : Nat} (hab : a ≤ b) : log2Ceil a ≤ log2Ceil b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a ≤ 1
    · rw [log2Ceil]; simp [ha]
    · have hb : 1 < b := by omega
      rw [log2Ceil_of_gt_one (by omega), log2Ceil_of_gt_one hb]
      have hsub := ih ((a + 1) / 2) (by omega) (b := (b + 1) / 2) (by omega)
      omega

theorem log2Ceil_pow2 (k : Nat) : log2Ceil (2 ^ k) = k := by
  induction k with
  | zero => exact log2Ceil_one
  | succ k ih =>
    have hpow : 1 < 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    rw [log2Ceil_of_gt_one hpow]
    have hdiv : (2 ^ (k + 1) + 1) / 2 = 2 ^ k := by
      rw [Nat.pow_succ]; omega
    rw [hdiv, ih]
    omega

theorem log2Ceil_le_iff_le_pow2 (n k : Nat) :
    log2Ceil n ≤ k ↔ n ≤ 2 ^ k := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero]
    constructor
    · intro h
      by_cases h1 : n ≤ 1
      · exact h1
      · rw [log2Ceil_of_gt_one (by omega)] at h
        omega
    · intro h
      rw [log2Ceil]; simp [h]
  | succ k ih =>
    constructor
    · intro h
      by_cases h1 : n ≤ 1
      · have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega
      · rw [log2Ceil_of_gt_one (by omega)] at h
        have h' : (n + 1) / 2 ≤ 2 ^ k := (ih ((n + 1) / 2)).mp (by omega)
        rw [Nat.pow_succ]
        omega
    · intro h
      by_cases h1 : n ≤ 1
      · rw [log2Ceil]; simp [h1]
      · rw [log2Ceil_of_gt_one (by omega)]
        have h' : (n + 1) / 2 ≤ 2 ^ k := by
          rw [Nat.pow_succ] at h
          omega
        have := (ih ((n + 1) / 2)).mpr h'
        omega

/-- Concrete `Ix-Bisect` round counts for `L = 1, 2, 4, 32, 64, 80` layers. -/
theorem log2Ceil_examples :
    log2Ceil 1 = 0 ∧
    log2Ceil 2 = 1 ∧
    log2Ceil 4 = 2 ∧
    log2Ceil 32 = 5 ∧
    log2Ceil 64 = 6 ∧
    log2Ceil 80 = 7 := by
  have h80 : log2Ceil 80 = 7 := by
    rw [log2Ceil_of_gt_one (by omega)]
    rw [log2Ceil_of_gt_one (by omega)]
    rw [log2Ceil_of_gt_one (by omega)]
    rw [log2Ceil_of_gt_one (by omega)]
    rw [log2Ceil_of_gt_one (by omega)]
    rw [log2Ceil_of_gt_one (by omega)]
    rw [log2Ceil_of_gt_one (by omega)]
    rw [log2Ceil_one]
  exact ⟨log2Ceil_one, log2Ceil_pow2 1, log2Ceil_pow2 2,
    log2Ceil_pow2 5, log2Ceil_pow2 6, h80⟩

private theorem largestPow2LtAux_bounds (fuel p n : Nat) (hpos : 0 < p) (hlt : p < n) :
    0 < Ix.Address.B2M16.largestPow2LtAux fuel p n ∧
    Ix.Address.B2M16.largestPow2LtAux fuel p n < n := by
  induction fuel generalizing p with
  | zero =>
    unfold Ix.Address.B2M16.largestPow2LtAux
    exact ⟨hpos, hlt⟩
  | succ f ih =>
    unfold Ix.Address.B2M16.largestPow2LtAux
    split
    · next h2 => exact ih (p * 2) (by omega) h2
    · exact ⟨hpos, hlt⟩

/-- For every `n ≥ 2`, `B2M16.leftSplit n` strictly partitions `n` into two non-empty halves. -/
theorem leftSplit_strict_bounds {n : Nat} (hn : 2 ≤ n) :
    0 < Ix.Address.B2M16.leftSplit n ∧ Ix.Address.B2M16.leftSplit n < n := by
  unfold Ix.Address.B2M16.leftSplit
  have hnot : ¬ (n ≤ 1) := by omega
  simp only [hnot, ↓reduceIte]
  exact largestPow2LtAux_bounds 64 1 n (by omega) (by omega)

private theorem largestPow2LtAux_halves (fuel k n : Nat)
    (hlt : 2 ^ k < n) (hle : n ≤ 2 ^ (k + fuel + 1)) :
    let s := Ix.Address.B2M16.largestPow2LtAux fuel (2 ^ k) n
    (∃ m, s = 2 ^ m ∧ 2 ^ m < n ∧ n ≤ 2 ^ (m + 1)) := by
  induction fuel generalizing k with
  | zero =>
    unfold Ix.Address.B2M16.largestPow2LtAux
    exact ⟨k, rfl, hlt, by simpa using hle⟩
  | succ f ih =>
    unfold Ix.Address.B2M16.largestPow2LtAux
    have hmul : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [Nat.pow_succ]
    split
    · next h2 =>
      rw [hmul] at h2 ⊢
      have hle' : n ≤ 2 ^ ((k + 1) + f + 1) := by
        have heq : (k + 1) + f + 1 = k + (f + 1) + 1 := by omega
        rwa [heq]
      exact ih (k + 1) h2 hle'
    · next hnot =>
      rw [hmul] at hnot
      exact ⟨k, rfl, hlt, by omega⟩

/-- For every `2 ≤ n ≤ 2^65`, `B2M16.leftSplit n` is the exact power of 2 satisfying
`s < n ≤ 2 * s`, so both `s` and `n - s` have `log2Ceil` strictly less than `log2Ceil n`. -/
theorem leftSplit_subtrees_log2Ceil {n : Nat} (hge : 2 ≤ n) (hle : n ≤ 2 ^ 65) :
    let s := Ix.Address.B2M16.leftSplit n
    log2Ceil s + 1 ≤ log2Ceil n ∧ log2Ceil (n - s) + 1 ≤ log2Ceil n := by
  unfold Ix.Address.B2M16.leftSplit
  have hnot : ¬ (n ≤ 1) := by omega
  simp only [hnot, ↓reduceIte]
  have hpow := largestPow2LtAux_halves 64 0 n (by omega) (by simpa using hle)
  rcases hpow with ⟨m, hs, hmlt, hmle⟩
  change log2Ceil (Ix.Address.B2M16.largestPow2LtAux 64 1 n) + 1 ≤ log2Ceil n ∧
         log2Ceil (n - Ix.Address.B2M16.largestPow2LtAux 64 1 n) + 1 ≤ log2Ceil n
  rw [hs]
  have hlog_n_ge : m + 1 ≤ log2Ceil n := by
    cases Nat.lt_or_ge (log2Ceil n) (m + 1) with
    | inr hok => exact hok
    | inl hlt =>
      have hle_m : log2Ceil n ≤ m := by omega
      have := (log2Ceil_le_iff_le_pow2 n m).mp hle_m
      omega
  have hlog_s : log2Ceil (2 ^ m) = m := log2Ceil_pow2 m
  have hlog_r : log2Ceil (n - 2 ^ m) ≤ m := by
    apply (log2Ceil_le_iff_le_pow2 (n - 2 ^ m) m).mpr
    rw [Nat.pow_succ] at hmle
    omega
  omega

/-! ## `B2M16`-Topology `layerMerkleRoot` Tree Builder & Inclusion Verifier -/

/-- Hash a raw layer activation tensor into its 64-byte `B2M16` boundary digest. -/
def layerDigestOfTensor (activationBytes : ByteArray) : Digest64 :=
  Ix.Address.B2M16.root activationBytes

/-- 16-byte leaf salt: `leafIdx_u64_le || totalLeaves_u32_le || isRoot_u32_le`. -/
def layerLeafSalt (leafIdx totalLeaves : Nat) (isRoot : Bool) : ByteArray :=
  let b := pushWord64 (ByteArray.emptyWithCapacity 16) leafIdx.toUInt64
  let b := pushWord32 b totalLeaves.toUInt32
  pushWord32 b (if isRoot then 1 else 0)

/-- 16-byte node salt: `leftCount_u64_le || rightCount_u32_le || isRoot_u32_le`. -/
def layerNodeSalt (leftCount rightCount : Nat) (isRoot : Bool) : ByteArray :=
  let b := pushWord64 (ByteArray.emptyWithCapacity 16) leftCount.toUInt64
  let b := pushWord32 b rightCount.toUInt32
  pushWord32 b (if isRoot then 1 else 0)

theorem layerLeafSalt_size (leafIdx totalLeaves : Nat) (isRoot : Bool) :
    (layerLeafSalt leafIdx totalLeaves isRoot).size = 16 := by
  simp [layerLeafSalt, pushWord64, pushWord32, ByteArray.size_push,
    ByteArray.emptyWithCapacity, ByteArray.empty]

theorem layerNodeSalt_size (leftCount rightCount : Nat) (isRoot : Bool) :
    (layerNodeSalt leftCount rightCount isRoot).size = 16 := by
  simp [layerNodeSalt, pushWord64, pushWord32, ByteArray.size_push,
    ByteArray.emptyWithCapacity, ByteArray.empty]

/-- Domain-separated leaf hash for boundary `leafIdx` of `totalLeaves`. -/
def hashLayerLeaf (digest : Digest64) (leafIdx totalLeaves : Nat) (isRoot : Bool) : Digest64 :=
  hashWithSaltPersonal
    (layerLeafSalt leafIdx totalLeaves isRoot)
    ZkmlDomainTag.layerMerkleLeaf.personal
    digest.toBytes

/-- Domain-separated internal node compression binding subtree counts `(leftCount, rightCount)`. -/
def hashLayerNode (left right : Digest64) (leftCount rightCount : Nat) (isRoot : Bool) : Digest64 :=
  hashPair64WithSaltPersonal
    (layerNodeSalt leftCount rightCount isRoot)
    ZkmlDomainTag.layerMerkleNode.personal
    left right

/-- Canonical `B2M16`-topology subtree root over `hs[start .. start + count)`. -/
def computeSubtreeRoot (hs : Array Digest64) (start count totalLeaves : Nat) (isRoot : Bool) :
    Digest64 :=
  if _h : count ≤ 1 then
    let leaf := hs.getD start Digest64.zero
    hashLayerLeaf leaf start totalLeaves isRoot
  else
    let split := Ix.Address.B2M16.leftSplit count
    let leftCv := computeSubtreeRoot hs start split totalLeaves false
    let rightCv := computeSubtreeRoot hs (start + split) (count - split) totalLeaves false
    hashLayerNode leftCv rightCv split (count - split) isRoot
termination_by count
decreasing_by
  · exact (@leftSplit_strict_bounds count (by omega)).2
  · have := (@leftSplit_strict_bounds count (by omega)).1; omega

/-- Compute the 64-byte `layerMerkleRoot` committing boundary digests `[h_0, ..., h_L]`.
Returns `Digest64.zero` on an empty array (note valid receipts enforce `numLayers ≥ 1`,
so every valid receipt commits `L + 1 ≥ 2` boundaries). -/
def layerMerkleRoot (boundaries : Array Digest64) : Digest64 :=
  if boundaries.size == 0 then
    Digest64.zero
  else
    computeSubtreeRoot boundaries 0 boundaries.size boundaries.size true

/-- Compact Merkle inclusion opening for a single layer boundary `h_i`.
`siblings` are ordered top-down (root split first, leaf sibling last); tree geometry
is uniquely determined by `(totalLeaves, leafIdx)` with zero prover advice. -/
structure LayerOpening where
  leafIdx : Nat
  totalLeaves : Nat
  siblings : List Digest64
  deriving BEq, DecidableEq, Repr

/-- Top-down sibling path generator mirroring `computeSubtreeRoot`. -/
def openSubtreePath (hs : Array Digest64) (start count leafIdx totalLeaves : Nat) :
    List Digest64 :=
  if _h : count ≤ 1 then
    []
  else
    let split := Ix.Address.B2M16.leftSplit count
    if leafIdx < start + split then
      let rightCv := computeSubtreeRoot hs (start + split) (count - split) totalLeaves false
      rightCv :: openSubtreePath hs start split leafIdx totalLeaves
    else
      let leftCv := computeSubtreeRoot hs start split totalLeaves false
      leftCv :: openSubtreePath hs (start + split) (count - split) leafIdx totalLeaves
termination_by count
decreasing_by
  · exact (@leftSplit_strict_bounds count (by omega)).2
  · have := (@leftSplit_strict_bounds count (by omega)).1; omega

/-- Generate the canonical Merkle inclusion opening for boundary `leafIdx < boundaries.size`. -/
def openLayer (boundaries : Array Digest64) (leafIdx : Nat) : Option LayerOpening :=
  if leafIdx < boundaries.size then
    some {
      leafIdx := leafIdx
      totalLeaves := boundaries.size
      siblings := openSubtreePath boundaries 0 boundaries.size leafIdx boundaries.size
    }
  else
    none

/-- Recompute the candidate subtree root from `(leafIdx, leafDigest, siblings)` fail-closed. -/
def verifySubtreePath (start count leafIdx totalLeaves : Nat) (isRoot : Bool)
    (leafDigest : Digest64) (siblings : List Digest64) : Option Digest64 :=
  if _h : count ≤ 1 then
    if siblings.isEmpty && leafIdx == start then
      some (hashLayerLeaf leafDigest leafIdx totalLeaves isRoot)
    else
      none
  else
    match siblings with
    | [] => none
    | sib :: rest =>
      let split := Ix.Address.B2M16.leftSplit count
      if leafIdx < start + split then
        (verifySubtreePath start split leafIdx totalLeaves false leafDigest rest).map fun leftCv =>
          hashLayerNode leftCv sib split (count - split) isRoot
      else
        (verifySubtreePath (start + split) (count - split) leafIdx totalLeaves false leafDigest rest).map fun rightCv =>
          hashLayerNode sib rightCv split (count - split) isRoot
termination_by count
decreasing_by
  · exact (@leftSplit_strict_bounds count (by omega)).2
  · have := (@leftSplit_strict_bounds count (by omega)).1; omega

/-- Structured fail-closed error for layer boundary Merkle openings. -/
inductive LayerMerkleError where
  | emptyTree
  | leafIndexOutOfBounds (leafIdx totalLeaves : Nat)
  | totalLeavesMismatch (expected actual : Nat)
  | malformedPath
  | rootMismatch (expected actual : Digest64)
  deriving BEq, DecidableEq, Repr

/-- Verify a `LayerOpening` for `(leafIdx, leafDigest)` against `expectedRoot` and
expected boundary count `expectedTotalLeaves = numLayers + 1`. -/
def verifyLayerOpening (expectedRoot : Digest64) (expectedTotalLeaves : Nat)
    (leafDigest : Digest64) (opening : LayerOpening) : Except LayerMerkleError Unit :=
  if expectedTotalLeaves == 0 then
    .error .emptyTree
  else if opening.totalLeaves != expectedTotalLeaves then
    .error (.totalLeavesMismatch expectedTotalLeaves opening.totalLeaves)
  else if opening.leafIdx ≥ expectedTotalLeaves then
    .error (.leafIndexOutOfBounds opening.leafIdx expectedTotalLeaves)
  else
    match verifySubtreePath 0 expectedTotalLeaves opening.leafIdx expectedTotalLeaves true
        leafDigest opening.siblings with
    | none => .error .malformedPath
    | some computed =>
      if computed = expectedRoot then .ok ()
      else .error (.rootMismatch expectedRoot computed)

/-! ## Completeness & Depth Soundness Theorems -/

private theorem verifySubtreePath_openSubtreePath
    (hs : Array Digest64) (start count leafIdx totalLeaves : Nat) (isRoot : Bool)
    (hpos : 0 < count) (hlo : start ≤ leafIdx) (hhi : leafIdx < start + count) :
    verifySubtreePath start count leafIdx totalLeaves isRoot
      (hs.getD leafIdx Digest64.zero)
      (openSubtreePath hs start count leafIdx totalLeaves) =
    some (computeSubtreeRoot hs start count totalLeaves isRoot) := by
  induction count using Nat.strongRecOn generalizing start isRoot with
  | ind count ih =>
    by_cases h1 : count ≤ 1
    · have hEq : leafIdx = start := by omega
      rw [openSubtreePath.eq_def, verifySubtreePath.eq_def, computeSubtreeRoot.eq_def]
      simp [h1, hEq]
    · have hge2 : 2 ≤ count := by omega
      have hsb := leftSplit_strict_bounds hge2
      rw [openSubtreePath.eq_def, computeSubtreeRoot.eq_def]
      simp only [h1, ↓reduceDIte]
      split
      · next hleft =>
        rw [verifySubtreePath.eq_def]
        simp only [h1, ↓reduceDIte, hleft, ↓reduceIte]
        have hrec := ih (Ix.Address.B2M16.leftSplit count) hsb.2 start false hsb.1 hlo hleft
        rw [hrec]
        rfl
      · next hright =>
        rw [verifySubtreePath.eq_def]
        simp only [h1, ↓reduceDIte, hright, ↓reduceIte]
        have hrec := ih (count - Ix.Address.B2M16.leftSplit count) (by omega)
          (start + Ix.Address.B2M16.leftSplit count) false (by omega) (by omega) (by omega)
        rw [hrec]
        rfl

/-- Completeness of `openLayer` / `verifyLayerOpening`: for every non-empty boundary
array `boundaries` and every index `i < boundaries.size`, `openLayer boundaries i`
produces an opening accepted by `verifyLayerOpening` against `layerMerkleRoot boundaries`. -/
theorem layerMerkle_open_verify_sound
    (boundaries : Array Digest64) (i : Nat) (hi : i < boundaries.size) :
    ∃ opening,
      openLayer boundaries i = some opening ∧
      verifyLayerOpening (layerMerkleRoot boundaries) boundaries.size
        (boundaries[i]'hi) opening = .ok () := by
  refine ⟨{
    leafIdx := i
    totalLeaves := boundaries.size
    siblings := openSubtreePath boundaries 0 boundaries.size i boundaries.size
  }, ?_, ?_⟩
  · unfold openLayer; simp [hi]
  · unfold verifyLayerOpening layerMerkleRoot
    have hne : boundaries.size ≠ 0 := by omega
    have hnotge : ¬ (i ≥ boundaries.size) := by omega
    have hgetD : boundaries.getD i Digest64.zero = boundaries[i]'hi := by
      simp [Array.getD, hi]
    simp only [beq_iff_eq, hne, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, hnotge]
    have hv := verifySubtreePath_openSubtreePath boundaries 0 boundaries.size i boundaries.size
      true (by omega) (Nat.zero_le i) (by omega)
    rw [hgetD] at hv
    rw [hv]
    simp

private theorem openSubtreePath_length_le_log2Ceil
    (hs : Array Digest64) (start count leafIdx totalLeaves : Nat)
    (hle : count ≤ 2 ^ 65) :
    (openSubtreePath hs start count leafIdx totalLeaves).length ≤ log2Ceil count := by
  induction count using Nat.strongRecOn generalizing start with
  | ind count ih =>
    by_cases h1 : count ≤ 1
    · rw [openSubtreePath.eq_def]; simp [h1]
    · have hge2 : 2 ≤ count := by omega
      have hsb := leftSplit_strict_bounds hge2
      have hlog := leftSplit_subtrees_log2Ceil hge2 hle
      rw [openSubtreePath.eq_def]
      simp only [h1, ↓reduceDIte]
      split
      · simp only [List.length_cons]
        have hrec := ih (Ix.Address.B2M16.leftSplit count) hsb.2 start (by omega)
        omega
      · simp only [List.length_cons]
        have hrec := ih (count - Ix.Address.B2M16.leftSplit count) (by omega)
          (start + Ix.Address.B2M16.leftSplit count) (by omega)
        omega

/-- Every Merkle opening produced by `openLayer` for `N ≤ 2^65` boundaries has at most
`⌈log2 N⌉` sibling digests (at most `6` siblings for `L = 32` layers, `7` for `L = 80`). -/
theorem layerMerkle_proof_depth_le_log2Ceil
    (boundaries : Array Digest64) (i : Nat) (opening : LayerOpening)
    (hopen : openLayer boundaries i = some opening)
    (hle : boundaries.size ≤ 2 ^ 65) :
    opening.siblings.length ≤ log2Ceil boundaries.size := by
  unfold openLayer at hopen
  split at hopen
  · simp only [Option.some.injEq] at hopen
    subst hopen
    exact openSubtreePath_length_le_log2Ceil boundaries 0 boundaries.size i boundaries.size hle
  · cases hopen

end Ix.Zkml
