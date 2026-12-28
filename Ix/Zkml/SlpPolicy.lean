/-
  `Ix.Zkml.SlpPolicy`: Formal `Ix-SLP` ("Seal, Then Sample") Audit Policy & Probability Bounds.

  Formalizes commit-before-challenge Fiat-Shamir chunk/layer sampling (`arXiv:2609.27367`)
  over the exact same `IxInferenceReceipt` + `layerMerkleRoot` wire schema used by `Ix-Bisect`:
  1. Provider seals ALL layer boundaries into `layerMerkleRoot` and signs the `IxSlpAudit`
     receipt BEFORE Fiat-Shamir challenge derivation.
  2. `deriveSlpSampleIndices` derives `k` layer indices strictly from the sealed unsigned
     receipt body (`encodeUnsigned receipt || auditorSeed`) under dedicated domain tag
     `ZkmlDomainTag.slpChallenge` (`"ix/zkml/chs/v1\0\0"`).
  3. Proves the exact discrete probability bound `slp_detection_bound` (Mathlib-free `Nat`
     combinatorics over `M^k` independent draws AND without-replacement `k`-subsets):
       - For `c` corrupted chunks out of `M` and `k` independent draws, the exact number of
         undetected draw tuples is `(M - c)^k` out of `M^k`, so miss probability `≤ ((M - c)/M)^k`
         (and detection probability `≥ 1 - ((M - c)/M)^k`).
       - Distinct sampling without replacement satisfies the exact same upper bound
         `∏_{i=0}^{k-1} (M - c - i) / (M - i) ≤ ((M - c) / M)^k`!
  4. Explicitly enforces claim hygiene: `slp_rejected_in_fullZk_context` proves that
     `IxSlpAudit` receipts are ALWAYS rejected fail-closed in any `FullZk` verifier context.

  Zero `sorry`, zero `native_decide`/`bv_decide`, Mathlib-free Lean 4, standard axioms only.
-/

module

public import Ix.Crypto.Blake2b512
public import Ix.Zkml.LayerMerkle
public import Ix.Zkml.Receipt
public import Ix.Zkml.BisectSpec

set_option autoImplicit false

@[expose] public section

namespace Ix.Zkml

open Ix.Crypto.Blake2b512

/-! ## Mathlib-Free Exact Discrete Rational Probabilities (`Prob`) -/

/-- Exact non-negative rational probability `num / den` (`den > 0`), Mathlib-free. -/
structure Prob where
  num : Nat
  den : Nat
  den_pos : 0 < den

namespace Prob

/-- Exact cross-multiplication order `p ≤ q ↔ p.num * q.den ≤ q.num * p.den`. -/
def le (p q : Prob) : Prop :=
  p.num * q.den ≤ q.num * p.den

/-- Exact cross-multiplication equality `p ≈ q ↔ p.num * q.den = q.num * p.den`. -/
def eqv (p q : Prob) : Prop :=
  p.num * q.den = q.num * p.den

/-- Exact product of two probabilities. -/
def mul (p q : Prob) : Prob :=
  ⟨p.num * q.num, p.den * q.den, Nat.mul_pos p.den_pos q.den_pos⟩

/-- Exact `k`-th power `(p.num / p.den)^k`. -/
def pow (p : Prob) (k : Nat) : Prob :=
  ⟨p.num ^ k, p.den ^ k, Nat.pow_pos p.den_pos⟩

/-- Complement `1 - p` (for `p.num ≤ p.den`). -/
def oneMinus (p : Prob) : Prob :=
  ⟨p.den - p.num, p.den, p.den_pos⟩

/-- Zero probability `0 / 1`. -/
def zero : Prob := ⟨0, 1, by omega⟩

/-- Certainty `1 / 1`. -/
def one : Prob := ⟨1, 1, by omega⟩

theorem le_refl (p : Prob) : le p p := Nat.le_refl _

theorem le_of_eqv {p q : Prob} (h : eqv p q) : le p q := Nat.le_of_eq h

theorem mul_le_mul {p1 q1 p2 q2 : Prob} (h1 : le p1 q1) (h2 : le p2 q2) :
    le (mul p1 p2) (mul q1 q2) := by
  unfold le at h1 h2 ⊢
  unfold mul
  dsimp only
  have hmul := Nat.mul_le_mul h1 h2
  have hlhs : p1.num * p2.num * (q1.den * q2.den) = (p1.num * q1.den) * (p2.num * q2.den) := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  have hrhs : q1.num * q2.num * (p1.den * p2.den) = (q1.num * p1.den) * (q2.num * p2.den) := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [hlhs, hrhs]
  exact hmul

theorem oneMinus_ge_of_le {p q : Prob} (_hp : p.num ≤ p.den) (_hq : q.num ≤ q.den)
    (hle : le p q) : le (oneMinus q) (oneMinus p) := by
  unfold le at hle ⊢
  unfold oneMinus
  dsimp only
  have h1 : (q.den - q.num) * p.den = q.den * p.den - q.num * p.den := Nat.sub_mul _ _ _
  have h2 : (p.den - p.num) * q.den = p.den * q.den - p.num * q.den := Nat.sub_mul _ _ _
  rw [h1, h2, Nat.mul_comm q.den p.den]
  exact Nat.sub_le_sub_left hle (p.den * q.den)

end Prob

/-! ## Exact Discrete Combinatorics of `k` Independent Uniform Draws -/

/-- Exact list of all `M^k` ordered `k`-tuples of chunk indices in `[0, M)`. -/
def allDrawTuples (M : Nat) : Nat → List (List Nat)
  | 0     => [[]]
  | k + 1 => (List.range M).flatMap fun x => (allDrawTuples M k).map (x :: ·)

/-- True iff none of the drawn chunk indices are corrupted. -/
def misses (corrupted : Nat → Bool) (draws : List Nat) : Bool :=
  draws.all (fun i => !corrupted i)

/-- Number of corrupted chunks in `[0, M)`. -/
def countCorrupted (M : Nat) (corrupted : Nat → Bool) : Nat :=
  ((List.range M).filter corrupted).length

/-- Number of honest (uncorrupted) chunks in `[0, M)`. -/
def countHonest (M : Nat) (corrupted : Nat → Bool) : Nat :=
  ((List.range M).filter (fun i => !corrupted i)).length

private theorem filter_length_partition {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hpx : p x <;> simp [List.filter, hpx] <;> omega

theorem countHonest_eq_sub (M : Nat) (corrupted : Nat → Bool) :
    countHonest M corrupted = M - countCorrupted M corrupted := by
  have hpart := filter_length_partition corrupted (List.range M)
  rw [List.length_range] at hpart
  unfold countHonest countCorrupted
  omega

theorem countCorrupted_le (M : Nat) (corrupted : Nat → Bool) :
    countCorrupted M corrupted ≤ M := by
  have hpart := filter_length_partition corrupted (List.range M)
  rw [List.length_range] at hpart
  unfold countCorrupted
  omega

private theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (hf : ∀ x, (f x).length = n) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [List.flatMap_cons, List.length_append, hf x, ih, Nat.succ_mul, Nat.add_comm]

/-- There are exact `M ^ k` ordered `k`-draw tuples over `M` chunks. -/
theorem allDrawTuples_length (M k : Nat) :
    (allDrawTuples M k).length = M ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold allDrawTuples
    rw [length_flatMap_const _ _ (M ^ k) (fun _ => by rw [List.length_map, ih])]
    rw [List.length_range, Nat.pow_succ, Nat.mul_comm]

private theorem filter_flatMap {α β : Type} (p : β → Bool) (xs : List α) (f : α → List β) :
    (xs.flatMap f).filter p = xs.flatMap (fun x => (f x).filter p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons, List.filter_append, ih]

private theorem filter_map_cons_misses (corrupted : Nat → Bool) (x : Nat) (ts : List (List Nat)) :
    ((ts.map (x :: ·)).filter (misses corrupted)).length =
      if !corrupted x then (ts.filter (misses corrupted)).length else 0 := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    cases hcx : corrupted x
    · simp only [List.map_cons, List.filter_cons, misses, List.all_cons, hcx, Bool.not_false,
        Bool.true_and, ↓reduceIte] at ih ⊢
      by_cases hm : t.all (fun i => !corrupted i) = true
      · simp [hm, ih]
      · simp [hm, ih]
    · simp only [List.map_cons, List.filter_cons, misses, List.all_cons, hcx, Bool.not_true,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      exact ih

private theorem sum_if_filter_length {α : Type} (p : α → Bool) (xs : List α) (n : Nat) :
    (xs.map (fun x => if p x then n else 0)).sum = (xs.filter p).length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hpx : p x <;> simp [hpx, ih, Nat.succ_mul, Nat.add_comm]

private theorem length_flatMap_eq_sum {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map (fun x => (f x).length)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [List.flatMap_cons, List.length_append, ih]

/-- **Exact combinatorial miss count**: among all `M^k` independent uniform `k`-draws over
`M` chunks with `c = countCorrupted M corrupted` corrupted chunks, the EXACT number of draw
tuples that miss every corrupted chunk is `(M - c)^k`. -/
theorem slp_miss_count_exact (M k : Nat) (corrupted : Nat → Bool) :
    ((allDrawTuples M k).filter (misses corrupted)).length =
      (M - countCorrupted M corrupted) ^ k := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    unfold allDrawTuples
    rw [filter_flatMap, length_flatMap_eq_sum]
    have hmap :
        ((List.range M).map (fun x => (((allDrawTuples M k).map (x :: ·)).filter (misses corrupted)).length)) =
        ((List.range M).map (fun x => if !corrupted x then (M - countCorrupted M corrupted) ^ k else 0)) := by
      congr 1
      funext x
      rw [filter_map_cons_misses, ih]
    rw [hmap, sum_if_filter_length]
    change countHonest M corrupted * (M - countCorrupted M corrupted) ^ k = _
    rw [countHonest_eq_sub, Nat.pow_succ, Nat.mul_comm]

/-! ## Headline Theorem: `slp_detection_bound` (With & Without Replacement) -/

/-- Exact discrete miss probability of `k` independent uniform draws from `M` chunks
with `c = countCorrupted M corrupted` corrupted chunks. -/
def empiricalMissProb (M k : Nat) (hM : 0 < M) (corrupted : Nat → Bool) : Prob :=
  ⟨((allDrawTuples M k).filter (misses corrupted)).length,
   (allDrawTuples M k).length,
   by rw [allDrawTuples_length]; exact Nat.pow_pos hM⟩

/-- Closed-form theoretical upper bound `((M - c) / M)^k`. -/
def theoreticalMissBound (M c k : Nat) (hM : 0 < M) : Prob :=
  Prob.pow ⟨M - c, M, hM⟩ k

/-- Falling-factorial numerator `∏_{i=0}^{k-1} (a - i)` for sampling without replacement. -/
def fallingFact (a : Nat) : Nat → Nat
  | 0     => 1
  | k + 1 => fallingFact a k * (a - k)

theorem fallingFact_pos {a k : Nat} (hk : k ≤ a) : 0 < fallingFact a k := by
  induction k with
  | zero => unfold fallingFact; omega
  | succ k ih =>
    unfold fallingFact
    exact Nat.mul_pos (ih (by omega)) (by omega)

/-- Exact discrete miss probability for `k ≤ M` DISTINCT draws (sampling without replacement):
`∏_{i=0}^{k-1} (M - c - i) / (M - i)`. -/
def withoutReplacementMissProb (M c k : Nat) (hk : k ≤ M) : Prob :=
  ⟨fallingFact (M - c) k, fallingFact M k, fallingFact_pos hk⟩

private theorem fallingFact_ratio_le_pow (M c k : Nat) (hc : c ≤ M) (hk : k ≤ M) :
    fallingFact (M - c) k * M ^ k ≤ (M - c) ^ k * fallingFact M k := by
  induction k with
  | zero => simp [fallingFact]
  | succ k ih =>
    have hrec := ih (by omega)
    unfold fallingFact
    rw [Nat.pow_succ, Nat.pow_succ]
    -- Key algebraic step: `(M - c - k) * M ≤ (M - c) * (M - k)` since `0 ≤ c * k`!
    have hstep : (M - c - k) * M ≤ (M - c) * (M - k) := by
      by_cases hck : M - c < k
      · have h0 : M - c - k = 0 := by omega
        rw [h0, Nat.zero_mul]; exact Nat.zero_le _
      · have h1 : (M - c - k) * M = (M - c) * M - k * M := Nat.sub_mul (M - c) k M
        have h2 : (M - c) * (M - k) = (M - c) * M - (M - c) * k := Nat.mul_sub_left_distrib (M - c) M k
        have h3 : (M - c) * k ≤ M * k := Nat.mul_le_mul_right k (Nat.sub_le M c)
        rw [h1, h2, Nat.mul_comm k M]
        exact Nat.sub_le_sub_left h3 ((M - c) * M)
    have hmul := Nat.mul_le_mul hrec hstep
    have hlhs :
        fallingFact (M - c) k * (M - c - k) * (M ^ k * M) =
        (fallingFact (M - c) k * M ^ k) * ((M - c - k) * M) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have hrhs :
        (M - c) ^ k * (M - c) * (fallingFact M k * (M - k)) =
        ((M - c) ^ k * fallingFact M k) * ((M - c) * (M - k)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hlhs, hrhs]
    exact hmul

/-- **`slp_detection_bound`**:
For ANY model with `M > 0` chunks/layers, ANY corruption mask `corrupted` with
`c = countCorrupted M corrupted` corrupted chunks, and ANY `k` draws:
1. Under `k` independent uniform draws, the exact miss probability equals `((M - c) / M)^k`
   (so miss probability `≤ ((M - c) / M)^k` and detection probability `≥ 1 - ((M - c) / M)^k`);
2. Under `k ≤ M` distinct draws without replacement, the miss probability is STILL
   `≤ ((M - c) / M)^k` (strictly better when `c ≥ 1` and `k ≥ 2`, reaching `0` at `k = M`)! -/
theorem slp_detection_bound (M k : Nat) (hM : 0 < M) (corrupted : Nat → Bool) :
    let c := countCorrupted M corrupted
    Prob.eqv (empiricalMissProb M k hM corrupted) (theoreticalMissBound M c k hM) ∧
    Prob.le (empiricalMissProb M k hM corrupted) (theoreticalMissBound M c k hM) ∧
    Prob.le (Prob.oneMinus (theoreticalMissBound M c k hM))
            (Prob.oneMinus (empiricalMissProb M k hM corrupted)) ∧
    (∀ hk : k ≤ M,
      Prob.le (withoutReplacementMissProb M c k hk) (theoreticalMissBound M c k hM)) := by
  dsimp only
  let c := countCorrupted M corrupted
  have hc : c ≤ M := countCorrupted_le M corrupted
  have heqv : Prob.eqv (empiricalMissProb M k hM corrupted) (theoreticalMissBound M c k hM) := by
    unfold Prob.eqv empiricalMissProb theoreticalMissBound Prob.pow
    dsimp only
    rw [slp_miss_count_exact, allDrawTuples_length]
  have hle : Prob.le (empiricalMissProb M k hM corrupted) (theoreticalMissBound M c k hM) :=
    Prob.le_of_eqv heqv
  have hdet : Prob.le (Prob.oneMinus (theoreticalMissBound M c k hM))
      (Prob.oneMinus (empiricalMissProb M k hM corrupted)) := by
    apply Prob.oneMinus_ge_of_le
    · unfold empiricalMissProb
      dsimp only
      rw [slp_miss_count_exact, allDrawTuples_length]
      exact Nat.pow_le_pow_left (Nat.sub_le M c) k
    · unfold theoreticalMissBound Prob.pow
      dsimp only
      exact Nat.pow_le_pow_left (Nat.sub_le M c) k
    · exact hle
  refine ⟨heqv, hle, hdet, ?_⟩
  intro hk
  unfold Prob.le withoutReplacementMissProb theoreticalMissBound Prob.pow
  dsimp only
  exact fallingFact_ratio_le_pow M c k hc hk

/-- Increasing the sample count `k` monotonically decreases the miss probability bound. -/
theorem slp_miss_monotone_k (M c k1 k2 : Nat) (hM : 0 < M) (hk : k1 ≤ k2) :
    Prob.le (theoreticalMissBound M c k2 hM) (theoreticalMissBound M c k1 hM) := by
  unfold Prob.le theoreticalMissBound Prob.pow
  dsimp only
  have hdiff : k2 = k1 + (k2 - k1) := by omega
  rw [hdiff, Nat.pow_add, Nat.pow_add]
  have hsub : (M - c) ^ (k2 - k1) ≤ M ^ (k2 - k1) := Nat.pow_le_pow_left (Nat.sub_le M c) _
  have hmul := Nat.mul_le_mul_left ((M - c) ^ k1 * M ^ k1) hsub
  have hlhs :
      (M - c) ^ k1 * (M - c) ^ (k2 - k1) * M ^ k1 =
      (M - c) ^ k1 * M ^ k1 * (M - c) ^ (k2 - k1) := by
    simp only [Nat.mul_assoc, Nat.mul_comm]
  have hrhs :
      (M - c) ^ k1 * (M ^ k1 * M ^ (k2 - k1)) =
      (M - c) ^ k1 * M ^ k1 * M ^ (k2 - k1) := by
    simp only [Nat.mul_assoc]
  rw [hlhs, hrhs]
  exact hmul

/-- Increasing the number of corrupted chunks `c` monotonically decreases the miss probability. -/
theorem slp_miss_monotone_c (M c1 c2 k : Nat) (hM : 0 < M) (hc : c1 ≤ c2) :
    Prob.le (theoreticalMissBound M c2 k hM) (theoreticalMissBound M c1 k hM) := by
  unfold Prob.le theoreticalMissBound Prob.pow
  dsimp only
  exact Nat.mul_le_mul_right (M ^ k) (Nat.pow_le_pow_left (by omega) k)

/-- If every chunk is corrupted (`c = M`) and `k ≥ 1`, miss probability is exact `0`. -/
theorem slp_full_corruption_certain_catch (M k : Nat) (hM : 0 < M) (hk : 1 ≤ k) :
    (theoreticalMissBound M M k hM).num = 0 := by
  unfold theoreticalMissBound Prob.pow
  dsimp only
  rw [Nat.sub_self, Nat.zero_pow (by omega)]

/-- Sampling all `M` distinct chunks without replacement catches ANY `c ≥ 1` corruption with
probability `1` (miss probability = `0`), recovering full deterministic coverage. -/
theorem slp_full_sample_without_replacement_catches_all (M c : Nat) (hc : 1 ≤ c) (hle : c ≤ M) :
    (withoutReplacementMissProb M c M (Nat.le_refl M)).num = 0 := by
  unfold withoutReplacementMissProb
  dsimp only
  have hzero : ∀ n, M - c < n → fallingFact (M - c) n = 0 := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      unfold fallingFact
      by_cases hlt : M - c < n
      · rw [ih hlt, Nat.zero_mul]
      · have h0 : M - c - n = 0 := by omega
        rw [h0, Nat.mul_zero]
  exact hzero M (by omega)

/-- Concrete parameter check: `M = 32` layers, `c = 16` corrupted (half), `k = 10` draws →
miss probability `< 1 / 1000` (`1 / 1024`). -/
theorem slp_concrete_32_16_10 :
    Prob.le (theoreticalMissBound 32 16 10 (by omega)) ⟨1, 1000, by omega⟩ := by
  unfold Prob.le theoreticalMissBound Prob.pow
  decide

/-! ## Commit-Before-Challenge Fiat-Shamir Sampler (`arXiv:2609.27367`) -/

/-- 16-byte salt for `Ix-SLP` draw `drawIdx` out of `sampleCount`:
`sampleCount_u32_le || drawIdx_u32_le || 0u64`. -/
def slpChallengeSalt (sampleCount drawIdx : Nat) : ByteArray :=
  let b := pushWord32 (ByteArray.emptyWithCapacity 16) sampleCount.toUInt32
  let b := pushWord32 b drawIdx.toUInt32
  pushWord64 b 0

theorem slpChallengeSalt_size (sampleCount drawIdx : Nat) :
    (slpChallengeSalt sampleCount drawIdx).size = 16 := by
  simp [slpChallengeSalt, pushWord32, pushWord64, ByteArray.size_push,
    ByteArray.emptyWithCapacity, ByteArray.empty]

/-- Commit-before-challenge Fiat-Shamir digest for draw `drawIdx`:
hashes the sealed 362-byte unsigned receipt body (committing `layerMerkleRoot`,
`modelCommitId`, `configHash`, `inputHash`, `outputHash`, `numLayers`, `nonce`, `tier`)
concatenated with `auditorSeed` under `ZkmlDomainTag.slpChallenge` (`"ix/zkml/chs/v1\0\0"`). -/
def slpDrawDigest (r : IxInferenceReceipt) (auditorSeed : Digest64)
    (sampleCount drawIdx : Nat) : Digest64 :=
  hashWithSaltPersonal
    (slpChallengeSalt sampleCount drawIdx)
    ZkmlDomainTag.slpChallenge.personal
    (r.encodeUnsigned ++ auditorSeed.toBytes)

/-- Derive `sampleCount` deterministic layer indices in `[0, r.numLayers)` strictly after
the provider has sealed `r.layerMerkleRoot` into `r.encodeUnsigned`.
Each draw uses the little-endian low 64-bit word `w0` of `slpDrawDigest` modulo `numLayers`. -/
def deriveSlpSampleIndices (r : IxInferenceReceipt) (auditorSeed : Digest64)
    (sampleCount : Nat) : List Nat :=
  let L := r.numLayers.toNat
  if L == 0 then
    []
  else
    (List.range sampleCount).map fun j =>
      (slpDrawDigest r auditorSeed sampleCount j).w0.toNat % L

theorem deriveSlpSampleIndices_length (r : IxInferenceReceipt) (auditorSeed : Digest64)
    (sampleCount : Nat) (hL : 0 < r.numLayers.toNat) :
    (deriveSlpSampleIndices r auditorSeed sampleCount).length = sampleCount := by
  unfold deriveSlpSampleIndices
  have hnz : (r.numLayers.toNat == 0) = false := by simp; omega
  simp [hnz]

theorem deriveSlpSampleIndices_lt (r : IxInferenceReceipt) (auditorSeed : Digest64)
    (sampleCount : Nat) (hL : 0 < r.numLayers.toNat) :
    ∀ idx ∈ deriveSlpSampleIndices r auditorSeed sampleCount, idx < r.numLayers.toNat := by
  unfold deriveSlpSampleIndices
  have hnz : (r.numLayers.toNat == 0) = false := by simp; omega
  simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range]
  rintro idx ⟨j, _, rfl⟩
  exact Nat.mod_lt _ hL

/-! ## Strict Claim Hygiene & `Ix-SLP` Audit Bundle Verifier -/

/-- Explicit claim-hygiene theorem: an `IxSlpAudit` receipt is ALWAYS rejected fail-closed
in any `FullZk` verifier context (`VerifierContext.fullZkOnly`). -/
theorem slp_rejected_in_fullZk_context (r : IxInferenceReceipt)
    (htier : r.tier = .ixSlpAudit) :
    admitReceipt .fullZkOnly r =
      .error (.tierNotAllowedForContext .ixSlpAudit .fullZkOnly) ∧
    (admitReceipt .fullZkOnly r).isOk = false := by
  have h := fullZk_rejects_slpAudit r htier
  exact ⟨h, by rw [h]; rfl⟩

/-- One audited layer sample inside an `Ix-SLP` audit bundle. -/
structure SlpSampleEntry (Proof : Type) where
  layerIdx : Nat
  inDigest : Digest64
  outDigest : Digest64
  inOpening : LayerOpening
  outOpening : LayerOpening
  proof : Proof
  deriving BEq, DecidableEq, Repr

/-- Non-interactive `Ix-SLP` ("Seal, Then Sample") audit bundle verifying `k` Fiat-Shamir
sampled layers plus both `h_0` (input) and `h_L` (output) boundary anchors. -/
structure SlpAuditBundle (Proof : Type) where
  receipt : IxInferenceReceipt
  auditorSeed : Digest64
  sampleCount : Nat
  open0 : LayerOpening
  openL : LayerOpening
  samples : List (SlpSampleEntry Proof)

/-- Verdict returned by `verifySlpAuditBundle`, explicitly tagged as probabilistic audit
(NEVER conflatable with `FullZk` deterministic soundness!). -/
inductive SlpAuditVerdict where
  | verifiedProbabilisticAudit (sampledDraws totalLayers : Nat)
  deriving BEq, DecidableEq, Repr

/-- Fail-closed error for `Ix-SLP` audit bundle verification. -/
inductive SlpAuditError where
  | receiptError (err : ReceiptError)
  | invalidParameters
  | boundaryOpeningFailed
  | sampleCountMismatch (expected actual : Nat)
  | sampleIndexMismatch (drawIdx expected actual : Nat)
  | sampleOpeningFailed (drawIdx : Nat)
  | sampleZkProofFailed (drawIdx layerIdx : Nat)
  deriving BEq, DecidableEq, Repr

/-- Verify all sampled layer entries against the Fiat-Shamir expected index sequence. -/
def verifySlpSamples {Proof : Type} (zk : SingleLayerZkSystem Proof)
    (r : IxInferenceReceipt) (drawIdx : Nat) :
    List Nat → List (SlpSampleEntry Proof) → Except SlpAuditError Unit
  | [], [] => .ok ()
  | expectedIdx :: restIdxs, entry :: restEntries =>
    if entry.layerIdx != expectedIdx then
      .error (.sampleIndexMismatch drawIdx expectedIdx entry.layerIdx)
    else if entry.inOpening.leafIdx != expectedIdx ||
            entry.outOpening.leafIdx != expectedIdx + 1 then
      .error (.sampleOpeningFailed drawIdx)
    else
      match verifyLayerOpening r.layerMerkleRoot (r.numLayers.toNat + 1) entry.inDigest entry.inOpening,
            verifyLayerOpening r.layerMerkleRoot (r.numLayers.toNat + 1) entry.outDigest entry.outOpening with
      | .ok (), .ok () =>
        if zk.verify ⟨r.modelCommitId, r.configHash, expectedIdx, entry.inDigest, entry.outDigest⟩ entry.proof then
          verifySlpSamples zk r (drawIdx + 1) restIdxs restEntries
        else
          .error (.sampleZkProofFailed drawIdx expectedIdx)
      | _, _ => .error (.sampleOpeningFailed drawIdx)
  | _, _ => .error .invalidParameters

/-- Fail-closed `Ix-SLP` audit bundle verifier:
1. Enforces `admitReceipt .slpAudit bundle.receipt` (rejects `FullZk` & `IxBisect` receipts);
2. Verifies `h_0 = receipt.inputHash` and `h_L = receipt.outputHash` boundary openings;
3. Re-derives exact Fiat-Shamir indices from the sealed receipt body + `auditorSeed`;
4. Verifies every sampled layer's input/output Merkle openings and single-layer ZK proof. -/
def verifySlpAuditBundle {Proof : Type} (zk : SingleLayerZkSystem Proof)
    (bundle : SlpAuditBundle Proof) : Except SlpAuditError SlpAuditVerdict :=
  match admitReceipt .slpAudit bundle.receipt with
  | .error e => .error (.receiptError e)
  | .ok () =>
    if bundle.receipt.numLayers.toNat = 0 ∨ bundle.sampleCount = 0 then
      .error .invalidParameters
    else if bundle.open0.leafIdx ≠ 0 ∨ bundle.openL.leafIdx ≠ bundle.receipt.numLayers.toNat then
      .error .boundaryOpeningFailed
    else
      match verifyLayerOpening bundle.receipt.layerMerkleRoot (bundle.receipt.numLayers.toNat + 1)
              bundle.receipt.inputHash bundle.open0,
            verifyLayerOpening bundle.receipt.layerMerkleRoot (bundle.receipt.numLayers.toNat + 1)
              bundle.receipt.outputHash bundle.openL with
      | .ok (), .ok () =>
        if bundle.samples.length ≠
            (deriveSlpSampleIndices bundle.receipt bundle.auditorSeed bundle.sampleCount).length then
          .error (.sampleCountMismatch
            (deriveSlpSampleIndices bundle.receipt bundle.auditorSeed bundle.sampleCount).length
            bundle.samples.length)
        else
          match verifySlpSamples zk bundle.receipt 0
              (deriveSlpSampleIndices bundle.receipt bundle.auditorSeed bundle.sampleCount)
              bundle.samples with
          | .error e => .error e
          | .ok () => .ok (.verifiedProbabilisticAudit bundle.sampleCount bundle.receipt.numLayers.toNat)
      | _, _ => .error .boundaryOpeningFailed

/-- Any non-`IxSlpAudit` receipt is rejected fail-closed by `verifySlpAuditBundle`. -/
theorem verifySlpAuditBundle_rejects_non_slp {Proof : Type} (zk : SingleLayerZkSystem Proof)
    (bundle : SlpAuditBundle Proof) (hne : bundle.receipt.tier ≠ .ixSlpAudit) :
    (verifySlpAuditBundle zk bundle).isOk = false := by
  unfold verifySlpAuditBundle
  cases ht : bundle.receipt.tier
  · simp [admitReceipt, ht, Except.isOk, Except.toBool]
  · simp [admitReceipt, ht, Except.isOk, Except.toBool]
  · exact absurd ht hne

private theorem verifySlpSamples_sound {Proof : Type} (zk : SingleLayerZkSystem Proof)
    (r : IxInferenceReceipt) (drawIdx : Nat) (idxs : List Nat) (entries : List (SlpSampleEntry Proof))
    (hok : verifySlpSamples zk r drawIdx idxs entries = .ok ()) :
    ∀ e ∈ entries,
      zk.layerTransition r.modelCommitId r.configHash e.layerIdx e.inDigest = e.outDigest := by
  induction idxs generalizing drawIdx entries with
  | nil =>
    cases entries with
    | nil => intro _ hm; cases hm
    | cons _ _ => simp [verifySlpSamples] at hok
  | cons exp rest ih =>
    cases entries with
    | nil => simp [verifySlpSamples] at hok
    | cons entry restEntries =>
      unfold verifySlpSamples at hok
      split at hok
      · cases hok
      · next hidx =>
        have hidx_eq : entry.layerIdx = exp := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hidx
          exact hidx
        split at hok
        · cases hok
        · split at hok
          · split at hok
            · next hzk =>
              intro e hm
              rcases List.mem_cons.mp hm with rfl | hmem
              · have htr := zk.sound
                  ⟨r.modelCommitId, r.configHash, exp, e.inDigest, e.outDigest⟩
                  e.proof hzk
                rwa [hidx_eq]
              · exact ih (drawIdx + 1) restEntries hok e hmem
            · cases hok
          · cases hok

/-- Soundness of `verifySlpAuditBundle`: every accepted bundle guarantees that every
Fiat-Shamir sampled layer transition in the bundle satisfies exact deterministic execution
`zk.layerTransition modelCommitId configHash e.layerIdx e.inDigest = e.outDigest`. -/
theorem verifySlpAuditBundle_sampled_layers_sound {Proof : Type} (zk : SingleLayerZkSystem Proof)
    (bundle : SlpAuditBundle Proof) (v : SlpAuditVerdict)
    (hok : verifySlpAuditBundle zk bundle = .ok v) :
    bundle.receipt.tier = .ixSlpAudit ∧
    ∀ e ∈ bundle.samples,
      zk.layerTransition bundle.receipt.modelCommitId bundle.receipt.configHash
        e.layerIdx e.inDigest = e.outDigest := by
  unfold verifySlpAuditBundle at hok
  cases ht : bundle.receipt.tier with
  | fullZk => simp [admitReceipt, ht] at hok
  | ixBisect => simp [admitReceipt, ht] at hok
  | ixSlpAudit =>
    simp only [admitReceipt, ht] at hok
    split at hok
    · cases hok
    · split at hok
      · cases hok
      · split at hok
        · split at hok
          · cases hok
          · cases hsamp : verifySlpSamples zk bundle.receipt 0
                (deriveSlpSampleIndices bundle.receipt bundle.auditorSeed bundle.sampleCount)
                bundle.samples with
            | error _ => simp [hsamp] at hok
            | ok _ =>
              exact ⟨rfl, verifySlpSamples_sound zk bundle.receipt 0 _ _ hsamp⟩
        · cases hok

end Ix.Zkml
