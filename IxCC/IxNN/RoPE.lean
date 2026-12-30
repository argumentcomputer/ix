/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFP

/-!
# `IxNN.RoPE`: Pure-Lean Bounded-Angle Deterministic Rotary Position Embedding

Built strictly over `IxFP` (zero Mathlib, zero `Float32`, zero `libm`, zero
Payne–Hanek `2/π` reduction) for `IxCC` argument-carrying `ELF64 || E9 09`
(`fpContract = 0x01`) executables:

* Uses `IxFP.Transcendental.{ropeSinf, ropeCosf}` with explicit bounded-angle
  domain guard `|θ| ≤ 65536.0f` (`IxFP.Transcendental.ropeMaxAngleBits = 0x4780_0000`,
  Carbon `P1-3.3`), failing closed deterministically to canonical `+qNaN`
  (`0x7FC0_0000`) outside the 3-part Cody–Waite exactness window.
* Projects value bits only (`.1` / `*v`), never exposing cross-ISA-divergent
  sticky `MXCSR` exception flags (`P1-3.3`).
* Uses explicit `mul32v` + `sub32v` / `add32v` (zero implicit FMA contraction).
* Proves:
  * **`rope_batch_chunk_invariant`**: applying RoPE to any token at absolute
    position `pos` inside any batch (`ropeApplyBatchF32`), any prefill chunk
    `[startPos .. startPos + chunkLen)` (`ropeApplyChunkF32`), or single-token
    decode (`chunkLen = 1`) produces **bit-identical** `Array UInt32` (and
    `Array (Bits Format.binary32)`) outputs.
  * **`rope_partitioned_seq_invariant`**: processing a sequence in ANY chunk
    partition `[c_0, c_1, ..., c_m]` produces **bit-identical** outputs to
    single-shot prefill.
  * **`rope_sinCos_finite_of_inDomain`** and **`rope_finite_of_bounded`**:
    bounded inputs with `|θ| ≤ 65536.0f` (in particular `pos ≤ 65536` and
    `|invFreq| ≤ 1.0f`) produce strictly finite, non-NaN `F32` outputs.
-/

set_option autoImplicit false

namespace IxNN
namespace RoPE

open IEEEFloat X86Float IxFP.Spec IxFP.Word IxFP.Transcendental IxFP.Transcendental.Domains

/-! ## Exact `F32` Constants & Domain Predicates -/

def f32PosZero : UInt32 := 0x0000_0000
def f32NegZero : UInt32 := 0x8000_0000
def f32One : UInt32 := 0x3F80_0000
def f32QNaN : UInt32 := IxFP.Transcendental.fQNaN

/-- Bounded-angle domain limit `65536.0f` (`0x4780_0000`, Carbon `P1-3.3`). -/
abbrev ropeMaxAngleBits : UInt32 := IxFP.Transcendental.ropeMaxAngleBits

/-- Maximum token position with unit-bounded inverse frequencies (`pos ≤ 65536`). -/
def ropeMaxPos : Nat := 65536

/-- Safe input magnitude cap for `rope_finite_of_bounded`: `2^100` (`0x7180_0000`). -/
def ropeMaxInputBits : UInt32 := 0x7180_0000

/-- Predicate asserting a `UInt32` encodes a strictly finite `binary32` float. -/
abbrev isFiniteF32 (u : UInt32) : Prop :=
  (fromBits32 u).isFinite = true

/-- Predicate asserting `|u| ≤ bound` on raw `F32` magnitude bits. -/
abbrev absBitsLeF32 (u bound : UInt32) : Prop :=
  (u &&& 0x7FFF_FFFF) ≤ bound

/-! ## Core Deterministic RoPE Kernels -/

/-- Compute the rotation angle `θ = pos * invFreq` in deterministic `F32` RNE. -/
@[inline] def ropeAngleF32 (pos : Nat) (invFreq : UInt32) : UInt32 :=
  mul32v (ofInt32 (Int.ofNat pos)).1 invFreq

/-- Bounded-angle guarded `(sin θ, cos θ)` using `IxFP.Transcendental.{ropeSinf, ropeCosf}`.
Explicitly enforces `|θ| ≤ 65536.0f` (`ropeAngleInDomain`) so Payne–Hanek reduction is
never needed; out-of-domain angles fail closed to canonical `+qNaN` (`0x7FC0_0000`). -/
@[inline] def ropeSinCosGuarded (theta : UInt32) : UInt32 × UInt32 :=
  if ropeAngleInDomain theta then (ropeSinf theta, ropeCosf theta) else (f32QNaN, f32QNaN)

theorem ropeSinCosGuarded_eq (theta : UInt32) :
    ropeSinCosGuarded theta = (ropeSinf theta, ropeCosf theta) := by
  unfold ropeSinCosGuarded
  cases h : ropeAngleInDomain theta
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold ropeAngleInDomain at h
    have hgt : (theta &&& 0x7FFF_FFFF) > IxFP.Transcendental.ropeMaxAngleBits := by
      have hnot : ¬ ((theta &&& 0x7FFF_FFFF) ≤ IxFP.Transcendental.ropeMaxAngleBits) :=
        of_decide_eq_false h
      exact UInt32.lt_iff_toNat_lt.mpr
        (Nat.lt_of_not_le (fun hle => hnot (UInt32.le_iff_toNat_le.mpr hle)))
    have ⟨hs, hc⟩ := rope_domain_guard_rejects_gt_65536 theta hgt
    rw [hs, hc]; rfl
  · simp only [↓reduceIte]

/-- Deterministic 2D rotary pair transform (`y0 = x0*c - x1*s`, `y1 = x0*s + x1*c`)
using explicit non-contracted `mul32v`, `sub32v`, and `add32v`. -/
@[inline] def ropeRotatePairF32 (x0 x1 s c : UInt32) : UInt32 × UInt32 :=
  (sub32v (mul32v x0 c) (mul32v x1 s), add32v (mul32v x0 s) (mul32v x1 c))

/-- Deterministic geometric inverse-frequency table `invFreqs[j] = step^j` (`j < numPairs`). -/
def makeRopeInvFreqsF32 (numPairs : Nat) (baseInvStep : UInt32) : Array UInt32 :=
  let rec go : Nat → UInt32 → Array UInt32 → Array UInt32
    | 0, _, acc => acc
    | n + 1, cur, acc => go n (mul32v cur baseInvStep) (acc.push cur)
  go numPairs f32One (Array.mkEmpty numPairs)

/-- Apply bounded-angle deterministic RoPE (half-split Llama/NeoX layout) to a single
head vector `headVec` at absolute token position `pos`. -/
def ropeApplyHeadF32 (invFreqs : Array UInt32) (pos : Nat) (headVec : Array UInt32) :
    Array UInt32 :=
  let numPairs := min (headVec.size / 2) invFreqs.size
  let scPairs : Array (UInt32 × UInt32) :=
    Array.ofFn (n := numPairs) fun j =>
      ropeSinCosGuarded (ropeAngleF32 pos
        (invFreqs[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.min_le_right _ _))))
  have hScSize : scPairs.size = numPairs := Array.size_ofFn
  Array.ofFn (n := headVec.size) fun d =>
    if h1 : d.val < numPairs then
      let (s, c) := scPairs[d.val]'(by omega)
      (ropeRotatePairF32 headVec[d.val] (headVec[d.val + numPairs]'(by omega)) s c).1
    else if h2 : d.val < 2 * numPairs then
      let j := d.val - numPairs
      let (s, c) := scPairs[j]'(by omega)
      (ropeRotatePairF32 (headVec[j]'(by omega)) headVec[d.val] s c).2
    else
      headVec[d.val]

theorem ropeApplyHeadF32_size (invFreqs : Array UInt32) (pos : Nat) (headVec : Array UInt32) :
    (ropeApplyHeadF32 invFreqs pos headVec).size = headVec.size := by
  unfold ropeApplyHeadF32; simp [Array.size_ofFn]

/-- Apply RoPE across all heads of a single token at absolute position `pos`. -/
def ropeApplyTokenHeadsF32 (invFreqs : Array UInt32) (pos : Nat)
    (heads : Array (Array UInt32)) : Array (Array UInt32) :=
  heads.map (ropeApplyHeadF32 invFreqs pos)

/-- Apply RoPE to a contiguous prefill chunk `[startPos .. startPos + chunkHeads.size)`. -/
def ropeApplyChunkF32 (invFreqs : Array UInt32) (startPos : Nat)
    (chunkHeads : Array (Array UInt32)) : Array (Array UInt32) :=
  Array.ofFn (n := chunkHeads.size) fun t =>
    ropeApplyHeadF32 invFreqs (startPos + t.val) chunkHeads[t.val]

/-- Apply RoPE to an arbitrary batch of `B` tokens (continuous batching, mixed prefill/decode). -/
def ropeApplyBatchF32 (invFreqs : Array UInt32) (positions : Array Nat)
    (batchHeads : Array (Array UInt32)) : Array (Array UInt32) :=
  Array.ofFn (n := batchHeads.size) fun b =>
    ropeApplyHeadF32 invFreqs (positions.getD b.val 0) batchHeads[b.val]

/-- Process an entire sequence `seqHeads` through `ropeApplyChunkF32` across an arbitrary
chunk partition `chunkLens`. -/
def ropeApplyPartitionedSeqAux (invFreqs : Array UInt32) (seqHeads : Array (Array UInt32)) :
    Nat → List Nat → Array (Array UInt32) → Array (Array UInt32)
  | _, [], acc => acc
  | offset, c :: rest, acc =>
    let outChunk := ropeApplyChunkF32 invFreqs offset (seqHeads.extract offset (offset + c))
    ropeApplyPartitionedSeqAux invFreqs seqHeads (offset + c) rest (acc ++ outChunk)

def ropeApplyPartitionedSeqF32 (invFreqs : Array UInt32) (seqHeads : Array (Array UInt32))
    (chunkLens : List Nat) : Array (Array UInt32) :=
  ropeApplyPartitionedSeqAux invFreqs seqHeads 0 chunkLens #[]

/-! ## Batch, Chunk, and Decode Bit-Exact Invariance Theorems -/

theorem ropeApplyChunkF32_size (invFreqs : Array UInt32) (startPos : Nat)
    (chunkHeads : Array (Array UInt32)) :
    (ropeApplyChunkF32 invFreqs startPos chunkHeads).size = chunkHeads.size := by
  unfold ropeApplyChunkF32; simp [Array.size_ofFn]

theorem ropeApplyBatchF32_size (invFreqs : Array UInt32) (positions : Array Nat)
    (batchHeads : Array (Array UInt32)) :
    (ropeApplyBatchF32 invFreqs positions batchHeads).size = batchHeads.size := by
  unfold ropeApplyBatchF32; simp [Array.size_ofFn]

/-- **Core Batch / Chunk / Decode Bit-Identity Theorem (`rope_batch_chunk_invariant`):**
Applying RoPE to a token at absolute position `pos = startPos + t` inside any prefill chunk
`[startPos .. startPos + chunkLen)`, any decode step (`chunkLen = 1`), any continuous batch
of size `B`, or full-sequence prefill yields **bit-identical** `Array UInt32` outputs! -/
theorem rope_batch_chunk_invariant
    (invFreqs : Array UInt32) (seq : Array (Array UInt32))
    (startPos chunkLen t : Nat) (ht : t < chunkLen) (hBound : startPos + chunkLen ≤ seq.size)
    (positions : Array Nat) (batchHeads : Array (Array UInt32)) (b : Nat)
    (hb : b < batchHeads.size) (hpb : b < positions.size)
    (hPosEq : positions[b] = startPos + t) (hHeadEq : batchHeads[b] = seq[startPos + t]'(by omega)) :
    let pos := startPos + t
    let chunkOut := ropeApplyChunkF32 invFreqs startPos (seq.extract startPos (startPos + chunkLen))
    let decodeOut := ropeApplyChunkF32 invFreqs pos #[seq[pos]'(by omega)]
    let batchOut := ropeApplyBatchF32 invFreqs positions batchHeads
    let fullOut := ropeApplyChunkF32 invFreqs 0 seq
    (chunkOut[t]'(by simp [chunkOut, ropeApplyChunkF32_size, Array.size_extract]; omega) =
      ropeApplyHeadF32 invFreqs pos (seq[pos]'(by omega))) ∧
    (decodeOut[0]'(by simp [decodeOut, ropeApplyChunkF32_size]) =
      ropeApplyHeadF32 invFreqs pos (seq[pos]'(by omega))) ∧
    (batchOut[b]'(by simp [batchOut, ropeApplyBatchF32_size, hb]) =
      ropeApplyHeadF32 invFreqs pos (seq[pos]'(by omega))) ∧
    (fullOut[pos]'(by simp [fullOut, ropeApplyChunkF32_size]; omega) =
      ropeApplyHeadF32 invFreqs pos (seq[pos]'(by omega))) := by
  have hChunkGet : (seq.extract startPos (startPos + chunkLen))[t]'(by
      simp [Array.size_extract]; omega) = seq[startPos + t]'(by omega) := by
    simp [Array.getElem_extract]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ropeApplyChunkF32; simp only [Array.getElem_ofFn, hChunkGet]
  · unfold ropeApplyChunkF32
    simp only [Array.getElem_ofFn, Nat.add_zero, List.getElem_toArray, List.getElem_cons_zero]
  · unfold ropeApplyBatchF32; simp only [Array.getElem_ofFn]
    have hgetD : positions.getD b 0 = startPos + t := by simp [Array.getD, hpb, hPosEq]
    rw [hgetD, hHeadEq]
  · unfold ropeApplyChunkF32; simp only [Array.getElem_ofFn, Nat.zero_add]

theorem rope_batch_chunk_invariant_bits
    (invFreqs : Array UInt32) (seq : Array (Array UInt32))
    (startPos chunkLen t : Nat) (ht : t < chunkLen) (hBound : startPos + chunkLen ≤ seq.size) :
    let pos := startPos + t
    let chunkOut := ropeApplyChunkF32 invFreqs startPos (seq.extract startPos (startPos + chunkLen))
    let decodeOut := ropeApplyChunkF32 invFreqs pos #[seq[pos]'(by omega)]
    (chunkOut[t]'(by simp [chunkOut, ropeApplyChunkF32_size, Array.size_extract]; omega)).map fromBits32 =
      (decodeOut[0]'(by simp [decodeOut, ropeApplyChunkF32_size])).map fromBits32 := by
  have h := rope_batch_chunk_invariant invFreqs seq startPos chunkLen t ht hBound
    #[startPos + t] #[seq[startPos + t]'(by omega)] 0 (by simp) (by simp) rfl rfl
  dsimp only at h ⊢; rw [h.1, h.2.1]

private theorem list_sum_foldl_eq (l : List Nat) (init : Nat) :
    l.foldl (· + ·) init = init + l.foldl (· + ·) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih => simp only [List.foldl_cons, Nat.zero_add]; rw [ih (init + a), ih a, Nat.add_assoc]

private theorem getD_eq {α : Type} (a : Array α) (d : α) (i : Nat) (hi : i < a.size) :
    a.getD i d = a[i] := by simp [Array.getD, hi]

private theorem ropeApplyPartitionedSeqAux_eq (invFreqs : Array UInt32)
    (seq : Array (Array UInt32)) :
    ∀ (chunkLens : List Nat) (offset : Nat) (acc : Array (Array UInt32)),
      offset + chunkLens.foldl (· + ·) 0 ≤ seq.size →
      acc.size = offset →
      (∀ i, i < offset → acc.getD i #[] = ropeApplyHeadF32 invFreqs i (seq.getD i #[])) →
      (ropeApplyPartitionedSeqAux invFreqs seq offset chunkLens acc).size =
        offset + chunkLens.foldl (· + ·) 0 ∧
      ∀ i, i < offset + chunkLens.foldl (· + ·) 0 →
        (ropeApplyPartitionedSeqAux invFreqs seq offset chunkLens acc).getD i #[] =
          ropeApplyHeadF32 invFreqs i (seq.getD i #[])
  | [], offset, acc, _, hsize, hacc => by
    simp only [ropeApplyPartitionedSeqAux, List.foldl_nil, Nat.add_zero]; exact ⟨hsize, hacc⟩
  | c :: rest, offset, acc, hbound, hsize, hacc => by
    have hsum : (c :: rest).foldl (· + ·) 0 = c + rest.foldl (· + ·) 0 := by
      simp only [List.foldl_cons, Nat.zero_add]; exact list_sum_foldl_eq rest c
    have hExtSize : (seq.extract offset (offset + c)).size = c := by simp [Array.size_extract]; omega
    let outChunk := ropeApplyChunkF32 invFreqs offset (seq.extract offset (offset + c))
    have hOutSize : outChunk.size = c := by simp [outChunk, ropeApplyChunkF32_size, hExtSize]
    have hAccSize' : (acc ++ outChunk).size = offset + c := by simp [Array.size_append, hsize, hOutSize]
    have hAcc' : ∀ i, i < offset + c →
        (acc ++ outChunk).getD i #[] = ropeApplyHeadF32 invFreqs i (seq.getD i #[]) := by
      intro i hi
      by_cases hlt : i < offset
      · rw [getD_eq _ _ i (by omega), Array.getElem_append_left (by omega), ← getD_eq acc #[] i (by omega)]
        exact hacc i hlt
      · rw [getD_eq _ _ i (by omega), Array.getElem_append_right (by omega : acc.size ≤ i),
            getD_eq seq #[] i (by omega)]
        have hEqOff : offset + (i - acc.size) = i := by omega
        simp only [outChunk, ropeApplyChunkF32, Array.getElem_ofFn, Array.getElem_extract, hEqOff]
    have ⟨hsz, hget⟩ := ropeApplyPartitionedSeqAux_eq invFreqs seq rest (offset + c)
      (acc ++ outChunk) (by omega) hAccSize' hAcc'
    rw [hsum]
    refine ⟨?_, ?_⟩
    · unfold ropeApplyPartitionedSeqAux; dsimp only; rw [hsz]; omega
    · intro i hi; unfold ropeApplyPartitionedSeqAux; exact hget i (by omega)

/-- **Arbitrary Chunk-Partition Sequence Invariance (`rope_partitioned_seq_invariant`):**
Processing a full sequence `seq` in ANY chunk partition `chunkLens` summing to `seq.size`
produces the **bit-identical** `Array (Array UInt32)` output to full-sequence prefill! -/
theorem rope_partitioned_seq_invariant (invFreqs : Array UInt32)
    (seq : Array (Array UInt32)) (chunkLens : List Nat)
    (hSum : chunkLens.foldl (· + ·) 0 = seq.size) :
    ropeApplyPartitionedSeqF32 invFreqs seq chunkLens =
      ropeApplyChunkF32 invFreqs 0 seq := by
  have ⟨hsz, hget⟩ := ropeApplyPartitionedSeqAux_eq invFreqs seq chunkLens 0 #[]
    (by omega) rfl (fun i hi => by omega)
  unfold ropeApplyPartitionedSeqF32
  apply Array.ext
  · rw [hsz, ropeApplyChunkF32_size]; omega
  · intro i hi1 hi2
    have hiSeq : i < seq.size := by rw [ropeApplyChunkF32_size] at hi2; exact hi2
    have h1 := hget i (by omega)
    rw [getD_eq _ _ i hi1, getD_eq _ _ i hiSeq] at h1
    rw [h1]; unfold ropeApplyChunkF32; simp [Array.getElem_ofFn]

/-! ## IEEE-754 `binary32` Finiteness & Magnitude-Bound Machinery -/

section FiniteBounds

private theorem f32_wf : Format.binary32.WF := by decide
private theorem f32_maxBExp : Format.binary32.maxBExp = 255 := rfl
private theorem f32_fracBits : Format.binary32.fracBits = 23 := rfl
private theorem f32_bias : Format.binary32.bias = 127 := rfl
private theorem f32_p : Format.binary32.p = 24 := rfl
private theorem f32_maxFiniteRat_ge_pow127 : (2 : Rat) ^ (127 : Int) ≤ Format.binary32.maxFiniteRat :=
  Grid.pow_emax_le_maxFiniteRat f32_wf
private theorem onGrid_two_zpow (k : Int) (hk : -149 ≤ k) : OnGrid Format.binary32 ((2 : Rat) ^ k) := by
  simpa using Grid.onGrid_natMul_lt f32_wf (m := 1) (Q := k) (by decide) hk
private theorem two_zpow_mul (a b : Int) : (2 : Rat) ^ a * (2 : Rat) ^ b = (2 : Rat) ^ (a + b) :=
  (RatPow.two_zpow_add a b).symm
private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ c) (h2 : b ≤ d) : a + b ≤ c + d := by grind
private theorem rat_abs_le_iff {x B : Rat} : x.abs ≤ B ↔ -B ≤ x ∧ x ≤ B := by
  unfold Rat.abs; split <;> constructor <;> intro h <;> grind
private theorem rat_abs_add_le (a b : Rat) : (a + b).abs ≤ a.abs + b.abs := by
  have ha := rat_abs_le_iff.mp (Rat.le_refl (a := a.abs))
  have hb := rat_abs_le_iff.mp (Rat.le_refl (a := b.abs))
  exact rat_abs_le_iff.mpr ⟨by grind, by grind⟩
private theorem rat_abs_sub_le (a b : Rat) : (a - b).abs ≤ a.abs + b.abs := by
  rw [Rat.sub_eq_add_neg]; simpa [Rat.abs_neg] using rat_abs_add_le a (-b)

private theorem rat_abs_mul (a b : Rat) : (a * b).abs = a.abs * b.abs := by
  unfold Rat.abs
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp [ha, hb, Rat.mul_nonneg ha hb]
  · have hprod : a * b ≤ 0 := by have := Rat.mul_nonneg ha (show 0 ≤ -b by grind); rw [Rat.mul_neg] at this; grind
    by_cases hz : a * b = 0
    · rw [hz]; simp [ha, hb]; grind
    · simp [ha, hb, show ¬ 0 ≤ a * b by grind]; grind
  · have hprod : a * b ≤ 0 := by have := Rat.mul_nonneg (show 0 ≤ -a by grind) hb; rw [Rat.neg_mul] at this; grind
    by_cases hz : a * b = 0
    · rw [hz]; simp [ha, hb]; grind
    · simp [ha, hb, show ¬ 0 ≤ a * b by grind]; grind
  · have hpos : 0 ≤ a * b := by
      have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -b by grind); rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at this
    simp [ha, hb, hpos]; grind

private theorem rat_mul_le_mul_nonneg {a b c d : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) : a * b ≤ c * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hac hb)
    (Rat.mul_le_mul_of_nonneg_left hbd (Rat.le_trans ha hac))

private theorem rat_natMul_zpow_le {m n : Nat} {Q Q' : Int} (hQ : Q ≤ Q')
    (h : m ≤ n * 2 ^ (Q' - Q).toNat) : (m : Rat) * (2 : Rat) ^ Q ≤ (n : Rat) * (2 : Rat) ^ Q' := by
  rw [Grid.pow_shift Q Q' hQ, ← Rat.mul_assoc, Grid.mul_pow_le_iff, ← Rat.natCast_mul,
      Rat.natCast_le_natCast]
  exact h

private theorem rat_zpow_add_le {a b c : Int} (hab : a ≤ c) (hbc : b ≤ c)
    (h : 2 ^ (a - min a b).toNat + 2 ^ (b - min a b).toNat ≤ 2 ^ (c - min a b).toNat) :
    (2 : Rat) ^ a + (2 : Rat) ^ b ≤ (2 : Rat) ^ c := by
  let q := min a b
  have h1 : (2 : Rat) ^ a = ((2 ^ (a - q).toNat : Nat) : Rat) * (2 : Rat) ^ q := by
    simpa using Grid.pow_shift q a (by omega)
  have h2 : (2 : Rat) ^ b = ((2 ^ (b - q).toNat : Nat) : Rat) * (2 : Rat) ^ q := by
    simpa using Grid.pow_shift q b (by omega)
  have h3 : (2 : Rat) ^ c = ((2 ^ (c - q).toNat : Nat) : Rat) * (2 : Rat) ^ q := by
    simpa using Grid.pow_shift q c (by omega)
  rw [h1, h2, h3, ← Rat.add_mul, Grid.mul_pow_le_iff, ← Rat.natCast_add, Rat.natCast_le_natCast]
  exact h

private theorem rmag_le_of_onGrid {B q : Rat} (hBg : OnGrid Format.binary32 B)
    (hq : 0 < q) (hle : q ≤ B) (rm : RoundingMode) (neg : Bool) :
    Grid.rmag Format.binary32 rm neg q ≤ B := by
  by_cases heq : q = B
  · subst heq; rw [Grid.rmag_of_onGrid f32_wf hq hBg]; exact Rat.le_refl
  · have hlt : q < B := Rat.lt_iff_le_and_ne.mpr ⟨hle, heq⟩
    rcases Grid.rmag_eq_lo_or_hi (f := Format.binary32) (x := q) rm neg with h | h <;> rw [h]
    · exact Rat.le_trans (Grid.lo_le hq) hle
    · exact Grid.hi_le f32_wf hq hBg hlt

private theorem zero_valid_f32 (zs : Bool) : (Value.zero zs : Value Format.binary32).Valid := by
  cases zs <;> decide

private theorem spec_finite_bounded {B q : Rat} (hBg : OnGrid Format.binary32 B) (hBpos : 0 < B)
    (hBmax : B ≤ Format.binary32.maxFiniteRat) (hq : q.abs ≤ B) (zs : Bool) :
    let r := (IEEEFloat.Spec.finite Format.binary32 .nearestEven q zs).1
    r.isFinite = true ∧ (decode r).rat.abs ≤ B := by
  unfold IEEEFloat.Spec.finite
  by_cases hq0 : q = 0
  · subst hq0; simp only [↓reduceIte]
    have hd : decode (encode (Value.zero zs : Value Format.binary32)) = Value.zero zs :=
      decode_encode (zero_valid_f32 zs)
    have hr : (Value.zero zs : Value Format.binary32).rat = 0 := by
      unfold Value.rat Value.zero Value.toRat? Value.sig Value.signRat; simp
    refine ⟨by unfold Bits.isFinite; rw [hd]; rfl, ?_⟩
    rw [hd, hr]; simp only [Rat.abs]; exact Rat.le_of_lt hBpos
  · simp only [hq0, ↓reduceIte]
    have hrmLe := rmag_le_of_onGrid hBg (Grid.abs_pos_of_ne hq0) hq .nearestEven (decide (q < 0))
    obtain ⟨be, m, h1, h2, h3, -⟩ :=
      (Grid.round_cases f32_wf .nearestEven hq0).2 (Rat.le_trans hrmLe hBmax)
    have hd : decode (roundBits Format.binary32 .nearestEven q).1 = .finite (decide (q < 0)) be m := by
      rw [roundBits_def]; dsimp only; rw [h1, decode_encode h2]
    refine ⟨by unfold Bits.isFinite; rw [hd]; rfl, ?_⟩
    rw [hd]
    have hrat : (Value.finite (decide (q < 0)) be m : Value Format.binary32).rat =
        Value.signRat (decide (q < 0)) * Grid.rmag Format.binary32 .nearestEven (decide (q < 0)) q.abs := by
      unfold Value.rat; rw [← h1, h3]; rfl
    rw [hrat, Grid.abs_signRat_mul _ (Grid.rmag_nonneg _ _)]; exact hrmLe

private theorem spec_finite_err_le {E : Int} {q : Rat} (hElo : -126 ≤ E) (hEhi : E ≤ 126)
    (hq : q.abs ≤ (2 : Rat) ^ E) (zs : Bool) :
    let r := (IEEEFloat.Spec.finite Format.binary32 .nearestEven q zs).1
    ((decode r).rat - q).abs ≤ (2 : Rat) ^ (E - 23) := by
  unfold IEEEFloat.Spec.finite
  by_cases hq0 : q = 0
  · subst hq0; simp only [↓reduceIte]
    have hd : decode (encode (Value.zero zs : Value Format.binary32)) = Value.zero zs :=
      decode_encode (zero_valid_f32 zs)
    have hr : (Value.zero zs : Value Format.binary32).rat = 0 := by
      unfold Value.rat Value.zero Value.toRat? Value.sig Value.signRat; simp
    rw [hd, hr]; have h0 : (0 : Rat) - 0 = 0 := by grind
    rw [h0]; simp only [Rat.abs]; exact RatPow.two_zpow_nonneg _
  · simp only [hq0, ↓reduceIte]
    have hqpos : 0 < q.abs := Grid.abs_pos_of_ne hq0
    have hBmax : (2 : Rat) ^ E ≤ Format.binary32.maxFiniteRat :=
      Rat.le_trans (RatPow.two_zpow_le_iff.mpr (by omega : E ≤ 127)) f32_maxFiniteRat_ge_pow127
    have hrmLe := rmag_le_of_onGrid (onGrid_two_zpow E (by omega)) hqpos hq .nearestEven (decide (q < 0))
    obtain ⟨be, m, h1, h2, h3, -⟩ :=
      (Grid.round_cases f32_wf .nearestEven hq0).2 (Rat.le_trans hrmLe hBmax)
    have hd : decode (roundBits Format.binary32 .nearestEven q).1 = .finite (decide (q < 0)) be m := by
      rw [roundBits_def]; dsimp only; rw [h1, decode_encode h2]
    rw [hd]
    have hrat : (Value.finite (decide (q < 0)) be m : Value Format.binary32).rat =
        Value.signRat (decide (q < 0)) * Grid.rmag Format.binary32 .nearestEven (decide (q < 0)) q.abs := by
      unfold Value.rat; rw [← h1, h3]; rfl
    rw [hrat]
    have hqSign : q = Value.signRat (decide (q < 0)) * q.abs := (Grid.signRat_mul_abs q).symm
    have hdiff : Value.signRat (decide (q < 0)) *
          Grid.rmag Format.binary32 .nearestEven (decide (q < 0)) q.abs - q =
        Value.signRat (decide (q < 0)) *
          (Grid.rmag Format.binary32 .nearestEven (decide (q < 0)) q.abs - q.abs) := by
      have : Value.signRat (decide (q < 0)) * Grid.rmag Format.binary32 .nearestEven (decide (q < 0)) q.abs -
          Value.signRat (decide (q < 0)) * q.abs =
        Value.signRat (decide (q < 0)) *
          (Grid.rmag Format.binary32 .nearestEven (decide (q < 0)) q.abs - q.abs) := by grind
      simpa [← hqSign] using this
    rw [hdiff, rat_abs_mul]
    have hsAbs : (Value.signRat (decide (q < 0))).abs = 1 := by cases decide (q < 0) <;> decide
    rw [hsAbs, Rat.one_mul]
    have hltE1 : q.abs < (2 : Rat) ^ (E + 1) := by
      have := RatPow.two_zpow_lt_iff.mpr (show E < E + 1 by omega); grind
    have hlog : floorLog2 q.abs ≤ E := Grid.floorLog2_le_of_lt_pow hqpos hltE1
    have hcellQ : Grid.cellQ Format.binary32 q.abs ≤ E - 23 := by
      unfold Grid.cellQ Format.quantumExp
      have hemin : Format.binary32.emin = -126 := rfl
      rw [hemin, f32_fracBits]; omega
    have hpowLe : (2 : Rat) ^ (Grid.cellQ Format.binary32 q.abs) ≤ (2 : Rat) ^ (E - 23) :=
      RatPow.two_zpow_le_iff.mpr hcellQ
    have hlo := Grid.lo_le (f := Format.binary32) hqpos
    have hhi := Grid.lt_hi (f := Format.binary32) hqpos
    have hgap := Grid.hi_sub_lo (f := Format.binary32) (x := q.abs)
    rcases Grid.rmag_eq_lo_or_hi (f := Format.binary32) (x := q.abs) .nearestEven (decide (q < 0))
      with hrm | hrm <;> rw [hrm]
    · exact Rat.le_trans (rat_abs_le_iff.mpr ⟨by grind, by grind⟩) hpowLe
    · exact Rat.le_trans (rat_abs_le_iff.mpr ⟨by grind, by grind⟩) hpowLe

private abbrev ratOf (u : UInt32) : Rat := (decode (fromBits32 u)).rat

private theorem fromBits_mul32v (a b : UInt32) :
    fromBits32 (mul32v a b) = (IEEEFloat.Spec.mul x86Policy Format.binary32 .nearestEven (fromBits32 a) (fromBits32 b)).1 := by
  unfold mul32v; have h := mul32_eq_spec (fromBits32 a) (fromBits32 b); simp only [toBits32_fromBits32] at h; rw [h]; rfl
private theorem fromBits_add32v (a b : UInt32) :
    fromBits32 (add32v a b) = (IEEEFloat.Spec.add x86Policy Format.binary32 .nearestEven (fromBits32 a) (fromBits32 b)).1 := by
  unfold add32v; have h := add32_eq_spec (fromBits32 a) (fromBits32 b); simp only [toBits32_fromBits32] at h; rw [h]; rfl
private theorem fromBits_sub32v (a b : UInt32) :
    fromBits32 (sub32v a b) = (IEEEFloat.Spec.sub x86Policy Format.binary32 .nearestEven (fromBits32 a) (fromBits32 b)).1 := by
  unfold sub32v; have h := sub32_eq_spec (fromBits32 a) (fromBits32 b); simp only [toBits32_fromBits32] at h; rw [h]; rfl
private theorem fromBits_fma32v (x y z : UInt32) :
    fromBits32 (fma32v x y z) = (IEEEFloat.Spec.fma x86Policy Format.binary32 .nearestEven (fromBits32 x) (fromBits32 y) (fromBits32 z)).1 := by
  unfold fma32v; have h := fma32_eq_spec (fromBits32 x) (fromBits32 y) (fromBits32 z); simp only [toBits32_fromBits32] at h; rw [h]; rfl

private theorem mul32v_bounded {a b : UInt32} {E : Int} (hElo : -149 ≤ E) (hEhi : E ≤ 127)
    (ha : isFiniteF32 a) (hb : isFiniteF32 b) (h : (ratOf a * ratOf b).abs ≤ (2 : Rat) ^ E) :
    isFiniteF32 (mul32v a b) ∧ (ratOf (mul32v a b)).abs ≤ (2 : Rat) ^ E := by
  unfold isFiniteF32 ratOf; rw [fromBits_mul32v, SSE.mul_finite ha hb]
  exact spec_finite_bounded (onGrid_two_zpow E hElo) (RatPow.two_zpow_pos E)
    (Rat.le_trans (RatPow.two_zpow_le_iff.mpr hEhi) f32_maxFiniteRat_ge_pow127) h _

private theorem mul32v_err_le {a b : UInt32} {E : Int} (hElo : -126 ≤ E) (hEhi : E ≤ 126)
    (ha : isFiniteF32 a) (hb : isFiniteF32 b) (h : (ratOf a * ratOf b).abs ≤ (2 : Rat) ^ E) :
    (ratOf (mul32v a b) - ratOf a * ratOf b).abs ≤ (2 : Rat) ^ (E - 23) := by
  unfold ratOf; rw [fromBits_mul32v, SSE.mul_finite ha hb]; exact spec_finite_err_le hElo hEhi h _

private theorem add32v_bounded {a b : UInt32} {E : Int} (hElo : -149 ≤ E) (hEhi : E ≤ 127)
    (ha : isFiniteF32 a) (hb : isFiniteF32 b) (h : (ratOf a + ratOf b).abs ≤ (2 : Rat) ^ E) :
    isFiniteF32 (add32v a b) ∧ (ratOf (add32v a b)).abs ≤ (2 : Rat) ^ E := by
  unfold isFiniteF32 ratOf; rw [fromBits_add32v, SSE.add_finite ha hb]
  exact spec_finite_bounded (onGrid_two_zpow E hElo) (RatPow.two_zpow_pos E)
    (Rat.le_trans (RatPow.two_zpow_le_iff.mpr hEhi) f32_maxFiniteRat_ge_pow127) h _

private theorem add32v_err_le {a b : UInt32} {E : Int} (hElo : -126 ≤ E) (hEhi : E ≤ 126)
    (ha : isFiniteF32 a) (hb : isFiniteF32 b) (h : (ratOf a + ratOf b).abs ≤ (2 : Rat) ^ E) :
    (ratOf (add32v a b) - (ratOf a + ratOf b)).abs ≤ (2 : Rat) ^ (E - 23) := by
  unfold ratOf; rw [fromBits_add32v, SSE.add_finite ha hb]; exact spec_finite_err_le hElo hEhi h _

private theorem sub32v_bounded {a b : UInt32} {E : Int} (hElo : -149 ≤ E) (hEhi : E ≤ 127)
    (ha : isFiniteF32 a) (hb : isFiniteF32 b) (h : (ratOf a - ratOf b).abs ≤ (2 : Rat) ^ E) :
    isFiniteF32 (sub32v a b) ∧ (ratOf (sub32v a b)).abs ≤ (2 : Rat) ^ E := by
  unfold isFiniteF32 ratOf; rw [fromBits_sub32v, SSE.sub_finite ha hb]
  exact spec_finite_bounded (onGrid_two_zpow E hElo) (RatPow.two_zpow_pos E)
    (Rat.le_trans (RatPow.two_zpow_le_iff.mpr hEhi) f32_maxFiniteRat_ge_pow127) h _

private theorem sub32v_err_le {a b : UInt32} {E : Int} (hElo : -126 ≤ E) (hEhi : E ≤ 126)
    (ha : isFiniteF32 a) (hb : isFiniteF32 b) (h : (ratOf a - ratOf b).abs ≤ (2 : Rat) ^ E) :
    (ratOf (sub32v a b) - (ratOf a - ratOf b)).abs ≤ (2 : Rat) ^ (E - 23) := by
  unfold ratOf; rw [fromBits_sub32v, SSE.sub_finite ha hb]; exact spec_finite_err_le hElo hEhi h _

private theorem fma32v_bounded {x y z : UInt32} {E : Int} (hElo : -149 ≤ E) (hEhi : E ≤ 127)
    (hx : isFiniteF32 x) (hy : isFiniteF32 y) (hz : isFiniteF32 z)
    (h : (ratOf x * ratOf y + ratOf z).abs ≤ (2 : Rat) ^ E) :
    isFiniteF32 (fma32v x y z) ∧ (ratOf (fma32v x y z)).abs ≤ (2 : Rat) ^ E := by
  unfold isFiniteF32 ratOf; rw [fromBits_fma32v, SSE.fma_finite hx hy hz]
  exact spec_finite_bounded (onGrid_two_zpow E hElo) (RatPow.two_zpow_pos E)
    (Rat.le_trans (RatPow.two_zpow_le_iff.mpr hEhi) f32_maxFiniteRat_ge_pow127) h _

private theorem neg32_bounded {a : UInt32} {B : Rat}
    (ha : isFiniteF32 a) (hB : (ratOf a).abs ≤ B) :
    isFiniteF32 (neg32 a) ∧ (ratOf (neg32 a)).abs ≤ B := by
  have heq : fromBits32 (neg32 a) = IEEEFloat.Spec.neg Format.binary32 (fromBits32 a) := by
    simpa [toBits32_fromBits32] using neg32_eq_spec (fromBits32 a)
  unfold isFiniteF32 ratOf Bits.isFinite at *
  rw [heq, IEEEFloat.Spec.decode_neg]
  cases hd : decode (fromBits32 a) with
  | nan _ _ => simp [hd, Value.isFinite] at ha
  | inf _ => simp [hd, Value.isFinite] at ha
  | finite s be m =>
    rw [hd] at hB
    refine ⟨rfl, ?_⟩
    have hr : (Value.finite (!s) be m : Value Format.binary32).rat =
        -(Value.finite s be m : Value Format.binary32).rat := by
      unfold Value.rat Value.toRat? Value.sig Value.qexp
      cases s <;> simp [Value.signRat] <;> grind
    simpa [hr, Rat.abs_neg] using hB

/-- Order-isomorphism between positive finite `F32` bit patterns and rational magnitudes. -/
theorem f32_finite_and_rat_le_of_absBitsLe {u bound : UInt32}
    (hBoundNN : bound.toNat < 2 ^ 31) (hBoundFin : isFiniteF32 bound)
    (hle : absBitsLeF32 u bound) :
    isFiniteF32 u ∧ (ratOf u).abs ≤ ratOf bound := by
  have hModU : (u &&& 0x7FFF_FFFF).toNat = u.toNat % 2 ^ 31 := by
    rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod u.toNat 31
  have hNatLe : u.toNat % 2 ^ 31 ≤ bound.toNat := by
    have := UInt32.le_iff_toNat_le.mp hle; rwa [hModU] at this
  have hbeB_lt : (fromBits32 bound).bexp < 255 := by
    unfold isFiniteF32 Bits.isFinite at hBoundFin
    rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, f32_maxBExp] at hBoundFin
    split at hBoundFin
    · split at hBoundFin <;> simp [Value.isFinite] at hBoundFin
    · have := (fromBits32 bound).bexp_lt; change (fromBits32 bound).bexp < 2 ^ 8 at this; omega
  have hbeU : (fromBits32 u).bexp = (u.toNat / 2 ^ 23) % 2 ^ 8 := rfl
  have hfrU : (fromBits32 u).frac = u.toNat % 2 ^ 23 := rfl
  have hbeB : (fromBits32 bound).bexp = (bound.toNat / 2 ^ 23) % 2 ^ 8 := rfl
  have hfrB : (fromBits32 bound).frac = bound.toNat % 2 ^ 23 := rfl
  have hbeLe : (fromBits32 u).bexp ≤ (fromBits32 bound).bexp := by omega
  have hbeU_lt : (fromBits32 u).bexp < 255 := by omega
  have hFinU : isFiniteF32 u := by
    unfold isFiniteF32 Bits.isFinite
    rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, f32_maxBExp]
    have hne : (fromBits32 u).bexp ≠ 255 := by omega
    simp [hne, Value.isFinite]
  refine ⟨hFinU, ?_⟩
  have hSignB_false : (fromBits32 bound).sign = false := by
    change ((bound.toNat / 2 ^ 31 % 2 == 1) = false)
    have : bound.toNat / 2 ^ 31 = 0 := by omega
    rw [this]; rfl
  have hdU : decode (fromBits32 u) =
      .finite (fromBits32 u).sign (fromBits32 u).bexp (fromBits32 u).frac := by
    rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, f32_maxBExp]
    have hne : (fromBits32 u).bexp ≠ 255 := by omega
    simp [hne]
  have hdB : decode (fromBits32 bound) =
      .finite false (fromBits32 bound).bexp (fromBits32 bound).frac := by
    rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, f32_maxBExp, hSignB_false]
    have hne : (fromBits32 bound).bexp ≠ 255 := by omega
    simp [hne]
  unfold ratOf; rw [hdU, hdB]
  let beU := (fromBits32 u).bexp
  let frU := (fromBits32 u).frac
  let beB := (fromBits32 bound).bexp
  let frB := (fromBits32 bound).frac
  have hAbsU : (Value.finite (fromBits32 u).sign beU frU : Value Format.binary32).rat.abs =
      (((Value.finite (fromBits32 u).sign beU frU : Value Format.binary32).sig : Nat) : Rat) *
        (2 : Rat) ^ (Value.finite (fromBits32 u).sign beU frU : Value Format.binary32).qexp := by
    unfold Value.rat; rw [Value.toRat?_finite, Option.getD_some, Rat.mul_assoc]
    exact Grid.abs_signRat_mul _ (Grid.natMul_pow_nonneg _ _)
  have hValB : (Value.finite false beB frB : Value Format.binary32).rat =
      (((Value.finite false beB frB : Value Format.binary32).sig : Nat) : Rat) *
        (2 : Rat) ^ (Value.finite false beB frB : Value Format.binary32).qexp := by
    unfold Value.rat; rw [Value.toRat?_finite, Option.getD_some, Rat.mul_assoc]; simp [Value.signRat]
  change (Value.finite (fromBits32 u).sign beU frU : Value Format.binary32).rat.abs ≤
    (Value.finite false beB frB : Value Format.binary32).rat
  rw [hAbsU, hValB]; unfold Value.sig Value.qexp; rw [f32_fracBits, f32_bias]
  by_cases hEqBe : beU = beB
  · have hfrLe : frU ≤ frB := by omega
    rw [hEqBe, Grid.mul_pow_le_iff, Rat.natCast_le_natCast]; split <;> omega
  · have hbeB_ne0 : beB ≠ 0 := by omega
    simp only [hbeB_ne0, ↓reduceIte]
    apply rat_natMul_zpow_le (by omega)
    by_cases hbeU0 : beU = 0
    · simp only [hbeU0, ↓reduceIte]
      have h1 : 1 ≤ 2 ^ (((max beB 1 : Nat) : Int) - 127 - 23 - (((max 0 1 : Nat) : Int) - 127 - 23)).toNat :=
        Nat.one_le_two_pow
      calc frU ≤ (2 ^ 23 + frB) * 1 := by omega
        _ ≤ (2 ^ 23 + frB) * _ := Nat.mul_le_mul_left _ h1
    · simp only [hbeU0, ↓reduceIte]
      have h2 : 2 ≤ 2 ^ (((max beB 1 : Nat) : Int) - 127 - 23 - (((max beU 1 : Nat) : Int) - 127 - 23)).toNat := by
        simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ _ by omega)
      calc 2 ^ 23 + frU ≤ (2 ^ 23 + frB) * 2 := by omega
        _ ≤ (2 ^ 23 + frB) * _ := Nat.mul_le_mul_left _ h2

/-! ## Exact Bounds for `FastNN.ropeSinf` & `FastNN.ropeCosf` on `|θ| ≤ 65536.0f` -/

private theorem ratOf_finite_eq (u : UInt32) (s : Bool) (be m : Nat)
    (h : decode (fromBits32 u) = .finite s be m) :
    ratOf u = Value.signRat s * ((if be = 0 then m else 2 ^ 23 + m : Nat) : Rat) *
      (2 : Rat) ^ (((max be 1 : Nat) : Int) - 150) := by
  unfold ratOf; rw [h]; unfold Value.rat Value.toRat? Value.sig Value.qexp
  rw [f32_fracBits, f32_bias]; simp only [Option.getD_some]; congr 2; omega

private theorem ratOf_abs_le_zpow (u : UInt32) (s : Bool) (be m : Nat) (Q : Int)
    (h : decode (fromBits32 u) = .finite s be m)
    (hExp : ((max be 1 : Nat) : Int) - 150 ≤ Q)
    (hSig : (if be = 0 then m else 2 ^ 23 + m) ≤ 2 ^ (Q - (((max be 1 : Nat) : Int) - 150)).toNat) :
    (ratOf u).abs ≤ (2 : Rat) ^ Q := by
  rw [ratOf_finite_eq u s be m h, Rat.mul_assoc,
      Grid.abs_signRat_mul _ (Grid.natMul_pow_nonneg _ _)]
  have hle := rat_natMul_zpow_le (m := if be = 0 then m else 2 ^ 23 + m) (n := 1) hExp
    (by rwa [Nat.one_mul])
  rwa [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul] at hle

private theorem ratOf_pow2_eq (u : UInt32) (be : Nat) (E : Int)
    (h : decode (fromBits32 u) = .finite false be 0) (hbe : be ≠ 0) (hE : (be : Int) - 127 = E) :
    ratOf u = (2 : Rat) ^ E := by
  rw [ratOf_finite_eq u false be 0 h]
  have hmax : max be 1 = be := by omega
  have hsig : (if be = 0 then 0 else 2 ^ 23 + 0) = 2 ^ 23 := by simp [hbe]
  have hsign : Value.signRat false = 1 := rfl
  rw [hmax, hsig, hsign, Rat.one_mul]
  have hp23 : ((2 ^ 23 : Nat) : Rat) = (2 : Rat) ^ ((23 : Nat) : Int) := RatPow.natCast_two_pow 23
  rw [hp23, two_zpow_mul]; congr 1; omega

private theorem ratOf_ropeMaxAngle : ratOf ropeMaxAngleBits = (2 : Rat) ^ (16 : Int) :=
  ratOf_pow2_eq ropeMaxAngleBits 143 16 (by decide) (by decide) (by omega)
private theorem ratOf_ropeMaxInput : ratOf ropeMaxInputBits = (2 : Rat) ^ (100 : Int) :=
  ratOf_pow2_eq ropeMaxInputBits 227 100 (by decide) (by decide) (by omega)
private theorem ratOf_one : ratOf f32One = (2 : Rat) ^ (0 : Int) :=
  ratOf_pow2_eq f32One 127 0 (by decide) (by decide) (by omega)

private theorem ratOf_twoOverPi_eq : ratOf 0x3F22_F983 = ((10680707 : Nat) : Rat) * (2 : Rat) ^ (-24 : Int) := by
  rw [ratOf_finite_eq 0x3F22_F983 false 126 2292099 (by decide)]; simp [Value.signRat]
private theorem ratOf_pio2_1_eq : ratOf 0x3FC9_0000 = ((13172736 : Nat) : Rat) * (2 : Rat) ^ (-23 : Int) := by
  rw [ratOf_finite_eq 0x3FC9_0000 false 127 4784128 (by decide)]; simp [Value.signRat]
private theorem ratOf_pio2_2_eq : ratOf 0x39FD_A000 = ((16621568 : Nat) : Rat) * (2 : Rat) ^ (-35 : Int) := by
  rw [ratOf_finite_eq 0x39FD_A000 false 115 8232960 (by decide)]; simp [Value.signRat]

private theorem ratOf_twoOverPi_le : (ratOf 0x3F22_F983).abs ≤ (2 : Rat) ^ (0 : Int) :=
  ratOf_abs_le_zpow 0x3F22_F983 false 126 2292099 0 (by decide) (by omega) (by decide)
private theorem ratOf_pio2_1_le : (ratOf 0x3FC9_0000).abs ≤ (2 : Rat) ^ (1 : Int) :=
  ratOf_abs_le_zpow 0x3FC9_0000 false 127 4784128 1 (by decide) (by omega) (by decide)
private theorem ratOf_pio2_2_le : (ratOf 0x39FD_A000).abs ≤ (2 : Rat) ^ (-10 : Int) :=
  ratOf_abs_le_zpow 0x39FD_A000 false 115 8232960 (-10) (by decide) (by omega) (by decide)
private theorem ratOf_pio2_3_le : (ratOf 0x33A2_2169).abs ≤ (2 : Rat) ^ (-23 : Int) :=
  ratOf_abs_le_zpow 0x33A2_2169 false 103 2236777 (-23) (by decide) (by omega) (by decide)

private theorem ratOf_pio2_12_le : (ratOf 0x3FC9_0000 + ratOf 0x39FD_A000).abs ≤ (2 : Rat) ^ (1 : Int) := by
  rw [ratOf_pio2_1_eq, ratOf_pio2_2_eq]
  have h1 : (2 : Rat) ^ (-23 : Int) = ((4096 : Nat) : Rat) * (2 : Rat) ^ (-35 : Int) := by
    have := Grid.pow_shift (-35) (-23) (by omega); exact this
  rw [h1, ← Rat.mul_assoc, ← Rat.natCast_mul, ← Rat.add_mul, ← Rat.natCast_add,
      Rat.abs_of_nonneg (Grid.natMul_pow_nonneg _ _)]
  have hle := rat_natMul_zpow_le (m := 13172736 * 4096 + 16621568) (n := 1) (Q := -35) (Q' := 1) (by omega) (by decide)
  rwa [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul] at hle

private theorem ratOf_codyWaite_err :
    (1 - ratOf 0x3F22_F983 * (ratOf 0x3FC9_0000 + ratOf 0x39FD_A000)).abs ≤ (2 : Rat) ^ (-16 : Int) := by
  rw [ratOf_twoOverPi_eq, ratOf_pio2_1_eq, ratOf_pio2_2_eq]
  have h1 : (2 : Rat) ^ (-23 : Int) = ((4096 : Nat) : Rat) * (2 : Rat) ^ (-35 : Int) :=
    Grid.pow_shift (-35) (-23) (by omega)
  have h1s : (1 : Rat) = ((2 ^ 59 : Nat) : Rat) * (2 : Rat) ^ (-59 : Int) := by
    rw [RatPow.natCast_two_pow, two_zpow_mul]; rfl
  have hpow : (2 : Rat) ^ (-24 : Int) * (2 : Rat) ^ (-35 : Int) = (2 : Rat) ^ (-59 : Int) :=
    two_zpow_mul (-24) (-35)
  have hEq : (1 : Rat) - ((10680707 : Nat) : Rat) * (2 : Rat) ^ (-24 : Int) *
      (((13172736 : Nat) : Rat) * (2 : Rat) ^ (-23 : Int) +
       ((16621568 : Nat) : Rat) * (2 : Rat) ^ (-35 : Int)) =
      ((50962309120 : Nat) : Rat) * (2 : Rat) ^ (-59 : Int) := by
    rw [h1, ← Rat.mul_assoc, ← Rat.natCast_mul, ← Rat.add_mul, ← Rat.natCast_add]
    have hmul : ((10680707 : Nat) : Rat) * (2 : Rat) ^ (-24 : Int) *
        (((13172736 * 4096 + 16621568 : Nat) : Rat) * (2 : Rat) ^ (-35 : Int)) =
        ((10680707 * (13172736 * 4096 + 16621568) : Nat) : Rat) * (2 : Rat) ^ (-59 : Int) := by
      rw [Rat.natCast_mul, ← hpow]; grind
    rw [hmul, h1s]
    have hadd : 50962309120 + 10680707 * (13172736 * 4096 + 16621568) = 2 ^ 59 := by decide
    have hcast : ((50962309120 : Nat) : Rat) +
        ((10680707 * (13172736 * 4096 + 16621568) : Nat) : Rat) = ((2 ^ 59 : Nat) : Rat) := by
      rw [← Rat.natCast_add, hadd]
    grind
  rw [hEq, Rat.abs_of_nonneg (Grid.natMul_pow_nonneg _ _)]
  have hle := rat_natMul_zpow_le (m := 50962309120) (n := 1) (Q := -59) (Q' := -16) (by omega) (by decide)
  rwa [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul] at hle

private theorem ratOf_sinC9_le : (ratOf 0x3638_EF1D).abs ≤ (2 : Rat) ^ (-18 : Int) :=
  ratOf_abs_le_zpow 0x3638_EF1D false 108 3731229 (-18) (by decide) (by omega) (by decide)
private theorem ratOf_sinC7_le : (ratOf 0xB950_0D01).abs ≤ (2 : Rat) ^ (-12 : Int) :=
  ratOf_abs_le_zpow 0xB950_0D01 true 114 5246209 (-12) (by decide) (by omega) (by decide)
private theorem ratOf_sinC5_le : (ratOf 0x3C08_8889).abs ≤ (2 : Rat) ^ (-6 : Int) :=
  ratOf_abs_le_zpow 0x3C08_8889 false 120 559241 (-6) (by decide) (by omega) (by decide)
private theorem ratOf_sinC3_le : (ratOf 0xBE2A_AAAB).abs ≤ (2 : Rat) ^ (-2 : Int) :=
  ratOf_abs_le_zpow 0xBE2A_AAAB true 124 2796203 (-2) (by decide) (by omega) (by decide)

private theorem ratOf_cosC8_le : (ratOf 0x37D0_0D01).abs ≤ (2 : Rat) ^ (-15 : Int) :=
  ratOf_abs_le_zpow 0x37D0_0D01 false 111 5246209 (-15) (by decide) (by omega) (by decide)
private theorem ratOf_cosC6_le : (ratOf 0xBAB6_0B61).abs ≤ (2 : Rat) ^ (-9 : Int) :=
  ratOf_abs_le_zpow 0xBAB6_0B61 true 117 3541857 (-9) (by decide) (by omega) (by decide)
private theorem ratOf_cosC4_le : (ratOf 0x3D2A_AAAB).abs ≤ (2 : Rat) ^ (-4 : Int) :=
  ratOf_abs_le_zpow 0x3D2A_AAAB false 122 2796203 (-4) (by decide) (by omega) (by decide)
private theorem ratOf_cosC2_le : (ratOf 0xBF00_0000).abs ≤ (2 : Rat) ^ (-1 : Int) :=
  ratOf_abs_le_zpow 0xBF00_0000 true 126 0 (-1) (by decide) (by omega) (by decide)

private theorem ofInt32_exact_of_small {q : Int} (hq : q.natAbs ≤ 2 ^ 23) :
    isFiniteF32 (ofInt32 q).1 ∧ ratOf (ofInt32 q).1 = (q : Rat) := by
  have hrep : Representable Format.binary32 (q : Rat) :=
    representable_int_of_natAbs_le_two_pow f32_wf (by decide) (by rw [f32_p]; omega)
  have hbits : fromBits32 (ofInt32 q).1 =
      (IEEEFloat.Spec.finite Format.binary32 .nearestEven (q : Rat) false).1 := by
    unfold ofInt32 constsF32
    have h1 := congrArg Prod.fst (X86Float.Fast.ofIntU_eq good_f32 .nearestEven q)
    rw [IEEEFloat.Ref.ofInt_eq_spec, SSE.ofInt_eq_finite] at h1
    apply BitVec.eq_of_toNat_eq
    have h1' : (X86Float.Fast.ofIntU Format.binary32 (IEEEFloat.Fast.Consts.of Format.binary32)
        .nearestEven q).1.toNat % 2 ^ 32 =
        (IEEEFloat.Spec.finite Format.binary32 .nearestEven (q : Rat) false).1.toNat := by
      have htn := congrArg BitVec.toNat h1
      rw [BitVec.toNat_ofNat] at htn
      have hw : 2 ^ Format.binary32.width = 2 ^ 32 := rfl
      rwa [hw] at htn
    change ((X86Float.Fast.ofIntU Format.binary32 (IEEEFloat.Fast.Consts.of Format.binary32)
        .nearestEven q).1.toUInt32).toNat = _
    rw [UInt64.toNat_toUInt32]
    exact h1'
  unfold isFiniteF32 ratOf; rw [hbits]; unfold IEEEFloat.Spec.finite
  by_cases hq0 : (q : Rat) = 0
  · simp only [hq0, ↓reduceIte]
    rw [decode_encode (zero_valid_f32 false)]
    exact ⟨rfl, by unfold Value.rat Value.zero Value.toRat? Value.sig Value.signRat; simp⟩
  · simp only [hq0, ↓reduceIte]
    obtain ⟨be, m, h1, h2, h3, -⟩ := round_of_representable f32_wf .nearestEven hrep hq0
    have hd : decode (roundBits Format.binary32 .nearestEven (q : Rat)).1 =
        .finite (decide ((q : Rat) < 0)) be m := by
      rw [roundBits_def]; dsimp only; rw [h1, decode_encode h2]
    refine ⟨by unfold Bits.isFinite; rw [hd]; rfl, ?_⟩
    rw [hd]; unfold Value.rat; rw [← h1, h3]; rfl

private theorem truncate_diff_le_one (v : Value Format.binary32) (hv : v.isFinite = true) :
    ((IEEEFloat.Spec.truncate Format.binary32 v : Rat) - v.rat).abs ≤ (2 : Rat) ^ (0 : Int) := by
  unfold IEEEFloat.Spec.truncate
  cases v with
  | inf _ => simp [Value.isFinite] at hv
  | nan _ _ => simp [Value.isFinite] at hv
  | finite s be m =>
    cases s
    · simp only [Value.sign, Bool.false_eq_true, ↓reduceIte]
      have hf1 := Rat.floor_le (Value.finite false be m : Value Format.binary32).rat
      have hf2 := Rat.lt_floor_add_one (Value.finite false be m : Value Format.binary32).rat
      exact rat_abs_le_iff.mpr ⟨by grind, by grind⟩
    · simp only [Value.sign, ↓reduceIte, Rat.intCast_neg]
      have hf1 := Rat.floor_le (-(Value.finite true be m : Value Format.binary32).rat)
      have hf2 := Rat.lt_floor_add_one (-(Value.finite true be m : Value Format.binary32).rat)
      exact rat_abs_le_iff.mpr ⟨by grind, by grind⟩

private theorem sign_mask_cases_32 (x : UInt32) :
    x &&& 0x8000_0000 = 0 ∨ x &&& 0x8000_0000 = 0x8000_0000 := by
  have hlt : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have htb : ∀ i, (x.toNat &&& 0x8000_0000).testBit i =
      (if x.toNat / 2 ^ 31 = 0 then (0 : Nat) else 0x8000_0000).testBit i := by
    intro i; rw [Nat.testBit_and]
    by_cases hi : i = 31
    · subst hi
      have hdiv : x.toNat / 2 ^ 31 = 0 ∨ x.toNat / 2 ^ 31 = 1 := by omega
      have hx31 : x.toNat.testBit 31 = decide (x.toNat / 2 ^ 31 = 1) := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        rcases hdiv with h | h <;> rw [h] <;> decide
      rcases hdiv with h | h <;> simp [h, hx31] <;> decide
    · have h0 : (0x8000_0000 : Nat).testBit i = false := by
        change (2 ^ 31 : Nat).testBit i = false
        rw [Nat.testBit_two_pow]; simp [Ne.symm hi]
      split <;> simp [h0]
  have hEq := Nat.eq_of_testBit_eq htb
  by_cases h0 : x.toNat / 2 ^ 31 = 0
  · left; apply UInt32.toNat_inj.mp; change x.toNat &&& 0x8000_0000 = 0; rw [hEq]; simp [h0]
  · right; apply UInt32.toNat_inj.mp; change x.toNat &&& 0x8000_0000 = 0x8000_0000; rw [hEq]; simp [h0]

private theorem rintfToInt_spec {x : UInt32} (hxFin : isFiniteF32 x)
    (hxLe : (ratOf x).abs ≤ (2 : Rat) ^ (17 : Int)) :
    let q := rintfToInt x
    ((q : Rat) - ratOf x).abs ≤ (2 : Rat) ^ (1 : Int) ∧ q.natAbs ≤ 2 ^ 18 := by
  unfold rintfToInt
  let bias := 0x3F00_0000 ||| (x &&& 0x8000_0000)
  have hBias : isFiniteF32 bias ∧ (ratOf bias).abs ≤ (2 : Rat) ^ (-1 : Int) := by
    rcases sign_mask_cases_32 x with h0 | h1
    · have hbEq : bias = 0x3F00_0000 := by simp [bias, h0]
      rw [hbEq]; exact ⟨by decide, ratOf_abs_le_zpow 0x3F00_0000 false 126 0 (-1) (by decide) (by omega) (by decide)⟩
    · have hbEq : bias = 0xBF00_0000 := by simp [bias, h1]
      rw [hbEq]; exact ⟨by decide, ratOf_abs_le_zpow 0xBF00_0000 true 126 0 (-1) (by decide) (by omega) (by decide)⟩
  have hSumLe : (ratOf x + ratOf bias).abs ≤ (2 : Rat) ^ (18 : Int) :=
    Rat.le_trans (rat_abs_add_le _ _)
      (Rat.le_trans (rat_add_le_add hxLe hBias.2) (rat_zpow_add_le (by omega) (by omega) (by decide)))
  have ⟨hShFin, _⟩ := add32v_bounded (E := 18) (by omega) (by omega) hxFin hBias.1 hSumLe
  have hShErr := add32v_err_le (E := 18) (by omega) (by omega) hxFin hBias.1 hSumLe
  let shifted := add32v x bias
  let t : Int := IEEEFloat.Spec.truncate Format.binary32 (decode (fromBits32 shifted))
  have htDiff : ((t : Rat) - ratOf shifted).abs ≤ (2 : Rat) ^ (0 : Int) :=
    truncate_diff_le_one (decode (fromBits32 shifted)) hShFin
  have htDiffX : ((t : Rat) - ratOf x).abs ≤ (2 : Rat) ^ (1 : Int) := by
    have htri1 := rat_abs_add_le ((t : Rat) - ratOf shifted) (ratOf shifted - (ratOf x + ratOf bias))
    have htri2 := rat_abs_add_le ((t : Rat) - (ratOf x + ratOf bias)) (ratOf bias)
    have h1 : (t : Rat) - ratOf shifted + (ratOf shifted - (ratOf x + ratOf bias)) =
        (t : Rat) - (ratOf x + ratOf bias) := by grind
    have h2 : (t : Rat) - (ratOf x + ratOf bias) + ratOf bias = (t : Rat) - ratOf x := by grind
    rw [h1] at htri1; rw [h2] at htri2
    have hErrBias := rat_zpow_add_le (a := (18 : Int) - 23) (b := -1) (c := 0) (by omega) (by omega) (by decide)
    have hSum2 := rat_zpow_add_le (a := 0) (b := 0) (c := 1) (by omega) (by omega) (by decide)
    have hbi := hBias.2; grind
  have htAbs : (t : Rat).abs ≤ (2 : Rat) ^ (18 : Int) := by
    have htri := rat_abs_add_le ((t : Rat) - ratOf x) (ratOf x)
    have heq : (t : Rat) - ratOf x + ratOf x = (t : Rat) := by grind
    rw [heq] at htri
    have hnum := rat_zpow_add_le (a := 1) (b := 17) (c := 18) (by omega) (by omega) (by decide)
    grind
  have htNatAbs : t.natAbs ≤ 2 ^ 18 := by
    rw [Grid.abs_intCast] at htAbs
    have hp : ((2 ^ 18 : Nat) : Rat) = (2 : Rat) ^ (18 : Int) := RatPow.natCast_two_pow 18
    rw [← hp] at htAbs; exact Rat.natCast_le_natCast.mp htAbs
  have hInRange : -(2 ^ 63 : Int) ≤ t ∧ t ≤ 2 ^ 63 - 1 := by omega
  have hToInt : IEEEFloat.Spec.toInt? Format.binary32 (-(2 ^ 63 : Int)) (2 ^ 63 - 1)
      (fromBits32 shifted) = some t := by
    unfold IEEEFloat.Spec.toInt?
    have hShFin' : (decode (fromBits32 shifted)).isFinite = true := hShFin
    cases hd : decode (fromBits32 shifted) with
    | inf _ => rw [hd] at hShFin'; simp [Value.isFinite] at hShFin'
    | nan _ _ => rw [hd] at hShFin'; simp [Value.isFinite] at hShFin'
    | finite s be m =>
      have htEq : IEEEFloat.Spec.truncate Format.binary32 (Value.finite s be m) = t := by
        simp [t, hd]
      rw [htEq]; simp only [hInRange, and_self, ↓reduceIte]
  have hcvtt := (toInt64Exact32_in_range (fromBits32 shifted) t hToInt).1
  simp only [toBits32_fromBits32] at hcvtt
  have hBitToInt : (toInt64Exact32 shifted).1.toBitVec.toInt = t := by
    rw [hcvtt]
    have hlt : (BitVec.ofInt 64 t).toNat < 2 ^ 64 := (BitVec.ofInt 64 t).isLt
    have hbv : (BitVec.ofInt 64 t).toNat.toUInt64.toBitVec = BitVec.ofInt 64 t := by
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofInt 64 t).toNat % 2 ^ 64 = (BitVec.ofInt 64 t).toNat
      exact Nat.mod_eq_of_lt hlt
    rw [hbv, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  dsimp only
  change (((toInt64Exact32 shifted).1.toBitVec.toInt : Rat) - ratOf x).abs ≤ (2 : Rat) ^ (1 : Int) ∧
    (toInt64Exact32 shifted).1.toBitVec.toInt.natAbs ≤ 2 ^ 18
  rw [hBitToInt]
  exact ⟨htDiffX, htNatAbs⟩

private theorem fma_pow_step {a b c : UInt32} {Ea Eb Ec Eout : Int}
    (ha : isFiniteF32 a) (hb : isFiniteF32 b) (hc : isFiniteF32 c)
    (hEa : (ratOf a).abs ≤ (2 : Rat) ^ Ea)
    (hEb : (ratOf b).abs ≤ (2 : Rat) ^ Eb)
    (hEc : (ratOf c).abs ≤ (2 : Rat) ^ Ec)
    (hLo : -149 ≤ Eout) (hHi : Eout ≤ 127)
    (h1 : Ea + Eb ≤ Eout) (h2 : Ec ≤ Eout)
    (hNat : 2 ^ (Ea + Eb - min (Ea + Eb) Ec).toNat + 2 ^ (Ec - min (Ea + Eb) Ec).toNat ≤
            2 ^ (Eout - min (Ea + Eb) Ec).toNat) :
    isFiniteF32 (fma32v a b c) ∧ (ratOf (fma32v a b c)).abs ≤ (2 : Rat) ^ Eout := by
  apply fma32v_bounded hLo hHi ha hb hc
  have htri := rat_abs_add_le (ratOf a * ratOf b) (ratOf c)
  rw [rat_abs_mul] at htri
  have hmul := rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg hEa hEb
  rw [two_zpow_mul] at hmul
  exact Rat.le_trans htri (Rat.le_trans (rat_add_le_add hmul hEc) (rat_zpow_add_le h1 h2 hNat))

/-- **Bounded-Angle `ropeSinf` & `ropeCosf` Finiteness (`rope_sinCos_finite_of_inDomain`):**
Whenever `|θ| ≤ 65536.0f` (`ropeAngleInDomain theta = true`), BOTH `ropeSinf theta` and
`ropeCosf theta` are strictly finite (`¬isNaN`, `¬isInf`) and bounded in magnitude by `2^22`. -/
theorem rope_sinCos_finite_of_inDomain (theta : UInt32) (hDom : ropeAngleInDomain theta = true) :
    isFiniteF32 (ropeSinf theta) ∧ (ratOf (ropeSinf theta)).abs ≤ (2 : Rat) ^ (22 : Int) ∧
    isFiniteF32 (ropeCosf theta) ∧ (ratOf (ropeCosf theta)).abs ≤ (2 : Rat) ^ (22 : Int) := by
  have hLeBits : absBitsLeF32 theta ropeMaxAngleBits := of_decide_eq_true hDom
  have ⟨hThetaFin, hThetaPow16⟩ := f32_finite_and_rat_le_of_absBitsLe (by decide) (by decide) hLeBits
  rw [ratOf_ropeMaxAngle] at hThetaPow16
  let twoOverPi : UInt32 := 0x3F22_F983
  have hProdAbs : (ratOf theta * ratOf twoOverPi).abs ≤ (2 : Rat) ^ (16 : Int) := by
    rw [rat_abs_mul]
    have := rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg hThetaPow16 ratOf_twoOverPi_le
    rwa [two_zpow_mul] at this
  have ⟨hProdFin, hProdLe16⟩ := mul32v_bounded (E := 16) (by omega) (by omega) hThetaFin (by decide) hProdAbs
  have hProdErr := mul32v_err_le (E := 16) (by omega) (by omega) hThetaFin (by decide) hProdAbs
  let prod := mul32v theta twoOverPi
  have ⟨hqDiffProd, hqNatAbs⟩ := rintfToInt_spec hProdFin
    (Rat.le_trans hProdLe16 (RatPow.two_zpow_le_iff.mpr (by omega)))
  let q := rintfToInt prod
  have hqNatAbs' : q.natAbs ≤ 2 ^ 18 := hqNatAbs
  have ⟨hqfFin, hqfRat⟩ := ofInt32_exact_of_small (q := q) (by omega)
  let qf := (ofInt32 q).1
  have hqAbs18 : (ratOf qf).abs ≤ (2 : Rat) ^ (18 : Int) := by
    rw [hqfRat, Grid.abs_intCast]
    have hp : ((2 ^ 18 : Nat) : Rat) = (2 : Rat) ^ (18 : Int) := RatPow.natCast_two_pow 18
    rw [← hp]; exact Rat.natCast_le_natCast.mpr hqNatAbs
  have hqDiffExact : ((q : Rat) - ratOf theta * ratOf twoOverPi).abs ≤ (2 : Rat) ^ (2 : Int) := by
    have htri := rat_abs_add_le ((q : Rat) - ratOf prod) (ratOf prod - ratOf theta * ratOf twoOverPi)
    have heq : (q : Rat) - ratOf prod + (ratOf prod - ratOf theta * ratOf twoOverPi) =
        (q : Rat) - ratOf theta * ratOf twoOverPi := by grind
    rw [heq] at htri
    exact Rat.le_trans htri (Rat.le_trans (rat_add_le_add hqDiffProd hProdErr)
      (rat_zpow_add_le (by omega) (by omega) (by decide)))
  let pio2_1 : UInt32 := 0x3FC9_0000
  let pio2_2 : UInt32 := 0x39FD_A000
  let pio2_3 : UInt32 := 0x33A2_2169
  have hqP1Abs : (ratOf qf * ratOf pio2_1).abs ≤ (2 : Rat) ^ (19 : Int) := by
    rw [rat_abs_mul]
    have := rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg hqAbs18 ratOf_pio2_1_le
    rwa [two_zpow_mul] at this
  have ⟨hP1Fin, hP1Le⟩ := mul32v_bounded (E := 19) (by omega) (by omega) hqfFin (by decide) hqP1Abs
  have hP1Err := mul32v_err_le (E := 19) (by omega) (by omega) hqfFin (by decide) hqP1Abs
  have hR1DiffAbs : (ratOf theta - ratOf (mul32v qf pio2_1)).abs ≤ (2 : Rat) ^ (20 : Int) :=
    Rat.le_trans (rat_abs_sub_le _ _)
      (Rat.le_trans (rat_add_le_add hThetaPow16 hP1Le) (rat_zpow_add_le (by omega) (by omega) (by decide)))
  have ⟨hR1Fin, _⟩ := sub32v_bounded (E := 20) (by omega) (by omega) hThetaFin hP1Fin hR1DiffAbs
  have hR1Err := sub32v_err_le (E := 20) (by omega) (by omega) hThetaFin hP1Fin hR1DiffAbs
  have hqP2Abs : (ratOf qf * ratOf pio2_2).abs ≤ (2 : Rat) ^ (8 : Int) := by
    rw [rat_abs_mul]
    have := rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg hqAbs18 ratOf_pio2_2_le
    rwa [two_zpow_mul] at this
  have ⟨hP2Fin, _⟩ := mul32v_bounded (E := 8) (by omega) (by omega) hqfFin (by decide) hqP2Abs
  have hP2Err := mul32v_err_le (E := 8) (by omega) (by omega) hqfFin (by decide) hqP2Abs
  have hExactRem : (ratOf theta - (q : Rat) * (ratOf pio2_1 + ratOf pio2_2)).abs ≤
      (2 : Rat) ^ (0 : Int) + (2 : Rat) ^ (3 : Int) := by
    have hid : ratOf theta - (q : Rat) * (ratOf pio2_1 + ratOf pio2_2) =
        ratOf theta * (1 - ratOf twoOverPi * (ratOf pio2_1 + ratOf pio2_2)) -
        ((q : Rat) - ratOf theta * ratOf twoOverPi) * (ratOf pio2_1 + ratOf pio2_2) := by grind
    rw [hid]
    have ht1 : (ratOf theta * (1 - ratOf twoOverPi * (ratOf pio2_1 + ratOf pio2_2))).abs ≤ (2 : Rat) ^ (0 : Int) := by
      rw [rat_abs_mul]
      have := rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg hThetaPow16 ratOf_codyWaite_err
      rwa [two_zpow_mul] at this
    have ht2 : (((q : Rat) - ratOf theta * ratOf twoOverPi) * (ratOf pio2_1 + ratOf pio2_2)).abs ≤ (2 : Rat) ^ (3 : Int) := by
      rw [rat_abs_mul]
      have := rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg hqDiffExact ratOf_pio2_12_le
      rwa [two_zpow_mul] at this
    exact Rat.le_trans (rat_abs_sub_le _ _) (rat_add_le_add ht1 ht2)
  let r1 := sub32v theta (mul32v qf pio2_1)
  have hR2_10 : (ratOf r1 - ratOf (mul32v qf pio2_2)).abs ≤ (2 : Rat) ^ (1 : Int) + (2 : Rat) ^ (3 : Int) := by
    have hid : ratOf r1 - ratOf (mul32v qf pio2_2) =
        (ratOf theta - (q : Rat) * (ratOf pio2_1 + ratOf pio2_2)) +
        (ratOf r1 - (ratOf theta - ratOf (mul32v qf pio2_1))) -
        (ratOf (mul32v qf pio2_1) - ratOf qf * ratOf pio2_1) -
        (ratOf (mul32v qf pio2_2) - ratOf qf * ratOf pio2_2) := by rw [hqfRat]; grind
    rw [hid]
    have h1 := rat_abs_sub_le
      ((ratOf theta - (q : Rat) * (ratOf pio2_1 + ratOf pio2_2)) +
        (ratOf r1 - (ratOf theta - ratOf (mul32v qf pio2_1))) -
        (ratOf (mul32v qf pio2_1) - ratOf qf * ratOf pio2_1))
      (ratOf (mul32v qf pio2_2) - ratOf qf * ratOf pio2_2)
    have h2 := rat_abs_sub_le
      ((ratOf theta - (q : Rat) * (ratOf pio2_1 + ratOf pio2_2)) +
        (ratOf r1 - (ratOf theta - ratOf (mul32v qf pio2_1))))
      (ratOf (mul32v qf pio2_1) - ratOf qf * ratOf pio2_1)
    have h3 := rat_abs_add_le (ratOf theta - (q : Rat) * (ratOf pio2_1 + ratOf pio2_2))
      (ratOf r1 - (ratOf theta - ratOf (mul32v qf pio2_1)))
    have hErr1 := rat_zpow_add_le (a := (20 : Int) - 23) (b := (19 : Int) - 23) (c := -2) (by omega) (by omega) (by decide)
    have hErr2 := rat_zpow_add_le (a := -2) (b := (8 : Int) - 23) (c := 0) (by omega) (by omega) (by decide)
    have hTot1 := rat_zpow_add_le (a := 0) (b := 0) (c := 1) (by omega) (by omega) (by decide)
    grind
  have hR2DiffAbs : (ratOf r1 - ratOf (mul32v qf pio2_2)).abs ≤ (2 : Rat) ^ (4 : Int) :=
    Rat.le_trans hR2_10 (rat_zpow_add_le (by omega) (by omega) (by decide))
  have ⟨hR2Fin, _⟩ := sub32v_bounded (E := 4) (by omega) (by omega) hR1Fin hP2Fin hR2DiffAbs
  have hR2Err := sub32v_err_le (E := 4) (by omega) (by omega) hR1Fin hP2Fin hR2DiffAbs
  have hqP3Abs : (ratOf qf * ratOf pio2_3).abs ≤ (2 : Rat) ^ (-5 : Int) := by
    rw [rat_abs_mul]
    have := rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg hqAbs18 ratOf_pio2_3_le
    rwa [two_zpow_mul] at this
  have ⟨hP3Fin, hP3Le⟩ := mul32v_bounded (E := -5) (by omega) (by omega) hqfFin (by decide) hqP3Abs
  let r2 := sub32v r1 (mul32v qf pio2_2)
  have hRDiff16 : (ratOf r2 - ratOf (mul32v qf pio2_3)).abs ≤ (2 : Rat) ^ (4 : Int) := by
    have htri := rat_abs_sub_le (ratOf r2) (ratOf (mul32v qf pio2_3))
    have htri2 := rat_abs_add_le (ratOf r2 - (ratOf r1 - ratOf (mul32v qf pio2_2)))
      (ratOf r1 - ratOf (mul32v qf pio2_2))
    have heq : ratOf r2 - (ratOf r1 - ratOf (mul32v qf pio2_2)) +
        (ratOf r1 - ratOf (mul32v qf pio2_2)) = ratOf r2 := by grind
    rw [heq] at htri2
    have hSmall := rat_zpow_add_le (a := (4 : Int) - 23) (b := -5) (c := 0) (by omega) (by omega) (by decide)
    have hMid := rat_zpow_add_le (a := 1) (b := 0) (c := 2) (by omega) (by omega) (by decide)
    have hTop := rat_zpow_add_le (a := 2) (b := 3) (c := 4) (by omega) (by omega) (by decide)
    grind
  have ⟨hRFin, hRLe⟩ := sub32v_bounded (E := 4) (by omega) (by omega) hR2Fin hP3Fin hRDiff16
  let r := sub32v r2 (mul32v qf pio2_3)
  have hR2SqAbs : (ratOf r * ratOf r).abs ≤ (2 : Rat) ^ (8 : Int) := by
    rw [rat_abs_mul]
    have := rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg hRLe hRLe
    rwa [two_zpow_mul] at this
  have ⟨hR2SqFin, hR2SqLe⟩ := mul32v_bounded (E := 8) (by omega) (by omega) hRFin hRFin hR2SqAbs
  let r2sq := mul32v r r
  have hR3Abs : (ratOf r2sq * ratOf r).abs ≤ (2 : Rat) ^ (12 : Int) := by
    rw [rat_abs_mul]
    have := rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg hR2SqLe hRLe
    rwa [two_zpow_mul] at this
  have ⟨hR3Fin, hR3Le⟩ := mul32v_bounded (E := 12) (by omega) (by omega) hR2SqFin hRFin hR3Abs
  have ⟨hs1Fin, hs1Le⟩ := fma_pow_step hR2SqFin (by decide) (by decide) hR2SqLe ratOf_sinC9_le ratOf_sinC7_le
    (Eout := -9) (by omega) (by omega) (by omega) (by omega) (by decide)
  have ⟨hs2Fin, hs2Le⟩ := fma_pow_step hR2SqFin hs1Fin (by decide) hR2SqLe hs1Le ratOf_sinC5_le
    (Eout := 0) (by omega) (by omega) (by omega) (by omega) (by decide)
  have ⟨hs3Fin, hs3Le⟩ := fma_pow_step hR2SqFin hs2Fin (by decide) hR2SqLe hs2Le ratOf_sinC3_le
    (Eout := 9) (by omega) (by omega) (by omega) (by omega) (by decide)
  have ⟨hSinFin, hSinLe⟩ := fma_pow_step hR3Fin hs3Fin hRFin hR3Le hs3Le hRLe
    (Eout := 22) (by omega) (by omega) (by omega) (by omega) (by decide)
  have ⟨hc1Fin, hc1Le⟩ := fma_pow_step hR2SqFin (by decide) (by decide) hR2SqLe ratOf_cosC8_le ratOf_cosC6_le
    (Eout := -6) (by omega) (by omega) (by omega) (by omega) (by decide)
  have ⟨hc2Fin, hc2Le⟩ := fma_pow_step hR2SqFin hc1Fin (by decide) hR2SqLe hc1Le ratOf_cosC4_le
    (Eout := 3) (by omega) (by omega) (by omega) (by omega) (by decide)
  have ⟨hc3Fin, hc3Le⟩ := fma_pow_step hR2SqFin hc2Fin (by decide) hR2SqLe hc2Le ratOf_cosC2_le
    (Eout := 12) (by omega) (by omega) (by omega) (by omega) (by decide)
  have hOneAbs : (ratOf 0x3F80_0000).abs ≤ (2 : Rat) ^ (0 : Int) :=
    ratOf_abs_le_zpow 0x3F80_0000 false 127 0 0 (by decide) (by omega) (by decide)
  have ⟨hCosFin, hCosLe⟩ := fma_pow_step hR2SqFin hc3Fin (by decide) hR2SqLe hc3Le hOneAbs
    (Eout := 22) (by omega) (by omega) (by omega) (by omega) (by decide)
  have hNotGt : ¬ ((theta &&& 0x7FFF_FFFF) > IxFP.Transcendental.ropeMaxAngleBits) := by
    intro hgt
    have h1 : (theta &&& 0x7FFF_FFFF).toNat ≤ IxFP.Transcendental.ropeMaxAngleBits.toNat :=
      UInt32.le_iff_toNat_le.mp hLeBits
    have h2 := UInt32.lt_iff_toNat_lt.mp hgt
    omega
  have hRedEq : ropeReduce theta = ((q.emod 4).toNat, r) := rfl
  unfold ropeSinf ropeCosf
  simp only [hNotGt, ↓reduceIte, hRedEq]
  have hSinNeg := neg32_bounded hSinFin hSinLe
  have hCosNeg := neg32_bounded hCosFin hCosLe
  generalize (q.emod 4).toNat = quad
  match quad with
  | 0 => exact ⟨hSinFin, hSinLe, hCosFin, hCosLe⟩
  | 1 => exact ⟨hCosFin, hCosLe, hSinNeg.1, hSinNeg.2⟩
  | 2 => exact ⟨hSinNeg.1, hSinNeg.2, hCosNeg.1, hCosNeg.2⟩
  | _ + 3 => exact ⟨hCosNeg.1, hCosNeg.2, hSinFin, hSinLe⟩

/-- For `pos ≤ 65536` and `|invFreq| ≤ 1.0f`, `ropeAngleF32 pos invFreq` satisfies
the `|θ| ≤ 65536.0f` Cody–Waite domain guard (`ropeAngleInDomain`). -/
theorem rope_angle_inDomain_of_pos_freq (pos : Nat) (invFreq : UInt32)
    (hPos : pos ≤ ropeMaxPos) (hFreq : absBitsLeF32 invFreq f32One) :
    ropeAngleInDomain (ropeAngleF32 pos invFreq) = true := by
  have ⟨hFreqFin, hFreqRat⟩ := f32_finite_and_rat_le_of_absBitsLe (by decide) (by decide) hFreq
  rw [ratOf_one] at hFreqRat
  have ⟨hPosFin, hPosRat⟩ := ofInt32_exact_of_small (q := Int.ofNat pos)
    (by change pos ≤ 2 ^ 23; unfold ropeMaxPos at hPos; omega)
  have hPosAbs : (ratOf (ofInt32 (Int.ofNat pos)).1).abs ≤ (2 : Rat) ^ (16 : Int) := by
    rw [hPosRat, Grid.abs_intCast]
    have hp : ((65536 : Nat) : Rat) = (2 : Rat) ^ (16 : Int) := RatPow.natCast_two_pow 16
    rw [← hp]; exact Rat.natCast_le_natCast.mpr hPos
  have hProdAbs : (ratOf (ofInt32 (Int.ofNat pos)).1 * ratOf invFreq).abs ≤ (2 : Rat) ^ (16 : Int) := by
    rw [rat_abs_mul]
    have := rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg hPosAbs hFreqRat
    rwa [two_zpow_mul] at this
  have ⟨hAngFin, hAngRat⟩ := mul32v_bounded (E := 16) (by omega) (by omega) hPosFin hFreqFin hProdAbs
  let ang := ropeAngleF32 pos invFreq
  have hAngFin' : isFiniteF32 ang := hAngFin
  have hAngRat' : (ratOf ang).abs ≤ (2 : Rat) ^ (16 : Int) := hAngRat
  unfold ropeAngleInDomain IxFP.Transcendental.ropeMaxAngleBits
  simp only [decide_eq_true_eq]
  apply UInt32.le_iff_toNat_le.mpr
  have hMod : (ang &&& 0x7FFF_FFFF).toNat = ang.toNat % 2 ^ 31 := by
    rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod ang.toNat 31
  rw [hMod]
  have hSplit : ang.toNat % 2 ^ 31 =
      ((ang.toNat / 2 ^ 23) % 2 ^ 8) * 2 ^ 23 + ang.toNat % 2 ^ 23 := by omega
  rw [hSplit]
  have hbeLt : (fromBits32 ang).bexp < 255 := by
    unfold isFiniteF32 Bits.isFinite at hAngFin'
    rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, f32_maxBExp] at hAngFin'
    split at hAngFin'
    · split at hAngFin' <;> simp [Value.isFinite] at hAngFin'
    · have := (fromBits32 ang).bexp_lt; change (fromBits32 ang).bexp < 2 ^ 8 at this; omega
  have hd : decode (fromBits32 ang) =
      .finite (fromBits32 ang).sign (fromBits32 ang).bexp (fromBits32 ang).frac := by
    rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, f32_maxBExp]
    have hne : (fromBits32 ang).bexp ≠ 255 := by omega
    simp [hne]
  have hbe : (fromBits32 ang).bexp = (ang.toNat / 2 ^ 23) % 2 ^ 8 := rfl
  have hfr : (fromBits32 ang).frac = ang.toNat % 2 ^ 23 := rfl
  have hfrLt : (fromBits32 ang).frac < 2 ^ 23 := Nat.mod_lt _ (by decide)
  change (fromBits32 ang).bexp * 2 ^ 23 + (fromBits32 ang).frac ≤ 143 * 2 ^ 23
  by_cases hlt143 : (fromBits32 ang).bexp < 143
  · omega
  · have hge143 : 143 ≤ (fromBits32 ang).bexp := by omega
    have hAbsEq : (ratOf ang).abs =
        ((2 ^ 23 + (fromBits32 ang).frac : Nat) : Rat) *
          (2 : Rat) ^ (((fromBits32 ang).bexp : Int) - 150) := by
      rw [ratOf_finite_eq ang _ _ _ hd, Rat.mul_assoc,
          Grid.abs_signRat_mul _ (Grid.natMul_pow_nonneg _ _)]
      have hne0 : (fromBits32 ang).bexp ≠ 0 := by omega
      have hmax : max (fromBits32 ang).bexp 1 = (fromBits32 ang).bexp := by omega
      simp [hne0, hmax]
    rw [hAbsEq] at hAngRat'
    by_cases heq143 : (fromBits32 ang).bexp = 143
    · rw [heq143] at hAngRat' ⊢
      have hpow : (2 : Rat) ^ (16 : Int) = ((2 ^ 23 : Nat) : Rat) * (2 : Rat) ^ (((143 : Nat) : Int) - 150) := by
        have hp23 : ((2 ^ 23 : Nat) : Rat) = (2 : Rat) ^ (23 : Int) := RatPow.natCast_two_pow 23
        rw [hp23, two_zpow_mul]; rfl
      rw [hpow, Grid.mul_pow_le_iff, Rat.natCast_le_natCast] at hAngRat'
      omega
    · exfalso
      have hgt143 : 144 ≤ (fromBits32 ang).bexp := by omega
      have h1 : (2 : Rat) ^ (17 : Int) ≤
          ((2 ^ 23 + (fromBits32 ang).frac : Nat) : Rat) *
            (2 : Rat) ^ (((fromBits32 ang).bexp : Int) - 150) := by
        have hp1 : (2 : Rat) ^ (17 : Int) = ((2 ^ 23 : Nat) : Rat) * (2 : Rat) ^ ((144 : Int) - 150) := by
          rw [RatPow.natCast_two_pow, two_zpow_mul]; rfl
        rw [hp1]
        exact rat_mul_le_mul_nonneg Rat.natCast_nonneg (RatPow.two_zpow_nonneg _)
          (Rat.natCast_le_natCast.mpr (by omega))
          (RatPow.two_zpow_le_iff.mpr (by omega))
      have h2 : (2 : Rat) ^ (16 : Int) < (2 : Rat) ^ (17 : Int) :=
        RatPow.two_zpow_lt_iff.mpr (by omega)
      grind

/-- **Bounded-Input RoPE Finiteness Theorem (`rope_finite_of_bounded`):**
If every coordinate of `headVec` satisfies `|x[d]| ≤ 2^100` (`ropeMaxInputBits`),
`pos ≤ 65536`, and every inverse frequency satisfies `|invFreqs[j]| ≤ 1.0f`, then
EVERY output coordinate of `ropeApplyHeadF32 invFreqs pos headVec` is strictly finite
and non-NaN (`isFinite = true`, `isNaN = false`)! -/
theorem rope_finite_of_bounded
    (invFreqs : Array UInt32) (pos : Nat) (headVec : Array UInt32)
    (hPos : pos ≤ ropeMaxPos)
    (hFreqs : ∀ j (hj : j < invFreqs.size), absBitsLeF32 invFreqs[j] f32One)
    (hInputs : ∀ d (hd : d < headVec.size), absBitsLeF32 headVec[d] ropeMaxInputBits) :
    ∀ d (hd : d < (ropeApplyHeadF32 invFreqs pos headVec).size),
      isFiniteF32 (ropeApplyHeadF32 invFreqs pos headVec)[d] ∧
      (fromBits32 (ropeApplyHeadF32 invFreqs pos headVec)[d]).isNaN = false := by
  have hPairFin : ∀ (x0 x1 theta : UInt32),
      absBitsLeF32 x0 ropeMaxInputBits → absBitsLeF32 x1 ropeMaxInputBits →
      ropeAngleInDomain theta = true →
      let (s, c) := ropeSinCosGuarded theta
      let (y0, y1) := ropeRotatePairF32 x0 x1 s c
      isFiniteF32 y0 ∧ isFiniteF32 y1 := by
    intro x0 x1 theta hx0 hx1 hdom
    have ⟨hx0Fin, hx0Rat⟩ := f32_finite_and_rat_le_of_absBitsLe (by decide) (by decide) hx0
    have ⟨hx1Fin, hx1Rat⟩ := f32_finite_and_rat_le_of_absBitsLe (by decide) (by decide) hx1
    rw [ratOf_ropeMaxInput] at hx0Rat hx1Rat
    rw [ropeSinCosGuarded_eq]
    have ⟨hsFin, hsLe, hcFin, hcLe⟩ := rope_sinCos_finite_of_inDomain theta hdom
    have hmul : ∀ (a b : UInt32), isFiniteF32 a → (ratOf a).abs ≤ (2 : Rat) ^ (100 : Int) →
        isFiniteF32 b → (ratOf b).abs ≤ (2 : Rat) ^ (22 : Int) →
        isFiniteF32 (mul32v a b) ∧ (ratOf (mul32v a b)).abs ≤ (2 : Rat) ^ (122 : Int) := by
      intro a b ha haLe hb hbLe
      apply mul32v_bounded (E := 122) (by omega) (by omega) ha hb
      rw [rat_abs_mul]
      have := rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg haLe hbLe
      rwa [two_zpow_mul] at this
    have ⟨h0cFin, h0cLe⟩ := hmul x0 (ropeCosf theta) hx0Fin hx0Rat hcFin hcLe
    have ⟨h1sFin, h1sLe⟩ := hmul x1 (ropeSinf theta) hx1Fin hx1Rat hsFin hsLe
    have ⟨h0sFin, h0sLe⟩ := hmul x0 (ropeSinf theta) hx0Fin hx0Rat hsFin hsLe
    have ⟨h1cFin, h1cLe⟩ := hmul x1 (ropeCosf theta) hx1Fin hx1Rat hcFin hcLe
    have hsum123 := rat_zpow_add_le (a := 122) (b := 122) (c := 123) (by omega) (by omega) (by decide)
    have hy0 := (sub32v_bounded (E := 123) (by omega) (by omega) h0cFin h1sFin
      (Rat.le_trans (rat_abs_sub_le _ _) (Rat.le_trans (rat_add_le_add h0cLe h1sLe) hsum123))).1
    have hy1 := (add32v_bounded (E := 123) (by omega) (by omega) h0sFin h1cFin
      (Rat.le_trans (rat_abs_add_le _ _) (Rat.le_trans (rat_add_le_add h0sLe h1cLe) hsum123))).1
    exact ⟨hy0, hy1⟩
  intro d hd
  have hd' : d < headVec.size := by rwa [ropeApplyHeadF32_size] at hd
  have hfin : isFiniteF32 (ropeApplyHeadF32 invFreqs pos headVec)[d] := by
    unfold ropeApplyHeadF32
    simp only [Array.getElem_ofFn]
    split
    · rename_i h1
      have hdom := rope_angle_inDomain_of_pos_freq pos invFreqs[d] hPos (hFreqs d (by omega))
      exact (hPairFin headVec[d] headVec[d + min (headVec.size / 2) invFreqs.size]
        (ropeAngleF32 pos invFreqs[d]) (hInputs d hd') (hInputs _ (by omega)) hdom).1
    · split
      · rename_i h1 h2
        let numPairs := min (headVec.size / 2) invFreqs.size
        let j := d - numPairs
        have hdom := rope_angle_inDomain_of_pos_freq pos invFreqs[j] hPos (hFreqs j (by omega))
        exact (hPairFin headVec[j] headVec[d] (ropeAngleF32 pos invFreqs[j])
          (hInputs j (by omega)) (hInputs d hd') hdom).2
      · exact (f32_finite_and_rat_le_of_absBitsLe (by decide) (by decide) (hInputs d hd')).1
  exact ⟨hfin, Bits.isNaN_eq_false_of_isFinite hfin⟩

/-- Batch lift of `rope_finite_of_bounded`. -/
theorem rope_batch_finite_of_bounded
    (invFreqs : Array UInt32) (positions : Array Nat) (batchHeads : Array (Array UInt32))
    (hFreqs : ∀ j (hj : j < invFreqs.size), absBitsLeF32 invFreqs[j] f32One)
    (hPos : ∀ b (_hb : b < batchHeads.size), positions.getD b 0 ≤ ropeMaxPos)
    (hInputs : ∀ b (hb : b < batchHeads.size) d (hd : d < batchHeads[b].size),
      absBitsLeF32 batchHeads[b][d] ropeMaxInputBits) :
    ∀ b (hb : b < (ropeApplyBatchF32 invFreqs positions batchHeads).size)
      d (hd : d < (ropeApplyBatchF32 invFreqs positions batchHeads)[b].size),
      isFiniteF32 (ropeApplyBatchF32 invFreqs positions batchHeads)[b][d] ∧
      (fromBits32 (ropeApplyBatchF32 invFreqs positions batchHeads)[b][d]).isNaN = false := by
  intro b hb d hd
  have hb' : b < batchHeads.size := by rwa [ropeApplyBatchF32_size] at hb
  have hEq : (ropeApplyBatchF32 invFreqs positions batchHeads)[b] =
      ropeApplyHeadF32 invFreqs (positions.getD b 0) batchHeads[b] := by
    unfold ropeApplyBatchF32; simp [Array.getElem_ofFn]
  have hd' : d < (ropeApplyHeadF32 invFreqs (positions.getD b 0) batchHeads[b]).size := by
    rw [← hEq]; exact hd
  have h := rope_finite_of_bounded invFreqs (positions.getD b 0) batchHeads[b]
    (hPos b hb') hFreqs (hInputs b hb') d hd'
  simpa [hEq] using h

end FiniteBounds

end RoPE
end IxNN
