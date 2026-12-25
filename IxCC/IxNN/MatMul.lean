/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFP.Spec
import IxFP.Word
import IxFP.Bridge
import IxNN.Tensor
import IxNN.Quant

/-!
# `IxNN.MatMul`: Batch-, Split-K-, SIMD-Width-, and Thread-Invariant Matrix Multiplication

Pure-Lean (`Init` + `IxFP`, zero Mathlib) deterministic matrix multiplication over `IxFP`:
* **Track A (`FP32` & `BF16 → FP32`):** Fixed `K_TILE = 16, CHUNK_SIZE = 256` 16-lane FMA tree
  using explicit `IxFP.Word.fma32v` (NO implicit contraction, NO AMX), `-0.0f` (`0x8000_0000`)
  for idle lanes/workers (Carbon `P1-3.1`); proves SIMD-tier (`1×zmm = 2×ymm = 4×v`), prefill
  batch, decode aligned power-of-2 Split-K, padded Split-K, and bounded finiteness theorems.
* **Track B (`FP8 E4M3FN → Int64` `K ≤ 2^27` & `INT8 → Int32` `K ≤ 2^17`):** Exact integer
  superaccumulator matmuls (`QuireI32`/`QuireI64`) with **0%** Split-K overhead; proves
  arbitrary-partition Split-K invariance for ANY partition of `0..K` and exact dot-product
  identities in `ℤ` / `ℚ`.
-/

set_option autoImplicit false

namespace IxNN

open IEEEFloat IxFP.Spec IxFP.Word IxFP.Bridge

/-! ## Track A: Fixed `K_TILE = 16, C = 256` 16-Lane FMA Tree (`FP32` & `BF16 → FP32`) -/

/-- One lane `lane ∈ 0..15` across up to 16 tiles (`K_TILE = 16`, `C = 256`) using explicit `fma32v` from `-0.0f`. -/
def fmaLaneChunk (xChunk wChunk : Array UInt32) (lane : Nat) : UInt32 :=
  (List.range 16).foldl (fun acc t =>
    let idx := t * K_TILE + lane
    if h : idx < xChunk.size ∧ idx < wChunk.size then fma32v (xChunk[idx]'h.1) (wChunk[idx]'h.2) acc
    else acc) f32NegZero

def chunkLanesF32 (xChunk wChunk : Array UInt32) : List UInt32 :=
  (List.range 16).map (fmaLaneChunk xChunk wChunk)

theorem chunkLanesF32_length (xChunk wChunk : Array UInt32) :
    (chunkLanesF32 xChunk wChunk).length = 16 := by simp [chunkLanesF32]

/-- Canonical `1×zmm` (16-lane AVX-512) chunk dot product via `leftSplitFold add32v f32NegZero`. -/
def chunkDotF32 (xChunk wChunk : Array UInt32) : UInt32 :=
  leftSplitFold add32v f32NegZero (chunkLanesF32 xChunk wChunk)

/-- Equivalent `2×ymm` (2×8-lane AVX2) chunk dot product. -/
def chunkDotF32_2xYmm (xChunk wChunk : Array UInt32) : UInt32 :=
  let lanes := chunkLanesF32 xChunk wChunk
  add32v (leftSplitFold add32v f32NegZero (lanes.take 8)) (leftSplitFold add32v f32NegZero (lanes.drop 8))

/-- Equivalent `4×v` (4×4-lane SSE2/NEON 128-bit) chunk dot product. -/
def chunkDotF32_4xV (xChunk wChunk : Array UInt32) : UInt32 :=
  let lanes := chunkLanesF32 xChunk wChunk
  leftSplitFold add32v f32NegZero
    [leftSplitFold add32v f32NegZero (lanes.take 4),
     leftSplitFold add32v f32NegZero ((lanes.drop 4).take 4),
     leftSplitFold add32v f32NegZero ((lanes.drop 8).take 4),
     leftSplitFold add32v f32NegZero (lanes.drop 12)]

/-- **SIMD-Width Invariance (`1×zmm = 2×ymm`):** bit-identical `F32` output across AVX-512
and AVX2 lane widths on EVERY chunk. -/
theorem chunkDotF32_eq_2xYmm (xChunk wChunk : Array UInt32) :
    chunkDotF32 xChunk wChunk = chunkDotF32_2xYmm xChunk wChunk := by
  unfold chunkDotF32 chunkDotF32_2xYmm
  have hlen : (chunkLanesF32 xChunk wChunk).length = 16 := chunkLanesF32_length xChunk wChunk
  have hmid : leftSplitMid 16 = 8 := by decide
  rw [leftSplitFold_split add32v f32NegZero (chunkLanesF32 xChunk wChunk) (by omega), hlen, hmid]

/-- **SIMD-Width Invariance (`1×zmm = 4×v`):** bit-identical `F32` output across AVX-512
and 128-bit SSE2/NEON lane widths on EVERY chunk. -/
theorem chunkDotF32_eq_4xV (xChunk wChunk : Array UInt32) :
    chunkDotF32 xChunk wChunk = chunkDotF32_4xV xChunk wChunk := by
  rw [chunkDotF32_eq_2xYmm]
  unfold chunkDotF32_2xYmm chunkDotF32_4xV
  let lanes := chunkLanesF32 xChunk wChunk
  have hlen : lanes.length = 16 := chunkLanesF32_length xChunk wChunk
  have ht8 : (lanes.take 8).length = 8 := List.length_take_of_le (by omega)
  have hd8 : (lanes.drop 8).length = 8 := by rw [List.length_drop, hlen]
  have hmid8 : leftSplitMid 8 = 4 := by decide
  change add32v (leftSplitFold add32v f32NegZero (lanes.take 8))
      (leftSplitFold add32v f32NegZero (lanes.drop 8)) =
    add32v (add32v (leftSplitFold add32v f32NegZero (lanes.take 4))
                   (leftSplitFold add32v f32NegZero ((lanes.drop 4).take 4)))
           (add32v (leftSplitFold add32v f32NegZero ((lanes.drop 8).take 4))
                   (leftSplitFold add32v f32NegZero (lanes.drop 12)))
  rw [leftSplitFold_split add32v f32NegZero (lanes.take 8) (by omega), ht8, hmid8,
      leftSplitFold_split add32v f32NegZero (lanes.drop 8) (by omega), hd8, hmid8,
      List.take_take, Nat.min_eq_left (by decide), List.drop_take,
      List.drop_drop, show 8 + 4 = 12 from rfl]

@[inline] def numChunks (K : Nat) : Nat := (K + CHUNK_SIZE - 1) / CHUNK_SIZE

def chunkPartialF32 (xRow wCol : Array UInt32) (c : Nat) : UInt32 :=
  let lo := c * CHUNK_SIZE
  chunkDotF32 (xRow.extract lo (lo + CHUNK_SIZE)) (wCol.extract lo (lo + CHUNK_SIZE))

def dotChunkPartialsF32 (xRow wCol : Array UInt32) (K : Nat) : List UInt32 :=
  (List.range (numChunks K)).map (chunkPartialF32 xRow wCol)

/-- Canonical `K_TILE = 16, C = 256` `F32` dot product, single-token row matmul, prefill batch matmul, and decode Split-K matmuls. -/
def dotF32 (xRow wCol : Array UInt32) (K : Nat) : UInt32 :=
  leftSplitFold add32v f32NegZero (dotChunkPartialsF32 xRow wCol K)

def matmulF32Row (xRow : Array UInt32) (W : TensorF32) (N K : Nat) : Array UInt32 :=
  Array.ofFn (n := N) fun n => dotF32 xRow (W.row K n.val) K

def matmulF32Batch (X W : TensorF32) (B N K : Nat) : TensorF32 :=
  Tensor.ofFn2D B N fun b n => dotF32 (X.row K b) (W.row K n) K

def dotF32SplitK (splitLog2 : Nat) (xRow wCol : Array UInt32) (K : Nat) : UInt32 :=
  let chunks := dotChunkPartialsF32 xRow wCol K
  leftSplitFold add32v f32NegZero ((chunksOf (2 ^ splitLog2) chunks).map (leftSplitFold add32v f32NegZero))

def matmulF32SplitK (splitLog2 : Nat) (xRow : Array UInt32) (W : TensorF32) (N K : Nat) : Array UInt32 :=
  Array.ofFn (n := N) fun n => dotF32SplitK splitLog2 xRow (W.row K n.val) K

def splitBlockLog2Aux : Nat → Nat → Nat → Nat
  | 0, r, _ => r
  | fuel + 1, r, target => if 2 ^ r < target then splitBlockLog2Aux fuel (r + 1) target else r

def splitBlockLog2 (log2Splits numCh : Nat) : Nat :=
  let s := 2 ^ log2Splits
  splitBlockLog2Aux numCh 0 ((numCh + s - 1) / s)

def matmulF32SplitKBySplits (log2Splits : Nat) (xRow : Array UInt32) (W : TensorF32) (N K : Nat) : Array UInt32 :=
  matmulF32SplitK (splitBlockLog2 log2Splits (numChunks K)) xRow W N K

/-- Decode Split-K with Carbon `P1-3.1` idle-worker `-0.0f` padding for arbitrary `nThreads`. -/
def dotF32SplitKPadded (splitLog2 nThreads : Nat) (xRow wCol : Array UInt32) (K : Nat) : UInt32 :=
  let chunks := dotChunkPartialsF32 xRow wCol K
  let active := (chunksOf (2 ^ splitLog2) chunks).map (leftSplitFold add32v f32NegZero)
  leftSplitFold add32v f32NegZero (active ++ List.replicate (nThreads - active.length) f32NegZero)

def matmulF32SplitKPadded (splitLog2 nThreads : Nat) (xRow : Array UInt32) (W : TensorF32) (N K : Nat) : Array UInt32 :=
  Array.ofFn (n := N) fun n => dotF32SplitKPadded splitLog2 nThreads xRow (W.row K n.val) K

/-! ### Track A Batch & Split-K Invariance Theorems (`FP32` & `BF16 → FP32`) -/

/-- **Prefill Batch Invariance (`matmulF32_batch_invariant`):**
for ANY batch size `B`, ANY token index `b < B`, and ANY `(N, K, X, W)`, row `b` of
`matmulF32Batch X W B N K` equals `matmulF32Row (X.row K b) W N K` **bit-for-bit**! -/
theorem matmulF32_batch_invariant (X W : TensorF32) (B N K b : Nat) (hb : b < B) :
    (matmulF32Batch X W B N K).row N b = matmulF32Row (X.row K b) W N K := by
  unfold matmulF32Batch matmulF32Row Tensor.row
  rw [Tensor.batchRow_ofFn2D B N _ hb]

/-- **Batch Permutation Invariance (`matmulF32_batch_perm_invariant`).** -/
theorem matmulF32_batch_perm_invariant (X W : TensorF32) {B N K : Nat}
    (hX : X.shape = Shape.mat B K) (perm : Array Nat)
    {j : Nat} (hj : j < perm.size) (hsrc : perm[j]'hj < B) :
    (matmulF32Batch (X.gatherRows K perm) W perm.size N K).row N j =
      matmulF32Row (X.row K (perm[j]'hj)) W N K := by
  rw [matmulF32_batch_invariant _ W perm.size N K j hj]
  congr 1; exact X.gatherRows_batchRow hX perm hj hsrc

/-- **Batch Chunking Invariance (`matmulF32_batch_chunk_invariant`).** -/
theorem matmulF32_batch_chunk_invariant (X W : TensorF32) {B N K lo hi j : Nat}
    (hX : X.shape = Shape.mat B K) (hhi : hi ≤ B) (hj : j < hi - lo) :
    (matmulF32Batch (X.sliceBatch K lo hi) W (hi - lo) N K).row N j =
      (matmulF32Batch X W B N K).row N (lo + j) := by
  rw [matmulF32_batch_invariant _ W (hi - lo) N K j hj,
      matmulF32_batch_invariant X W B N K (lo + j) (by omega)]
  congr 1; exact X.sliceBatch_batchRow hX hhi hj

/-- **Decode Split-K Invariance (`matmulF32_splitK_invariant`):**
for ANY aligned power-of-2 Split-K tree decomposition, `matmulF32SplitK` equals
`matmulF32Row` **bit-for-bit**! -/
theorem matmulF32_splitK_invariant (splitLog2 : Nat) (xRow : Array UInt32)
    (W : TensorF32) (N K : Nat) :
    matmulF32SplitK splitLog2 xRow W N K = matmulF32Row xRow W N K := by
  unfold matmulF32SplitK matmulF32Row
  congr 1; funext n; unfold dotF32SplitK dotF32
  exact leftSplit_powerOfTwo_splitK_eq_seq add32v f32NegZero splitLog2 _

theorem matmulF32_splitKBySplits_invariant (log2Splits : Nat) (xRow : Array UInt32)
    (W : TensorF32) (N K : Nat) :
    matmulF32SplitKBySplits log2Splits xRow W N K = matmulF32Row xRow W N K :=
  matmulF32_splitK_invariant (splitBlockLog2 log2Splits (numChunks K)) xRow W N K

theorem dotF32SplitK_bottomUp_eq (splitLog2 : Nat) (xRow wCol : Array UInt32) (K : Nat) :
    let chunks := dotChunkPartialsF32 xRow wCol K
    bottomUpLeftSplit add32v f32NegZero ((chunksOf (2 ^ splitLog2) chunks).map (leftSplitFold add32v f32NegZero)) =
      dotF32 xRow wCol K := by
  dsimp only; rw [bottomUpLeftSplit_eq_leftSplitFold]
  exact leftSplit_powerOfTwo_splitK_eq_seq add32v f32NegZero splitLog2 _

/-- Canonical `BF16 → FP32` dot product, row matmul, prefill batch matmul, and decode Split-K matmul. -/
def dotBF16ToF32 (xRow wCol : Array UInt16) (K : Nat) : UInt32 :=
  dotF32 (xRow.map bf16ToF32) (wCol.map bf16ToF32) K

def matmulBF16Row (xRow : Array UInt16) (W : TensorBF16) (N K : Nat) : Array UInt32 :=
  Array.ofFn (n := N) fun n => dotBF16ToF32 xRow (W.row K n.val) K

def matmulBF16Batch (X W : TensorBF16) (B N K : Nat) : TensorF32 :=
  Tensor.ofFn2D B N fun b n => dotBF16ToF32 (X.row K b) (W.row K n) K

def matmulBF16SplitK (splitLog2 : Nat) (xRow : Array UInt16) (W : TensorBF16)
    (N K : Nat) : Array UInt32 :=
  Array.ofFn (n := N) fun n =>
    dotF32SplitK splitLog2 (xRow.map bf16ToF32) ((W.row K n.val).map bf16ToF32) K

theorem matmulBF16_batch_invariant (X W : TensorBF16) (B N K b : Nat) (hb : b < B) :
    (matmulBF16Batch X W B N K).row N b = matmulBF16Row (X.row K b) W N K := by
  unfold matmulBF16Batch matmulBF16Row Tensor.row
  rw [Tensor.batchRow_ofFn2D B N _ hb]

theorem matmulBF16_splitK_invariant (splitLog2 : Nat) (xRow : Array UInt16)
    (W : TensorBF16) (N K : Nat) :
    matmulBF16SplitK splitLog2 xRow W N K = matmulBF16Row xRow W N K := by
  unfold matmulBF16SplitK matmulBF16Row dotBF16ToF32
  congr 1; funext n; unfold dotF32SplitK dotF32
  exact leftSplit_powerOfTwo_splitK_eq_seq add32v f32NegZero splitLog2 _

/-! ### Track A Finiteness & Overflow-Freedom Proof (`matmulF32_finite_of_bounded`) -/

def epsF32 : Rat := (2 : Rat) ^ (-23 : Int)
def etaF32 : Rat := (2 : Rat) ^ (-149 : Int)
def errFactor (h : Nat) : Rat := 1 + (h : Rat) * (2 : Rat) ^ (-22 : Int)

private theorem epsF32_pos : (0 : Rat) < epsF32 := RatPow.two_zpow_pos (-23)
private theorem etaF32_pos : (0 : Rat) < etaF32 := RatPow.two_zpow_pos (-149)

private theorem zero_rat_abs {s : Bool} :
    (decode (encode (Value.zero s : Value Format.binary32))).rat.abs = 0 := by
  have hv : (Value.zero s : Value Format.binary32).Valid := by cases s <;> decide
  rw [decode_encode hv]
  unfold Value.zero Value.rat Value.toRat? Value.sig; simp [Rat.abs]

private theorem negZero_rat_abs : (decode (fromBits32 f32NegZero)).rat.abs = 0 := by
  have hd : decode (fromBits32 f32NegZero) = .finite true 0 0 := by decide
  rw [hd]; unfold Value.rat Value.toRat? Value.sig; simp [Rat.abs]

private theorem errFactor_ge_one (h : Nat) : (1 : Rat) ≤ errFactor h := by
  unfold errFactor
  have h1 : (0 : Rat) ≤ (h : Rat) * (2 : Rat) ^ (-22 : Int) :=
    Rat.mul_nonneg Rat.natCast_nonneg (RatPow.two_zpow_nonneg (-22))
  grind

private theorem errFactor_mono {h₁ h₂ : Nat} (hle : h₁ ≤ h₂) : errFactor h₁ ≤ errFactor h₂ := by
  unfold errFactor
  have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hle) (RatPow.two_zpow_nonneg (-22))
  grind

private theorem errFactor_le_two {h : Nat} (hh : h ≤ 2 ^ 22) : errFactor h ≤ 2 := by
  unfold errFactor
  have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hh) (RatPow.two_zpow_nonneg (-22))
  have h3 : ((2 ^ 22 : Nat) : Rat) * (2 : Rat) ^ (-22 : Int) = 1 := by
    rw [RatPow.natCast_two_pow, ← RatPow.two_zpow_add]; rfl
  rw [h3] at h2; grind

private theorem errFactor_step {h : Nat} (hh : h ≤ 2 ^ 22) :
    errFactor h * (1 + epsF32) ≤ errFactor (h + 1) := by
  unfold errFactor epsF32
  have hpow : (2 : Rat) ^ (-22 : Int) * (2 : Rat) ^ (-23 : Int) = (2 : Rat) ^ (-45 : Int) := by
    rw [← RatPow.two_zpow_add]; rfl
  have h22 : ((2 ^ 22 : Nat) : Rat) * (2 : Rat) ^ (-45 : Int) = (2 : Rat) ^ (-23 : Int) := by
    rw [RatPow.natCast_two_pow, ← RatPow.two_zpow_add]; rfl
  have h2x : (2 : Rat) ^ (-23 : Int) + (2 : Rat) ^ (-23 : Int) = (2 : Rat) ^ (-22 : Int) := by
    have : (2 : Rat) ^ (-23 : Int) + (2 : Rat) ^ (-23 : Int) = ((2 ^ 1 : Nat) : Rat) * (2 : Rat) ^ (-23 : Int) := by grind
    rw [this, RatPow.natCast_two_pow, ← RatPow.two_zpow_add]; rfl
  have hle : (h : Rat) * (2 : Rat) ^ (-45 : Int) ≤ (2 : Rat) ^ (-23 : Int) := by
    rw [← h22]; exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hh) (RatPow.two_zpow_nonneg (-45))
  have hmul : ((h : Rat) * (2 : Rat) ^ (-22 : Int)) * (2 : Rat) ^ (-23 : Int) = (h : Rat) * (2 : Rat) ^ (-45 : Int) := by
    rw [Rat.mul_assoc, hpow]
  rw [Rat.natCast_add]; grind

private theorem one_plus_eps_le_errFactor {h : Nat} (hh : 1 ≤ h) : 1 + epsF32 ≤ errFactor h := by
  unfold epsF32 errFactor
  have h1 : (2 : Rat) ^ (-23 : Int) ≤ (2 : Rat) ^ (-22 : Int) := RatPow.two_zpow_le_iff.mpr (by decide)
  have h2 := Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hh : (1 : Rat) ≤ (h : Rat)) (RatPow.two_zpow_nonneg (-22))
  grind

private theorem rmag_le_eps_f32 (neg : Bool) {x : Rat} (hx : 0 < x) :
    Grid.rmag Format.binary32 .nearestEven neg x ≤ x * (1 + epsF32) + etaF32 := by
  have hnonneg_eps : 0 ≤ x * epsF32 := Rat.mul_nonneg (Rat.le_of_lt hx) (Rat.le_of_lt epsF32_pos)
  have hnonneg_eta : 0 ≤ etaF32 := Rat.le_of_lt etaF32_pos
  rcases Grid.rmag_eq_lo_or_hi (f := Format.binary32) (x := x) .nearestEven neg with h | h
  · rw [h]; have hlo := Grid.lo_le (f := Format.binary32) hx; grind
  · rw [h, Grid.hi_eq]
    have hlo := Grid.lo_le (f := Format.binary32) hx
    by_cases he : floorLog2 x < Format.binary32.emin
    · rw [show Grid.cellQ Format.binary32 x = (-149 : Int) by unfold Grid.cellQ; rw [Grid.quantumExp_of_lt he]; rfl]
      change Grid.lo Format.binary32 x + etaF32 ≤ x * (1 + epsF32) + etaF32; grind
    · rw [show Grid.cellQ Format.binary32 x = floorLog2 x - 23 by unfold Grid.cellQ; rw [Grid.quantumExp_of_le (by omega)]; rfl]
      have hpow : (2 : Rat) ^ (floorLog2 x - 23) = (2 : Rat) ^ floorLog2 x * epsF32 := by
        unfold epsF32; rw [← RatPow.two_zpow_add]
        exact congrArg (fun z : Int => (2 : Rat) ^ z) (by omega)
      have hmul := Rat.mul_le_mul_of_nonneg_right (floorLog2_spec hx).1 (Rat.le_of_lt epsF32_pos)
      rw [← hpow] at hmul; grind

private theorem maxFiniteRat_onGrid_f32 : OnGrid Format.binary32 Format.binary32.maxFiniteRat := by
  have hv : (Value.maxFinite Format.binary32 false).Valid := by
    unfold Value.maxFinite Value.Valid Format.maxBExp Format.fracBits Format.binary32; decide
  have hrep : Representable Format.binary32 Format.binary32.maxFiniteRat := by
    refine ⟨Value.maxFinite Format.binary32 false, hv, ?_⟩
    unfold Value.maxFinite Value.toRat? Value.sig Value.qexp Value.signRat Format.maxFiniteRat
      Format.maxQuantumExp Format.maxBExp Format.fracBits Format.emax Format.bias Format.binary32
    simp only [Bool.false_eq_true, ↓reduceIte, Rat.one_mul, Option.some.injEq]
    rfl
  exact (hrep.onGrid Format.binary32_wf).1

private theorem roundBits_finite_and_bound_f32 (q : Rat) (hq : q.abs ≤ Format.binary32.maxFiniteRat) :
    (roundBits Format.binary32 .nearestEven q).1.isFinite = true ∧
    (decode (roundBits Format.binary32 .nearestEven q).1).rat.abs ≤ q.abs * (1 + epsF32) + etaF32 := by
  by_cases hz : q = 0
  · subst hz; rw [roundBits_zero, zero_rat_abs]
    refine ⟨by decide, ?_⟩
    simp [Rat.abs, Rat.zero_add]; exact Rat.le_of_lt etaF32_pos
  · have hpos : 0 < q.abs := Grid.abs_pos_of_ne hz
    have hrmag_le_max :
        Grid.rmag Format.binary32 .nearestEven (decide (q < 0)) q.abs ≤ Format.binary32.maxFiniteRat := by
      by_cases heq : q.abs = Format.binary32.maxFiniteRat
      · rw [heq, Grid.rmag_of_onGrid Format.binary32_wf (heq ▸ hpos) maxFiniteRat_onGrid_f32]; exact Rat.le_refl
      · have hlt : q.abs < Format.binary32.maxFiniteRat := (Rat.lt_iff_le_and_ne).mpr ⟨hq, heq⟩
        rcases Grid.rmag_eq_lo_or_hi (f := Format.binary32) (x := q.abs) .nearestEven (decide (q < 0)) with h | h
        · rw [h]; exact Rat.le_trans (Grid.lo_le hpos) hq
        · rw [h]; exact Grid.hi_le Format.binary32_wf hpos maxFiniteRat_onGrid_f32 hlt
    obtain ⟨be, m, h1, hv, h3, -⟩ := (Grid.round_cases Format.binary32_wf .nearestEven hz).2 hrmag_le_max
    rw [roundBits_def]; dsimp only
    have hdec : decode (encode (round Format.binary32 .nearestEven q).1) = (round Format.binary32 .nearestEven q).1 := by
      rw [h1]; exact decode_encode hv
    refine ⟨by unfold Bits.isFinite; rw [hdec, h1]; rfl, ?_⟩
    unfold Value.rat
    rw [hdec, h3, Option.getD_some, Grid.abs_signRat_mul _ (Grid.rmag_nonneg .nearestEven (decide (q < 0)))]
    exact rmag_le_eps_f32 (decide (q < 0)) hpos

private theorem rat_abs_add_le (a b : Rat) : (a + b).abs ≤ a.abs + b.abs := by
  unfold Rat.abs; split <;> split <;> split <;> grind

private theorem rat_abs_mul (a b : Rat) : (a * b).abs = a.abs * b.abs := by
  unfold Rat.abs
  split
  · split
    · split
      · rfl
      · rename_i h1 h2 h3; have := Rat.mul_nonneg h2 (show 0 ≤ -b by grind); grind
    · split
      · rename_i h1 h2 h3; have := Rat.mul_nonneg (show 0 ≤ -a by grind) h3; grind
      · grind
  · split
    · split
      · rename_i h1 h2 h3; have := Rat.mul_nonneg h2 h3; grind
      · grind
    · split
      · grind
      · rename_i h1 h2 h3; have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -b by grind); grind

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by grind
private theorem rat_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by grind

private theorem encode_zero_isFinite (s : Bool) :
    (encode (Value.zero s : Value Format.binary32)).isFinite = true := by
  cases s <;> decide

private theorem nan_propagate_three_none {f : Format} {a b c : Bits f}
    (ha : a.isNaN = false) (hb : b.isNaN = false) (hc : c.isNaN = false) :
    X86Float.NaN.propagate [a, b, c] = none := by
  unfold X86Float.NaN.propagate; simp [List.find?, ha, hb, hc]

/-- Single `fma32v` finiteness and error bound. -/
theorem fma32v_finite_and_bound (x y z : UInt32)
    (hx : (fromBits32 x).isFinite = true) (hy : (fromBits32 y).isFinite = true) (hz : (fromBits32 z).isFinite = true)
    (hb : ((decode (fromBits32 x)).rat.abs * (decode (fromBits32 y)).rat.abs +
           (decode (fromBits32 z)).rat.abs) ≤ Format.binary32.maxFiniteRat) :
    (fromBits32 (fma32v x y z)).isFinite = true ∧
    (decode (fromBits32 (fma32v x y z))).rat.abs ≤
      ((decode (fromBits32 x)).rat.abs * (decode (fromBits32 y)).rat.abs +
       (decode (fromBits32 z)).rat.abs) * (1 + epsF32) + etaF32 := by
  have hspec := fma32_eq_spec (fromBits32 x) (fromBits32 y) (fromBits32 z)
  rw [toBits32_fromBits32, toBits32_fromBits32, toBits32_fromBits32] at hspec
  unfold fma32v; rw [hspec]; dsimp only
  rw [fromBits32_toBits32, X86Float.SSE.fma_eq_cases,
      nan_propagate_three_none (Bits.isNaN_eq_false_of_isFinite hx)
        (Bits.isNaN_eq_false_of_isFinite hy) (Bits.isNaN_eq_false_of_isFinite hz)]
  have hix : (decode (fromBits32 x)).isInf = false := Bits.isInf_eq_false_of_isFinite hx
  have hiy : (decode (fromBits32 y)).isInf = false := Bits.isInf_eq_false_of_isFinite hy
  have hiz : (decode (fromBits32 z)).isInf = false := Bits.isInf_eq_false_of_isFinite hz
  simp only [hix, hiy, hiz, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  let q := (decode (fromBits32 x)).rat * (decode (fromBits32 y)).rat + (decode (fromBits32 z)).rat
  have hq_le : q.abs ≤ (decode (fromBits32 x)).rat.abs * (decode (fromBits32 y)).rat.abs +
      (decode (fromBits32 z)).rat.abs := by
    calc q.abs ≤ ((decode (fromBits32 x)).rat * (decode (fromBits32 y)).rat).abs + (decode (fromBits32 z)).rat.abs := rat_abs_add_le _ _
      _ = (decode (fromBits32 x)).rat.abs * (decode (fromBits32 y)).rat.abs + (decode (fromBits32 z)).rat.abs := by rw [rat_abs_mul]
  unfold IEEEFloat.Spec.finite
  by_cases hq0 : q = 0
  · rw [ite_eq_left hq0]; dsimp only
    refine ⟨encode_zero_isFinite _, ?_⟩
    rw [zero_rat_abs]
    have h1 := Rat.mul_nonneg (Rat.abs_nonneg (x := (decode (fromBits32 x)).rat)) (Rat.abs_nonneg (x := (decode (fromBits32 y)).rat))
    have h2 := Rat.abs_nonneg (x := (decode (fromBits32 z)).rat)
    have h1p : (0 : Rat) ≤ 1 + epsF32 := Rat.le_of_lt (by have := epsF32_pos; grind)
    have hmul := Rat.mul_nonneg (rat_add_nonneg h1 h2) h1p
    exact Rat.le_trans (Rat.le_of_lt etaF32_pos) (by have h := rat_add_le_add hmul (Rat.le_refl (a := etaF32)); rwa [Rat.zero_add] at h)
  · rw [ite_eq_right hq0]
    have ⟨hf, hrb⟩ := roundBits_finite_and_bound_f32 q (Rat.le_trans hq_le hb)
    have h1p : (0 : Rat) ≤ 1 + epsF32 := Rat.le_of_lt (by have := epsF32_pos; grind)
    exact ⟨hf, Rat.le_trans hrb (rat_add_le_add (Rat.mul_le_mul_of_nonneg_right hq_le h1p) Rat.le_refl)⟩

/-- Single `add32v` finiteness and error bound. -/
theorem add32v_finite_and_bound (a b : UInt32)
    (ha : (fromBits32 a).isFinite = true) (hb : (fromBits32 b).isFinite = true)
    (hbd : (decode (fromBits32 a)).rat.abs + (decode (fromBits32 b)).rat.abs ≤ Format.binary32.maxFiniteRat) :
    (fromBits32 (add32v a b)).isFinite = true ∧
    (decode (fromBits32 (add32v a b))).rat.abs ≤
      ((decode (fromBits32 a)).rat.abs + (decode (fromBits32 b)).rat.abs) * (1 + epsF32) + etaF32 := by
  have hspec := add32_eq_spec (fromBits32 a) (fromBits32 b)
  rw [toBits32_fromBits32, toBits32_fromBits32] at hspec
  unfold add32v; rw [hspec]; dsimp only
  rw [fromBits32_toBits32, X86Float.SSE.add_eq_cases]
  have hprop : X86Float.NaN.propagate [fromBits32 a, fromBits32 b] = none := by
    unfold X86Float.NaN.propagate
    simp [List.find?, Bits.isNaN_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite hb]
  rw [hprop]; dsimp only
  unfold Bits.isFinite at ha hb
  cases hda : decode (fromBits32 a) with
  | nan _ _ => simp [hda, Value.isFinite] at ha
  | inf _ => simp [hda, Value.isFinite] at ha
  | finite sa ba ma =>
    cases hdb : decode (fromBits32 b) with
    | nan _ _ => simp [hdb, Value.isFinite] at hb
    | inf _ => simp [hdb, Value.isFinite] at hb
    | finite sb bb mb =>
      dsimp only; rw [hda, hdb] at hbd
      let q := (Value.finite sa ba ma : Value Format.binary32).rat +
               (Value.finite sb bb mb : Value Format.binary32).rat
      have hq_le : q.abs ≤ (Value.finite sa ba ma : Value Format.binary32).rat.abs +
          (Value.finite sb bb mb : Value Format.binary32).rat.abs := rat_abs_add_le _ _
      unfold IEEEFloat.Spec.finite
      by_cases hq0 : q = 0
      · rw [ite_eq_left hq0]; dsimp only
        refine ⟨encode_zero_isFinite _, ?_⟩
        rw [zero_rat_abs]
        have h1 := Rat.abs_nonneg (x := (Value.finite sa ba ma : Value Format.binary32).rat)
        have h2 := Rat.abs_nonneg (x := (Value.finite sb bb mb : Value Format.binary32).rat)
        have h1p : (0 : Rat) ≤ 1 + epsF32 := Rat.le_of_lt (by have := epsF32_pos; grind)
        have hmul := Rat.mul_nonneg (rat_add_nonneg h1 h2) h1p
        exact Rat.le_trans (Rat.le_of_lt etaF32_pos) (by have h := rat_add_le_add hmul (Rat.le_refl (a := etaF32)); rwa [Rat.zero_add] at h)
      · rw [ite_eq_right hq0]
        have ⟨hf, hrb⟩ := roundBits_finite_and_bound_f32 q (Rat.le_trans hq_le hbd)
        have h1p : (0 : Rat) ≤ 1 + epsF32 := Rat.le_of_lt (by have := epsF32_pos; grind)
        exact ⟨hf, Rat.le_trans hrb (rat_add_le_add (Rat.mul_le_mul_of_nonneg_right hq_le h1p) Rat.le_refl)⟩

private theorem fmaLaneChunk_finite_and_bound (xChunk wChunk : Array UInt32) (lane : Nat)
    {M_X M_W : Rat} (hMX : 0 ≤ M_X) (hMW : 0 ≤ M_W)
    (hx : ∀ (i : Nat) (hi : i < xChunk.size),
      (fromBits32 (xChunk[i]'hi)).isFinite = true ∧ (decode (fromBits32 (xChunk[i]'hi))).rat.abs ≤ M_X)
    (hw : ∀ (i : Nat) (hi : i < wChunk.size),
      (fromBits32 (wChunk[i]'hi)).isFinite = true ∧ (decode (fromBits32 (wChunk[i]'hi))).rat.abs ≤ M_W)
    (hBound : 32 * (M_X * M_W + etaF32) ≤ Format.binary32.maxFiniteRat) :
    (fromBits32 (fmaLaneChunk xChunk wChunk lane)).isFinite = true ∧
    (decode (fromBits32 (fmaLaneChunk xChunk wChunk lane))).rat.abs ≤ 32 * (M_X * M_W + etaF32) := by
  let step : UInt32 → Nat → UInt32 := fun acc t =>
    let idx := t * K_TILE + lane
    if h : idx < xChunk.size ∧ idx < wChunk.size then fma32v (xChunk[idx]'h.1) (wChunk[idx]'h.2) acc else acc
  let B := M_X * M_W + etaF32
  have hB_nn : 0 ≤ B := rat_add_nonneg (Rat.mul_nonneg hMX hMW) (Rat.le_of_lt etaF32_pos)
  have haux : ∀ k : Nat, k ≤ 16 →
      let r := (List.range k).foldl step f32NegZero
      (fromBits32 r).isFinite = true ∧ (decode (fromBits32 r)).rat.abs ≤ (k : Rat) * errFactor k * B := by
    intro k; induction k with
    | zero => intro _; refine ⟨f32NegZero_isFinite, by simp [negZero_rat_abs]⟩
    | succ k ih =>
      intro hk; have ⟨hfin, habs⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; dsimp only [step]; split
      · rename_i hidx
        have ⟨hxf, hxb⟩ := hx _ hidx.1; have ⟨hwf, hwb⟩ := hw _ hidx.2
        have hmul_le : (decode (fromBits32 (xChunk[k * K_TILE + lane]'hidx.1))).rat.abs *
            (decode (fromBits32 (wChunk[k * K_TILE + lane]'hidx.2))).rat.abs ≤ M_X * M_W :=
          Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hwb Rat.abs_nonneg) (Rat.mul_le_mul_of_nonneg_right hxb hMW)
        have hef2 : errFactor k ≤ 2 := errFactor_le_two (by omega)
        have hsum_le : (decode (fromBits32 (xChunk[k * K_TILE + lane]'hidx.1))).rat.abs *
            (decode (fromBits32 (wChunk[k * K_TILE + lane]'hidx.2))).rat.abs +
            (decode (fromBits32 ((List.range k).foldl step f32NegZero))).rat.abs ≤ Format.binary32.maxFiniteRat := by
          have ha_B : M_X * M_W ≤ 2 * B := by
            have h1 : M_X * M_W ≤ B := by have h := rat_add_le_add (Rat.le_refl (a := M_X * M_W)) (Rat.le_of_lt etaF32_pos); rwa [Rat.add_zero] at h
            have h2 : B ≤ 2 * B := by have h := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 2) hB_nn; rwa [Rat.one_mul] at h
            exact Rat.le_trans h1 h2
          have hb_2k : (k : Rat) * errFactor k * B ≤ ((k : Rat) * 2) * B :=
            Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hef2 (Rat.natCast_nonneg (a := k))) hB_nn
          have hsum_step : M_X * M_W + (k : Rat) * errFactor k * B ≤ (((k + 1 : Nat) : Rat) * 2) * B := by
            have h := rat_add_le_add ha_B hb_2k
            have heq : 2 * B + (k : Rat) * 2 * B = ((k + 1 : Nat) : Rat) * 2 * B := by
              rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul, Rat.add_mul, Rat.add_comm]
            rwa [heq] at h
          have hk16 : (((k + 1 : Nat) : Rat) * 2) * B ≤ 32 * B := by
            have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hk) (by decide : (0 : Rat) ≤ 2)
            have h16 : ((16 : Nat) : Rat) * 2 = 32 := by change ((16 : Nat) : Rat) * ((2 : Nat) : Rat) = ((32 : Nat) : Rat); rw [← Rat.natCast_mul]
            rw [h16] at h1; exact Rat.mul_le_mul_of_nonneg_right h1 hB_nn
          exact Rat.le_trans (rat_add_le_add hmul_le habs) (Rat.le_trans hsum_step (Rat.le_trans hk16 hBound))
        have ⟨hff, hfb⟩ := fma32v_finite_and_bound _ _ _ hxf hwf hfin hsum_le
        refine ⟨hff, ?_⟩
        have h1p : (0 : Rat) ≤ 1 + epsF32 := Rat.le_of_lt (by have := epsF32_pos; grind)
        have hterm1 : M_X * M_W * (1 + epsF32) + etaF32 ≤ errFactor (k + 1) * B := by
          have h1 : M_X * M_W * (1 + epsF32) + etaF32 ≤ B * (1 + epsF32) := by
            change M_X * M_W * (1 + epsF32) + etaF32 ≤ (M_X * M_W + etaF32) * (1 + epsF32)
            rw [Rat.add_mul, Rat.mul_add etaF32 1 epsF32, Rat.mul_one]
            have hle := rat_add_le_add (Rat.le_refl (a := etaF32)) (Rat.mul_nonneg (Rat.le_of_lt etaF32_pos) (Rat.le_of_lt epsF32_pos))
            rw [Rat.add_zero] at hle; exact rat_add_le_add Rat.le_refl hle
          rw [Rat.mul_comm (errFactor (k + 1)) B]
          exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left (one_plus_eps_le_errFactor (h := k + 1) (by omega)) hB_nn)
        have hterm2 : (k : Rat) * errFactor k * B * (1 + epsF32) ≤ (k : Rat) * errFactor (k + 1) * B := by
          have h1 := Rat.mul_le_mul_of_nonneg_right
            (Rat.mul_le_mul_of_nonneg_left (errFactor_step (h := k) (by omega)) (Rat.natCast_nonneg (a := k))) hB_nn
          have heq : (k : Rat) * errFactor k * B * (1 + epsF32) = (k : Rat) * (errFactor k * (1 + epsF32)) * B := by
            simp only [Rat.mul_assoc]; rw [Rat.mul_comm B (1 + epsF32)]
          rwa [heq]
        have hmon := Rat.mul_le_mul_of_nonneg_right (rat_add_le_add hmul_le habs) h1p
        have hcomb : (M_X * M_W + (k : Rat) * errFactor k * B) * (1 + epsF32) + etaF32 ≤
            ((k + 1 : Nat) : Rat) * errFactor (k + 1) * B := by
          rw [Rat.add_mul, Rat.add_assoc, Rat.add_comm ((k : Rat) * errFactor k * B * (1 + epsF32)) etaF32, ← Rat.add_assoc]
          have hsum := rat_add_le_add hterm1 hterm2
          have hfac : errFactor (k + 1) * B + (k : Rat) * errFactor (k + 1) * B =
              ((k + 1 : Nat) : Rat) * errFactor (k + 1) * B := by
            rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul, Rat.add_comm]
          rwa [hfac] at hsum
        exact Rat.le_trans hfb (Rat.le_trans (rat_add_le_add hmon Rat.le_refl) hcomb)
      · refine ⟨hfin, ?_⟩
        have h3 : (k : Rat) * errFactor k ≤ ((k + 1 : Nat) : Rat) * errFactor (k + 1) :=
          Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega))
            (Rat.le_trans (by decide) (errFactor_ge_one k)))
            (Rat.mul_le_mul_of_nonneg_left (errFactor_mono (by omega)) Rat.natCast_nonneg)
        exact Rat.le_trans habs (Rat.mul_le_mul_of_nonneg_right h3 hB_nn)
  have ⟨hf16, hb16⟩ := haux 16 (Nat.le_refl 16)
  have h16 : ((16 : Nat) : Rat) * errFactor 16 ≤ 32 := by
    have h := Rat.mul_le_mul_of_nonneg_left (errFactor_le_two (h := 16) (by decide)) (Rat.natCast_nonneg (a := 16))
    have hmul : ((16 : Nat) : Rat) * 2 = 32 := by change ((16 : Nat) : Rat) * ((2 : Nat) : Rat) = ((32 : Nat) : Rat); rw [← Rat.natCast_mul]
    rwa [hmul] at h
  exact ⟨hf16, Rat.le_trans hb16 (Rat.mul_le_mul_of_nonneg_right h16 hB_nn)⟩

/-- Exact `2 * xs.length - 1` finiteness and magnitude bound for `leftSplitFold add32v f32NegZero`. -/
theorem leftSplitFold_add32v_finite_and_bound
    (h : Nat) (hh : h ≤ 2 ^ 22) (B_node : Rat) (hEta : etaF32 ≤ B_node) :
    ∀ (xs : List UInt32),
      xs.length ≤ 2 ^ h →
      (∀ x ∈ xs, (fromBits32 x).isFinite = true ∧ (decode (fromBits32 x)).rat.abs ≤ B_node) →
      ((2 * xs.length - 1 : Nat) : Rat) * errFactor h * B_node ≤ Format.binary32.maxFiniteRat →
      (fromBits32 (leftSplitFold add32v f32NegZero xs)).isFinite = true ∧
      (decode (fromBits32 (leftSplitFold add32v f32NegZero xs))).rat.abs ≤
        ((2 * xs.length - 1 : Nat) : Rat) * errFactor h * B_node := by
  have hB_nn : 0 ≤ B_node := Rat.le_trans (Rat.le_of_lt etaF32_pos) hEta
  induction h with
  | zero =>
    intro xs hlen hxs _
    cases xs with
    | nil => exact ⟨f32NegZero_isFinite, by simp [negZero_rat_abs]⟩
    | cons x rest =>
      have hr : rest = [] := by cases rest <;> simp at hlen ⊢
      subst hr; have ⟨hxf, hxb⟩ := hxs x List.mem_cons_self
      have h1 := Rat.mul_le_mul_of_nonneg_right (errFactor_ge_one 0) hB_nn
      exact ⟨hxf, by simp only [leftSplitFold_singleton, List.length_singleton]; change _ ≤ ((1 : Nat) : Rat) * errFactor 0 * B_node; grind⟩
  | succ h ih =>
    intro xs hlen hxs hbd
    cases xs with
    | nil => exact ⟨f32NegZero_isFinite, by simp [negZero_rat_abs]⟩
    | cons a rest =>
      cases rest with
      | nil =>
        have ⟨haf, hab⟩ := hxs a List.mem_cons_self
        have h1 := Rat.mul_le_mul_of_nonneg_right (errFactor_ge_one (h + 1)) hB_nn
        exact ⟨haf, by simp only [leftSplitFold_singleton, List.length_singleton]; change _ ≤ ((1 : Nat) : Rat) * errFactor (h + 1) * B_node; grind⟩
      | cons b rest' =>
        let ys := a :: b :: rest'
        have hlen' : ys.length ≤ 2 ^ (h + 1) := hlen
        have hge2 : 2 ≤ ys.length := by simp [ys]
        have ⟨⟨k, hk⟩, hmidLt, hmid2⟩ := leftSplitMid_spec hge2
        have hmidPos := leftSplitMid_pos ys.length
        have hmidLe : leftSplitMid ys.length ≤ 2 ^ h := by
          have hk_le : k ≤ h := by
            match Nat.lt_or_ge h k with
            | .inl hlt => have := Nat.pow_le_pow_right (n := 2) (by decide) (show h + 1 ≤ k by omega); omega
            | .inr hle => exact hle
          rw [hk]; exact Nat.pow_le_pow_right (by decide) hk_le
        have htLen : (ys.take (leftSplitMid ys.length)).length = leftSplitMid ys.length := List.length_take_of_le (by omega)
        have hdLen : (ys.drop (leftSplitMid ys.length)).length = ys.length - leftSplitMid ys.length := List.length_drop
        have hef_mono := errFactor_mono (by omega : h ≤ h + 1)
        have hef_nn : 0 ≤ errFactor h := Rat.le_trans (by decide) (errFactor_ge_one h)
        have hSubBd : ∀ m : Nat, m ≤ ys.length → ((2 * m - 1 : Nat) : Rat) * errFactor h * B_node ≤ Format.binary32.maxFiniteRat := fun m hm => by
          have h2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : 2 * m - 1 ≤ 2 * ys.length - 1)) hef_nn)
            (Rat.mul_le_mul_of_nonneg_left hef_mono Rat.natCast_nonneg)
          exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h2 hB_nn) hbd
        have ⟨hfl, hbl⟩ := ih (by omega) (ys.take (leftSplitMid ys.length)) (by omega)
          (fun x hx => hxs x (List.mem_of_mem_take hx)) (hSubBd _ (by omega))
        have ⟨hfr, hbr⟩ := ih (by omega) (ys.drop (leftSplitMid ys.length)) (by omega)
          (fun x hx => hxs x (List.mem_of_mem_drop hx)) (hSubBd _ (by omega))
        rw [leftSplitFold_split add32v f32NegZero ys hge2]
        have hsum_cast : ((2 * (ys.take (leftSplitMid ys.length)).length - 1 : Nat) : Rat) +
            ((2 * (ys.drop (leftSplitMid ys.length)).length - 1 : Nat) : Rat) = ((2 * ys.length - 2 : Nat) : Rat) := by
          rw [← Rat.natCast_add]; congr 1; omega
        have hsum_abs_le :
            (decode (fromBits32 (leftSplitFold add32v f32NegZero (ys.take (leftSplitMid ys.length))))).rat.abs +
            (decode (fromBits32 (leftSplitFold add32v f32NegZero (ys.drop (leftSplitMid ys.length))))).rat.abs ≤
            ((2 * ys.length - 2 : Nat) : Rat) * errFactor h * B_node := by
          have hadd := rat_add_le_add hbl hbr
          have heq : ((2 * (ys.take (leftSplitMid ys.length)).length - 1 : Nat) : Rat) * errFactor h * B_node +
              ((2 * (ys.drop (leftSplitMid ys.length)).length - 1 : Nat) : Rat) * errFactor h * B_node =
              ((2 * ys.length - 2 : Nat) : Rat) * errFactor h * B_node := by rw [← Rat.add_mul, ← Rat.add_mul, hsum_cast]
          rwa [heq] at hadd
        have hbd' : ((2 * ys.length - 1 : Nat) : Rat) * errFactor (h + 1) * B_node ≤ Format.binary32.maxFiniteRat := hbd
        have hsum_max := Rat.le_trans hsum_abs_le (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
          (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega : 2 * ys.length - 2 ≤ 2 * ys.length - 1)) hef_nn)
            (Rat.mul_le_mul_of_nonneg_left hef_mono Rat.natCast_nonneg)) hB_nn) hbd')
        have ⟨hfa, hba⟩ := add32v_finite_and_bound _ _ hfl hfr hsum_max
        refine ⟨hfa, ?_⟩
        have h1p : (0 : Rat) ≤ 1 + epsF32 := Rat.le_of_lt (by have := epsF32_pos; grind)
        have hterm1 : ((2 * ys.length - 2 : Nat) : Rat) * errFactor h * B_node * (1 + epsF32) ≤
            ((2 * ys.length - 2 : Nat) : Rat) * errFactor (h + 1) * B_node := by
          have h1 := Rat.mul_le_mul_of_nonneg_right
            (Rat.mul_le_mul_of_nonneg_left (errFactor_step (h := h) (by omega)) (Rat.natCast_nonneg (a := 2 * ys.length - 2))) hB_nn
          have heq : ((2 * ys.length - 2 : Nat) : Rat) * errFactor h * B_node * (1 + epsF32) =
              ((2 * ys.length - 2 : Nat) : Rat) * (errFactor h * (1 + epsF32)) * B_node := by
            simp only [Rat.mul_assoc]; rw [Rat.mul_comm B_node (1 + epsF32)]
          rwa [heq]
        have hterm2 : etaF32 ≤ errFactor (h + 1) * B_node :=
          Rat.le_trans hEta (by have h := Rat.mul_le_mul_of_nonneg_right (errFactor_ge_one (h + 1)) hB_nn; rwa [Rat.one_mul] at h)
        have hmon := Rat.mul_le_mul_of_nonneg_right hsum_abs_le h1p
        have htot : ((2 * ys.length - 2 : Nat) : Rat) * errFactor (h + 1) * B_node + errFactor (h + 1) * B_node =
            ((2 * ys.length - 1 : Nat) : Rat) * errFactor (h + 1) * B_node := by
          rw [show 2 * ys.length - 1 = (2 * ys.length - 2) + 1 by omega, Rat.natCast_add,
              show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]
        exact Rat.le_trans hba (Rat.le_trans (rat_add_le_add hmon Rat.le_refl)
          (by rw [← htot]; exact rat_add_le_add hterm1 hterm2))

private theorem chunkDotF32_finite_and_bound (xChunk wChunk : Array UInt32)
    {M_X M_W : Rat} (hMX : 0 ≤ M_X) (hMW : 0 ≤ M_W)
    (hx : ∀ (i : Nat) (hi : i < xChunk.size),
      (fromBits32 (xChunk[i]'hi)).isFinite = true ∧ (decode (fromBits32 (xChunk[i]'hi))).rat.abs ≤ M_X)
    (hw : ∀ (i : Nat) (hi : i < wChunk.size),
      (fromBits32 (wChunk[i]'hi)).isFinite = true ∧ (decode (fromBits32 (wChunk[i]'hi))).rat.abs ≤ M_W)
    (hBound : 2048 * (M_X * M_W + etaF32) ≤ Format.binary32.maxFiniteRat) :
    (fromBits32 (chunkDotF32 xChunk wChunk)).isFinite = true ∧
    (decode (fromBits32 (chunkDotF32 xChunk wChunk))).rat.abs ≤ 2048 * (M_X * M_W + etaF32) := by
  let B_elem := M_X * M_W + etaF32
  have hB_nn : 0 ≤ B_elem := Rat.le_of_lt (by have := Rat.mul_nonneg hMX hMW; have := etaF32_pos; grind)
  have hLaneBound : 32 * B_elem ≤ Format.binary32.maxFiniteRat :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (by decide : (32 : Rat) ≤ 2048) hB_nn) hBound
  have hLanes : ∀ v ∈ chunkLanesF32 xChunk wChunk,
      (fromBits32 v).isFinite = true ∧ (decode (fromBits32 v)).rat.abs ≤ 32 * B_elem := by
    intro v hv; unfold chunkLanesF32 at hv; rw [List.mem_map] at hv
    rcases hv with ⟨lane, _, rfl⟩
    exact fmaLaneChunk_finite_and_bound xChunk wChunk lane hMX hMW hx hw hLaneBound
  have hlen := chunkLanesF32_length xChunk wChunk
  have h31 : ((2 * (chunkLanesF32 xChunk wChunk).length - 1 : Nat) : Rat) * errFactor 4 * (32 * B_elem) ≤ 2048 * B_elem := by
    rw [hlen]
    have h1 := Rat.mul_le_mul_of_nonneg_left (errFactor_le_two (h := 4) (by decide)) (by decide : (0 : Rat) ≤ 31)
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 32) hB_nn)
    have h3 := Rat.mul_le_mul_of_nonneg_right (by decide : (1984 : Rat) ≤ 2048) hB_nn
    grind
  have ⟨hf, hb⟩ := leftSplitFold_add32v_finite_and_bound 4 (by decide) (32 * B_elem)
    (by have := Rat.mul_nonneg hMX hMW; have := etaF32_pos; grind)
    (chunkLanesF32 xChunk wChunk) (by omega) hLanes (Rat.le_trans h31 hBound)
  exact ⟨hf, Rat.le_trans hb h31⟩

/-- Shared helper establishing chunk-level finiteness/bounds AND tree-level overflow-freedom
for `dotChunkPartialsF32 xRow wCol K` (reused by both `dotF32_finite_of_bounded` and
`matmulF32_splitKPadded_invariant`). -/
private theorem dotChunkPartialsF32_bounds (xRow wCol : Array UInt32) (K : Nat)
    {M_X M_W : Rat} (hMX : 0 ≤ M_X) (hMW : 0 ≤ M_W) (hK : K < 2 ^ 40)
    (hx : ∀ (i : Nat) (hi : i < xRow.size),
      (fromBits32 (xRow[i]'hi)).isFinite = true ∧ (decode (fromBits32 (xRow[i]'hi))).rat.abs ≤ M_X)
    (hw : ∀ (i : Nat) (hi : i < wCol.size),
      (fromBits32 (wCol[i]'hi)).isFinite = true ∧ (decode (fromBits32 (wCol[i]'hi))).rat.abs ≤ M_W)
    (hBound : 64 * ((K : Rat) + 256) * (M_X * M_W + 1) ≤ Format.binary32.maxFiniteRat) :
    let B_chunk := 2048 * (M_X * M_W + etaF32)
    etaF32 ≤ B_chunk ∧
    (∀ v ∈ dotChunkPartialsF32 xRow wCol K,
      (fromBits32 v).isFinite = true ∧ (decode (fromBits32 v)).rat.abs ≤ B_chunk) ∧
    (∀ m : Nat, m ≤ numChunks K →
      ((2 * m - 1 : Nat) : Rat) * errFactor 32 * B_chunk ≤ Format.binary32.maxFiniteRat) := by
  let B_elem := M_X * M_W + etaF32
  let B_chunk := 2048 * B_elem
  have hEta1 : etaF32 ≤ 1 := by
    unfold etaF32; simpa using (RatPow.two_zpow_le_iff.mpr (by decide : (-149 : Int) ≤ 0))
  have hB_nn : 0 ≤ B_elem := Rat.le_of_lt (by have := Rat.mul_nonneg hMX hMW; have := etaF32_pos; grind)
  have hChunkMax : B_chunk ≤ Format.binary32.maxFiniteRat := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (by grind : B_elem ≤ M_X * M_W + 1) (by decide : (0 : Rat) ≤ 2048)
    have h2 : (2048 : Rat) ≤ 64 * ((K : Rat) + 256) := by have : (0 : Rat) ≤ (K : Rat) := Rat.natCast_nonneg; grind
    have h3 := Rat.mul_le_mul_of_nonneg_right h2 (by have := Rat.mul_nonneg hMX hMW; grind : (0 : Rat) ≤ M_X * M_W + 1)
    exact Rat.le_trans h1 (Rat.le_trans h3 hBound)
  refine ⟨by have := Rat.mul_nonneg hMX hMW; have := etaF32_pos; grind, ?_, ?_⟩
  · intro v hv; unfold dotChunkPartialsF32 at hv; rw [List.mem_map] at hv
    rcases hv with ⟨c, _, rfl⟩; unfold chunkPartialF32
    apply chunkDotF32_finite_and_bound _ _ hMX hMW _ _ hChunkMax
    · intro i hi
      have hidx : c * CHUNK_SIZE + i < xRow.size := by rw [Array.size_extract] at hi; omega
      have hget : (xRow.extract (c * CHUNK_SIZE) (c * CHUNK_SIZE + CHUNK_SIZE))[i]'hi = xRow[c * CHUNK_SIZE + i]'hidx := by
        simp [Array.getElem_extract]
      rw [hget]; exact hx _ hidx
    · intro i hi
      have hidx : c * CHUNK_SIZE + i < wCol.size := by rw [Array.size_extract] at hi; omega
      have hget : (wCol.extract (c * CHUNK_SIZE) (c * CHUNK_SIZE + CHUNK_SIZE))[i]'hi = wCol[c * CHUNK_SIZE + i]'hidx := by
        simp [Array.getElem_extract]
      rw [hget]; exact hw _ hidx
  · intro m hm
    have hnc_mul : 256 * numChunks K ≤ K + 256 := by unfold numChunks CHUNK_SIZE; omega
    have h1 : ((2 * m - 1 : Nat) : Rat) ≤ 2 * (numChunks K : Rat) := by
      have h' := Rat.natCast_le_natCast.mpr (by omega : 2 * m - 1 ≤ 2 * numChunks K)
      rw [Rat.natCast_mul] at h'; exact h'
    have h2 : ((2 * m - 1 : Nat) : Rat) * errFactor 32 ≤ 4 * (numChunks K : Rat) := by
      have ha := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_trans (by decide) (errFactor_ge_one 32))
      have hb := Rat.mul_le_mul_of_nonneg_left (errFactor_le_two (h := 32) (by decide))
        (by have : (0 : Rat) ≤ (numChunks K : Rat) := Rat.natCast_nonneg; grind : (0 : Rat) ≤ 2 * (numChunks K : Rat))
      grind
    have hncR : (256 : Rat) * (numChunks K : Rat) ≤ (K : Rat) + 256 := by
      have h' := Rat.natCast_le_natCast.mpr hnc_mul; rw [Rat.natCast_mul, Rat.natCast_add] at h'; exact h'
    have h3 : (4 * (numChunks K : Rat)) * B_chunk ≤ 32 * ((K : Rat) + 256) * B_elem := by
      have hle' := Rat.mul_le_mul_of_nonneg_left hncR (by decide : (0 : Rat) ≤ 32)
      have hmul := Rat.mul_le_mul_of_nonneg_right hle' hB_nn
      grind
    have hKnn : (0 : Rat) ≤ (K : Rat) + 256 := by have : (0 : Rat) ≤ (K : Rat) := Rat.natCast_nonneg; grind
    have h4 : 32 * ((K : Rat) + 256) * B_elem ≤ 64 * ((K : Rat) + 256) * (M_X * M_W + 1) := by
      have hb := Rat.mul_le_mul_of_nonneg_left (by grind : B_elem ≤ M_X * M_W + 1) (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 32) hKnn)
      have hc := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right (by decide : (32 : Rat) ≤ 64) hKnn)
        (by have := Rat.mul_nonneg hMX hMW; grind : (0 : Rat) ≤ M_X * M_W + 1)
      exact Rat.le_trans hb hc
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h2 (Rat.mul_nonneg (by decide) hB_nn))
      (Rat.le_trans h3 (Rat.le_trans h4 hBound))

/-- **Finiteness & Overflow-Freedom of Canonical `F32` Dot Product (`dotF32_finite_of_bounded`).** -/
theorem dotF32_finite_of_bounded (xRow wCol : Array UInt32) (K : Nat)
    {M_X M_W : Rat} (hMX : 0 ≤ M_X) (hMW : 0 ≤ M_W) (hK : K < 2 ^ 40)
    (hx : ∀ (i : Nat) (hi : i < xRow.size),
      (fromBits32 (xRow[i]'hi)).isFinite = true ∧ (decode (fromBits32 (xRow[i]'hi))).rat.abs ≤ M_X)
    (hw : ∀ (i : Nat) (hi : i < wCol.size),
      (fromBits32 (wCol[i]'hi)).isFinite = true ∧ (decode (fromBits32 (wCol[i]'hi))).rat.abs ≤ M_W)
    (hBound : 64 * ((K : Rat) + 256) * (M_X * M_W + 1) ≤ Format.binary32.maxFiniteRat) :
    (fromBits32 (dotF32 xRow wCol K)).isFinite = true ∧
    (fromBits32 (dotF32 xRow wCol K)).isNaN = false := by
  have ⟨hEta, hChunks, hTree⟩ := dotChunkPartialsF32_bounds xRow wCol K hMX hMW hK hx hw hBound
  have hlen : (dotChunkPartialsF32 xRow wCol K).length = numChunks K := by simp [dotChunkPartialsF32]
  have hnc_le : numChunks K ≤ 2 ^ 32 := by unfold numChunks CHUNK_SIZE; omega
  have ⟨hfin, _⟩ := leftSplitFold_add32v_finite_and_bound 32 (by decide) _ hEta
    (dotChunkPartialsF32 xRow wCol K) (by omega) hChunks (by rw [hlen]; exact hTree _ (Nat.le_refl _))
  exact ⟨hfin, Bits.isNaN_eq_false_of_isFinite hfin⟩

/-- **Whole-Row `MatMul` Finiteness & Non-NaN Theorem (`matmulF32_finite_of_bounded`):**
given bounded finite inputs `|x| ≤ M_X` and `|w| ≤ M_W` (with `K * M_X * M_W` safely below
`F32` max), every output of `matmulF32Row` (and hence `matmulF32Batch`/`matmulF32SplitK`)
is strictly finite and `¬isNaN`! -/
theorem matmulF32_finite_of_bounded (xRow : Array UInt32) (W : TensorF32) (N K : Nat)
    {M_X M_W : Rat} (hMX : 0 ≤ M_X) (hMW : 0 ≤ M_W) (hK : K < 2 ^ 40)
    (hx : ∀ (i : Nat) (hi : i < xRow.size),
      (fromBits32 (xRow[i]'hi)).isFinite = true ∧ (decode (fromBits32 (xRow[i]'hi))).rat.abs ≤ M_X)
    (hW : ∀ (i : Nat) (hi : i < W.data.size),
      (fromBits32 (W.data[i]'hi)).isFinite = true ∧ (decode (fromBits32 (W.data[i]'hi))).rat.abs ≤ M_W)
    (hBound : 64 * ((K : Rat) + 256) * (M_X * M_W + 1) ≤ Format.binary32.maxFiniteRat) :
    ∀ (n : Nat) (hn : n < (matmulF32Row xRow W N K).size),
      (fromBits32 ((matmulF32Row xRow W N K)[n]'hn)).isFinite = true ∧
      (fromBits32 ((matmulF32Row xRow W N K)[n]'hn)).isNaN = false := by
  intro n hn
  simp only [matmulF32Row, Array.getElem_ofFn]
  apply dotF32_finite_of_bounded xRow (W.row K n) K hMX hMW hK hx _ hBound
  intro i hi
  have hidx : n * K + i < W.data.size := by
    unfold Tensor.row Tensor.batchRow extractRow at hi; rw [Array.size_extract] at hi; omega
  have hget : (W.row K n)[i]'hi = W.data[n * K + i]'hidx := by simp [Tensor.row, Tensor.batchRow, extractRow]
  rw [hget]; exact hW _ hidx

/-- **Carbon `P1-3.1` Idle-Worker `-0.0f` Split-K Padding Theorem (`matmulF32_splitKPadded_invariant`):**
under the bounded finiteness hypothesis, padding idle Split-K worker slots with `-0.0f`
yields the EXACT bit-identical result of `matmulF32Row` for ANY `splitLog2` and ANY thread
count `nThreads` (including non-power-of-2 `nThreads = 3, 24`)! -/
theorem matmulF32_splitKPadded_invariant (splitLog2 nThreads : Nat)
    (xRow : Array UInt32) (W : TensorF32) (N K : Nat)
    {M_X M_W : Rat} (hMX : 0 ≤ M_X) (hMW : 0 ≤ M_W) (hK : K < 2 ^ 40)
    (hx : ∀ (i : Nat) (hi : i < xRow.size),
      (fromBits32 (xRow[i]'hi)).isFinite = true ∧ (decode (fromBits32 (xRow[i]'hi))).rat.abs ≤ M_X)
    (hW : ∀ (i : Nat) (hi : i < W.data.size),
      (fromBits32 (W.data[i]'hi)).isFinite = true ∧ (decode (fromBits32 (W.data[i]'hi))).rat.abs ≤ M_W)
    (hBound : 64 * ((K : Rat) + 256) * (M_X * M_W + 1) ≤ Format.binary32.maxFiniteRat) :
    matmulF32SplitKPadded splitLog2 nThreads xRow W N K = matmulF32Row xRow W N K := by
  unfold matmulF32SplitKPadded matmulF32Row; congr 1; funext n
  unfold dotF32SplitKPadded dotF32
  let chunks := dotChunkPartialsF32 xRow (W.row K n.val) K
  let active := (chunksOf (2 ^ splitLog2) chunks).map (leftSplitFold add32v f32NegZero)
  have hWn : ∀ (i : Nat) (hi : i < (W.row K n.val).size),
      (fromBits32 ((W.row K n.val)[i]'hi)).isFinite = true ∧
      (decode (fromBits32 ((W.row K n.val)[i]'hi))).rat.abs ≤ M_W := by
    intro i hi
    have hidx : n.val * K + i < W.data.size := by
      unfold Tensor.row Tensor.batchRow extractRow at hi; rw [Array.size_extract] at hi; omega
    have hget : (W.row K n.val)[i]'hi = W.data[n.val * K + i]'hidx := by simp [Tensor.row, Tensor.batchRow, extractRow]
    rw [hget]; exact hW _ hidx
  have ⟨hEta, hChunks, hTree⟩ := dotChunkPartialsF32_bounds xRow (W.row K n.val) K hMX hMW hK hx hWn hBound
  have hPairIter : ∀ t : Nat,
      (chunksOf (2 ^ t) chunks).map (leftSplitFold add32v f32NegZero) = Nat.repeat (pairPass add32v) t chunks := by
    intro t; induction t with
    | zero =>
      change (chunksOf 1 chunks).map (leftSplitFold add32v f32NegZero) = chunks
      rw [chunksOf_one, List.map_map]
      have : leftSplitFold add32v f32NegZero ∘ (fun x => [x]) = id := by funext x; rfl
      rw [this, List.map_id]
    | succ t ih => rw [chunksOf_pow2_succ_map_leftSplit add32v f32NegZero t chunks.length chunks rfl, ih]; rfl
  have hLenChunks : chunks.length = numChunks K := by simp [chunks, dotChunkPartialsF32]
  have hnc_le : numChunks K ≤ 2 ^ 32 := by unfold numChunks CHUNK_SIZE; omega
  have hAllPassFinite : ∀ (s : Nat) (v : UInt32),
      v ∈ Nat.repeat (pairPass add32v) s chunks → (fromBits32 v).isFinite = true := by
    intro s v hv; rw [← hPairIter s, List.mem_map] at hv; rcases hv with ⟨blk, hblk, rfl⟩
    have hBlkProp : ∀ (sz fuel : Nat) (zs : List UInt32),
        (∀ x ∈ zs, (fromBits32 x).isFinite = true ∧ (decode (fromBits32 x)).rat.abs ≤ 2048 * (M_X * M_W + etaF32)) →
        ∀ b ∈ chunkBySize sz fuel zs, b.length ≤ zs.length ∧
          (∀ x ∈ b, (fromBits32 x).isFinite = true ∧ (decode (fromBits32 x)).rat.abs ≤ 2048 * (M_X * M_W + etaF32)) := by
      intro sz fuel; induction fuel with
      | zero =>
        intro zs hzs b hb; cases zs with
        | nil => simp [chunkBySize] at hb
        | cons _ _ => simp only [chunkBySize, List.mem_singleton] at hb; subst hb; exact ⟨Nat.le_refl _, hzs⟩
      | succ _ ih =>
        intro zs hzs b hb; cases zs with
        | nil => simp [chunkBySize] at hb
        | cons _ _ =>
          simp only [chunkBySize] at hb; split at hb
          · simp only [List.mem_singleton] at hb; subst hb; exact ⟨Nat.le_refl _, hzs⟩
          · simp only [List.mem_cons] at hb; rcases hb with rfl | hmem
            · exact ⟨by rw [List.length_take]; exact Nat.min_le_right _ _, fun x hx => hzs x (List.mem_of_mem_take hx)⟩
            · have ⟨hl, hp⟩ := ih _ (fun x hx => hzs x (List.mem_of_mem_drop hx)) b hmem
              exact ⟨Nat.le_trans hl (by rw [List.length_drop]; omega), hp⟩
    have ⟨hblen, hbvals⟩ := hBlkProp (2 ^ s) chunks.length chunks hChunks blk hblk
    exact (leftSplitFold_add32v_finite_and_bound 32 (by decide) _ hEta blk (by omega) hbvals (hTree blk.length (by omega))).1
  have hPadStrip : ∀ (m : Nat) (s pad : Nat),
      (Nat.repeat (pairPass add32v) s chunks).length + pad = m →
      bottomUpLeftSplit add32v f32NegZero (Nat.repeat (pairPass add32v) s chunks ++ List.replicate pad f32NegZero) =
        bottomUpLeftSplit add32v f32NegZero (Nat.repeat (pairPass add32v) s chunks) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro s pad hm
      let ys := Nat.repeat (pairPass add32v) s chunks
      have hm' : ys.length + pad = m := hm
      change bottomUpLeftSplit add32v f32NegZero (ys ++ List.replicate pad f32NegZero) =
        bottomUpLeftSplit add32v f32NegZero ys
      by_cases hlen : ys.length + pad ≤ 1
      · cases hys : ys with
        | nil =>
          cases pad with
          | zero => rfl
          | succ p' =>
            have hp0 : p' = 0 := by rw [hys] at hlen; simp at hlen; omega
            subst hp0; rfl
        | cons y rest =>
          have hpair : rest = [] ∧ pad = 0 := by
            rw [hys] at hlen; cases rest with
            | nil => exact ⟨rfl, by simp at hlen; omega⟩
            | cons _ _ => simp at hlen; omega
          rcases hpair with ⟨rfl, rfl⟩; simp
      · obtain ⟨pad', hpp⟩ := pairPass_append_rightId_aux add32v
          (fun x => (fromBits32 x).isFinite = true) f32NegZero f32NegZero_isFinite
          add32v_negZero_right ys.length ys pad rfl (hAllPassFinite s)
        have hlt : (pairPass add32v ys).length + pad' < m := by
          have h1 := congrArg List.length hpp
          rw [pairPass_length, List.length_append, List.length_replicate,
              List.length_append, List.length_replicate, hm'] at h1; omega
        have hstep_ys : pairPass add32v ys = Nat.repeat (pairPass add32v) (s + 1) chunks := rfl
        rw [← bottomUpLeftSplit_pairPass add32v f32NegZero (ys ++ List.replicate pad f32NegZero),
            hpp, hstep_ys,
            ih ((Nat.repeat (pairPass add32v) (s + 1) chunks).length + pad') (by simpa [hstep_ys] using hlt) (s + 1) pad' rfl,
            ← hstep_ys, bottomUpLeftSplit_pairPass]
  change leftSplitFold add32v f32NegZero (active ++ List.replicate (nThreads - active.length) f32NegZero) =
    leftSplitFold add32v f32NegZero chunks
  rw [← bottomUpLeftSplit_eq_leftSplitFold, ← bottomUpLeftSplit_eq_leftSplitFold]
  have hact : active = Nat.repeat (pairPass add32v) splitLog2 chunks := hPairIter splitLog2
  rw [hact, hPadStrip _ splitLog2 (nThreads - (Nat.repeat (pairPass add32v) splitLog2 chunks).length) rfl,
      ← hact, bottomUpLeftSplit_eq_leftSplitFold, bottomUpLeftSplit_eq_leftSplitFold]
  exact leftSplit_powerOfTwo_splitK_eq_seq add32v f32NegZero splitLog2 chunks

/-! ## Track B: Exact Integer Superaccumulator MatMuls (`INT8 → Int32` & `FP8 E4M3FN → Int64`) -/

private theorem foldl_monoid_shift {α : Type} (add : α → α → α) (zero : α)
    (hAssoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hZeroL : ∀ a, add zero a = a) (hZeroR : ∀ a, add a zero = a) :
    ∀ (xs : List α) (init : α), xs.foldl add init = add init (xs.foldl add zero)
  | [], init => (hZeroR init).symm
  | x :: rest, init => by
      simp only [List.foldl_cons, hZeroL]
      rw [foldl_monoid_shift add zero hAssoc hZeroL hZeroR rest (add init x),
          foldl_monoid_shift add zero hAssoc hZeroL hZeroR rest x, hAssoc]

private theorem foldl_monoid_perm {α : Type} (add : α → α → α)
    (hAssoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hComm : ∀ a b, add a b = add b a) {xs ys : List α} (hp : xs.Perm ys) :
    ∀ init : α, xs.foldl add init = ys.foldl add init := by
  induction hp with
  | nil => intro _; rfl
  | cons _ _ ih => intro init; simp only [List.foldl_cons]; exact ih (add init _)
  | swap x y _ => intro init; simp only [List.foldl_cons]; rw [hAssoc, hComm y x, ← hAssoc]
  | trans _ _ ih1 ih2 => intro init; exact (ih1 init).trans (ih2 init)

private theorem foldl_monoid_partition {α β : Type} (add : α → α → α) (zero : α)
    (hAssoc : ∀ a b c, add (add a b) c = add a (add b c)) (hComm : ∀ a b, add a b = add b a)
    (hZeroL : ∀ a, add zero a = a) (hZeroR : ∀ a, add a zero = a)
    (f : β → α) (parts : List (List β)) (target : List β) (hPerm : parts.flatten.Perm target) :
    (parts.map (fun p => (p.map f).foldl add zero)).foldl add zero = (target.map f).foldl add zero := by
  have hFlat : ∀ ps : List (List β),
      (ps.map (fun p => (p.map f).foldl add zero)).foldl add zero = (ps.flatten.map f).foldl add zero := by
    intro ps; induction ps with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, List.foldl_cons, hZeroL, List.flatten_cons, List.map_append, List.foldl_append]
      rw [foldl_monoid_shift add zero hAssoc hZeroL hZeroR _ ((p.map f).foldl add zero), ih,
          ← foldl_monoid_shift add zero hAssoc hZeroL hZeroR _ ((p.map f).foldl add zero)]
  rw [hFlat parts]; exact foldl_monoid_perm add hAssoc hComm (hPerm.map f) zero

private theorem leftSplitFold_eq_foldl_monoid {α : Type} (add : α → α → α) (zero : α)
    (hAssoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hZeroL : ∀ a, add zero a = a) (hZeroR : ∀ a, add a zero = a) :
    ∀ xs : List α, leftSplitFold add zero xs = xs.foldl add zero := by
  intro xs
  have haux : ∀ n (ys : List α), ys.length = n → leftSplitFold add zero ys = ys.foldl add zero := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ys hlen; cases ys with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => simp [leftSplitFold_singleton, hZeroL]
        | cons b rest' =>
          let zs := a :: b :: rest'
          have hlen' : zs.length = n := hlen
          have hge2 : 2 ≤ zs.length := by simp [zs]
          have ⟨_, hmidLt, _⟩ := leftSplitMid_spec hge2; have hmidPos := leftSplitMid_pos zs.length
          rw [leftSplitFold_split add zero zs hge2,
              ih _ (by rw [List.length_take_of_le (by omega)]; omega) _ rfl,
              ih _ (by rw [List.length_drop]; omega) _ rfl,
              ← foldl_monoid_shift add zero hAssoc hZeroL hZeroR, ← List.foldl_append, List.take_append_drop]
  exact haux xs.length xs rfl

private theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hNil : P []) (hSnoc : ∀ xs x, P xs → P (xs ++ [x])) : ∀ xs, P xs := by
  intro xs
  have h : ∀ ys : List α, P ys.reverse := by
    intro ys; induction ys with
    | nil => exact hNil
    | cons y rest ih => simpa [List.reverse_cons] using hSnoc rest.reverse y ih
  simpa [List.reverse_reverse] using h xs.reverse

/-! ### Track B.1: `INT8 → Int32` Exact Quire MatMul (`K ≤ 2^17`) -/

@[inline] def i8Term (xRow wCol : Array UInt8) (k : Nat) : QuireI32 :=
  QuireI32.ofInt ((xRow[k]?.getD 0).toBitVec.toInt * (wCol[k]?.getD 0).toBitVec.toInt)

def dotI8Quire (xRow wCol : Array UInt8) (K : Nat) : QuireI32 :=
  ((List.range K).map (i8Term xRow wCol)).foldl QuireI32.add QuireI32.zero

def dotI8QuirePartition (parts : List (List Nat)) (xRow wCol : Array UInt8) : QuireI32 :=
  (parts.map (fun p => (p.map (i8Term xRow wCol)).foldl QuireI32.add QuireI32.zero)).foldl
    QuireI32.add QuireI32.zero

def matmulI8QuireRow (xRow : Array UInt8) (W : TensorI8) (N K : Nat) : Array QuireI32 :=
  Array.ofFn (n := N) fun n => dotI8Quire xRow (W.row K n.val) K

def matmulI8QuireBatch (X W : TensorI8) (B N K : Nat) : Array (Array QuireI32) :=
  Array.ofFn (n := B) fun b => matmulI8QuireRow (X.row K b.val) W N K

def matmulI8QuireSplitK (parts : List (List Nat)) (xRow : Array UInt8)
    (W : TensorI8) (N K : Nat) : Array QuireI32 :=
  Array.ofFn (n := N) fun n => dotI8QuirePartition parts xRow (W.row K n.val)

@[inline] def quireI32ToF32 (q : QuireI32) : UInt32 := (ofInt32 q.toInt).1

theorem quireI32_zero_add (a : QuireI32) : QuireI32.add QuireI32.zero a = a := by
  rw [QuireI32.add_comm, QuireI32.add_zero]

theorem matmulI8Quire_batch_invariant (X W : TensorI8) (B N K b : Nat) (hb : b < B) :
    (matmulI8QuireBatch X W B N K)[b]'(by simp [matmulI8QuireBatch, hb]) =
      matmulI8QuireRow (X.row K b) W N K := by simp [matmulI8QuireBatch]

/-- **`matmulI8Quire_splitK_arbitrary_invariant` (0% Split-K Overhead!):**
for **ANY** partition `parts` of `0..K` (`parts.flatten.Perm (List.range K)` — arbitrary
non-power-of-2 Split-K, arbitrary thread count `nThreads`, arbitrary batch size `B`!),
`matmulI8QuireSplitK` equals `matmulI8QuireRow` **bit-for-bit**! -/
theorem matmulI8Quire_splitK_arbitrary_invariant (parts : List (List Nat))
    (xRow : Array UInt8) (W : TensorI8) (N K : Nat) (hPart : parts.flatten.Perm (List.range K)) :
    matmulI8QuireSplitK parts xRow W N K = matmulI8QuireRow xRow W N K := by
  unfold matmulI8QuireSplitK matmulI8QuireRow; congr 1; funext n
  unfold dotI8QuirePartition dotI8Quire
  exact foldl_monoid_partition QuireI32.add QuireI32.zero QuireI32.add_assoc QuireI32.add_comm
    quireI32_zero_add QuireI32.add_zero (i8Term xRow (W.row K n.val)) parts (List.range K) hPart

theorem dotI8QuirePartition_bottomUp_eq (parts : List (List Nat))
    (xRow wCol : Array UInt8) (K : Nat) (hPart : parts.flatten.Perm (List.range K)) :
    bottomUpLeftSplit QuireI32.add QuireI32.zero
        (parts.map (fun p => (p.map (i8Term xRow wCol)).foldl QuireI32.add QuireI32.zero)) =
      dotI8Quire xRow wCol K := by
  rw [bottomUpLeftSplit_eq_leftSplitFold,
      leftSplitFold_eq_foldl_monoid QuireI32.add QuireI32.zero QuireI32.add_assoc quireI32_zero_add QuireI32.add_zero]
  exact foldl_monoid_partition QuireI32.add QuireI32.zero QuireI32.add_assoc QuireI32.add_comm
    quireI32_zero_add QuireI32.add_zero (i8Term xRow wCol) parts (List.range K) hPart

/-- **Exact Mathematical `ℤ` Dot Product (`dotI8Quire_exact_int`, `K ≤ 2^17 - 1 = 131,071`).** -/
theorem dotI8Quire_exact_int (xRow wCol : Array UInt8) (K : Nat) (hK : K ≤ 131071) :
    (dotI8Quire xRow wCol K).toInt =
      ((List.range K).map fun k =>
        i8ToInt (xRow[k]?.getD 0) * i8ToInt (wCol[k]?.getD 0)).foldl (· + ·) 0 := by
  have haux : ∀ (ks : List Nat), ks.length ≤ 131071 →
      let q := (ks.map (i8Term xRow wCol)).foldl QuireI32.add QuireI32.zero
      let s := (ks.map fun k => i8ToInt (xRow[k]?.getD 0) * i8ToInt (wCol[k]?.getD 0)).foldl (· + ·) 0
      q.toInt = s ∧ -((ks.length : Int) * 16384) ≤ s ∧ s ≤ (ks.length : Int) * 16384 := by
    intro ks; induction ks using list_snoc_ind with
    | hNil => intro _; simp [QuireI32.zero, QuireI32.toInt]
    | hSnoc rest k ih =>
      intro hlen
      have ⟨hq, hlo, hhi⟩ := ih (by simp at hlen; omega)
      simp only [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.length_append, List.length_singleton] at hlen ⊢
      have hp' := QuireI32.mulI8_bound (xRow[k]?.getD 0).toBitVec (wCol[k]?.getD 0).toBitVec
      have hp : -16384 ≤ i8ToInt (xRow[k]?.getD 0) * i8ToInt (wCol[k]?.getD 0) ∧
          i8ToInt (xRow[k]?.getD 0) * i8ToInt (wCol[k]?.getD 0) ≤ 16384 := hp'
      have hterm : (i8Term xRow wCol k).toInt = i8ToInt (xRow[k]?.getD 0) * i8ToInt (wCol[k]?.getD 0) :=
        QuireI32.toInt_ofInt_eq (by omega) (by omega)
      have hadd := QuireI32.toInt_add_exact
        ((rest.map (i8Term xRow wCol)).foldl QuireI32.add QuireI32.zero)
        (i8Term xRow wCol k) (by rw [hq, hterm]; omega) (by rw [hq, hterm]; omega)
      rw [hadd, hq, hterm]; exact ⟨rfl, by omega, by omega⟩
  exact (haux (List.range K) (by simp; omega)).1

/-! ### Track B.2: `FP8 E4M3FN → Int64` Exact Quire MatMul (`K ≤ 2^27`) -/

@[inline] def optQuireI64Zero : Option QuireI64 := some QuireI64.zero

@[inline] def optQuireI64Add : Option QuireI64 → Option QuireI64 → Option QuireI64
  | some a, some b => some (QuireI64.add a b)
  | _, _ => none

theorem optQuireI64Add_assoc (a b c : Option QuireI64) :
    optQuireI64Add (optQuireI64Add a b) c = optQuireI64Add a (optQuireI64Add b c) := by
  cases a <;> cases b <;> cases c <;> simp [optQuireI64Add, QuireI64.add_assoc]

theorem optQuireI64Add_comm (a b : Option QuireI64) : optQuireI64Add a b = optQuireI64Add b a := by
  cases a <;> cases b <;> simp [optQuireI64Add, QuireI64.add_comm]

theorem optQuireI64Add_zero (a : Option QuireI64) : optQuireI64Add a optQuireI64Zero = a := by
  cases a <;> simp [optQuireI64Add, optQuireI64Zero, QuireI64.add_zero]

theorem optQuireI64Zero_add (a : Option QuireI64) : optQuireI64Add optQuireI64Zero a = a := by
  rw [optQuireI64Add_comm, optQuireI64Add_zero]

@[inline] def fp8Term? (xRow wCol : Array UInt8) (k : Nat) : Option QuireI64 :=
  match fp8ToScaledInt? (xRow[k]?.getD 0), fp8ToScaledInt? (wCol[k]?.getD 0) with
  | some ka, some kb => some (QuireI64.ofInt (ka * kb))
  | _, _ => none

def dotFP8Quire? (xRow wCol : Array UInt8) (K : Nat) : Option QuireI64 :=
  ((List.range K).map (fp8Term? xRow wCol)).foldl optQuireI64Add optQuireI64Zero

def dotFP8QuirePartition? (parts : List (List Nat)) (xRow wCol : Array UInt8) : Option QuireI64 :=
  (parts.map (fun p => (p.map (fp8Term? xRow wCol)).foldl optQuireI64Add optQuireI64Zero)).foldl
    optQuireI64Add optQuireI64Zero

def matmulFP8QuireRow (xRow : Array UInt8) (W : TensorFP8) (N K : Nat) : Array (Option QuireI64) :=
  Array.ofFn (n := N) fun n => dotFP8Quire? xRow (W.row K n.val) K

def matmulFP8QuireBatch (X W : TensorFP8) (B N K : Nat) : Array (Array (Option QuireI64)) :=
  Array.ofFn (n := B) fun b => matmulFP8QuireRow (X.row K b.val) W N K

def matmulFP8QuireSplitK (parts : List (List Nat)) (xRow : Array UInt8)
    (W : TensorFP8) (N K : Nat) : Array (Option QuireI64) :=
  Array.ofFn (n := N) fun n => dotFP8QuirePartition? parts xRow (W.row K n.val)

/-- Exact single-rounding `QuireI64 → F32`: scales `q.toInt` by exact power-of-2 `2^(-18)` (`0x3680_0000`). -/
@[inline] def quireI64ToF32 (q : QuireI64) : UInt32 := mul32v (ofInt32 q.toInt).1 0x3680_0000

theorem matmulFP8Quire_batch_invariant (X W : TensorFP8) (B N K b : Nat) (hb : b < B) :
    (matmulFP8QuireBatch X W B N K)[b]'(by simp [matmulFP8QuireBatch, hb]) =
      matmulFP8QuireRow (X.row K b) W N K := by simp [matmulFP8QuireBatch]

/-- **`matmulFP8Quire_splitK_arbitrary_invariant` (0% Split-K Overhead!):**
for **ANY** partition `parts` of `0..K` (`parts.flatten.Perm (List.range K)` — arbitrary
non-power-of-2 Split-K, arbitrary thread count `nThreads`, arbitrary batch size `B`!),
`matmulFP8QuireSplitK` equals `matmulFP8QuireRow` **bit-for-bit**! -/
theorem matmulFP8Quire_splitK_arbitrary_invariant (parts : List (List Nat))
    (xRow : Array UInt8) (W : TensorFP8) (N K : Nat) (hPart : parts.flatten.Perm (List.range K)) :
    matmulFP8QuireSplitK parts xRow W N K = matmulFP8QuireRow xRow W N K := by
  unfold matmulFP8QuireSplitK matmulFP8QuireRow; congr 1; funext n
  unfold dotFP8QuirePartition? dotFP8Quire?
  exact foldl_monoid_partition optQuireI64Add optQuireI64Zero
    optQuireI64Add_assoc optQuireI64Add_comm optQuireI64Zero_add optQuireI64Add_zero
    (fp8Term? xRow (W.row K n.val)) parts (List.range K) hPart

theorem dotFP8QuirePartition?_bottomUp_eq (parts : List (List Nat))
    (xRow wCol : Array UInt8) (K : Nat) (hPart : parts.flatten.Perm (List.range K)) :
    bottomUpLeftSplit optQuireI64Add optQuireI64Zero
        (parts.map (fun p => (p.map (fp8Term? xRow wCol)).foldl optQuireI64Add optQuireI64Zero)) =
      dotFP8Quire? xRow wCol K := by
  rw [bottomUpLeftSplit_eq_leftSplitFold,
      leftSplitFold_eq_foldl_monoid optQuireI64Add optQuireI64Zero
        optQuireI64Add_assoc optQuireI64Zero_add optQuireI64Add_zero]
  exact foldl_monoid_partition optQuireI64Add optQuireI64Zero
    optQuireI64Add_assoc optQuireI64Add_comm optQuireI64Zero_add optQuireI64Add_zero
    (fp8Term? xRow wCol) parts (List.range K) hPart

/-- Fail-closed NaN rejection: if any element `k < K` is `FP8 E4M3FN` NaN (`0x7F`/`0xFF`),
`dotFP8Quire?` returns `none`! -/
theorem dotFP8Quire?_rejects_nan (xRow wCol : Array UInt8) (K k : Nat) (hk : k < K)
    (hnan : fp8ToScaledInt? (xRow[k]?.getD 0) = none ∨ fp8ToScaledInt? (wCol[k]?.getD 0) = none) :
    dotFP8Quire? xRow wCol K = none := by
  have hterm_none : fp8Term? xRow wCol k = none := by
    unfold fp8Term?; rcases hnan with hx | hw
    · simp [hx]
    · cases fp8ToScaledInt? (xRow[k]?.getD 0) <;> simp [hw]
  have hmem : none ∈ (List.range K).map (fp8Term? xRow wCol) :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr hk, hterm_none⟩
  have hfold_none : ∀ (xs : List (Option QuireI64)) (init : Option QuireI64),
      (init = none ∨ none ∈ xs) → xs.foldl optQuireI64Add init = none := by
    intro xs; induction xs with
    | nil => intro init h; rcases h with rfl | hm; rfl; cases hm
    | cons x _ ih =>
      intro init h; simp only [List.foldl_cons]; apply ih
      rcases h with rfl | hm
      · exact Or.inl (by cases x <;> rfl)
      · simp only [List.mem_cons] at hm; rcases hm with rfl | hrest
        · exact Or.inl (by cases init <;> rfl)
        · exact Or.inr hrest
  exact hfold_none _ optQuireI64Zero (Or.inr hmem)

/-- **Exact Mathematical `ℚ` Dot Product (`dotFP8Quire?_exact_rat`, `K ≤ 2^27`):**
zero overflow, zero rounding error! -/
theorem dotFP8Quire?_exact_rat (xRow wCol : Array UInt8) (K : Nat) (hK : K ≤ 2 ^ 27)
    (hx : ∀ k < K, ∃ ka, fp8ToScaledInt? (xRow[k]?.getD 0) = some ka)
    (hw : ∀ k < K, ∃ kb, fp8ToScaledInt? (wCol[k]?.getD 0) = some kb) :
    ∃ q : QuireI64,
      dotFP8Quire? xRow wCol K = some q ∧
      q.toRat =
        ((List.range K).map fun k =>
          (E4M3FN.toRat? (xRow[k]?.getD 0).toBitVec).getD 0 *
          (E4M3FN.toRat? (wCol[k]?.getD 0).toBitVec).getD 0).foldl (· + ·) 0 := by
  have h512 : ((512 : Rat)⁻¹) * ((512 : Rat)⁻¹) = (262144 : Rat)⁻¹ := by
    have hnz : (512 : Rat) ≠ 0 := by intro h; have := congrArg Rat.num h; simp at this
    have h262nz : (262144 : Rat) ≠ 0 := by intro h; have := congrArg Rat.num h; simp at this
    have h262 : (262144 : Rat) = 512 * 512 := by
      change ((262144 : Nat) : Rat) = ((512 : Nat) : Rat) * ((512 : Nat) : Rat)
      rw [← Rat.natCast_mul]
    have hmul : ((512 : Rat) * 512) * ((512 : Rat)⁻¹ * (512 : Rat)⁻¹) = 1 := by
      calc (512 : Rat) * 512 * ((512 : Rat)⁻¹ * (512 : Rat)⁻¹)
          = (512 : Rat) * ((512 : Rat) * (512 : Rat)⁻¹) * (512 : Rat)⁻¹ := by simp only [Rat.mul_assoc]
        _ = (512 : Rat) * 1 * (512 : Rat)⁻¹ := by rw [Rat.mul_inv_cancel 512 hnz]
        _ = (512 : Rat) * (512 : Rat)⁻¹ := by rw [Rat.mul_one]
        _ = 1 := Rat.mul_inv_cancel 512 hnz
    calc ((512 : Rat)⁻¹) * ((512 : Rat)⁻¹)
        = (262144 : Rat)⁻¹ * ((262144 : Rat) * ((512 : Rat)⁻¹ * (512 : Rat)⁻¹)) := by
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel 262144 h262nz, Rat.one_mul]
      _ = (262144 : Rat)⁻¹ * 1 := by rw [h262, hmul]
      _ = (262144 : Rat)⁻¹ := Rat.mul_one _
  have haux : ∀ (ks : List Nat), ks.length ≤ 2 ^ 27 →
      (∀ k ∈ ks, (∃ ka, fp8ToScaledInt? (xRow[k]?.getD 0) = some ka) ∧
                 (∃ kb, fp8ToScaledInt? (wCol[k]?.getD 0) = some kb)) →
      ∃ q : QuireI64,
        (ks.map (fp8Term? xRow wCol)).foldl optQuireI64Add optQuireI64Zero = some q ∧
        -((ks.length : Int) * 52613349376) ≤ q.toInt ∧ q.toInt ≤ (ks.length : Int) * 52613349376 ∧
        q.toRat =
          (ks.map fun k =>
            (E4M3FN.toRat? (xRow[k]?.getD 0).toBitVec).getD 0 *
            (E4M3FN.toRat? (wCol[k]?.getD 0).toBitVec).getD 0).foldl (· + ·) 0 := by
    intro ks; induction ks using list_snoc_ind with
    | hNil => intro _ _; exact ⟨QuireI64.zero, rfl, by decide, by decide, by unfold QuireI64.toRat; simp [QuireI64.zero, QuireI64.toInt, Rat.div_def]⟩
    | hSnoc rest k ih =>
      intro hlen hall
      have ⟨q, hq, hlo, hhi, hrat⟩ := ih (by simp at hlen; omega) (fun j hj => hall j (List.mem_append_left _ hj))
      have ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩ := hall k (List.mem_append_right _ List.mem_cons_self)
      have hpb := QuireI64.e4m3_prod_bound (E4M3FN.toIntScaled?_bound _ ka hka) (E4M3FN.toIntScaled?_bound _ kb hkb)
      have hlen' : rest.length + 1 ≤ 2 ^ 27 := by simpa using hlen
      have hterm : fp8Term? xRow wCol k = some (QuireI64.ofInt (ka * kb)) := by unfold fp8Term?; rw [hka, hkb]
      have hofInt : (QuireI64.ofInt (ka * kb)).toInt = ka * kb := QuireI64.toInt_ofInt_eq (by omega) (by omega)
      have haddInt : (QuireI64.add q (QuireI64.ofInt (ka * kb))).toInt = q.toInt + ka * kb := by
        unfold QuireI64.add QuireI64.toInt; rw [BitVec.toInt_add]
        have hbm := bmod_eq_self_of_bounds (w := 64) (x := q.toInt + (QuireI64.ofInt (ka * kb)).toInt) (by decide)
          (by rw [hofInt]; omega) (by rw [hofInt]; omega)
        change (q.toInt + (QuireI64.ofInt (ka * kb)).toInt).bmod (2 ^ 64) = q.toInt + ka * kb
        rw [hbm, hofInt]
      refine ⟨QuireI64.add q (QuireI64.ofInt (ka * kb)), ?_, ?_, ?_, ?_⟩
      · simp only [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, hq, hterm, optQuireI64Add]
      · simp only [List.length_append, List.length_singleton]; rw [haddInt]; omega
      · simp only [List.length_append, List.length_singleton]; rw [haddInt]; omega
      · simp only [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [← hrat]
        have hra : (E4M3FN.toRat? (xRow[k]?.getD 0).toBitVec).getD 0 = (ka : Rat) / 512 := by
          unfold E4M3FN.toRat?; unfold fp8ToScaledInt? at hka; rw [hka]; rfl
        have hrb : (E4M3FN.toRat? (wCol[k]?.getD 0).toBitVec).getD 0 = (kb : Rat) / 512 := by
          unfold E4M3FN.toRat?; unfold fp8ToScaledInt? at hkb; rw [hkb]; rfl
        rw [hra, hrb]; unfold QuireI64.toRat QuireI64.quantumDenom
        rw [haddInt, Rat.intCast_add, Rat.intCast_mul, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
        change (q.toInt : Rat) * (262144 : Rat)⁻¹ + (ka : Rat) * (kb : Rat) * (262144 : Rat)⁻¹ =
          (q.toInt : Rat) * (262144 : Rat)⁻¹ + (ka : Rat) * (512 : Rat)⁻¹ * ((kb : Rat) * (512 : Rat)⁻¹)
        rw [← h512]; grind
  obtain ⟨q, hq, _, _, hrat⟩ := haux (List.range K) (by simp; omega)
    (fun k hk => ⟨hx k (List.mem_range.mp hk), hw k (List.mem_range.mp hk)⟩)
  exact ⟨q, hq, hrat⟩

end IxNN
