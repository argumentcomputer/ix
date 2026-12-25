/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFPReal.Basic
import IxFPReal.Rump
import IxFPReal.ErrorFree
import IxNN.Tensor
import IxNN.MatMul

/-!
# `IxFPReal.WholeNetBound`: Compositional `WholeNetRealErrorBound` for Multi-Layer `IxNN` Blocks

Ties executable `IxFP.Spec` / `IxNN` multi-layer neural-network forward passes
(`IxNN.matmulF32Row` / `matmulF32Batch` / `matmulF32SplitK` with canonical `leftSplit`
reduction + bounded Lipschitz activation + `add32v` residual connection) directly to
ideal exact `ℝ` linear algebra!

## Main Definitions
* `BoundedLipschitzAct`: executable `F32` activation with Lipschitz constant `lip`,
  approximation error `err`, and finiteness preservation, with built-in exact instances
  `idAct` (`lip = 1, err = 0`) and `reluAct` (`f32Relu`, `lip = 1, err = 0`)!
* `IxNNResidualBlock d`: deterministic `IxNN` residual layer `y = act(W · x) + x`
  executing `IxNN.matmulF32Row` (`leftSplit` FMA tree) + `act.exec` + `IxFP.Word.add32v`
* `execResidualBlock` / `idealResidualBlock` and multi-layer `execNetF32` / `idealNetReal`
* `blockAmp` and `blockRoundErr`: single-block amplification and **logarithmic**
  `O((20 + ⌈log₂(numChunks d)⌉) · u_f32)` rounding budget

## Main Theorems
* `ixnnResidualBlock_real_error`: single-block finiteness + `ℓ_∞` forward error bound
* **`WholeNetRealErrorBound`**: compositional `ℝ` forward error bound for an arbitrary
  `L`-layer stack of heterogeneous `IxNN` residual blocks!
* **`WholeNetRealErrorBound_uniform`**: closed-form geometric-series bound
  `α^L · δ₀ + β · ∑_{j < L} α^j` for uniform layer envelopes `(α, β)`!
* **`WholeNetBatchSplitKRealErrorBound`**: proves that batch prefill (`IxNN.matmulF32Batch`)
  and aligned power-of-2 decode Split-K (`IxNN.matmulF32SplitK`) satisfy the exact same
  `ℝ` forward error bound!
* **`WholeNetFP8QuireLayerBound`**: proves that an `FP8 E4M3FN → QuireI64` matmul layer
  (`IxNN.matmulFP8QuireRow`, `K ≤ 2^27`) with single final `F32` rounding has **0**
  accumulation error and total `ℓ_∞` error `≤ u_f32 * |idealDot| + η_f32`, independent of `K`!
-/

set_option autoImplicit false

noncomputable section

namespace IxFPReal

open scoped BigOperators
open IEEEFloat X86Float IxFP.Spec IxFP.Word IxNN

/-! ## Ideal Exact `ℝ` Matrix-Vector Operations & `ℓ_∞` Induced Operator Norm -/

/-- Exact real entry `W[i, k]` of a row-major `[N, K]` `TensorF32`. -/
def matEntryReal (W : TensorF32) (K i k : ℕ) : ℝ :=
  f32ToReal ((W.row K i)[k]?.getD IxNN.f32PosZero)

/-- Exact `ℝ` matrix-vector product `(W · x)_i = ∑_{k < K} x_k * W_{i, k}`. -/
def idealMatVec (W : TensorF32) (K : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, x k * matEntryReal W K i k

/-- `ℓ_1` norm of row `i` of `W`: `∑_{k < K} |W_{i, k}|` (its max over `i` is `‖W‖_∞`). -/
def rowL1Norm (W : TensorF32) (K i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, |matEntryReal W K i k|

theorem rowL1Norm_nonneg (W : TensorF32) (K i : ℕ) : 0 ≤ rowL1Norm W K i :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem idealMatVec_sub_bound (W : TensorF32) (K i : ℕ) (x y : ℕ → ℝ) {δ : ℝ}
    (hδ : ∀ k < K, |x k - y k| ≤ δ) :
    |idealMatVec W K x i - idealMatVec W K y i| ≤ rowL1Norm W K i * δ := by
  unfold idealMatVec rowL1Norm
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  calc |∑ k ∈ Finset.range K, (x k * matEntryReal W K i k - y k * matEntryReal W K i k)|
      ≤ ∑ k ∈ Finset.range K, |x k * matEntryReal W K i k - y k * matEntryReal W K i k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range K, |matEntryReal W K i k| * δ := by
        apply Finset.sum_le_sum
        intro k hk
        have hlt : k < K := Finset.mem_range.mp hk
        have heq : x k * matEntryReal W K i k - y k * matEntryReal W K i k =
            (x k - y k) * matEntryReal W K i k := by ring
        rw [heq, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hδ k hlt) (abs_nonneg _)

theorem idealMatVec_mass_bound (W : TensorF32) (K i : ℕ) (x : ℕ → ℝ) {M : ℝ}
    (hM : ∀ k < K, |x k| ≤ M) :
    ∑ k ∈ Finset.range K, |x k * matEntryReal W K i k| ≤ rowL1Norm W K i * M := by
  unfold rowL1Norm
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hM k (Finset.mem_range.mp hk)) (abs_nonneg _)

/-! ## Bounded Lipschitz Activations (`BoundedLipschitzAct`, `idAct`, `reluAct`) -/

/-- Executable deterministic `F32` activation function tied to an ideal `lip`-Lipschitz
real function with per-element rounding/approximation error at most `err`. -/
structure BoundedLipschitzAct where
  exec : UInt32 → UInt32
  ideal : ℝ → ℝ
  lip : ℝ
  err : ℝ
  lip_nonneg : 0 ≤ lip
  err_nonneg : 0 ≤ err
  finite_pres : ∀ u, (fromBits32 u).isFinite = true → (fromBits32 (exec u)).isFinite = true
  lip_bound : ∀ x y : ℝ, |ideal x - ideal y| ≤ lip * |x - y|
  approx_bound : ∀ u, (fromBits32 u).isFinite = true →
    |f32ToReal (exec u) - ideal (f32ToReal u)| ≤ err

/-- Identity activation (`lip = 1`, `err = 0`, exact). -/
def idAct : BoundedLipschitzAct where
  exec := id
  ideal := id
  lip := 1
  err := 0
  lip_nonneg := zero_le_one
  err_nonneg := le_rfl
  finite_pres := fun _ h => h
  lip_bound := fun _ _ => by simp
  approx_bound := fun _ _ => by simp

/-- Branchless deterministic `F32` ReLU (`u < 0 ↦ +0.0f`, `u ≥ 0 ↦ u`): exact `max x 0`! -/
@[inline] def f32Relu (u : UInt32) : UInt32 :=
  if (u &&& 0x8000_0000) != 0 then IxNN.f32PosZero else u

private theorem u32_sign_bit_iff (u : UInt32) :
    ((u &&& 0x8000_0000) != 0) = (fromBits32 u).sign := by
  have hlt : u.toNat < 2 ^ 32 := u.toBitVec.isLt
  have hdiv : u.toNat / 2 ^ 31 = 0 ∨ u.toNat / 2 ^ 31 = 1 := by omega
  have hand : (u &&& 0x8000_0000).toNat = if u.toNat / 2 ^ 31 = 0 then 0 else 0x8000_0000 := by
    rw [UInt32.toNat_and]
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
    by_cases hi : i = 31
    · subst hi
      have hx31 : u.toNat.testBit 31 = decide (u.toNat / 2 ^ 31 = 1) := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        rcases hdiv with h | h <;> rw [h] <;> decide
      rcases hdiv with h | h <;> simp only [hx31, h] <;> decide
    · have h0 : (0x8000_0000 : Nat).testBit i = false := by
        change (2 ^ 31 : Nat).testBit i = false
        rw [Nat.testBit_two_pow]; simp [Ne.symm hi]
      split <;> simp [h0]
  have hsign : (fromBits32 u).sign = (u.toNat / 2 ^ 31 % 2 == 1) := rfl
  rw [hsign]
  rcases hdiv with h0 | h1
  · have hmask : u &&& 0x8000_0000 = 0 := UInt32.toNat_inj.mp (by rw [hand, h0]; rfl)
    rw [hmask, h0]; rfl
  · have hmask : u &&& 0x8000_0000 = 0x8000_0000 := UInt32.toNat_inj.mp (by rw [hand, h1]; rfl)
    rw [hmask, h1]; rfl

private theorem f32ToReal_nonneg_of_sign_false (u : UInt32)
    (hfin : (fromBits32 u).isFinite = true) (hs : (fromBits32 u).sign = false) :
    0 ≤ f32ToReal u := by
  have hds := IEEEFloat.Ref.decode_sign (fromBits32 u)
  rw [hs] at hds
  unfold f32ToReal toReal Value.rat
  unfold Bits.isFinite at hfin
  cases hd : decode (fromBits32 u) with
  | inf _ => simp [hd, Value.isFinite] at hfin
  | nan _ _ => simp [hd, Value.isFinite] at hfin
  | finite s be m =>
    rw [hd] at hds
    have hs' : s = false := hds
    subst hs'
    simp only [Value.toRat?, Option.getD_some, Value.signRat, Bool.false_eq_true, ↓reduceIte,
      Rat.one_mul]
    have hnn : (0 : Rat) ≤ ((Value.finite false be m : Value Format.binary32).sig : Rat) *
        (2 : Rat) ^ (Value.finite false be m : Value Format.binary32).qexp :=
      Grid.natMul_pow_nonneg _ _
    exact_mod_cast hnn

private theorem f32ToReal_nonpos_of_sign_true (u : UInt32)
    (hfin : (fromBits32 u).isFinite = true) (hs : (fromBits32 u).sign = true) :
    f32ToReal u ≤ 0 := by
  have hds := IEEEFloat.Ref.decode_sign (fromBits32 u)
  rw [hs] at hds
  unfold f32ToReal toReal Value.rat
  unfold Bits.isFinite at hfin
  cases hd : decode (fromBits32 u) with
  | inf _ => simp [hd, Value.isFinite] at hfin
  | nan _ _ => simp [hd, Value.isFinite] at hfin
  | finite s be m =>
    rw [hd] at hds
    have hs' : s = true := hds
    subst hs'
    simp only [Value.toRat?, Option.getD_some, Value.signRat, ↓reduceIte]
    have hnn : (0 : Rat) ≤ ((Value.finite true be m : Value Format.binary32).sig : Rat) *
        (2 : Rat) ^ (Value.finite true be m : Value Format.binary32).qexp :=
      Grid.natMul_pow_nonneg _ _
    have hnnR : (0 : ℝ) ≤ ((Value.finite true be m : Value Format.binary32).sig : ℝ) *
        (2 : ℝ) ^ (Value.finite true be m : Value Format.binary32).qexp := by
      have h1 : (0 : ℝ) ≤ ((((Value.finite true be m : Value Format.binary32).sig : Rat) *
          (2 : Rat) ^ (Value.finite true be m : Value Format.binary32).qexp : Rat) : ℝ) := by
        exact_mod_cast hnn
      simpa [Rat.cast_mul, two_zpow_rat_cast] using h1
    push_cast
    linarith

/-- Exact `F32` ReLU activation (`lip = 1`, `err = 0`, zero rounding error in `ℝ`!). -/
def reluAct : BoundedLipschitzAct where
  exec := f32Relu
  ideal := fun x => max x 0
  lip := 1
  err := 0
  lip_nonneg := zero_le_one
  err_nonneg := le_rfl
  finite_pres := fun u hu => by
    unfold f32Relu; split
    · exact IxNN.f32PosZero_isFinite
    · exact hu
  lip_bound := fun x y => by
    rw [one_mul]
    rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_le]
      constructor
      · have := neg_abs_le (x - y); linarith
      · have := le_abs_self (x - y); linarith [abs_nonneg (x - y)]
    · rw [max_eq_left hx, max_eq_right hy, abs_le]
      constructor
      · have := neg_abs_le (x - y); linarith [abs_nonneg (x - y)]
      · have := le_abs_self (x - y); linarith
    · rw [max_eq_left hx, max_eq_left hy]
  approx_bound := fun u hu => by
    unfold f32Relu
    rw [u32_sign_bit_iff]
    cases hs : (fromBits32 u).sign
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hge := f32ToReal_nonneg_of_sign_false u hu hs
      rw [max_eq_left hge, sub_self, abs_zero]
    · simp only [↓reduceIte, f32ToReal_posZero]
      have hle := f32ToReal_nonpos_of_sign_true u hu hs
      rw [max_eq_right hle, sub_self, abs_zero]

/-! ## Deterministic `IxNN` Residual Block (`MatMul` + `leftSplit` + Activation + Residual Add) -/

/-- A single deterministic `IxNN` residual layer of hidden dimension `d`:
`y = act(W · x) + x`, executing `IxNN.matmulF32Row` (`dotF32` + `leftSplitFold`) +
`act.exec` + `IxFP.Word.add32v`. -/
structure IxNNResidualBlock (d : ℕ) where
  W : TensorF32
  hShape : W.shape = Shape.mat d d
  hFinite : ∀ (i : ℕ) (hi : i < W.data.size), (fromBits32 (W.data[i]'hi)).isFinite = true
  act : BoundedLipschitzAct
  wNorm : ℝ
  hwNorm_nn : 0 ≤ wNorm
  hwNorm : ∀ i < d, rowL1Norm W d i ≤ wNorm

/-- Executable `IxNN` residual block forward pass (`F32`, canonical `leftSplit` matmul).
Uses `IxNN.f32NegZero` (`-0.0f`, the unique IEEE-754 RNE two-sided additive identity)
as the out-of-bounds fallback so `-0.0f` residual lanes never flip sign. -/
def execResidualBlock {d : ℕ} (blk : IxNNResidualBlock d) (x : Array UInt32) : Array UInt32 :=
  let z := IxNN.matmulF32Row x blk.W d d
  Array.ofFn (n := d) fun i =>
    add32v (blk.act.exec (z[i.val]'(by simp [z, IxNN.matmulF32Row])))
           (x[i.val]?.getD IxNN.f32NegZero)

/-- Ideal exact `ℝ` semantics of a residual block: `y_i = act.ideal((W · x)_i) + x_i`. -/
def idealResidualBlock {d : ℕ} (blk : IxNNResidualBlock d) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  blk.act.ideal (idealMatVec blk.W d x i) + x i

/-- Per-block error amplification factor `(1 + u_f32) * (L_act * ‖W‖_∞ + 1)`. -/
def blockAmp {d : ℕ} (blk : IxNNResidualBlock d) : ℝ :=
  (1 + u_f32) * (blk.act.lip * blk.wNorm + 1)

/-- Per-block logarithmic rounding error budget (using `γ_{20 + ⌈log₂(numChunks d)⌉}`)! -/
def blockRoundErr {d : ℕ} (blk : IxNNResidualBlock d) (M_in M_out : ℝ) : ℝ :=
  (1 + u_f32) *
    (blk.act.lip *
      (gamma u_f32 (dotF32Depth d) * (blk.wNorm * M_in) +
        272 * (IxNN.numChunks d : ℝ) * η_f32 * (1 + u_f32) ^ (dotF32Depth d)) +
      blk.act.err) +
  u_f32 * M_out + η_f32

theorem blockAmp_nonneg {d : ℕ} (blk : IxNNResidualBlock d) : 0 ≤ blockAmp blk := by
  unfold blockAmp
  have h1 : 0 ≤ 1 + u_f32 := by linarith [u_f32_pos]
  have h2 : 0 ≤ blk.act.lip * blk.wNorm + 1 := by
    have := mul_nonneg blk.act.lip_nonneg blk.hwNorm_nn; linarith
  exact mul_nonneg h1 h2

theorem blockRoundErr_nonneg {d : ℕ} (blk : IxNNResidualBlock d) {M_in M_out : ℝ}
    (hMin : 0 ≤ M_in) (hMout : 0 ≤ M_out) (hDepth : (dotF32Depth d : ℝ) * u_f32 < 1) :
    0 ≤ blockRoundErr blk M_in M_out := by
  unfold blockRoundErr
  have hu := u_f32_pos.le
  have hη := η_f32_pos.le
  have hγ := gamma_nonneg hu (dotF32Depth d) hDepth
  have h1 : 0 ≤ gamma u_f32 (dotF32Depth d) * (blk.wNorm * M_in) :=
    mul_nonneg hγ (mul_nonneg blk.hwNorm_nn hMin)
  have h2 : 0 ≤ 272 * (IxNN.numChunks d : ℝ) * η_f32 * (1 + u_f32) ^ (dotF32Depth d) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hη)
      (pow_nonneg (by linarith) _)
  have h3 : 0 ≤ blk.act.lip * (gamma u_f32 (dotF32Depth d) * (blk.wNorm * M_in) +
      272 * (IxNN.numChunks d : ℝ) * η_f32 * (1 + u_f32) ^ (dotF32Depth d)) + blk.act.err :=
    add_nonneg (mul_nonneg blk.act.lip_nonneg (add_nonneg h1 h2)) blk.act.err_nonneg
  have h4 := mul_nonneg (show 0 ≤ 1 + u_f32 by linarith) h3
  have h5 := mul_nonneg hu hMout
  linarith

/-- Safety envelope ensuring a single `IxNNResidualBlock` does not overflow `F32` on input
magnitude `M_in`, error radius `δ`, and ideal output magnitude `M_out`. -/
def BlockNoOverflow {d : ℕ} (blk : IxNNResidualBlock d) (M_in M_out δ : ℝ) : Prop :=
  (dotF32Depth d : ℝ) * u_f32 < 1 ∧
  (1 + u_f32) ^ (dotF32Depth d) * (blk.wNorm * M_in + 272 * (IxNN.numChunks d : ℝ) * η_f32) ≤
    (Format.binary32.maxFiniteRat : ℝ) ∧
  M_out + (blk.act.lip * (blk.wNorm * δ + gamma u_f32 (dotF32Depth d) * (blk.wNorm * M_in) +
      272 * (IxNN.numChunks d : ℝ) * η_f32 * (1 + u_f32) ^ (dotF32Depth d)) +
    blk.act.err + δ) ≤ (Format.binary32.maxFiniteRat : ℝ)

/-- **Single-Block `IxNN` Real Forward Error Theorem (`ixnnResidualBlock_real_error`):**
Connects executable `execResidualBlock blk x` (`IxNN.matmulF32Row` + `leftSplit` +
`BoundedLipschitzAct` + `add32v`) directly to exact `ℝ` `idealResidualBlock blk xIdeal`! -/
theorem ixnnResidualBlock_real_error {d : ℕ} (blk : IxNNResidualBlock d)
    (x : Array UInt32) (xIdeal : ℕ → ℝ) {M_in M_out δ : ℝ}
    (hxSz : x.size = d)
    (hxFin : ∀ (i : ℕ) (hi : i < x.size), (fromBits32 (x[i]'hi)).isFinite = true)
    (hMin : ∀ i < d, |f32ToReal (x[i]?.getD IxNN.f32PosZero)| ≤ M_in)
    (hδ : ∀ i < d, |f32ToReal (x[i]?.getD IxNN.f32PosZero) - xIdeal i| ≤ δ)
    (hMout : ∀ i < d, |idealResidualBlock blk xIdeal i| ≤ M_out)
    (hSafe : BlockNoOverflow blk M_in M_out δ) :
    (execResidualBlock blk x).size = d ∧
    (∀ (i : ℕ) (hi : i < (execResidualBlock blk x).size),
      (fromBits32 ((execResidualBlock blk x)[i]'hi)).isFinite = true) ∧
    (∀ i < d,
      |f32ToReal ((execResidualBlock blk x)[i]?.getD IxNN.f32PosZero) -
        idealResidualBlock blk xIdeal i| ≤ blockAmp blk * δ + blockRoundErr blk M_in M_out) := by
  obtain ⟨hDepth, hDotOv, hResOv⟩ := hSafe
  have hu := u_f32_pos.le
  have hη := η_f32_pos.le
  have hSz : (execResidualBlock blk x).size = d := by simp [execResidualBlock]
  have hRowFin : ∀ (i : ℕ) (hi : i < d) (k : ℕ) (hk : k < (blk.W.row d i).size),
      (fromBits32 ((blk.W.row d i)[k]'hk)).isFinite = true := by
    intro i hi k hk
    have hidx : i * d + k < blk.W.data.size := by
      unfold Tensor.row Tensor.batchRow extractRow at hk
      rw [Array.size_extract] at hk; omega
    have hget : (blk.W.row d i)[k]'hk = blk.W.data[i * d + k]'hidx := by
      simp [Tensor.row, Tensor.batchRow, extractRow]
    rw [hget]
    exact blk.hFinite _ hidx
  have hEach : ∀ (i : ℕ) (hi : i < d),
      let y_i := add32v (blk.act.exec (IxNN.dotF32 x (blk.W.row d i) d))
                        (x[i]?.getD IxNN.f32PosZero)
      (fromBits32 y_i).isFinite = true ∧
      |f32ToReal y_i - idealResidualBlock blk xIdeal i| ≤
        blockAmp blk * δ + blockRoundErr blk M_in M_out := by
    intro i hi
    have hRowSz : (blk.W.row d i).size = d := blk.W.batchRow_size blk.hShape hi
    have hDotMass : exactDotMassF32 x (blk.W.row d i) d ≤ blk.wNorm * M_in := by
      rw [exactDotMassF32_eq_sum_getElem x (blk.W.row d i) d hxSz hRowSz]
      have h1 := idealMatVec_mass_bound blk.W d i
        (fun k => f32ToReal (x[k]?.getD IxNN.f32PosZero)) hMin
      have hM_nn : 0 ≤ M_in := by
        have h0 := hMin i hi; exact le_trans (abs_nonneg _) h0
      exact le_trans h1 (mul_le_mul_of_nonneg_right (blk.hwNorm i hi) hM_nn)
    have hDotBd : (1 + u_f32) ^ (dotF32Depth d) *
        (exactDotMassF32 x (blk.W.row d i) d + 272 * (IxNN.numChunks d : ℝ) * η_f32) ≤
        (Format.binary32.maxFiniteRat : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left
        (add_le_add hDotMass le_rfl) (pow_nonneg (by linarith : 0 ≤ 1 + u_f32) (dotF32Depth d))) hDotOv
    obtain ⟨hzf, hze⟩ := dotF32_real_error_gamma x (blk.W.row d i) d
      (by omega) (by omega) hxFin (hRowFin i hi) hDotBd hDepth
    have hDotExactEq : exactDotF32 x (blk.W.row d i) d =
        idealMatVec blk.W d (fun k => f32ToReal (x[k]?.getD IxNN.f32PosZero)) i := by
      rw [exactDotF32_eq_sum_getElem x (blk.W.row d i) d hxSz hRowSz]
      rfl
    rw [hDotExactEq] at hze
    -- Perturbation of W · x_hat vs W · x_ideal
    have hPert : |idealMatVec blk.W d (fun k => f32ToReal (x[k]?.getD IxNN.f32PosZero)) i -
        idealMatVec blk.W d xIdeal i| ≤ blk.wNorm * δ := by
      have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) (hδ i hi)
      exact le_trans (idealMatVec_sub_bound blk.W d i _ xIdeal hδ)
        (mul_le_mul_of_nonneg_right (blk.hwNorm i hi) hδ_nn)
    -- Total pre-activation error |z_hat - (W · x_ideal)_i|
    let ε_dot := gamma u_f32 (dotF32Depth d) * (blk.wNorm * M_in) +
      272 * (IxNN.numChunks d : ℝ) * η_f32 * (1 + u_f32) ^ (dotF32Depth d)
    have hPreErr : |f32ToReal (IxNN.dotF32 x (blk.W.row d i) d) -
        idealMatVec blk.W d xIdeal i| ≤ blk.wNorm * δ + ε_dot := by
      have htri := abs_add_le
        (f32ToReal (IxNN.dotF32 x (blk.W.row d i) d) -
          idealMatVec blk.W d (fun k => f32ToReal (x[k]?.getD IxNN.f32PosZero)) i)
        (idealMatVec blk.W d (fun k => f32ToReal (x[k]?.getD IxNN.f32PosZero)) i -
          idealMatVec blk.W d xIdeal i)
      rw [sub_add_sub_cancel] at htri
      have hγ_mul := mul_le_mul_of_nonneg_left hDotMass (gamma_nonneg hu (dotF32Depth d) hDepth)
      linarith
    -- Activation finiteness and total post-activation error
    have haf : (fromBits32 (blk.act.exec (IxNN.dotF32 x (blk.W.row d i) d))).isFinite = true :=
      blk.act.finite_pres _ hzf
    have hActErr : |f32ToReal (blk.act.exec (IxNN.dotF32 x (blk.W.row d i) d)) -
        blk.act.ideal (idealMatVec blk.W d xIdeal i)| ≤
        blk.act.lip * (blk.wNorm * δ + ε_dot) + blk.act.err := by
      have htri := abs_add_le
        (f32ToReal (blk.act.exec (IxNN.dotF32 x (blk.W.row d i) d)) -
          blk.act.ideal (f32ToReal (IxNN.dotF32 x (blk.W.row d i) d)))
        (blk.act.ideal (f32ToReal (IxNN.dotF32 x (blk.W.row d i) d)) -
          blk.act.ideal (idealMatVec blk.W d xIdeal i))
      rw [sub_add_sub_cancel] at htri
      have h1 := blk.act.approx_bound _ hzf
      have h2 := blk.act.lip_bound (f32ToReal (IxNN.dotF32 x (blk.W.row d i) d))
        (idealMatVec blk.W d xIdeal i)
      have h3 := mul_le_mul_of_nonneg_left hPreErr blk.act.lip_nonneg
      linarith
    -- Residual addition overflow check & mixed error
    have hxi_fin : (fromBits32 (x[i]?.getD IxNN.f32PosZero)).isFinite = true := by
      have hi' : i < x.size := by omega
      simp [hi', hxFin i hi']
    have hResSumMax :
        |f32ToReal (blk.act.exec (IxNN.dotF32 x (blk.W.row d i) d)) +
         f32ToReal (x[i]?.getD IxNN.f32PosZero)| ≤ (Format.binary32.maxFiniteRat : ℝ) := by
      have htri := abs_add_le
        ((f32ToReal (blk.act.exec (IxNN.dotF32 x (blk.W.row d i) d)) -
            blk.act.ideal (idealMatVec blk.W d xIdeal i)) +
         (f32ToReal (x[i]?.getD IxNN.f32PosZero) - xIdeal i))
        (idealResidualBlock blk xIdeal i)
      have htri2 := abs_add_le
        (f32ToReal (blk.act.exec (IxNN.dotF32 x (blk.W.row d i) d)) -
          blk.act.ideal (idealMatVec blk.W d xIdeal i))
        (f32ToReal (x[i]?.getD IxNN.f32PosZero) - xIdeal i)
      have heq :
          ((f32ToReal (blk.act.exec (IxNN.dotF32 x (blk.W.row d i) d)) -
              blk.act.ideal (idealMatVec blk.W d xIdeal i)) +
           (f32ToReal (x[i]?.getD IxNN.f32PosZero) - xIdeal i)) +
          idealResidualBlock blk xIdeal i =
          f32ToReal (blk.act.exec (IxNN.dotF32 x (blk.W.row d i) d)) +
          f32ToReal (x[i]?.getD IxNN.f32PosZero) := by
        unfold idealResidualBlock; ring
      rw [heq] at htri
      have hmi := hMout i hi
      have hδi := hδ i hi
      linarith
    obtain ⟨hyf, hye⟩ := add32v_finite_and_error _ _ haf hxi_fin hResSumMax
    refine ⟨hyf, ?_⟩
    have hcomb := MixedError.add hu hActErr (hδ i hi) hye
    have hmi := hMout i hi
    have hu_m := mul_le_mul_of_nonneg_left hmi hu
    unfold idealResidualBlock at hmi hu_m ⊢
    unfold blockAmp blockRoundErr
    nlinarith
  refine ⟨hSz, ?_, ?_⟩
  · intro i hi
    have hlt : i < d := by omega
    have hix : i < x.size := by omega
    have hget : (execResidualBlock blk x)[i]'hi =
        add32v (blk.act.exec (IxNN.dotF32 x (blk.W.row d i) d))
               (x[i]?.getD IxNN.f32PosZero) := by
      simp [execResidualBlock, IxNN.matmulF32Row, hix]
    rw [hget]
    exact (hEach i hlt).1
  · intro i hi
    have hi' : i < (execResidualBlock blk x).size := by omega
    have hix : i < x.size := by omega
    rw [Array.getElem?_eq_getElem hi', Option.getD_some]
    have hget : (execResidualBlock blk x)[i]'hi' =
        add32v (blk.act.exec (IxNN.dotF32 x (blk.W.row d i) d))
               (x[i]?.getD IxNN.f32PosZero) := by
      simp [execResidualBlock, IxNN.matmulF32Row, hix]
    rw [hget]
    exact (hEach i hi).2

/-! ## Multi-Layer Compositional Network & **`WholeNetRealErrorBound`** -/

/-- Execute an `L`-layer stack of `IxNN` residual blocks in deterministic `F32` RNE. -/
def execNetF32 {d : ℕ} (blks : List (IxNNResidualBlock d)) (x : Array UInt32) : Array UInt32 :=
  blks.foldl (fun cur blk => execResidualBlock blk cur) x

/-- Exact mathematical `ℝ` forward pass of an `L`-layer residual network. -/
def idealNetReal {d : ℕ} (blks : List (IxNNResidualBlock d)) (x : ℕ → ℝ) : ℕ → ℝ :=
  blks.foldl (fun cur blk => idealResidualBlock blk cur) x

/-- Layer-by-layer compositional error & magnitude specification for an `L`-layer network. -/
structure LayerEnvelope (d : ℕ) where
  blk : IxNNResidualBlock d
  M_in : ℝ
  M_out : ℝ

/-- Exact compositional `ℓ_∞` error recurrence over a multi-layer `IxNN` block sequence. -/
def composedNetError {d : ℕ} : List (LayerEnvelope d) → ℝ → ℝ
  | [], δ => δ
  | env :: rest, δ =>
      composedNetError rest (blockAmp env.blk * δ + blockRoundErr env.blk env.M_in env.M_out)

/-- Layerwise safety predicate tying each layer's magnitude and overflow envelope to the
propagated error radius. -/
def NetEnvelopesSafe {d : ℕ} : List (LayerEnvelope d) → Array UInt32 → (ℕ → ℝ) → ℝ → Prop
  | [], _, _, _ => True
  | env :: rest, x, xIdeal, δ =>
      (∀ i < d, |f32ToReal (x[i]?.getD IxNN.f32PosZero)| ≤ env.M_in) ∧
      (∀ i < d, |idealResidualBlock env.blk xIdeal i| ≤ env.M_out) ∧
      BlockNoOverflow env.blk env.M_in env.M_out δ ∧
      NetEnvelopesSafe rest (execResidualBlock env.blk x) (idealResidualBlock env.blk xIdeal)
        (blockAmp env.blk * δ + blockRoundErr env.blk env.M_in env.M_out)

/-- **`WholeNetRealErrorBound` (Compositional Multi-Layer `IxNN` Forward Error Capstone):**
For ANY `L`-layer stack of heterogeneous `IxNN` residual blocks (`MatMul` + `leftSplit`
reduction + `BoundedLipschitzAct` + `add32v` residual add), proves simultaneously:
1. Size preservation (`(execNetF32 ...).size = d`),
2. Strict whole-network finiteness / no-NaN / no-Inf (`∀ i < d, isFinite = true`), and
3. Compositional `ℝ` `ℓ_∞` forward error bound against ideal exact `ℝ` linear algebra
   with **logarithmic** per-layer dot-product rounding factor `γ_{20 + ⌈log₂(numChunks d)⌉}`! -/
theorem WholeNetRealErrorBound {d : ℕ} (envs : List (LayerEnvelope d))
    (x₀ : Array UInt32) (x₀Ideal : ℕ → ℝ) (δ₀ : ℝ)
    (hxSz : x₀.size = d)
    (hxFin : ∀ (i : ℕ) (hi : i < x₀.size), (fromBits32 (x₀[i]'hi)).isFinite = true)
    (hδ₀ : ∀ i < d, |f32ToReal (x₀[i]?.getD IxNN.f32PosZero) - x₀Ideal i| ≤ δ₀)
    (hSafe : NetEnvelopesSafe envs x₀ x₀Ideal δ₀) :
    let blks := envs.map LayerEnvelope.blk
    (execNetF32 blks x₀).size = d ∧
    (∀ (i : ℕ) (hi : i < (execNetF32 blks x₀).size),
      (fromBits32 ((execNetF32 blks x₀)[i]'hi)).isFinite = true) ∧
    (∀ i < d,
      |f32ToReal ((execNetF32 blks x₀)[i]?.getD IxNN.f32PosZero) -
        idealNetReal blks x₀Ideal i| ≤ composedNetError envs δ₀) := by
  induction envs generalizing x₀ x₀Ideal δ₀ with
  | nil =>
    exact ⟨hxSz, hxFin, hδ₀⟩
  | cons env rest ih =>
    obtain ⟨hMin, hMout, hOv, hRestSafe⟩ := hSafe
    obtain ⟨hSz1, hFin1, hErr1⟩ :=
      ixnnResidualBlock_real_error env.blk x₀ x₀Ideal hxSz hxFin hMin hδ₀ hMout hOv
    simpa [execNetF32, idealNetReal, composedNetError] using
      ih (execResidualBlock env.blk x₀) (idealResidualBlock env.blk x₀Ideal)
        (blockAmp env.blk * δ₀ + blockRoundErr env.blk env.M_in env.M_out)
        hSz1 hFin1 hErr1 hRestSafe

/-- Closed-form geometric-series upper bound on `composedNetError` when every layer satisfies
uniform amplification `blockAmp ≤ α` and uniform rounding budget `blockRoundErr ≤ β`. -/
theorem composedNetError_le_uniform {d : ℕ} (envs : List (LayerEnvelope d))
    {α β δ₀ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ₀ : 0 ≤ δ₀)
    (hAmp : ∀ env ∈ envs, blockAmp env.blk ≤ α)
    (hRnd : ∀ env ∈ envs, blockRoundErr env.blk env.M_in env.M_out ≤ β) :
    composedNetError envs δ₀ ≤
      α ^ envs.length * δ₀ + β * ∑ j ∈ Finset.range envs.length, α ^ j := by
  induction envs generalizing δ₀ with
  | nil => simp [composedNetError]
  | cons env rest ih =>
    simp only [composedNetError, List.length_cons]
    have hα_env := hAmp env List.mem_cons_self
    have hβ_env := hRnd env List.mem_cons_self
    have hδ1_le : blockAmp env.blk * δ₀ + blockRoundErr env.blk env.M_in env.M_out ≤ α * δ₀ + β := by
      have h1 := mul_le_mul_of_nonneg_right hα_env hδ₀
      linarith
    have hδ1_nn : 0 ≤ α * δ₀ + β := add_nonneg (mul_nonneg hα hδ₀) hβ
    have hmono : ∀ (es : List (LayerEnvelope d)) (a b : ℝ), a ≤ b →
        composedNetError es a ≤ composedNetError es b := by
      intro es
      induction es with
      | nil => intro a b hab; exact hab
      | cons e rs ihr =>
        intro a b hab
        apply ihr
        have := mul_le_mul_of_nonneg_left hab (blockAmp_nonneg e.blk)
        linarith
    have hstep := le_trans (hmono rest _ _ hδ1_le)
      (ih hδ1_nn (fun e he => hAmp e (List.mem_cons_of_mem _ he))
        (fun e he => hRnd e (List.mem_cons_of_mem _ he)))
    have hgeom : α ^ rest.length * (α * δ₀ + β) + β * ∑ j ∈ Finset.range rest.length, α ^ j =
        α ^ (rest.length + 1) * δ₀ + β * ∑ j ∈ Finset.range (rest.length + 1), α ^ j := by
      rw [pow_succ, Finset.sum_range_succ]; ring
    linarith

/-- **`WholeNetRealErrorBound_uniform`:**
Closed-form `α^L · δ₀ + β · ∑_{j < L} α^j` forward error bound for an `L`-layer `IxNN`
network with uniform amplification `α` and uniform logarithmic rounding budget `β`! -/
theorem WholeNetRealErrorBound_uniform {d : ℕ} (envs : List (LayerEnvelope d))
    (x₀ : Array UInt32) (x₀Ideal : ℕ → ℝ) {α β δ₀ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ₀_nn : 0 ≤ δ₀)
    (hxSz : x₀.size = d)
    (hxFin : ∀ (i : ℕ) (hi : i < x₀.size), (fromBits32 (x₀[i]'hi)).isFinite = true)
    (hδ₀ : ∀ i < d, |f32ToReal (x₀[i]?.getD IxNN.f32PosZero) - x₀Ideal i| ≤ δ₀)
    (hSafe : NetEnvelopesSafe envs x₀ x₀Ideal δ₀)
    (hAmp : ∀ env ∈ envs, blockAmp env.blk ≤ α)
    (hRnd : ∀ env ∈ envs, blockRoundErr env.blk env.M_in env.M_out ≤ β) :
    let blks := envs.map LayerEnvelope.blk
    (execNetF32 blks x₀).size = d ∧
    (∀ (i : ℕ) (hi : i < (execNetF32 blks x₀).size),
      (fromBits32 ((execNetF32 blks x₀)[i]'hi)).isFinite = true) ∧
    (∀ i < d,
      |f32ToReal ((execNetF32 blks x₀)[i]?.getD IxNN.f32PosZero) -
        idealNetReal blks x₀Ideal i| ≤
        α ^ envs.length * δ₀ + β * ∑ j ∈ Finset.range envs.length, α ^ j) := by
  obtain ⟨hSz, hFin, hErr⟩ := WholeNetRealErrorBound envs x₀ x₀Ideal δ₀ hxSz hxFin hδ₀ hSafe
  have hU := composedNetError_le_uniform envs hα hβ hδ₀_nn hAmp hRnd
  exact ⟨hSz, hFin, fun i hi => le_trans (hErr i hi) hU⟩

/-! ## Batch Prefill, Decode Split-K, & Exact `FP8 E4M3FN → QuireI64` Layer Corollaries -/

/-- **`WholeNetBatchSplitKRealErrorBound`:**
Because `IxNN.matmulF32_batch_invariant` and `IxNN.matmulF32_splitK_invariant` guarantee
bit-exact equality across arbitrary batch size `B` and arbitrary aligned Split-K `2^splitLog2`,
both batch prefill (`matmulF32Batch`) and decode Split-K (`matmulF32SplitK`) satisfy the exact
same logarithmic `ℝ` forward error bound! -/
theorem WholeNetBatchSplitKRealErrorBound {B N K : ℕ} (X W : TensorF32) (b splitLog2 : ℕ)
    (hb : b < B) (hX : X.shape = Shape.mat B K) (hW : W.shape = Shape.mat N K)
    (hxFin : ∀ (i : ℕ) (hi : i < X.data.size), (fromBits32 (X.data[i]'hi)).isFinite = true)
    (hWFin : ∀ (i : ℕ) (hi : i < W.data.size), (fromBits32 (W.data[i]'hi)).isFinite = true)
    {M_x wNorm : ℝ} (hMx_nn : 0 ≤ M_x) (hwNorm_nn : 0 ≤ wNorm)
    (hMx : ∀ k < K, |f32ToReal ((X.row K b)[k]?.getD IxNN.f32PosZero)| ≤ M_x)
    (hwNorm : ∀ n < N, rowL1Norm W K n ≤ wNorm)
    (hDepth : (dotF32Depth K : ℝ) * u_f32 < 1)
    (hOv : (1 + u_f32) ^ (dotF32Depth K) * (wNorm * M_x + 272 * (IxNN.numChunks K : ℝ) * η_f32) ≤
      (Format.binary32.maxFiniteRat : ℝ)) :
    ∀ n, n < N →
      let batchVal := ((IxNN.matmulF32Batch X W B N K).row N b)[n]?.getD IxNN.f32PosZero
      let splitKVal := (IxNN.matmulF32SplitK splitLog2 (X.row K b) W N K)[n]?.getD IxNN.f32PosZero
      batchVal = splitKVal ∧
      (fromBits32 batchVal).isFinite = true ∧
      |f32ToReal batchVal -
        idealMatVec W K (fun k => f32ToReal ((X.row K b)[k]?.getD IxNN.f32PosZero)) n| ≤
        gamma u_f32 (dotF32Depth K) * (wNorm * M_x) +
          272 * (IxNN.numChunks K : ℝ) * η_f32 * (1 + u_f32) ^ (dotF32Depth K) := by
  intro n hn
  have hEqB := IxNN.matmulF32_batch_invariant X W B N K b hb
  have hEqS := IxNN.matmulF32_splitK_invariant splitLog2 (X.row K b) W N K
  have hRowXSz : (X.row K b).size = K := X.batchRow_size hX hb
  have hRowWSz : (W.row K n).size = K := W.batchRow_size hW hn
  have hRowXFin : ∀ (k : ℕ) (hk : k < (X.row K b).size),
      (fromBits32 ((X.row K b)[k]'hk)).isFinite = true := by
    intro k hk
    have hidx : b * K + k < X.data.size := by
      unfold Tensor.row Tensor.batchRow extractRow at hk; rw [Array.size_extract] at hk; omega
    have hget : (X.row K b)[k]'hk = X.data[b * K + k]'hidx := by
      simp [Tensor.row, Tensor.batchRow, extractRow]
    rw [hget]; exact hxFin _ hidx
  have hRowWFin : ∀ (k : ℕ) (hk : k < (W.row K n).size),
      (fromBits32 ((W.row K n)[k]'hk)).isFinite = true := by
    intro k hk
    have hidx : n * K + k < W.data.size := by
      unfold Tensor.row Tensor.batchRow extractRow at hk; rw [Array.size_extract] at hk; omega
    have hget : (W.row K n)[k]'hk = W.data[n * K + k]'hidx := by
      simp [Tensor.row, Tensor.batchRow, extractRow]
    rw [hget]; exact hWFin _ hidx
  have hMass : exactDotMassF32 (X.row K b) (W.row K n) K ≤ wNorm * M_x := by
    rw [exactDotMassF32_eq_sum_getElem (X.row K b) (W.row K n) K hRowXSz hRowWSz]
    exact le_trans (idealMatVec_mass_bound W K n _ hMx)
      (mul_le_mul_of_nonneg_right (hwNorm n hn) hMx_nn)
  have hBd : (1 + u_f32) ^ (dotF32Depth K) *
      (exactDotMassF32 (X.row K b) (W.row K n) K + 272 * (IxNN.numChunks K : ℝ) * η_f32) ≤
      (Format.binary32.maxFiniteRat : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add hMass le_rfl)
      (pow_nonneg (by linarith [u_f32_pos] : 0 ≤ 1 + u_f32) _)) hOv
  obtain ⟨hf, he⟩ := dotF32_real_error_gamma (X.row K b) (W.row K n) K
    (by omega) (by omega) hRowXFin hRowWFin hBd hDepth
  have hExact : exactDotF32 (X.row K b) (W.row K n) K =
      idealMatVec W K (fun k => f32ToReal ((X.row K b)[k]?.getD IxNN.f32PosZero)) n := by
    rw [exactDotF32_eq_sum_getElem _ _ K hRowXSz hRowWSz]; rfl
  rw [hExact] at he
  have hγ_le := mul_le_mul_of_nonneg_left hMass (gamma_nonneg u_f32_pos.le (dotF32Depth K) hDepth)
  have hValB : ((IxNN.matmulF32Batch X W B N K).row N b)[n]?.getD IxNN.f32PosZero =
      IxNN.dotF32 (X.row K b) (W.row K n) K := by
    rw [hEqB]; unfold IxNN.matmulF32Row; simp [hn]
  have hValS : (IxNN.matmulF32SplitK splitLog2 (X.row K b) W N K)[n]?.getD IxNN.f32PosZero =
      IxNN.dotF32 (X.row K b) (W.row K n) K := by
    rw [hEqS]; unfold IxNN.matmulF32Row; simp [hn]
  have _ := hwNorm_nn
  refine ⟨by rw [hValB, hValS], by rwa [hValB], ?_⟩
  rw [hValB]
  linarith

/-- **`WholeNetFP8QuireLayerBound` (Exact `FP8 E4M3FN → QuireI64` MatMul + Single `F32` Round):**
For any `K ≤ 2^27` and arbitrary Split-K partition `parts`, `IxNN.matmulFP8QuireSplitK`
computes the **exact** `ℝ` matrix-vector product with `0` accumulation error, and rounding the
resulting quire once to `F32` incurs at most `u_f32 * |idealDot| + η_f32` — **independent of `K`**! -/
theorem WholeNetFP8QuireLayerBound (parts : List (List ℕ)) (xRow : Array UInt8)
    (W : TensorFP8) (N K : ℕ) (hK : K ≤ 2 ^ 27) (hPart : parts.flatten.Perm (List.range K))
    (hx : ∀ k < K, ∃ ka, IxNN.fp8ToScaledInt? (xRow[k]?.getD 0) = some ka)
    (hW : ∀ n < N, ∀ k < K, ∃ kb, IxNN.fp8ToScaledInt? ((W.row K n)[k]?.getD 0) = some kb)
    (hMax : ∀ n < N,
      |∑ k ∈ Finset.range K,
        fp8E4M3ToReal (xRow[k]?.getD 0).toBitVec *
        fp8E4M3ToReal ((W.row K n)[k]?.getD 0).toBitVec| ≤ (Format.binary32.maxFiniteRat : ℝ)) :
    ∀ n (hn : n < N),
      ∃ q : QuireI64,
        (IxNN.matmulFP8QuireSplitK parts xRow W N K)[n]'(by simp [IxNN.matmulFP8QuireSplitK, hn]) = some q ∧
        quireI64ToReal q =
          ∑ k ∈ Finset.range K,
            fp8E4M3ToReal (xRow[k]?.getD 0).toBitVec *
            fp8E4M3ToReal ((W.row K n)[k]?.getD 0).toBitVec ∧
        (roundBits Format.binary32 .nearestEven q.toRat).1.isFinite = true ∧
        |toReal (roundBits Format.binary32 .nearestEven q.toRat).1 -
          ∑ k ∈ Finset.range K,
            fp8E4M3ToReal (xRow[k]?.getD 0).toBitVec *
            fp8E4M3ToReal ((W.row K n)[k]?.getD 0).toBitVec| ≤
          u_f32 *
            |∑ k ∈ Finset.range K,
              fp8E4M3ToReal (xRow[k]?.getD 0).toBitVec *
              fp8E4M3ToReal ((W.row K n)[k]?.getD 0).toBitVec| + η_f32 := by
  intro n hn
  obtain ⟨q, hq, hreal⟩ :=
    dotFP8QuirePartition_real_exact parts xRow (W.row K n) K hK hPart hx (hW n hn)
  obtain ⟨hf, herr⟩ := quireI64_roundF32_single_error q (by rw [hreal]; exact hMax n hn)
  refine ⟨q, ?_, hreal, hf, ?_⟩
  · simp [IxNN.matmulFP8QuireSplitK, hq]
  · simpa [hreal] using herr

end IxFPReal
