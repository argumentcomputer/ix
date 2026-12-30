/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFPReal.Basic
import IxNN.Tensor
import IxNN.MatMul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# `IxFPReal.Rump`: Higham/Rump `γ_k` Bounds, Logarithmic `leftSplit` Error, & Exact Quire `0`-Error

Proves real-analysis error bounds directly on `IxNN`'s production kernels:

1. **Higham / Rump accumulation constants (`growth`, `gamma`, `geomWeight`):**
   - `growth u k = (1 + u)^k - 1` (unconditional, denominator-free)
   - `gamma u k = (k * u) / (1 - k * u)` (Higham Lemma 3.1: `growth u k ≤ gamma u k` for `k * u < 1`)
   - `geomWeight u k = ∑ j < k, (1 + u)^j` with `u * geomWeight u k = growth u k` and
     `geomWeight u k ≤ k / (1 - k * u)`
2. **Naive sequential summation (`O(n · u)`) vs Canonical `IxNN.leftSplitFold` (`O(⌈log₂ n⌉ · u)`):**
   - `seqSumF32_real_error` / `seqSumF32_real_error_gamma`: sequential summation incurs `γ_{n - 1}`
   - `leftSplitFold_add32v_real_error_general`: master strong-induction error theorem directly on
     `IxNN.leftSplitFold IxFP.Word.add32v IxNN.f32NegZero`
   - `leftSplitFold_add32v_real_error` & `leftSplitFold_add32v_real_error_gamma`: proves that
     `IxNN.leftSplitFold` has exact tree height `⌈log₂ n⌉ = Nat.clog 2 n` and achieves
     **logarithmic `O(⌈log₂ n⌉ · u_f32)`** error (plus `F64` counterpart `leftSplitFold_add64v_real_error`)!
3. **Production `IxNN.dotF32` / `dotF32SplitK` / `dotBF16ToF32` Logarithmic Error Bounds:**
   - `chunkDotF32_real_error`: exact `growth u_f32 20` bound for the 16-lane FMA + `leftSplit` chunk dot
   - `dotF32_real_error` & `dotF32_real_error_gamma`: **logarithmic**
     `γ_{20 + ⌈log₂(numChunks K)⌉}` error bound directly on `IxNN.dotF32`!
   - `dotF32SplitK_real_error_gamma` & `dotBF16ToF32_real_error_gamma`
4. **Exact `0`-Error in `ℝ` for `IxNN.MatMul`'s Integer Superaccumulators:**
   - `dotI8Quire_real_exact` (`INT8 → Int32`, `K ≤ 2^17 - 1`, exact `0` error in `ℝ`!)
   - `dotI8QuirePartition_real_exact` (arbitrary Split-K partition, exact `0` error in `ℝ`!)
   - `dotFP8Quire_real_exact` (`FP8 E4M3FN → Int64`, `K ≤ 2^27`, exact `0` error in `ℝ`!)
   - `dotFP8QuirePartition_real_exact` (arbitrary Split-K partition, exact `0` error in `ℝ`!)
   - `quireI64_roundF32_single_error`: single-rounding `QuireI64 → F32` error `≤ u_f32 * |dot| + η_f32`,
     completely independent of `K`!
-/

set_option autoImplicit false

noncomputable section

namespace IxFPReal

open scoped BigOperators
open IEEEFloat X86Float IxFP.Spec IxFP.Word IxNN

/-! ## Higham / Rump Accumulation Constants (`growth`, `gamma`, `geomWeight`) -/

/-- Unconditional (denominator-free) accumulation factor `(1 + u)^k - 1`. -/
def growth (u : ℝ) (k : ℕ) : ℝ :=
  (1 + u) ^ k - 1

/-- Higham / Rump `γ_k = k·u / (1 - k·u)` for `k·u < 1`. -/
def gamma (u : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) * u) / (1 - (k : ℝ) * u)

/-- Geometric weight `∑_{j < k} (1 + u)^j` for absolute underflow error propagation. -/
def geomWeight (u : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (1 + u) ^ j

@[simp] theorem growth_zero (u : ℝ) : growth u 0 = 0 := by simp [growth]

theorem growth_one (u : ℝ) : growth u 1 = u := by simp [growth]

theorem growth_succ (u : ℝ) (k : ℕ) :
    growth u (k + 1) = (1 + u) * growth u k + u := by
  simp only [growth, pow_succ]; ring

theorem growth_nonneg {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : 0 ≤ growth u k :=
  sub_nonneg.mpr (one_le_pow₀ (by linarith))

theorem growth_mono {u : ℝ} (hu : 0 ≤ u) {m n : ℕ} (h : m ≤ n) :
    growth u m ≤ growth u n :=
  sub_le_sub_right (pow_le_pow_right₀ (by linarith) h) 1

/-- Telescoping composition identity for multi-level trees:
`(1 + u)^h * growth u d + growth u h = growth u (h + d)`. -/
theorem growth_compose (u : ℝ) (h d : ℕ) :
    (1 + u) ^ h * growth u d + growth u h = growth u (h + d) := by
  simp only [growth, pow_add]; ring

theorem growth_factor_bound {u a b : ℝ} {m n : ℕ} (hu : 0 ≤ u)
    (ha : |a - 1| ≤ growth u m) (hb : |b - 1| ≤ growth u n) :
    |a * b - 1| ≤ growth u (m + n) := by
  have hb' : |b| ≤ (1 + u) ^ n := by
    calc |b| = |(b - 1) + 1| := by congr 1; ring
      _ ≤ |b - 1| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ (1 + u) ^ n := by simpa [growth, add_comm] using add_le_add_right hb 1
  calc |a * b - 1| = |(a - 1) * b + (b - 1)| := by congr 1; ring
    _ ≤ |a - 1| * |b| + |b - 1| := by
        simpa [abs_mul] using abs_add_le ((a - 1) * b) (b - 1)
    _ ≤ growth u m * (1 + u) ^ n + growth u n :=
        add_le_add (mul_le_mul ha hb' (abs_nonneg _) (growth_nonneg hu _)) hb
    _ = growth u (m + n) := by simp [growth, pow_add]; ring

/-- **Higham Lemma 3.1 (`growth_le_gamma`):**
For `0 ≤ u` and `n * u < 1`, `(1 + u)^n - 1 ≤ n*u / (1 - n*u) = γ_n`. -/
theorem growth_le_gamma {u : ℝ} (hu : 0 ≤ u) (n : ℕ) (hn : (n : ℝ) * u < 1) :
    growth u n ≤ gamma u n := by
  have haux : ∀ k : ℕ, k ≤ n → (1 + u) ^ k * (1 - (k : ℝ) * u) ≤ 1 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ n := by omega
      have hp : 0 ≤ (1 + u) ^ k := pow_nonneg (by linarith) _
      have hh := ih hk'
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      nlinarith [mul_nonneg hp (mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sq_nonneg u)),
        mul_nonneg hp (sq_nonneg u)]
  have hden : 0 < 1 - (n : ℝ) * u := by linarith
  rw [growth, gamma, le_div_iff₀ hden]
  nlinarith [haux n le_rfl]

theorem gamma_nonneg {u : ℝ} (hu : 0 ≤ u) (n : ℕ) (hn : (n : ℝ) * u < 1) :
    0 ≤ gamma u n :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg n) hu) (by linarith)

theorem gamma_mono {u : ℝ} (hu : 0 ≤ u) {m n : ℕ} (hmn : m ≤ n) (hn : (n : ℝ) * u < 1) :
    gamma u m ≤ gamma u n := by
  have hm_le : (m : ℝ) * u ≤ (n : ℝ) * u :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hu
  have hm_lt : (m : ℝ) * u < 1 := lt_of_le_of_lt hm_le hn
  have hdm : 0 < 1 - (m : ℝ) * u := by linarith
  have hdn : 0 < 1 - (n : ℝ) * u := by linarith
  unfold gamma
  rw [div_le_div_iff₀ hdm hdn]
  nlinarith

theorem gamma_lt {u : ℝ} (hu : 0 < u) {m n : ℕ} (hmn : m < n) (hn : (n : ℝ) * u < 1) :
    gamma u m < gamma u n := by
  have hm_lt_n : (m : ℝ) * u < (n : ℝ) * u :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) hu
  have hdm : 0 < 1 - (m : ℝ) * u := by linarith
  have hdn : 0 < 1 - (n : ℝ) * u := by linarith
  unfold gamma
  rw [div_lt_div_iff₀ hdm hdn]
  nlinarith

theorem gamma_le_two_mul {u : ℝ} (hu : 0 ≤ u) (n : ℕ) (hn : (n : ℝ) * u ≤ 1 / 2) :
    gamma u n ≤ 2 * ((n : ℝ) * u) := by
  have hden : 0 < 1 - (n : ℝ) * u := by linarith
  unfold gamma
  rw [div_le_iff₀ hden]
  nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hu]

@[simp] theorem geomWeight_zero (u : ℝ) : geomWeight u 0 = 0 := by
  simp [geomWeight]

theorem geomWeight_succ (u : ℝ) (n : ℕ) :
    geomWeight u (n + 1) = 1 + (1 + u) * geomWeight u n := by
  induction n with
  | zero => simp [geomWeight]
  | succ n ih =>
    have hs : geomWeight u (n + 1) = geomWeight u n + (1 + u) ^ n := by
      simp [geomWeight, Finset.sum_range_succ]
    have hs' : geomWeight u (n + 1 + 1) = geomWeight u (n + 1) + (1 + u) ^ (n + 1) := by
      simp [geomWeight, Finset.sum_range_succ]
    rw [hs', hs, pow_succ]
    rw [hs] at ih
    nlinarith [congrArg (fun z => (1 + u) * z) ih]

theorem geomWeight_nonneg {u : ℝ} (hu : 0 ≤ u) (n : ℕ) : 0 ≤ geomWeight u n :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (by linarith) _

theorem geomWeight_mono {u : ℝ} (hu : 0 ≤ u) {m n : ℕ} (h : m ≤ n) :
    geomWeight u m ≤ geomWeight u n := by
  unfold geomWeight
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun _ _ _ => pow_nonneg (by linarith) _

theorem mul_geomWeight (u : ℝ) (n : ℕ) :
    u * geomWeight u n = growth u n := by
  induction n with
  | zero => simp [geomWeight, growth]
  | succ n ih =>
    rw [geomWeight_succ, growth_succ]
    linarith [congrArg (fun z => (1 + u) * z) ih]

theorem geomWeight_le_mul_pow {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    geomWeight u n ≤ (n : ℝ) * (1 + u) ^ (n - 1) := by
  unfold geomWeight
  calc ∑ j ∈ Finset.range n, (1 + u) ^ j
      ≤ ∑ _j ∈ Finset.range n, (1 + u) ^ (n - 1) := by
        apply Finset.sum_le_sum
        intro j hj
        have hlt : j < n := Finset.mem_range.mp hj
        exact pow_le_pow_right₀ (by linarith) (by omega)
    _ = (n : ℝ) * (1 + u) ^ (n - 1) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem geomWeight_le_gamma_den {u : ℝ} (hu : 0 < u) (n : ℕ) (hn : (n : ℝ) * u < 1) :
    geomWeight u n ≤ (n : ℝ) / (1 - (n : ℝ) * u) := by
  have h1 : u * geomWeight u n ≤ gamma u n := by
    rw [mul_geomWeight]; exact growth_le_gamma hu.le n hn
  have h2 : gamma u n = u * ((n : ℝ) / (1 - (n : ℝ) * u)) := by
    unfold gamma; ring
  rw [h2] at h1
  exact le_of_mul_le_mul_left h1 hu

/-! ## `Nat.clog 2` Helpers for Canonical `IxNN.leftSplitMid` -/

theorem clog2_eq_of_bounds {n k : ℕ} (hlt : 2 ^ k < n) (hle : n ≤ 2 ^ (k + 1)) :
    Nat.clog 2 n = k + 1 := by
  have hupper : Nat.clog 2 n ≤ k + 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr hle
  have hlower : k + 1 ≤ Nat.clog 2 n := by
    by_contra hlt'
    have hle' : Nat.clog 2 n ≤ k := by omega
    have hnle : n ≤ 2 ^ k := (Nat.clog_le_iff_le_pow (by decide)).mp hle'
    omega
  omega

theorem clog2_pow (k : ℕ) : Nat.clog 2 (2 ^ k) = k := by
  cases k with
  | zero => decide
  | succ k =>
    apply clog2_eq_of_bounds
    · exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
    · exact Nat.le_refl _

theorem clog2_mono {m n : ℕ} (h : m ≤ n) : Nat.clog 2 m ≤ Nat.clog 2 n :=
  Nat.clog_mono_right 2 h

/-- Every recursive split of `IxNN.leftSplitFold` on `n ≥ 2` strictly drops `⌈log₂ n⌉`
by at least `1` on BOTH children (`mid = 2^(⌈log₂ n⌉ - 1)` and `n - mid ≤ mid`). -/
theorem leftSplitMid_clog2 {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ Nat.clog 2 n ∧
    Nat.clog 2 (IxNN.leftSplitMid n) = Nat.clog 2 n - 1 ∧
    Nat.clog 2 (n - IxNN.leftSplitMid n) ≤ Nat.clog 2 n - 1 := by
  obtain ⟨⟨k, hk⟩, hlt, hle⟩ := IxNN.leftSplitMid_spec hn
  have h2 : n ≤ 2 ^ (k + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]; omega
  have hcn : Nat.clog 2 n = k + 1 := clog2_eq_of_bounds (by omega) h2
  have hcm : Nat.clog 2 (IxNN.leftSplitMid n) = k := by rw [hk, clog2_pow]
  have hcr : Nat.clog 2 (n - IxNN.leftSplitMid n) ≤ k := by
    have hsub : n - IxNN.leftSplitMid n ≤ 2 ^ k := by omega
    exact le_trans (clog2_mono hsub) (by rw [clog2_pow])
  omega

/-! ## Naive Sequential Summation Error Bound (`O(n · u)`) for Comparison -/

/-- Naive left-to-right sequential `F32` summation (`n - 1` sequential roundings). -/
def seqSumF32 : List UInt32 → UInt32
  | [] => IxNN.f32NegZero
  | [x] => x
  | x :: xs => xs.foldl IxFP.Word.add32v x

private theorem list_abs_sum_le : ∀ (xs : List ℝ), |xs.sum| ≤ (xs.map abs).sum
  | [] => by simp
  | x :: rest => by
      simp only [List.sum_cons, List.map_cons]
      exact (abs_add_le x rest.sum).trans (add_le_add le_rfl (list_abs_sum_le rest))

private theorem foldl_add32v_real_error (xs : List UInt32) (init : UInt32)
    (hinit : (fromBits32 init).isFinite = true)
    (hxs : ∀ x ∈ xs, (fromBits32 x).isFinite = true)
    (hbd : (1 + u_f32) ^ xs.length *
      ((|f32ToReal init| + (xs.map fun x => |f32ToReal x|).sum) +
        (xs.length : ℝ) * η_f32) ≤ (Format.binary32.maxFiniteRat : ℝ)) :
    (fromBits32 (xs.foldl add32v init)).isFinite = true ∧
    |f32ToReal (xs.foldl add32v init) - (f32ToReal init + (xs.map f32ToReal).sum)| ≤
      growth u_f32 xs.length * (|f32ToReal init| + (xs.map fun x => |f32ToReal x|).sum) +
        η_f32 * geomWeight u_f32 xs.length := by
  have haux : ∀ (ys : List UInt32),
      (∀ y ∈ ys, (fromBits32 y).isFinite = true) →
      (1 + u_f32) ^ ys.length *
        ((|f32ToReal init| + (ys.map fun y => |f32ToReal y|).sum) +
          (ys.length : ℝ) * η_f32) ≤ (Format.binary32.maxFiniteRat : ℝ) →
      (fromBits32 (ys.foldl add32v init)).isFinite = true ∧
      |f32ToReal (ys.foldl add32v init) - (f32ToReal init + (ys.map f32ToReal).sum)| ≤
        growth u_f32 ys.length * (|f32ToReal init| + (ys.map fun y => |f32ToReal y|).sum) +
          η_f32 * geomWeight u_f32 ys.length := by
    intro ys
    induction ys using List.reverseRecOn with
    | nil =>
      intro _ _
      simp [hinit]
    | append_singleton rest y ih =>
      intro hys hbd'
      have hu : 0 ≤ u_f32 := u_f32_pos.le
      have hη : 0 ≤ η_f32 := η_f32_pos.le
      have hrest_fin : ∀ z ∈ rest, (fromBits32 z).isFinite = true :=
        fun z hz => hys z (List.mem_append_left _ hz)
      have hy_fin : (fromBits32 y).isFinite = true :=
        hys y (List.mem_append_right _ List.mem_cons_self)
      have hM_nn : 0 ≤ |f32ToReal init| + (rest.map fun z => |f32ToReal z|).sum :=
        add_nonneg (abs_nonneg _) (List.sum_nonneg fun _ h => by
          rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact abs_nonneg _)
      have hrest_bd : (1 + u_f32) ^ rest.length *
          ((|f32ToReal init| + (rest.map fun z => |f32ToReal z|).sum) +
            (rest.length : ℝ) * η_f32) ≤ (Format.binary32.maxFiniteRat : ℝ) := by
        have hp : (1 + u_f32) ^ rest.length ≤ (1 + u_f32) ^ (rest ++ [y]).length :=
          pow_le_pow_right₀ (by linarith) (by simp)
        have hsum_le : |f32ToReal init| + (rest.map fun z => |f32ToReal z|).sum +
            (rest.length : ℝ) * η_f32 ≤
            |f32ToReal init| + ((rest ++ [y]).map fun z => |f32ToReal z|).sum +
              ((rest ++ [y]).length : ℝ) * η_f32 := by
          simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
            List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
          nlinarith [abs_nonneg (f32ToReal y)]
        have hnn1 : 0 ≤ |f32ToReal init| + (rest.map fun z => |f32ToReal z|).sum +
            (rest.length : ℝ) * η_f32 := by
          have : 0 ≤ (rest.length : ℝ) * η_f32 := mul_nonneg (Nat.cast_nonneg _) hη
          linarith
        have hnn2 : 0 ≤ (1 + u_f32) ^ (rest ++ [y]).length := pow_nonneg (by linarith) _
        exact le_trans (mul_le_mul hp hsum_le hnn1 hnn2) hbd'
      obtain ⟨hfin_r, herr_r⟩ := ih hrest_fin hrest_bd
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        List.length_append, List.length_singleton] at hbd' ⊢
      have hS_le : |f32ToReal init + (rest.map f32ToReal).sum| ≤
          |f32ToReal init| + (rest.map fun z => |f32ToReal z|).sum := by
        have hlist : |(rest.map f32ToReal).sum| ≤ (rest.map fun z => |f32ToReal z|).sum := by
          simpa [List.map_map, Function.comp_def] using list_abs_sum_le (rest.map f32ToReal)
        exact (abs_add_le _ _).trans (add_le_add le_rfl hlist)
      have hgw_le : geomWeight u_f32 rest.length ≤ (rest.length : ℝ) * (1 + u_f32) ^ rest.length := by
        calc geomWeight u_f32 rest.length
            ≤ (rest.length : ℝ) * (1 + u_f32) ^ (rest.length - 1) :=
              geomWeight_le_mul_pow hu rest.length
          _ ≤ (rest.length : ℝ) * (1 + u_f32) ^ rest.length :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _))
                (Nat.cast_nonneg _)
      have hsum_max : |f32ToReal (rest.foldl add32v init) + f32ToReal y| ≤
          (Format.binary32.maxFiniteRat : ℝ) := by
        have hacc_abs : |f32ToReal (rest.foldl add32v init)| ≤
            (1 + u_f32) ^ rest.length *
              (|f32ToReal init| + (rest.map fun z => |f32ToReal z|).sum) +
            η_f32 * geomWeight u_f32 rest.length := by
          have htri := abs_add_le
            (f32ToReal (rest.foldl add32v init) - (f32ToReal init + (rest.map f32ToReal).sum))
            (f32ToReal init + (rest.map f32ToReal).sum)
          rw [sub_add_cancel] at htri
          unfold growth at herr_r
          linarith
        have h1_le : (1 : ℝ) ≤ (1 + u_f32) ^ rest.length := one_le_pow₀ (by linarith)
        have hpow_le : (1 + u_f32) ^ rest.length ≤ (1 + u_f32) ^ (rest.length + 1) :=
          pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
        have hinner : |f32ToReal (rest.foldl add32v init) + f32ToReal y| ≤
            (1 + u_f32) ^ rest.length *
              ((|f32ToReal init| + ((rest.map fun z => |f32ToReal z|).sum + |f32ToReal y|)) +
                ((rest.length + 1 : ℕ) : ℝ) * η_f32) := by
          have htri := abs_add_le (f32ToReal (rest.foldl add32v init)) (f32ToReal y)
          have hη_gw : η_f32 * geomWeight u_f32 rest.length ≤
              (1 + u_f32) ^ rest.length * ((rest.length : ℝ) * η_f32) := by
            nlinarith [mul_le_mul_of_nonneg_left hgw_le hη]
          have hy_le : |f32ToReal y| ≤ (1 + u_f32) ^ rest.length * |f32ToReal y| := by
            nlinarith [abs_nonneg (f32ToReal y)]
          have hη_nn : 0 ≤ (1 + u_f32) ^ rest.length * η_f32 :=
            mul_nonneg (pow_nonneg (by linarith) _) hη
          push_cast
          linarith
        have hnn_rhs : 0 ≤ (|f32ToReal init| + ((rest.map fun z => |f32ToReal z|).sum + |f32ToReal y|)) +
            ((rest.length + 1 : ℕ) : ℝ) * η_f32 := by
          have : 0 ≤ ((rest.length + 1 : ℕ) : ℝ) * η_f32 := mul_nonneg (Nat.cast_nonneg _) hη
          linarith [abs_nonneg (f32ToReal y)]
        exact le_trans hinner (le_trans (mul_le_mul_of_nonneg_right hpow_le hnn_rhs) hbd')
      obtain ⟨hfin_step, herr_step⟩ := add32v_finite_and_error _ y hfin_r hy_fin hsum_max
      refine ⟨hfin_step, ?_⟩
      have hcomb := MixedError.add hu herr_r (by simp : |f32ToReal y - f32ToReal y| ≤ 0) herr_step
      have hS2 : |f32ToReal init + (rest.map f32ToReal).sum + f32ToReal y| ≤
          |f32ToReal init| + ((rest.map fun z => |f32ToReal z|).sum + |f32ToReal y|) := by
        have := abs_add_le (f32ToReal init + (rest.map f32ToReal).sum) (f32ToReal y)
        linarith
      rw [growth_succ, geomWeight_succ]
      have hadd_assoc : f32ToReal init + ((rest.map f32ToReal).sum + f32ToReal y) =
          f32ToReal init + (rest.map f32ToReal).sum + f32ToReal y := by ring
      rw [hadd_assoc]
      have hgy_nn : 0 ≤ (1 + u_f32) * growth u_f32 rest.length * |f32ToReal y| :=
        mul_nonneg (mul_nonneg (by linarith) (growth_nonneg hu _)) (abs_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left hS2 hu]
  exact haux xs hxs hbd

/-- **Sequential Summation `O(n · u_f32)` Error Bound (`seqSumF32_real_error`):**
Left-to-right sequential summation of `n` `F32` values incurs linear factor `growth u_f32 (n - 1)`. -/
theorem seqSumF32_real_error (xs : List UInt32)
    (hxs : ∀ x ∈ xs, (fromBits32 x).isFinite = true)
    (hbd : (1 + u_f32) ^ (xs.length - 1) *
      ((xs.map fun x => |f32ToReal x|).sum + ((xs.length - 1 : ℕ) : ℝ) * η_f32) ≤
        (Format.binary32.maxFiniteRat : ℝ)) :
    (fromBits32 (seqSumF32 xs)).isFinite = true ∧
    |f32ToReal (seqSumF32 xs) - (xs.map f32ToReal).sum| ≤
      growth u_f32 (xs.length - 1) * (xs.map fun x => |f32ToReal x|).sum +
        η_f32 * geomWeight u_f32 (xs.length - 1) := by
  cases xs with
  | nil => simp [seqSumF32, IxNN.f32NegZero_isFinite, f32ToReal_negZero]
  | cons x rest =>
    cases rest with
    | nil =>
      simp [seqSumF32, hxs x List.mem_cons_self]
    | cons y rest' =>
      simpa [seqSumF32] using foldl_add32v_real_error (y :: rest') x
        (hxs x List.mem_cons_self)
        (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
        (by simpa using hbd)

/-- Higham `γ_{n - 1}` form of naive sequential summation (`O(n · u_f32)`). -/
theorem seqSumF32_real_error_gamma (xs : List UInt32)
    (hxs : ∀ x ∈ xs, (fromBits32 x).isFinite = true)
    (hbd : (1 + u_f32) ^ (xs.length - 1) *
      ((xs.map fun x => |f32ToReal x|).sum + ((xs.length - 1 : ℕ) : ℝ) * η_f32) ≤
        (Format.binary32.maxFiniteRat : ℝ))
    (hn : ((xs.length - 1 : ℕ) : ℝ) * u_f32 < 1) :
    (fromBits32 (seqSumF32 xs)).isFinite = true ∧
    |f32ToReal (seqSumF32 xs) - (xs.map f32ToReal).sum| ≤
      gamma u_f32 (xs.length - 1) * (xs.map fun x => |f32ToReal x|).sum +
        η_f32 * geomWeight u_f32 (xs.length - 1) := by
  obtain ⟨hf, he⟩ := seqSumF32_real_error xs hxs hbd
  refine ⟨hf, he.trans (add_le_add (mul_le_mul_of_nonneg_right
    (growth_le_gamma u_f32_pos.le _ hn)
    (List.sum_nonneg fun _ h => by rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact abs_nonneg _))
    le_rfl)⟩

/-! ## Canonical `IxNN.leftSplitFold`: Logarithmic `O(⌈log₂ n⌉ · u)` Error Bound -/

/-- **Master `leftSplitFold` Error Theorem (with Leaf Input Errors):**
For any list of triples `(actual : UInt32, exact : ℝ, leafErr : ℝ)` where each leaf is finite
with `|f32ToReal actual - exact| ≤ leafErr`, canonical `IxNN.leftSplitFold add32v f32NegZero`
achieves logarithmic tree depth `h = ⌈log₂ n⌉ = Nat.clog 2 n` and satisfies BOTH finiteness AND
```
|f32ToReal (leftSplitFold add32v f32NegZero actuals) - ∑ exact|
  ≤ (1 + u_f32)^h * (∑ leafErr) + growth u_f32 h * (∑ |exact|)
    + η_f32 * (n - 1) * (1 + u_f32)^(h - 1)
```
Directly on `IxNN.Tensor.leftSplitFold` with ZERO intermediate carrier shims! -/
theorem leftSplitFold_add32v_real_error_general (ts : List (UInt32 × ℝ × ℝ))
    (hfin : ∀ t ∈ ts, (fromBits32 t.1).isFinite = true)
    (herr : ∀ t ∈ ts, |f32ToReal t.1 - t.2.1| ≤ t.2.2)
    (hbd : (1 + u_f32) ^ (Nat.clog 2 ts.length) *
      ((ts.map fun t => |t.2.1|).sum + (ts.map fun t => t.2.2).sum + (ts.length : ℝ) * η_f32) ≤
        (Format.binary32.maxFiniteRat : ℝ)) :
    (fromBits32 (IxNN.leftSplitFold add32v IxNN.f32NegZero (ts.map Prod.fst))).isFinite = true ∧
    |f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (ts.map Prod.fst)) -
        (ts.map fun t => t.2.1).sum| ≤
      (1 + u_f32) ^ (Nat.clog 2 ts.length) * (ts.map fun t => t.2.2).sum +
      growth u_f32 (Nat.clog 2 ts.length) * (ts.map fun t => |t.2.1|).sum +
      η_f32 * ((ts.length - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (Nat.clog 2 ts.length - 1) := by
  have hu : 0 ≤ u_f32 := u_f32_pos.le
  have hη : 0 ≤ η_f32 := η_f32_pos.le
  have haux : ∀ (n : ℕ) (zs : List (UInt32 × ℝ × ℝ)), zs.length = n →
      (∀ t ∈ zs, (fromBits32 t.1).isFinite = true) →
      (∀ t ∈ zs, |f32ToReal t.1 - t.2.1| ≤ t.2.2) →
      (1 + u_f32) ^ (Nat.clog 2 n) *
        ((zs.map fun t => |t.2.1|).sum + (zs.map fun t => t.2.2).sum + (n : ℝ) * η_f32) ≤
          (Format.binary32.maxFiniteRat : ℝ) →
      (fromBits32 (IxNN.leftSplitFold add32v IxNN.f32NegZero (zs.map Prod.fst))).isFinite = true ∧
      |f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (zs.map Prod.fst)) -
          (zs.map fun t => t.2.1).sum| ≤
        (1 + u_f32) ^ (Nat.clog 2 n) * (zs.map fun t => t.2.2).sum +
        growth u_f32 (Nat.clog 2 n) * (zs.map fun t => |t.2.1|).sum +
        η_f32 * ((n - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (Nat.clog 2 n - 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro zs hlen hfin_z herr_z hbd_z
      cases zs with
      | nil =>
        subst hlen
        simp [IxNN.leftSplitFold_nil, IxNN.f32NegZero_isFinite, f32ToReal_negZero]
      | cons a rest =>
        cases rest with
        | nil =>
          have hn1 : n = 1 := by simpa using hlen.symm
          subst hn1
          have hc1 : Nat.clog 2 1 = 0 := by decide
          simp only [List.map_cons, List.map_nil, IxNN.leftSplitFold_singleton, List.sum_cons,
            List.sum_nil, add_zero, hc1, pow_zero, one_mul, growth_zero, zero_mul, Nat.sub_self,
            Nat.cast_zero, mul_zero]
          exact ⟨hfin_z a List.mem_cons_self, herr_z a List.mem_cons_self⟩
        | cons b rest' =>
          let ys := a :: b :: rest'
          have hylen : ys.length = n := hlen
          have hge2 : 2 ≤ n := by simp [ys] at hylen; omega
          obtain ⟨_, hmidLt, _⟩ := IxNN.leftSplitMid_spec hge2
          have hmidPos := IxNN.leftSplitMid_pos n
          obtain ⟨hcn_pos, hcm_eq, hcr_le⟩ := leftSplitMid_clog2 hge2
          let mid := IxNN.leftSplitMid n
          let ls := ys.take mid
          let rs := ys.drop mid
          have hsplit : ys = ls ++ rs := (List.take_append_drop mid ys).symm
          have hls_len : ls.length = mid := List.length_take_of_le (by omega)
          have hrs_len : rs.length = n - mid := by rw [List.length_drop, hylen]
          have hSum_nonneg : ∀ (ws : List (UInt32 × ℝ × ℝ)),
              (∀ t ∈ ws, |f32ToReal t.1 - t.2.1| ≤ t.2.2) →
              0 ≤ (ws.map fun t => |t.2.1|).sum ∧ 0 ≤ (ws.map fun t => t.2.2).sum := by
            intro ws hw
            refine ⟨List.sum_nonneg fun _ hm => by
                rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; exact abs_nonneg _,
              List.sum_nonneg fun _ hm => by
                rcases List.mem_map.mp hm with ⟨t, ht, rfl⟩
                exact le_trans (abs_nonneg _) (hw t ht)⟩
          have hls_fin : ∀ t ∈ ls, (fromBits32 t.1).isFinite = true :=
            fun t ht => hfin_z t (List.mem_of_mem_take ht)
          have hrs_fin : ∀ t ∈ rs, (fromBits32 t.1).isFinite = true :=
            fun t ht => hfin_z t (List.mem_of_mem_drop ht)
          have hls_err : ∀ t ∈ ls, |f32ToReal t.1 - t.2.1| ≤ t.2.2 :=
            fun t ht => herr_z t (List.mem_of_mem_take ht)
          have hrs_err : ∀ t ∈ rs, |f32ToReal t.1 - t.2.1| ≤ t.2.2 :=
            fun t ht => herr_z t (List.mem_of_mem_drop ht)
          have ⟨hMl_nn, hEl_nn⟩ := hSum_nonneg ls hls_err
          have ⟨hMr_nn, hEr_nn⟩ := hSum_nonneg rs hrs_err
          have hS_split : (ys.map fun t => t.2.1).sum =
              (ls.map fun t => t.2.1).sum + (rs.map fun t => t.2.1).sum := by
            conv_lhs => rw [hsplit]
            simp [List.map_append, List.sum_append]
          have hM_split : (ys.map fun t => |t.2.1|).sum =
              (ls.map fun t => |t.2.1|).sum + (rs.map fun t => |t.2.1|).sum := by
            conv_lhs => rw [hsplit]
            simp [List.map_append, List.sum_append]
          have hE_split : (ys.map fun t => t.2.2).sum =
              (ls.map fun t => t.2.2).sum + (rs.map fun t => t.2.2).sum := by
            conv_lhs => rw [hsplit]
            simp [List.map_append, List.sum_append]
          have hSubBd : ∀ (ws : List (UInt32 × ℝ × ℝ)) (m : ℕ),
              ws.length = m → m ≤ n →
              (ws.map fun t => |t.2.1|).sum ≤ (ys.map fun t => |t.2.1|).sum →
              (ws.map fun t => t.2.2).sum ≤ (ys.map fun t => t.2.2).sum →
              (∀ t ∈ ws, |f32ToReal t.1 - t.2.1| ≤ t.2.2) →
              (1 + u_f32) ^ (Nat.clog 2 m) *
                ((ws.map fun t => |t.2.1|).sum + (ws.map fun t => t.2.2).sum + (m : ℝ) * η_f32) ≤
                  (Format.binary32.maxFiniteRat : ℝ) := by
            intro ws m _ hmn hMw hEw hwe
            have ⟨h1, h2⟩ := hSum_nonneg ws hwe
            have hpow := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + u_f32) (clog2_mono hmn)
            have hmnR : (m : ℝ) * η_f32 ≤ (n : ℝ) * η_f32 :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hη
            have hnn : 0 ≤ (ws.map fun t => |t.2.1|).sum + (ws.map fun t => t.2.2).sum +
                (m : ℝ) * η_f32 := by
              have : 0 ≤ (m : ℝ) * η_f32 := mul_nonneg (Nat.cast_nonneg _) hη; linarith
            exact le_trans (mul_le_mul hpow (by linarith) hnn (pow_nonneg (by linarith) _)) hbd_z
          obtain ⟨hfl, hbl⟩ := ih mid hmidLt ls hls_len hls_fin hls_err
            (hSubBd ls mid hls_len (by omega) (by linarith) (by linarith) hls_err)
          obtain ⟨hfr, hbr⟩ := ih (n - mid) (by omega) rs hrs_len hrs_fin hrs_err
            (hSubBd rs (n - mid) hrs_len (by omega) (by linarith) (by linarith) hrs_err)
          -- Rewrite leftSplitFold using leftSplitFold_split
          have hmap_len : (ys.map Prod.fst).length = n := by rw [List.length_map, hylen]
          have hsplit_fold :
              IxNN.leftSplitFold add32v IxNN.f32NegZero (ys.map Prod.fst) =
                add32v (IxNN.leftSplitFold add32v IxNN.f32NegZero (ls.map Prod.fst))
                       (IxNN.leftSplitFold add32v IxNN.f32NegZero (rs.map Prod.fst)) := by
            rw [IxNN.leftSplitFold_split add32v IxNN.f32NegZero (ys.map Prod.fst) (by omega)]
            simp only [hmap_len, List.map_take, List.map_drop, mid, ls, rs]
          -- Helper for weakening child bounds to height `h - 1`
          let h := Nat.clog 2 n
          have hcm_eq' : Nat.clog 2 mid = h - 1 := hcm_eq
          have hcr_le' : Nat.clog 2 (n - mid) ≤ h - 1 := hcr_le
          have hchild_η : ∀ (m : ℕ), 1 ≤ m → Nat.clog 2 m ≤ h - 1 →
              (1 + u_f32) * (η_f32 * ((m - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (Nat.clog 2 m - 1)) ≤
                η_f32 * ((m - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (h - 1) := by
            intro m hm hcm
            by_cases hm1 : m = 1
            · subst hm1; simp
            · have hm2 : 2 ≤ m := by omega
              have hc_pos : 1 ≤ Nat.clog 2 m := (leftSplitMid_clog2 hm2).1
              have hpow : (1 + u_f32) * (1 + u_f32) ^ (Nat.clog 2 m - 1) ≤ (1 + u_f32) ^ (h - 1) := by
                rw [← pow_succ', show Nat.clog 2 m - 1 + 1 = Nat.clog 2 m by omega]
                exact pow_le_pow_right₀ (by linarith) hcm
              have hnn : 0 ≤ η_f32 * ((m - 1 : ℕ) : ℝ) := mul_nonneg hη (Nat.cast_nonneg _)
              calc (1 + u_f32) * (η_f32 * ((m - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (Nat.clog 2 m - 1))
                  = (η_f32 * ((m - 1 : ℕ) : ℝ)) * ((1 + u_f32) * (1 + u_f32) ^ (Nat.clog 2 m - 1)) := by ring
                _ ≤ (η_f32 * ((m - 1 : ℕ) : ℝ)) * (1 + u_f32) ^ (h - 1) :=
                    mul_le_mul_of_nonneg_left hpow hnn
          have hEl_weak : (1 + u_f32) ^ (Nat.clog 2 mid) * (ls.map fun t => t.2.2).sum ≤
              (1 + u_f32) ^ (h - 1) * (ls.map fun t => t.2.2).sum :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) hEl_nn
          have hEr_weak : (1 + u_f32) ^ (Nat.clog 2 (n - mid)) * (rs.map fun t => t.2.2).sum ≤
              (1 + u_f32) ^ (h - 1) * (rs.map fun t => t.2.2).sum :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) hEr_nn
          have hGl_weak : growth u_f32 (Nat.clog 2 mid) * (ls.map fun t => |t.2.1|).sum ≤
              growth u_f32 (h - 1) * (ls.map fun t => |t.2.1|).sum :=
            mul_le_mul_of_nonneg_right (growth_mono hu (by omega)) hMl_nn
          have hGr_weak : growth u_f32 (Nat.clog 2 (n - mid)) * (rs.map fun t => |t.2.1|).sum ≤
              growth u_f32 (h - 1) * (rs.map fun t => |t.2.1|).sum :=
            mul_le_mul_of_nonneg_right (growth_mono hu (by omega)) hMr_nn
          have hS_abs : |(ls.map fun t => t.2.1).sum + (rs.map fun t => t.2.1).sum| ≤
              (ys.map fun t => |t.2.1|).sum := by
            rw [← hS_split]
            simpa [List.map_map, Function.comp_def] using list_abs_sum_le (ys.map fun t => t.2.1)
          -- Overflow check for the root addition
          have hsum_max :
              |f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (ls.map Prod.fst)) +
               f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (rs.map Prod.fst))| ≤
                (Format.binary32.maxFiniteRat : ℝ) := by
            have htri :
                |f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (ls.map Prod.fst)) +
                 f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (rs.map Prod.fst))| ≤
                |(ls.map fun t => t.2.1).sum + (rs.map fun t => t.2.1).sum| +
                |f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (ls.map Prod.fst)) -
                  (ls.map fun t => t.2.1).sum| +
                |f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (rs.map Prod.fst)) -
                  (rs.map fun t => t.2.1).sum| := by
              have h1 := abs_add_le
                ((f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (ls.map Prod.fst)) -
                    (ls.map fun t => t.2.1).sum) +
                 (f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (rs.map Prod.fst)) -
                    (rs.map fun t => t.2.1).sum))
                ((ls.map fun t => t.2.1).sum + (rs.map fun t => t.2.1).sum)
              have h2 := abs_add_le
                (f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (ls.map Prod.fst)) -
                    (ls.map fun t => t.2.1).sum)
                (f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (rs.map Prod.fst)) -
                    (rs.map fun t => t.2.1).sum)
              have heq :
                  ((f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (ls.map Prod.fst)) -
                      (ls.map fun t => t.2.1).sum) +
                   (f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (rs.map Prod.fst)) -
                      (rs.map fun t => t.2.1).sum)) +
                  ((ls.map fun t => t.2.1).sum + (rs.map fun t => t.2.1).sum) =
                  f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (ls.map Prod.fst)) +
                  f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (rs.map Prod.fst)) := by ring
              rw [heq] at h1
              linarith
            have hηl_le : η_f32 * ((mid - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (Nat.clog 2 mid - 1) ≤
                η_f32 * ((mid - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (h - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega))
                (mul_nonneg hη (Nat.cast_nonneg _))
            have hηr_le : η_f32 * ((n - mid - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (Nat.clog 2 (n - mid) - 1) ≤
                η_f32 * ((n - mid - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (h - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega))
                (mul_nonneg hη (Nat.cast_nonneg _))
            have hnm_cast : ((mid - 1 : ℕ) : ℝ) + ((n - mid - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
              have : (mid - 1) + (n - mid - 1) ≤ n := by omega
              exact_mod_cast this
            have hpow_le : (1 + u_f32) ^ (h - 1) ≤ (1 + u_f32) ^ h :=
              pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
            have hinner_nn : 0 ≤ (ys.map fun t => |t.2.1|).sum + (ys.map fun t => t.2.2).sum +
                (n : ℝ) * η_f32 := by
              have : 0 ≤ (n : ℝ) * η_f32 := mul_nonneg (Nat.cast_nonneg _) hη
              linarith
            have hbound_hm1 :
                |f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (ls.map Prod.fst)) +
                 f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero (rs.map Prod.fst))| ≤
                (1 + u_f32) ^ (h - 1) *
                  ((ys.map fun t => |t.2.1|).sum + (ys.map fun t => t.2.2).sum + (n : ℝ) * η_f32) := by
              have hη_sum : η_f32 * ((mid - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (h - 1) +
                  η_f32 * ((n - mid - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (h - 1) ≤
                  (1 + u_f32) ^ (h - 1) * ((n : ℝ) * η_f32) := by
                have h1 : η_f32 * (((mid - 1 : ℕ) : ℝ) + ((n - mid - 1 : ℕ) : ℝ)) ≤
                    η_f32 * (n : ℝ) := mul_le_mul_of_nonneg_left hnm_cast hη
                have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith : 0 ≤ 1 + u_f32) (h - 1))
                linarith
              unfold growth at hbl hbr hGl_weak hGr_weak
              have hdist : (1 + u_f32) ^ (h - 1) *
                  ((ys.map fun t => |t.2.1|).sum + (ys.map fun t => t.2.2).sum + (n : ℝ) * η_f32) =
                  (ys.map fun t => |t.2.1|).sum +
                  ((1 + u_f32) ^ (h - 1) - 1) * (ls.map fun t => |t.2.1|).sum +
                  ((1 + u_f32) ^ (h - 1) - 1) * (rs.map fun t => |t.2.1|).sum +
                  (1 + u_f32) ^ (h - 1) * (ls.map fun t => t.2.2).sum +
                  (1 + u_f32) ^ (h - 1) * (rs.map fun t => t.2.2).sum +
                  (1 + u_f32) ^ (h - 1) * ((n : ℝ) * η_f32) := by
                rw [hM_split, hE_split]; ring
              linarith
            exact le_trans hbound_hm1 (le_trans (mul_le_mul_of_nonneg_right hpow_le hinner_nn) hbd_z)
          obtain ⟨hfa, hba⟩ := add32v_finite_and_error _ _ hfl hfr hsum_max
          rw [hsplit_fold]
          refine ⟨hfa, ?_⟩
          have hcomb := MixedError.add hu hbl hbr hba
          rw [hS_split]
          have hpow_h : (1 + u_f32) * (1 + u_f32) ^ (h - 1) = (1 + u_f32) ^ h := by
            rw [← pow_succ', show h - 1 + 1 = h by omega]
          have hgrowth_h : (1 + u_f32) * growth u_f32 (h - 1) + u_f32 = growth u_f32 h := by
            rw [← growth_succ, show h - 1 + 1 = h by omega]
          have h1_le_pow : (1 : ℝ) ≤ (1 + u_f32) ^ (h - 1) := one_le_pow₀ (by linarith)
          have hη_cl := hchild_η mid hmidPos (by omega)
          have hη_cr := hchild_η (n - mid) (by omega) (by omega)
          have hnm1 : ((mid - 1 : ℕ) : ℝ) + ((n - mid - 1 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) := by
            have : (mid - 1) + (n - mid - 1) + 1 = n - 1 := by omega
            exact_mod_cast this
          have hη_tot :
              (1 + u_f32) * (η_f32 * ((mid - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (Nat.clog 2 mid - 1) +
                η_f32 * ((n - mid - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (Nat.clog 2 (n - mid) - 1)) + η_f32 ≤
              η_f32 * ((n - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (h - 1) := by
            have hη1 : η_f32 ≤ η_f32 * (1 + u_f32) ^ (h - 1) := by nlinarith
            have hfac : η_f32 * ((mid - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (h - 1) +
                η_f32 * ((n - mid - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (h - 1) +
                η_f32 * (1 + u_f32) ^ (h - 1) =
                η_f32 * (((mid - 1 : ℕ) : ℝ) + ((n - mid - 1 : ℕ) : ℝ) + 1) *
                  (1 + u_f32) ^ (h - 1) := by ring
            rw [hnm1] at hfac
            linarith
          have hE_tot :
              (1 + u_f32) * ((1 + u_f32) ^ (Nat.clog 2 mid) * (ls.map fun t => t.2.2).sum +
                (1 + u_f32) ^ (Nat.clog 2 (n - mid)) * (rs.map fun t => t.2.2).sum) ≤
              (1 + u_f32) ^ h * (ys.map fun t => t.2.2).sum := by
            have h1 := mul_le_mul_of_nonneg_left (add_le_add hEl_weak hEr_weak) (by linarith : 0 ≤ 1 + u_f32)
            have h2 : (1 + u_f32) * ((1 + u_f32) ^ (h - 1) * (ls.map fun t => t.2.2).sum +
                (1 + u_f32) ^ (h - 1) * (rs.map fun t => t.2.2).sum) =
                ((1 + u_f32) * (1 + u_f32) ^ (h - 1)) *
                  ((ls.map fun t => t.2.2).sum + (rs.map fun t => t.2.2).sum) := by ring
            rw [h2, hpow_h, ← hE_split] at h1
            exact h1
          have hM_tot :
              (1 + u_f32) * (growth u_f32 (Nat.clog 2 mid) * (ls.map fun t => |t.2.1|).sum +
                growth u_f32 (Nat.clog 2 (n - mid)) * (rs.map fun t => |t.2.1|).sum) +
              u_f32 * |(ls.map fun t => t.2.1).sum + (rs.map fun t => t.2.1).sum| ≤
              growth u_f32 h * (ys.map fun t => |t.2.1|).sum := by
            have h1 := mul_le_mul_of_nonneg_left (add_le_add hGl_weak hGr_weak) (by linarith : 0 ≤ 1 + u_f32)
            have h2 := mul_le_mul_of_nonneg_left hS_abs hu
            have h3 : (1 + u_f32) * (growth u_f32 (h - 1) * (ls.map fun t => |t.2.1|).sum +
                growth u_f32 (h - 1) * (rs.map fun t => |t.2.1|).sum) +
                u_f32 * (ys.map fun t => |t.2.1|).sum =
                ((1 + u_f32) * growth u_f32 (h - 1) + u_f32) * (ys.map fun t => |t.2.1|).sum := by
              rw [hM_split]; ring
            rw [hgrowth_h] at h3
            linarith
          linarith
  exact haux ts.length ts rfl hfin herr hbd

/-- **Canonical `IxNN.leftSplitFold` Logarithmic `O(⌈log₂ n⌉ · u_f32)` Real Error Bound:**
Directly proves that `IxNN.leftSplitFold add32v f32NegZero xs` achieves logarithmic
error `growth u_f32 (Nat.clog 2 xs.length)` (exponentially tighter than naive sequential `O(n · u)`). -/
theorem leftSplitFold_add32v_real_error (xs : List UInt32)
    (hxs : ∀ x ∈ xs, (fromBits32 x).isFinite = true)
    (hbd : (1 + u_f32) ^ (Nat.clog 2 xs.length) *
      ((xs.map fun x => |f32ToReal x|).sum + (xs.length : ℝ) * η_f32) ≤
        (Format.binary32.maxFiniteRat : ℝ)) :
    (fromBits32 (IxNN.leftSplitFold add32v IxNN.f32NegZero xs)).isFinite = true ∧
    |f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero xs) - (xs.map f32ToReal).sum| ≤
      growth u_f32 (Nat.clog 2 xs.length) * (xs.map fun x => |f32ToReal x|).sum +
        η_f32 * ((xs.length - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (Nat.clog 2 xs.length - 1) := by
  let ts : List (UInt32 × ℝ × ℝ) := xs.map fun x => (x, f32ToReal x, 0)
  have hfst : ts.map Prod.fst = xs := by
    simp [ts, List.map_map, Function.comp_def]
  have hlen : ts.length = xs.length := by simp [ts]
  have hS : (ts.map fun t => t.2.1).sum = (xs.map f32ToReal).sum := by
    simp [ts, List.map_map, Function.comp_def]
  have hM : (ts.map fun t => |t.2.1|).sum = (xs.map fun x => |f32ToReal x|).sum := by
    simp [ts, List.map_map, Function.comp_def]
  have hE : (ts.map fun t => t.2.2).sum = 0 := by
    have hmap : (ts.map fun t => t.2.2) = List.replicate xs.length (0 : ℝ) := by
      simp only [ts, List.map_map, Function.comp_def]
      exact List.map_const'
    rw [hmap, List.sum_replicate, smul_zero]
  have hres := leftSplitFold_add32v_real_error_general ts
    (fun t ht => by rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩; exact hxs x hx)
    (fun t ht => by rcases List.mem_map.mp ht with ⟨x, _, rfl⟩; simp)
    (by rw [hlen, hM, hE, add_zero]; exact hbd)
  simpa [hfst, hlen, hS, hM, hE] using hres

/-- Higham / Rump `γ_{⌈log₂ n⌉}` form of `IxNN.leftSplitFold` real error bound. -/
theorem leftSplitFold_add32v_real_error_gamma (xs : List UInt32)
    (hxs : ∀ x ∈ xs, (fromBits32 x).isFinite = true)
    (hbd : (1 + u_f32) ^ (Nat.clog 2 xs.length) *
      ((xs.map fun x => |f32ToReal x|).sum + (xs.length : ℝ) * η_f32) ≤
        (Format.binary32.maxFiniteRat : ℝ))
    (hn : (Nat.clog 2 xs.length : ℝ) * u_f32 < 1) :
    (fromBits32 (IxNN.leftSplitFold add32v IxNN.f32NegZero xs)).isFinite = true ∧
    |f32ToReal (IxNN.leftSplitFold add32v IxNN.f32NegZero xs) - (xs.map f32ToReal).sum| ≤
      gamma u_f32 (Nat.clog 2 xs.length) * (xs.map fun x => |f32ToReal x|).sum +
        η_f32 * ((xs.length - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (Nat.clog 2 xs.length - 1) := by
  obtain ⟨hf, he⟩ := leftSplitFold_add32v_real_error xs hxs hbd
  refine ⟨hf, he.trans (add_le_add (mul_le_mul_of_nonneg_right
    (growth_le_gamma u_f32_pos.le _ hn)
    (List.sum_nonneg fun _ h => by rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact abs_nonneg _))
    le_rfl)⟩

/-- IEEE-754 `-0.0` in binary64 (`0x8000_0000_0000_0000`). -/
def f64NegZero : UInt64 := 0x8000_0000_0000_0000

theorem f64NegZero_isFinite : (fromBits64 f64NegZero).isFinite = true := by decide

theorem f64ToReal_negZero : f64ToReal f64NegZero = 0 := by
  have hd : decode (fromBits64 f64NegZero) = .finite true 0 0 := by decide
  unfold f64ToReal toReal
  rw [hd]
  simp [Value.rat, Value.toRat?, Value.sig]

/-- **Canonical `leftSplitFold` Logarithmic `O(⌈log₂ n⌉ · u_f64)` Error Bound for `F64`:**
Binary64 counterpart with `u_f64 = 2^(-53)` and `η_f64 = 2^(-1075)`. -/
theorem leftSplitFold_add64v_real_error (xs : List UInt64)
    (hxs : ∀ x ∈ xs, (fromBits64 x).isFinite = true)
    (hbd : (1 + u_f64) ^ (Nat.clog 2 xs.length) *
      ((xs.map fun x => |f64ToReal x|).sum + (xs.length : ℝ) * η_f64) ≤
        (Format.binary64.maxFiniteRat : ℝ)) :
    (fromBits64 (IxNN.leftSplitFold add64v f64NegZero xs)).isFinite = true ∧
    |f64ToReal (IxNN.leftSplitFold add64v f64NegZero xs) - (xs.map f64ToReal).sum| ≤
      growth u_f64 (Nat.clog 2 xs.length) * (xs.map fun x => |f64ToReal x|).sum +
        η_f64 * ((xs.length - 1 : ℕ) : ℝ) * (1 + u_f64) ^ (Nat.clog 2 xs.length - 1) := by
  have hu : 0 ≤ u_f64 := u_f64_pos.le
  have hη : 0 ≤ η_f64 := η_f64_pos.le
  have haux : ∀ (n : ℕ) (zs : List UInt64), zs.length = n →
      (∀ z ∈ zs, (fromBits64 z).isFinite = true) →
      (1 + u_f64) ^ (Nat.clog 2 n) *
        ((zs.map fun z => |f64ToReal z|).sum + (n : ℝ) * η_f64) ≤
          (Format.binary64.maxFiniteRat : ℝ) →
      (fromBits64 (IxNN.leftSplitFold add64v f64NegZero zs)).isFinite = true ∧
      |f64ToReal (IxNN.leftSplitFold add64v f64NegZero zs) - (zs.map f64ToReal).sum| ≤
        growth u_f64 (Nat.clog 2 n) * (zs.map fun z => |f64ToReal z|).sum +
        η_f64 * ((n - 1 : ℕ) : ℝ) * (1 + u_f64) ^ (Nat.clog 2 n - 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro zs hlen hfin_z hbd_z
      cases zs with
      | nil =>
        subst hlen
        simp [IxNN.leftSplitFold_nil, f64NegZero_isFinite, f64ToReal_negZero]
      | cons a rest =>
        cases rest with
        | nil =>
          have hn1 : n = 1 := by simpa using hlen.symm
          subst hn1
          have hc1 : Nat.clog 2 1 = 0 := by decide
          simp [IxNN.leftSplitFold_singleton, hc1, hfin_z a List.mem_cons_self]
        | cons b rest' =>
          let ys := a :: b :: rest'
          have hylen : ys.length = n := hlen
          have hge2 : 2 ≤ n := by simp [ys] at hylen; omega
          obtain ⟨_, hmidLt, _⟩ := IxNN.leftSplitMid_spec hge2
          have hmidPos := IxNN.leftSplitMid_pos n
          obtain ⟨hcn_pos, hcm_eq, hcr_le⟩ := leftSplitMid_clog2 hge2
          let mid := IxNN.leftSplitMid n
          let ls := ys.take mid
          let rs := ys.drop mid
          have hsplit : ys = ls ++ rs := (List.take_append_drop mid ys).symm
          have hls_len : ls.length = mid := List.length_take_of_le (by omega)
          have hrs_len : rs.length = n - mid := by rw [List.length_drop, hylen]
          have hMl_nn : 0 ≤ (ls.map fun z => |f64ToReal z|).sum :=
            List.sum_nonneg fun _ hm => by rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; exact abs_nonneg _
          have hMr_nn : 0 ≤ (rs.map fun z => |f64ToReal z|).sum :=
            List.sum_nonneg fun _ hm => by rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; exact abs_nonneg _
          have hS_split : (ys.map f64ToReal).sum = (ls.map f64ToReal).sum + (rs.map f64ToReal).sum := by
            conv_lhs => rw [hsplit]; simp [List.map_append, List.sum_append]
          have hM_split : (ys.map fun z => |f64ToReal z|).sum =
              (ls.map fun z => |f64ToReal z|).sum + (rs.map fun z => |f64ToReal z|).sum := by
            conv_lhs => rw [hsplit]; simp [List.map_append, List.sum_append]
          have hSubBd : ∀ (ws : List UInt64) (m : ℕ), ws.length = m → m ≤ n →
              (ws.map fun z => |f64ToReal z|).sum ≤ (ys.map fun z => |f64ToReal z|).sum →
              (1 + u_f64) ^ (Nat.clog 2 m) *
                ((ws.map fun z => |f64ToReal z|).sum + (m : ℝ) * η_f64) ≤
                  (Format.binary64.maxFiniteRat : ℝ) := by
            intro ws m _ hmn hMw
            have h1 : 0 ≤ (ws.map fun z => |f64ToReal z|).sum :=
              List.sum_nonneg fun _ hm => by rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; exact abs_nonneg _
            have hpow := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + u_f64) (clog2_mono hmn)
            have hmnR : (m : ℝ) * η_f64 ≤ (n : ℝ) * η_f64 :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hη
            have hnn : 0 ≤ (ws.map fun z => |f64ToReal z|).sum + (m : ℝ) * η_f64 :=
              add_nonneg h1 (mul_nonneg (Nat.cast_nonneg _) hη)
            exact le_trans (mul_le_mul hpow (by linarith) hnn (pow_nonneg (by linarith) _)) hbd_z
          obtain ⟨hfl, hbl⟩ := ih mid hmidLt ls hls_len
            (fun t ht => hfin_z t (List.mem_of_mem_take ht))
            (hSubBd ls mid hls_len (by omega) (by linarith))
          obtain ⟨hfr, hbr⟩ := ih (n - mid) (by omega) rs hrs_len
            (fun t ht => hfin_z t (List.mem_of_mem_drop ht))
            (hSubBd rs (n - mid) hrs_len (by omega) (by linarith))
          let h := Nat.clog 2 n
          have hcm_eq' : Nat.clog 2 mid = h - 1 := hcm_eq
          have hcr_le' : Nat.clog 2 (n - mid) ≤ h - 1 := hcr_le
          have hGl_weak : growth u_f64 (Nat.clog 2 mid) * (ls.map fun z => |f64ToReal z|).sum ≤
              growth u_f64 (h - 1) * (ls.map fun z => |f64ToReal z|).sum :=
            mul_le_mul_of_nonneg_right (growth_mono hu (by omega)) hMl_nn
          have hGr_weak : growth u_f64 (Nat.clog 2 (n - mid)) * (rs.map fun z => |f64ToReal z|).sum ≤
              growth u_f64 (h - 1) * (rs.map fun z => |f64ToReal z|).sum :=
            mul_le_mul_of_nonneg_right (growth_mono hu (by omega)) hMr_nn
          have hS_abs : |(ls.map f64ToReal).sum + (rs.map f64ToReal).sum| ≤
              (ys.map fun z => |f64ToReal z|).sum := by
            rw [← hS_split]
            simpa [List.map_map, Function.comp_def] using list_abs_sum_le (ys.map f64ToReal)
          have hsum_max :
              |f64ToReal (IxNN.leftSplitFold add64v f64NegZero ls) +
               f64ToReal (IxNN.leftSplitFold add64v f64NegZero rs)| ≤
                (Format.binary64.maxFiniteRat : ℝ) := by
            have htri := abs_add_le
              ((f64ToReal (IxNN.leftSplitFold add64v f64NegZero ls) - (ls.map f64ToReal).sum) +
               (f64ToReal (IxNN.leftSplitFold add64v f64NegZero rs) - (rs.map f64ToReal).sum))
              ((ls.map f64ToReal).sum + (rs.map f64ToReal).sum)
            have h2 := abs_add_le
              (f64ToReal (IxNN.leftSplitFold add64v f64NegZero ls) - (ls.map f64ToReal).sum)
              (f64ToReal (IxNN.leftSplitFold add64v f64NegZero rs) - (rs.map f64ToReal).sum)
            have heq : ((f64ToReal (IxNN.leftSplitFold add64v f64NegZero ls) - (ls.map f64ToReal).sum) +
                (f64ToReal (IxNN.leftSplitFold add64v f64NegZero rs) - (rs.map f64ToReal).sum)) +
                ((ls.map f64ToReal).sum + (rs.map f64ToReal).sum) =
                f64ToReal (IxNN.leftSplitFold add64v f64NegZero ls) +
                f64ToReal (IxNN.leftSplitFold add64v f64NegZero rs) := by ring
            rw [heq] at htri
            have hηl_le : η_f64 * ((mid - 1 : ℕ) : ℝ) * (1 + u_f64) ^ (Nat.clog 2 mid - 1) ≤
                η_f64 * ((mid - 1 : ℕ) : ℝ) * (1 + u_f64) ^ (h - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega))
                (mul_nonneg hη (Nat.cast_nonneg _))
            have hηr_le : η_f64 * ((n - mid - 1 : ℕ) : ℝ) * (1 + u_f64) ^ (Nat.clog 2 (n - mid) - 1) ≤
                η_f64 * ((n - mid - 1 : ℕ) : ℝ) * (1 + u_f64) ^ (h - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega))
                (mul_nonneg hη (Nat.cast_nonneg _))
            have hnm_cast : ((mid - 1 : ℕ) : ℝ) + ((n - mid - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
              have : (mid - 1) + (n - mid - 1) ≤ n := by omega
              exact_mod_cast this
            have hη_sum : η_f64 * ((mid - 1 : ℕ) : ℝ) * (1 + u_f64) ^ (h - 1) +
                η_f64 * ((n - mid - 1 : ℕ) : ℝ) * (1 + u_f64) ^ (h - 1) ≤
                (1 + u_f64) ^ (h - 1) * ((n : ℝ) * η_f64) := by
              have h1 := mul_le_mul_of_nonneg_left hnm_cast hη
              have h2' := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith : 0 ≤ 1 + u_f64) (h - 1))
              linarith
            have hpow_le : (1 + u_f64) ^ (h - 1) ≤ (1 + u_f64) ^ h :=
              pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
            have hinner_nn : 0 ≤ (ys.map fun z => |f64ToReal z|).sum + (n : ℝ) * η_f64 := by
              have : 0 ≤ (n : ℝ) * η_f64 := mul_nonneg (Nat.cast_nonneg _) hη; linarith
            unfold growth at hbl hbr hGl_weak hGr_weak
            have hdist : (1 + u_f64) ^ (h - 1) * ((ys.map fun z => |f64ToReal z|).sum + (n : ℝ) * η_f64) =
                (ys.map fun z => |f64ToReal z|).sum +
                ((1 + u_f64) ^ (h - 1) - 1) * (ls.map fun z => |f64ToReal z|).sum +
                ((1 + u_f64) ^ (h - 1) - 1) * (rs.map fun z => |f64ToReal z|).sum +
                (1 + u_f64) ^ (h - 1) * ((n : ℝ) * η_f64) := by
              rw [hM_split]; ring
            have hbound_hm1 :
                |f64ToReal (IxNN.leftSplitFold add64v f64NegZero ls) +
                 f64ToReal (IxNN.leftSplitFold add64v f64NegZero rs)| ≤
                (1 + u_f64) ^ (h - 1) * ((ys.map fun z => |f64ToReal z|).sum + (n : ℝ) * η_f64) := by
              linarith
            exact le_trans hbound_hm1 (le_trans (mul_le_mul_of_nonneg_right hpow_le hinner_nn) hbd_z)
          obtain ⟨hfa, hba⟩ := add64v_finite_and_error _ _ hfl hfr hsum_max
          rw [IxNN.leftSplitFold_split add64v f64NegZero ys (by omega)]
          simp only [hylen]
          change (fromBits64 (add64v (IxNN.leftSplitFold add64v f64NegZero ls)
              (IxNN.leftSplitFold add64v f64NegZero rs))).isFinite = true ∧ _
          refine ⟨hfa, ?_⟩
          have hcomb := MixedError.add hu hbl hbr hba
          rw [hS_split]
          have hchild_η : ∀ (m : ℕ), 1 ≤ m → Nat.clog 2 m ≤ h - 1 →
              (1 + u_f64) * (η_f64 * ((m - 1 : ℕ) : ℝ) * (1 + u_f64) ^ (Nat.clog 2 m - 1)) ≤
                η_f64 * ((m - 1 : ℕ) : ℝ) * (1 + u_f64) ^ (h - 1) := by
            intro m hm hcm
            by_cases hm1 : m = 1
            · subst hm1; simp
            · have hc_pos : 1 ≤ Nat.clog 2 m := (leftSplitMid_clog2 (by omega)).1
              have hpow : (1 + u_f64) * (1 + u_f64) ^ (Nat.clog 2 m - 1) ≤ (1 + u_f64) ^ (h - 1) := by
                rw [← pow_succ', show Nat.clog 2 m - 1 + 1 = Nat.clog 2 m by omega]
                exact pow_le_pow_right₀ (by linarith) hcm
              calc (1 + u_f64) * (η_f64 * ((m - 1 : ℕ) : ℝ) * (1 + u_f64) ^ (Nat.clog 2 m - 1))
                  = (η_f64 * ((m - 1 : ℕ) : ℝ)) * ((1 + u_f64) * (1 + u_f64) ^ (Nat.clog 2 m - 1)) := by ring
                _ ≤ (η_f64 * ((m - 1 : ℕ) : ℝ)) * (1 + u_f64) ^ (h - 1) :=
                    mul_le_mul_of_nonneg_left hpow (mul_nonneg hη (Nat.cast_nonneg _))
          have hη_cl := hchild_η mid hmidPos (by omega)
          have hη_cr := hchild_η (n - mid) (by omega) (by omega)
          have h1_le_pow : (1 : ℝ) ≤ (1 + u_f64) ^ (h - 1) := one_le_pow₀ (by linarith)
          have hnm1 : ((mid - 1 : ℕ) : ℝ) + ((n - mid - 1 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) := by
            have : (mid - 1) + (n - mid - 1) + 1 = n - 1 := by omega
            exact_mod_cast this
          have hη_tot :
              (1 + u_f64) * (η_f64 * ((mid - 1 : ℕ) : ℝ) * (1 + u_f64) ^ (Nat.clog 2 mid - 1) +
                η_f64 * ((n - mid - 1 : ℕ) : ℝ) * (1 + u_f64) ^ (Nat.clog 2 (n - mid) - 1)) + η_f64 ≤
              η_f64 * ((n - 1 : ℕ) : ℝ) * (1 + u_f64) ^ (h - 1) := by
            have hη1 : η_f64 ≤ η_f64 * (1 + u_f64) ^ (h - 1) := by nlinarith
            have hfac : η_f64 * ((mid - 1 : ℕ) : ℝ) * (1 + u_f64) ^ (h - 1) +
                η_f64 * ((n - mid - 1 : ℕ) : ℝ) * (1 + u_f64) ^ (h - 1) +
                η_f64 * (1 + u_f64) ^ (h - 1) =
                η_f64 * (((mid - 1 : ℕ) : ℝ) + ((n - mid - 1 : ℕ) : ℝ) + 1) *
                  (1 + u_f64) ^ (h - 1) := by ring
            rw [hnm1] at hfac; linarith
          have hgrowth_h : (1 + u_f64) * growth u_f64 (h - 1) + u_f64 = growth u_f64 h := by
            rw [← growth_succ, show h - 1 + 1 = h by omega]
          have hM_tot :
              (1 + u_f64) * (growth u_f64 (Nat.clog 2 mid) * (ls.map fun z => |f64ToReal z|).sum +
                growth u_f64 (Nat.clog 2 (n - mid)) * (rs.map fun z => |f64ToReal z|).sum) +
              u_f64 * |(ls.map f64ToReal).sum + (rs.map f64ToReal).sum| ≤
              growth u_f64 h * (ys.map fun z => |f64ToReal z|).sum := by
            have h1 := mul_le_mul_of_nonneg_left (add_le_add hGl_weak hGr_weak) (by linarith : 0 ≤ 1 + u_f64)
            have h2 := mul_le_mul_of_nonneg_left hS_abs hu
            have h3 : (1 + u_f64) * (growth u_f64 (h - 1) * (ls.map fun z => |f64ToReal z|).sum +
                growth u_f64 (h - 1) * (rs.map fun z => |f64ToReal z|).sum) +
                u_f64 * (ys.map fun z => |f64ToReal z|).sum =
                ((1 + u_f64) * growth u_f64 (h - 1) + u_f64) * (ys.map fun z => |f64ToReal z|).sum := by
              rw [hM_split]; ring
            rw [hgrowth_h] at h3; linarith
          linarith
  exact haux xs.length xs rfl hxs hbd

/-! ## Production `IxNN.dotF32` / `dotF32SplitK` / `dotBF16ToF32` Logarithmic Error Bounds -/

private theorem list_range_map_sum {α : Type} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Finset.sum_range_succ]

private theorem sum_range_mul_block (m B : ℕ) (g : ℕ → ℝ) :
    ∑ t ∈ Finset.range m, ∑ lane ∈ Finset.range B, g (t * B + lane) =
      ∑ idx ∈ Finset.range (m * B), g idx := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

private theorem sum_range_16_lanes (g : ℕ → ℝ) :
    ∑ lane ∈ Finset.range 16, ∑ t ∈ Finset.range 16, g (t * 16 + lane) =
      ∑ idx ∈ Finset.range 256, g idx := by
  rw [Finset.sum_comm]
  exact sum_range_mul_block 16 16 g

private def chunkExactTerm (xChunk wChunk : Array UInt32) (idx : ℕ) : ℝ :=
  if h : idx < xChunk.size ∧ idx < wChunk.size then
    f32ToReal (xChunk[idx]'h.1) * f32ToReal (wChunk[idx]'h.2)
  else 0

private theorem fmaLaneChunk_real_error (xChunk wChunk : Array UInt32) (lane : ℕ)
    (hx : ∀ (i : ℕ) (hi : i < xChunk.size), (fromBits32 (xChunk[i]'hi)).isFinite = true)
    (hw : ∀ (i : ℕ) (hi : i < wChunk.size), (fromBits32 (wChunk[i]'hi)).isFinite = true)
    (hbd : (1 + u_f32) ^ 16 *
      ((∑ t ∈ Finset.range 16, |chunkExactTerm xChunk wChunk (t * IxNN.K_TILE + lane)|) +
        16 * η_f32) ≤ (Format.binary32.maxFiniteRat : ℝ)) :
    (fromBits32 (IxNN.fmaLaneChunk xChunk wChunk lane)).isFinite = true ∧
    |f32ToReal (IxNN.fmaLaneChunk xChunk wChunk lane) -
        ∑ t ∈ Finset.range 16, chunkExactTerm xChunk wChunk (t * IxNN.K_TILE + lane)| ≤
      growth u_f32 16 *
        (∑ t ∈ Finset.range 16, |chunkExactTerm xChunk wChunk (t * IxNN.K_TILE + lane)|) +
      η_f32 * geomWeight u_f32 16 := by
  let step : UInt32 → ℕ → UInt32 := fun acc t =>
    let idx := t * IxNN.K_TILE + lane
    if h : idx < xChunk.size ∧ idx < wChunk.size then
      fma32v (xChunk[idx]'h.1) (wChunk[idx]'h.2) acc
    else acc
  have hu : 0 ≤ u_f32 := u_f32_pos.le
  have hη : 0 ≤ η_f32 := η_f32_pos.le
  have haux : ∀ k : ℕ, k ≤ 16 →
      let r := (List.range k).foldl step IxNN.f32NegZero
      (fromBits32 r).isFinite = true ∧
      |f32ToReal r - ∑ t ∈ Finset.range k, chunkExactTerm xChunk wChunk (t * IxNN.K_TILE + lane)| ≤
        growth u_f32 k *
          (∑ t ∈ Finset.range k, |chunkExactTerm xChunk wChunk (t * IxNN.K_TILE + lane)|) +
        η_f32 * geomWeight u_f32 k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [IxNN.f32NegZero_isFinite, f32ToReal_negZero]
    | succ k ih =>
      intro hk
      obtain ⟨hfin_k, herr_k⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      dsimp only [step]
      split
      · rename_i hidx
        have hxf := hx _ hidx.1
        have hwf := hw _ hidx.2
        have hterm : chunkExactTerm xChunk wChunk (k * IxNN.K_TILE + lane) =
            f32ToReal (xChunk[k * IxNN.K_TILE + lane]'hidx.1) *
            f32ToReal (wChunk[k * IxNN.K_TILE + lane]'hidx.2) := by
          unfold chunkExactTerm; simp [hidx]
        let v := f32ToReal (xChunk[k * IxNN.K_TILE + lane]'hidx.1) *
                 f32ToReal (wChunk[k * IxNN.K_TILE + lane]'hidx.2)
        let Sk := ∑ t ∈ Finset.range k, chunkExactTerm xChunk wChunk (t * IxNN.K_TILE + lane)
        let Mk := ∑ t ∈ Finset.range k, |chunkExactTerm xChunk wChunk (t * IxNN.K_TILE + lane)|
        have hSk_le : |Sk| ≤ Mk := Finset.abs_sum_le_sum_abs _ _
        have hMk_nn : 0 ≤ Mk := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hMk1_le : Mk + |v| ≤
            ∑ t ∈ Finset.range 16, |chunkExactTerm xChunk wChunk (t * IxNN.K_TILE + lane)| := by
          dsimp only [v]
          rw [← hterm]
          have hsub : Mk + |chunkExactTerm xChunk wChunk (k * IxNN.K_TILE + lane)| =
              ∑ t ∈ Finset.range (k + 1), |chunkExactTerm xChunk wChunk (t * IxNN.K_TILE + lane)| :=
            (Finset.sum_range_succ _ k).symm
          rw [hsub]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
            fun _ _ _ => abs_nonneg _
        have hgw_le : geomWeight u_f32 k ≤ (k : ℝ) * (1 + u_f32) ^ k :=
          le_trans (geomWeight_le_mul_pow hu k)
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _))
              (Nat.cast_nonneg _))
        have hfma_max : |v + f32ToReal ((List.range k).foldl step IxNN.f32NegZero)| ≤
            (Format.binary32.maxFiniteRat : ℝ) := by
          have hacc : |f32ToReal ((List.range k).foldl step IxNN.f32NegZero)| ≤
              (1 + u_f32) ^ k * Mk + η_f32 * geomWeight u_f32 k := by
            have htri := abs_add_le
              (f32ToReal ((List.range k).foldl step IxNN.f32NegZero) - Sk) Sk
            rw [sub_add_cancel] at htri
            unfold growth at herr_k
            linarith
          have h1_le : (1 : ℝ) ≤ (1 + u_f32) ^ k := one_le_pow₀ (by linarith)
          have hpow_le : (1 + u_f32) ^ k ≤ (1 + u_f32) ^ 16 :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have htri := abs_add_le v (f32ToReal ((List.range k).foldl step IxNN.f32NegZero))
          have hv_le : |v| ≤ (1 + u_f32) ^ k * |v| := by nlinarith [abs_nonneg v]
          have hk_le16 : (k : ℝ) * η_f32 ≤ 16 * η_f32 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ 16 by omega)) hη
          have hη_gw : η_f32 * geomWeight u_f32 k ≤ (1 + u_f32) ^ k * (16 * η_f32) := by
            have h1 := mul_le_mul_of_nonneg_left hgw_le hη
            have h2 := mul_le_mul_of_nonneg_left hk_le16 (pow_nonneg (by linarith : 0 ≤ 1 + u_f32) k)
            linarith
          have hstep1 : |v + f32ToReal ((List.range k).foldl step IxNN.f32NegZero)| ≤
              (1 + u_f32) ^ k * ((Mk + |v|) + 16 * η_f32) := by linarith
          have hnn : 0 ≤ (Mk + |v|) + 16 * η_f32 := by
            have : 0 ≤ |v| := abs_nonneg _; linarith
          exact le_trans hstep1
            (le_trans (mul_le_mul hpow_le (by linarith) hnn (pow_nonneg (by linarith) _)) hbd)
        obtain ⟨hff, hfe⟩ := fma32v_finite_and_error _ _ _ hxf hwf hfin_k hfma_max
        refine ⟨hff, ?_⟩
        rw [hterm]
        have htri1 := abs_add_le
          (f32ToReal (fma32v (xChunk[k * IxNN.K_TILE + lane]'hidx.1)
              (wChunk[k * IxNN.K_TILE + lane]'hidx.2) ((List.range k).foldl step IxNN.f32NegZero)) -
            (v + f32ToReal ((List.range k).foldl step IxNN.f32NegZero)))
          (f32ToReal ((List.range k).foldl step IxNN.f32NegZero) - Sk)
        have heq1 : (f32ToReal (fma32v (xChunk[k * IxNN.K_TILE + lane]'hidx.1)
              (wChunk[k * IxNN.K_TILE + lane]'hidx.2) ((List.range k).foldl step IxNN.f32NegZero)) -
            (v + f32ToReal ((List.range k).foldl step IxNN.f32NegZero))) +
            (f32ToReal ((List.range k).foldl step IxNN.f32NegZero) - Sk) =
            f32ToReal (fma32v (xChunk[k * IxNN.K_TILE + lane]'hidx.1)
              (wChunk[k * IxNN.K_TILE + lane]'hidx.2) ((List.range k).foldl step IxNN.f32NegZero)) -
            (Sk + v) := by ring
        rw [heq1] at htri1
        have hmag : |v + f32ToReal ((List.range k).foldl step IxNN.f32NegZero)| ≤
            |v| + Mk + |f32ToReal ((List.range k).foldl step IxNN.f32NegZero) - Sk| := by
          have ht1 := abs_add_le v (f32ToReal ((List.range k).foldl step IxNN.f32NegZero))
          have ht2 := abs_add_le (f32ToReal ((List.range k).foldl step IxNN.f32NegZero) - Sk) Sk
          rw [sub_add_cancel] at ht2
          linarith
        unfold MixedError at hfe
        have hu_mag := mul_le_mul_of_nonneg_left hmag hu
        rw [growth_succ, geomWeight_succ]
        have hv_g : 0 ≤ (1 + u_f32) * growth u_f32 k * |v| :=
          mul_nonneg (mul_nonneg (by linarith) (growth_nonneg hu k)) (abs_nonneg _)
        change |f32ToReal (fma32v (xChunk[k * IxNN.K_TILE + lane]'hidx.1)
              (wChunk[k * IxNN.K_TILE + lane]'hidx.2) ((List.range k).foldl step IxNN.f32NegZero)) -
            (Sk + v)| ≤ ((1 + u_f32) * growth u_f32 k + u_f32) * (Mk + |v|) +
              η_f32 * (1 + (1 + u_f32) * geomWeight u_f32 k)
        nlinarith
      · rename_i hnot
        have hterm0 : chunkExactTerm xChunk wChunk (k * IxNN.K_TILE + lane) = 0 := by
          unfold chunkExactTerm; simp [hnot]
        rw [hterm0, abs_zero, add_zero, add_zero]
        refine ⟨hfin_k, ?_⟩
        have hg := growth_mono hu (Nat.le_succ k)
        have hgw := geomWeight_mono hu (Nat.le_succ k)
        have hMk_nn : 0 ≤ ∑ t ∈ Finset.range k,
            |chunkExactTerm xChunk wChunk (t * IxNN.K_TILE + lane)| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right hg hMk_nn, mul_le_mul_of_nonneg_left hgw hη]
  exact haux 16 (Nat.le_refl 16)

/-- **Chunk-Level `IxNN.chunkDotF32` Real Error Bound (`growth u_f32 20`):**
Proves that the 16-lane FMA + height-4 `leftSplit` chunk dot product (`CHUNK_SIZE = 256`)
has relative error factor `growth u_f32 20` (`= (1 + u_f32)^20 - 1`, vs `256` naive). -/
theorem chunkDotF32_real_error (xChunk wChunk : Array UInt32)
    (hx : ∀ (i : ℕ) (hi : i < xChunk.size), (fromBits32 (xChunk[i]'hi)).isFinite = true)
    (hw : ∀ (i : ℕ) (hi : i < wChunk.size), (fromBits32 (wChunk[i]'hi)).isFinite = true)
    (hbd : (1 + u_f32) ^ 20 *
      ((∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx|) + 272 * η_f32) ≤
        (Format.binary32.maxFiniteRat : ℝ)) :
    (fromBits32 (IxNN.chunkDotF32 xChunk wChunk)).isFinite = true ∧
    |f32ToReal (IxNN.chunkDotF32 xChunk wChunk) -
        ∑ idx ∈ Finset.range 256, chunkExactTerm xChunk wChunk idx| ≤
      growth u_f32 20 * (∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx|) +
        271 * η_f32 * (1 + u_f32) ^ 19 := by
  have hu : 0 ≤ u_f32 := u_f32_pos.le
  have hη : 0 ≤ η_f32 := η_f32_pos.le
  let laneSum : ℕ → ℝ := fun lane =>
    ∑ t ∈ Finset.range 16, chunkExactTerm xChunk wChunk (t * IxNN.K_TILE + lane)
  let laneMass : ℕ → ℝ := fun lane =>
    ∑ t ∈ Finset.range 16, |chunkExactTerm xChunk wChunk (t * IxNN.K_TILE + lane)|
  let laneErr : ℕ → ℝ := fun lane =>
    growth u_f32 16 * laneMass lane + η_f32 * geomWeight u_f32 16
  have hSum_lanes : ∑ lane ∈ Finset.range 16, laneSum lane =
      ∑ idx ∈ Finset.range 256, chunkExactTerm xChunk wChunk idx :=
    sum_range_16_lanes (chunkExactTerm xChunk wChunk)
  have hMass_lanes : ∑ lane ∈ Finset.range 16, laneMass lane =
      ∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx| :=
    sum_range_16_lanes fun idx => |chunkExactTerm xChunk wChunk idx|
  have hM_nn : 0 ≤ ∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hLaneOk : ∀ lane ∈ List.range 16,
      (fromBits32 (IxNN.fmaLaneChunk xChunk wChunk lane)).isFinite = true ∧
      |f32ToReal (IxNN.fmaLaneChunk xChunk wChunk lane) - laneSum lane| ≤ laneErr lane := by
    intro lane hlane
    have hlt : lane < 16 := List.mem_range.mp hlane
    apply fmaLaneChunk_real_error xChunk wChunk lane hx hw
    have hlm_le : laneMass lane ≤ ∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx| := by
      rw [← hMass_lanes]
      exact Finset.single_le_sum (f := laneMass)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hlt)
    have hpow := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + u_f32) (by decide : 16 ≤ 20)
    have hnn : 0 ≤ laneMass lane + 16 * η_f32 :=
      add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
    exact le_trans (mul_le_mul hpow (by linarith) hnn (pow_nonneg (by linarith) _)) hbd
  let ts : List (UInt32 × ℝ × ℝ) := (List.range 16).map fun lane =>
    (IxNN.fmaLaneChunk xChunk wChunk lane, laneSum lane, laneErr lane)
  have hts_fst : ts.map Prod.fst = IxNN.chunkLanesF32 xChunk wChunk := by
    simp [ts, IxNN.chunkLanesF32, List.map_map, Function.comp_def]
  have hts_len : ts.length = 16 := by simp [ts]
  have hcl16 : Nat.clog 2 16 = 4 := by decide
  have hts_S : (ts.map fun t => t.2.1).sum =
      ∑ idx ∈ Finset.range 256, chunkExactTerm xChunk wChunk idx := by
    simp only [ts, List.map_map, Function.comp_def]
    exact (list_range_map_sum 16 laneSum).trans hSum_lanes
  have hts_M_le : (ts.map fun t => |t.2.1|).sum ≤
      ∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx| := by
    simp only [ts, List.map_map, Function.comp_def]
    rw [list_range_map_sum 16 (fun lane => |laneSum lane|), ← hMass_lanes]
    exact Finset.sum_le_sum fun lane _ => Finset.abs_sum_le_sum_abs _ _
  have hts_E : (ts.map fun t => t.2.2).sum =
      growth u_f32 16 * (∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx|) +
      16 * (η_f32 * geomWeight u_f32 16) := by
    simp only [ts, List.map_map, Function.comp_def]
    rw [list_range_map_sum 16 laneErr]
    simp only [laneErr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.mul_sum, hMass_lanes]
    norm_num
  have hgw16 : geomWeight u_f32 16 ≤ 16 * (1 + u_f32) ^ 15 := by
    simpa using geomWeight_le_mul_pow hu 16
  have hts_bd : (1 + u_f32) ^ (Nat.clog 2 ts.length) *
      ((ts.map fun t => |t.2.1|).sum + (ts.map fun t => t.2.2).sum + (ts.length : ℝ) * η_f32) ≤
      (Format.binary32.maxFiniteRat : ℝ) := by
    rw [hts_len, hcl16, hts_E]
    have h15_16 : (1 + u_f32) ^ 15 ≤ (1 + u_f32) ^ 16 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    have h1_16 : (1 : ℝ) ≤ (1 + u_f32) ^ 16 := one_le_pow₀ (by linarith)
    have hinner :
        (ts.map fun t => |t.2.1|).sum +
        (growth u_f32 16 * (∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx|) +
          16 * (η_f32 * geomWeight u_f32 16)) + (16 : ℕ) * η_f32 ≤
        (1 + u_f32) ^ 16 *
          ((∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx|) + 272 * η_f32) := by
      unfold growth
      have h1a : η_f32 * geomWeight u_f32 16 ≤ 16 * η_f32 * (1 + u_f32) ^ 15 := by
        have := mul_le_mul_of_nonneg_left hgw16 hη; linarith
      have h1b : 16 * η_f32 * (1 + u_f32) ^ 15 ≤ 16 * η_f32 * (1 + u_f32) ^ 16 :=
        mul_le_mul_of_nonneg_left h15_16 (mul_nonneg (by norm_num) hη)
      have h1 : 16 * (η_f32 * geomWeight u_f32 16) ≤ 256 * η_f32 * (1 + u_f32) ^ 16 := by linarith
      have h2 : ((16 : ℕ) : ℝ) * η_f32 ≤ 16 * η_f32 * (1 + u_f32) ^ 16 := by
        have := mul_le_mul_of_nonneg_left h1_16 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hη)
        push_cast; linarith
      have hdist : (1 + u_f32) ^ 16 *
          ((∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx|) + 272 * η_f32) =
          (∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx|) +
          ((1 + u_f32) ^ 16 - 1) * (∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx|) +
          256 * η_f32 * (1 + u_f32) ^ 16 + 16 * η_f32 * (1 + u_f32) ^ 16 := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner (pow_nonneg (by linarith : 0 ≤ 1 + u_f32) 4)
    have hpow20 : (1 + u_f32) ^ 4 * ((1 + u_f32) ^ 16 *
        ((∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx|) + 272 * η_f32)) =
        (1 + u_f32) ^ 20 *
        ((∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx|) + 272 * η_f32) := by ring
    rw [hpow20] at hmul
    exact le_trans hmul hbd
  obtain ⟨hf, he⟩ := leftSplitFold_add32v_real_error_general ts
    (fun t ht => by rcases List.mem_map.mp ht with ⟨l, hl, rfl⟩; exact (hLaneOk l hl).1)
    (fun t ht => by rcases List.mem_map.mp ht with ⟨l, hl, rfl⟩; exact (hLaneOk l hl).2)
    hts_bd
  rw [hts_fst] at hf
  rw [hts_fst, hts_S, hts_len, hcl16, hts_E] at he
  refine ⟨hf, ?_⟩
  have hcomp := growth_compose u_f32 4 16
  have hM_mul := mul_le_mul_of_nonneg_left hts_M_le (growth_nonneg hu 4)
  have hpow3 : (1 + u_f32) ^ 3 ≤ (1 + u_f32) ^ 19 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have hη_bound :
      (1 + u_f32) ^ 4 * (16 * (η_f32 * geomWeight u_f32 16)) +
      η_f32 * ((16 - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (4 - 1) ≤
      271 * η_f32 * (1 + u_f32) ^ 19 := by
    have h1 : (1 + u_f32) ^ 4 * (16 * (η_f32 * geomWeight u_f32 16)) ≤
        256 * η_f32 * (1 + u_f32) ^ 19 := by
      have ha := mul_le_mul_of_nonneg_left hgw16 hη
      have hb := mul_le_mul_of_nonneg_left ha
        (mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1 + u_f32) 4) (by norm_num : (0 : ℝ) ≤ 16))
      have heq1 : (1 + u_f32) ^ 4 * 16 * (η_f32 * geomWeight u_f32 16) =
          (1 + u_f32) ^ 4 * (16 * (η_f32 * geomWeight u_f32 16)) := by ring
      have heq2 : (1 + u_f32) ^ 4 * 16 * (η_f32 * (16 * (1 + u_f32) ^ 15)) =
          256 * η_f32 * (1 + u_f32) ^ 19 := by ring
      rw [heq1, heq2] at hb; exact hb
    have h2 : η_f32 * ((16 - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (4 - 1) ≤
        15 * η_f32 * (1 + u_f32) ^ 19 := by
      have ha := mul_le_mul_of_nonneg_left hpow3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15) hη)
      have heq : η_f32 * ((16 - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (4 - 1) =
          15 * η_f32 * (1 + u_f32) ^ 3 := by
        show η_f32 * ((15 : ℕ) : ℝ) * (1 + u_f32) ^ 3 = 15 * η_f32 * (1 + u_f32) ^ 3
        push_cast; ring
      rw [heq]; exact ha
    linarith
  have hrel_eq :
      (1 + u_f32) ^ 4 * (growth u_f32 16 * (∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx|)) +
      growth u_f32 4 * (∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx|) =
      growth u_f32 20 * (∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx|) := by
    have : (1 + u_f32) ^ 4 * growth u_f32 16 + growth u_f32 4 = growth u_f32 20 := hcomp
    calc (1 + u_f32) ^ 4 * (growth u_f32 16 * (∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx|)) +
          growth u_f32 4 * (∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx|)
        = ((1 + u_f32) ^ 4 * growth u_f32 16 + growth u_f32 4) *
            (∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx|) := by ring
      _ = growth u_f32 20 * (∑ idx ∈ Finset.range 256, |chunkExactTerm xChunk wChunk idx|) := by
          rw [this]
  unfold IxNN.chunkDotF32
  linarith

/-- Exact real dot product `∑ k ∈ range K, xRow[k] * wCol[k]` (zero-padded beyond array bounds). -/
def exactDotF32 (xRow wCol : Array UInt32) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, chunkExactTerm xRow wCol k

/-- Exact real dot mass `∑ k ∈ range K, |xRow[k] * wCol[k]|`. -/
def exactDotMassF32 (xRow wCol : Array UInt32) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, |chunkExactTerm xRow wCol k|

theorem exactDotF32_eq_sum_getElem (xRow wCol : Array UInt32) (K : ℕ)
    (hxK : xRow.size = K) (hwK : wCol.size = K) :
    exactDotF32 xRow wCol K =
      ∑ k ∈ Finset.range K,
        f32ToReal (xRow[k]?.getD IxNN.f32PosZero) * f32ToReal (wCol[k]?.getD IxNN.f32PosZero) := by
  unfold exactDotF32 chunkExactTerm
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < K := Finset.mem_range.mp hk
  have h1 : k < xRow.size := by omega
  have h2 : k < wCol.size := by omega
  simp [h1, h2]

theorem exactDotMassF32_eq_sum_getElem (xRow wCol : Array UInt32) (K : ℕ)
    (hxK : xRow.size = K) (hwK : wCol.size = K) :
    exactDotMassF32 xRow wCol K =
      ∑ k ∈ Finset.range K,
        |f32ToReal (xRow[k]?.getD IxNN.f32PosZero) * f32ToReal (wCol[k]?.getD IxNN.f32PosZero)| := by
  unfold exactDotMassF32 chunkExactTerm
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < K := Finset.mem_range.mp hk
  have h1 : k < xRow.size := by omega
  have h2 : k < wCol.size := by omega
  simp [h1, h2]

theorem exactDotMassF32_nonneg (xRow wCol : Array UInt32) (K : ℕ) :
    0 ≤ exactDotMassF32 xRow wCol K :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Logarithmic depth parameter of `IxNN.dotF32` on inner dimension `K`:
`20 + ⌈log₂(numChunks K)⌉`. -/
def dotF32Depth (K : ℕ) : ℕ :=
  20 + Nat.clog 2 (IxNN.numChunks K)

/-- **Production `IxNN.dotF32` Logarithmic Real Error Bound (`dotF32_real_error`):**
Directly proves that `IxNN.dotF32 xRow wCol K` (fixed `K_TILE = 16`, `CHUNK_SIZE = 256`
16-lane FMA + canonical `leftSplit` tree) is finite and achieves **logarithmic**
`growth u_f32 (20 + ⌈log₂(numChunks K)⌉)` error against exact `ℝ` inner product! -/
theorem dotF32_real_error (xRow wCol : Array UInt32) (K : ℕ)
    (hxSz : xRow.size ≤ K) (_hwSz : wCol.size ≤ K)
    (hx : ∀ (i : ℕ) (hi : i < xRow.size), (fromBits32 (xRow[i]'hi)).isFinite = true)
    (hw : ∀ (i : ℕ) (hi : i < wCol.size), (fromBits32 (wCol[i]'hi)).isFinite = true)
    (hbd : (1 + u_f32) ^ (dotF32Depth K) *
      (exactDotMassF32 xRow wCol K + 272 * (IxNN.numChunks K : ℝ) * η_f32) ≤
        (Format.binary32.maxFiniteRat : ℝ)) :
    (fromBits32 (IxNN.dotF32 xRow wCol K)).isFinite = true ∧
    |f32ToReal (IxNN.dotF32 xRow wCol K) - exactDotF32 xRow wCol K| ≤
      growth u_f32 (dotF32Depth K) * exactDotMassF32 xRow wCol K +
        272 * (IxNN.numChunks K : ℝ) * η_f32 * (1 + u_f32) ^ (dotF32Depth K) := by
  have hu : 0 ≤ u_f32 := u_f32_pos.le
  have hη : 0 ≤ η_f32 := η_f32_pos.le
  let C := IxNN.numChunks K
  let hC := Nat.clog 2 C
  have hK_le : K ≤ C * 256 := by
    unfold C IxNN.numChunks IxNN.CHUNK_SIZE; omega
  have hextract_term : ∀ (c idx : ℕ), idx < 256 →
      chunkExactTerm (xRow.extract (c * 256) (c * 256 + 256))
                     (wCol.extract (c * 256) (c * 256 + 256)) idx =
      chunkExactTerm xRow wCol (c * 256 + idx) := by
    intro c idx hidx
    unfold chunkExactTerm
    have hsx : idx < (xRow.extract (c * 256) (c * 256 + 256)).size ↔ c * 256 + idx < xRow.size := by
      rw [Array.size_extract]; omega
    have hsw : idx < (wCol.extract (c * 256) (c * 256 + 256)).size ↔ c * 256 + idx < wCol.size := by
      rw [Array.size_extract]; omega
    by_cases h : c * 256 + idx < xRow.size ∧ c * 256 + idx < wCol.size
    · have h' : idx < (xRow.extract (c * 256) (c * 256 + 256)).size ∧
                idx < (wCol.extract (c * 256) (c * 256 + 256)).size := ⟨hsx.mpr h.1, hsw.mpr h.2⟩
      simp only [h, h', Array.getElem_extract]
    · have h' : ¬(idx < (xRow.extract (c * 256) (c * 256 + 256)).size ∧
                  idx < (wCol.extract (c * 256) (c * 256 + 256)).size) :=
        fun ⟨h1, h2⟩ => h ⟨hsx.mp h1, hsw.mp h2⟩
      simp only [h, h', ↓reduceDIte]
  let chSum : ℕ → ℝ := fun c =>
    ∑ idx ∈ Finset.range 256, chunkExactTerm xRow wCol (c * 256 + idx)
  let chMass : ℕ → ℝ := fun c =>
    ∑ idx ∈ Finset.range 256, |chunkExactTerm xRow wCol (c * 256 + idx)|
  let chErr : ℕ → ℝ := fun c =>
    growth u_f32 20 * chMass c + 271 * η_f32 * (1 + u_f32) ^ 19
  have hZeroBeyond : ∀ k, K ≤ k → chunkExactTerm xRow wCol k = 0 := by
    intro k hk; unfold chunkExactTerm
    have : ¬(k < xRow.size ∧ k < wCol.size) := by omega
    simp [this]
  have hSum_chunks : ∑ c ∈ Finset.range C, chSum c = exactDotF32 xRow wCol K := by
    unfold chSum exactDotF32
    rw [sum_range_mul_block C 256 (chunkExactTerm xRow wCol)]
    symm
    apply Finset.sum_subset (Finset.range_mono hK_le)
    intro k _ hnot
    exact hZeroBeyond k (by simpa [Finset.mem_range] using hnot)
  have hMass_chunks : ∑ c ∈ Finset.range C, chMass c = exactDotMassF32 xRow wCol K := by
    unfold chMass exactDotMassF32
    rw [sum_range_mul_block C 256 (fun idx => |chunkExactTerm xRow wCol idx|)]
    symm
    apply Finset.sum_subset (Finset.range_mono hK_le)
    intro k _ hnot
    simp [hZeroBeyond k (by simpa [Finset.mem_range] using hnot)]
  have hChOk : ∀ c ∈ List.range C,
      (fromBits32 (IxNN.chunkPartialF32 xRow wCol c)).isFinite = true ∧
      |f32ToReal (IxNN.chunkPartialF32 xRow wCol c) - chSum c| ≤ chErr c := by
    intro c hc
    have hlt : c < C := List.mem_range.mp hc
    unfold IxNN.chunkPartialF32 IxNN.CHUNK_SIZE
    have hS_eq : ∑ idx ∈ Finset.range 256,
        chunkExactTerm (xRow.extract (c * 256) (c * 256 + 256))
                       (wCol.extract (c * 256) (c * 256 + 256)) idx = chSum c :=
      Finset.sum_congr rfl fun idx hi => hextract_term c idx (Finset.mem_range.mp hi)
    have hM_eq : ∑ idx ∈ Finset.range 256,
        |chunkExactTerm (xRow.extract (c * 256) (c * 256 + 256))
                        (wCol.extract (c * 256) (c * 256 + 256)) idx| = chMass c :=
      Finset.sum_congr rfl fun idx hi => by rw [hextract_term c idx (Finset.mem_range.mp hi)]
    rw [← hS_eq]
    have hres := chunkDotF32_real_error
      (xRow.extract (c * 256) (c * 256 + 256))
      (wCol.extract (c * 256) (c * 256 + 256))
      (fun i hi => by
        have hidx : c * 256 + i < xRow.size := by rw [Array.size_extract] at hi; omega
        simpa [Array.getElem_extract] using hx _ hidx)
      (fun i hi => by
        have hidx : c * 256 + i < wCol.size := by rw [Array.size_extract] at hi; omega
        simpa [Array.getElem_extract] using hw _ hidx)
      (by
        rw [hM_eq]
        have hcm_le : chMass c ≤ exactDotMassF32 xRow wCol K := by
          rw [← hMass_chunks]
          exact Finset.single_le_sum (f := chMass)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hlt)
        have hC_ge1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (show 1 ≤ C by omega)
        have hpow := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + u_f32)
          (show 20 ≤ dotF32Depth K by unfold dotF32Depth; omega)
        have hnn : 0 ≤ chMass c + 272 * η_f32 :=
          add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
        have hη_le : 272 * η_f32 ≤ 272 * (C : ℝ) * η_f32 := by
          have := mul_le_mul_of_nonneg_left hC_ge1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 272) hη)
          linarith
        exact le_trans (mul_le_mul hpow (by linarith) hnn (pow_nonneg (by linarith) _)) hbd)
    simpa [chErr, hM_eq] using hres
  let ts : List (UInt32 × ℝ × ℝ) := (List.range C).map fun c =>
    (IxNN.chunkPartialF32 xRow wCol c, chSum c, chErr c)
  have hts_fst : ts.map Prod.fst = IxNN.dotChunkPartialsF32 xRow wCol K := by
    simp [ts, C, IxNN.dotChunkPartialsF32, List.map_map, Function.comp_def]
  have hts_len : ts.length = C := by simp [ts]
  have hts_S : (ts.map fun t => t.2.1).sum = exactDotF32 xRow wCol K := by
    simp only [ts, List.map_map, Function.comp_def]
    exact (list_range_map_sum C chSum).trans hSum_chunks
  have hts_M_le : (ts.map fun t => |t.2.1|).sum ≤ exactDotMassF32 xRow wCol K := by
    simp only [ts, List.map_map, Function.comp_def]
    rw [list_range_map_sum C (fun c => |chSum c|), ← hMass_chunks]
    exact Finset.sum_le_sum fun c _ => Finset.abs_sum_le_sum_abs _ _
  have hts_E : (ts.map fun t => t.2.2).sum =
      growth u_f32 20 * exactDotMassF32 xRow wCol K +
      (C : ℝ) * (271 * η_f32 * (1 + u_f32) ^ 19) := by
    simp only [ts, List.map_map, Function.comp_def]
    rw [list_range_map_sum C chErr]
    simp only [chErr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.mul_sum, hMass_chunks]
  have hts_bd : (1 + u_f32) ^ (Nat.clog 2 ts.length) *
      ((ts.map fun t => |t.2.1|).sum + (ts.map fun t => t.2.2).sum + (ts.length : ℝ) * η_f32) ≤
      (Format.binary32.maxFiniteRat : ℝ) := by
    rw [hts_len, hts_E]
    have h19_20 : (1 + u_f32) ^ 19 ≤ (1 + u_f32) ^ 20 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    have h1_20 : (1 : ℝ) ≤ (1 + u_f32) ^ 20 := one_le_pow₀ (by linarith)
    have hinner :
        (ts.map fun t => |t.2.1|).sum +
        (growth u_f32 20 * exactDotMassF32 xRow wCol K +
          (C : ℝ) * (271 * η_f32 * (1 + u_f32) ^ 19)) + (C : ℝ) * η_f32 ≤
        (1 + u_f32) ^ 20 * (exactDotMassF32 xRow wCol K + 272 * (C : ℝ) * η_f32) := by
      unfold growth
      have hC_nn : (0 : ℝ) ≤ (C : ℝ) * η_f32 := mul_nonneg (Nat.cast_nonneg C) hη
      have h1 := mul_le_mul_of_nonneg_left h19_20 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 271) hC_nn)
      have h2 := mul_le_mul_of_nonneg_left h1_20 hC_nn
      have hdist : (1 + u_f32) ^ 20 * (exactDotMassF32 xRow wCol K + 272 * (C : ℝ) * η_f32) =
          exactDotMassF32 xRow wCol K +
          ((1 + u_f32) ^ 20 - 1) * exactDotMassF32 xRow wCol K +
          271 * ((C : ℝ) * η_f32) * (1 + u_f32) ^ 20 + ((C : ℝ) * η_f32) * (1 + u_f32) ^ 20 := by
        ring
      have heq1 : (C : ℝ) * (271 * η_f32 * (1 + u_f32) ^ 19) =
          271 * ((C : ℝ) * η_f32) * (1 + u_f32) ^ 19 := by ring
      rw [heq1]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner (pow_nonneg (by linarith : 0 ≤ 1 + u_f32) hC)
    have hpow_eq : (1 + u_f32) ^ hC *
        ((1 + u_f32) ^ 20 * (exactDotMassF32 xRow wCol K + 272 * (C : ℝ) * η_f32)) =
        (1 + u_f32) ^ (dotF32Depth K) * (exactDotMassF32 xRow wCol K + 272 * (C : ℝ) * η_f32) := by
      unfold dotF32Depth C hC
      rw [pow_add]; ring
    rw [hpow_eq] at hmul
    exact le_trans hmul hbd
  obtain ⟨hf, he⟩ := leftSplitFold_add32v_real_error_general ts
    (fun t ht => by rcases List.mem_map.mp ht with ⟨c, hc, rfl⟩; exact (hChOk c hc).1)
    (fun t ht => by rcases List.mem_map.mp ht with ⟨c, hc, rfl⟩; exact (hChOk c hc).2)
    hts_bd
  rw [hts_fst] at hf
  rw [hts_fst, hts_S, hts_len, hts_E] at he
  unfold IxNN.dotF32
  refine ⟨hf, ?_⟩
  have hcomp : (1 + u_f32) ^ hC * growth u_f32 20 + growth u_f32 hC = growth u_f32 (dotF32Depth K) := by
    have := growth_compose u_f32 hC 20
    unfold dotF32Depth C hC at *
    rwa [Nat.add_comm] at this
  have hM_mul := mul_le_mul_of_nonneg_left hts_M_le (growth_nonneg hu hC)
  have hrel_eq :
      (1 + u_f32) ^ hC * (growth u_f32 20 * exactDotMassF32 xRow wCol K) +
      growth u_f32 hC * exactDotMassF32 xRow wCol K =
      growth u_f32 (dotF32Depth K) * exactDotMassF32 xRow wCol K := by
    calc (1 + u_f32) ^ hC * (growth u_f32 20 * exactDotMassF32 xRow wCol K) +
          growth u_f32 hC * exactDotMassF32 xRow wCol K
        = ((1 + u_f32) ^ hC * growth u_f32 20 + growth u_f32 hC) * exactDotMassF32 xRow wCol K := by ring
      _ = growth u_f32 (dotF32Depth K) * exactDotMassF32 xRow wCol K := by rw [hcomp]
  have hpow19 : (1 + u_f32) ^ hC * (1 + u_f32) ^ 19 ≤ (1 + u_f32) ^ (dotF32Depth K) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by dsimp only [dotF32Depth, hC, C]; omega)
  have hpow_m1 : (1 + u_f32) ^ (hC - 1) ≤ (1 + u_f32) ^ (dotF32Depth K) :=
    pow_le_pow_right₀ (by linarith) (by dsimp only [dotF32Depth, hC, C]; omega)
  have hCm1 : ((C - 1 : ℕ) : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr (Nat.sub_le C 1)
  have hCη_nn : 0 ≤ (C : ℝ) * η_f32 := mul_nonneg (Nat.cast_nonneg C) hη
  have hη_tot :
      (1 + u_f32) ^ hC * ((C : ℝ) * (271 * η_f32 * (1 + u_f32) ^ 19)) +
      η_f32 * ((C - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (hC - 1) ≤
      272 * (C : ℝ) * η_f32 * (1 + u_f32) ^ (dotF32Depth K) := by
    have h1 : (1 + u_f32) ^ hC * ((C : ℝ) * (271 * η_f32 * (1 + u_f32) ^ 19)) ≤
        271 * (C : ℝ) * η_f32 * (1 + u_f32) ^ (dotF32Depth K) := by
      have ha : (1 + u_f32) ^ hC * ((C : ℝ) * (271 * η_f32 * (1 + u_f32) ^ 19)) =
          (271 * ((C : ℝ) * η_f32)) * ((1 + u_f32) ^ hC * (1 + u_f32) ^ 19) := by ring
      rw [ha]
      have hb := mul_le_mul_of_nonneg_left hpow19 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 271) hCη_nn)
      linarith
    have h2 : η_f32 * ((C - 1 : ℕ) : ℝ) * (1 + u_f32) ^ (hC - 1) ≤
        (C : ℝ) * η_f32 * (1 + u_f32) ^ (dotF32Depth K) := by
      have ha := mul_le_mul_of_nonneg_left hCm1 hη
      have hb := mul_le_mul ha hpow_m1 (pow_nonneg (by linarith : 0 ≤ 1 + u_f32) (hC - 1))
        (mul_nonneg hη (Nat.cast_nonneg C))
      linarith
    linarith
  linarith

/-- Higham / Rump `γ_{20 + ⌈log₂(numChunks K)⌉}` form of `IxNN.dotF32` error bound. -/
theorem dotF32_real_error_gamma (xRow wCol : Array UInt32) (K : ℕ)
    (hxSz : xRow.size ≤ K) (hwSz : wCol.size ≤ K)
    (hx : ∀ (i : ℕ) (hi : i < xRow.size), (fromBits32 (xRow[i]'hi)).isFinite = true)
    (hw : ∀ (i : ℕ) (hi : i < wCol.size), (fromBits32 (wCol[i]'hi)).isFinite = true)
    (hbd : (1 + u_f32) ^ (dotF32Depth K) *
      (exactDotMassF32 xRow wCol K + 272 * (IxNN.numChunks K : ℝ) * η_f32) ≤
        (Format.binary32.maxFiniteRat : ℝ))
    (hDepth : (dotF32Depth K : ℝ) * u_f32 < 1) :
    (fromBits32 (IxNN.dotF32 xRow wCol K)).isFinite = true ∧
    |f32ToReal (IxNN.dotF32 xRow wCol K) - exactDotF32 xRow wCol K| ≤
      gamma u_f32 (dotF32Depth K) * exactDotMassF32 xRow wCol K +
        272 * (IxNN.numChunks K : ℝ) * η_f32 * (1 + u_f32) ^ (dotF32Depth K) := by
  obtain ⟨hf, he⟩ := dotF32_real_error xRow wCol K hxSz hwSz hx hw hbd
  refine ⟨hf, he.trans (add_le_add (mul_le_mul_of_nonneg_right
    (growth_le_gamma u_f32_pos.le _ hDepth) (exactDotMassF32_nonneg xRow wCol K)) le_rfl)⟩

/-- Identical logarithmic error bound for aligned power-of-2 Split-K `IxNN.dotF32SplitK`! -/
theorem dotF32SplitK_real_error_gamma (splitLog2 : ℕ) (xRow wCol : Array UInt32) (K : ℕ)
    (hxSz : xRow.size ≤ K) (hwSz : wCol.size ≤ K)
    (hx : ∀ (i : ℕ) (hi : i < xRow.size), (fromBits32 (xRow[i]'hi)).isFinite = true)
    (hw : ∀ (i : ℕ) (hi : i < wCol.size), (fromBits32 (wCol[i]'hi)).isFinite = true)
    (hbd : (1 + u_f32) ^ (dotF32Depth K) *
      (exactDotMassF32 xRow wCol K + 272 * (IxNN.numChunks K : ℝ) * η_f32) ≤
        (Format.binary32.maxFiniteRat : ℝ))
    (hDepth : (dotF32Depth K : ℝ) * u_f32 < 1) :
    (fromBits32 (IxNN.dotF32SplitK splitLog2 xRow wCol K)).isFinite = true ∧
    |f32ToReal (IxNN.dotF32SplitK splitLog2 xRow wCol K) - exactDotF32 xRow wCol K| ≤
      gamma u_f32 (dotF32Depth K) * exactDotMassF32 xRow wCol K +
        272 * (IxNN.numChunks K : ℝ) * η_f32 * (1 + u_f32) ^ (dotF32Depth K) := by
  have heq : IxNN.dotF32SplitK splitLog2 xRow wCol K = IxNN.dotF32 xRow wCol K :=
    IxNN.leftSplit_powerOfTwo_splitK_eq_seq add32v IxNN.f32NegZero splitLog2 _
  rw [heq]
  exact dotF32_real_error_gamma xRow wCol K hxSz hwSz hx hw hbd hDepth

/-- Identical logarithmic error bound for `IxNN.dotBF16ToF32` (zero BF16 → F32 dequant error!). -/
theorem dotBF16ToF32_real_error_gamma (xRow wCol : Array UInt16) (K : ℕ)
    (hxSz : xRow.size = K) (hwSz : wCol.size = K)
    (hx : ∀ (i : ℕ) (hi : i < xRow.size),
      (decode (f := Format.bfloat16) (xRow[i]'hi).toBitVec).isFinite = true)
    (hw : ∀ (i : ℕ) (hi : i < wCol.size),
      (decode (f := Format.bfloat16) (wCol[i]'hi).toBitVec).isFinite = true)
    (hbd : (1 + u_f32) ^ (dotF32Depth K) *
      ((∑ k ∈ Finset.range K,
          |bf16ToReal (xRow[k]?.getD 0) * bf16ToReal (wCol[k]?.getD 0)|) +
        272 * (IxNN.numChunks K : ℝ) * η_f32) ≤
        (Format.binary32.maxFiniteRat : ℝ))
    (hDepth : (dotF32Depth K : ℝ) * u_f32 < 1) :
    (fromBits32 (IxNN.dotBF16ToF32 xRow wCol K)).isFinite = true ∧
    |f32ToReal (IxNN.dotBF16ToF32 xRow wCol K) -
        ∑ k ∈ Finset.range K, bf16ToReal (xRow[k]?.getD 0) * bf16ToReal (wCol[k]?.getD 0)| ≤
      gamma u_f32 (dotF32Depth K) *
        (∑ k ∈ Finset.range K, |bf16ToReal (xRow[k]?.getD 0) * bf16ToReal (wCol[k]?.getD 0)|) +
      272 * (IxNN.numChunks K : ℝ) * η_f32 * (1 + u_f32) ^ (dotF32Depth K) := by
  let xF := xRow.map IxNN.bf16ToF32
  let wF := wCol.map IxNN.bf16ToF32
  have hxF_sz : xF.size = K := by simp [xF, hxSz]
  have hwF_sz : wF.size = K := by simp [wF, hwSz]
  have hterm_eq : ∀ k < K,
      chunkExactTerm xF wF k = bf16ToReal (xRow[k]?.getD 0) * bf16ToReal (wCol[k]?.getD 0) := by
    intro k hk
    have hkx : k < xRow.size := by omega
    have hkw : k < wCol.size := by omega
    have hkxF : k < xF.size := by omega
    have hkwF : k < wF.size := by omega
    unfold chunkExactTerm
    simp only [hkxF, hkwF, and_self, ↓reduceDIte, xF, wF, Array.getElem_map,
      Array.getElem?_eq_getElem hkx, Array.getElem?_eq_getElem hkw, Option.getD_some]
    rw [f32ToReal_bf16ToF32 _ (hx k hkx), f32ToReal_bf16ToF32 _ (hw k hkw)]
  have hS_eq : exactDotF32 xF wF K =
      ∑ k ∈ Finset.range K, bf16ToReal (xRow[k]?.getD 0) * bf16ToReal (wCol[k]?.getD 0) :=
    Finset.sum_congr rfl fun k hk => hterm_eq k (Finset.mem_range.mp hk)
  have hM_eq : exactDotMassF32 xF wF K =
      ∑ k ∈ Finset.range K, |bf16ToReal (xRow[k]?.getD 0) * bf16ToReal (wCol[k]?.getD 0)| :=
    Finset.sum_congr rfl fun k hk => by rw [hterm_eq k (Finset.mem_range.mp hk)]
  have hres := dotF32_real_error_gamma xF wF K (by omega) (by omega)
    (fun i hi => by
      have hi' : i < xRow.size := by simpa [xF] using hi
      simpa [xF] using (IxNN.dequantBF16_finite_of_finite (xRow[i]'hi') (hx i hi')).1)
    (fun i hi => by
      have hi' : i < wCol.size := by simpa [wF] using hi
      simpa [wF] using (IxNN.dequantBF16_finite_of_finite (wCol[i]'hi') (hw i hi')).1)
    (by rwa [hM_eq])
    hDepth
  unfold IxNN.dotBF16ToF32
  simpa [xF, wF, hS_eq, hM_eq] using hres

/-! ## Exact `0`-Error in `ℝ` for `IxNN.MatMul`'s Integer Superaccumulators -/

private theorem list_foldl_add_int_cast (xs : List Int) (init : Int) :
    ((xs.foldl (· + ·) init : Int) : ℝ) = (init : ℝ) + (xs.map fun z : Int => (z : ℝ)).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Int.cast_add]
    ring

private theorem list_foldl_add_rat_cast (xs : List Rat) (init : Rat) :
    ((xs.foldl (· + ·) init : Rat) : ℝ) = (init : ℝ) + (xs.map fun q : Rat => (q : ℝ)).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Rat.cast_add]
    ring

/-- **Exact `0`-Error in `ℝ` for `INT8 → Int32` Quire Dot Product (`dotI8Quire_real_exact`):**
For every `K ≤ 131,071 = 2^17 - 1`, `IxNN.dotI8Quire xRow wCol K` equals the exact
mathematical `ℝ` inner product with **ZERO** rounding error! -/
theorem dotI8Quire_real_exact (xRow wCol : Array UInt8) (K : ℕ) (hK : K ≤ 131071) :
    quireI32ToReal (IxNN.dotI8Quire xRow wCol K) =
      ∑ k ∈ Finset.range K,
        ((IxNN.i8ToInt (xRow[k]?.getD 0) : ℝ) * (IxNN.i8ToInt (wCol[k]?.getD 0) : ℝ)) := by
  rw [quireI32ToReal_eq_int, IxNN.dotI8Quire_exact_int xRow wCol K hK,
    list_foldl_add_int_cast, Int.cast_zero, zero_add, List.map_map]
  simpa [Function.comp_def, Int.cast_mul] using
    list_range_map_sum K fun k =>
      ((IxNN.i8ToInt (xRow[k]?.getD 0) : ℝ) * (IxNN.i8ToInt (wCol[k]?.getD 0) : ℝ))

/-- Explicit zero-error distance corollary for `INT8 → Int32` quire dot product. -/
theorem dotI8Quire_real_zero_error (xRow wCol : Array UInt8) (K : ℕ) (hK : K ≤ 131071) :
    |quireI32ToReal (IxNN.dotI8Quire xRow wCol K) -
      ∑ k ∈ Finset.range K,
        ((IxNN.i8ToInt (xRow[k]?.getD 0) : ℝ) * (IxNN.i8ToInt (wCol[k]?.getD 0) : ℝ))| = 0 := by
  rw [dotI8Quire_real_exact xRow wCol K hK, sub_self, abs_zero]

/-- Arbitrary Split-K partition `INT8 → Int32` quire achieves exact `0` error in `ℝ`! -/
theorem dotI8QuirePartition_real_exact (parts : List (List ℕ)) (xRow wCol : Array UInt8)
    (K : ℕ) (hK : K ≤ 131071) (hPart : parts.flatten.Perm (List.range K)) :
    quireI32ToReal (IxNN.dotI8QuirePartition parts xRow wCol) =
      ∑ k ∈ Finset.range K,
        ((IxNN.i8ToInt (xRow[k]?.getD 0) : ℝ) * (IxNN.i8ToInt (wCol[k]?.getD 0) : ℝ)) := by
  have heq : IxNN.dotI8QuirePartition parts xRow wCol = IxNN.dotI8Quire xRow wCol K := by
    let W : TensorI8 := Tensor.ofFn2D 1 K fun _ k => wCol[k]?.getD 0
    have hinv := congrArg (fun a => a[0]?)
      (IxNN.matmulI8Quire_splitK_arbitrary_invariant parts xRow W 1 K hPart)
    have hrow : W.row K 0 = Array.ofFn (n := K) fun k => wCol[k.val]?.getD 0 :=
      Tensor.batchRow_ofFn2D 1 K (fun _ k => wCol[k]?.getD 0) (by decide)
    have hterm : ∀ k ∈ List.range K, IxNN.i8Term xRow (W.row K 0) k = IxNN.i8Term xRow wCol k := by
      intro k hk
      have hlt : k < K := List.mem_range.mp hk
      unfold IxNN.i8Term
      rw [hrow]
      simp [hlt]
    have hperm_mem : ∀ p ∈ parts, ∀ k ∈ p, k ∈ List.range K := fun p hp k hk =>
      hPart.mem_iff.mp (List.mem_flatten.mpr ⟨p, hp, hk⟩)
    have hpart_eq : IxNN.dotI8QuirePartition parts xRow (W.row K 0) =
        IxNN.dotI8QuirePartition parts xRow wCol := by
      unfold IxNN.dotI8QuirePartition
      congr 1
      apply List.map_congr_left
      intro p hp
      congr 1
      apply List.map_congr_left
      intro k hk
      exact hterm k (hperm_mem p hp k hk)
    have hdot_eq : IxNN.dotI8Quire xRow (W.row K 0) K = IxNN.dotI8Quire xRow wCol K := by
      unfold IxNN.dotI8Quire
      congr 1
      apply List.map_congr_left
      exact hterm
    simp only [IxNN.matmulI8QuireSplitK, IxNN.matmulI8QuireRow, Array.getElem?_ofFn,
      Nat.zero_lt_one, ↓reduceDIte, Option.some.injEq] at hinv
    rw [← hpart_eq, hinv, hdot_eq]
  rw [heq]
  exact dotI8Quire_real_exact xRow wCol K hK

/-- **Exact `0`-Error in `ℝ` for `FP8 E4M3FN → Int64` Quire Dot Product (`dotFP8Quire_real_exact`):**
For every `K ≤ 2^27` (`134,217,728`) with finite `FP8 E4M3FN` operands, `IxNN.dotFP8Quire?`
returns `some q` whose real value equals the exact mathematical `ℝ` inner product with
**ZERO** rounding error! -/
theorem dotFP8Quire_real_exact (xRow wCol : Array UInt8) (K : ℕ) (hK : K ≤ 2 ^ 27)
    (hx : ∀ k < K, ∃ ka, IxNN.fp8ToScaledInt? (xRow[k]?.getD 0) = some ka)
    (hw : ∀ k < K, ∃ kb, IxNN.fp8ToScaledInt? (wCol[k]?.getD 0) = some kb) :
    ∃ q : QuireI64,
      IxNN.dotFP8Quire? xRow wCol K = some q ∧
      quireI64ToReal q =
        ∑ k ∈ Finset.range K,
          (fp8E4M3ToReal (xRow[k]?.getD 0).toBitVec * fp8E4M3ToReal (wCol[k]?.getD 0).toBitVec) := by
  obtain ⟨q, hq, hrat⟩ := IxNN.dotFP8Quire?_exact_rat xRow wCol K hK hx hw
  refine ⟨q, hq, ?_⟩
  unfold quireI64ToReal
  rw [hrat, list_foldl_add_rat_cast, Rat.cast_zero, zero_add, List.map_map]
  simpa [Function.comp_def, Rat.cast_mul, fp8E4M3ToReal] using
    list_range_map_sum K fun k =>
      (fp8E4M3ToReal (xRow[k]?.getD 0).toBitVec * fp8E4M3ToReal (wCol[k]?.getD 0).toBitVec)

/-- Explicit zero-error distance corollary for `FP8 E4M3FN → Int64` quire dot product. -/
theorem dotFP8Quire_real_zero_error (xRow wCol : Array UInt8) (K : ℕ) (hK : K ≤ 2 ^ 27)
    (hx : ∀ k < K, ∃ ka, IxNN.fp8ToScaledInt? (xRow[k]?.getD 0) = some ka)
    (hw : ∀ k < K, ∃ kb, IxNN.fp8ToScaledInt? (wCol[k]?.getD 0) = some kb) :
    ∃ q : QuireI64,
      IxNN.dotFP8Quire? xRow wCol K = some q ∧
      |quireI64ToReal q -
        ∑ k ∈ Finset.range K,
          (fp8E4M3ToReal (xRow[k]?.getD 0).toBitVec * fp8E4M3ToReal (wCol[k]?.getD 0).toBitVec)| = 0 := by
  obtain ⟨q, hq, heq⟩ := dotFP8Quire_real_exact xRow wCol K hK hx hw
  exact ⟨q, hq, by rw [heq, sub_self, abs_zero]⟩

/-- Arbitrary Split-K partition `FP8 E4M3FN → Int64` quire achieves exact `0` error in `ℝ`! -/
theorem dotFP8QuirePartition_real_exact (parts : List (List ℕ)) (xRow wCol : Array UInt8)
    (K : ℕ) (hK : K ≤ 2 ^ 27) (hPart : parts.flatten.Perm (List.range K))
    (hx : ∀ k < K, ∃ ka, IxNN.fp8ToScaledInt? (xRow[k]?.getD 0) = some ka)
    (hw : ∀ k < K, ∃ kb, IxNN.fp8ToScaledInt? (wCol[k]?.getD 0) = some kb) :
    ∃ q : QuireI64,
      IxNN.dotFP8QuirePartition? parts xRow wCol = some q ∧
      quireI64ToReal q =
        ∑ k ∈ Finset.range K,
          (fp8E4M3ToReal (xRow[k]?.getD 0).toBitVec * fp8E4M3ToReal (wCol[k]?.getD 0).toBitVec) := by
  have heq : IxNN.dotFP8QuirePartition? parts xRow wCol = IxNN.dotFP8Quire? xRow wCol K := by
    let W : TensorFP8 := Tensor.ofFn2D 1 K fun _ k => wCol[k]?.getD 0
    have hinv := congrArg (fun a => a[0]?)
      (IxNN.matmulFP8Quire_splitK_arbitrary_invariant parts xRow W 1 K hPart)
    have hrow : W.row K 0 = Array.ofFn (n := K) fun k => wCol[k.val]?.getD 0 :=
      Tensor.batchRow_ofFn2D 1 K (fun _ k => wCol[k]?.getD 0) (by decide)
    have hterm : ∀ k ∈ List.range K, IxNN.fp8Term? xRow (W.row K 0) k = IxNN.fp8Term? xRow wCol k := by
      intro k hk
      have hlt : k < K := List.mem_range.mp hk
      unfold IxNN.fp8Term?; rw [hrow]; simp [hlt]
    have hperm_mem : ∀ p ∈ parts, ∀ k ∈ p, k ∈ List.range K := fun p hp k hk =>
      hPart.mem_iff.mp (List.mem_flatten.mpr ⟨p, hp, hk⟩)
    have hpart_eq : IxNN.dotFP8QuirePartition? parts xRow (W.row K 0) =
        IxNN.dotFP8QuirePartition? parts xRow wCol := by
      unfold IxNN.dotFP8QuirePartition?
      congr 1; apply List.map_congr_left; intro p hp
      congr 1; apply List.map_congr_left; intro k hk
      exact hterm k (hperm_mem p hp k hk)
    have hdot_eq : IxNN.dotFP8Quire? xRow (W.row K 0) K = IxNN.dotFP8Quire? xRow wCol K := by
      unfold IxNN.dotFP8Quire?; congr 1; apply List.map_congr_left; exact hterm
    simp only [IxNN.matmulFP8QuireSplitK, IxNN.matmulFP8QuireRow, Array.getElem?_ofFn,
      Nat.zero_lt_one, ↓reduceDIte, Option.some.injEq] at hinv
    rw [← hpart_eq, hinv, hdot_eq]
  rw [heq]
  exact dotFP8Quire_real_exact xRow wCol K hK hx hw

/-- Single-rounding `QuireI64 → F32` projection: rounding an exact `QuireI64` once to `F32`
achieves error `≤ u_f32 * |dot| + η_f32` completely independent of inner dimension `K ≤ 2^27`! -/
theorem quireI64_roundF32_single_error (q : QuireI64)
    (hbd : |quireI64ToReal q| ≤ (Format.binary32.maxFiniteRat : ℝ)) :
    (roundBits Format.binary32 .nearestEven q.toRat).1.isFinite = true ∧
    |toReal (roundBits Format.binary32 .nearestEven q.toRat).1 - quireI64ToReal q| ≤
      u_f32 * |quireI64ToReal q| + η_f32 := by
  rw [u_f32_def, η_f32_def]
  exact roundBits_rne_finite_and_error Format.binary32_wf q.toRat hbd

end IxFPReal
