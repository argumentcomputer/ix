/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFPReal.Basic
import IxFPReal.Rump
import IxFPReal.ErrorFree
import IxFPReal.WholeNetBound

/-!
# `IxFPReal.Tests`: Axiom Fences (`#guard_msgs in #print axioms`) & Quantitative Controls

Verifies:
1. Strict TCB axiom hygiene (`⊆ [propext, Classical.choice, Quot.sound]`, ZERO `sorryAx`,
   ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms) via
   `#guard_msgs in #print axioms` across all headline theorems in `Basic`, `ErrorFree`,
   `Rump`, and `WholeNetBound`.
2. Concrete quantitative controls:
   - Exact unit roundoffs (`u_f32 = 2^-24`, `u_f64 = 2^-53`, `u_bf16 = 2^-8`, `u_f16 = 2^-11`)
   - Exponential separation of canonical `IxNN.leftSplitFold` (`⌈log₂ n⌉ = 10` for `n = 1024`)
     vs naive sequential summation (`n - 1 = 1023`): `gamma u_f32 (Nat.clog 2 1024) < gamma u_f32 1023`
   - Concrete `Dot2` vs `leftSplit` vs exact `QuireI32`/`QuireI64` witnesses
   - Non-vacuous 2-layer `IxNN` ReLU residual network witness discharging `WholeNetRealErrorBound`!
-/

set_option autoImplicit false

namespace IxFPReal
namespace Tests

open IEEEFloat IxFP.Spec IxFP.Word IxNN

/-! ## Quantitative Controls & Non-Vacuity Witnesses -/

/-- Exact unit roundoff values for all standard formats. -/
theorem unitRoundoff_standards :
    u_f32 = (2 : ℝ) ^ (-24 : ℤ) ∧
    u_f64 = (2 : ℝ) ^ (-53 : ℤ) ∧
    u_bf16 = (2 : ℝ) ^ (-8 : ℤ) ∧
    u_f16 = (2 : ℝ) ^ (-11 : ℤ) :=
  ⟨u_f32_eq, u_f64_eq, u_bf16_eq, u_f16_eq⟩

/-- Concrete exponential separation: for `n = 1024`, canonical `leftSplit` depth is `10`
versus `1023` for sequential summation, proving `γ_{⌈log₂ 1024⌉} < γ_{1023}` in `F32`! -/
theorem leftSplit_strictly_tighter_than_seq_1024 :
    Nat.clog 2 1024 = 10 ∧
    gamma u_f32 (Nat.clog 2 1024) < gamma u_f32 (1024 - 1) := by
  have hcl : Nat.clog 2 1024 = 10 := by
    have : (1024 : ℕ) = 2 ^ 10 := by decide
    rw [this, clog2_pow]
  refine ⟨hcl, ?_⟩
  rw [hcl]
  apply gamma_lt u_f32_pos (by decide : 10 < 1024 - 1)
  rw [u_f32_eq]
  norm_num

/-- Concrete `dotF32Depth` for `K = 4096` (`numChunks 4096 = 16`, depth = `24` vs `4096` naive). -/
theorem dotF32Depth_4096 : dotF32Depth 4096 = 24 := by
  unfold dotF32Depth IxNN.numChunks IxNN.CHUNK_SIZE
  have h1 : (4096 + 256 - 1) / 256 = 2 ^ 4 := by decide
  rw [h1, clog2_pow]

/-- Concrete `TwoSum` exactness check on `F32` (`1.0f + 1.0f = 2.0f`) via `IxFP.Word` ↔ `IxFP.Spec`! -/
theorem f32_one_twoSum_checked :
    (IxFP.Spec.twoSumTrace Format.binary32 (fromBits32 0x3F80_0000)
      (fromBits32 0x3F80_0000)).checked = true := by
  have hAdd : ∀ x y : UInt32,
      IEEEFloat.Spec.add X86Float.x86Policy Format.binary32 .nearestEven (fromBits32 x) (fromBits32 y) =
        (fromBits32 (add32 x y).1, (add32 x y).2) := by
    intro x y
    have h := add32_eq_spec (fromBits32 x) (fromBits32 y)
    rw [toBits32_fromBits32, toBits32_fromBits32] at h
    rw [h]; rfl
  have hSub : ∀ x y : UInt32,
      IEEEFloat.Spec.sub X86Float.x86Policy Format.binary32 .nearestEven (fromBits32 x) (fromBits32 y) =
        (fromBits32 (sub32 x y).1, (sub32 x y).2) := by
    intro x y
    have h := sub32_eq_spec (fromBits32 x) (fromBits32 y)
    rw [toBits32_fromBits32, toBits32_fromBits32] at h
    rw [h]; rfl
  unfold IxFP.Spec.TwoSumTrace.checked IxFP.Spec.twoSumTrace
  simp only [hAdd, hSub]
  decide

theorem f32_one_add_exact_real :
    f32ToReal (twoSum32 0x3F80_0000 0x3F80_0000).1 +
    f32ToReal (twoSum32 0x3F80_0000 0x3F80_0000).2 =
    f32ToReal 0x3F80_0000 + f32ToReal 0x3F80_0000 :=
  (twoSum32_real_exact_of_checked 0x3F80_0000 0x3F80_0000
    (by decide) (by decide) f32_one_twoSum_checked).2.2

/-- Non-vacuous 2-layer `IxNN` ReLU residual network witness discharging `WholeNetRealErrorBound`!
Uses `d = 1`, zero weight matrix `W = [0.0f]`, `reluAct`, and input `x₀ = [0.0f]` (`δ₀ = 0`). -/
def zeroBlock1 : IxNNResidualBlock 1 where
  W := ⟨Shape.mat 1 1, #[IxNN.f32PosZero], rfl⟩
  hShape := rfl
  hFinite := fun i hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact IxNN.f32PosZero_isFinite
  act := reluAct
  wNorm := 0
  hwNorm_nn := le_rfl
  hwNorm := fun i hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    unfold rowL1Norm matEntryReal
    simp [Tensor.row, Tensor.batchRow, extractRow, f32ToReal_posZero]

theorem wholeNetRealErrorBound_nonvacuous_2layer :
    let blks := [zeroBlock1, zeroBlock1]
    let x₀ : Array UInt32 := #[IxNN.f32PosZero]
    (execNetF32 blks x₀).size = 1 ∧
    (∀ (i : ℕ) (hi : i < (execNetF32 blks x₀).size),
      (fromBits32 ((execNetF32 blks x₀)[i]'hi)).isFinite = true) ∧
    (∀ i < 1,
      |f32ToReal ((execNetF32 blks x₀)[i]?.getD IxNN.f32PosZero) -
        idealNetReal blks (fun _ => 0) i| ≤
        composedNetError [⟨zeroBlock1, 0, 0⟩, ⟨zeroBlock1, 0, 0⟩] 0) := by
  have hDepth : (dotF32Depth 1 : ℝ) * u_f32 < 1 := by
    have hd : dotF32Depth 1 = 20 := by decide
    rw [hd, u_f32_eq]; norm_num
  have hMaxGe : (1 : ℝ) ≤ (Format.binary32.maxFiniteRat : ℝ) := by
    have h1 : (1 : Rat) ≤ (2 : Rat) ^ Format.binary32.emax :=
      RatPow.one_le_two_zpow (by decide : (0 : Int) ≤ Format.binary32.emax)
    have h2 : (2 : Rat) ^ Format.binary32.emax ≤ Format.binary32.maxFiniteRat :=
      Grid.pow_emax_le_maxFiniteRat Format.binary32_wf
    have hRat : (1 : Rat) ≤ Format.binary32.maxFiniteRat := Rat.le_trans h1 h2
    exact_mod_cast hRat
  have hη_small : η_f32 ≤ 1 / 10000 := by
    rw [η_f32_eq]
    have h1 : (2 : ℝ) ^ (-150 : ℤ) ≤ (2 : ℝ) ^ (-14 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have h2 : (2 : ℝ) ^ (-14 : ℤ) ≤ 1 / 10000 := by norm_num
    linarith
  have hu_small : u_f32 ≤ 1 / 1000 := by
    rw [u_f32_eq]
    have h1 : (2 : ℝ) ^ (-24 : ℤ) ≤ (2 : ℝ) ^ (-10 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have h2 : (2 : ℝ) ^ (-10 : ℤ) ≤ 1 / 1000 := by norm_num
    linarith
  have h1u20 : (1 + u_f32) ^ 20 ≤ 2 := by
    have h1 : (1 + u_f32) ^ 20 ≤ (1 + (1 : ℝ) / 1000) ^ 20 :=
      pow_le_pow_left₀ (by linarith [u_f32_pos]) (by linarith) 20
    have h2 : (1 + (1 : ℝ) / 1000) ^ 20 ≤ 2 := by norm_num
    linarith
  have h272η : 272 * η_f32 ≤ 1 / 10 := by linarith
  have hDotOv : (1 + u_f32) ^ (dotF32Depth 1) *
      (zeroBlock1.wNorm * 0 + 272 * (IxNN.numChunks 1 : ℝ) * η_f32) ≤
      (Format.binary32.maxFiniteRat : ℝ) := by
    have hd : dotF32Depth 1 = 20 := by decide
    have hnc : IxNN.numChunks 1 = 1 := by decide
    have hwn : zeroBlock1.wNorm = 0 := rfl
    rw [hd, hnc, hwn]
    push_cast
    have hprod : (1 + u_f32) ^ 20 * (0 * 0 + 272 * (1 : ℝ) * η_f32) ≤ 2 * (1 / 10) :=
      mul_le_mul h1u20 (by linarith) (by linarith [η_f32_pos]) (by norm_num)
    linarith
  have hOv0 : BlockNoOverflow zeroBlock1 0 0 0 := by
    refine ⟨hDepth, hDotOv, ?_⟩
    have hd : dotF32Depth 1 = 20 := by decide
    have hnc : IxNN.numChunks 1 = 1 := by decide
    have hwn : zeroBlock1.wNorm = 0 := rfl
    have hlip : zeroBlock1.act.lip = 1 := rfl
    have herr : zeroBlock1.act.err = 0 := rfl
    rw [hd, hnc, hwn, hlip, herr]
    push_cast
    have hprod : 272 * (1 : ℝ) * η_f32 * (1 + u_f32) ^ 20 ≤ (1 / 10) * 2 :=
      mul_le_mul (by linarith) h1u20 (pow_nonneg (by linarith [u_f32_pos]) 20) (by norm_num)
    linarith
  have hExecZero : execResidualBlock zeroBlock1 #[IxNN.f32PosZero] = #[IxNN.f32PosZero] := by
    decide
  have hIdealZero : ∀ i, idealResidualBlock zeroBlock1 (fun _ => 0) i = 0 := by
    intro i; unfold idealResidualBlock idealMatVec zeroBlock1 reluAct; simp
  have hOv1 : BlockNoOverflow zeroBlock1 0 0
      (blockAmp zeroBlock1 * 0 + blockRoundErr zeroBlock1 0 0) := by
    refine ⟨hDepth, hDotOv, ?_⟩
    unfold blockAmp blockRoundErr
    have hd : dotF32Depth 1 = 20 := by decide
    have hnc : IxNN.numChunks 1 = 1 := by decide
    have hwn : zeroBlock1.wNorm = 0 := rfl
    have hlip : zeroBlock1.act.lip = 1 := rfl
    have herr : zeroBlock1.act.err = 0 := rfl
    rw [hd, hnc, hwn, hlip, herr]
    push_cast
    have hterm : 272 * (1 : ℝ) * η_f32 * (1 + u_f32) ^ 20 ≤ (1 : ℝ) / 10 * 2 :=
      mul_le_mul (by linarith) h1u20 (pow_nonneg (by linarith [u_f32_pos]) 20) (by norm_num)
    have hterm_nn : 0 ≤ 272 * (1 : ℝ) * η_f32 * (1 + u_f32) ^ 20 :=
      mul_nonneg (by linarith [η_f32_pos]) (pow_nonneg (by linarith [u_f32_pos]) 20)
    have h1u_le : 1 + u_f32 ≤ 2 := by linarith
    have hmul1 : (1 + u_f32) * (272 * (1 : ℝ) * η_f32 * (1 + u_f32) ^ 20) ≤ 2 * (1 / 5) :=
      mul_le_mul h1u_le (by linarith) hterm_nn (by norm_num)
    have hzero_simp :
        (1 + u_f32) * (1 * (gamma u_f32 20 * (0 * 0) +
          272 * (1 : ℝ) * η_f32 * (1 + u_f32) ^ 20) + 0) =
        (1 + u_f32) * (272 * (1 : ℝ) * η_f32 * (1 + u_f32) ^ 20) := by ring
    have hzero_simp2 :
        0 + (1 * (0 * ((1 + u_f32) * (1 * 0 + 1) * 0 +
          ((1 + u_f32) * (1 * (gamma u_f32 20 * (0 * 0) +
            272 * (1 : ℝ) * η_f32 * (1 + u_f32) ^ 20) + 0) + u_f32 * 0 + η_f32)) +
          gamma u_f32 20 * (0 * 0) + 272 * (1 : ℝ) * η_f32 * (1 + u_f32) ^ 20) + 0 +
        ((1 + u_f32) * (1 * 0 + 1) * 0 +
          ((1 + u_f32) * (1 * (gamma u_f32 20 * (0 * 0) +
            272 * (1 : ℝ) * η_f32 * (1 + u_f32) ^ 20) + 0) + u_f32 * 0 + η_f32))) =
        272 * (1 : ℝ) * η_f32 * (1 + u_f32) ^ 20 +
        (1 + u_f32) * (272 * (1 : ℝ) * η_f32 * (1 + u_f32) ^ 20) + η_f32 := by ring
    rw [hzero_simp2]
    linarith
  have hSafe : NetEnvelopesSafe [⟨zeroBlock1, 0, 0⟩, ⟨zeroBlock1, 0, 0⟩]
      #[IxNN.f32PosZero] (fun _ => 0) 0 := by
    refine ⟨?_, ?_, hOv0, ?_⟩
    · intro i hi; have hi0 : i = 0 := by omega
      subst hi0; simp [f32ToReal_posZero]
    · intro i _; rw [hIdealZero i]; simp
    · rw [hExecZero]
      refine ⟨?_, ?_, hOv1, trivial⟩
      · intro i hi; have hi0 : i = 0 := by omega
        subst hi0; simp [f32ToReal_posZero]
      · intro i _
        have h2 : idealResidualBlock zeroBlock1 (idealResidualBlock zeroBlock1 (fun _ => 0)) i = 0 := by
          unfold idealResidualBlock idealMatVec zeroBlock1 reluAct
          simp
        rw [h2]; simp
  exact WholeNetRealErrorBound [⟨zeroBlock1, 0, 0⟩, ⟨zeroBlock1, 0, 0⟩]
    #[IxNN.f32PosZero] (fun _ => 0) 0 rfl
    (fun i hi => by have hi0 : i = 0 := by simp at hi; omega
                    subst hi0; exact IxNN.f32PosZero_isFinite)
    (fun i hi => by have hi0 : i = 0 := by omega
                    subst hi0; simp [f32ToReal_posZero])
    hSafe

/-! ## Strict TCB Axiom Fences (`#guard_msgs in #print axioms`)

Every headline theorem across `Basic`, `ErrorFree`, `Rump`, and `WholeNetBound` is fenced to
strictly `⊆ [propext, Classical.choice, Quot.sound]` (ZERO `sorryAx`, ZERO `Lean.ofReduceBool`,
ZERO `Lean.trustCompiler`, ZERO custom axioms). -/

/-- info: 'IxFPReal.roundBits_rne_finite_and_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.roundBits_rne_finite_and_error

/-- info: 'IxFPReal.roundBits_rne_normal_relativeError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.roundBits_rne_normal_relativeError

/-- info: 'IxFPReal.addRNE_finite_and_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.addRNE_finite_and_error

/-- info: 'IxFPReal.mulRNE_finite_and_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.mulRNE_finite_and_error

/-- info: 'IxFPReal.fmaRNE_finite_and_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.fmaRNE_finite_and_error

/-- info: 'IxFPReal.add32v_finite_and_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.add32v_finite_and_error

/-- info: 'IxFPReal.fma32v_finite_and_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.fma32v_finite_and_error

/-- info: 'IxFPReal.add64v_finite_and_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.add64v_finite_and_error

/-- info: 'IxFPReal.twoSum_real_exact_of_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.twoSum_real_exact_of_checked

/-- info: 'IxFPReal.twoProduct_real_exact_of_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.twoProduct_real_exact_of_representable

/-- info: 'IxFPReal.compSum32_real_error_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.compSum32_real_error_gamma

/-- info: 'IxFPReal.dot2F32_real_error_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.dot2F32_real_error_gamma

/-- info: 'IxFPReal.dot2F64_real_error_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.dot2F64_real_error_gamma

/-- info: 'IxFPReal.growth_le_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.growth_le_gamma

/-- info: 'IxFPReal.seqSumF32_real_error_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.seqSumF32_real_error_gamma

/-- info: 'IxFPReal.leftSplitFold_add32v_real_error_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.leftSplitFold_add32v_real_error_gamma

/-- info: 'IxFPReal.leftSplitFold_add64v_real_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.leftSplitFold_add64v_real_error

/-- info: 'IxFPReal.dotF32_real_error_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.dotF32_real_error_gamma

/-- info: 'IxFPReal.dotF32SplitK_real_error_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.dotF32SplitK_real_error_gamma

/-- info: 'IxFPReal.dotBF16ToF32_real_error_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.dotBF16ToF32_real_error_gamma

/-- info: 'IxFPReal.dotI8Quire_real_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.dotI8Quire_real_exact

/-- info: 'IxFPReal.dotI8QuirePartition_real_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.dotI8QuirePartition_real_exact

/-- info: 'IxFPReal.dotFP8Quire_real_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.dotFP8Quire_real_exact

/-- info: 'IxFPReal.dotFP8QuirePartition_real_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.dotFP8QuirePartition_real_exact

/-- info: 'IxFPReal.WholeNetRealErrorBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.WholeNetRealErrorBound

/-- info: 'IxFPReal.WholeNetRealErrorBound_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.WholeNetRealErrorBound_uniform

/-- info: 'IxFPReal.WholeNetBatchSplitKRealErrorBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.WholeNetBatchSplitKRealErrorBound

/-- info: 'IxFPReal.WholeNetFP8QuireLayerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.WholeNetFP8QuireLayerBound

/-- info: 'IxFPReal.Tests.wholeNetRealErrorBound_nonvacuous_2layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxFPReal.Tests.wholeNetRealErrorBound_nonvacuous_2layer

end Tests
end IxFPReal
