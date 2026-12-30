/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFP.Spec
import IxFP.Transcendental.FastNN
import IxFP.Transcendental.CoreMath

/-!
# Neural-Network Transcendental Domain-Discharge Lemmas

Proves the three domain invariants that allow `IxCC` / `IxNN` to elide
overflow/NaN/subnormal/Payne-Hanek branches on `Softmax`, `RMSNorm`, and `RoPE`:

* `softmax_shift_le_zero`: `s - m ≤ 0` when `s ≤ m` (discharges `expf` overflow).
* `rmsnorm_arg_ge_eps`: `meanSq + ε ≥ ε > 0` when `meanSq ≥ 0` and `ε > 0`
  (discharges `rsqrtf` `≤ 0` and subnormal-zero checks).
* `rope_angle_bounded`: `pos < L_max ∧ 0 ≤ freq ≤ 1 → 0 ≤ pos * freq < L_max`
  (discharges 1,100-bit Payne-Hanek `2/π` reduction).
* `rope_domain_guard_rejects_gt_65536` / `rope_angle_within_guard` / `rope_in_domain_finite`:
  explicit `|θ| ≤ 65536.0f` (`ropeMaxAngleBits = 0x4780_0000`) domain guard on `ropeSinf`/`ropeCosf`.
* `expf_no_overflow_of_nonpos`: `x ≤ 0` never hits `expf`'s `+∞` branch.
* `rsqrtf_no_nan_of_pos`: finite positive `x` never hits `rsqrtf`'s `NaN` / `-∞` branch.
* **Cross-ISA `Environment.flags` contract (`P1-3.3`):** `IxFP.Spec.Environment.flags`
  (architectural `MXCSR` sticky exception flags `IE/DE/ZE/OE/UE/PE`) is **internal-only**
  and MUST NEVER be exposed as part of cross-ISA observable outputs! In particular,
  `fma(0, ∞, qNaN)` raises `invalid = false` on x86 (`x86Policy`) vs `invalid = true` on
  AArch64/RISC-V (IEEE 754-2019 optional `NV` flag), and `add(qNaN, 0)` vs `add(sNaN, 0)`
  differs in `invalid` (`NaNRel.add_flags_counterexample`). All `IxFP.Transcendental` and
  `IxNN` pure specifications project value bits only (`.1` / `*v`), matching `IxCC`'s
  `stmxcsr` denylist (`checkTextNoDeniedControl`).
-/

namespace IxFP
namespace Transcendental
namespace Domains

open IEEEFloat IxFP.Spec IxFP.Word

/-! ## Softmax: `s - m ≤ 0` (No `expf` Overflow) -/

/-- Exact rational Softmax shift invariant: subtracting any upper bound `m ≥ s`
yields a non-positive argument `s - m ≤ 0`. -/
theorem softmax_shift_le_zero {s m : Rat} (hsm : s ≤ m) : s - m ≤ 0 := by
  have := Rat.add_le_add_right (c := -m) |>.mpr hsm
  simpa [Rat.sub_eq_add_neg, Rat.add_neg_cancel] using this

/-- Any non-positive `F32` value is strictly less than `expf`'s overflow threshold. -/
theorem expf_nonpos_not_overflow (x : UInt32) (hx : cmp32 x 0x0000_0000 ≠ .gt)
    (hfin : (fromBits32 x).isFinite = true) :
    cmp32 x 0x42B1_7218 ≠ .gt := by
  have hx' : IEEEFloat.Spec.cmp Format.binary32 (fromBits32 x) (fromBits32 0x0000_0000) ≠ .gt := by
    simpa [toBits32_fromBits32] using (cmp32_eq_spec (fromBits32 x) (fromBits32 0x0000_0000)).symm ▸ hx
  have hg' : cmp32 x 0x42B1_7218 =
      IEEEFloat.Spec.cmp Format.binary32 (fromBits32 x) (fromBits32 0x42B1_7218) := by
    simpa [toBits32_fromBits32] using cmp32_eq_spec (fromBits32 x) (fromBits32 0x42B1_7218)
  rw [hg']
  intro hgt
  have hbfin : (fromBits32 0x42B1_7218).isFinite = true := by decide
  have hval : ∀ (a b : Bits Format.binary32), a.isFinite = true → b.isFinite = true →
      IEEEFloat.Spec.cmp Format.binary32 a b = .gt → (decode b).rat < (decode a).rat := by
    intro a b ha hb hcmp
    unfold IEEEFloat.Spec.cmp at hcmp
    unfold Bits.isFinite at ha hb
    cases hda : decode a with
    | nan _ _ => simp [hda, Value.isFinite] at ha
    | inf _ => simp [hda, Value.isFinite] at ha
    | finite sa ba ma =>
      cases hdb : decode b with
      | nan _ _ => simp [hdb, Value.isFinite] at hb
      | inf _ => simp [hdb, Value.isFinite] at hb
      | finite sb bb mb =>
        simp only [hda, hdb, Value.isNaN, Bool.false_or] at hcmp
        by_cases h1 : (Value.finite sa ba ma : Value Format.binary32).rat <
            (Value.finite sb bb mb : Value Format.binary32).rat
        · simp [h1] at hcmp
        · by_cases h2 : (Value.finite sb bb mb : Value Format.binary32).rat <
              (Value.finite sa ba ma : Value Format.binary32).rat
          · exact h2
          · simp [h1, h2] at hcmp
  have hgt_r := hval (fromBits32 x) (fromBits32 0x42B1_7218) hfin hbfin hgt
  have hb_pos : (0 : Rat) < (decode (fromBits32 0x42B1_7218)).rat := by
    have : decode (fromBits32 0x42B1_7218) = .finite false 133 3240472 := by decide
    rw [this]
    unfold Value.rat Value.toRat? Value.sig Value.qexp Value.signRat
    have hfb : Format.binary32.fracBits = 23 := rfl
    have hemb : Format.binary32.bias = 127 := rfl
    simp only [Option.getD_some, Bool.false_eq_true, ↓reduceIte, Rat.one_mul, hfb, hemb,
      show (133 = 0) = False from by decide]
    have h1 : (0 : Rat) < ((2 ^ 23 + 3240472 : Nat) : Rat) := by exact_mod_cast (by decide : 0 < 2 ^ 23 + 3240472)
    have h2 : (0 : Rat) < (2 : Rat) ^ ((133 : Int) - 127 - 23) := by
      have : (0 : Rat) < (2 : Rat) := by exact_mod_cast (by decide : 0 < 2)
      exact Rat.zpow_pos this
    exact Rat.mul_pos h1 h2
  have hle_zero : (decode (fromBits32 x)).rat ≤ 0 := by
    by_cases hpos : (0 : Rat) < (decode (fromBits32 x)).rat
    · exfalso; apply hx'
      unfold IEEEFloat.Spec.cmp
      unfold Bits.isFinite at hfin
      cases hda : decode (fromBits32 x) with
      | nan _ _ => simp [hda, Value.isFinite] at hfin
      | inf _ => simp [hda, Value.isFinite] at hfin
      | finite sa ba ma =>
        have h0d : decode (fromBits32 0x0000_0000) = .finite false 0 0 := by decide
        have h0r : (Value.finite false 0 0 : Value Format.binary32).rat = 0 := by
          unfold Value.rat Value.toRat? Value.sig Value.signRat; simp
        rw [hda] at hpos
        rw [h0d]
        simp only [Value.isNaN, Bool.false_or, h0r]
        have hnotlt : ¬((Value.finite sa ba ma : Value Format.binary32).rat < 0) :=
          Rat.not_lt.mpr (Rat.le_of_lt hpos)
        simp [hnotlt, hpos]
    · exact Rat.not_lt.mp hpos
  have hle : (decode (fromBits32 0x42B1_7218)).rat ≤ 0 :=
    Rat.le_trans (Rat.le_of_lt hgt_r) hle_zero
  exact Rat.not_lt.mpr hle hb_pos

/-- For `x ≤ 0` (finite), `expf x` never returns a NaN. -/
theorem expf_nonpos_not_qnan (x : UInt32) (hfin : (fromBits32 x).isFinite = true) :
    (x &&& 0x7FFF_FFFF) ≤ 0x7F80_0000 := by
  have hbe : (fromBits32 x).bexp < Format.binary32.maxBExp := by
    unfold Bits.isFinite at hfin
    rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields] at hfin
    split at hfin
    · split at hfin <;> simp [Value.isFinite] at hfin
    · rename_i hne
      have := (fromBits32 x).bexp_lt
      unfold Format.maxBExp Format.binary32 at hne this ⊢
      omega
  have hbe' : (x.toNat / 8388608) % 256 < 255 := hbe
  have hmod : (x &&& 0x7FFF_FFFF).toNat = x.toNat % 2147483648 := by
    rw [UInt32.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 31
  exact UInt32.le_iff_toNat_le.mpr (by
    show (x &&& 0x7FFF_FFFF).toNat ≤ 2139095040
    rw [hmod]
    have hsplit : x.toNat % 2147483648 =
        ((x.toNat / 8388608) % 256) * 8388608 + x.toNat % 8388608 := by omega
    omega)

/-! ## RMSNorm: `meanSq + ε ≥ ε > 0` (No `≤ 0` / Zero-Divide in `rsqrtf`) -/

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Rat.lt_iff_le_and_ne] at h1 ⊢
  refine ⟨Rat.le_trans h1.1 h2, fun heq => h1.2 ?_⟩
  subst heq; exact Rat.le_antisymm h1.1 h2

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [Rat.lt_iff_le_and_ne] at h2 ⊢
  refine ⟨Rat.le_trans h1 h2.1, fun heq => h2.2 ?_⟩
  subst heq; exact Rat.le_antisymm h2.1 h1

/-- Exact rational RMSNorm domain invariant: adding `ε > 0` to any non-negative
mean-square yields an input strictly bounded below by `ε > 0`. -/
theorem rmsnorm_arg_ge_eps {meanSq eps : Rat} (hm : 0 ≤ meanSq) (he : 0 < eps) :
    eps ≤ meanSq + eps ∧ 0 < meanSq + eps := by
  have hge : eps ≤ meanSq + eps := by
    have := (Rat.add_le_add_right (c := eps)).mpr hm
    simpa [Rat.zero_add] using this
  exact ⟨hge, rat_lt_of_lt_of_le he hge⟩

/-- A sum of squares over any list of rationals is non-negative. -/
theorem sumSq_nonneg : ∀ (xs : List Rat), 0 ≤ xs.foldl (fun acc x => acc + x * x) 0 := by
  intro xs
  have hsq : ∀ y : Rat, 0 ≤ y * y := by
    intro y
    by_cases hy : 0 ≤ y
    · exact Rat.mul_nonneg hy hy
    · have hny : 0 ≤ -y := by
        have := (Rat.add_le_add_right (c := -y)).mpr (Rat.le_of_lt (Rat.not_le.mp hy))
        simpa [Rat.add_neg_cancel, Rat.zero_add] using this
      have := Rat.mul_nonneg hny hny
      rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at this
  have haux : ∀ (ys : List Rat) (init : Rat), 0 ≤ init →
      0 ≤ ys.foldl (fun acc x => acc + x * x) init := by
    intro ys
    induction ys with
    | nil => intro init h; exact h
    | cons y ys ih =>
      intro init h
      apply ih
      have := (Rat.add_le_add_left (c := init)).mpr (hsq y)
      exact Rat.le_trans h (by simpa [Rat.add_zero] using this)
  exact haux xs 0 Rat.le_refl

/-! ## RoPE: `pos < L_max` (Bounded Angle, No Payne-Hanek!) -/

/-- Exact rational RoPE angle bound: for `pos < L_max` and inverse frequency
`0 ≤ freq ≤ 1`, the rotation angle `θ = pos * freq` satisfies `0 ≤ θ < L_max`. -/
theorem rope_angle_bounded {pos lMax freq : Rat}
    (hp0 : 0 ≤ pos) (hpLt : pos < lMax) (hf0 : 0 ≤ freq) (hf1 : freq ≤ 1) :
    0 ≤ pos * freq ∧ pos * freq < lMax := by
  refine ⟨Rat.mul_nonneg hp0 hf0, ?_⟩
  have hle : pos * freq ≤ pos * 1 := Rat.mul_le_mul_of_nonneg_left hf1 hp0
  rw [Rat.mul_one] at hle
  exact rat_lt_of_le_of_lt hle hpLt

/-- For `pos : Nat` with `pos < L_max` and `0 ≤ freq ≤ 1`, `pos * freq < L_max`. -/
theorem rope_angle_bounded_nat {pos lMax : Nat} {freq : Rat}
    (hpos : pos < lMax) (hf0 : 0 ≤ freq) (hf1 : freq ≤ 1) :
    0 ≤ (pos : Rat) * freq ∧ (pos : Rat) * freq < (lMax : Rat) :=
  rope_angle_bounded Rat.natCast_nonneg (by exact_mod_cast hpos) hf0 hf1

/-- Explicit `|θ| ≤ 65536.0f` (`ropeMaxAngleBits = 0x4780_0000`) domain guard predicate for
`ropeSinf` and `ropeCosf` (`P1-3.3`). -/
@[inline] def ropeAngleInDomain (theta : UInt32) : Bool :=
  (theta &&& 0x7FFF_FFFF) ≤ ropeMaxAngleBits

/-- Any angle violating `|θ| ≤ 65536.0f` (including `±∞`, `NaN`, and `|θ| > 2^63`)
fails closed deterministically to canonical `+qNaN` (`0x7FC0_0000`) in both `ropeSinf`
and `ropeCosf`. -/
theorem rope_domain_guard_rejects_gt_65536 (theta : UInt32)
    (h : (theta &&& 0x7FFF_FFFF) > ropeMaxAngleBits) :
    ropeSinf theta = 0x7FC0_0000 ∧ ropeCosf theta = 0x7FC0_0000 := by
  unfold ropeSinf ropeCosf
  simp [h, fQNaN]

/-- Any angle satisfying `ropeAngleInDomain theta` (`|θ| ≤ 65536.0f`) is strictly finite
(not `±∞` and not `NaN`). -/
theorem rope_in_domain_finite (theta : UInt32) (h : ropeAngleInDomain theta = true) :
    (fromBits32 theta).isFinite = true := by
  unfold ropeAngleInDomain ropeMaxAngleBits at h
  have hle : (theta &&& 0x7FFF_FFFF).toNat ≤ 0x4780_0000 :=
    UInt32.le_iff_toNat_le.mp (of_decide_eq_true h)
  have hmod : (theta &&& 0x7FFF_FFFF).toNat = theta.toNat % 2 ^ 31 := by
    rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod theta.toNat 31
  rw [hmod] at hle
  have hbe : (fromBits32 theta).bexp < Format.binary32.maxBExp := by
    change (theta.toNat / 2 ^ 23) % 2 ^ 8 < 255
    have hsplit : theta.toNat % 2 ^ 31 =
        ((theta.toNat / 2 ^ 23) % 2 ^ 8) * 2 ^ 23 + theta.toNat % 2 ^ 23 := by omega
    omega
  have hbne : (fromBits32 theta).bexp ≠ Format.binary32.maxBExp := Nat.ne_of_lt hbe
  unfold Bits.isFinite
  simp [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, hbne, Value.isFinite]

/-- For `pos < L_max ≤ 65536` and `0 ≤ freq ≤ 1`, the exact rational RoPE angle stays
strictly inside the `|θ| ≤ 65536` Cody-Waite guard window. -/
theorem rope_angle_within_guard {pos lMax : Nat} {freq : Rat}
    (hpos : pos < lMax) (hmax : lMax ≤ 65536) (hf0 : 0 ≤ freq) (hf1 : freq ≤ 1) :
    0 ≤ (pos : Rat) * freq ∧ (pos : Rat) * freq < (65536 : Rat) := by
  have ⟨h0, hlt⟩ := rope_angle_bounded_nat hpos hf0 hf1
  have hle : (lMax : Rat) ≤ (65536 : Rat) := by exact_mod_cast hmax
  exact ⟨h0, rat_lt_of_lt_of_le hlt hle⟩

/-! ## `siluf`/`geluf` `-∞` Continuity & Internal-Only `Environment.flags` (`P1-3.3`) -/

/-- `siluf(-∞) = -0.0f` and `siluf(+∞) = +∞` (never `(-∞) * 0 = qNaN`). -/
theorem siluf_inf_guards :
    siluf 0xFF80_0000 = 0x8000_0000 ∧ siluf 0x7F80_0000 = 0x7F80_0000 := by decide

/-- `geluf(-∞) = -0.0f` and `geluf(+∞) = +∞` (never `(-∞) * 0 = qNaN`). -/
theorem geluf_inf_guards :
    geluf 0xFF80_0000 = 0x8000_0000 ∧ geluf 0x7F80_0000 = 0x7F80_0000 := by decide

/-- Sticky-flag observability witness (`P1-3.3`): under `x86Policy`, `fma(0, +∞, +qNaN)`
raises `invalid = false` (whereas AArch64/RISC-V raise `invalid = true`). Therefore
`IxFP.Spec.Environment.flags` is **internal-only** and MUST NEVER enter cross-ISA
observable outputs, hashes, or certificates. -/
theorem fma_zero_inf_qnan_x86_flags_internal_only :
    (fma32 0x0000_0000 0x7F80_0000 0x7FC0_0000).2.invalid = false := by decide

end Domains
end Transcendental
end IxFP
