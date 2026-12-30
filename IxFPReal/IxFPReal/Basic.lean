/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFP.Spec
import IxFP.Word
import IxNN.Tensor
import IxNN.Quant
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# `IxFPReal.Basic`: Direct Single-Carrier `ℝ` Embedding & IEEE-754 RNE Error Bounds

Embeds our sole `Init`-only float carrier (`IxFP.Spec`, `IxFP.Word`, `MLFormats`)
directly into Mathlib `ℝ` via `toReal v := (v.toRat : ℝ)` — with **zero**
duplicate float carriers and **zero** isomorphism shims!

## Main Definitions
* `toReal {f : Format} (b : Bits f) : ℝ` — direct cast `((decode b).rat : ℝ)`
* `toReal? {f : Format} (b : Bits f) : Option ℝ` — exact cast of `b.toRat?`
* Single-carrier projections: `f32ToReal`, `f64ToReal`, `bf16ToReal`,
  `fp8E4M3ToReal`, `quireI32ToReal`, `quireI64ToReal`, and unified `mlToReal`
* `unitRoundoff f := (2 : ℝ) ^ (-(f.p : ℤ))` (`u_f32 = 2^-24`, `u_f64 = 2^-53`,
  `u_bf16 = 2^-8`, `u_f16 = 2^-11`)
* `underflowEta f := (2 : ℝ) ^ (f.minQuantumExp - 1)` (`η_f32 = 2^-150`,
  `η_f64 = 2^-1075`, `η_bf16 = 2^-134`)
* `MixedError u η z zhat` and `RelativeError u z zhat`

## Main Theorems
* `roundBits_rne_finite_and_error` — sharp half-ULP RNE mixed error bound
  `|toReal (roundBits f .nearestEven q).1 - q| ≤ unitRoundoff f * |q| + underflowEta f`
  for every well-formed `Format` without overflow (`|q| ≤ f.maxFiniteRat`)
* `roundBits_rne_normal_relativeError` — pure relative error `|r - q| ≤ u * |q|`
  in the normal range `2^f.emin ≤ |q| ≤ f.maxFiniteRat`
* `addRNE_finite_and_error`, `subRNE_finite_and_error`, `mulRNE_finite_and_error`,
  `fmaRNE_finite_and_error`, `divRNE_finite_and_error` on `IxFP.Spec` (`x86Policy`)
* `add32v_finite_and_error`, `sub32v_finite_and_error`, `mul32v_finite_and_error`,
  `fma32v_finite_and_error`, and the `F64` counterparts on `IxFP.Word`
-/

set_option autoImplicit false

noncomputable section

namespace IxFPReal

open IEEEFloat X86Float IxFP.Spec IxFP.Word

/-! ## Direct Single-Carrier `ℝ` Embeddings (`toReal v := (v.toRat : ℝ)`) -/

/-- Direct single-carrier real embedding for any IEEE-754 `Format` (`Bits f` → `ℝ`). -/
def toReal {f : Format} (b : Bits f) : ℝ :=
  ((IEEEFloat.decode b).rat : ℝ)

/-- Option-valued real embedding (`none` for `±∞` and `NaN`, `some (q : ℝ)` for finite values). -/
def toReal? {f : Format} (b : Bits f) : Option ℝ :=
  (b.toRat?).map fun q : Rat => (q : ℝ)

/-- Direct `F32` (`UInt32`) real embedding via `IxFP.Word.fromBits32`. -/
def f32ToReal (u : UInt32) : ℝ :=
  toReal (fromBits32 u)

/-- Direct `F64` (`UInt64`) real embedding via `IxFP.Word.fromBits64`. -/
def f64ToReal (u : UInt64) : ℝ :=
  toReal (fromBits64 u)

/-- Direct `BF16` (`UInt16`) real embedding via `Format.bfloat16`. -/
def bf16ToReal (u : UInt16) : ℝ :=
  toReal (f := Format.bfloat16) u.toBitVec

/-- Direct `FP8_E4M3FN` (`BitVec 8`) real embedding (`0` on NaN `0x7F`/`0xFF`). -/
def fp8E4M3ToReal (b : BitVec 8) : ℝ :=
  ((E4M3FN.toRat? b).getD 0 : ℝ)

/-- Direct `QuireI32` exact integer superaccumulator embedding into `ℝ`. -/
def quireI32ToReal (q : QuireI32) : ℝ :=
  (q.toRat : ℝ)

/-- Direct `QuireI64` exact `FP8_E4M3FN` superaccumulator embedding into `ℝ`. -/
def quireI64ToReal (q : QuireI64) : ℝ :=
  (q.toRat : ℝ)

/-- Unified real embedding across all 10 `IxFP.Spec.MLFormat` numeric formats. -/
def mlToReal (f : MLFormat) (b : MLBits f) : ℝ :=
  ((mlToRat? f b).getD 0 : ℝ)

/-! ### Basic Casting & Embedding Lemmas -/

theorem rat_abs_cast (q : Rat) : (q.abs : ℝ) = |(q : ℝ)| := by
  unfold Rat.abs
  split
  · rename_i h
    have hR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h
    exact (abs_of_nonneg hR).symm
  · rename_i h
    have hq : q < 0 := by grind
    have hR : (q : ℝ) < 0 := by exact_mod_cast hq
    rw [Rat.cast_neg, abs_of_neg hR]

theorem two_zpow_rat_cast (k : Int) : (((2 : Rat) ^ k : Rat) : ℝ) = (2 : ℝ) ^ k := by
  rw [Rat.cast_zpow, Rat.cast_ofNat]

theorem toReal_of_toRat? {f : Format} {b : Bits f} {q : Rat}
    (h : (decode b).toRat? = some q) : toReal b = (q : ℝ) := by
  unfold toReal Value.rat
  rw [h, Option.getD_some]

theorem toReal?_of_isFinite {f : Format} {b : Bits f} (hf : b.isFinite = true) :
    toReal? b = some (toReal b) := by
  unfold toReal? toReal Bits.toRat? Value.rat
  unfold Bits.isFinite at hf
  cases hd : decode b <;> simp_all [Value.isFinite, Value.toRat?]

theorem toReal_neg {f : Format} (b : Bits f) :
    toReal (IEEEFloat.Spec.neg f b) = -toReal b := by
  unfold toReal
  rw [IEEEFloat.Spec.rat_neg, Rat.cast_neg]

theorem f32ToReal_neg32 (u : UInt32) : f32ToReal (neg32 u) = -f32ToReal u := by
  unfold f32ToReal
  have h := neg32_eq_spec (fromBits32 u)
  rw [toBits32_fromBits32] at h
  rw [h, toReal_neg]

theorem f64ToReal_neg64 (u : UInt64) : f64ToReal (neg64 u) = -f64ToReal u := by
  unfold f64ToReal
  have h := neg64_eq_spec (fromBits64 u)
  rw [toBits64_fromBits64] at h
  rw [h, toReal_neg]

theorem f32ToReal_negZero : f32ToReal IxNN.f32NegZero = 0 := by
  have hd : decode (fromBits32 IxNN.f32NegZero) = .finite true 0 0 := by decide
  unfold f32ToReal toReal
  rw [hd]
  simp [Value.rat, Value.toRat?, Value.sig]

theorem f32ToReal_posZero : f32ToReal IxNN.f32PosZero = 0 := by
  have hd : decode (fromBits32 IxNN.f32PosZero) = .finite false 0 0 := by decide
  unfold f32ToReal toReal
  rw [hd]
  simp [Value.rat, Value.toRat?, Value.sig]

theorem f32ToReal_bf16ToF32 (b : UInt16)
    (hfin : (decode (f := Format.bfloat16) b.toBitVec).isFinite = true) :
    f32ToReal (IxNN.bf16ToF32 b) = bf16ToReal b := by
  unfold f32ToReal bf16ToReal toReal Value.rat
  rw [IxNN.dequantBF16_rat_eq b hfin]
  rfl

theorem quireI32ToReal_eq_int (q : QuireI32) : quireI32ToReal q = (q.toInt : ℝ) := by
  unfold quireI32ToReal QuireI32.toRat
  simp

theorem quireI64ToReal_eq_div (q : QuireI64) :
    quireI64ToReal q = (q.toInt : ℝ) / (QuireI64.quantumDenom : ℝ) := by
  unfold quireI64ToReal QuireI64.toRat
  push_cast
  rfl

theorem mlToReal_f32 (b : Bits Format.binary32) : mlToReal .f32 b = toReal b := rfl
theorem mlToReal_f64 (b : Bits Format.binary64) : mlToReal .f64 b = toReal b := rfl
theorem mlToReal_bf16 (b : Bits Format.bfloat16) : mlToReal .bf16 b = toReal b := rfl
theorem mlToReal_fp8E4m3fn (b : BitVec 8) : mlToReal .fp8E4m3fn b = fp8E4M3ToReal b := rfl
theorem mlToReal_quireI32 (q : QuireI32) : mlToReal .quireI32 q.bits = quireI32ToReal q := rfl
theorem mlToReal_quireI64 (q : QuireI64) : mlToReal .quireI64 q.bits = quireI64ToReal q := rfl

theorem fp8E4M3ToReal_of_toIntScaled? {b : BitVec 8} {k : Int}
    (h : E4M3FN.toIntScaled? b = some k) :
    fp8E4M3ToReal b = (k : ℝ) / (512 : ℝ) := by
  unfold fp8E4M3ToReal E4M3FN.toRat?
  rw [h]
  simp

/-! ## IEEE-754 Unit Roundoff `u`, Underflow Threshold `η`, and Error Models -/

/-- Standard IEEE-754 RNE unit roundoff `u(f) = 2^(-p)` (`2^-24` for F32, `2^-53` for F64). -/
def unitRoundoff (f : Format) : ℝ :=
  (2 : ℝ) ^ (-(f.p : ℤ))

/-- Half of the smallest positive subnormal spacing `η(f) = 2^(emin - p) = 2^(minQuantumExp - 1)`. -/
def underflowEta (f : Format) : ℝ :=
  (2 : ℝ) ^ (f.minQuantumExp - 1)

/-- Standard binary32 unit roundoff `u_f32 = 2^(-24)`. -/
def u_f32 : ℝ := unitRoundoff Format.binary32

/-- Standard binary64 unit roundoff `u_f64 = 2^(-53)`. -/
def u_f64 : ℝ := unitRoundoff Format.binary64

/-- Standard bfloat16 unit roundoff `u_bf16 = 2^(-8)`. -/
def u_bf16 : ℝ := unitRoundoff Format.bfloat16

/-- Standard binary16 unit roundoff `u_f16 = 2^(-11)`. -/
def u_f16 : ℝ := unitRoundoff Format.binary16

/-- Standard binary32 underflow half-quantum `η_f32 = 2^(-150)`. -/
def η_f32 : ℝ := underflowEta Format.binary32

/-- Standard binary64 underflow half-quantum `η_f64 = 2^(-1075)`. -/
def η_f64 : ℝ := underflowEta Format.binary64

/-- Standard bfloat16 underflow half-quantum `η_bf16 = 2^(-134)`. -/
def η_bf16 : ℝ := underflowEta Format.bfloat16

theorem u_f32_def : u_f32 = unitRoundoff Format.binary32 := rfl
theorem u_f64_def : u_f64 = unitRoundoff Format.binary64 := rfl
theorem η_f32_def : η_f32 = underflowEta Format.binary32 := rfl
theorem η_f64_def : η_f64 = underflowEta Format.binary64 := rfl

theorem u_f32_eq : u_f32 = (2 : ℝ) ^ (-24 : ℤ) := rfl
theorem u_f64_eq : u_f64 = (2 : ℝ) ^ (-53 : ℤ) := rfl
theorem u_bf16_eq : u_bf16 = (2 : ℝ) ^ (-8 : ℤ) := rfl
theorem u_f16_eq : u_f16 = (2 : ℝ) ^ (-11 : ℤ) := rfl
theorem η_f32_eq : η_f32 = (2 : ℝ) ^ (-150 : ℤ) := rfl
theorem η_f64_eq : η_f64 = (2 : ℝ) ^ (-1075 : ℤ) := rfl
theorem η_bf16_eq : η_bf16 = (2 : ℝ) ^ (-134 : ℤ) := rfl

theorem unitRoundoff_pos (f : Format) : 0 < unitRoundoff f := by
  unfold unitRoundoff
  exact zpow_pos (by norm_num : (0 : ℝ) < 2) _

theorem unitRoundoff_nonneg (f : Format) : 0 ≤ unitRoundoff f :=
  (unitRoundoff_pos f).le

theorem underflowEta_pos (f : Format) : 0 < underflowEta f := by
  unfold underflowEta
  exact zpow_pos (by norm_num : (0 : ℝ) < 2) _

theorem underflowEta_nonneg (f : Format) : 0 ≤ underflowEta f :=
  (underflowEta_pos f).le

theorem u_f32_pos : 0 < u_f32 := by
  rw [u_f32_eq]; generalize (-24 : ℤ) = k; exact zpow_pos (by norm_num : (0 : ℝ) < 2) k
theorem u_f64_pos : 0 < u_f64 := by
  rw [u_f64_eq]; generalize (-53 : ℤ) = k; exact zpow_pos (by norm_num : (0 : ℝ) < 2) k
theorem η_f32_pos : 0 < η_f32 := by
  rw [η_f32_eq]; generalize (-150 : ℤ) = k; exact zpow_pos (by norm_num : (0 : ℝ) < 2) k
theorem η_f64_pos : 0 < η_f64 := by
  rw [η_f64_eq]; generalize (-1075 : ℤ) = k; exact zpow_pos (by norm_num : (0 : ℝ) < 2) k

/-- Standard IEEE-754 mixed relative/absolute rounding error bound `|zhat - z| ≤ u * |z| + η`. -/
def MixedError (u η z zhat : ℝ) : Prop :=
  |zhat - z| ≤ u * |z| + η

/-- Pure relative rounding error model `zhat = z * (1 + δ)` with `|δ| ≤ u`. -/
def RelativeError (u z zhat : ℝ) : Prop :=
  ∃ δ : ℝ, |δ| ≤ u ∧ zhat = z * (1 + δ)

theorem relativeError_of_abs {u x y : ℝ} (hu : 0 ≤ u)
    (h : |y - x| ≤ u * |x|) : RelativeError u x y := by
  by_cases hx : x = 0
  · subst x
    have hy : y = 0 := by simpa using h
    exact ⟨0, by simpa using hu, by simp [hy]⟩
  · refine ⟨(y - x) / x, ?_, ?_⟩
    · rw [abs_div, div_le_iff₀ (abs_pos.mpr hx)]
      exact h
    · field_simp
      ring

theorem mixedError_decomposition {u η z zhat : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) :
    MixedError u η z zhat ↔
      ∃ δ ρ : ℝ, |δ| ≤ u ∧ |ρ| ≤ η ∧ zhat = z * (1 + δ) + ρ := by
  constructor
  · intro h
    suffices hw : ∃ w : ℝ, |w - z| ≤ u * |z| ∧ |zhat - w| ≤ η by
      obtain ⟨w, hw, he⟩ := hw
      obtain ⟨δ, hd, hδ⟩ := relativeError_of_abs hu hw
      exact ⟨δ, zhat - w, hd, he, by rw [← hδ]; ring⟩
    have ha : 0 ≤ u * |z| := mul_nonneg hu (abs_nonneg z)
    have hh := abs_le.mp h
    by_cases hlo : zhat - z < -(u * |z|)
    · refine ⟨z - u * |z|, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
    · by_cases hhi : u * |z| < zhat - z
      · refine ⟨z + u * |z|, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
      · exact ⟨zhat, abs_le.mpr ⟨by linarith, by linarith⟩, by simpa using hη⟩
  · rintro ⟨δ, ρ, hd, he, rfl⟩
    unfold MixedError
    calc
      |z * (1 + δ) + ρ - z| = |z * δ + ρ| := by congr 1; ring
      _ ≤ |z| * |δ| + |ρ| := by simpa [abs_mul] using abs_add_le (z * δ) ρ
      _ ≤ u * |z| + η := by nlinarith [mul_le_mul_of_nonneg_left hd (abs_nonneg z)]

theorem mixedError_zero_iff {u z zhat : ℝ} (hu : 0 ≤ u) :
    MixedError u 0 z zhat ↔ RelativeError u z zhat := by
  rw [mixedError_decomposition hu le_rfl]
  constructor
  · rintro ⟨δ, ρ, hd, he, hv⟩
    have : ρ = 0 := abs_nonpos_iff.mp he
    exact ⟨δ, hd, by simpa [this] using hv⟩
  · rintro ⟨δ, hd, hv⟩
    exact ⟨δ, 0, hd, by simp, by simpa using hv⟩

theorem MixedError.add {u η a b a' b' c Ea Eb : ℝ} (hu : 0 ≤ u)
    (ha : |a' - a| ≤ Ea) (hb : |b' - b| ≤ Eb)
    (hc : MixedError u η (a' + b') c) :
    |c - (a + b)| ≤ (1 + u) * (Ea + Eb) + u * |a + b| + η := by
  have hsum : |(a' + b') - (a + b)| ≤ Ea + Eb := by
    calc
      |(a' + b') - (a + b)| = |(a' - a) + (b' - b)| := by congr 1; ring
      _ ≤ |a' - a| + |b' - b| := abs_add_le _ _
      _ ≤ Ea + Eb := add_le_add ha hb
  have hmag : |a' + b'| ≤ Ea + Eb + |a + b| := by
    have ht := abs_add_le ((a' + b') - (a + b)) (a + b)
    simp only [sub_add_cancel] at ht
    linarith
  have ht := abs_add_le (c - (a' + b')) ((a' + b') - (a + b))
  rw [sub_add_sub_cancel] at ht
  unfold MixedError at hc
  nlinarith [mul_le_mul_of_nonneg_left hmag hu]

theorem MixedError.mono {u u' η η' z zhat : ℝ}
    (hu : u ≤ u') (hη : η ≤ η') (h : MixedError u η z zhat) :
    MixedError u' η' z zhat := by
  unfold MixedError at h ⊢
  nlinarith [mul_le_mul_of_nonneg_right hu (abs_nonneg z)]

/-! ## Format-Generic IEEE-754 RNE Rounding Error Proofs (`IxFP.Spec` → `ℝ`) -/

private theorem two_zpow_sub_one_rat (Q : Int) :
    (2 : Rat) ^ Q = (2 : Rat) ^ (Q - 1) + (2 : Rat) ^ (Q - 1) := by
  have h1 : Q = (Q - 1) + 1 := by omega
  have h2 : (2 : Rat) ^ ((Q - 1) + 1) = (2 : Rat) ^ (Q - 1) * (2 : Rat) ^ (1 : Int) :=
    RatPow.two_zpow_add (Q - 1) 1
  rw [h1, h2]
  have h21 : (2 : Rat) ^ (1 : Int) = 2 := rfl
  rw [h21]
  grind

private theorem rmag_nearestEven_half_quantum {f : Format} (neg : Bool) {x : Rat} (hx : 0 < x) :
    (Grid.rmag f .nearestEven neg x - x).abs ≤ (2 : Rat) ^ (Grid.cellQ f x - 1) := by
  have hlo := Grid.lo_le (f := f) hx
  have hhi := Grid.lt_hi (f := f) hx
  have hdiff := Grid.hi_sub_lo (f := f) (x := x)
  have hsplit := two_zpow_sub_one_rat (Grid.cellQ f x)
  rw [Grid.rmag_nearestEven]
  split
  · rename_i hlt
    have hle : x - Grid.lo f x ≤ (2 : Rat) ^ (Grid.cellQ f x - 1) := by grind
    have habs : (Grid.lo f x - x).abs = x - Grid.lo f x := by
      unfold Rat.abs; split <;> grind
    rw [habs]; exact hle
  · rename_i hnlt
    split
    · rename_i hgt
      have hle : Grid.hi f x - x ≤ (2 : Rat) ^ (Grid.cellQ f x - 1) := by grind
      have habs : (Grid.hi f x - x).abs = Grid.hi f x - x := by
        unfold Rat.abs; split <;> grind
      rw [habs]; exact hle
    · rename_i hngt
      have heq : x - Grid.lo f x = Grid.hi f x - x := by grind
      have hval : x - Grid.lo f x = (2 : Rat) ^ (Grid.cellQ f x - 1) := by grind
      split
      · have habs : (Grid.lo f x - x).abs = x - Grid.lo f x := by
          unfold Rat.abs; split <;> grind
        rw [habs, hval]
      · have habs : (Grid.hi f x - x).abs = Grid.hi f x - x := by
          unfold Rat.abs; split <;> grind
        rw [habs, ← heq, hval]

private theorem maxFiniteRat_onGrid {f : Format} (hf : f.WF) :
    OnGrid f f.maxFiniteRat := by
  have hv : (Value.maxFinite f false).Valid := by
    unfold Value.maxFinite Value.Valid Format.maxBExp Format.fracBits
    have h4 : 4 ≤ 2 ^ f.e := by
      have := Nat.pow_le_pow_right (n := 2) (by omega) hf.1
      simpa using this
    have h2 : 2 ≤ 2 ^ (f.p - 1) := by
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ f.p - 1 by have := hf.2; omega)
      simpa using this
    exact ⟨by omega, by omega⟩
  have hrep : Representable f f.maxFiniteRat := by
    refine ⟨Value.maxFinite f false, hv, ?_⟩
    unfold Value.maxFinite Value.toRat? Value.sig Value.qexp Value.signRat
      Format.maxFiniteRat Format.maxQuantumExp Format.maxBExp Format.fracBits
      Format.emax Format.bias
    have h4 : 4 ≤ 2 ^ f.e := by
      have := Nat.pow_le_pow_right (n := 2) (by omega) hf.1
      simpa using this
    have h2e : 2 ≤ 2 ^ (f.e - 1) := by
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ f.e - 1 by have := hf.1; omega)
      simpa using this
    have hne : 2 ^ f.e - 1 - 1 ≠ 0 := by omega
    have hbe_eq : 2 ^ f.e - 1 - 1 = 2 * (2 ^ (f.e - 1) - 1) := by
      have hpow : 2 ^ f.e = 2 * 2 ^ (f.e - 1) := by
        rw [← Nat.pow_succ']; congr 1; have := hf.1; omega
      omega
    have hsig : 2 ^ (f.p - 1) + (2 ^ (f.p - 1) - 1) = 2 ^ f.p - 1 := by
      have hpow : 2 ^ f.p = 2 * 2 ^ (f.p - 1) := by
        rw [← Nat.pow_succ']; congr 1; have := hf.2; omega
      have hpos : 1 ≤ 2 ^ (f.p - 1) := Nat.one_le_two_pow
      omega
    have hmax1 : max (2 ^ f.e - 1 - 1) 1 = 2 ^ f.e - 1 - 1 := by omega
    simp only [hne, ↓reduceIte, Bool.false_eq_true, Rat.one_mul, Option.some.injEq, hsig, hmax1]
    congr 2; omega
  exact (hrep.onGrid hf).1

private theorem rmag_le_maxFiniteRat_of_le {f : Format} (hf : f.WF) {q : Rat}
    (hq0 : q ≠ 0) (hle : q.abs ≤ f.maxFiniteRat) :
    Grid.rmag f .nearestEven (decide (q < 0)) q.abs ≤ f.maxFiniteRat := by
  have hpos : 0 < q.abs := Grid.abs_pos_of_ne hq0
  by_cases heq : q.abs = f.maxFiniteRat
  · rw [heq, Grid.rmag_of_onGrid hf (heq ▸ hpos) (maxFiniteRat_onGrid hf)]
  · have hlt : q.abs < f.maxFiniteRat := Rat.lt_iff_le_and_ne.mpr ⟨hle, heq⟩
    rcases Grid.rmag_eq_lo_or_hi (f := f) (x := q.abs) .nearestEven (decide (q < 0)) with h | h
    · rw [h]; exact Rat.le_trans (Grid.lo_le hpos) hle
    · rw [h]; exact Grid.hi_le hf hpos (maxFiniteRat_onGrid hf) hlt

private theorem rmag_nearestEven_real_bound {f : Format} (hf : f.WF) (neg : Bool)
    {x : Rat} (hx : 0 < x) :
    |(Grid.rmag f .nearestEven neg x : ℝ) - (x : ℝ)| ≤
      if f.emin ≤ floorLog2 x then unitRoundoff f * (x : ℝ) else underflowEta f := by
  have hrat := rmag_nearestEven_half_quantum (f := f) neg hx
  have hcast : |(Grid.rmag f .nearestEven neg x : ℝ) - (x : ℝ)| ≤
      ((2 : ℝ) ^ (Grid.cellQ f x - 1)) := by
    have h1 : ((Grid.rmag f .nearestEven neg x - x).abs : ℝ) ≤
        (((2 : Rat) ^ (Grid.cellQ f x - 1) : Rat) : ℝ) := by exact_mod_cast hrat
    rwa [rat_abs_cast, Rat.cast_sub, two_zpow_rat_cast] at h1
  split
  · rename_i hge
    have hcq : Grid.cellQ f x - 1 = floorLog2 x - (f.p : Int) := by
      unfold Grid.cellQ
      rw [Grid.quantumExp_of_le hge]
      have hp := Grid.fracBits_add_one hf
      omega
    have hfl : (2 : ℝ) ^ (floorLog2 x) ≤ (x : ℝ) := by
      have h1 : (((2 : Rat) ^ floorLog2 x : Rat) : ℝ) ≤ (x : ℝ) := by
        exact_mod_cast (floorLog2_spec hx).1
      rwa [two_zpow_rat_cast] at h1
    have hpow : (2 : ℝ) ^ (Grid.cellQ f x - 1) = unitRoundoff f * (2 : ℝ) ^ (floorLog2 x) := by
      rw [hcq, unitRoundoff, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    calc |(Grid.rmag f .nearestEven neg x : ℝ) - (x : ℝ)|
        ≤ (2 : ℝ) ^ (Grid.cellQ f x - 1) := hcast
      _ = unitRoundoff f * (2 : ℝ) ^ (floorLog2 x) := hpow
      _ ≤ unitRoundoff f * (x : ℝ) :=
          mul_le_mul_of_nonneg_left hfl (unitRoundoff_nonneg f)
  · rename_i hnlt
    have hlt : floorLog2 x < f.emin := by omega
    have hcq : Grid.cellQ f x - 1 = f.minQuantumExp - 1 := by
      unfold Grid.cellQ
      rw [Grid.quantumExp_of_lt hlt]
    simpa [underflowEta, hcq] using hcast

/-- **Sharp IEEE-754 RNE Rounding Error Theorem (Format-Generic):**
For any well-formed format `f` (`F16`, `BF16`, `F32`, `F64`, `FP8_E5M2`) and any rational `q`
in finite range (`|q| ≤ f.maxFiniteRat`), `roundBits f .nearestEven q` produces a finite
encoding satisfying the exact half-ULP mixed error bound
`|toReal r - q| ≤ unitRoundoff f * |q| + underflowEta f`. -/
theorem roundBits_rne_finite_and_error {f : Format} (hf : f.WF) (q : Rat)
    (hq : |(q : ℝ)| ≤ (f.maxFiniteRat : ℝ)) :
    (roundBits f .nearestEven q).1.isFinite = true ∧
    MixedError (unitRoundoff f) (underflowEta f) (q : ℝ)
      (toReal (roundBits f .nearestEven q).1) := by
  have hqRat : q.abs ≤ f.maxFiniteRat := by
    have hR : (q.abs : ℝ) ≤ (f.maxFiniteRat : ℝ) := by rwa [rat_abs_cast]
    exact_mod_cast hR
  by_cases hz : q = 0
  · subst hz
    have hdec : decode (encode (Value.zero false : Value f)) = .finite false 0 0 :=
      IEEEFloat.Spec.decode_zero hf false
    rw [roundBits_zero]
    refine ⟨?_, ?_⟩
    · unfold Bits.isFinite; rw [hdec]; rfl
    · unfold MixedError toReal Value.rat
      rw [hdec]
      simp [Value.toRat?, Value.sig, underflowEta_nonneg f]
  · have hpos : 0 < q.abs := Grid.abs_pos_of_ne hz
    have hrmag_le := rmag_le_maxFiniteRat_of_le hf hz hqRat
    obtain ⟨be, m, h1, hv, h3, -⟩ := (Grid.round_cases hf .nearestEven hz).2 hrmag_le
    rw [roundBits_def]; dsimp only
    have hdec : decode (encode (round f .nearestEven q).1) = (round f .nearestEven q).1 := by
      rw [h1]; exact decode_encode hv
    refine ⟨by unfold Bits.isFinite; rw [hdec, h1]; rfl, ?_⟩
    unfold MixedError toReal Value.rat
    rw [hdec, h3, Option.getD_some]
    have hq_signR : (q : ℝ) = (Value.signRat (decide (q < 0)) : ℝ) * (q.abs : ℝ) := by
      rw [← Rat.cast_mul, Grid.signRat_mul_abs]
    have hsub_eq :
        ((Value.signRat (decide (q < 0)) * Grid.rmag f .nearestEven (decide (q < 0)) q.abs : Rat) : ℝ) - (q : ℝ) =
        (Value.signRat (decide (q < 0)) : ℝ) *
          ((Grid.rmag f .nearestEven (decide (q < 0)) q.abs : ℝ) - (q.abs : ℝ)) := by
      rw [Rat.cast_mul, hq_signR]; ring
    have hsign_abs : |(Value.signRat (decide (q < 0)) : ℝ)| = 1 := by
      cases decide (q < 0) <;> simp [Value.signRat]
    rw [hsub_eq, abs_mul, hsign_abs, one_mul]
    have hb := rmag_nearestEven_real_bound hf (decide (q < 0)) hpos
    have hu_nn : 0 ≤ unitRoundoff f * |(q : ℝ)| := mul_nonneg (unitRoundoff_nonneg f) (abs_nonneg _)
    have hη_nn : 0 ≤ underflowEta f := underflowEta_nonneg f
    split at hb
    · rw [← rat_abs_cast]; linarith
    · linarith

/-- **Normal-Range Pure Relative Error Theorem (Zero Underflow Term `η = 0`):**
Whenever `2^f.emin ≤ |q| ≤ f.maxFiniteRat`, RNE rounding satisfies the pure relative
error model `toReal r = q * (1 + δ)` with `|δ| ≤ unitRoundoff f`! -/
theorem roundBits_rne_normal_relativeError {f : Format} (hf : f.WF) (q : Rat)
    (hlo : (2 : ℝ) ^ f.emin ≤ |(q : ℝ)|) (hhi : |(q : ℝ)| ≤ (f.maxFiniteRat : ℝ)) :
    RelativeError (unitRoundoff f) (q : ℝ) (toReal (roundBits f .nearestEven q).1) := by
  have hposR : (0 : ℝ) < |(q : ℝ)| :=
    lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) f.emin) hlo
  have hq0 : q ≠ 0 := by
    intro h; subst h; simp at hposR
  have hpos : 0 < q.abs := Grid.abs_pos_of_ne hq0
  have hqRat : q.abs ≤ f.maxFiniteRat := by
    have hR : (q.abs : ℝ) ≤ (f.maxFiniteRat : ℝ) := by rwa [rat_abs_cast]
    exact_mod_cast hR
  have hloRat : (2 : Rat) ^ f.emin ≤ q.abs := by
    have hR : (((2 : Rat) ^ f.emin : Rat) : ℝ) ≤ (q.abs : ℝ) := by
      rw [two_zpow_rat_cast, rat_abs_cast]; exact hlo
    exact_mod_cast hR
  have hge : f.emin ≤ floorLog2 q.abs := Grid.le_floorLog2_of_pow_le hpos hloRat
  have hrmag_le := rmag_le_maxFiniteRat_of_le hf hq0 hqRat
  obtain ⟨be, m, h1, hv, h3, -⟩ := (Grid.round_cases hf .nearestEven hq0).2 hrmag_le
  apply relativeError_of_abs (unitRoundoff_nonneg f)
  rw [roundBits_def]; dsimp only
  have hdec : decode (encode (round f .nearestEven q).1) = (round f .nearestEven q).1 := by
    rw [h1]; exact decode_encode hv
  unfold toReal Value.rat
  rw [hdec, h3, Option.getD_some]
  have hq_signR : (q : ℝ) = (Value.signRat (decide (q < 0)) : ℝ) * (q.abs : ℝ) := by
    rw [← Rat.cast_mul, Grid.signRat_mul_abs]
  have hsub_eq :
      ((Value.signRat (decide (q < 0)) * Grid.rmag f .nearestEven (decide (q < 0)) q.abs : Rat) : ℝ) - (q : ℝ) =
      (Value.signRat (decide (q < 0)) : ℝ) *
        ((Grid.rmag f .nearestEven (decide (q < 0)) q.abs : ℝ) - (q.abs : ℝ)) := by
    rw [Rat.cast_mul, hq_signR]; ring
  have hsign_abs : |(Value.signRat (decide (q < 0)) : ℝ)| = 1 := by
    cases decide (q < 0) <;> simp [Value.signRat]
  rw [hsub_eq, abs_mul, hsign_abs, one_mul]
  have hb := rmag_nearestEven_real_bound hf (decide (q < 0)) hpos
  simp only [hge, ↓reduceIte] at hb
  rwa [← rat_abs_cast]

theorem finite_rne_finite_and_error {f : Format} (hf : f.WF) (q : Rat) (zs : Bool)
    (hq : |(q : ℝ)| ≤ (f.maxFiniteRat : ℝ)) :
    (IEEEFloat.Spec.finite f .nearestEven q zs).1.isFinite = true ∧
    MixedError (unitRoundoff f) (underflowEta f) (q : ℝ)
      (toReal (IEEEFloat.Spec.finite f .nearestEven q zs).1) := by
  unfold IEEEFloat.Spec.finite
  by_cases hz : q = 0
  · subst hz
    simp only [↓reduceIte]
    have hdec : decode (encode (Value.zero zs : Value f)) = .finite zs 0 0 :=
      IEEEFloat.Spec.decode_zero hf zs
    refine ⟨by unfold Bits.isFinite; rw [hdec]; rfl, ?_⟩
    unfold MixedError toReal Value.rat
    rw [hdec]
    simp [Value.toRat?, Value.sig, underflowEta_nonneg f]
  · simp only [hz, ↓reduceIte]
    exact roundBits_rne_finite_and_error hf q hq

/-! ## IEEE-754 RNE Arithmetic Error Bounds Directly on `IxFP.Spec` (`x86Policy`) -/

/-- IEEE-754 RNE addition error bound directly on `IxFP.Spec.add x86Policy`. -/
theorem addRNE_finite_and_error {f : Format} (hf : f.WF) (a b : Bits f)
    (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hbd : |toReal a + toReal b| ≤ (f.maxFiniteRat : ℝ)) :
    (IEEEFloat.Spec.add x86Policy f .nearestEven a b).1.isFinite = true ∧
    MixedError (unitRoundoff f) (underflowEta f) (toReal a + toReal b)
      (toReal (IEEEFloat.Spec.add x86Policy f .nearestEven a b).1) := by
  rw [X86Float.SSE.add_finite ha hb]
  simpa [toReal, Rat.cast_add] using
    finite_rne_finite_and_error hf ((decode a).rat + (decode b).rat)
      (IEEEFloat.Spec.sumZeroSign f .nearestEven (decode a) (decode b))
      (by simpa [toReal, Rat.cast_add] using hbd)

/-- IEEE-754 RNE subtraction error bound directly on `IxFP.Spec.sub x86Policy`. -/
theorem subRNE_finite_and_error {f : Format} (hf : f.WF) (a b : Bits f)
    (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hbd : |toReal a - toReal b| ≤ (f.maxFiniteRat : ℝ)) :
    (IEEEFloat.Spec.sub x86Policy f .nearestEven a b).1.isFinite = true ∧
    MixedError (unitRoundoff f) (underflowEta f) (toReal a - toReal b)
      (toReal (IEEEFloat.Spec.sub x86Policy f .nearestEven a b).1) := by
  rw [X86Float.SSE.sub_finite ha hb]
  simpa [toReal, Rat.cast_sub] using
    finite_rne_finite_and_error hf ((decode a).rat - (decode b).rat)
      (IEEEFloat.Spec.sumZeroSign f .nearestEven (decode a) (decode (IEEEFloat.Spec.neg f b)))
      (by simpa [toReal, Rat.cast_sub] using hbd)

/-- IEEE-754 RNE multiplication error bound directly on `IxFP.Spec.mul x86Policy`. -/
theorem mulRNE_finite_and_error {f : Format} (hf : f.WF) (a b : Bits f)
    (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hbd : |toReal a * toReal b| ≤ (f.maxFiniteRat : ℝ)) :
    (IEEEFloat.Spec.mul x86Policy f .nearestEven a b).1.isFinite = true ∧
    MixedError (unitRoundoff f) (underflowEta f) (toReal a * toReal b)
      (toReal (IEEEFloat.Spec.mul x86Policy f .nearestEven a b).1) := by
  rw [X86Float.SSE.mul_finite ha hb]
  simpa [toReal, Rat.cast_mul] using
    finite_rne_finite_and_error hf ((decode a).rat * (decode b).rat) (a.sign != b.sign)
      (by simpa [toReal, Rat.cast_mul] using hbd)

/-- IEEE-754 RNE fused multiply-add error bound directly on `IxFP.Spec.fma x86Policy`. -/
theorem fmaRNE_finite_and_error {f : Format} (hf : f.WF) (x y z : Bits f)
    (hx : x.isFinite = true) (hy : y.isFinite = true) (hz : z.isFinite = true)
    (hbd : |toReal x * toReal y + toReal z| ≤ (f.maxFiniteRat : ℝ)) :
    (IEEEFloat.Spec.fma x86Policy f .nearestEven x y z).1.isFinite = true ∧
    MixedError (unitRoundoff f) (underflowEta f) (toReal x * toReal y + toReal z)
      (toReal (IEEEFloat.Spec.fma x86Policy f .nearestEven x y z).1) := by
  rw [X86Float.SSE.fma_finite hx hy hz]
  simpa [toReal, Rat.cast_add, Rat.cast_mul] using
    finite_rne_finite_and_error hf ((decode x).rat * (decode y).rat + (decode z).rat) _
      (by simpa [toReal, Rat.cast_add, Rat.cast_mul] using hbd)

/-- IEEE-754 RNE division error bound directly on `IxFP.Spec.div x86Policy`. -/
theorem divRNE_finite_and_error {f : Format} (hf : f.WF) (a b : Bits f)
    (ha : a.isFinite = true) (hb : b.isFinite = true) (hb0 : b.isZero = false)
    (hbd : |toReal a / toReal b| ≤ (f.maxFiniteRat : ℝ)) :
    (IEEEFloat.Spec.div x86Policy f .nearestEven a b).1.isFinite = true ∧
    MixedError (unitRoundoff f) (underflowEta f) (toReal a / toReal b)
      (toReal (IEEEFloat.Spec.div x86Policy f .nearestEven a b).1) := by
  rw [X86Float.SSE.div_finite ha hb hb0]
  simpa [toReal, Rat.cast_div] using
    finite_rne_finite_and_error hf ((decode a).rat / (decode b).rat) (a.sign != b.sign)
      (by simpa [toReal, Rat.cast_div] using hbd)

/-! ## Executable `IxFP.Word` (`F32` / `F64`) Real-Valued RNE Error Bounds -/

theorem add32v_finite_and_error (a b : UInt32)
    (ha : (fromBits32 a).isFinite = true) (hb : (fromBits32 b).isFinite = true)
    (hbd : |f32ToReal a + f32ToReal b| ≤ (Format.binary32.maxFiniteRat : ℝ)) :
    (fromBits32 (add32v a b)).isFinite = true ∧
    MixedError u_f32 η_f32 (f32ToReal a + f32ToReal b) (f32ToReal (add32v a b)) := by
  have hspec := add32_eq_spec (fromBits32 a) (fromBits32 b)
  rw [toBits32_fromBits32, toBits32_fromBits32] at hspec
  unfold add32v f32ToReal u_f32 η_f32
  rw [hspec]; dsimp only
  rw [fromBits32_toBits32]
  exact addRNE_finite_and_error Format.binary32_wf (fromBits32 a) (fromBits32 b) ha hb hbd

theorem sub32v_finite_and_error (a b : UInt32)
    (ha : (fromBits32 a).isFinite = true) (hb : (fromBits32 b).isFinite = true)
    (hbd : |f32ToReal a - f32ToReal b| ≤ (Format.binary32.maxFiniteRat : ℝ)) :
    (fromBits32 (sub32v a b)).isFinite = true ∧
    MixedError u_f32 η_f32 (f32ToReal a - f32ToReal b) (f32ToReal (sub32v a b)) := by
  have hspec := sub32_eq_spec (fromBits32 a) (fromBits32 b)
  rw [toBits32_fromBits32, toBits32_fromBits32] at hspec
  unfold sub32v f32ToReal u_f32 η_f32
  rw [hspec]; dsimp only
  rw [fromBits32_toBits32]
  exact subRNE_finite_and_error Format.binary32_wf (fromBits32 a) (fromBits32 b) ha hb hbd

theorem mul32v_finite_and_error (a b : UInt32)
    (ha : (fromBits32 a).isFinite = true) (hb : (fromBits32 b).isFinite = true)
    (hbd : |f32ToReal a * f32ToReal b| ≤ (Format.binary32.maxFiniteRat : ℝ)) :
    (fromBits32 (mul32v a b)).isFinite = true ∧
    MixedError u_f32 η_f32 (f32ToReal a * f32ToReal b) (f32ToReal (mul32v a b)) := by
  have hspec := mul32_eq_spec (fromBits32 a) (fromBits32 b)
  rw [toBits32_fromBits32, toBits32_fromBits32] at hspec
  unfold mul32v f32ToReal u_f32 η_f32
  rw [hspec]; dsimp only
  rw [fromBits32_toBits32]
  exact mulRNE_finite_and_error Format.binary32_wf (fromBits32 a) (fromBits32 b) ha hb hbd

theorem fma32v_finite_and_error (x y z : UInt32)
    (hx : (fromBits32 x).isFinite = true) (hy : (fromBits32 y).isFinite = true)
    (hz : (fromBits32 z).isFinite = true)
    (hbd : |f32ToReal x * f32ToReal y + f32ToReal z| ≤ (Format.binary32.maxFiniteRat : ℝ)) :
    (fromBits32 (fma32v x y z)).isFinite = true ∧
    MixedError u_f32 η_f32 (f32ToReal x * f32ToReal y + f32ToReal z)
      (f32ToReal (fma32v x y z)) := by
  have hspec := fma32_eq_spec (fromBits32 x) (fromBits32 y) (fromBits32 z)
  rw [toBits32_fromBits32, toBits32_fromBits32, toBits32_fromBits32] at hspec
  unfold fma32v f32ToReal u_f32 η_f32
  rw [hspec]; dsimp only
  rw [fromBits32_toBits32]
  exact fmaRNE_finite_and_error Format.binary32_wf (fromBits32 x) (fromBits32 y) (fromBits32 z)
    hx hy hz hbd

theorem add64v_finite_and_error (a b : UInt64)
    (ha : (fromBits64 a).isFinite = true) (hb : (fromBits64 b).isFinite = true)
    (hbd : |f64ToReal a + f64ToReal b| ≤ (Format.binary64.maxFiniteRat : ℝ)) :
    (fromBits64 (add64v a b)).isFinite = true ∧
    MixedError u_f64 η_f64 (f64ToReal a + f64ToReal b) (f64ToReal (add64v a b)) := by
  have hspec := add64_eq_spec (fromBits64 a) (fromBits64 b)
  rw [toBits64_fromBits64, toBits64_fromBits64] at hspec
  unfold add64v f64ToReal u_f64 η_f64
  rw [hspec]; dsimp only
  rw [fromBits64_toBits64]
  exact addRNE_finite_and_error Format.binary64_wf (fromBits64 a) (fromBits64 b) ha hb hbd

theorem sub64v_finite_and_error (a b : UInt64)
    (ha : (fromBits64 a).isFinite = true) (hb : (fromBits64 b).isFinite = true)
    (hbd : |f64ToReal a - f64ToReal b| ≤ (Format.binary64.maxFiniteRat : ℝ)) :
    (fromBits64 (sub64v a b)).isFinite = true ∧
    MixedError u_f64 η_f64 (f64ToReal a - f64ToReal b) (f64ToReal (sub64v a b)) := by
  have hspec := sub64_eq_spec (fromBits64 a) (fromBits64 b)
  rw [toBits64_fromBits64, toBits64_fromBits64] at hspec
  unfold sub64v f64ToReal u_f64 η_f64
  rw [hspec]; dsimp only
  rw [fromBits64_toBits64]
  exact subRNE_finite_and_error Format.binary64_wf (fromBits64 a) (fromBits64 b) ha hb hbd

theorem mul64v_finite_and_error (a b : UInt64)
    (ha : (fromBits64 a).isFinite = true) (hb : (fromBits64 b).isFinite = true)
    (hbd : |f64ToReal a * f64ToReal b| ≤ (Format.binary64.maxFiniteRat : ℝ)) :
    (fromBits64 (mul64v a b)).isFinite = true ∧
    MixedError u_f64 η_f64 (f64ToReal a * f64ToReal b) (f64ToReal (mul64v a b)) := by
  have hspec := mul64_eq_spec (fromBits64 a) (fromBits64 b)
  rw [toBits64_fromBits64, toBits64_fromBits64] at hspec
  unfold mul64v f64ToReal u_f64 η_f64
  rw [hspec]; dsimp only
  rw [fromBits64_toBits64]
  exact mulRNE_finite_and_error Format.binary64_wf (fromBits64 a) (fromBits64 b) ha hb hbd

theorem fma64v_finite_and_error (x y z : UInt64)
    (hx : (fromBits64 x).isFinite = true) (hy : (fromBits64 y).isFinite = true)
    (hz : (fromBits64 z).isFinite = true)
    (hbd : |f64ToReal x * f64ToReal y + f64ToReal z| ≤ (Format.binary64.maxFiniteRat : ℝ)) :
    (fromBits64 (fma64v x y z)).isFinite = true ∧
    MixedError u_f64 η_f64 (f64ToReal x * f64ToReal y + f64ToReal z)
      (f64ToReal (fma64v x y z)) := by
  have hspec := fma64_eq_spec (fromBits64 x) (fromBits64 y) (fromBits64 z)
  rw [toBits64_fromBits64, toBits64_fromBits64, toBits64_fromBits64] at hspec
  unfold fma64v f64ToReal u_f64 η_f64
  rw [hspec]; dsimp only
  rw [fromBits64_toBits64]
  exact fmaRNE_finite_and_error Format.binary64_wf (fromBits64 x) (fromBits64 y) (fromBits64 z)
    hx hy hz hbd

attribute [irreducible] u_f32 u_f64 u_bf16 u_f16 η_f32 η_f64 η_bf16

end IxFPReal
