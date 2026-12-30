/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFP.Spec
import IxFP.Word
import IxFP.Bridge
import IxNN.Tensor

/-!
# `IxNN.Quant`: Deterministic Quantization, Dequantization, and `MX_E8M0` Block Scaling

Pure-Lean (`Init` + `IxFP`, zero Mathlib) deterministic conversions across
`BF16`, `FP8 E4M3FN`, `INT8`, `MX_E8M0`, and `F32`:

* **`BF16 ↔ F32`:** `bf16ToF32` (exact on all finite `BF16`, quiets `sNaN` matching
  `Spec.convert x86Policy .nearestEven .bfloat16 .binary32`) and `f32ToBF16`
  (via `X86Float.Fast.convertU`), with proved `dequantBF16_finite_of_finite`,
  `dequantBF16_rat_eq`, `dequantBF16_noSNaN`, and `f32ToBF16_bf16ToF32_id`.
* **`FP8 E4M3FN → F32 / Int64`:** `fp8ToF32`, `fp8ToF32?`, `fp8ToScaledInt?`,
  `fp8ToScaledInt64?` with exact rational preservation across all 256 codes and
  fail-closed rejection of `0x7F`/`0xFF` NaNs.
* **`INT8 → Int32 / F32`:** `i8ToInt`, `i8ToInt32`, `i8ToF32` with proved range and
  exact rational representation.
* **`MX_E8M0` Block Scaling:** `mxE8M0ToF32?`, `scaleBlockF32?`, `dequantMXFP8Block?`
  rejecting `0xFF` fail-closed (`mxE8M0ToF32?_rejects_0xFF`).
* **`F32 → INT8` Quantization:** proof-gated 1-insn `quantizeI8Exact` (wrapping
  `IxFP.Word.toInt64Exact32` / `cvttW_eq_spec` with proved `invalid = false`) and
  clamped fail-closed `quantizeI8` with `quantizeI8_finite_noNaN`.
-/

set_option autoImplicit false

namespace IxNN

open IEEEFloat IxFP.Spec IxFP.Word IxFP.Bridge

/-! ## `BF16 ↔ F32` Deterministic Conversions -/

/-- View a `UInt16` word as `Bits Format.bfloat16`. -/
@[inline] def fromBitsBF16 (b : UInt16) : Bits Format.bfloat16 := b.toBitVec

/-- Convert `BF16` (`UInt16`) to `F32` (`UInt32`).
Exact on every finite value and `±∞` (`b <<< 16`); sets the `F32` quiet bit (`0x0040_0000`)
on any `BF16` NaN so `sNaN` is never leaked (`dequantBF16_noSNaN`). -/
@[inline] def bf16ToF32 (b : UInt16) : UInt32 :=
  if (b &&& 0x7FFF) > 0x7F80 then
    (b.toUInt32 <<< 16) ||| 0x0040_0000
  else
    b.toUInt32 <<< 16

/-- Convert `F32` (`UInt32`) to `BF16` (`UInt16`) using IEEE-754 RNE (`x86Policy`). -/
@[inline] def f32ToBF16 (x : UInt32) : UInt16 :=
  (X86Float.Fast.convertU Format.binary32 Format.bfloat16
    constsF32 constsBF16 .nearestEven x.toUInt64).1.toUInt16

/-- Canonical egress `F32 → BF16`: maps any NaN to canonical `BF16` `+qNaN` (`0x7FC0`). -/
@[inline] def f32ToBF16Canon (x : UInt32) : UInt16 :=
  if (x &&& 0x7FFF_FFFF) > 0x7F80_0000 then bf16CanonicalQNaN else f32ToBF16 x

private theorem bf16_bexp_ne_max_of_finite (b : UInt16)
    (hfin : (decode (fromBitsBF16 b)).isFinite = true) :
    (fromBitsBF16 b).bexp ≠ Format.bfloat16.maxBExp := by
  rw [IEEEFloat.decode_eq_decodeFields] at hfin
  unfold IEEEFloat.decodeFields at hfin
  split at hfin
  · split at hfin <;> simp [Value.isFinite] at hfin
  · assumption

private theorem bf16_abs_le_inf_of_finite (b : UInt16)
    (hfin : (decode (fromBitsBF16 b)).isFinite = true) :
    ¬ ((b &&& 0x7FFF) > 0x7F80) := by
  have hbne := bf16_bexp_ne_max_of_finite b hfin
  have hbe_lt : (fromBitsBF16 b).bexp < 255 := by
    have hlt : (fromBitsBF16 b).bexp < 2 ^ 8 := Nat.mod_lt _ (by decide)
    have hmax : Format.bfloat16.maxBExp = 255 := rfl
    omega
  have hbe' : (b.toNat / 128) % 256 < 255 := hbe_lt
  have hmod : (b &&& 0x7FFF).toNat = b.toNat % 32768 := by
    rw [UInt16.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 15
  intro hgt
  have hgt' : 0x7F80 < (b &&& 0x7FFF).toNat := UInt16.lt_iff_toNat_lt.mp hgt
  rw [hmod] at hgt'
  have hsplit : b.toNat % 32768 = ((b.toNat / 128) % 256) * 128 + b.toNat % 128 := by omega
  omega

private theorem bf16_shift16_toNat (b : UInt16) :
    (b.toUInt32 <<< 16).toNat = b.toNat * 65536 := by
  have hblt : b.toNat < 65536 := b.toBitVec.isLt
  have h1 : b.toUInt32.toNat = b.toNat := UInt16.toNat_toUInt32 b
  rw [UInt32.toNat_shiftLeft, h1]
  have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
  rw [h16, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bf16ToF32_finite_fields (b : UInt16)
    (hfin : (decode (fromBitsBF16 b)).isFinite = true) :
    bf16ToF32 b = b.toUInt32 <<< 16 ∧
    (fromBits32 (bf16ToF32 b)).sign = (fromBitsBF16 b).sign ∧
    (fromBits32 (bf16ToF32 b)).bexp = (fromBitsBF16 b).bexp ∧
    (fromBits32 (bf16ToF32 b)).frac = (fromBitsBF16 b).frac * 65536 := by
  have hnot := bf16_abs_le_inf_of_finite b hfin
  have heq : bf16ToF32 b = b.toUInt32 <<< 16 := by unfold bf16ToF32; simp [hnot]
  rw [heq]
  have hnat : (fromBits32 (b.toUInt32 <<< 16)).toNat = b.toNat * 65536 := bf16_shift16_toNat b
  refine ⟨rfl, ?_, ?_, ?_⟩
  · unfold Bits.sign; rw [hnat]
    show (b.toNat * 65536 / 2 ^ (8 + 23) % 2 == 1) = (b.toNat / 2 ^ (8 + 7) % 2 == 1)
    have hdiv : b.toNat * 65536 / 2 ^ (8 + 23) = b.toNat / 2 ^ (8 + 7) := by omega
    rw [hdiv]
  · unfold Bits.bexp; rw [hnat]
    show (b.toNat * 65536 / 2 ^ 23 % 2 ^ 8) = (b.toNat / 2 ^ 7 % 2 ^ 8)
    have hdiv : b.toNat * 65536 / 2 ^ 23 = b.toNat / 2 ^ 7 := by omega
    rw [hdiv]
  · unfold Bits.frac; rw [hnat]
    show (b.toNat * 65536) % 2 ^ 23 = (b.toNat % 2 ^ 7) * 65536
    omega

/-- **Finite preservation of `BF16 → F32` dequantization (`dequantBF16_finite_of_finite`):**
every finite `BF16` word dequantizes to a strictly finite, non-NaN, non-Inf `F32` word. -/
theorem dequantBF16_finite_of_finite (b : UInt16)
    (hfin : (decode (fromBitsBF16 b)).isFinite = true) :
    (fromBits32 (bf16ToF32 b)).isFinite = true ∧
    (fromBits32 (bf16ToF32 b)).isNaN = false ∧
    (fromBits32 (bf16ToF32 b)).isInf = false := by
  have ⟨_, _, hbe, _⟩ := bf16ToF32_finite_fields b hfin
  have hbne := bf16_bexp_ne_max_of_finite b hfin
  have hf32 : (fromBits32 (bf16ToF32 b)).isFinite = true := by
    unfold Bits.isFinite
    rw [IEEEFloat.decode_eq_decodeFields]; unfold IEEEFloat.decodeFields
    rw [hbe, show Format.binary32.maxBExp = Format.bfloat16.maxBExp from rfl]
    simp [hbne, Value.isFinite]
  exact ⟨hf32, Bits.isNaN_eq_false_of_isFinite hf32, Bits.isInf_eq_false_of_isFinite hf32⟩

/-- Exact rational preservation of `BF16 → F32` on every finite `BF16` input (zero rounding). -/
theorem dequantBF16_rat_eq (b : UInt16)
    (hfin : (decode (fromBitsBF16 b)).isFinite = true) :
    (decode (fromBits32 (bf16ToF32 b))).toRat? = (decode (fromBitsBF16 b)).toRat? := by
  have ⟨_, hs, hbe, hfr⟩ := bf16ToF32_finite_fields b hfin
  have hbne := bf16_bexp_ne_max_of_finite b hfin
  rw [IEEEFloat.decode_eq_decodeFields]
  unfold IEEEFloat.decodeFields
  rw [hbe, show Format.binary32.maxBExp = Format.bfloat16.maxBExp from rfl]
  simp only [hbne, ↓reduceIte, hs, hfr, Value.toRat?, Option.some.injEq]
  have hpow16 : ((65536 : Nat) : Rat) = (2 : Rat) ^ (16 : Int) := by decide
  by_cases h0 : (fromBitsBF16 b).bexp = 0
  · simp only [Value.sig, Value.qexp, h0, ↓reduceIte]
    rw [Rat.natCast_mul, hpow16, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]
    congr 1; congr 1; rw [← RatPow.two_zpow_add]; rfl
  · simp only [Value.sig, Value.qexp, h0, ↓reduceIte]
    have hsig : (2 ^ Format.binary32.fracBits + (fromBitsBF16 b).frac * 65536 : Nat) =
        (2 ^ Format.bfloat16.fracBits + (fromBitsBF16 b).frac) * 65536 := by
      show 2 ^ 23 + _ * 65536 = (2 ^ 7 + _) * 65536; omega
    rw [hsig, Rat.natCast_mul, hpow16, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]
    congr 1; congr 1; rw [← RatPow.two_zpow_add]; congr 1
    show (16 : Int) + (↑(max (fromBitsBF16 b).bexp 1) - 127 - 23) =
      ↑(max (fromBitsBF16 b).bexp 1) - 127 - 7
    omega

/-- `bf16ToF32` never emits a signaling NaN on ANY `UInt16` input (quiets input `sNaN`). -/
theorem dequantBF16_noSNaN (b : UInt16) : noSNaN (fromBits32 (bf16ToF32 b)) := by
  unfold noSNaN
  by_cases hgt : (b &&& 0x7FFF) > 0x7F80
  · unfold bf16ToF32; simp only [hgt, ↓reduceIte]
    have hnat : ((b.toUInt32 <<< 16) ||| 0x0040_0000).toNat =
        (b.toNat * 65536) ||| 0x0040_0000 := by rw [UInt32.toNat_or, bf16_shift16_toNat]; rfl
    have htb22 : (((b.toUInt32 <<< 16) ||| 0x0040_0000).toNat).testBit 22 = true := by
      rw [hnat, Nat.testBit_or, show (0x0040_0000 : Nat).testBit 22 = true from by decide, Bool.or_true]
    have hqbit : (fromBits32 ((b.toUInt32 <<< 16) ||| 0x0040_0000)).frac /
        Value.quietBit Format.binary32 % 2 = 1 := by
      show (((b.toUInt32 <<< 16) ||| 0x0040_0000).toNat % 2 ^ 23) / 2 ^ 22 % 2 = 1
      have htb := htb22
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod] at htb
      have hmod_div : (((b.toUInt32 <<< 16) ||| 0x0040_0000).toNat % 2 ^ 23) / 2 ^ 22 % 2 =
          (((b.toUInt32 <<< 16) ||| 0x0040_0000).toNat / 2 ^ 22) % 2 := by omega
      rw [hmod_div]; exact of_decide_eq_true (by simpa using htb)
    unfold Bits.isSNaN
    rw [IEEEFloat.decode_eq_decodeFields]; unfold IEEEFloat.decodeFields
    split
    · split
      · rfl
      · simp [Value.isSNaN, Value.cls, hqbit]
    · simp [Value.isSNaN, Value.cls]; split <;> (try split) <;> decide
  · unfold bf16ToF32; simp only [hgt, ↓reduceIte]
    have hle : (b &&& 0x7FFF).toNat ≤ 0x7F80 := by
      have hnot : ¬ (0x7F80 < (b &&& 0x7FFF).toNat) := fun h => hgt (UInt16.lt_iff_toNat_lt.mpr h)
      omega
    have hmod : (b &&& 0x7FFF).toNat = b.toNat % 32768 := by
      rw [UInt16.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 15
    rw [hmod] at hle
    have hnat : (fromBits32 (b.toUInt32 <<< 16)).toNat = b.toNat * 65536 := bf16_shift16_toNat b
    have hnotNaN : ¬ ((fromBits32 (b.toUInt32 <<< 16)).bexp = Format.binary32.maxBExp ∧
        (fromBits32 (b.toUInt32 <<< 16)).frac ≠ 0) := by
      rintro ⟨hbe, hfr⟩
      have hbe' : (b.toNat / 128) % 256 = 255 := by
        unfold Bits.bexp at hbe; rw [hnat] at hbe
        change (b.toNat * 65536 / 2 ^ 23) % 256 = 255 at hbe
        omega
      have hfr' : b.toNat % 128 ≠ 0 := by
        unfold Bits.frac at hfr; rw [hnat] at hfr
        intro h0; apply hfr; change (b.toNat * 65536) % 2 ^ 23 = 0; omega
      have hsplit : b.toNat % 32768 = ((b.toNat / 128) % 256) * 128 + b.toNat % 128 := by omega
      omega
    unfold Bits.isSNaN
    rw [IEEEFloat.decode_eq_decodeFields]; unfold IEEEFloat.decodeFields
    split
    · rename_i hbe
      have hfr0 : (fromBits32 (b.toUInt32 <<< 16)).frac = 0 :=
        Classical.byContradiction fun hne => hnotNaN ⟨hbe, hne⟩
      simp [hfr0, Value.isSNaN, Value.cls]
    · simp [Value.isSNaN, Value.cls]; split <;> (try split) <;> decide

/-- `f32ToBF16` matches `IEEEFloat.Spec.convert x86Policy .nearestEven .binary32 .bfloat16`
bit-for-bit on ALL `UInt32` inputs! -/
theorem f32ToBF16_eq_spec (x : UInt32) :
    fromBitsBF16 (f32ToBF16 x) =
      (IEEEFloat.Spec.convert x86Policy .nearestEven Format.binary32 Format.bfloat16 (fromBits32 x)).1 := by
  have hx64 : x.toUInt64 = (fromBits32 x).toNat.toUInt64 := by
    apply UInt64.toNat_inj.mp
    have hlt64 : x.toNat < 2 ^ 64 := Nat.lt_trans x.toBitVec.isLt (by decide)
    rw [UInt32.toNat_toUInt64]
    exact (Nat.mod_eq_of_lt hlt64).symm
  unfold fromBitsBF16 f32ToBF16 constsF32 constsBF16
  rw [hx64]
  have h := X86Float.Fast.convertU_eq good_f32 good_bf16 .nearestEven (fromBits32 x)
  rw [IEEEFloat.Ref.convert_eq_spec] at h
  have h1 := congrArg Prod.fst h
  dsimp only at h1
  rw [← h1]
  apply BitVec.eq_of_toNat_eq
  have hto16 : ((X86Float.Fast.convertU Format.binary32 Format.bfloat16 (IEEEFloat.Fast.Consts.of Format.binary32)
      (IEEEFloat.Fast.Consts.of Format.bfloat16) .nearestEven (fromBits32 x).toNat.toUInt64).1.toUInt16).toBitVec.toNat =
      (X86Float.Fast.convertU Format.binary32 Format.bfloat16 (IEEEFloat.Fast.Consts.of Format.binary32)
      (IEEEFloat.Fast.Consts.of Format.bfloat16) .nearestEven (fromBits32 x).toNat.toUInt64).1.toNat % 65536 :=
    UInt64.toNat_toUInt16 _
  rw [hto16]; rfl

/-- Exact lossless round-trip: every finite `BF16` value survives `bf16ToF32` → `f32ToBF16`
bit-for-bit (preserving signed zero `-0.0`, normals, and subnormals)! -/
theorem f32ToBF16_bf16ToF32_id (b : UInt16)
    (hfin : (decode (fromBitsBF16 b)).isFinite = true) :
    f32ToBF16 (bf16ToF32 b) = b := by
  apply UInt16.toBitVec_inj.mp
  change fromBitsBF16 (f32ToBF16 (bf16ToF32 b)) = fromBitsBF16 b
  rw [f32ToBF16_eq_spec, X86Float.SSE.convert_eq_cases]
  have hf32 := (dequantBF16_finite_of_finite b hfin).1
  have hrat := dequantBF16_rat_eq b hfin
  have ⟨_, hs, _, _⟩ := bf16ToF32_finite_fields b hfin
  unfold Bits.isFinite at hf32
  cases hd : decode (fromBits32 (bf16ToF32 b)) with
  | nan _ _ => simp [hd, Value.isFinite] at hf32
  | inf _ => simp [hd, Value.isFinite] at hf32
  | finite sa ba ma =>
    dsimp only
    have hratEq : (Value.finite sa ba ma : Value Format.binary32).rat =
        (decode (fromBitsBF16 b)).rat := by unfold Value.rat; rw [← hd, hrat]
    have hsignEq : sa = (decode (fromBitsBF16 b)).sign := by
      have h1 : (decode (fromBits32 (bf16ToF32 b))).sign = (fromBits32 (bf16ToF32 b)).sign := by
        rw [IEEEFloat.decode_eq_decodeFields]; unfold IEEEFloat.decodeFields; split <;> (try split) <;> rfl
      have h2 : (decode (fromBitsBF16 b)).sign = (fromBitsBF16 b).sign := by
        rw [IEEEFloat.decode_eq_decodeFields]; unfold IEEEFloat.decodeFields; split <;> (try split) <;> rfl
      rw [← h1, hd] at hs; rw [h2, ← hs]; rfl
    unfold IEEEFloat.Spec.finite
    rw [hratEq]
    by_cases hrz : (decode (fromBitsBF16 b)).rat = 0
    · rw [ite_eq_left hrz]
      have hv := decode_valid (fromBitsBF16 b)
      generalize hdb : decode (fromBitsBF16 b) = vb at hfin hrz hsignEq hv
      cases vb with
      | nan _ _ => simp [Value.isFinite] at hfin
      | inf _ => simp [Value.isFinite] at hfin
      | finite sb bb mb =>
        have hsig : (Value.finite sb bb mb : Value Format.bfloat16).sig = 0 := by
          unfold Value.rat at hrz
          simp only [Value.toRat?, Option.getD_some, Rat.mul_assoc] at hrz
          rcases Nat.eq_zero_or_pos (Value.finite sb bb mb : Value Format.bfloat16).sig with h0 | hpos
          · exact h0
          · exfalso
            have hpos_r := Grid.natMul_pow_pos hpos (Value.finite sb bb mb : Value Format.bfloat16).qexp
            cases sb
            · simp only [Value.signRat, Bool.false_eq_true, ↓reduceIte, Rat.one_mul] at hrz
              rw [hrz] at hpos_r; exact Rat.lt_irrefl hpos_r
            · simp only [Value.signRat, ↓reduceIte] at hrz
              have : ((Value.finite true bb mb : Value Format.bfloat16).sig : Rat) *
                  2 ^ (Value.finite true bb mb : Value Format.bfloat16).qexp = 0 := by grind
              rw [this] at hpos_r; exact Rat.lt_irrefl hpos_r
        obtain ⟨rfl, rfl⟩ := Value.toRat?_sig_eq Format.bfloat16_wf hv hsig
        have hs' : sa = sb := hsignEq
        rw [hs']
        change encode (Value.finite sb 0 0 : Value Format.bfloat16) = fromBitsBF16 b
        rw [← hdb, encode_decode]
    · rw [ite_eq_right hrz]
      have hrr := roundBits_rat Format.bfloat16_wf .nearestEven (fromBitsBF16 b) hfin hrz
      rw [hrr]

/-- Dequantize an entire `TensorBF16` deterministically into a `TensorF32` (same shape). -/
def dequantTensorBF16 (t : TensorBF16) : TensorF32 :=
  ⟨t.shape, t.data.map bf16ToF32, by rw [Array.size_map, t.hSize]⟩

/-! ## `FP8 E4M3FN → F32 / Int64` Deterministic Conversions -/

/-- Exact `2^9`-scaled integer value of an OCP `FP8 E4M3FN` byte (`none` on `0x7F`/`0xFF`). -/
@[inline] def fp8ToScaledInt? (b : UInt8) : Option Int :=
  E4M3FN.toIntScaled? b.toBitVec

/-- Exact `2^9`-scaled signed 64-bit integer of an OCP `FP8 E4M3FN` byte (`none` on `0x7F`/`0xFF`). -/
@[inline] def fp8ToScaledInt64? (b : UInt8) : Option (BitVec 64) :=
  (E4M3FN.toIntScaled? b.toBitVec).map (BitVec.ofInt 64)

theorem fp8ToScaledInt64?_exact (b : UInt8) (k : Int) (h : fp8ToScaledInt? b = some k) :
    ∃ v : BitVec 64, fp8ToScaledInt64? b = some v ∧ v.toInt = k ∧
      -229376 ≤ k ∧ k ≤ 229376 := by
  have hb := E4M3FN.toIntScaled?_bound b.toBitVec k h
  refine ⟨BitVec.ofInt 64 k, ?_, QuireI64.toInt_ofInt_eq (by omega) (by omega), hb.1, hb.2⟩
  unfold fp8ToScaledInt64?; unfold fp8ToScaledInt? at h; rw [h]; rfl

/-- Exact deterministic `FP8 E4M3FN → F32` conversion (zero rounding error on all 254 finite
codes; maps `0x7F` and `0xFF` NaNs to canonical `+qNaN` `0x7FC0_0000`). -/
def fp8ToF32 (b : UInt8) : UInt32 :=
  if (b &&& 0x7F) == 0x7F then
    f32CanonicalQNaN
  else
    let signBit : UInt32 := if (b &&& 0x80) != 0 then 0x8000_0000 else 0
    let e : UInt32 := ((b >>> 3) &&& 0x0F).toUInt32
    let m : UInt32 := (b &&& 0x07).toUInt32
    if e == 0 then
      let subMag : UInt32 :=
        match m.toNat with
        | 0 => 0
        | 1 => (118 : UInt32) <<< 23
        | 2 => (119 : UInt32) <<< 23
        | 3 => ((119 : UInt32) <<< 23) + 0x0040_0000
        | 4 => (120 : UInt32) <<< 23
        | 5 => ((120 : UInt32) <<< 23) + 0x0020_0000
        | 6 => ((120 : UInt32) <<< 23) + 0x0040_0000
        | _ => ((120 : UInt32) <<< 23) + 0x0060_0000
      signBit + subMag
    else
      signBit + ((e + 120) <<< 23) + (m <<< 20)

/-- Fail-closed `FP8 E4M3FN → Option F32`: returns `none` on `0x7F`/`0xFF` NaN. -/
@[inline] def fp8ToF32? (b : UInt8) : Option UInt32 :=
  if (b &&& 0x7F) == 0x7F then none else some (fp8ToF32 b)

private theorem fp8_isNaN_iff (b : UInt8) :
    E4M3FN.isNaN b.toBitVec = ((b &&& 0x7F) == 0x7F) := by
  unfold E4M3FN.isNaN
  cases h : (b &&& 0x7F) == 0x7F
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro heq; apply h; apply UInt8.toNat_inj.mp
    have h1 := congrArg BitVec.toNat heq; simpa [UInt8.toNat_and] using h1
  · simp only [beq_iff_eq] at h ⊢
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg UInt8.toNat h; simpa [UInt8.toNat_and] using h1

private theorem fp8_b_decomp (b : UInt8) :
    let s := (b &&& 0x80) != 0
    let e := (((b >>> 3) &&& 0x0F).toUInt32).toNat
    let m := ((b &&& 0x07).toUInt32).toNat
    s = E4M3FN.signOf b.toBitVec ∧
    e = E4M3FN.bexpOf b.toBitVec ∧
    m = E4M3FN.fracOf b.toBitVec ∧
    e < 16 ∧ m < 8 := by
  have hblt : b.toNat < 256 := b.toBitVec.isLt
  have he : (((b >>> 3) &&& 0x0F).toUInt32).toNat = E4M3FN.bexpOf b.toBitVec := by
    rw [UInt8.toNat_toUInt32, UInt8.toNat_and, UInt8.toNat_shiftRight]
    rfl
  have hm : ((b &&& 0x07).toUInt32).toNat = E4M3FN.fracOf b.toBitVec := by
    rw [UInt8.toNat_toUInt32, UInt8.toNat_and]
    rfl
  have hs : ((b &&& 0x80) != 0) = E4M3FN.signOf b.toBitVec := by
    unfold E4M3FN.signOf
    rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
        Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    have h80 : (b &&& 0x80).toNat = (b.toNat / 128) * 128 := by
      rw [UInt8.toNat_and]
      have h1 : b.toNat &&& ((2 ^ 1 - 1) * 2 ^ 7) = ((b.toNat / 2 ^ 7) % 2 ^ 1) * 2 ^ 7 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, ← Nat.shiftLeft_eq (2 ^ 1 - 1) 7,
            ← Nat.shiftLeft_eq ((b.toNat / 2 ^ 7) % 2 ^ 1) 7,
            Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
        by_cases h7 : 7 ≤ i
        · simp only [decide_eq_true h7, Bool.true_and, Nat.testBit_two_pow_sub_one,
            Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
          by_cases h1' : i - 7 < 1
          · simp [h1', show 7 + (i - 7) = i by omega]
          · simp [h1']
        · simp [h7]
      have hmod : (b.toNat / 128) % 2 = b.toNat / 128 := Nat.mod_eq_of_lt (by omega)
      simpa [hmod] using h1
    cases hne : (b &&& 0x80) != 0
    · simp only [bne_eq_false_iff_eq] at hne
      have h0 : (b &&& 0x80).toNat = 0 := congrArg UInt8.toNat hne
      rw [h80] at h0
      have hd0 : b.toNat / 128 = 0 := by omega
      simp [hd0]
    · simp only [bne_iff_ne] at hne
      have hnz : (b &&& 0x80).toNat ≠ 0 := fun h0 => hne (UInt8.toNat_inj.mp h0)
      rw [h80] at hnz
      have hd1 : b.toNat / 128 = 1 := by omega
      simp [hd1]
  exact ⟨hs, he, hm, he ▸ E4M3FN.bexpOf_lt b.toBitVec, hm ▸ E4M3FN.fracOf_lt b.toBitVec⟩

private theorem f32_add_sign_fields (s : Bool) (be m : Nat) (hbe : be < 255) (hm : m < 2 ^ 23) :
    let u : UInt32 := (if s then 0x8000_0000 else 0) + UInt32.ofNat (be * 2 ^ 23 + m)
    (fromBits32 u).isFinite = true ∧
    (fromBits32 u).isNaN = false ∧
    decode (fromBits32 u) = .finite s be m := by
  let u : UInt32 := (if s then 0x8000_0000 else 0) + UInt32.ofNat (be * 2 ^ 23 + m)
  have hnat : (fromBits32 u).toNat = (if s then 2 ^ 31 else 0) + be * 2 ^ 23 + m := by
    show u.toNat = _
    unfold u
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true, UInt32.toNat_add, UInt32.toNat_ofNat']
    · have h0 : (0 : UInt32).toNat = 0 := rfl
      rw [h0, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · have h8 : (0x8000_0000 : UInt32).toNat = 2 ^ 31 := rfl
      rw [h8, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hs : (fromBits32 u).sign = s := by
    unfold Bits.sign; rw [hnat]
    change (((if s then 2 ^ 31 else 0) + be * 2 ^ 23 + m) / 2 ^ 31 % 2 == 1) = s
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true]
    · have : (0 + be * 2 ^ 23 + m) / 2 ^ 31 % 2 = 0 := by omega
      rw [this]; rfl
    · have : (2 ^ 31 + be * 2 ^ 23 + m) / 2 ^ 31 % 2 = 1 := by omega
      rw [this]; rfl
  have hb : (fromBits32 u).bexp = be := by
    unfold Bits.bexp; rw [hnat]
    show ((if s then 2 ^ 31 else 0) + be * 2 ^ 23 + m) / 2 ^ 23 % 256 = be
    cases s <;> simp <;> omega
  have hf : (fromBits32 u).frac = m := by
    unfold Bits.frac; rw [hnat]
    show ((if s then 2 ^ 31 else 0) + be * 2 ^ 23 + m) % 2 ^ 23 = m
    cases s <;> simp <;> omega
  have hdec : decode (fromBits32 u) = .finite s be m := by
    rw [IEEEFloat.decode_eq_decodeFields]; unfold IEEEFloat.decodeFields
    rw [hs, hb, hf]
    have hne : be ≠ Format.binary32.maxBExp := by have : Format.binary32.maxBExp = 255 := rfl; omega
    simp [hne]
  have hfin : (fromBits32 u).isFinite = true := by unfold Bits.isFinite; rw [hdec]; rfl
  exact ⟨hfin, Bits.isNaN_eq_false_of_isFinite hfin, hdec⟩

private theorem fp8ToF32_spec (b : UInt8) :
    (E4M3FN.isFinite b.toBitVec = true →
      (fromBits32 (fp8ToF32 b)).isFinite = true ∧ (fromBits32 (fp8ToF32 b)).isNaN = false) ∧
    (fromBits32 (fp8ToF32 b)).toRat? = E4M3FN.toRat? b.toBitVec := by
  by_cases hnan : (b &&& 0x7F) == 0x7F
  · have hnan' : E4M3FN.isNaN b.toBitVec = true := by rw [fp8_isNaN_iff]; exact hnan
    have hfinF : E4M3FN.isFinite b.toBitVec = false := by unfold E4M3FN.isFinite; simp [hnan']
    refine ⟨(fun h => by rw [hfinF] at h; cases h), ?_⟩
    have hf32 : fp8ToF32 b = f32CanonicalQNaN := by unfold fp8ToF32; simp [hnan]
    rw [hf32]
    have hl : (fromBits32 f32CanonicalQNaN).toRat? = none := by decide
    have hr : E4M3FN.toRat? b.toBitVec = none := by
      unfold E4M3FN.toRat? E4M3FN.toIntScaled? E4M3FN.decode
      have hblt : b.toNat < 256 := b.toBitVec.isLt
      have h7f : (b &&& 0x7F).toNat = 127 := congrArg UInt8.toNat (eq_of_beq hnan)
      rw [UInt8.toNat_and] at h7f
      have hmod : b.toNat % 128 = 127 := by
        have := Nat.and_two_pow_sub_one_eq_mod b.toNat 7; simpa using this.symm.trans h7f
      have he15 : E4M3FN.bexpOf b.toBitVec = 15 := by
        unfold E4M3FN.bexpOf
        rw [Nat.shiftRight_eq_div_pow, show (0xF : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        change (b.toNat / 8) % 16 = 15; omega
      have hm7 : E4M3FN.fracOf b.toBitVec = 7 := by
        unfold E4M3FN.fracOf
        rw [show (0x7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        change b.toNat % 8 = 7; omega
      simp [he15, hm7]
    rw [hl, hr]
  · have hnotnan : ¬ (E4M3FN.bexpOf b.toBitVec = 15 ∧ E4M3FN.fracOf b.toBitVec = 7) := by
      rintro ⟨he15, hm7⟩
      apply hnan; rw [beq_iff_eq]; apply UInt8.toNat_inj.mp
      have hblt : b.toNat < 256 := b.toBitVec.isLt
      have he' : (b.toNat / 8) % 16 = 15 := by
        unfold E4M3FN.bexpOf at he15
        rw [Nat.shiftRight_eq_div_pow, show (0xF : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at he15
        exact he15
      have hm' : b.toNat % 8 = 7 := by
        unfold E4M3FN.fracOf at hm7
        rw [show (0x7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at hm7
        exact hm7
      rw [UInt8.toNat_and, show (0x7F : UInt8).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    have ⟨hs, he, hm, he_lt, hm_lt⟩ := fp8_b_decomp b
    have htoRat_e4 : E4M3FN.toRat? b.toBitVec =
        some (Value.signRat (E4M3FN.signOf b.toBitVec) *
          ((if E4M3FN.bexpOf b.toBitVec = 0 then E4M3FN.fracOf b.toBitVec
            else (8 + E4M3FN.fracOf b.toBitVec) * 2 ^ (E4M3FN.bexpOf b.toBitVec - 1) : Nat) : Rat) *
          (2 : Rat) ^ (-9 : Int)) := by
      unfold E4M3FN.toRat? E4M3FN.toIntScaled? E4M3FN.decode
      rw [dite_eq_right hnotnan]
      dsimp only [Bind.bind, Option.bind, Option.map, pure]
      congr 1
      have hinv512 : (512 : Rat)⁻¹ = (2 : Rat) ^ (-9 : Int) := by
        change ((512 : Nat) : Rat)⁻¹ = ((2 : Rat) ^ (9 : Nat))⁻¹; congr 1
      rw [Rat.div_def, hinv512]
      cases E4M3FN.signOf b.toBitVec
      · simp [Value.signRat, Rat.intCast_natCast]
      · simp only [Value.signRat, ↓reduceIte, Rat.intCast_neg, Rat.intCast_natCast]; grind
    have hfp8_unfold : fp8ToF32 b =
        let signBit : UInt32 := if (b &&& 0x80) != 0 then 0x8000_0000 else 0
        let e : UInt32 := ((b >>> 3) &&& 0x0F).toUInt32
        let m : UInt32 := (b &&& 0x07).toUInt32
        if e == 0 then
          let subMag : UInt32 :=
            match m.toNat with
            | 0 => 0
            | 1 => (118 : UInt32) <<< 23
            | 2 => (119 : UInt32) <<< 23
            | 3 => ((119 : UInt32) <<< 23) + 0x0040_0000
            | 4 => (120 : UInt32) <<< 23
            | 5 => ((120 : UInt32) <<< 23) + 0x0020_0000
            | 6 => ((120 : UInt32) <<< 23) + 0x0040_0000
            | _ => ((120 : UInt32) <<< 23) + 0x0060_0000
          signBit + subMag
        else
          signBit + ((e + 120) <<< 23) + (m <<< 20) := by
      unfold fp8ToF32; simp [hnan]
    have hpow_rat : ∀ (be m : Nat) (s : Bool) (hbe : be < 255) (hm' : m < 2 ^ 23)
        (k : Nat) (q : Int),
        ((Value.finite s be m : Value Format.binary32).sig : Rat) *
          (2 : Rat) ^ (Value.finite s be m : Value Format.binary32).qexp = (k : Rat) * (2 : Rat) ^ q →
        (decode (fromBits32 ((if s then 0x8000_0000 else 0) + UInt32.ofNat (be * 2 ^ 23 + m)))).toRat? =
          some (Value.signRat s * (k : Rat) * (2 : Rat) ^ q) := by
      intro be m s hbe hm' k q hval
      have ⟨_, _, hdec⟩ := f32_add_sign_fields s be m hbe hm'
      rw [hdec, Value.toRat?_finite, Rat.mul_assoc, hval, ← Rat.mul_assoc]
    rw [hfp8_unfold]; dsimp only
    by_cases he0 : ((b >>> 3) &&& 0x0F).toUInt32 == 0
    · have hez : E4M3FN.bexpOf b.toBitVec = 0 := by rw [← he]; exact congrArg UInt32.toNat (eq_of_beq he0)
      simp only [he0, ↓reduceIte]
      rw [htoRat_e4, hs, hez, ← hm]; simp only [↓reduceIte]
      have hsub : ∀ (s : Bool) (m : Nat), m < 8 →
          let subMag : UInt32 :=
            match m with
            | 0 => 0
            | 1 => (118 : UInt32) <<< 23
            | 2 => (119 : UInt32) <<< 23
            | 3 => ((119 : UInt32) <<< 23) + 0x0040_0000
            | 4 => (120 : UInt32) <<< 23
            | 5 => ((120 : UInt32) <<< 23) + 0x0020_0000
            | 6 => ((120 : UInt32) <<< 23) + 0x0040_0000
            | _ => ((120 : UInt32) <<< 23) + 0x0060_0000
          let u := (if s then (0x8000_0000 : UInt32) else 0) + subMag
          (fromBits32 u).isFinite = true ∧ (fromBits32 u).isNaN = false ∧
          (fromBits32 u).toRat? = some (Value.signRat s * (m : Rat) * (2 : Rat) ^ (-9 : Int)) := by
        intro s m hmlt
        have hcase : ∀ (be fr : Nat) (hbe : be < 255) (hfr : fr < 2 ^ 23) (shift : Nat) (q : Int),
            (Value.finite s be fr : Value Format.binary32).sig = m * 2 ^ shift →
            (Value.finite s be fr : Value Format.binary32).qexp = q →
            (shift : Int) + q = (-9 : Int) →
            let u := (if s then (0x8000_0000 : UInt32) else 0) + UInt32.ofNat (be * 2 ^ 23 + fr)
            (fromBits32 u).isFinite = true ∧ (fromBits32 u).isNaN = false ∧
            (fromBits32 u).toRat? = some (Value.signRat s * (m : Rat) * (2 : Rat) ^ (-9 : Int)) := by
          intro be fr hbe hfr shift q hsig hqe hsum
          have ⟨hf, hn, hdec⟩ := f32_add_sign_fields s be fr hbe hfr
          refine ⟨hf, hn, ?_⟩
          unfold Bits.toRat?; rw [hdec, Value.toRat?_finite, hsig, hqe, Rat.natCast_mul,
            RatPow.natCast_two_pow, Rat.mul_assoc, Rat.mul_assoc, ← RatPow.two_zpow_add, hsum, ← Rat.mul_assoc]
        match m with
        | 0 =>
          have h0 : let u := (if s then (0x8000_0000 : UInt32) else 0) + UInt32.ofNat (0 * 2 ^ 23 + 0)
              (fromBits32 u).isFinite = true ∧ (fromBits32 u).isNaN = false ∧
              (fromBits32 u).toRat? = some (Value.signRat s * (0 : Rat) * (2 : Rat) ^ (-9 : Int)) := by
            have ⟨hf, hn, hdec⟩ := f32_add_sign_fields s 0 0 (by decide) (by decide)
            refine ⟨hf, hn, ?_⟩
            unfold Bits.toRat?; rw [hdec, Value.toRat?_finite]; simp [Value.sig]
          exact h0
        | 1 => exact hcase 118 0 (by decide) (by decide) 23 (-32) rfl rfl (by decide)
        | 2 => exact hcase 119 0 (by decide) (by decide) 22 (-31) rfl rfl (by decide)
        | 3 => exact hcase 119 0x0040_0000 (by decide) (by decide) 22 (-31) rfl rfl (by decide)
        | 4 => exact hcase 120 0 (by decide) (by decide) 21 (-30) rfl rfl (by decide)
        | 5 => exact hcase 120 0x0020_0000 (by decide) (by decide) 21 (-30) rfl rfl (by decide)
        | 6 => exact hcase 120 0x0040_0000 (by decide) (by decide) 21 (-30) rfl rfl (by decide)
        | 7 => exact hcase 120 0x0060_0000 (by decide) (by decide) 21 (-30) rfl rfl (by decide)
        | n + 8 => omega
      have hres := hsub (E4M3FN.signOf b.toBitVec) ((b &&& 0x07).toUInt32).toNat hm_lt
      exact ⟨fun _ => ⟨hres.1, hres.2.1⟩, hres.2.2⟩
    · have henz : E4M3FN.bexpOf b.toBitVec ≠ 0 := by
        intro h0; apply he0; rw [beq_iff_eq]; apply UInt32.toNat_inj.mp; rw [he]; exact h0
      simp only [he0, Bool.false_eq_true, ↓reduceIte]
      have hbe_lt : (((b >>> 3) &&& 0x0F).toUInt32).toNat + 120 < 255 := by omega
      have hfr_lt : ((b &&& 0x07).toUInt32).toNat * 2 ^ 20 < 2 ^ 23 := by omega
      have hmag_eq : ((((b >>> 3) &&& 0x0F).toUInt32 + 120) <<< 23) + ((b &&& 0x07).toUInt32 <<< 20) =
          UInt32.ofNat (((((b >>> 3) &&& 0x0F).toUInt32).toNat + 120) * 2 ^ 23 +
            ((b &&& 0x07).toUInt32).toNat * 2 ^ 20) := by
        apply UInt32.toNat_inj.mp
        simp only [UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat', Nat.shiftLeft_eq]
        have h120 : (120 : UInt32).toNat = 120 := rfl
        have h23 : (23 : UInt32).toNat % 32 = 23 := rfl
        have h20 : (20 : UInt32).toNat % 32 = 20 := rfl
        rw [h120, h23, h20]
        omega
      rw [UInt32.add_assoc, hmag_eq, hs]
      have ⟨hf, hn, hdec⟩ := f32_add_sign_fields (E4M3FN.signOf b.toBitVec)
        ((((b >>> 3) &&& 0x0F).toUInt32).toNat + 120) (((b &&& 0x07).toUInt32).toNat * 2 ^ 20)
        hbe_lt hfr_lt
      refine ⟨fun _ => ⟨hf, hn⟩, ?_⟩
      rw [htoRat_e4, ← he, ← hm]
      have he_nz' : (((b >>> 3) &&& 0x0F).toUInt32).toNat ≠ 0 := by rw [he]; exact henz
      simp only [he_nz', ↓reduceIte]
      unfold Bits.toRat?; rw [hdec, Value.toRat?_finite]
      congr 1
      have hbe_nz : (((b >>> 3) &&& 0x0F).toUInt32).toNat + 120 ≠ 0 := by omega
      rw [Value.sig_finite_pos _ _ hbe_nz, Value.qexp_finite_pos _ _ hbe_nz]
      have hfb : Format.binary32.fracBits = 23 := rfl
      have hbias : Format.binary32.bias = 127 := rfl
      rw [hfb, hbias]
      have hsig_eq : 2 ^ 23 + ((b &&& 0x07).toUInt32).toNat * 2 ^ 20 =
          (8 + ((b &&& 0x07).toUInt32).toNat) * 2 ^ 20 := by omega
      rw [hsig_eq, Rat.natCast_mul, Rat.natCast_mul, RatPow.natCast_two_pow, RatPow.natCast_two_pow,
          Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc,
          ← RatPow.two_zpow_add, ← RatPow.two_zpow_add]
      exact congrArg (fun z : Int =>
        Value.signRat (E4M3FN.signOf b.toBitVec) *
          (((8 + ((b &&& 0x07).toUInt32).toNat : Nat) : Rat) * (2 : Rat) ^ z)) (by omega)

theorem fp8ToF32_finite_of_finite (b : UInt8) (hfin : E4M3FN.isFinite b.toBitVec = true) :
    (fromBits32 (fp8ToF32 b)).isFinite = true ∧ (fromBits32 (fp8ToF32 b)).isNaN = false :=
  (fp8ToF32_spec b).1 hfin

theorem fp8ToF32_nan_of_nan (b : UInt8) (hnan : E4M3FN.isNaN b.toBitVec = true) :
    fp8ToF32 b = f32CanonicalQNaN := by
  rw [fp8_isNaN_iff] at hnan; unfold fp8ToF32; simp [hnan]

/-- Exact rational equality between `fp8ToF32 b` and `IxFP.Spec.E4M3FN.toRat? b` for ALL 256 bytes! -/
theorem fp8ToF32_toRat_eq (b : UInt8) :
    (fromBits32 (fp8ToF32 b)).toRat? = E4M3FN.toRat? b.toBitVec :=
  (fp8ToF32_spec b).2

theorem fp8ToF32?_rejects_nan : fp8ToF32? 0x7F = none ∧ fp8ToF32? 0xFF = none := by decide

/-! ## `INT8 → Int32 / F32` Deterministic Conversions -/

/-- Exact signed integer value of a two's-complement `INT8` byte in `[-128, 127]`. -/
@[inline] def i8ToInt (b : UInt8) : Int := b.toBitVec.toInt

/-- Sign-extend an `INT8` byte to a 32-bit two's-complement `BitVec 32` (`Int32`). -/
@[inline] def i8ToInt32 (b : UInt8) : BitVec 32 := BitVec.ofInt 32 (i8ToInt b)

/-- Exact conversion from signed `INT8` to IEEE-754 `F32` (all 256 values exact). -/
@[inline] def i8ToF32 (b : UInt8) : UInt32 := (ofInt32 (i8ToInt b)).1

theorem i8ToInt_bounds (b : UInt8) : -128 ≤ i8ToInt b ∧ i8ToInt b ≤ 127 := by
  have h1 := b.toBitVec.le_toInt; have h2 := b.toBitVec.toInt_lt; unfold i8ToInt; omega

theorem i8ToInt32_toInt (b : UInt8) : (i8ToInt32 b).toInt = i8ToInt b := by
  have ⟨h1, h2⟩ := i8ToInt_bounds b
  exact QuireI32.toInt_ofInt_eq (by omega) (by omega)

theorem ofInt32_eq_spec (n : Int) :
    fromBits32 (ofInt32 n).1 = (IEEEFloat.Spec.ofInt x86Policy Format.binary32 .nearestEven n).1 := by
  unfold ofInt32 constsF32
  have h := X86Float.Fast.ofIntU_eq good_f32 .nearestEven n
  rw [IEEEFloat.Ref.ofInt_eq_spec] at h
  have h1 := congrArg Prod.fst h
  dsimp only at h1; rw [← h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact UInt64.toNat_toUInt32 _

/-- Every signed `INT8` converts losslessly to a strictly finite, non-NaN `F32` with exact
rational value `(i8ToInt b : Rat)`. -/
theorem i8ToF32_exact (b : UInt8) :
    (fromBits32 (i8ToF32 b)).isFinite = true ∧
    (fromBits32 (i8ToF32 b)).isNaN = false ∧
    (fromBits32 (i8ToF32 b)).toRat? = some (i8ToInt b : Rat) := by
  have ⟨hlo, hhi⟩ := i8ToInt_bounds b
  have hrep : Representable Format.binary32 (i8ToInt b : Rat) :=
    representable_int_of_natAbs_le_two_pow Format.binary32_wf (by decide)
      (show (i8ToInt b).natAbs ≤ 2 ^ 24 by omega)
  unfold i8ToF32
  rw [ofInt32_eq_spec, X86Float.SSE.ofInt_eq_finite]
  unfold IEEEFloat.Spec.finite
  by_cases hz : (i8ToInt b : Rat) = 0
  · rw [ite_eq_left hz]
    refine ⟨by decide, by decide, ?_⟩
    rw [hz]; unfold Bits.toRat?
    have hd : decode (encode (Value.zero false : Value Format.binary32)) = Value.zero false :=
      decode_encode (by decide)
    rw [hd]; unfold Value.zero Value.toRat? Value.sig; simp
  · rw [ite_eq_right hz]
    obtain ⟨be, m, h1, hv, h3, -⟩ := round_of_representable Format.binary32_wf .nearestEven hrep hz
    rw [roundBits_def]; dsimp only
    have hdec : decode (encode (round Format.binary32 .nearestEven (i8ToInt b : Rat)).1) =
        (round Format.binary32 .nearestEven (i8ToInt b : Rat)).1 := by rw [h1]; exact decode_encode hv
    have hfin : (encode (round Format.binary32 .nearestEven (i8ToInt b : Rat)).1).isFinite = true := by
      unfold Bits.isFinite; rw [hdec, h1]; rfl
    exact ⟨hfin, Bits.isNaN_eq_false_of_isFinite hfin, by unfold Bits.toRat?; rw [hdec, h3]⟩

theorem i8ToF32_finite (b : UInt8) :
    (fromBits32 (i8ToF32 b)).isFinite = true ∧ (fromBits32 (i8ToF32 b)).isNaN = false :=
  let h := i8ToF32_exact b; ⟨h.1, h.2.1⟩

theorem i8ToF32_toRat_eq (b : UInt8) :
    (fromBits32 (i8ToF32 b)).toRat? = some (i8ToInt b : Rat) :=
  (i8ToF32_exact b).2.2

/-! ## `MX_E8M0` Block Scaling (`0xFF` Rejected Fail-Closed!) -/

/-- Exact fail-closed conversion from OCP `MX_E8M0` scale byte to `F32`:
* `0xFF` → `none` (fail-closed NaN rejection!)
* `0x00` → `some 0x0040_0000` (`2^(-127)`, exact `F32` subnormal!)
* `1..254` → `some (scale <<< 23)` (`2^(scale - 127)`, exact `F32` power of 2!). -/
@[inline] def mxE8M0ToF32? (scale : UInt8) : Option UInt32 :=
  if scale == 0xFF then none
  else if scale == 0x00 then some 0x0040_0000
  else some (scale.toUInt32 <<< 23)

theorem mxE8M0ToF32?_rejects_0xFF : mxE8M0ToF32? 0xFF = none := rfl

private theorem mxE8M0_shift23_fields (s : UInt8) (hlt255 : s.toNat < 255) :
    (fromBits32 (s.toUInt32 <<< 23)).sign = false ∧
    (fromBits32 (s.toUInt32 <<< 23)).bexp = s.toNat ∧
    (fromBits32 (s.toUInt32 <<< 23)).frac = 0 := by
  have hnat : (fromBits32 (s.toUInt32 <<< 23)).toNat = s.toNat * 2 ^ 23 := by
    show (s.toUInt32 <<< 23).toNat = s.toNat * 2 ^ 23
    rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
        show (23 : UInt32).toNat % 32 = 23 from rfl, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold Bits.sign; rw [hnat]
    show (s.toNat * 2 ^ 23 / 2 ^ (8 + 23) % 2 == 1) = false
    rw [show s.toNat * 2 ^ 23 / 2 ^ (8 + 23) = 0 by omega]; rfl
  · unfold Bits.bexp; rw [hnat]
    show (s.toNat * 2 ^ 23 / 2 ^ 23 % 2 ^ 8) = s.toNat; omega
  · unfold Bits.frac; rw [hnat]
    show (s.toNat * 2 ^ 23) % 2 ^ 23 = 0; omega

theorem mxE8M0ToF32?_finite (s : UInt8) (u : UInt32) (h : mxE8M0ToF32? s = some u) :
    (fromBits32 u).isFinite = true ∧ (fromBits32 u).isNaN = false := by
  unfold mxE8M0ToF32? at h
  by_cases hff : s == 0xFF
  · simp [hff] at h
  · simp only [hff, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h0 : s == 0x00
    · simp only [h0, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨by decide, by decide⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hlt256 : s.toNat < 256 := s.toBitVec.isLt
      have hne255 : s.toNat ≠ 255 := fun heq => hff (beq_iff_eq.mpr (UInt8.toNat_inj.mp heq))
      have ⟨_, hbe, _⟩ := mxE8M0_shift23_fields s (by omega)
      have hfin : (fromBits32 (s.toUInt32 <<< 23)).isFinite = true := by
        unfold Bits.isFinite
        rw [IEEEFloat.decode_eq_decodeFields]; unfold IEEEFloat.decodeFields
        rw [hbe]; simp [show s.toNat ≠ Format.binary32.maxBExp from hne255, Value.isFinite]
      exact ⟨hfin, Bits.isNaN_eq_false_of_isFinite hfin⟩

theorem mxE8M0ToF32?_toRat_eq (s : UInt8) :
    (mxE8M0ToF32? s).bind (fun u => (fromBits32 u).toRat?) = E8M0.toRat? s.toBitVec := by
  by_cases hff : s == 0xFF
  · have hs : s = 0xFF := eq_of_beq hff; subst hs; decide
  · by_cases h0 : s == 0x00
    · have hs : s = 0x00 := eq_of_beq h0; subst hs
      unfold mxE8M0ToF32? E8M0.toRat? E8M0.decode
      have hsub : (fromBits32 0x0040_0000).toRat? = some ((2 : Rat) ^ (-127 : Int)) := by
        unfold Bits.toRat?
        have hd : decode (fromBits32 0x0040_0000) = .finite false 0 (2 ^ 22) := by decide
        rw [hd]
        simp only [Value.toRat?, Option.some.injEq, Value.signRat, Bool.false_eq_true, ↓reduceIte,
          Rat.one_mul, Value.sig, Value.qexp]
        rw [RatPow.natCast_two_pow, ← RatPow.two_zpow_add]; rfl
      simpa using hsub
    · have hlt256 : s.toNat < 256 := s.toBitVec.isLt
      have hne255 : s.toNat ≠ 255 := fun heq => hff (beq_iff_eq.mpr (UInt8.toNat_inj.mp heq))
      have hne0 : s.toNat ≠ 0 := fun heq => h0 (beq_iff_eq.mpr (UInt8.toNat_inj.mp heq))
      have hlt255 : s.toNat < 255 := by omega
      have ⟨hsign, hbexp, hfrac⟩ := mxE8M0_shift23_fields s hlt255
      unfold mxE8M0ToF32?
      simp only [hff, h0, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
      unfold Bits.toRat? E8M0.toRat? E8M0.decode
      rw [IEEEFloat.decode_eq_decodeFields]; unfold IEEEFloat.decodeFields
      rw [hsign, hbexp, hfrac]
      have hlt255' : s.toBitVec.toNat < 255 := hlt255
      rw [ite_eq_right (show s.toNat ≠ Format.binary32.maxBExp from hne255), dite_eq_left hlt255']
      rw [Value.toRat?_finite, Value.sig_finite_pos _ _ hne0, Value.qexp_finite_pos _ _ hne0]
      simp only [Option.some.injEq, Value.signRat, Bool.false_eq_true, ↓reduceIte, Rat.one_mul, Nat.add_zero]
      have hfb : Format.binary32.fracBits = 23 := rfl
      have hbias : Format.binary32.bias = 127 := rfl
      have hsb : s.toBitVec.toNat = s.toNat := rfl
      rw [hfb, hbias, hsb, RatPow.natCast_two_pow, ← RatPow.two_zpow_add]
      exact congrArg (fun z : Int => (2 : Rat) ^ z) (by omega)

/-- Fail-closed `MX_E8M0` block scaling over an `F32` block (returns `none` on `scale = 0xFF`). -/
def scaleBlockF32? (scale : UInt8) (block : Array UInt32) : Option (Array UInt32) :=
  (mxE8M0ToF32? scale).map fun sF32 => block.map (fun x => mul32v x sF32)

/-- Fail-closed `MX_E8M0` + `FP8 E4M3FN` block dequantization: rejects `scale = 0xFF` AND
any `FP8` NaN (`0x7F`/`0xFF`) in the block! -/
def dequantMXFP8Block? (scale : UInt8) (block : Array UInt8) : Option (Array UInt32) :=
  match mxE8M0ToF32? scale with
  | none => none
  | some sF32 =>
    if block.all (fun b => (b &&& 0x7F) != 0x7F) then
      some (block.map (fun b => mul32v (fp8ToF32 b) sF32))
    else none

theorem scaleBlockF32?_rejects_0xFF (block : Array UInt32) : scaleBlockF32? 0xFF block = none := rfl
theorem dequantMXFP8Block?_rejects_0xFF (block : Array UInt8) : dequantMXFP8Block? 0xFF block = none := rfl

theorem dequantMXFP8Block?_rejects_fp8_nan (scale : UInt8) (block : Array UInt8)
    (i : Nat) (hi : i < block.size) (hnan : E4M3FN.isNaN (block[i]'hi).toBitVec = true) :
    dequantMXFP8Block? scale block = none := by
  unfold dequantMXFP8Block?
  cases hs : mxE8M0ToF32? scale with
  | none => rfl
  | some sF32 =>
    have hall : block.all (fun b => (b &&& 0x7F) != 0x7F) = false := by
      cases h : block.all (fun b => (b &&& 0x7F) != 0x7F)
      · rfl
      · exfalso
        rw [Array.all_eq_true] at h
        have hbi := h i hi
        rw [fp8_isNaN_iff] at hnan
        have hEq : ((block[i]'hi) &&& 0x7F) = 0x7F := eq_of_beq hnan
        simp [hEq] at hbi
    simp [hall]

/-! ## Deterministic `F32 → INT8` Quantization via `toInt64Exact32` / `cvttW_eq_spec` -/

/-- `-127.0f` (`0xC2FE_0000`). -/
def f32Neg127 : UInt32 := 0xC2FE_0000
/-- `+127.0f` (`0x42FE_0000`). -/
def f32Pos127 : UInt32 := 0x42FE_0000

/-- Portable symmetric clamp of a finite `F32` value into `[-127.0f, +127.0f]`
(uses `cmp32`, NEVER x86 `SSE.min`/`SSE.max` per Carbon `P0-3.1`!). -/
@[inline] def clampSymmetricI8F32 (y : UInt32) : UInt32 :=
  if cmp32 y f32Neg127 == .lt then f32Neg127
  else if cmp32 y f32Pos127 == .gt then f32Pos127
  else y

/-- **Proof-gated 1-instruction `F32 → INT8` quantization (`cvttss2si`):**
calls `IxFP.Word.toInt64Exact32` directly with zero NaN/OOB runtime clamps! -/
@[inline] def quantizeI8Exact (y : UInt32) : UInt8 :=
  (toInt64Exact32 y).1.toUInt8

private theorem int_le_of_rat_le {a b : Int} (h : (a : Rat) ≤ (b : Rat)) : a ≤ b := by
  have h1 := Rat.le_floor_iff.mpr h
  have h2 : (b : Rat).floor = b := by simp
  rwa [h2] at h1

private theorem truncate_bounds {v : Value Format.binary32} {lo hi : Int}
    (hlo : (lo : Rat) ≤ v.rat) (hhi : v.rat ≤ (hi : Rat)) :
    lo ≤ IEEEFloat.Spec.truncate Format.binary32 v ∧
    IEEEFloat.Spec.truncate Format.binary32 v ≤ hi := by
  unfold IEEEFloat.Spec.truncate
  split
  · have h1 : (-v.rat).floor ≤ -lo := by
      have hle : -v.rat ≤ ((-lo : Int) : Rat) := by rw [Rat.intCast_neg]; exact Rat.neg_le_neg hlo
      exact int_le_of_rat_le (Rat.le_trans (Rat.floor_le (-v.rat)) hle)
    have h2 : -hi ≤ (-v.rat).floor := by
      rw [Rat.le_floor_iff, Rat.intCast_neg]; exact Rat.neg_le_neg hhi
    omega
  · have h1 : lo ≤ v.rat.floor := Rat.le_floor_iff.mpr hlo
    have h2 : v.rat.floor ≤ hi := int_le_of_rat_le (Rat.le_trans (Rat.floor_le v.rat) hhi)
    omega

/-- Exact signed two's-complement modular identity (`x.bmod (2^w) = x` when `x ∈ [-2^(w-1), 2^(w-1))`). -/
theorem bmod_eq_self_of_bounds {w : Nat} (hw : 0 < w) {x : Int}
    (hlo : -(2 ^ (w - 1) : Int) ≤ x) (hhi : x < 2 ^ (w - 1)) :
    x.bmod (2 ^ w) = x := by
  have h1 : (2 ^ w : Nat) = 2 * 2 ^ (w - 1) := by
    match w, hw with
    | k + 1, _ => show 2 ^ (k + 1) = 2 * 2 ^ k; rw [Nat.pow_succ, Nat.mul_comm]
  have hlo' : -(((2 ^ (w - 1) : Nat) : Int)) ≤ x := by simpa using hlo
  have hhi' : x < ((2 ^ (w - 1) : Nat) : Int) := by simpa using hhi
  rw [Int.bmod_def, h1]
  have hhalf : (((2 * 2 ^ (w - 1) : Nat) : Int) + 1) / 2 = ((2 ^ (w - 1) : Nat) : Int) := by omega
  rw [hhalf]
  by_cases hx : 0 ≤ x
  · rw [Int.emod_eq_of_lt hx (by omega), ite_eq_left (by omega)]
  · have hpos : 0 ≤ x + ((2 * 2 ^ (w - 1) : Nat) : Int) := by omega
    have hlt : x + ((2 * 2 ^ (w - 1) : Nat) : Int) < ((2 * 2 ^ (w - 1) : Nat) : Int) := by omega
    have hmod : x % ((2 * 2 ^ (w - 1) : Nat) : Int) = x + ((2 * 2 ^ (w - 1) : Nat) : Int) := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt hpos hlt]
    rw [hmod, ite_eq_right (by omega)]; omega

/-- **Exact specification of 1-insn `quantizeI8Exact` via `cvttW_eq_spec` (`toInt64Exact32_in_range`):**
for ANY finite `F32` `y` in `[-128, 127]`, `toInt64Exact32 y` raises `invalid = false`
and `quantizeI8Exact y` equals `truncate y` exactly in `[-128, 127]`. -/
theorem quantizeI8Exact_eq_spec (y : UInt32)
    (hfin : (fromBits32 y).isFinite = true)
    (hlo : (-128 : Rat) ≤ (decode (fromBits32 y)).rat)
    (hhi : (decode (fromBits32 y)).rat ≤ (127 : Rat)) :
    (toInt64Exact32 y).2.invalid = false ∧
    i8ToInt (quantizeI8Exact y) = IEEEFloat.Spec.truncate Format.binary32 (decode (fromBits32 y)) ∧
    -128 ≤ i8ToInt (quantizeI8Exact y) ∧
    i8ToInt (quantizeI8Exact y) ≤ 127 := by
  have ht_bounds := truncate_bounds (lo := -128) (hi := 127) hlo hhi
  let t := IEEEFloat.Spec.truncate Format.binary32 (decode (fromBits32 y))
  have htoInt : IEEEFloat.Spec.toInt? Format.binary32 (-(2 ^ 63 : Int)) (2 ^ 63 - 1) (fromBits32 y) = some t := by
    unfold IEEEFloat.Spec.toInt?
    unfold Bits.isFinite at hfin
    cases hd : decode (fromBits32 y) with
    | nan _ _ => simp [hd, Value.isFinite] at hfin
    | inf _ => simp [hd, Value.isFinite] at hfin
    | finite s be m =>
      have htEq : IEEEFloat.Spec.truncate Format.binary32 (Value.finite s be m) = t := by simp [t, hd]
      rw [htEq]
      have hrange : -(2 ^ 63 : Int) ≤ t ∧ t ≤ 2 ^ 63 - 1 := by omega
      exact ite_eq_left hrange
  have hir := toInt64Exact32_in_range (fromBits32 y) t htoInt
  rw [toBits32_fromBits32] at hir
  have hu8 : (quantizeI8Exact y).toBitVec = BitVec.ofInt 8 t := by
    unfold quantizeI8Exact
    rw [hir.1]
    apply BitVec.eq_of_toNat_eq
    have h64lt : (BitVec.ofInt 64 t).toNat < 2 ^ 64 := (BitVec.ofInt 64 t).isLt
    change ((BitVec.ofInt 64 t).toNat.toUInt64.toUInt8).toNat = (BitVec.ofInt 8 t).toNat
    rw [UInt64.toNat_toUInt8]
    change ((BitVec.ofInt 64 t).toNat % 2 ^ 64) % 2 ^ 8 = (BitVec.ofInt 8 t).toNat
    rw [Nat.mod_eq_of_lt h64lt, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    omega
  have hi8 : i8ToInt (quantizeI8Exact y) = t := by
    unfold i8ToInt
    rw [hu8, BitVec.toInt_ofInt]
    exact bmod_eq_self_of_bounds (w := 8) (by decide) (by omega) (by omega)
  exact ⟨hir.2, hi8, by omega, by omega⟩

/-- Fail-closed scaled `F32 → INT8` quantization:
1. Rejects non-finite `x` or `invScale`.
2. Computes `scaled = mul32v x invScale` and rejects overflow (`±∞`).
3. Clamps `scaled` into `[-127.0f, +127.0f]` via portable `cmp32`.
4. Converts via 1-insn `quantizeI8Exact` (`toInt64Exact32` / `cvttW_eq_spec`). -/
def quantizeI8 (x invScale : UInt32) : Option UInt8 :=
  if (x &&& 0x7F80_0000) == 0x7F80_0000 || (invScale &&& 0x7F80_0000) == 0x7F80_0000 then
    none
  else
    let scaled := mul32v x invScale
    if (scaled &&& 0x7F80_0000) == 0x7F80_0000 then
      none
    else
      some (quantizeI8Exact (clampSymmetricI8F32 scaled))

private theorem f32_exp_not_allOnes_of_isFinite (w : UInt32)
    (hfin : (fromBits32 w).isFinite = true) :
    ((w &&& 0x7F80_0000) == 0x7F80_0000) = false := by
  have hbne : (fromBits32 w).bexp ≠ Format.binary32.maxBExp := by
    unfold Bits.isFinite at hfin
    rw [IEEEFloat.decode_eq_decodeFields] at hfin; unfold IEEEFloat.decodeFields at hfin
    split at hfin
    · split at hfin <;> simp [Value.isFinite] at hfin
    · assumption
  have hmask : (w &&& 0x7F80_0000).toNat = (fromBits32 w).bexp * 2 ^ 23 := by
    rw [UInt32.toNat_and]
    change w.toNat &&& ((2 ^ 8 - 1) * 2 ^ 23) = ((w.toNat / 2 ^ 23) % 2 ^ 8) * 2 ^ 23
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, ← Nat.shiftLeft_eq (2 ^ 8 - 1) 23,
        ← Nat.shiftLeft_eq ((w.toNat / 2 ^ 23) % 2 ^ 8) 23,
        Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hs : 23 ≤ i
    · simp only [decide_eq_true hs, Bool.true_and, Nat.testBit_two_pow_sub_one,
        Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      by_cases hi : i - 23 < 8
      · simp [hi, show 23 + (i - 23) = i by omega]
      · simp [hi]
    · simp [hs]
  rw [beq_eq_false_iff_ne]
  intro heq
  have h1 := congrArg UInt32.toNat heq
  rw [hmask] at h1
  change (fromBits32 w).bexp * 2 ^ 23 = 255 * 2 ^ 23 at h1
  have hmax : Format.binary32.maxBExp = 255 := rfl
  apply hbne; rw [hmax]; omega

private theorem cmp32_finite_iff (a b : UInt32)
    (ha : (fromBits32 a).isFinite = true) (hb : (fromBits32 b).isFinite = true) :
    (cmp32 a b == .lt → (decode (fromBits32 a)).rat < (decode (fromBits32 b)).rat) ∧
    (cmp32 a b ≠ .lt → (decode (fromBits32 b)).rat ≤ (decode (fromBits32 a)).rat) ∧
    (cmp32 a b == .gt → (decode (fromBits32 b)).rat < (decode (fromBits32 a)).rat) ∧
    (cmp32 a b ≠ .gt → (decode (fromBits32 a)).rat ≤ (decode (fromBits32 b)).rat) := by
  have hcmp : cmp32 a b = IEEEFloat.Spec.cmp Format.binary32 (fromBits32 a) (fromBits32 b) := by
    simpa [toBits32_fromBits32] using cmp32_eq_spec (fromBits32 a) (fromBits32 b)
  rw [hcmp]
  unfold IEEEFloat.Spec.cmp
  unfold Bits.isFinite at ha hb
  cases hda : decode (fromBits32 a) with
  | nan _ _ => simp [hda, Value.isFinite] at ha
  | inf _ => simp [hda, Value.isFinite] at ha
  | finite sa ba ma =>
    cases hdb : decode (fromBits32 b) with
    | nan _ _ => simp [hdb, Value.isFinite] at hb
    | inf _ => simp [hdb, Value.isFinite] at hb
    | finite sb bb mb =>
      simp only [Value.isNaN, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Int.lt_irrefl]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h
        by_cases h1 : (Value.finite sa ba ma : Value Format.binary32).rat <
            (Value.finite sb bb mb : Value Format.binary32).rat
        · exact h1
        · by_cases h2 : (Value.finite sb bb mb : Value Format.binary32).rat <
              (Value.finite sa ba ma : Value Format.binary32).rat <;> simp [h1, h2] at h
      · intro h
        by_cases h1 : (Value.finite sa ba ma : Value Format.binary32).rat <
            (Value.finite sb bb mb : Value Format.binary32).rat
        · simp [h1] at h
        · exact Rat.not_lt.mp h1
      · intro h
        by_cases h1 : (Value.finite sa ba ma : Value Format.binary32).rat <
            (Value.finite sb bb mb : Value Format.binary32).rat
        · simp [h1] at h
        · by_cases h2 : (Value.finite sb bb mb : Value Format.binary32).rat <
              (Value.finite sa ba ma : Value Format.binary32).rat
          · exact h2
          · simp [h1, h2] at h
      · intro h
        by_cases h1 : (Value.finite sa ba ma : Value Format.binary32).rat <
            (Value.finite sb bb mb : Value Format.binary32).rat
        · exact Rat.le_of_lt h1
        · by_cases h2 : (Value.finite sb bb mb : Value Format.binary32).rat <
              (Value.finite sa ba ma : Value Format.binary32).rat
          · simp [h1, h2] at h
          · exact Rat.not_lt.mp h2

private theorem f32Pos127_props :
    (fromBits32 f32Pos127).isFinite = true ∧ (decode (fromBits32 f32Pos127)).rat = (127 : Rat) := by
  refine ⟨by decide, ?_⟩
  have hd : decode (fromBits32 f32Pos127) = .finite false 133 8257536 := by decide
  rw [hd]; unfold Value.rat Value.toRat? Value.sig Value.qexp Value.signRat
  simp only [Option.getD_some, Bool.false_eq_true, ↓reduceIte, Rat.one_mul]
  have hsig : ((2 ^ Format.binary32.fracBits + 8257536 : Nat) : Rat) =
      ((127 : Nat) : Rat) * ((2 ^ 17 : Nat) : Rat) := by
    rw [← Rat.natCast_mul]; rfl
  change ((2 ^ Format.binary32.fracBits + 8257536 : Nat) : Rat) * (2 : Rat) ^ (-17 : Int) = 127
  rw [hsig, Rat.mul_assoc, RatPow.natCast_two_pow, ← RatPow.two_zpow_add]
  simp

private theorem f32Neg127_props :
    (fromBits32 f32Neg127).isFinite = true ∧ (decode (fromBits32 f32Neg127)).rat = (-127 : Rat) := by
  refine ⟨by decide, ?_⟩
  have hd : decode (fromBits32 f32Neg127) = .finite true 133 8257536 := by decide
  rw [hd]; unfold Value.rat Value.toRat? Value.sig Value.qexp Value.signRat
  simp only [Option.getD_some, ↓reduceIte]
  have hsig : ((2 ^ Format.binary32.fracBits + 8257536 : Nat) : Rat) =
      ((127 : Nat) : Rat) * ((2 ^ 17 : Nat) : Rat) := by
    rw [← Rat.natCast_mul]; rfl
  change (-1 : Rat) * ((2 ^ Format.binary32.fracBits + 8257536 : Nat) : Rat) * (2 : Rat) ^ (-17 : Int) = -127
  rw [hsig, Rat.mul_assoc, Rat.mul_assoc, RatPow.natCast_two_pow, ← RatPow.two_zpow_add]
  simp; grind

theorem clampSymmetricI8F32_spec (y : UInt32) (hfin : (fromBits32 y).isFinite = true) :
    (fromBits32 (clampSymmetricI8F32 y)).isFinite = true ∧
    (-127 : Rat) ≤ (decode (fromBits32 (clampSymmetricI8F32 y))).rat ∧
    (decode (fromBits32 (clampSymmetricI8F32 y))).rat ≤ (127 : Rat) := by
  unfold clampSymmetricI8F32
  by_cases hlt : cmp32 y f32Neg127 == .lt
  · simp only [hlt, ↓reduceIte]
    exact ⟨f32Neg127_props.1, by rw [f32Neg127_props.2]; exact Rat.le_refl,
      by rw [f32Neg127_props.2]; decide⟩
  · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : cmp32 y f32Pos127 == .gt
    · simp only [hgt, ↓reduceIte]
      exact ⟨f32Pos127_props.1, by rw [f32Pos127_props.2]; decide,
        by rw [f32Pos127_props.2]; exact Rat.le_refl⟩
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
      have hne_lt : cmp32 y f32Neg127 ≠ .lt := fun h => hlt (beq_iff_eq.mpr h)
      have hne_gt : cmp32 y f32Pos127 ≠ .gt := fun h => hgt (beq_iff_eq.mpr h)
      have h1 := (cmp32_finite_iff y f32Neg127 hfin f32Neg127_props.1).2.1 hne_lt
      have h2 := (cmp32_finite_iff y f32Pos127 hfin f32Pos127_props.1).2.2.2 hne_gt
      rw [f32Neg127_props.2] at h1; rw [f32Pos127_props.2] at h2
      exact ⟨hfin, h1, h2⟩

/-- **Range & finiteness theorem (`quantizeI8_finite_noNaN`):**
for any finite `x`, finite `invScale` whose `F32` product `mul32v x invScale` is finite,
`quantizeI8 x invScale` succeeds (`some q`), executes `toInt64Exact32` with `invalid = false`,
produces a symmetric `INT8` value in `[-127, 127]`, and dequantizes back to a strictly
finite, non-NaN `F32`. -/
theorem quantizeI8_finite_noNaN (x invScale : UInt32)
    (hx : (fromBits32 x).isFinite = true)
    (hs : (fromBits32 invScale).isFinite = true)
    (hprod : (fromBits32 (mul32v x invScale)).isFinite = true) :
    ∃ q : UInt8,
      quantizeI8 x invScale = some q ∧
      (toInt64Exact32 (clampSymmetricI8F32 (mul32v x invScale))).2.invalid = false ∧
      -127 ≤ i8ToInt q ∧ i8ToInt q ≤ 127 ∧
      (fromBits32 (i8ToF32 q)).isFinite = true ∧
      (fromBits32 (i8ToF32 q)).isNaN = false := by
  have hx0 := f32_exp_not_allOnes_of_isFinite x hx
  have hs0 := f32_exp_not_allOnes_of_isFinite invScale hs
  have hp0 := f32_exp_not_allOnes_of_isFinite (mul32v x invScale) hprod
  let clamped := clampSymmetricI8F32 (mul32v x invScale)
  have ⟨hcFin, hcLo, hcHi⟩ := clampSymmetricI8F32_spec (mul32v x invScale) hprod
  have hlo128 : (-128 : Rat) ≤ (decode (fromBits32 clamped)).rat :=
    Rat.le_trans (by decide : (-128 : Rat) ≤ -127) hcLo
  have ⟨hinv, htrunc, _, _⟩ := quantizeI8Exact_eq_spec clamped hcFin hlo128 hcHi
  have ht127 := truncate_bounds (lo := -127) (hi := 127) hcLo hcHi
  have ⟨hif, hin⟩ := i8ToF32_finite (quantizeI8Exact clamped)
  refine ⟨quantizeI8Exact clamped, ?_, hinv, ?_, ?_, hif, hin⟩
  · unfold quantizeI8; simp [hx0, hs0, hp0, clamped]
  · rw [htrunc]; exact ht127.1
  · rw [htrunc]; exact ht127.2

theorem quantizeI8_rejects_nan :
    quantizeI8 f32CanonicalQNaN 0x3F80_0000 = none ∧
    quantizeI8 0x7F80_0001 0x3F80_0000 = none ∧
    quantizeI8 0x3F80_0000 f32CanonicalQNaN = none := by decide

theorem quantizeI8_rejects_inf :
    quantizeI8 0x7F80_0000 0x3F80_0000 = none ∧
    quantizeI8 0xFF80_0000 0x3F80_0000 = none := by decide

end IxNN
