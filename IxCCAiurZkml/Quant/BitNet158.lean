import IxCCAiurZkml.Common

/-! # Track D Deliverable 3: `BitNet b1.58` (`243`-Row 5-Trit/Byte LUT + 3-Lane Goldilocks Kronecker Packing)

Formal Aiur circuit and Mathlib-free machine-checked Lean 4 soundness proofs for native
ternary `BitNet b1.58` (`{-1, 0, +1}` weights × signed `INT8` activations) over Goldilocks
`F = ZMod (2^64 - 2^32 + 1)`:

1. **`243`-row static 5-trit/byte LUT (`unpack_trits5`)**:
   - Exploits `3^5 = 243 < 256` to pack **5 balanced ternary weights per byte** (`5×` weight
     compression & `5×` fewer weight lookups vs `INT8`/`FP8`).
   - **Fail-closed invalid-byte rejection (`unpack_trits5_rejects_invalid_bytes`)**: bytes
     `243..255` (and every field element `≥ 243`) are omitted from the table and rejected
     fail-closed in-circuit!
2. **3-Lane Goldilocks Kronecker Packing (`a^(0) + 2^21 * a^(1) + 2^42 * a^(2)`)**:
   - Packs **3 independent `INT8` activation rows** into ONE Goldilocks field element so each
     `w_k * p_k` executes **3 ternary×INT8 MACs per multiplication** (`dot_tile15_packed3`
     computes **`45` MACs with only `3` table lookups**!).
   - **Exact Zero-Carry-Collision Lane Extraction Theorem (`kronecker3_extract_exact`,
     `bitnet_kronecker3_air_sound`)**: for any `K ≤ 4096`, each lane dot product lies in
     `[-2^19, +2^19]`, so adding the lane-centering bias `2^19 * (1 + 2^21 + 2^42)` places
     all 3 biased lanes uniquely inside `[0, 2^20] ⊂ [0, 2^21 - 1]` with total sum
     `≤ 2^62 + 2^41 + 2^20 < p`, proving exact carry-free lane recovery over `ℤ`!

Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`; Mathlib-free; standard axioms only.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Quant.BitNet158

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library.U8.StaticTables
open IxCCAiurZkml

/-! ## Section 1: Pure Mathlib-Free `5-Trit/Byte` & 3-Lane Kronecker Packing Specification -/

/-- Balanced ternary weight predicate `w ∈ {-1, 0, +1}`. -/
def isTrit (z : Int) : Prop := z = -1 ∨ z = 0 ∨ z = 1

/-- Signed `INT8` range `[-128, 127]`. -/
def isInt8 (z : Int) : Prop := -128 ≤ z ∧ z ≤ 127

/-- Maximum dot-product length `K ≤ 4096` for 3-lane `21`-bit Kronecker packing (`|d_m| ≤ 2^19`). -/
abbrev maxK : Nat := 4096

/-- Lane stride `2^21 = 2,097,152`. -/
abbrev laneStrideNat : Nat := 2097152
abbrev laneStride : Int := 2097152

/-- Second lane stride `2^42 = 4,398,046,511,104`. -/
abbrev laneStride2Nat : Nat := 4398046511104
abbrev laneStride2 : Int := 4398046511104

/-- Per-lane signed centering bias `2^19 = 524,288` (`[-2^19, +2^19] + 2^19 ⊆ [0, 2^20]`). -/
abbrev laneBiasNat : Nat := 524288
abbrev laneBias : Int := 524288

/-- Combined 3-lane centering bias `2^19 * (1 + 2^21 + 2^42) = 2,305,844,108,677,808,128`. -/
abbrev totalBiasNat : Nat := 2305844108725846016
abbrev totalBias : Int := 2305844108725846016

/-- Canonical Goldilocks `Nat` representative of `z ∈ [-(p-1)/2, (p-1)/2]`. -/
def goldilocksNat (z : Int) : Nat :=
  if z < 0 then modulus - (-z).toNat else z.toNat

theorem goldilocksNat_cast {z : Int} (hlo : -(halfModulus : Int) ≤ z)
    (hhi : z ≤ (halfModulus : Int)) :
    ((goldilocksNat z : Nat) : F) = (z : F) := by
  unfold goldilocksNat
  have hm : modulus = 18446744069414584321 := rfl
  have hhm : halfModulus = 9223372034707292160 := rfl
  by_cases hneg : z < 0
  · simp only [hneg, ↓reduceIte]
    set k : Nat := (-z).toNat
    have hk : z = -(k : Int) := by omega
    have hk_le : k ≤ modulus := by omega
    rw [hk, Int.cast_neg, Int.cast_natCast]
    have hsum : ((modulus - k : Nat) : F) + (k : F) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hk_le, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left hsum
  · simp only [hneg, ↓reduceIte]
    have hk : z = (z.toNat : Int) := by omega
    conv_rhs => rw [hk]
    rw [Int.cast_natCast]

/-- Decode base-3 digit `d ∈ {0, 1, 2}` to balanced trit `{-1, 0, +1}`. -/
def tritOfDigit (d : Nat) : Int := ((d % 3 : Nat) : Int) - 1

/-- Extract the `k`-th ternary weight (`k ∈ {0,1,2,3,4}`) packed inside byte `b ∈ [0, 242]`. -/
def unpackTrit (b : Nat) (k : Nat) : Int := tritOfDigit (b / 3 ^ k)

/-- Pack 5 balanced ternary weights `t0..t4 ∈ {-1, 0, +1}` into one byte `0..242`. -/
def packTrits5 (t0 t1 t2 t3 t4 : Int) : UInt8 :=
  let d (t : Int) : Nat := (t + 1).toNat % 3
  UInt8.ofNat (d t0 + 3 * d t1 + 9 * d t2 + 27 * d t3 + 81 * d t4)

/-- Decode a two's-complement `INT8` byte `0..255` to signed `[-128, 127]`. -/
def decodeInt8Byte (b : Nat) : Int :=
  let r := b % 256
  if r < 128 then (r : Int) else (r : Int) - 256

/-- Encode signed `INT8 ∈ [-128, 127]` to two's-complement byte `0..255`. -/
def encodeInt8Byte (z : Int) : UInt8 :=
  UInt8.ofNat (if z < 0 then (z + 256).toNat else z.toNat)

/-- Valid 5-trit packed byte predicate: strictly `< 243` (bytes `243..255` are invalid!). -/
def isValidTritByte (b : UInt8) : Prop := b.toNat < 243

theorem unpackTrit_isTrit (b k : Nat) : isTrit (unpackTrit b k) := by
  unfold isTrit unpackTrit tritOfDigit
  have h3 : (b / 3 ^ k) % 3 < 3 := Nat.mod_lt _ (by decide)
  omega

theorem unpackTrit_bounds (b k : Nat) : -(1 : Int) ≤ unpackTrit b k ∧ unpackTrit b k ≤ 1 := by
  rcases unpackTrit_isTrit b k with h | h | h <;> omega

theorem decodeInt8Byte_isInt8 (b : Nat) : isInt8 (decodeInt8Byte b) := by
  unfold isInt8 decodeInt8Byte
  have hr : b % 256 < 256 := Nat.mod_lt b (by decide)
  by_cases h : b % 256 < 128 <;> simp only [h, ↓reduceIte] <;> omega

theorem trit_int8_prod_bounds {t a : Int} (ht : isTrit t) (ha : isInt8 a) :
    -(128 : Int) ≤ t * a ∧ t * a ≤ 128 := by
  rcases ha with ⟨ha1, ha2⟩
  rcases ht with rfl | rfl | rfl <;> omega

/-- Exact 5-trit/byte pack-unpack round-trip bijection (`packTrits5` lands in `0..242`). -/
theorem packTrits5_roundtrip {t0 t1 t2 t3 t4 : Int}
    (h0 : isTrit t0) (h1 : isTrit t1) (h2 : isTrit t2) (h3 : isTrit t3) (h4 : isTrit t4) :
    isValidTritByte (packTrits5 t0 t1 t2 t3 t4) ∧
      unpackTrit (packTrits5 t0 t1 t2 t3 t4).toNat 0 = t0 ∧
      unpackTrit (packTrits5 t0 t1 t2 t3 t4).toNat 1 = t1 ∧
      unpackTrit (packTrits5 t0 t1 t2 t3 t4).toNat 2 = t2 ∧
      unpackTrit (packTrits5 t0 t1 t2 t3 t4).toNat 3 = t3 ∧
      unpackTrit (packTrits5 t0 t1 t2 t3 t4).toNat 4 = t4 := by
  have toNat_eq : ∀ d0 d1 d2 d3 d4 : Nat,
      d0 < 3 → d1 < 3 → d2 < 3 → d3 < 3 → d4 < 3 →
      (UInt8.ofNat (d0 + 3 * d1 + 9 * d2 + 27 * d3 + 81 * d4)).toNat =
        d0 + 3 * d1 + 9 * d2 + 27 * d3 + 81 * d4 := by
    intro d0 d1 d2 d3 d4 hd0 hd1 hd2 hd3 hd4
    simp only [UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  rcases h0 with rfl | rfl | rfl <;> rcases h1 with rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;>
    rcases h4 with rfl | rfl | rfl <;>
    (unfold isValidTritByte packTrits5 unpackTrit tritOfDigit; decide +kernel)

/-- 3-lane Goldilocks Kronecker packing `x0 + 2^21 * x1 + 2^42 * x2`. -/
def pack3LanesZ (x0 x1 x2 : Int) : Int :=
  x0 + laneStride * x1 + laneStride2 * x2

/-- Exact `ℤ` ternary × `INT8` dot product over packed 5-trit weight bytes and `INT8` activation bytes
(`5 * ws.length = as.length`). -/
def bitnetDotZ : List UInt8 → List UInt8 → Int
  | wb :: ws, a0 :: a1 :: a2 :: a3 :: a4 :: as =>
      unpackTrit wb.toNat 0 * decodeInt8Byte a0.toNat +
      unpackTrit wb.toNat 1 * decodeInt8Byte a1.toNat +
      unpackTrit wb.toNat 2 * decodeInt8Byte a2.toNat +
      unpackTrit wb.toNat 3 * decodeInt8Byte a3.toNat +
      unpackTrit wb.toNat 4 * decodeInt8Byte a4.toNat +
      bitnetDotZ ws as
  | _, _ => 0

theorem bitnetDotZ_append {w1 w2 a1 a2 : List UInt8} (h : 5 * w1.length = a1.length) :
    bitnetDotZ (w1 ++ w2) (a1 ++ a2) = bitnetDotZ w1 a1 + bitnetDotZ w2 a2 := by
  induction w1 generalizing a1 with
  | nil =>
    cases a1 with
    | nil => simp [bitnetDotZ]
    | cons _ _ => simp at h
  | cons wb ws ih =>
    rcases a1 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, xs⟩⟩⟩⟩⟩
    · simp at h
    · simp at h
    · simp at h; omega
    · simp at h; omega
    · simp at h; omega
    · simp only [List.cons_append, bitnetDotZ]
      rw [ih (by simp at h; omega)]
      omega

theorem bitnetDotZ_bounds {ws as : List UInt8} (hlen : 5 * ws.length = as.length) :
    -((as.length : Int) * 128) ≤ bitnetDotZ ws as ∧ bitnetDotZ ws as ≤ (as.length : Int) * 128 := by
  induction ws generalizing as with
  | nil =>
    cases as with
    | nil => simp [bitnetDotZ]
    | cons _ _ => simp at hlen
  | cons wb ws ih =>
    rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, rest⟩⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen; omega
    · simp at hlen; omega
    · simp at hlen; omega
    · have h0 := trit_int8_prod_bounds (unpackTrit_isTrit wb.toNat 0) (decodeInt8Byte_isInt8 a0.toNat)
      have h1 := trit_int8_prod_bounds (unpackTrit_isTrit wb.toNat 1) (decodeInt8Byte_isInt8 a1.toNat)
      have h2 := trit_int8_prod_bounds (unpackTrit_isTrit wb.toNat 2) (decodeInt8Byte_isInt8 a2.toNat)
      have h3 := trit_int8_prod_bounds (unpackTrit_isTrit wb.toNat 3) (decodeInt8Byte_isInt8 a3.toNat)
      have h4 := trit_int8_prod_bounds (unpackTrit_isTrit wb.toNat 4) (decodeInt8Byte_isInt8 a4.toNat)
      have hr := ih (as := rest) (by simp at hlen; omega)
      simp only [bitnetDotZ, List.length_cons]
      omega

theorem pack3LanesZ_add (a0 a1 a2 b0 b1 b2 : Int) :
    pack3LanesZ a0 a1 a2 + pack3LanesZ b0 b1 b2 = pack3LanesZ (a0 + b0) (a1 + b1) (a2 + b2) := by
  unfold pack3LanesZ laneStride laneStride2; omega

/-- Linearity of 3-lane Kronecker packing under scalar ternary multiplication:
`w * pack3LanesZ(a0, a1, a2) = pack3LanesZ(w*a0, w*a1, w*a2)`. -/
theorem trit_mul_pack3LanesZ (w a0 a1 a2 : Int) :
    w * pack3LanesZ a0 a1 a2 = pack3LanesZ (w * a0) (w * a1) (w * a2) := by
  unfold pack3LanesZ
  rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc,
      Int.mul_comm w laneStride, Int.mul_comm w laneStride2,
      Int.mul_assoc, Int.mul_assoc]

private theorem add_pack3_step (acc : F) (a0 a1 a2 w x0 x1 x2 : Int) :
    acc + (pack3LanesZ a0 a1 a2 : F) + (w : F) * (pack3LanesZ x0 x1 x2 : F) =
    acc + (pack3LanesZ (a0 + w * x0) (a1 + w * x1) (a2 + w * x2) : F) := by
  rw [add_assoc, ← Int.cast_mul, trit_mul_pack3LanesZ, ← Int.cast_add, pack3LanesZ_add]

/-- **Exact Zero-Carry-Collision 3-Lane Kronecker Extraction Theorem (`kronecker3_extract_exact`)**:
Whenever three lane dot products satisfy `|d_m| ≤ 2^19` (guaranteed for ALL `K ≤ 4096`!) and
three unsigned 21-bit witness lanes `u0, u1, u2 < 2^21` satisfy the Goldilocks congruence:
`(pack3LanesZ d0 d1 d2 : F) + (totalBias : F) = (u0 : F) + 2^21 * (u1 : F) + 2^42 * (u2 : F)`,
then **zero carry collision and zero Goldilocks wraparound occur**, and:
`(u0 : Int) - 2^19 = d0 ∧ (u1 : Int) - 2^19 = d1 ∧ (u2 : Int) - 2^19 = d2`! -/
theorem kronecker3_extract_exact {d0 d1 d2 : Int} {u0 u1 u2 : Nat}
    (hd0 : -laneBias ≤ d0 ∧ d0 ≤ laneBias)
    (hd1 : -laneBias ≤ d1 ∧ d1 ≤ laneBias)
    (hd2 : -laneBias ≤ d2 ∧ d2 ≤ laneBias)
    (hu0 : u0 < laneStrideNat) (hu1 : u1 < laneStrideNat) (hu2 : u2 < laneStrideNat)
    (hEqF : ((pack3LanesZ d0 d1 d2 + totalBias : Int) : F) =
      ((u0 + laneStrideNat * u1 + laneStride2Nat * u2 : Nat) : F)) :
    (u0 : Int) - laneBias = d0 ∧ (u1 : Int) - laneBias = d1 ∧ (u2 : Int) - laneBias = d2 := by
  set v0 : Nat := (d0 + laneBias).toNat
  set v1 : Nat := (d1 + laneBias).toNat
  set v2 : Nat := (d2 + laneBias).toNat
  have hv0_eq : (v0 : Int) = d0 + laneBias := by simp only [v0, laneBias] at *; omega
  have hv1_eq : (v1 : Int) = d1 + laneBias := by simp only [v1, laneBias] at *; omega
  have hv2_eq : (v2 : Int) = d2 + laneBias := by simp only [v2, laneBias] at *; omega
  have hv0_lt : v0 < laneStrideNat := by simp only [v0, laneBias, laneStrideNat] at *; omega
  have hv1_lt : v1 < laneStrideNat := by simp only [v1, laneBias, laneStrideNat] at *; omega
  have hv2_lt : v2 < laneStrideNat := by simp only [v2, laneBias, laneStrideNat] at *; omega
  have hLhsNat : (pack3LanesZ d0 d1 d2 + totalBias : Int) =
      ((v0 + laneStrideNat * v1 + laneStride2Nat * v2 : Nat) : Int) := by
    have hInt : pack3LanesZ d0 d1 d2 + totalBias =
        (d0 + laneBias) + laneStride * (d1 + laneBias) + laneStride2 * (d2 + laneBias) := by
      unfold pack3LanesZ totalBias laneStride laneStride2 laneBias; omega
    rw [hInt, ← hv0_eq, ← hv1_eq, ← hv2_eq]
    unfold laneStride laneStride2 laneStrideNat laneStride2Nat
    omega
  rw [hLhsNat, Int.cast_natCast] at hEqF
  have hm : modulus = 18446744069414584321 := rfl
  have hLlt : v0 + laneStrideNat * v1 + laneStride2Nat * v2 < modulus := by
    unfold laneStrideNat laneStride2Nat at *; omega
  have hRlt : u0 + laneStrideNat * u1 + laneStride2Nat * u2 < modulus := by
    unfold laneStrideNat laneStride2Nat at *; omega
  have hNatEq := IxCCAiurZkml.natCast_inj hLlt hRlt hEqF
  have hEq0 : u0 = v0 := by unfold laneStrideNat laneStride2Nat at *; omega
  have hEq1 : u1 = v1 := by unfold laneStrideNat laneStride2Nat at *; omega
  have hEq2 : u2 = v2 := by unfold laneStrideNat laneStride2Nat at *; omega
  rw [hEq0, hEq1, hEq2, hv0_eq, hv1_eq, hv2_eq]
  exact ⟨by omega, by omega, by omega⟩

/-! ## Section 2: Formal Aiur `BitNet158` Circuit (`243`-Row LUT + 3-Lane Kronecker Packing) -/

def declarations : Modules.Program Nat := aiur_library% ⟦
module BitNet158 {
  table trit5_inputs: (Field,) {}
  table trit5_outputs: (Field, Field, Field, Field, Field) {}
  table byte_inputs: (Field,) {}
  table int8_signed: Field {}
  table byte_id_out: Field {}
  table u5_inputs: (Field,) {}
  table u5_id_out: Field {}

  map unpack_trits5(b: Field) -> (Field, Field, Field, Field, Field) = trit5_inputs => trit5_outputs;
  map decode_int8(b: Field) -> Field = byte_inputs => int8_signed;
  map check_u8(b: Field) -> Field = byte_inputs => byte_id_out;
  map check_u5(b: Field) -> Field = u5_inputs => u5_id_out;

  -- Pack 3 checked signed INT8 activation bytes into 1 Goldilocks 3-lane Kronecker element:
  -- `a^(0) + 2^21 * a^(1) + 2^42 * a^(2)`.
  fn pack_lanes3(a0: Field, a1: Field, a2: Field) -> Field {
    let d0 = decode_int8(a0);
    let d1 = decode_int8(a1);
    let d2 = decode_int8(a2);
    d0 + 2097152 * d1 + 4398046511104 * d2
  }

  -- 5 ternary weights (1 packed byte, 1 lookup!) × 3 Kronecker lanes = 15 MACs!
  -- Rejects invalid trit bytes `243..255` fail-closed.
  fn dot_tile5_packed3(acc: Field, wb: Field, p: [Field; 5]) -> Field {
    let (t0, t1, t2, t3, t4) = unpack_trits5(wb);
    acc + t0 * p[0] + t1 * p[1] + t2 * p[2] + t3 * p[3] + t4 * p[4]
  }

  -- 15 ternary weights (3 packed bytes, ONLY 3 lookups!) × 3 Kronecker lanes = 45 MACs!
  fn dot_tile15_packed3(acc: Field, w: [Field; 3], p: [Field; 15]) -> Field {
    let (t0, t1, t2, t3, t4) = unpack_trits5(w[0]);
    let (t5, t6, t7, t8, t9) = unpack_trits5(w[1]);
    let (t10, t11, t12, t13, t14) = unpack_trits5(w[2]);
    acc
      + t0  * p[0]  + t1  * p[1]  + t2  * p[2]  + t3  * p[3]  + t4  * p[4]
      + t5  * p[5]  + t6  * p[6]  + t7  * p[7]  + t8  * p[8]  + t9  * p[9]
      + t10 * p[10] + t11 * p[11] + t12 * p[12] + t13 * p[13] + t14 * p[14]
  }

  -- Exact zero-carry-collision extraction of 3 signed dot-product lanes (`K ≤ 4096`)
  -- from a single Goldilocks Kronecker accumulator via hint `"bitnet.lanes3"`.
  fn extract_lanes3(acc: Field) -> (Field, Field, Field) {
    let parts = hint::<[Field; 9]>("bitnet.lanes3", acc);
    let u0 = check_u8(parts[0]) + 256 * check_u8(parts[1]) + 65536 * check_u5(parts[2]);
    let u1 = check_u8(parts[3]) + 256 * check_u8(parts[4]) + 65536 * check_u5(parts[5]);
    let u2 = check_u8(parts[6]) + 256 * check_u8(parts[7]) + 65536 * check_u5(parts[8]);
    constrain_eq!(
      acc + 2305844108725846016,
      u0 + 2097152 * u1 + 4398046511104 * u2,
      "bitnet 3-lane kronecker unpack mismatch"
    );
    (u0 - 524288, u1 - 524288, u2 - 524288)
  }

  -- Self-contained verified 5-trit × 3-lane (15 MAC) checked BitNet kernel.
  fn verify_tile5_checked(
    wb: Field,
    a0: [Field; 5], a1: [Field; 5], a2: [Field; 5],
    exp0: Field, exp1: Field, exp2: Field
  ) -> Field {
    let p0 = pack_lanes3(a0[0], a1[0], a2[0]);
    let p1 = pack_lanes3(a0[1], a1[1], a2[1]);
    let p2 = pack_lanes3(a0[2], a1[2], a2[2]);
    let p3 = pack_lanes3(a0[3], a1[3], a2[3]);
    let p4 = pack_lanes3(a0[4], a1[4], a2[4]);
    let acc = dot_tile5_packed3(0, wb, [p0, p1, p2, p3, p4]);
    let (d0, d1, d2) = extract_lanes3(acc);
    constrain_eq!(d0, exp0, "bitnet lane 0 mismatch");
    constrain_eq!(d1, exp1, "bitnet lane 1 mismatch");
    constrain_eq!(d2, exp2, "bitnet lane 2 mismatch");
    1
  }

  -- Verified 45-MAC (15 trits × 3 pre-packed Kronecker lanes) kernel.
  fn verify_tile15_packed3(
    w: [Field; 3], p: [Field; 15],
    exp0: Field, exp1: Field, exp2: Field
  ) -> Field {
    let acc = dot_tile15_packed3(0, w, p);
    let (d0, d1, d2) = extract_lanes3(acc);
    constrain_eq!(d0, exp0, "bitnet tile15 lane 0 mismatch");
    constrain_eq!(d1, exp1, "bitnet tile15 lane 1 mismatch");
    constrain_eq!(d2, exp2, "bitnet tile15 lane 2 mismatch");
    1
  }
}
⟧

def lutTables : List (Generic.Table Nat) := [
  ⟨"trit5_inputs", .tuple [.field], (List.range 243).map fun b => .tuple [.literal b]⟩,
  ⟨"trit5_outputs", .tuple [.field, .field, .field, .field, .field],
    (List.range 243).map fun b => .tuple [
      .literal (goldilocksNat (unpackTrit b 0)),
      .literal (goldilocksNat (unpackTrit b 1)),
      .literal (goldilocksNat (unpackTrit b 2)),
      .literal (goldilocksNat (unpackTrit b 3)),
      .literal (goldilocksNat (unpackTrit b 4))]⟩,
  ⟨"byte_inputs", .tuple [.field], (List.range 256).map fun b => .tuple [.literal b]⟩,
  ⟨"int8_signed", .field, (List.range 256).map fun b =>
    .literal (goldilocksNat (decodeInt8Byte b))⟩,
  ⟨"byte_id_out", .field, (List.range 256).map fun b => .literal b⟩,
  ⟨"u5_inputs", .tuple [.field], (List.range 32).map fun b => .tuple [.literal b]⟩,
  ⟨"u5_id_out", .field, (List.range 32).map fun b => .literal b⟩
]

def program : Modules.Program F :=
  let populated : Modules.Program Nat :=
    { declarations with modules := declarations.modules.map fun m =>
      { m with body := match m.body with
        | .definitions d => .definitions { d with program.tables := lutTables }
        | body => body } }
  populated.toField F

def publicEntries : List String := [
  "BitNet158::pack_lanes3",
  "BitNet158::dot_tile5_packed3",
  "BitNet158::dot_tile15_packed3",
  "BitNet158::extract_lanes3",
  "BitNet158::verify_tile5_checked",
  "BitNet158::verify_tile15_packed3"
]

/-- Honest host hint provider for `"bitnet.lanes3"` (splits `acc + totalBias` into 3 base-`2^21` lanes). -/
def hints (fallback : HintDispatcher F := fun _ _ => .error .unavailable) : HintDispatcher F :=
  fun channel key => match channel, key with
    | "bitnet.lanes3", .field accF =>
      let biased : Nat := (accF + (totalBiasNat : F)).val
      let u0 := biased % laneStrideNat
      let u1 := (biased / laneStrideNat) % laneStrideNat
      let u2 := biased / laneStride2Nat
      if u2 < laneStrideNat then
        .ok (.tuple [
          .field ((u0 % 256 : Nat) : F), .field (((u0 / 256) % 256 : Nat) : F), .field ((u0 / 65536 : Nat) : F),
          .field ((u1 % 256 : Nat) : F), .field (((u1 / 256) % 256 : Nat) : F), .field ((u1 / 65536 : Nat) : F),
          .field ((u2 % 256 : Nat) : F), .field (((u2 / 256) % 256 : Nat) : F), .field ((u2 / 65536 : Nat) : F)
        ])
      else
        .error (.message s!"bitnet.lanes3: biased value {biased} exceeds 3×21-bit capacity")
    | "bitnet.lanes3", _ => .error (.message "bitnet.lanes3: expected field key")
    | _, _ => fallback channel key

/-! ## Section 3: Emitted Prepared Source & Kernel-Checked Static Tables -/

section Emit
open Lean Elab Command in
run_cmd emitZkmlProgram `IxCCAiurZkml.Quant.BitNet158.Emitted program publicEntries false
end Emit

private def trit5InputsTable : Aiur.Table F :=
  { name := "BitNet158::trit5_inputs", rowType := .tuple [.field],
    rows := (List.range 243).map fun (b : Nat) => .tuple [.field (b : F)] }

private def trit5OutputsTable : Aiur.Table F :=
  { name := "BitNet158::trit5_outputs", rowType := .tuple [.field, .field, .field, .field, .field],
    rows := (List.range 243).map fun (b : Nat) => .tuple [
      .field ((goldilocksNat (unpackTrit b 0) : Nat) : F),
      .field ((goldilocksNat (unpackTrit b 1) : Nat) : F),
      .field ((goldilocksNat (unpackTrit b 2) : Nat) : F),
      .field ((goldilocksNat (unpackTrit b 3) : Nat) : F),
      .field ((goldilocksNat (unpackTrit b 4) : Nat) : F)] }

private def byteInputsTable : Aiur.Table F :=
  { name := "BitNet158::byte_inputs", rowType := .tuple [.field],
    rows := (List.range 256).map fun (b : Nat) => .tuple [.field (b : F)] }

private def int8SignedTable : Aiur.Table F :=
  { name := "BitNet158::int8_signed", rowType := .field,
    rows := (List.range 256).map fun (b : Nat) => .field ((goldilocksNat (decodeInt8Byte b) : Nat) : F) }

private def byteIdTable : Aiur.Table F :=
  { name := "BitNet158::byte_id_out", rowType := .field,
    rows := (List.range 256).map fun (b : Nat) => .field (b : F) }

private def u5InputsTable : Aiur.Table F :=
  { name := "BitNet158::u5_inputs", rowType := .tuple [.field],
    rows := (List.range 32).map fun (b : Nat) => .tuple [.field (b : F)] }

private def u5IdTable : Aiur.Table F :=
  { name := "BitNet158::u5_id_out", rowType := .field,
    rows := (List.range 32).map fun (b : Nat) => .field (b : F) }

private def unpackTrits5Map : Aiur.MapDecl :=
  { name := "BitNet158::unpack_trits5", params := [("b", .field)],
    result := .tuple [.field, .field, .field, .field, .field],
    input := "BitNet158::trit5_inputs", output := "BitNet158::trit5_outputs" }

private def decodeInt8Map : Aiur.MapDecl :=
  { name := "BitNet158::decode_int8", params := [("b", .field)],
    result := .field, input := "BitNet158::byte_inputs", output := "BitNet158::int8_signed" }

private def checkU8Map : Aiur.MapDecl :=
  { name := "BitNet158::check_u8", params := [("b", .field)],
    result := .field, input := "BitNet158::byte_inputs", output := "BitNet158::byte_id_out" }

private def checkU5Map : Aiur.MapDecl :=
  { name := "BitNet158::check_u5", params := [("b", .field)],
    result := .field, input := "BitNet158::u5_inputs", output := "BitNet158::u5_id_out" }

def coreTables : Aiur.Program F := {
  functions := [],
  enums := [],
  tables := [trit5InputsTable, trit5OutputsTable, byteInputsTable, int8SignedTable,
             byteIdTable, u5InputsTable, u5IdTable],
  maps := [unpackTrits5Map, decodeInt8Map, checkU8Map, checkU5Map]
}

private theorem range_input_nodup (n : Nat) (hn : n ≤ 256) :
    ((List.range n).map fun (b : Nat) => (Aiur.Value.tuple [.field (b : F)] : Aiur.Constant F)).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro x hx y hy h
  rw [List.mem_range] at hx hy
  simp only [Aiur.Value.tuple.injEq, List.cons.injEq, Aiur.Value.field.injEq, and_true] at h
  have hm : modulus = 18446744069414584321 := rfl
  exact IxCCAiurZkml.natCast_inj (by omega) (by omega) h

private theorem find_trit5Inputs : coreTables.findTable? "BitNet158::trit5_inputs" = some trit5InputsTable := rfl
private theorem find_trit5Outputs : coreTables.findTable? "BitNet158::trit5_outputs" = some trit5OutputsTable := rfl
private theorem find_byteInputs : coreTables.findTable? "BitNet158::byte_inputs" = some byteInputsTable := rfl
private theorem find_int8Signed : coreTables.findTable? "BitNet158::int8_signed" = some int8SignedTable := rfl
private theorem find_byteId : coreTables.findTable? "BitNet158::byte_id_out" = some byteIdTable := rfl
private theorem find_u5Inputs : coreTables.findTable? "BitNet158::u5_inputs" = some u5InputsTable := rfl
private theorem find_u5Id : coreTables.findTable? "BitNet158::u5_id_out" = some u5IdTable := rfl

private theorem tables_ok : ∀ t ∈ coreTables.tables, Aiur.checkTable coreTables t = .ok () := by
  intro t ht
  simp only [coreTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply Aiur.checkTable_ok_of (checkNames_fieldsOnly _ _ (by simp [FieldsOnly, trit5InputsTable,
      trit5OutputsTable, byteInputsTable, int8SignedTable, byteIdTable, u5InputsTable, u5IdTable]))
      (by decide +kernel)
    intro row hrow
    simp only [trit5InputsTable, trit5OutputsTable, byteInputsTable, int8SignedTable, byteIdTable,
      u5InputsTable, u5IdTable, List.mem_map] at hrow
    obtain ⟨_, _, rfl⟩ := hrow
    simp [Aiur.Value.type, Aiur.Value.wellFormed, trit5InputsTable, trit5OutputsTable,
      byteInputsTable, int8SignedTable, byteIdTable, u5InputsTable, u5IdTable]

private theorem maps_ok : ∀ m ∈ coreTables.maps, Aiur.checkMap coreTables m = .ok () := by
  intro m hm
  simp only [coreTables, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_trit5Inputs find_trit5Outputs
      (by decide +kernel) (by decide +kernel)
      (by simp [trit5InputsTable, trit5OutputsTable]) (range_input_nodup 243 (by decide))
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_byteInputs find_int8Signed
      (by decide +kernel) (by decide +kernel)
      (by simp [byteInputsTable, int8SignedTable]) (range_input_nodup 256 (by decide))
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_byteInputs find_byteId
      (by decide +kernel) (by decide +kernel)
      (by simp [byteInputsTable, byteIdTable]) (range_input_nodup 256 (by decide))
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) find_u5Inputs find_u5Id
      (by decide +kernel) (by decide +kernel)
      (by simp [u5InputsTable, u5IdTable]) (range_input_nodup 32 (by decide))

theorem coreTables_checked : Aiur.typecheck coreTables = .ok () :=
  Aiur.typecheck_ok_of rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tables_ok maps_ok

def source : Generic.Source F := ⟨Emitted.program, coreTables, coreTables_checked⟩
abbrev W : SourceSemantics.World F := source.world

def Matches (prepared : Modules.Prepared program) : Prop :=
  prepared.environment.source.program = Emitted.program ∧
    prepared.environment.source.tables = coreTables

theorem Matches.source_eq {prepared : Modules.Prepared program} (m : Matches prepared) :
    prepared.environment.source = source := by
  obtain ⟨hp, ht⟩ := m
  cases hs : prepared.environment.source with
  | mk p t c => rw [hs] at hp ht; simp only at hp ht; subst hp ht; rfl

theorem Matches.world_eq {prepared : Modules.Prepared program} (m : Matches prepared) :
    prepared.environment.source.world = W := by
  rw [m.source_eq]

/-! ## Section 4: Static LUT Inversion, Negative Controls, & Direct `EvalFn` Soundness -/

private theorem emitted_fnNames_nodup : (Emitted.program.functions.map (·.name)).Nodup := by
  decide +kernel

private theorem unpackTrits5_not_fn : Emitted.program.sourceFunction? "BitNet158::unpack_trits5" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem decodeInt8_not_fn : Emitted.program.sourceFunction? "BitNet158::decode_int8" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem checkU8_not_fn : Emitted.program.sourceFunction? "BitNet158::check_u8" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem checkU5_not_fn : Emitted.program.sourceFunction? "BitNet158::check_u5" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem find_pack_lanes3 :
    Emitted.program.sourceFunction? "BitNet158::pack_lanes3" =
      some { types := [],
             params := Emitted.BitNet158.pack_lanes3.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.BitNet158.pack_lanes3.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.BitNet158.pack_lanes3) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_dot_tile5_packed3 :
    Emitted.program.sourceFunction? "BitNet158::dot_tile5_packed3" =
      some { types := [],
             params := Emitted.BitNet158.dot_tile5_packed3.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.BitNet158.dot_tile5_packed3.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.BitNet158.dot_tile5_packed3) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_dot_tile15_packed3 :
    Emitted.program.sourceFunction? "BitNet158::dot_tile15_packed3" =
      some { types := [],
             params := Emitted.BitNet158.dot_tile15_packed3.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.BitNet158.dot_tile15_packed3.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.BitNet158.dot_tile15_packed3) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_extract_lanes3 :
    Emitted.program.sourceFunction? "BitNet158::extract_lanes3" =
      some { types := [],
             params := Emitted.BitNet158.extract_lanes3.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.BitNet158.extract_lanes3.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.BitNet158.extract_lanes3) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

theorem lookup_unpackTrits5_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "BitNet158::unpack_trits5" [v] = .ok row) :
    ∃ wb : UInt8, isValidTritByte wb ∧ v = .field (wb.toNat : F) ∧
      (row.toValue : SourceValue F) = .tuple [
        .field (unpackTrit wb.toNat 0 : F),
        .field (unpackTrit wb.toNat 1 : F),
        .field (unpackTrit wb.toNat 2 : F),
        .field (unpackTrit wb.toNat 3 : F),
        .field (unpackTrit wb.toNat 4 : F)] := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  have hfind : coreTables.findMap? "BitNet158::unpack_trits5" = some unpackTrits5Map := by decide +kernel
  change coreTables.findMap? "BitNet158::unpack_trits5" = some map at found
  rw [hfind, Option.some.injEq] at found; subst found
  have hrows : coreTables.mapRows unpackTrits5Map = trit5InputsTable.rows.zip trit5OutputsTable.rows := by
    simp [Aiur.Program.mapRows, show unpackTrits5Map.input = "BitNet158::trit5_inputs" from rfl,
      show unpackTrits5Map.output = "BitNet158::trit5_outputs" from rfl, find_trit5Inputs, find_trit5Outputs]
  change (key, row) ∈ coreTables.mapRows unpackTrits5Map at mem
  rw [hrows] at mem
  simp only [trit5InputsTable, trit5OutputsTable] at mem
  obtain ⟨b, hb, hkr⟩ := mem_zip_map_iff.mp mem
  rw [List.mem_range] at hb
  simp only [Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  set wb : UInt8 := UInt8.ofNat b
  have hwb : wb.toNat = b := by simp [wb, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : b < 256)]
  have hval : isValidTritByte wb := by unfold isValidTritByte; rw [hwb]; exact hb
  have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
  have h0 := unpackTrit_bounds b 0; have h1 := unpackTrit_bounds b 1
  have h2 := unpackTrit_bounds b 2; have h3 := unpackTrit_bounds b 3
  have h4 := unpackTrit_bounds b 4
  refine ⟨wb, hval, by rw [hwb]; exact hv.symm, ?_⟩
  rw [hwb]
  simp only [Constant.toValue, Value.mapAddress, List.map]
  rw [goldilocksNat_cast (by omega) (by omega), goldilocksNat_cast (by omega) (by omega),
      goldilocksNat_cast (by omega) (by omega), goldilocksNat_cast (by omega) (by omega),
      goldilocksNat_cast (by omega) (by omega)]

theorem lookup_decodeInt8_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "BitNet158::decode_int8" [v] = .ok row) :
    ∃ ab : UInt8, v = .field (ab.toNat : F) ∧
      (row.toValue : SourceValue F) = .field (decodeInt8Byte ab.toNat : F) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  have hfind : coreTables.findMap? "BitNet158::decode_int8" = some decodeInt8Map := by decide +kernel
  change coreTables.findMap? "BitNet158::decode_int8" = some map at found
  rw [hfind, Option.some.injEq] at found; subst found
  have hrows : coreTables.mapRows decodeInt8Map = byteInputsTable.rows.zip int8SignedTable.rows := by
    simp [Aiur.Program.mapRows, show decodeInt8Map.input = "BitNet158::byte_inputs" from rfl,
      show decodeInt8Map.output = "BitNet158::int8_signed" from rfl, find_byteInputs, find_int8Signed]
  change (key, row) ∈ coreTables.mapRows decodeInt8Map at mem
  rw [hrows] at mem
  simp only [byteInputsTable, int8SignedTable] at mem
  obtain ⟨b, hb, hkr⟩ := mem_zip_map_iff.mp mem
  rw [List.mem_range] at hb
  simp only [Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  set ab : UInt8 := UInt8.ofNat b
  have hab : ab.toNat = b := by simp [ab, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb]
  have hi8 := decodeInt8Byte_isInt8 b
  rcases hi8 with ⟨hi8_1, hi8_2⟩
  have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
  refine ⟨ab, by rw [hab]; exact hv.symm, ?_⟩
  rw [hab]; simp only [Constant.toValue, Value.mapAddress]
  rw [goldilocksNat_cast (by omega) (by omega)]

theorem lookup_checkU8_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "BitNet158::check_u8" [v] = .ok row) :
    ∃ n : Nat, n < 256 ∧ v = .field (n : F) ∧ (row.toValue : SourceValue F) = .field (n : F) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  have hfind : coreTables.findMap? "BitNet158::check_u8" = some checkU8Map := by decide +kernel
  change coreTables.findMap? "BitNet158::check_u8" = some map at found
  rw [hfind, Option.some.injEq] at found; subst found
  have hrows : coreTables.mapRows checkU8Map = byteInputsTable.rows.zip byteIdTable.rows := by
    simp [Aiur.Program.mapRows, show checkU8Map.input = "BitNet158::byte_inputs" from rfl,
      show checkU8Map.output = "BitNet158::byte_id_out" from rfl, find_byteInputs, find_byteId]
  change (key, row) ∈ coreTables.mapRows checkU8Map at mem
  rw [hrows] at mem
  simp only [byteInputsTable, byteIdTable] at mem
  obtain ⟨n, hn, hkr⟩ := mem_zip_map_iff.mp mem
  rw [List.mem_range] at hn
  simp only [Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  exact ⟨n, hn, hv.symm, by simp [Constant.toValue, Value.mapAddress]⟩

theorem lookup_checkU5_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "BitNet158::check_u5" [v] = .ok row) :
    ∃ n : Nat, n < 32 ∧ v = .field (n : F) ∧ (row.toValue : SourceValue F) = .field (n : F) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  have hfind : coreTables.findMap? "BitNet158::check_u5" = some checkU5Map := by decide +kernel
  change coreTables.findMap? "BitNet158::check_u5" = some map at found
  rw [hfind, Option.some.injEq] at found; subst found
  have hrows : coreTables.mapRows checkU5Map = u5InputsTable.rows.zip u5IdTable.rows := by
    simp [Aiur.Program.mapRows, show checkU5Map.input = "BitNet158::u5_inputs" from rfl,
      show checkU5Map.output = "BitNet158::u5_id_out" from rfl, find_u5Inputs, find_u5Id]
  change (key, row) ∈ coreTables.mapRows checkU5Map at mem
  rw [hrows] at mem
  simp only [u5InputsTable, u5IdTable] at mem
  obtain ⟨n, hn, hkr⟩ := mem_zip_map_iff.mp mem
  rw [List.mem_range] at hn
  simp only [Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  exact ⟨n, hn, hv.symm, by simp [Constant.toValue, Value.mapAddress]⟩

/-- **Fail-Closed Negative Control Theorem (`unpack_trits5_rejects_invalid_bytes`)**:
EVERY invalid packed byte `n ∈ [243, modulus)` — specifically including all 13 invalid
bytes `243, 244, ..., 255` — has NO accepting derivation in `BitNet158::unpack_trits5`! -/
theorem unpack_trits5_rejects_invalid_bytes (n : Nat) (hge : 243 ≤ n) (hlt : n < modulus)
    {r : SourceValue F} {h h' : Heap F} :
    ¬ EvalFn W "BitNet158::unpack_trits5" [.field (n : F)] h r h' := by
  intro ev
  obtain ⟨row, hLook, _, _⟩ := evalFn_map_lookup_inv unpackTrits5_not_fn ev
  obtain ⟨wb, hval, hEq, _⟩ := lookup_unpackTrits5_inv hLook
  have hnat := IxCCAiurZkml.natCast_inj hlt (Nat.lt_trans wb.toNat_lt (by decide)) (Value.field.inj hEq)
  unfold isValidTritByte at hval
  omega

private theorem apply_computes {locs : Environment F Nat} {e : Generic.Expr F} {u : F}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalExpr W [] locs e h r h') (hc : ComputesAt W h locs e u) :
    r = .field u ∧ h' = h := hc r h' ev

/-- Exact `EvalFn` soundness of `BitNet158::pack_lanes3`. -/
theorem pack_lanes3_eval_sound {x0 x1 x2 : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "BitNet158::pack_lanes3" [.field x0, .field x1, .field x2] h r h') :
    ∃ a0 a1 a2 : UInt8,
      x0 = (a0.toNat : F) ∧ x1 = (a1.toNat : F) ∧ x2 = (a2.toNat : F) ∧
      r = .field (pack3LanesZ (decodeInt8Byte a0.toNat) (decodeInt8Byte a1.toNat)
                               (decodeInt8Byte a2.toNat) : F) ∧ h' = h := by
  have body := EvalFn.function_inv find_pack_lanes3 (by decide +kernel) ev
  dsimp only [Emitted.BitNet158.pack_lanes3] at body
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨v1, _, m1'', rfl, hV1, hN1⟩ := hA1.cons_inv
  obtain ⟨rfl, hm1''⟩ := computes_var (world := W) (h := h) (n := "a0") rfl v1 m1'' hV1; subst m1''
  obtain ⟨rfl, hm1'⟩ := hN1.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hF1
  obtain ⟨row1, hL1, rfl, hm1⟩ := evalFn_map_lookup_inv decodeInt8_not_fn hF1; subst m1
  obtain ⟨a0, hx0, hR1⟩ := lookup_decodeInt8_inv hL1
  rw [hR1, matchPattern_bind] at hM1; cases hM1
  simp only [List.cons_append, List.nil_append] at body
  obtain ⟨_, m2, _, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨v2, _, m2'', rfl, hV2, hN2⟩ := hA2.cons_inv
  obtain ⟨rfl, hm2''⟩ := computes_var (world := W) (h := h) (n := "a1") rfl v2 m2'' hV2; subst m2''
  obtain ⟨rfl, hm2'⟩ := hN2.nil_inv; subst m2'
  simp only [instanceName_plain_some] at hF2
  obtain ⟨row2, hL2, rfl, hm2⟩ := evalFn_map_lookup_inv decodeInt8_not_fn hF2; subst m2
  obtain ⟨a1, hx1, hR2⟩ := lookup_decodeInt8_inv hL2
  rw [hR2, matchPattern_bind] at hM2; cases hM2
  simp only [List.cons_append, List.nil_append] at body
  obtain ⟨_, m3, _, hC3, hM3, body⟩ := body.letValue_inv
  obtain ⟨vs3, m3', hA3, hF3⟩ := hC3.call_inv
  obtain ⟨v3, _, m3'', rfl, hV3, hN3⟩ := hA3.cons_inv
  obtain ⟨rfl, hm3''⟩ := computes_var (world := W) (h := h) (n := "a2") rfl v3 m3'' hV3; subst m3''
  obtain ⟨rfl, hm3'⟩ := hN3.nil_inv; subst m3'
  simp only [instanceName_plain_some] at hF3
  obtain ⟨row3, hL3, rfl, hm3⟩ := evalFn_map_lookup_inv decodeInt8_not_fn hF3; subst m3
  obtain ⟨a2, hx2, hR3⟩ := lookup_decodeInt8_inv hL3
  rw [hR3, matchPattern_bind] at hM3; cases hM3
  simp only [List.cons_append, List.nil_append] at body
  obtain ⟨rfl, rfl⟩ := apply_computes body
    (computes_add
      (computes_add (computes_var (n := "d0") rfl)
        (computes_mul (computes_lit 2097152) (computes_var (n := "d1") rfl)))
      (computes_mul (computes_lit 4398046511104) (computes_var (n := "d2") rfl)))
  refine ⟨a0, a1, a2, Value.field.inj hx0, Value.field.inj hx1, Value.field.inj hx2, ?_, rfl⟩
  congr 1; unfold pack3LanesZ laneStride laneStride2
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat]

private theorem matchPattern_5_bind (n0 n1 n2 n3 n4 : String) (v0 v1 v2 v3 v4 : SourceValue F) (h : Heap F) :
    W.matchPattern [] h (.tuple [.bind n0, .bind n1, .bind n2, .bind n3, .bind n4])
      (.tuple [v0, v1, v2, v3, v4]) =
      .ok (some [(n0, v0), (n1, v1), (n2, v2), (n3, v3), (n4, v4)]) := by
  simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]

private theorem step_let_unpack_trits5_idx {locs : Environment F Nat} {ws : List F} {i : Nat} {xw : F}
    {n0 n1 n2 n3 n4 : String} {rest : Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hw : locs.find? (·.1 == "w") = some ("w", .tuple (ws.map Value.field)))
    (hi : ws[i]? = some xw)
    (ev : EvalExpr W [] locs
      (.letValue (.tuple [.bind n0, .bind n1, .bind n2, .bind n3, .bind n4])
        (.call "BitNet158::unpack_trits5" (some []) [.index (.var "w") i]) rest) h r h') :
    ∃ wb : UInt8, isValidTritByte wb ∧ xw = (wb.toNat : F) ∧
      EvalExpr W []
        ((n0, .field (unpackTrit wb.toNat 0 : F)) ::
         (n1, .field (unpackTrit wb.toNat 1 : F)) ::
         (n2, .field (unpackTrit wb.toNat 2 : F)) ::
         (n3, .field (unpackTrit wb.toNat 3 : F)) ::
         (n4, .field (unpackTrit wb.toNat 4 : F)) :: locs) rest h r h' := by
  obtain ⟨_, m1, _, hC, hM, body⟩ := ev.letValue_inv
  obtain ⟨vs, m1', hA, hFn⟩ := hC.call_inv
  obtain ⟨v0, _, m0', rfl, hIdx, hNil⟩ := hA.cons_inv
  obtain ⟨rfl, hm0'⟩ := computes_idx_field (world := W) (h := h) hw hi v0 m0' hIdx; subst m0'
  obtain ⟨rfl, hm1'⟩ := hNil.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨row, hLook, rfl, hm1⟩ := evalFn_map_lookup_inv unpackTrits5_not_fn hFn; subst m1
  obtain ⟨wb, hval, hxw, hRow⟩ := lookup_unpackTrits5_inv hLook
  rw [hRow, matchPattern_5_bind] at hM; cases hM
  simp only [List.cons_append, List.nil_append] at body
  exact ⟨wb, hval, Value.field.inj hxw, body⟩

/-- Exact `EvalFn` soundness of `BitNet158::dot_tile15_packed3` (3 packed weight bytes = 15 trits ×
3 Kronecker lanes = 45 MACs with ONLY 3 table lookups!). -/
theorem dot_tile15_packed3_eval_sound {acc : F} {xws : List F}
    {a0s a1s a2s : List UInt8}
    (hwLen : xws.length = 3)
    (ha0Len : a0s.length = 15) (ha1Len : a1s.length = 15) (ha2Len : a2s.length = 15)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "BitNet158::dot_tile15_packed3"
      [.field acc, .tuple (xws.map Value.field),
       .tuple (((List.range 15).map fun i =>
         (pack3LanesZ (decodeInt8Byte (a0s[i]?.getD 0).toNat)
                      (decodeInt8Byte (a1s[i]?.getD 0).toNat)
                      (decodeInt8Byte (a2s[i]?.getD 0).toNat) : F)).map Value.field)] h r h') :
    ∃ ws : List UInt8, ws.length = 3 ∧ (∀ w ∈ ws, isValidTritByte w) ∧
      xws = ws.map (fun u => (u.toNat : F)) ∧
      r = .field (acc + (pack3LanesZ (bitnetDotZ ws a0s) (bitnetDotZ ws a1s) (bitnetDotZ ws a2s) : F)) ∧
      h' = h := by
  rcases xws with _ | ⟨xw0, _ | ⟨xw1, _ | ⟨xw2, _ | _⟩⟩⟩
  all_goals simp at hwLen
  rcases a0s with _ | ⟨x00, _ | ⟨x01, _ | ⟨x02, _ | ⟨x03, _ | ⟨x04,
    _ | ⟨x05, _ | ⟨x06, _ | ⟨x07, _ | ⟨x08, _ | ⟨x09,
    _ | ⟨x0a, _ | ⟨x0b, _ | ⟨x0c, _ | ⟨x0d, _ | ⟨x0e, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at ha0Len
  rcases a1s with _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | ⟨x14,
    _ | ⟨x15, _ | ⟨x16, _ | ⟨x17, _ | ⟨x18, _ | ⟨x19,
    _ | ⟨x1a, _ | ⟨x1b, _ | ⟨x1c, _ | ⟨x1d, _ | ⟨x1e, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at ha1Len
  rcases a2s with _ | ⟨x20, _ | ⟨x21, _ | ⟨x22, _ | ⟨x23, _ | ⟨x24,
    _ | ⟨x25, _ | ⟨x26, _ | ⟨x27, _ | ⟨x28, _ | ⟨x29,
    _ | ⟨x2a, _ | ⟨x2b, _ | ⟨x2c, _ | ⟨x2d, _ | ⟨x2e, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at ha2Len
  have body := EvalFn.function_inv find_dot_tile15_packed3 (by decide +kernel) ev
  dsimp only [Emitted.BitNet158.dot_tile15_packed3] at body
  set wsL : List F := [xw0, xw1, xw2]
  set pF : UInt8 → UInt8 → UInt8 → F := fun b0 b1 b2 =>
    (pack3LanesZ (decodeInt8Byte b0.toNat) (decodeInt8Byte b1.toNat) (decodeInt8Byte b2.toNat) : F)
  set psL : List F :=
    [pF x00 x10 x20, pF x01 x11 x21, pF x02 x12 x22, pF x03 x13 x23, pF x04 x14 x24,
     pF x05 x15 x25, pF x06 x16 x26, pF x07 x17 x27, pF x08 x18 x28, pF x09 x19 x29,
     pF x0a x1a x2a, pF x0b x1b x2b, pF x0c x1c x2c, pF x0d x1d x2d, pF x0e x1e x2e]
  change EvalExpr W [] [("acc", .field acc), ("w", .tuple (wsL.map Value.field)),
    ("p", .tuple (psL.map Value.field))] _ h r h' at body
  obtain ⟨w0, hv0, rfl, body⟩ := step_let_unpack_trits5_idx (i := 0) rfl rfl body
  obtain ⟨w1, hv1, rfl, body⟩ := step_let_unpack_trits5_idx (i := 1) rfl rfl body
  obtain ⟨w2, hv2, rfl, body⟩ := step_let_unpack_trits5_idx (i := 2) rfl rfl body
  obtain ⟨rfl, rfl⟩ := apply_computes body
    (computes_add
      (computes_add
        (computes_add
          (computes_add
            (computes_add
              (computes_add
                (computes_add
                  (computes_add
                    (computes_add
                      (computes_add
                        (computes_add
                          (computes_add
                            (computes_add
                              (computes_add
                                (computes_add (computes_var (n := "acc") rfl)
                                  (computes_mul (computes_var (n := "t0") rfl)  (computes_idx_field (n := "p") (i := 0)  rfl rfl)))
                                (computes_mul (computes_var (n := "t1") rfl)  (computes_idx_field (n := "p") (i := 1)  rfl rfl)))
                              (computes_mul (computes_var (n := "t2") rfl)  (computes_idx_field (n := "p") (i := 2)  rfl rfl)))
                            (computes_mul (computes_var (n := "t3") rfl)  (computes_idx_field (n := "p") (i := 3)  rfl rfl)))
                          (computes_mul (computes_var (n := "t4") rfl)  (computes_idx_field (n := "p") (i := 4)  rfl rfl)))
                        (computes_mul (computes_var (n := "t5") rfl)  (computes_idx_field (n := "p") (i := 5)  rfl rfl)))
                      (computes_mul (computes_var (n := "t6") rfl)  (computes_idx_field (n := "p") (i := 6)  rfl rfl)))
                    (computes_mul (computes_var (n := "t7") rfl)  (computes_idx_field (n := "p") (i := 7)  rfl rfl)))
                  (computes_mul (computes_var (n := "t8") rfl)  (computes_idx_field (n := "p") (i := 8)  rfl rfl)))
                (computes_mul (computes_var (n := "t9") rfl)  (computes_idx_field (n := "p") (i := 9)  rfl rfl)))
              (computes_mul (computes_var (n := "t10") rfl) (computes_idx_field (n := "p") (i := 10) rfl rfl)))
            (computes_mul (computes_var (n := "t11") rfl) (computes_idx_field (n := "p") (i := 11) rfl rfl)))
          (computes_mul (computes_var (n := "t12") rfl) (computes_idx_field (n := "p") (i := 12) rfl rfl)))
        (computes_mul (computes_var (n := "t13") rfl) (computes_idx_field (n := "p") (i := 13) rfl rfl)))
      (computes_mul (computes_var (n := "t14") rfl) (computes_idx_field (n := "p") (i := 14) rfl rfl)))
  refine ⟨[w0, w1, w2], rfl, ?_, rfl, ?_, rfl⟩
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · congr 1
    have hZero : acc = acc + (pack3LanesZ 0 0 0 : F) := by simp [pack3LanesZ]
    conv_lhs =>
      simp only [pF]
      rw [hZero]
      rw [add_pack3_step, add_pack3_step, add_pack3_step, add_pack3_step, add_pack3_step,
          add_pack3_step, add_pack3_step, add_pack3_step, add_pack3_step, add_pack3_step,
          add_pack3_step, add_pack3_step, add_pack3_step, add_pack3_step, add_pack3_step]
    congr 2
    congr 1 <;> simp only [bitnetDotZ, Int.zero_add, Int.add_zero, Int.add_assoc]

private theorem eval_check_u8_part {locs : Environment F Nat} {xs : List F} {i : Nat} {xi : F}
    {h h' : Heap F} {r : SourceValue F}
    (hp : locs.find? (·.1 == "parts") = some ("parts", .tuple (xs.map Value.field)))
    (hi : xs[i]? = some xi)
    (ev : EvalExpr W [] locs
      (.call "BitNet158::check_u8" (some []) [.index (.var "parts") i]) h r h') :
    ∃ n : Nat, n < 256 ∧ xi = (n : F) ∧ r = .field (n : F) ∧ h' = h := by
  obtain ⟨vs, m', hA, hFn⟩ := ev.call_inv
  obtain ⟨v0, _, m0', rfl, hIdx, hNil⟩ := hA.cons_inv
  obtain ⟨rfl, hm0'⟩ := computes_idx_field (world := W) (h := h) hp hi v0 m0' hIdx; subst m0'
  obtain ⟨rfl, hm'⟩ := hNil.nil_inv; subst m'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨row, hLook, rfl, rfl⟩ := evalFn_map_lookup_inv checkU8_not_fn hFn
  obtain ⟨n, hn, hxi, hRow⟩ := lookup_checkU8_inv hLook
  exact ⟨n, hn, Value.field.inj hxi, hRow, rfl⟩

private theorem eval_check_u5_part {locs : Environment F Nat} {xs : List F} {i : Nat} {xi : F}
    {h h' : Heap F} {r : SourceValue F}
    (hp : locs.find? (·.1 == "parts") = some ("parts", .tuple (xs.map Value.field)))
    (hi : xs[i]? = some xi)
    (ev : EvalExpr W [] locs
      (.call "BitNet158::check_u5" (some []) [.index (.var "parts") i]) h r h') :
    ∃ n : Nat, n < 32 ∧ xi = (n : F) ∧ r = .field (n : F) ∧ h' = h := by
  obtain ⟨vs, m', hA, hFn⟩ := ev.call_inv
  obtain ⟨v0, _, m0', rfl, hIdx, hNil⟩ := hA.cons_inv
  obtain ⟨rfl, hm0'⟩ := computes_idx_field (world := W) (h := h) hp hi v0 m0' hIdx; subst m0'
  obtain ⟨rfl, hm'⟩ := hNil.nil_inv; subst m'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨row, hLook, rfl, rfl⟩ := evalFn_map_lookup_inv checkU5_not_fn hFn
  obtain ⟨n, hn, hxi, hRow⟩ := lookup_checkU5_inv hLook
  exact ⟨n, hn, Value.field.inj hxi, hRow, rfl⟩

private theorem step_let_u21_lane {locs : Environment F Nat} {xs : List F}
    {i0 i1 i2 : Nat} {x0 x1 x2 : F} {nm : String} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (hp : locs.find? (·.1 == "parts") = some ("parts", .tuple (xs.map Value.field)))
    (h0 : xs[i0]? = some x0) (h1 : xs[i1]? = some x1) (h2 : xs[i2]? = some x2)
    (ev : EvalExpr W [] locs
      (.letValue (.bind nm)
        (.binary .add
          (.binary .add (.call "BitNet158::check_u8" (some []) [.index (.var "parts") i0])
            (.binary .mul (.literal 256) (.call "BitNet158::check_u8" (some []) [.index (.var "parts") i1])))
          (.binary .mul (.literal 65536) (.call "BitNet158::check_u5" (some []) [.index (.var "parts") i2])))
        rest) h r h') :
    ∃ u : Nat, u < laneStrideNat ∧
      EvalExpr W [] ((nm, .field (u : F)) :: locs) rest h r h' := by
  obtain ⟨val, m1, _, hExpr, hM, body⟩ := ev.letValue_inv
  obtain ⟨lhs01, rhs2, m01, h01, hR2, hop2⟩ := hExpr.binary_inv
  obtain ⟨lhs0, rhs1, m0, hL0, hR1, hop1⟩ := h01.binary_inv
  obtain ⟨n0, hn0, _, rfl, hm0⟩ := eval_check_u8_part hp h0 hL0; subst m0
  obtain ⟨c256, y1, m1a, hC1, hE1, hopM1⟩ := hR1.binary_inv
  obtain ⟨rfl, hm1a⟩ := hC1.literal_inv; subst m1a
  obtain ⟨n1, hn1, _, rfl, hm01⟩ := eval_check_u8_part hp h1 hE1; subst m01
  simp only [evalBinOp, Except.ok.injEq] at hopM1; subst hopM1
  simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
  obtain ⟨c65536, y2, m2a, hC2, hE2, hopM2⟩ := hR2.binary_inv
  obtain ⟨rfl, hm2a⟩ := hC2.literal_inv; subst m2a
  obtain ⟨n2, hn2, _, rfl, hm1⟩ := eval_check_u5_part hp h2 hE2; subst m1
  simp only [evalBinOp, Except.ok.injEq] at hopM2; subst hopM2
  simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
  set u : Nat := n0 + 256 * n1 + 65536 * n2
  have hu : u < laneStrideNat := by unfold u laneStrideNat; omega
  have huF : (n0 : F) + 256 * (n1 : F) + 65536 * (n2 : F) = (u : F) := by
    simp only [u, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [huF, matchPattern_bind] at hM; cases hM
  simp only [List.cons_append, List.nil_append] at body
  exact ⟨u, hu, body⟩

/-- Exact `EvalFn` soundness of `BitNet158::extract_lanes3`:
Given any packed accumulator `acc = (pack3LanesZ d0 d1 d2 : F)` with `|d_m| ≤ 2^19` (`K ≤ 4096`),
proves that `extract_lanes3(acc)` recovers `(d0, d1, d2)` **EXACTLY over `ℤ` with ZERO carry collision**! -/
theorem extract_lanes3_eval_sound {d0 d1 d2 : Int}
    (hd0 : -laneBias ≤ d0 ∧ d0 ≤ laneBias)
    (hd1 : -laneBias ≤ d1 ∧ d1 ≤ laneBias)
    (hd2 : -laneBias ≤ d2 ∧ d2 ≤ laneBias)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "BitNet158::extract_lanes3" [.field (pack3LanesZ d0 d1 d2 : F)] h r h') :
    r = .tuple [.field (d0 : F), .field (d1 : F), .field (d2 : F)] ∧ h' = h := by
  have body := EvalFn.function_inv find_extract_lanes3 (by decide +kernel) ev
  dsimp only [Emitted.BitNet158.extract_lanes3] at body
  -- parts = hint::<[Field; 9]>("bitnet.lanes3", acc)
  obtain ⟨partsV, m0, _, hHint, hM0, body⟩ := body.letValue_inv
  rw [Generic.SourceSemantics.evalExpr_hint_iff] at hHint
  obtain ⟨_, cParts, hKey, hTyped, rfl⟩ := hHint
  obtain ⟨_, hm0⟩ := hKey.var_inv; subst m0
  simp only [source, Generic.Source.world, Generic.sourceWorld, Generic.Ty.subst,
    Generic.Ty.toCore, List.replicate] at hTyped
  obtain ⟨xs, hlen9, hcParts⟩ := constant_typed_field_tuple (n := 9) hTyped
  rcases xs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hlen9
  rw [hcParts, matchPattern_bind] at hM0; cases hM0
  simp only [List.cons_append, List.nil_append] at body
  set pList : List F := [p0, p1, p2, p3, p4, p5, p6, p7, p8]
  obtain ⟨u0, hu0, body⟩ := step_let_u21_lane (xs := pList) (i0 := 0) (i1 := 1) (i2 := 2) (nm := "u0") rfl rfl rfl rfl body
  obtain ⟨u1, hu1, body⟩ := step_let_u21_lane (xs := pList) (i0 := 3) (i1 := 4) (i2 := 5) (nm := "u1") rfl rfl rfl rfl body
  obtain ⟨u2, hu2, body⟩ := step_let_u21_lane (xs := pList) (i0 := 6) (i1 := 7) (i2 := 8) (nm := "u2") rfl rfl rfl rfl body
  -- constrain_eq!(acc + 2305844108725846016, u0 + 2097152 * u1 + 4398046511104 * u2)
  obtain ⟨_, mEq, _, hEq, hMEq, body⟩ := body.letValue_inv
  obtain ⟨lx, mL, ry, hLx, hRy, hxy, _⟩ := evalExpr_assertEq_inv hEq
  obtain ⟨rfl, hmL⟩ := apply_computes hLx
    (computes_add (computes_var (n := "acc") rfl) (computes_lit 2305844108725846016)); subst mL
  obtain ⟨rfl, hmEq⟩ := apply_computes hRy
    (computes_add
      (computes_add (computes_var (n := "u0") rfl)
        (computes_mul (computes_lit 2097152) (computes_var (n := "u1") rfl)))
      (computes_mul (computes_lit 4398046511104) (computes_var (n := "u2") rfl))); subst mEq
  have hFieldEq := Value.field.inj hxy
  rw [matchPattern_wildcard] at hMEq; cases hMEq
  simp only [List.nil_append] at body
  -- return (u0 - 524288, u1 - 524288, u2 - 524288)
  obtain ⟨vals, hTup, rfl⟩ := body.tuple_inv
  obtain ⟨o0, _, mo0, rfl, ho0, hT1⟩ := hTup.cons_inv
  obtain ⟨rfl, hmo0⟩ := apply_computes ho0 (computes_sub (computes_var (n := "u0") rfl) (computes_lit 524288)); subst mo0
  obtain ⟨o1, _, mo1, rfl, ho1, hT2⟩ := hT1.cons_inv
  obtain ⟨rfl, hmo1⟩ := apply_computes ho1 (computes_sub (computes_var (n := "u1") rfl) (computes_lit 524288)); subst mo1
  obtain ⟨o2, _, mo2, rfl, ho2, hNil⟩ := hT2.cons_inv
  obtain ⟨rfl, hmo2⟩ := apply_computes ho2 (computes_sub (computes_var (n := "u2") rfl) (computes_lit 524288)); subst mo2
  obtain ⟨rfl, rfl⟩ := hNil.nil_inv
  have hEqCast : ((pack3LanesZ d0 d1 d2 + totalBias : Int) : F) =
      ((u0 + laneStrideNat * u1 + laneStride2Nat * u2 : Nat) : F) := by
    simpa only [totalBias, laneStrideNat, laneStride2Nat,
      Int.cast_add, Int.cast_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hFieldEq
  obtain ⟨hd0', hd1', hd2'⟩ := kronecker3_extract_exact hd0 hd1 hd2 hu0 hu1 hu2 hEqCast
  have hc : ∀ (u : Nat) (d : Int), (u : Int) - laneBias = d → (u : F) - (524288 : F) = (d : F) := by
    intro u d heq
    rw [← heq]; unfold laneBias; simp only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
  rw [hc u0 d0 hd0', hc u1 d1 hd1', hc u2 d2 hd2']
  exact ⟨rfl, rfl⟩

/-! ## Section 5: Headline AIR Soundness Theorem (`bitnet_kronecker3_air_sound`) -/

/-- Chained multi-tile AIR trace predicate for `BitNet158::dot_tile15_packed3` (`K = 15 * T ≤ 4096`). -/
def ChainedBitNetTile15Trace {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized) :
    F → List (List F) → List (List UInt8 × List UInt8 × List UInt8) → F → Prop
  | accIn, [], [], accOut => accIn = accOut
  | accIn, wT :: wRest, (a0T, a1T, a2T) :: aRest, accOut =>
    ∃ (accMid : F) (rom : WireROM F) (wires : List (WireValue F))
      (output : WireValue F) (rows : List (Circuit.Row F)),
      wT.length = 3 ∧ a0T.length = 15 ∧ a1T.length = 15 ∧ a2T.length = 15 ∧
      compiled.artifact.check rom ⟨"BitNet158::dot_tile15_packed3", wires, output⟩ rows = .ok () ∧
      DecodesValues specialized.program.enums wires
        (entryValues [.field accIn, .tuple (wT.map Value.field),
          .tuple (((List.range 15).map fun i =>
            (pack3LanesZ (decodeInt8Byte (a0T[i]?.getD 0).toNat)
                         (decodeInt8Byte (a1T[i]?.getD 0).toNat)
                         (decodeInt8Byte (a2T[i]?.getD 0).toNat) : F)).map Value.field)]) ∧
      output.decode specialized.program.enums = some (.field accMid) ∧
      ChainedBitNetTile15Trace compiled accMid wRest aRest accOut
  | _, _, _, _ => False

private theorem chainedBitNet_aux {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    (d0Acc d1Acc d2Acc : Int) (wTiles : List (List F))
    (aTiles : List (List UInt8 × List UInt8 × List UInt8)) (outF : F)
    (htrace : ChainedBitNetTile15Trace compiled (pack3LanesZ d0Acc d1Acc d2Acc : F) wTiles aTiles outF) :
    ∃ ws : List UInt8,
      ws.length = wTiles.flatten.length ∧
      (∀ w ∈ ws, isValidTritByte w) ∧
      5 * ws.length = (aTiles.map (·.1)).flatten.length ∧
      5 * ws.length = (aTiles.map (·.2.1)).flatten.length ∧
      5 * ws.length = (aTiles.map (·.2.2)).flatten.length ∧
      outF = (pack3LanesZ
        (d0Acc + bitnetDotZ ws (aTiles.map (·.1)).flatten)
        (d1Acc + bitnetDotZ ws (aTiles.map (·.2.1)).flatten)
        (d2Acc + bitnetDotZ ws (aTiles.map (·.2.2)).flatten) : F) := by
  induction wTiles generalizing aTiles d0Acc d1Acc d2Acc with
  | nil =>
    cases aTiles with
    | nil =>
      simp only [ChainedBitNetTile15Trace] at htrace
      refine ⟨[], rfl, by simp, rfl, rfl, rfl, ?_⟩
      simp [bitnetDotZ, htrace]
    | cons _ _ => exact False.elim htrace
  | cons wT wRest ih =>
    cases aTiles with
    | nil => exact False.elim htrace
    | cons aT aRest =>
      rcases aT with ⟨a0T, a1T, a2T⟩
      obtain ⟨accMid, rom, wires, output, rows, hw3, ha0, ha1, ha2, hchk, hargs, hdec, hrest⟩ := htrace
      obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled hchk hargs hdec
      obtain ⟨wsT, hws3, hvalT, _, hMid, _⟩ := dot_tile15_packed3_eval_sound hw3 ha0 ha1 ha2 hev
      cases hMid
      have hPackAdd :
          (pack3LanesZ d0Acc d1Acc d2Acc : F) +
            (pack3LanesZ (bitnetDotZ wsT a0T) (bitnetDotZ wsT a1T) (bitnetDotZ wsT a2T) : F) =
          (pack3LanesZ (d0Acc + bitnetDotZ wsT a0T) (d1Acc + bitnetDotZ wsT a1T)
                       (d2Acc + bitnetDotZ wsT a2T) : F) := by
        rw [← Int.cast_add]; congr 1; unfold pack3LanesZ laneStride laneStride2; omega
      rw [hPackAdd] at hrest
      obtain ⟨wsR, hlenW, hvalR, h50, h51, h52, hout⟩ :=
        ih (d0Acc + bitnetDotZ wsT a0T) (d1Acc + bitnetDotZ wsT a1T) (d2Acc + bitnetDotZ wsT a2T) aRest hrest
      refine ⟨wsT ++ wsR, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [List.flatten_cons, hw3, hws3, hlenW]
      · intro w hw; rcases List.mem_append.mp hw with h | h
        · exact hvalT w h
        · exact hvalR w h
      · simp only [List.length_append, List.map_cons, List.flatten_cons, hws3, ha0]; omega
      · simp only [List.length_append, List.map_cons, List.flatten_cons, hws3, ha1]; omega
      · simp only [List.length_append, List.map_cons, List.flatten_cons, hws3, ha2]; omega
      · simp only [List.map_cons, List.flatten_cons]
        rw [bitnetDotZ_append (by omega), bitnetDotZ_append (by omega), bitnetDotZ_append (by omega)]
        rw [hout]; congr 1; unfold pack3LanesZ laneStride laneStride2; omega

/-- **Headline Theorem (`bitnet_kronecker3_air_sound`)**:
Any accepting chained `BitNet158::dot_tile15_packed3` + `BitNet158::extract_lanes3` AIR trace
over `K = 15 * T ≤ 4096` ternary×INT8 weights proves:
1. Every packed weight byte lies strictly in `0..242` (`isValidTritByte`; invalid bytes `243..255` rejected).
2. All 3 Kronecker lanes decode **EXACTLY over `ℤ` with ZERO carry collision**:
   `decodeSigned out0 = bitnetDotZ ws a0`, `decodeSigned out1 = bitnetDotZ ws a1`,
   `decodeSigned out2 = bitnetDotZ ws a2`! -/
theorem bitnet_kronecker3_air_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {wTiles : List (List F)} {aTiles : List (List UInt8 × List UInt8 × List UInt8)}
    {accPacked out0 out1 out2 : F}
    {romE : WireROM F} {wiresE : List (WireValue F)} {outputE : WireValue F} {rowsE : List (Circuit.Row F)}
    (htrace : ChainedBitNetTile15Trace compiled 0 wTiles aTiles accPacked)
    (hk : (aTiles.map (·.1)).flatten.length ≤ maxK)
    (hExtChk : compiled.artifact.check romE ⟨"BitNet158::extract_lanes3", wiresE, outputE⟩ rowsE = .ok ())
    (hExtArgs : DecodesValues specialized.program.enums wiresE (entryValues [.field accPacked]))
    (hExtDec : outputE.decode specialized.program.enums =
      some (.tuple [.field out0, .field out1, .field out2])) :
    ∃ ws : List UInt8,
      (∀ w ∈ ws, isValidTritByte w) ∧
      decodeSigned out0 = bitnetDotZ ws (aTiles.map (·.1)).flatten ∧
      decodeSigned out1 = bitnetDotZ ws (aTiles.map (·.2.1)).flatten ∧
      decodeSigned out2 = bitnetDotZ ws (aTiles.map (·.2.2)).flatten := by
  have hZeroPack : (pack3LanesZ 0 0 0 : F) = 0 := by simp [pack3LanesZ]
  obtain ⟨ws, _, hval, h50, h51, h52, hacc⟩ :=
    chainedBitNet_aux compiled 0 0 0 wTiles aTiles accPacked (by simpa [hZeroPack] using htrace)
  simp only [Int.zero_add] at hacc
  set d0 := bitnetDotZ ws (aTiles.map (·.1)).flatten
  set d1 := bitnetDotZ ws (aTiles.map (·.2.1)).flatten
  set d2 := bitnetDotZ ws (aTiles.map (·.2.2)).flatten
  have hb0 := bitnetDotZ_bounds h50
  have hb1 := bitnetDotZ_bounds h51
  have hb2 := bitnetDotZ_bounds h52
  have hd0 : -laneBias ≤ d0 ∧ d0 ≤ laneBias := by unfold laneBias maxK at *; omega
  have hd1 : -laneBias ≤ d1 ∧ d1 ≤ laneBias := by unfold laneBias maxK at *; omega
  have hd2 : -laneBias ≤ d2 ∧ d2 ≤ laneBias := by unfold laneBias maxK at *; omega
  obtain ⟨value, _, ⟨_, _, hev⟩, hrep⟩ := compiled.check_sound hExtChk hExtArgs hExtDec
  have hvalEq : value = .tuple [.field out0, .field out1, .field out2] :=
    represents_tuple_fields_inv (xs := [out0, out1, out2]) hrep
  subst hvalEq
  rw [hacc] at hev
  obtain ⟨hRes, _⟩ := extract_lanes3_eval_sound hd0 hd1 hd2 hev
  simp only [Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at hRes
  rcases hRes with ⟨rfl, rfl, rfl⟩
  have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
  exact ⟨ws, hval,
    decodeSigned_intCast (by unfold laneBias at hd0; omega) (by unfold laneBias at hd0; omega),
    decodeSigned_intCast (by unfold laneBias at hd1; omega) (by unfold laneBias at hd1; omega),
    decodeSigned_intCast (by unfold laneBias at hd2; omega) (by unfold laneBias at hd2; omega)⟩

/-! ## Section 6: Axiom Audits -/

/-- info: 'IxCCAiurZkml.Quant.BitNet158.kronecker3_extract_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kronecker3_extract_exact

/-- info: 'IxCCAiurZkml.Quant.BitNet158.bitnet_kronecker3_air_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bitnet_kronecker3_air_sound

/-- info: 'IxCCAiurZkml.Quant.BitNet158.unpack_trits5_rejects_invalid_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unpack_trits5_rejects_invalid_bytes

end IxCCAiurZkml.Quant.BitNet158
