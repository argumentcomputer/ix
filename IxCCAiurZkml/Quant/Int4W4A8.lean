import IxCCAiurZkml.Common

/-! # Track D Deliverable 1: `INT4` / `W4A8` (`2×INT4/byte` Static LUT × `INT8`/`FP8` Activations)

Formal Aiur circuit and Mathlib-free machine-checked Lean 4 soundness proofs for
`W4A8` (`AWQ`/`GPTQ`/`QuaRot`-compatible) quantized matrix-vector and dot-product
kernels over Goldilocks `F = ZMod (2^64 - 2^32 + 1)`:

- **`256`-row static LUT (`unpack_int4_pair`)** unpacking **2 signed two's-complement
  `INT4` weights per byte** (`[-8, 7] × [-8, 7]`), cutting weight stream width and
  weight lookup count by **`2×`** relative to `INT8` / `FP8`.
- **Drop-in `INT8` & `FP8 E4M3FN` activations** via compact `≤ 256`-row static LUTs
  (`decode_int8`: `256` rows; `decode_fp8`: `254` rows omitting NaN bytes `0x7F`/`0xFF`),
  with **zero dependency** on `UInt8`'s `526,592`-row static tables.
- **Exact single-limb Goldilocks quire soundness (`int4_w4a8_dot_no_overflow`,
  `int4_w4a8_fp8_dot_no_overflow`)**:
  - `W4A8-INT8`: `|w_i * a_i| ≤ 8 * 128 = 1024`, exact with zero modular wraparound
    up to `K ≤ 2^52` (`Int32`-exact for `K < 2^21`).
  - `W4A8-FP8`: `|w_i * decodeE4M3FNScaled(a_i)| ≤ 8 * 229376 = 1,835,008` (quantum `2^-9`),
    exact in both Goldilocks and signed `Int64` up to `K ≤ 2^42`.
- **Full Formal Aiur `EvalFn` + `Optimized.GenericArtifact` / `Optimized.ModulesArtifact`
  AIR soundness** + fail-closed negative-control theorems rejecting out-of-range bytes
  (`≥ 256`) and `FP8` NaN bytes (`0x7F`/`0xFF`).

Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`; Mathlib-free; standard axioms only.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Quant.Int4W4A8

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library.U8.StaticTables
open IxCCAiurZkml

/-! ## Section 1: Pure Mathlib-Free Arithmetic & `W4A8` Specification -/

/-- Exact signed 4-bit integer range `[-8, 7]`. -/
def isInt4 (z : Int) : Prop := -8 ≤ z ∧ z ≤ 7

/-- Exact signed 8-bit integer range `[-128, 127]`. -/
def isInt8 (z : Int) : Prop := -128 ≤ z ∧ z ≤ 127

/-- Exact signed 32-bit integer range `[-2^31, 2^31 - 1]`. -/
def isInt32 (z : Int) : Prop := -(2147483648 : Int) ≤ z ∧ z ≤ 2147483647

/-- Exact signed 64-bit integer range `[-2^63, 2^63 - 1]`. -/
def isInt64 (z : Int) : Prop :=
  -(9223372036854775808 : Int) ≤ z ∧ z ≤ 9223372036854775807

/-- A byte `b : UInt8` is finite in OCP `FP8 E4M3FN` iff it is neither `0x7F` nor `0xFF`. -/
def isFiniteFp8 (b : UInt8) : Prop := b ≠ 0x7F ∧ b ≠ 0xFF

/-- Maximum `W4A8-INT8` dot-product length for zero Goldilocks wraparound (`K ≤ 2^52`). -/
abbrev maxKInt8 : Nat := 4503599627370496

/-- Maximum `W4A8-INT8` dot-product length fitting strictly in signed `Int32` (`K < 2^21`). -/
abbrev maxKInt32 : Nat := 2097152

/-- Maximum `W4A8-FP8` dot-product length for zero Goldilocks wraparound & `Int64` fit (`K ≤ 2^42`). -/
abbrev maxKFp8 : Nat := 4398046511104

/-- Mathlib-free bilinear magnitude bound: `|a| ≤ M ∧ |b| ≤ N → |a * b| ≤ M * N`. -/
theorem int_mul_abs_le {a b M N : Int} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (ha1 : -M ≤ a) (ha2 : a ≤ M) (hb1 : -N ≤ b) (hb2 : b ≤ N) :
    -(M * N) ≤ a * b ∧ a * b ≤ M * N := by
  have hab : a.natAbs ≤ M.toNat := by omega
  have hbb : b.natAbs ≤ N.toNat := by omega
  have hprod : (a * b).natAbs ≤ M.toNat * N.toNat := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hab hbb
  have hMN : ((M.toNat * N.toNat : Nat) : Int) = M * N := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg hM, Int.toNat_of_nonneg hN]
  have hle : ((a * b).natAbs : Int) ≤ M * N := by
    rw [← hMN]
    exact Int.ofNat_le.mpr hprod
  rcases Int.natAbs_eq (a * b) with hpos | hneg
  · constructor <;> omega
  · constructor <;> omega

/-- Canonical Goldilocks `Nat` representative of a signed integer `z ∈ [-(p-1)/2, (p-1)/2]`. -/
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

/-- Decode a 4-bit two's-complement nibble `n ∈ [0, 15]` to signed `INT4 ∈ [-8, 7]`. -/
def decodeInt4Nibble (n : Nat) : Int :=
  let r := n % 16
  if r < 8 then (r : Int) else (r : Int) - 16

/-- Low signed `INT4` weight (bits `0..3`) packed in byte `b`. -/
def unpackInt4Lo (b : Nat) : Int := decodeInt4Nibble (b % 16)

/-- High signed `INT4` weight (bits `4..7`) packed in byte `b`. -/
def unpackInt4Hi (b : Nat) : Int := decodeInt4Nibble ((b / 16) % 16)

/-- Pack two signed `INT4` nibbles `w0, w1 ∈ [-8, 7]` into one byte `0..255`. -/
def packInt4Pair (w0 w1 : Int) : UInt8 :=
  let n0 : Nat := if w0 < 0 then (w0 + 16).toNat else w0.toNat
  let n1 : Nat := if w1 < 0 then (w1 + 16).toNat else w1.toNat
  UInt8.ofNat ((n0 % 16) + 16 * (n1 % 16))

/-- Decode an 8-bit two's-complement byte `b ∈ [0, 255]` to signed `INT8 ∈ [-128, 127]`. -/
def decodeInt8Byte (b : Nat) : Int :=
  let r := b % 256
  if r < 128 then (r : Int) else (r : Int) - 256

/-- Encode a signed `INT8` integer `z ∈ [-128, 127]` to its two's-complement byte. -/
def encodeInt8Byte (z : Int) : UInt8 :=
  UInt8.ofNat (if z < 0 then (z + 256).toNat else z.toNat)

/-- Exact OCP `FP8 E4M3FN` scaled integer value `decodeE4M3FN(b) * 2^9 ∈ [-229376, 229376]`
(matches `IxCCAiurZkml.Float.Fp8Quire.decodeE4M3FNScaled` and `IxCC/IxFP/Spec/MLFormats.lean`). -/
def decodeE4M3FNScaled (b : Nat) : Int :=
  let s := (b / 128) % 2
  let e := (b / 8) % 16
  let m := b % 8
  let mag : Nat := if e = 0 then m else (8 + m) * 2 ^ (e - 1)
  if s = 1 then -(mag : Int) else (mag : Int)

/-- All 254 finite OCP `FP8 E4M3FN` byte codes (`0x7F = 127` and `0xFF = 255` omitted!). -/
def finiteFp8Codes : List Nat :=
  (List.range 256).filter fun b => b != 127 && b != 255

theorem decodeInt4Nibble_isInt4 (n : Nat) : isInt4 (decodeInt4Nibble n) := by
  unfold isInt4 decodeInt4Nibble
  have hr : n % 16 < 16 := Nat.mod_lt n (by decide)
  by_cases h : n % 16 < 8 <;> simp only [h, ↓reduceIte] <;> omega

theorem unpackInt4Lo_isInt4 (b : Nat) : isInt4 (unpackInt4Lo b) :=
  decodeInt4Nibble_isInt4 (b % 16)

theorem unpackInt4Hi_isInt4 (b : Nat) : isInt4 (unpackInt4Hi b) :=
  decodeInt4Nibble_isInt4 ((b / 16) % 16)

theorem decodeInt8Byte_isInt8 (b : Nat) : isInt8 (decodeInt8Byte b) := by
  unfold isInt8 decodeInt8Byte
  have hr : b % 256 < 256 := Nat.mod_lt b (by decide)
  by_cases h : b % 256 < 128 <;> simp only [h, ↓reduceIte] <;> omega

private theorem decodeE4M3FNScaled_bounds_fin :
    ∀ i : Fin 256, i.val ≠ 127 → i.val ≠ 255 →
      -(229376 : Int) ≤ decodeE4M3FNScaled i.val ∧ decodeE4M3FNScaled i.val ≤ 229376 := by
  decide +kernel

theorem decodeE4M3FNScaled_bounds {b : UInt8} (hf : isFiniteFp8 b) :
    -(229376 : Int) ≤ decodeE4M3FNScaled b.toNat ∧ decodeE4M3FNScaled b.toNat ≤ 229376 := by
  have h127 : b.toNat ≠ 127 := fun h => hf.1 (UInt8.toNat_inj.mp h)
  have h255 : b.toNat ≠ 255 := fun h => hf.2 (UInt8.toNat_inj.mp h)
  exact decodeE4M3FNScaled_bounds_fin ⟨b.toNat, b.toNat_lt⟩ h127 h255

theorem w4a8_i8_prod_bounds {w a : Int} (hw : isInt4 w) (ha : isInt8 a) :
    -(1024 : Int) ≤ w * a ∧ w * a ≤ 1024 := by
  rcases hw with ⟨hw1, hw2⟩
  rcases ha with ⟨ha1, ha2⟩
  exact int_mul_abs_le (M := 8) (N := 128) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

theorem w4a8_fp8_prod_bounds {w : Int} {a : UInt8} (hw : isInt4 w) (ha : isFiniteFp8 a) :
    -(1835008 : Int) ≤ w * decodeE4M3FNScaled a.toNat ∧
      w * decodeE4M3FNScaled a.toNat ≤ 1835008 := by
  rcases hw with ⟨hw1, hw2⟩
  obtain ⟨ha1, ha2⟩ := decodeE4M3FNScaled_bounds ha
  exact int_mul_abs_le (M := 8) (N := 229376) (by omega) (by omega)
    (by omega) (by omega) ha1 ha2

/-- Exact `ℤ` `W4A8-INT8` dot product over packed weight bytes (`2` INT4s per byte)
and signed `INT8` activation bytes (`aBytes.length = 2 * wBytes.length`). -/
def w4a8DotI8Z : List UInt8 → List UInt8 → Int
  | wb :: ws, a0 :: a1 :: as =>
      unpackInt4Lo wb.toNat * decodeInt8Byte a0.toNat +
      unpackInt4Hi wb.toNat * decodeInt8Byte a1.toNat +
      w4a8DotI8Z ws as
  | _, _ => 0

/-- Exact `ℤ` `W4A8-FP8` dot product (quantum `2^-9`) over packed weight bytes
(`2` INT4s per byte) and finite `FP8 E4M3FN` activation bytes. -/
def w4a8DotFp8ScaledZ : List UInt8 → List UInt8 → Int
  | wb :: ws, a0 :: a1 :: as =>
      unpackInt4Lo wb.toNat * decodeE4M3FNScaled a0.toNat +
      unpackInt4Hi wb.toNat * decodeE4M3FNScaled a1.toNat +
      w4a8DotFp8ScaledZ ws as
  | _, _ => 0

theorem w4a8DotI8Z_append {w1 w2 a1 a2 : List UInt8} (h : 2 * w1.length = a1.length) :
    w4a8DotI8Z (w1 ++ w2) (a1 ++ a2) = w4a8DotI8Z w1 a1 + w4a8DotI8Z w2 a2 := by
  induction w1 generalizing a1 with
  | nil =>
    cases a1 with
    | nil => simp [w4a8DotI8Z]
    | cons _ _ => simp at h
  | cons wb ws ih =>
    rcases a1 with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · simp at h
    · simp at h
    · simp only [List.cons_append, w4a8DotI8Z]
      rw [ih (by simp at h; omega)]
      omega

theorem w4a8DotFp8ScaledZ_append {w1 w2 a1 a2 : List UInt8} (h : 2 * w1.length = a1.length) :
    w4a8DotFp8ScaledZ (w1 ++ w2) (a1 ++ a2) =
      w4a8DotFp8ScaledZ w1 a1 + w4a8DotFp8ScaledZ w2 a2 := by
  induction w1 generalizing a1 with
  | nil =>
    cases a1 with
    | nil => simp [w4a8DotFp8ScaledZ]
    | cons _ _ => simp at h
  | cons wb ws ih =>
    rcases a1 with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
    · simp at h
    · simp at h
    · simp only [List.cons_append, w4a8DotFp8ScaledZ]
      rw [ih (by simp at h; omega)]
      omega

theorem w4a8DotI8Z_bounds {ws as : List UInt8} (hlen : 2 * ws.length = as.length) :
    -((as.length : Int) * 1024) ≤ w4a8DotI8Z ws as ∧
      w4a8DotI8Z ws as ≤ (as.length : Int) * 1024 := by
  induction ws generalizing as with
  | nil =>
    cases as with
    | nil => simp [w4a8DotI8Z]
    | cons _ _ => simp at hlen
  | cons wb ws ih =>
    rcases as with _ | ⟨a0, _ | ⟨a1, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · have h0 := w4a8_i8_prod_bounds (unpackInt4Lo_isInt4 wb.toNat) (decodeInt8Byte_isInt8 a0.toNat)
      have h1 := w4a8_i8_prod_bounds (unpackInt4Hi_isInt4 wb.toNat) (decodeInt8Byte_isInt8 a1.toNat)
      have hr := ih (as := rest) (by simp at hlen; omega)
      simp only [w4a8DotI8Z, List.length_cons]
      omega

theorem w4a8DotFp8ScaledZ_bounds {ws as : List UInt8} (hlen : 2 * ws.length = as.length)
    (hfin : ∀ a ∈ as, isFiniteFp8 a) :
    -((as.length : Int) * 1835008) ≤ w4a8DotFp8ScaledZ ws as ∧
      w4a8DotFp8ScaledZ ws as ≤ (as.length : Int) * 1835008 := by
  induction ws generalizing as with
  | nil =>
    cases as with
    | nil => simp [w4a8DotFp8ScaledZ]
    | cons _ _ => simp at hlen
  | cons wb ws ih =>
    rcases as with _ | ⟨a0, _ | ⟨a1, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · have h0 := w4a8_fp8_prod_bounds (unpackInt4Lo_isInt4 wb.toNat) (hfin a0 (by simp))
      have h1 := w4a8_fp8_prod_bounds (unpackInt4Hi_isInt4 wb.toNat) (hfin a1 (by simp))
      have hr := ih (as := rest) (by simp at hlen; omega) (fun x hx => hfin x (by simp [hx]))
      simp only [w4a8DotFp8ScaledZ, List.length_cons]
      omega

/-- **Exact Single-Limb Goldilocks Quire Non-Overflow Theorem (`int4_w4a8_dot_no_overflow`)**:
For any `W4A8-INT8` dot product of length `K = aBytes.length = 2 * wBytes.length ≤ 2^52`:
1. The exact `ℤ` sum lies strictly within `[-(p-1)/2, (p-1)/2]` (ZERO Goldilocks wraparound!).
2. `decodeSigned (w4a8DotI8Z wBytes aBytes : F) = w4a8DotI8Z wBytes aBytes`.
3. Whenever `K < 2^21 = 2,097,152`, the exact sum fits strictly inside signed `Int32`. -/
theorem int4_w4a8_dot_no_overflow {wBytes aBytes : List UInt8}
    (hlen : 2 * wBytes.length = aBytes.length) (hk : aBytes.length ≤ maxKInt8) :
    -(halfModulus : Int) ≤ w4a8DotI8Z wBytes aBytes ∧
      w4a8DotI8Z wBytes aBytes ≤ (halfModulus : Int) ∧
      decodeSigned (w4a8DotI8Z wBytes aBytes : F) = w4a8DotI8Z wBytes aBytes ∧
      (aBytes.length < maxKInt32 → isInt32 (w4a8DotI8Z wBytes aBytes)) := by
  have hb := w4a8DotI8Z_bounds hlen
  have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
  have hlo : -(halfModulus : Int) ≤ w4a8DotI8Z wBytes aBytes := by unfold maxKInt8 at hk; omega
  have hhi : w4a8DotI8Z wBytes aBytes ≤ (halfModulus : Int) := by unfold maxKInt8 at hk; omega
  refine ⟨hlo, hhi, decodeSigned_intCast hlo hhi, ?_⟩
  intro hlt
  unfold isInt32 maxKInt32 at *
  omega

/-- **Exact Single-Limb Goldilocks & `Int64` Quire Theorem (`int4_w4a8_fp8_dot_no_overflow`)**:
For any `W4A8-FP8` dot product (quantum `2^-9`) of length `K = aBytes.length ≤ 2^42` over
finite OCP `FP8 E4M3FN` activations:
1. Zero Goldilocks modular wraparound (`|sum| ≤ halfModulus`).
2. Fits strictly inside signed `Int64`.
3. `decodeSigned (w4a8DotFp8ScaledZ wBytes aBytes : F) = w4a8DotFp8ScaledZ wBytes aBytes`. -/
theorem int4_w4a8_fp8_dot_no_overflow {wBytes aBytes : List UInt8}
    (hlen : 2 * wBytes.length = aBytes.length) (hk : aBytes.length ≤ maxKFp8)
    (hfin : ∀ a ∈ aBytes, isFiniteFp8 a) :
    -(halfModulus : Int) ≤ w4a8DotFp8ScaledZ wBytes aBytes ∧
      w4a8DotFp8ScaledZ wBytes aBytes ≤ (halfModulus : Int) ∧
      isInt64 (w4a8DotFp8ScaledZ wBytes aBytes) ∧
      decodeSigned (w4a8DotFp8ScaledZ wBytes aBytes : F) = w4a8DotFp8ScaledZ wBytes aBytes := by
  have hb := w4a8DotFp8ScaledZ_bounds hlen hfin
  have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
  have hlo : -(halfModulus : Int) ≤ w4a8DotFp8ScaledZ wBytes aBytes := by unfold maxKFp8 at hk; omega
  have hhi : w4a8DotFp8ScaledZ wBytes aBytes ≤ (halfModulus : Int) := by unfold maxKFp8 at hk; omega
  refine ⟨hlo, hhi, ⟨by unfold maxKFp8 at hk; omega, by unfold maxKFp8 at hk; omega⟩,
    decodeSigned_intCast hlo hhi⟩

/-! ## Section 2: Formal Aiur `Int4W4A8` Circuit (Compact `256`-Row `2×INT4` Static LUT) -/

def declarations : Modules.Program Nat := aiur_library% ⟦
module Int4W4A8 {
  table byte_inputs: (Field,) {}
  table int4_pairs: (Field, Field) {}
  table int8_signed: Field {}
  table fp8_inputs: (Field,) {}
  table fp8_scaled: Field {}

  map unpack_int4_pair(b: Field) -> (Field, Field) = byte_inputs => int4_pairs;
  map decode_int8(b: Field) -> Field = byte_inputs => int8_signed;
  map decode_fp8(b: Field) -> Field = fp8_inputs => fp8_scaled;

  -- Single packed weight byte (`2` signed INT4 weights) × `2` checked INT8 activation bytes.
  fn mac2_i8(acc: Field, wb: Field, a0: Field, a1: Field) -> Field {
    let (w0, w1) = unpack_int4_pair(wb);
    let d0 = decode_int8(a0);
    let d1 = decode_int8(a1);
    acc + w0 * d0 + w1 * d1
  }

  -- Single packed weight byte (`2` signed INT4 weights) × `2` checked FP8 E4M3FN activation bytes.
  fn mac2_fp8(acc: Field, wb: Field, a0: Field, a1: Field) -> Field {
    let (w0, w1) = unpack_int4_pair(wb);
    let d0 = decode_fp8(a0);
    let d1 = decode_fp8(a1);
    acc + w0 * d0 + w1 * d1
  }

  -- Flat 16-MAC checked `W4A8-INT8` tile: 8 packed weight bytes + 16 INT8 bytes (`24` lookups vs `32`).
  fn dot_tile16_i8(acc: Field, w: [Field; 8], a: [Field; 16]) -> Field {
    let (u0, v0) = unpack_int4_pair(w[0]);
    let (u1, v1) = unpack_int4_pair(w[1]);
    let (u2, v2) = unpack_int4_pair(w[2]);
    let (u3, v3) = unpack_int4_pair(w[3]);
    let (u4, v4) = unpack_int4_pair(w[4]);
    let (u5, v5) = unpack_int4_pair(w[5]);
    let (u6, v6) = unpack_int4_pair(w[6]);
    let (u7, v7) = unpack_int4_pair(w[7]);
    acc
      + u0 * decode_int8(a[0])  + v0 * decode_int8(a[1])
      + u1 * decode_int8(a[2])  + v1 * decode_int8(a[3])
      + u2 * decode_int8(a[4])  + v2 * decode_int8(a[5])
      + u3 * decode_int8(a[6])  + v3 * decode_int8(a[7])
      + u4 * decode_int8(a[8])  + v4 * decode_int8(a[9])
      + u5 * decode_int8(a[10]) + v5 * decode_int8(a[11])
      + u6 * decode_int8(a[12]) + v6 * decode_int8(a[13])
      + u7 * decode_int8(a[14]) + v7 * decode_int8(a[15])
  }

  -- Self-contained verified 16-MAC checked `W4A8-INT8` tile.
  fn verify_dot_tile16_i8(w: [Field; 8], a: [Field; 16], expected: Field) -> Field {
    let sum = dot_tile16_i8(0, w, a);
    constrain_eq!(sum, expected, "w4a8_i8 tile16 dot mismatch");
    1
  }

  -- Flat 16-MAC checked `W4A8-FP8` tile: 8 packed weight bytes + 16 FP8 E4M3FN bytes (rejects NaNs!).
  fn dot_tile16_fp8(acc: Field, w: [Field; 8], a: [Field; 16]) -> Field {
    let (u0, v0) = unpack_int4_pair(w[0]);
    let (u1, v1) = unpack_int4_pair(w[1]);
    let (u2, v2) = unpack_int4_pair(w[2]);
    let (u3, v3) = unpack_int4_pair(w[3]);
    let (u4, v4) = unpack_int4_pair(w[4]);
    let (u5, v5) = unpack_int4_pair(w[5]);
    let (u6, v6) = unpack_int4_pair(w[6]);
    let (u7, v7) = unpack_int4_pair(w[7]);
    acc
      + u0 * decode_fp8(a[0])  + v0 * decode_fp8(a[1])
      + u1 * decode_fp8(a[2])  + v1 * decode_fp8(a[3])
      + u2 * decode_fp8(a[4])  + v2 * decode_fp8(a[5])
      + u3 * decode_fp8(a[6])  + v3 * decode_fp8(a[7])
      + u4 * decode_fp8(a[8])  + v4 * decode_fp8(a[9])
      + u5 * decode_fp8(a[10]) + v5 * decode_fp8(a[11])
      + u6 * decode_fp8(a[12]) + v6 * decode_fp8(a[13])
      + u7 * decode_fp8(a[14]) + v7 * decode_fp8(a[15])
  }

  -- Self-contained verified 16-MAC checked `W4A8-FP8` tile.
  fn verify_dot_tile16_fp8(w: [Field; 8], a: [Field; 16], expected: Field) -> Field {
    let sum = dot_tile16_fp8(0, w, a);
    constrain_eq!(sum, expected, "w4a8_fp8 tile16 dot mismatch");
    1
  }

  -- Shared-activation 16-MAC `W4` tile (`0.5` lookups/MAC: only 8 weight lookups for 16 MACs!).
  fn dot_tile16_w4_shared(acc: Field, w: [Field; 8], a: [Field; 16]) -> Field {
    let (u0, v0) = unpack_int4_pair(w[0]);
    let (u1, v1) = unpack_int4_pair(w[1]);
    let (u2, v2) = unpack_int4_pair(w[2]);
    let (u3, v3) = unpack_int4_pair(w[3]);
    let (u4, v4) = unpack_int4_pair(w[4]);
    let (u5, v5) = unpack_int4_pair(w[5]);
    let (u6, v6) = unpack_int4_pair(w[6]);
    let (u7, v7) = unpack_int4_pair(w[7]);
    acc
      + u0 * a[0]  + v0 * a[1]
      + u1 * a[2]  + v1 * a[3]
      + u2 * a[4]  + v2 * a[5]
      + u3 * a[6]  + v3 * a[7]
      + u4 * a[8]  + v4 * a[9]
      + u5 * a[10] + v5 * a[11]
      + u6 * a[12] + v6 * a[13]
      + u7 * a[14] + v7 * a[15]
  }
}
⟧

def lutTables : List (Generic.Table Nat) := [
  ⟨"byte_inputs", .tuple [.field], (List.range 256).map fun b => .tuple [.literal b]⟩,
  ⟨"int4_pairs", .tuple [.field, .field], (List.range 256).map fun b =>
    .tuple [.literal (goldilocksNat (unpackInt4Lo b)), .literal (goldilocksNat (unpackInt4Hi b))]⟩,
  ⟨"int8_signed", .field, (List.range 256).map fun b =>
    .literal (goldilocksNat (decodeInt8Byte b))⟩,
  ⟨"fp8_inputs", .tuple [.field], finiteFp8Codes.map fun b => .tuple [.literal b]⟩,
  ⟨"fp8_scaled", .field, finiteFp8Codes.map fun b =>
    .literal (goldilocksNat (decodeE4M3FNScaled b))⟩
]

/-- Full `Modules.Program F` over Goldilocks for `Int4W4A8`. -/
def program : Modules.Program F :=
  let populated : Modules.Program Nat :=
    { declarations with modules := declarations.modules.map fun m =>
      { m with body := match m.body with
        | .definitions d => .definitions { d with program.tables := lutTables }
        | body => body } }
  populated.toField F

def publicEntries : List String := [
  "Int4W4A8::mac2_i8",
  "Int4W4A8::mac2_fp8",
  "Int4W4A8::dot_tile16_i8",
  "Int4W4A8::verify_dot_tile16_i8",
  "Int4W4A8::dot_tile16_fp8",
  "Int4W4A8::verify_dot_tile16_fp8",
  "Int4W4A8::dot_tile16_w4_shared"
]

/-! ## Section 3: Emitted Prepared Source & Kernel-Checked Compact Static Tables -/

section Emit
open Lean Elab Command in
run_cmd emitZkmlProgram `IxCCAiurZkml.Quant.Int4W4A8.Emitted program publicEntries false
end Emit

private def byteInputsTable : Aiur.Table F :=
  { name := "Int4W4A8::byte_inputs", rowType := .tuple [.field],
    rows := (List.range 256).map fun (b : Nat) => .tuple [.field (b : F)] }

private def int4PairsTable : Aiur.Table F :=
  { name := "Int4W4A8::int4_pairs", rowType := .tuple [.field, .field],
    rows := (List.range 256).map fun (b : Nat) =>
      .tuple [.field ((goldilocksNat (unpackInt4Lo b) : Nat) : F),
              .field ((goldilocksNat (unpackInt4Hi b) : Nat) : F)] }

private def int8SignedTable : Aiur.Table F :=
  { name := "Int4W4A8::int8_signed", rowType := .field,
    rows := (List.range 256).map fun (b : Nat) =>
      .field ((goldilocksNat (decodeInt8Byte b) : Nat) : F) }

private def fp8InputsTable : Aiur.Table F :=
  { name := "Int4W4A8::fp8_inputs", rowType := .tuple [.field],
    rows := finiteFp8Codes.map fun (b : Nat) => .tuple [.field (b : F)] }

private def fp8ScaledTable : Aiur.Table F :=
  { name := "Int4W4A8::fp8_scaled", rowType := .field,
    rows := finiteFp8Codes.map fun (b : Nat) =>
      .field ((goldilocksNat (decodeE4M3FNScaled b) : Nat) : F) }

private def unpackInt4MapDecl : Aiur.MapDecl :=
  { name := "Int4W4A8::unpack_int4_pair", params := [("b", .field)],
    result := .tuple [.field, .field],
    input := "Int4W4A8::byte_inputs", output := "Int4W4A8::int4_pairs" }

private def decodeInt8MapDecl : Aiur.MapDecl :=
  { name := "Int4W4A8::decode_int8", params := [("b", .field)],
    result := .field,
    input := "Int4W4A8::byte_inputs", output := "Int4W4A8::int8_signed" }

private def decodeFp8MapDecl : Aiur.MapDecl :=
  { name := "Int4W4A8::decode_fp8", params := [("b", .field)],
    result := .field,
    input := "Int4W4A8::fp8_inputs", output := "Int4W4A8::fp8_scaled" }

/-- Kernel-checked static table program for `Int4W4A8` (`1,276` total table rows, zero `UInt8` dep!). -/
def coreTables : Aiur.Program F := {
  functions := [],
  enums := [],
  tables := [byteInputsTable, int4PairsTable, int8SignedTable, fp8InputsTable, fp8ScaledTable],
  maps := [unpackInt4MapDecl, decodeInt8MapDecl, decodeFp8MapDecl]
}

private theorem byteInputs_nodup : byteInputsTable.rows.Nodup := by
  unfold byteInputsTable
  apply List.Nodup.map_on _ List.nodup_range
  intro x hx y hy h
  rw [List.mem_range] at hx hy
  simp only [Aiur.Value.tuple.injEq, List.cons.injEq, Aiur.Value.field.injEq, and_true] at h
  have hm : modulus = 18446744069414584321 := rfl
  exact IxCCAiurZkml.natCast_inj (by omega) (by omega) h

private theorem fp8Inputs_nodup : fp8InputsTable.rows.Nodup := by
  unfold fp8InputsTable finiteFp8Codes
  apply List.Nodup.map_on _ (List.Nodup.filter _ List.nodup_range)
  intro x hx y hy h
  rw [List.mem_filter, List.mem_range] at hx hy
  simp only [Aiur.Value.tuple.injEq, List.cons.injEq, Aiur.Value.field.injEq, and_true] at h
  have hm : modulus = 18446744069414584321 := rfl
  exact IxCCAiurZkml.natCast_inj (by omega) (by omega) h

private theorem find_byteInputs : coreTables.findTable? "Int4W4A8::byte_inputs" = some byteInputsTable := rfl
private theorem find_int4Pairs : coreTables.findTable? "Int4W4A8::int4_pairs" = some int4PairsTable := rfl
private theorem find_int8Signed : coreTables.findTable? "Int4W4A8::int8_signed" = some int8SignedTable := rfl
private theorem find_fp8Inputs : coreTables.findTable? "Int4W4A8::fp8_inputs" = some fp8InputsTable := rfl
private theorem find_fp8Scaled : coreTables.findTable? "Int4W4A8::fp8_scaled" = some fp8ScaledTable := rfl

private theorem tables_ok : ∀ t ∈ coreTables.tables, Aiur.checkTable coreTables t = .ok () := by
  intro t ht
  simp only [coreTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  all_goals
    apply Aiur.checkTable_ok_of (checkNames_fieldsOnly _ _ (by simp [FieldsOnly, byteInputsTable,
      int4PairsTable, int8SignedTable, fp8InputsTable, fp8ScaledTable])) (by decide +kernel)
    intro row hrow
    simp only [byteInputsTable, int4PairsTable, int8SignedTable, fp8InputsTable, fp8ScaledTable,
      List.mem_map] at hrow
    obtain ⟨_, _, rfl⟩ := hrow
    simp [Aiur.Value.type, Aiur.Value.wellFormed, byteInputsTable, int4PairsTable,
      int8SignedTable, fp8InputsTable, fp8ScaledTable]

private theorem maps_ok : ∀ m ∈ coreTables.maps, Aiur.checkMap coreTables m = .ok () := by
  intro m hm
  simp only [coreTables, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      find_byteInputs find_int4Pairs
      (by decide +kernel) (by decide +kernel)
      (by simp [byteInputsTable, int4PairsTable]) byteInputs_nodup
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      find_byteInputs find_int8Signed
      (by decide +kernel) (by decide +kernel)
      (by simp [byteInputsTable, int8SignedTable]) byteInputs_nodup
  · exact Aiur.checkMap_ok_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      find_fp8Inputs find_fp8Scaled
      (by decide +kernel) (by decide +kernel)
      (by simp [fp8InputsTable, fp8ScaledTable]) fp8Inputs_nodup

theorem coreTables_checked : Aiur.typecheck coreTables = .ok () :=
  Aiur.typecheck_ok_of rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    tables_ok maps_ok

/-- Kernel-checked `Generic.Source F` for `Int4W4A8`. -/
def source : Generic.Source F := ⟨Emitted.program, coreTables, coreTables_checked⟩

/-- Source semantics world of `Int4W4A8`. -/
abbrev W : SourceSemantics.World F := source.world

/-- Deployed preparation matching `source`. -/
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

/-! ## Section 4: Static LUT Inversion Lemmas & Direct `EvalFn` Soundness Proofs -/

private theorem emitted_fnNames_nodup : (Emitted.program.functions.map (·.name)).Nodup := by
  decide +kernel

private theorem unpack_not_fn : Emitted.program.sourceFunction? "Int4W4A8::unpack_int4_pair" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem decodeInt8_not_fn : Emitted.program.sourceFunction? "Int4W4A8::decode_int8" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem decodeFp8_not_fn : Emitted.program.sourceFunction? "Int4W4A8::decode_fp8" = none :=
  sourceFunction?_none_of_not_mem rfl (by decide +kernel)

private theorem find_mac2_i8 :
    Emitted.program.sourceFunction? "Int4W4A8::mac2_i8" =
      some { types := [],
             params := Emitted.Int4W4A8.mac2_i8.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Int4W4A8.mac2_i8.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Int4W4A8.mac2_i8) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_mac2_fp8 :
    Emitted.program.sourceFunction? "Int4W4A8::mac2_fp8" =
      some { types := [],
             params := Emitted.Int4W4A8.mac2_fp8.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Int4W4A8.mac2_fp8.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Int4W4A8.mac2_fp8) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_dot_tile16_i8 :
    Emitted.program.sourceFunction? "Int4W4A8::dot_tile16_i8" =
      some { types := [],
             params := Emitted.Int4W4A8.dot_tile16_i8.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Int4W4A8.dot_tile16_i8.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Int4W4A8.dot_tile16_i8) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_verify_dot_tile16_i8 :
    Emitted.program.sourceFunction? "Int4W4A8::verify_dot_tile16_i8" =
      some { types := [],
             params := Emitted.Int4W4A8.verify_dot_tile16_i8.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Int4W4A8.verify_dot_tile16_i8.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Int4W4A8.verify_dot_tile16_i8) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_dot_tile16_fp8 :
    Emitted.program.sourceFunction? "Int4W4A8::dot_tile16_fp8" =
      some { types := [],
             params := Emitted.Int4W4A8.dot_tile16_fp8.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Int4W4A8.dot_tile16_fp8.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Int4W4A8.dot_tile16_fp8) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_verify_dot_tile16_fp8 :
    Emitted.program.sourceFunction? "Int4W4A8::verify_dot_tile16_fp8" =
      some { types := [],
             params := Emitted.Int4W4A8.verify_dot_tile16_fp8.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Int4W4A8.verify_dot_tile16_fp8.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Int4W4A8.verify_dot_tile16_fp8) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

private theorem find_dot_tile16_w4_shared :
    Emitted.program.sourceFunction? "Int4W4A8::dot_tile16_w4_shared" =
      some { types := [],
             params := Emitted.Int4W4A8.dot_tile16_w4_shared.params.map (fun p => (p.1, (p.2.subst []).toCore)),
             body := Emitted.Int4W4A8.dot_tile16_w4_shared.body } :=
  sourceFunction?_of_mem_plain (f := Emitted.Int4W4A8.dot_tile16_w4_shared) emitted_fnNames_nodup
    (by simp [Emitted.program, Emitted.functions]) rfl rfl

/-- Exact static-map inversion for `Int4W4A8::unpack_int4_pair`: any accepted input MUST be a byte
`wb : UInt8` and returns the two signed `INT4` values `(unpackInt4Lo wb, unpackInt4Hi wb)`. -/
theorem lookup_unpackInt4_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "Int4W4A8::unpack_int4_pair" [v] = .ok row) :
    ∃ wb : UInt8, v = .field (wb.toNat : F) ∧
      (row.toValue : SourceValue F) =
        .tuple [.field (unpackInt4Lo wb.toNat : F), .field (unpackInt4Hi wb.toNat : F)] := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  have hfind : coreTables.findMap? "Int4W4A8::unpack_int4_pair" = some unpackInt4MapDecl := by
    decide +kernel
  change coreTables.findMap? "Int4W4A8::unpack_int4_pair" = some map at found
  rw [hfind, Option.some.injEq] at found; subst found
  have hrows : coreTables.mapRows unpackInt4MapDecl = byteInputsTable.rows.zip int4PairsTable.rows := by
    simp [Aiur.Program.mapRows, show unpackInt4MapDecl.input = "Int4W4A8::byte_inputs" from rfl,
      show unpackInt4MapDecl.output = "Int4W4A8::int4_pairs" from rfl, find_byteInputs, find_int4Pairs]
  change (key, row) ∈ coreTables.mapRows unpackInt4MapDecl at mem
  rw [hrows] at mem
  simp only [byteInputsTable, int4PairsTable] at mem
  obtain ⟨b, hb, hkr⟩ := mem_zip_map_iff.mp mem
  rw [List.mem_range] at hb
  simp only [Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  set wb : UInt8 := UInt8.ofNat b
  have hwb : wb.toNat = b := by simp [wb, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb]
  have hlo := unpackInt4Lo_isInt4 b
  have hhi := unpackInt4Hi_isInt4 b
  have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
  refine ⟨wb, by rw [hwb]; exact hv.symm, ?_⟩
  rw [hwb]
  simp only [Constant.toValue, Value.mapAddress, List.map]
  rw [goldilocksNat_cast (by unfold isInt4 at hlo; omega) (by unfold isInt4 at hlo; omega),
      goldilocksNat_cast (by unfold isInt4 at hhi; omega) (by unfold isInt4 at hhi; omega)]

/-- Exact static-map inversion for `Int4W4A8::decode_int8`. -/
theorem lookup_decodeInt8_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "Int4W4A8::decode_int8" [v] = .ok row) :
    ∃ ab : UInt8, v = .field (ab.toNat : F) ∧
      (row.toValue : SourceValue F) = .field (decodeInt8Byte ab.toNat : F) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  have hfind : coreTables.findMap? "Int4W4A8::decode_int8" = some decodeInt8MapDecl := by
    decide +kernel
  change coreTables.findMap? "Int4W4A8::decode_int8" = some map at found
  rw [hfind, Option.some.injEq] at found; subst found
  have hrows : coreTables.mapRows decodeInt8MapDecl = byteInputsTable.rows.zip int8SignedTable.rows := by
    simp [Aiur.Program.mapRows, show decodeInt8MapDecl.input = "Int4W4A8::byte_inputs" from rfl,
      show decodeInt8MapDecl.output = "Int4W4A8::int8_signed" from rfl, find_byteInputs, find_int8Signed]
  change (key, row) ∈ coreTables.mapRows decodeInt8MapDecl at mem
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
  have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
  refine ⟨ab, by rw [hab]; exact hv.symm, ?_⟩
  rw [hab]
  simp only [Constant.toValue, Value.mapAddress]
  rw [goldilocksNat_cast (by unfold isInt8 at hi8; omega) (by unfold isInt8 at hi8; omega)]

/-- Exact static-map inversion for `Int4W4A8::decode_fp8` (omitting `0x7F`/`0xFF` NaNs). -/
theorem lookup_decodeFp8_inv {v : SourceValue F} {row : Constant F}
    (looked : lookupMap coreTables "Int4W4A8::decode_fp8" [v] = .ok row) :
    ∃ ab : UInt8, isFiniteFp8 ab ∧ v = .field (ab.toNat : F) ∧
      (row.toValue : SourceValue F) = .field (decodeE4M3FNScaled ab.toNat : F) := by
  obtain ⟨map, key, found, -, -, extracted, mem, -⟩ := Aiur.lookupMap_spec looked
  have hfind : coreTables.findMap? "Int4W4A8::decode_fp8" = some decodeFp8MapDecl := by
    decide +kernel
  change coreTables.findMap? "Int4W4A8::decode_fp8" = some map at found
  rw [hfind, Option.some.injEq] at found; subst found
  have hrows : coreTables.mapRows decodeFp8MapDecl = fp8InputsTable.rows.zip fp8ScaledTable.rows := by
    simp [Aiur.Program.mapRows, show decodeFp8MapDecl.input = "Int4W4A8::fp8_inputs" from rfl,
      show decodeFp8MapDecl.output = "Int4W4A8::fp8_scaled" from rfl, find_fp8Inputs, find_fp8Scaled]
  change (key, row) ∈ coreTables.mapRows decodeFp8MapDecl at mem
  rw [hrows] at mem
  simp only [fp8InputsTable, fp8ScaledTable] at mem
  obtain ⟨b, hb, hkr⟩ := mem_zip_map_iff.mp mem
  simp only [finiteFp8Codes, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne] at hb
  obtain ⟨hb256, h127, h255⟩ := hb
  simp only [Prod.mk.injEq] at hkr
  rcases hkr with ⟨rfl, rfl⟩
  have hv := Aiur.Value.toConstant_spec extracted
  simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
    List.cons.injEq, and_true] at hv
  set ab : UInt8 := UInt8.ofNat b
  have hab : ab.toNat = b := by simp [ab, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb256]
  have hfin : isFiniteFp8 ab := by
    constructor <;> intro heq <;> have htn := congrArg UInt8.toNat heq <;> rw [hab] at htn
    · exact h127 htn
    · exact h255 htn
  have hbd := decodeE4M3FNScaled_bounds hfin
  rw [hab] at hbd
  have hhm : (halfModulus : Int) = 9223372034707292160 := rfl
  refine ⟨ab, hfin, by rw [hab]; exact hv.symm, ?_⟩
  rw [hab]
  simp only [Constant.toValue, Value.mapAddress]
  rw [goldilocksNat_cast (by omega) (by omega)]

/-- **Negative Control Theorem**: `unpack_int4_pair` rejects any field element `x ≥ 256` fail-closed. -/
theorem unpack_int4_pair_rejects_oob (n : Nat) (hge : 256 ≤ n) (hlt : n < modulus)
    {r : SourceValue F} {h h' : Heap F} :
    ¬ EvalFn W "Int4W4A8::unpack_int4_pair" [.field (n : F)] h r h' := by
  intro ev
  obtain ⟨row, hLook, _, _⟩ := evalFn_map_lookup_inv unpack_not_fn ev
  obtain ⟨wb, hEq, _⟩ := lookup_unpackInt4_inv hLook
  have hnat := IxCCAiurZkml.natCast_inj hlt (Nat.lt_trans wb.toNat_lt (by decide)) (Value.field.inj hEq)
  have := wb.toNat_lt
  omega

/-- **Negative Control Theorem**: `decode_fp8` rejects both OCP `FP8 E4M3FN` NaN bytes
`0x7F` (`127`) and `0xFF` (`255`) fail-closed! -/
theorem decode_fp8_rejects_nan (x : F) (hnan : x = (127 : F) ∨ x = (255 : F))
    {r : SourceValue F} {h h' : Heap F} :
    ¬ EvalFn W "Int4W4A8::decode_fp8" [.field x] h r h' := by
  intro ev
  obtain ⟨row, hLook, _, _⟩ := evalFn_map_lookup_inv decodeFp8_not_fn ev
  obtain ⟨ab, hfin, hEq, _⟩ := lookup_decodeFp8_inv hLook
  rcases hnan with rfl | rfl
  · have hnat := IxCCAiurZkml.natCast_inj (a := 127) (b := ab.toNat) (by decide)
      (Nat.lt_trans ab.toNat_lt (by decide)) (Value.field.inj hEq)
    exact hfin.1 (UInt8.toNat_inj.mp hnat.symm)
  · have hnat := IxCCAiurZkml.natCast_inj (a := 255) (b := ab.toNat) (by decide)
      (Nat.lt_trans ab.toNat_lt (by decide)) (Value.field.inj hEq)
    exact hfin.2 (UInt8.toNat_inj.mp hnat.symm)

/-! ### Compositional `EvalExpr` Step Helpers -/

private theorem apply_computes {locs : Environment F Nat} {e : Generic.Expr F} {u : F}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalExpr W [] locs e h r h') (hc : ComputesAt W h locs e u) :
    r = .field u ∧ h' = h := hc r h' ev

private theorem matchPattern_pair_bind (u v : String) (x y : SourceValue F) (h : Heap F) :
    W.matchPattern [] h (.tuple [.bind u, .bind v]) (.tuple [x, y]) =
      .ok (some [(u, x), (v, y)]) := by
  simp [World.matchPattern, matchPatternWith, matchListWith, bind, Except.bind, pure, Except.pure]

private theorem step_let_unpack_idx {locs : Environment F Nat} {ws : List F} {i : Nat} {xw : F}
    {uNm vNm : String} {rest : Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hw : locs.find? (·.1 == "w") = some ("w", .tuple (ws.map Value.field)))
    (hi : ws[i]? = some xw)
    (ev : EvalExpr W [] locs
      (.letValue (.tuple [.bind uNm, .bind vNm])
        (.call "Int4W4A8::unpack_int4_pair" (some []) [.index (.var "w") i]) rest) h r h') :
    ∃ wb : UInt8, xw = (wb.toNat : F) ∧
      EvalExpr W []
        ((uNm, .field (unpackInt4Lo wb.toNat : F)) ::
         (vNm, .field (unpackInt4Hi wb.toNat : F)) :: locs) rest h r h' := by
  obtain ⟨val, m1, bs, hCall, hM, body⟩ := ev.letValue_inv
  obtain ⟨vs, m1', hArgs, hFn⟩ := hCall.call_inv
  obtain ⟨v0, vs', m0', rfl, hIdx, hNil⟩ := hArgs.cons_inv
  obtain ⟨rfl, hm0'⟩ := computes_idx_field (world := W) (h := h) hw hi v0 m0' hIdx; subst m0'
  obtain ⟨rfl, hm1'⟩ := hNil.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨row, hLook, rfl, hm1⟩ := evalFn_map_lookup_inv unpack_not_fn hFn; subst m1
  obtain ⟨wb, hxw, hRow⟩ := lookup_unpackInt4_inv hLook
  rw [hRow, matchPattern_pair_bind] at hM; cases hM
  simp only [List.cons_append, List.nil_append] at body
  exact ⟨wb, Value.field.inj hxw, body⟩

private theorem eval_call_decode_int8_idx {locs : Environment F Nat} {as : List F} {i : Nat} {xa : F}
    {h h' : Heap F} {r : SourceValue F}
    (ha : locs.find? (·.1 == "a") = some ("a", .tuple (as.map Value.field)))
    (hi : as[i]? = some xa)
    (ev : EvalExpr W [] locs
      (.call "Int4W4A8::decode_int8" (some []) [.index (.var "a") i]) h r h') :
    ∃ ab : UInt8, xa = (ab.toNat : F) ∧ r = .field (decodeInt8Byte ab.toNat : F) ∧ h' = h := by
  obtain ⟨vs, m', hArgs, hFn⟩ := ev.call_inv
  obtain ⟨v0, vs', m0', rfl, hIdx, hNil⟩ := hArgs.cons_inv
  obtain ⟨rfl, hm0'⟩ := computes_idx_field (world := W) (h := h) ha hi v0 m0' hIdx; subst m0'
  obtain ⟨rfl, hm'⟩ := hNil.nil_inv; subst m'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨row, hLook, rfl, rfl⟩ := evalFn_map_lookup_inv decodeInt8_not_fn hFn
  obtain ⟨ab, hxa, hRow⟩ := lookup_decodeInt8_inv hLook
  exact ⟨ab, Value.field.inj hxa, hRow, rfl⟩

private theorem eval_call_decode_fp8_idx {locs : Environment F Nat} {as : List F} {i : Nat} {xa : F}
    {h h' : Heap F} {r : SourceValue F}
    (ha : locs.find? (·.1 == "a") = some ("a", .tuple (as.map Value.field)))
    (hi : as[i]? = some xa)
    (ev : EvalExpr W [] locs
      (.call "Int4W4A8::decode_fp8" (some []) [.index (.var "a") i]) h r h') :
    ∃ ab : UInt8, isFiniteFp8 ab ∧ xa = (ab.toNat : F) ∧
      r = .field (decodeE4M3FNScaled ab.toNat : F) ∧ h' = h := by
  obtain ⟨vs, m', hArgs, hFn⟩ := ev.call_inv
  obtain ⟨v0, vs', m0', rfl, hIdx, hNil⟩ := hArgs.cons_inv
  obtain ⟨rfl, hm0'⟩ := computes_idx_field (world := W) (h := h) ha hi v0 m0' hIdx; subst m0'
  obtain ⟨rfl, hm'⟩ := hNil.nil_inv; subst m'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨row, hLook, rfl, rfl⟩ := evalFn_map_lookup_inv decodeFp8_not_fn hFn
  obtain ⟨ab, hfin, hxa, hRow⟩ := lookup_decodeFp8_inv hLook
  exact ⟨ab, hfin, Value.field.inj hxa, hRow, rfl⟩

private theorem eval_mul_var_decode_int8 {locs : Environment F Nat} {wNm : String} {wVal : F}
    {as : List F} {i : Nat} {xa : F} {h h' : Heap F} {r : SourceValue F}
    (hw : locs.find? (·.1 == wNm) = some (wNm, .field wVal))
    (ha : locs.find? (·.1 == "a") = some ("a", .tuple (as.map Value.field)))
    (hi : as[i]? = some xa)
    (ev : EvalExpr W [] locs
      (.binary .mul (.var wNm) (.call "Int4W4A8::decode_int8" (some []) [.index (.var "a") i])) h r h') :
    ∃ ab : UInt8, xa = (ab.toNat : F) ∧ r = .field (wVal * (decodeInt8Byte ab.toNat : F)) ∧ h' = h := by
  obtain ⟨x, y, m, hL, hR, hop⟩ := ev.binary_inv
  obtain ⟨rfl, hm⟩ := computes_var (world := W) (h := h) hw x m hL; subst m
  obtain ⟨ab, hxa, rfl, rfl⟩ := eval_call_decode_int8_idx ha hi hR
  simp only [evalBinOp, Except.ok.injEq] at hop
  exact ⟨ab, hxa, hop.symm, rfl⟩

private theorem eval_mul_var_decode_fp8 {locs : Environment F Nat} {wNm : String} {wVal : F}
    {as : List F} {i : Nat} {xa : F} {h h' : Heap F} {r : SourceValue F}
    (hw : locs.find? (·.1 == wNm) = some (wNm, .field wVal))
    (ha : locs.find? (·.1 == "a") = some ("a", .tuple (as.map Value.field)))
    (hi : as[i]? = some xa)
    (ev : EvalExpr W [] locs
      (.binary .mul (.var wNm) (.call "Int4W4A8::decode_fp8" (some []) [.index (.var "a") i])) h r h') :
    ∃ ab : UInt8, isFiniteFp8 ab ∧ xa = (ab.toNat : F) ∧
      r = .field (wVal * (decodeE4M3FNScaled ab.toNat : F)) ∧ h' = h := by
  obtain ⟨x, y, m, hL, hR, hop⟩ := ev.binary_inv
  obtain ⟨rfl, hm⟩ := computes_var (world := W) (h := h) hw x m hL; subst m
  obtain ⟨ab, hfin, hxa, rfl, rfl⟩ := eval_call_decode_fp8_idx ha hi hR
  simp only [evalBinOp, Except.ok.injEq] at hop
  exact ⟨ab, hfin, hxa, hop.symm, rfl⟩

/-- Exact `EvalFn` soundness of `Int4W4A8::mac2_i8`. -/
theorem mac2_i8_eval_sound {acc xw xa0 xa1 : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Int4W4A8::mac2_i8" [.field acc, .field xw, .field xa0, .field xa1] h r h') :
    ∃ wb a0 a1 : UInt8,
      xw = (wb.toNat : F) ∧ xa0 = (a0.toNat : F) ∧ xa1 = (a1.toNat : F) ∧
      r = .field (acc + ((unpackInt4Lo wb.toNat * decodeInt8Byte a0.toNat +
                          unpackInt4Hi wb.toNat * decodeInt8Byte a1.toNat : Int) : F)) ∧
      h' = h := by
  have body := EvalFn.function_inv find_mac2_i8 (by decide +kernel) ev
  dsimp only [Emitted.Int4W4A8.mac2_i8] at body
  -- unpack_int4_pair(wb)
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨v1, _, m1'', rfl, hV1, hN1⟩ := hA1.cons_inv
  obtain ⟨rfl, hm1''⟩ := computes_var (world := W) (h := h) (n := "wb") rfl v1 m1'' hV1; subst m1''
  obtain ⟨rfl, hm1'⟩ := hN1.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hF1
  obtain ⟨row1, hL1, rfl, hm1⟩ := evalFn_map_lookup_inv unpack_not_fn hF1; subst m1
  obtain ⟨wb, hxw, hR1⟩ := lookup_unpackInt4_inv hL1
  rw [hR1, matchPattern_pair_bind] at hM1; cases hM1
  simp only [List.cons_append, List.nil_append] at body
  -- decode_int8(a0)
  obtain ⟨_, m2, _, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨v2, _, m2'', rfl, hV2, hN2⟩ := hA2.cons_inv
  obtain ⟨rfl, hm2''⟩ := computes_var (world := W) (h := h) (n := "a0") rfl v2 m2'' hV2; subst m2''
  obtain ⟨rfl, hm2'⟩ := hN2.nil_inv; subst m2'
  simp only [instanceName_plain_some] at hF2
  obtain ⟨row2, hL2, rfl, hm2⟩ := evalFn_map_lookup_inv decodeInt8_not_fn hF2; subst m2
  obtain ⟨a0, hxa0, hR2⟩ := lookup_decodeInt8_inv hL2
  rw [hR2, matchPattern_bind] at hM2; cases hM2
  simp only [List.cons_append, List.nil_append] at body
  -- decode_int8(a1)
  obtain ⟨_, m3, _, hC3, hM3, body⟩ := body.letValue_inv
  obtain ⟨vs3, m3', hA3, hF3⟩ := hC3.call_inv
  obtain ⟨v3, _, m3'', rfl, hV3, hN3⟩ := hA3.cons_inv
  obtain ⟨rfl, hm3''⟩ := computes_var (world := W) (h := h) (n := "a1") rfl v3 m3'' hV3; subst m3''
  obtain ⟨rfl, hm3'⟩ := hN3.nil_inv; subst m3'
  simp only [instanceName_plain_some] at hF3
  obtain ⟨row3, hL3, rfl, hm3⟩ := evalFn_map_lookup_inv decodeInt8_not_fn hF3; subst m3
  obtain ⟨a1, hxa1, hR3⟩ := lookup_decodeInt8_inv hL3
  rw [hR3, matchPattern_bind] at hM3; cases hM3
  simp only [List.cons_append, List.nil_append] at body
  -- acc + w0 * d0 + w1 * d1
  obtain ⟨rfl, rfl⟩ := apply_computes body
    (computes_add
      (computes_add (computes_var (n := "acc") rfl)
        (computes_mul (computes_var (n := "w0") rfl) (computes_var (n := "d0") rfl)))
      (computes_mul (computes_var (n := "w1") rfl) (computes_var (n := "d1") rfl)))
  refine ⟨wb, a0, a1, Value.field.inj hxw, Value.field.inj hxa0, Value.field.inj hxa1, ?_, rfl⟩
  congr 1
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, add_assoc]

/-- Exact `EvalFn` soundness of `Int4W4A8::mac2_fp8`. -/
theorem mac2_fp8_eval_sound {acc xw xa0 xa1 : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Int4W4A8::mac2_fp8" [.field acc, .field xw, .field xa0, .field xa1] h r h') :
    ∃ wb a0 a1 : UInt8, isFiniteFp8 a0 ∧ isFiniteFp8 a1 ∧
      xw = (wb.toNat : F) ∧ xa0 = (a0.toNat : F) ∧ xa1 = (a1.toNat : F) ∧
      r = .field (acc + ((unpackInt4Lo wb.toNat * decodeE4M3FNScaled a0.toNat +
                          unpackInt4Hi wb.toNat * decodeE4M3FNScaled a1.toNat : Int) : F)) ∧
      h' = h := by
  have body := EvalFn.function_inv find_mac2_fp8 (by decide +kernel) ev
  dsimp only [Emitted.Int4W4A8.mac2_fp8] at body
  obtain ⟨_, m1, _, hC1, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs1, m1', hA1, hF1⟩ := hC1.call_inv
  obtain ⟨v1, _, m1'', rfl, hV1, hN1⟩ := hA1.cons_inv
  obtain ⟨rfl, hm1''⟩ := computes_var (world := W) (h := h) (n := "wb") rfl v1 m1'' hV1; subst m1''
  obtain ⟨rfl, hm1'⟩ := hN1.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hF1
  obtain ⟨row1, hL1, rfl, hm1⟩ := evalFn_map_lookup_inv unpack_not_fn hF1; subst m1
  obtain ⟨wb, hxw, hR1⟩ := lookup_unpackInt4_inv hL1
  rw [hR1, matchPattern_pair_bind] at hM1; cases hM1
  simp only [List.cons_append, List.nil_append] at body
  obtain ⟨_, m2, _, hC2, hM2, body⟩ := body.letValue_inv
  obtain ⟨vs2, m2', hA2, hF2⟩ := hC2.call_inv
  obtain ⟨v2, _, m2'', rfl, hV2, hN2⟩ := hA2.cons_inv
  obtain ⟨rfl, hm2''⟩ := computes_var (world := W) (h := h) (n := "a0") rfl v2 m2'' hV2; subst m2''
  obtain ⟨rfl, hm2'⟩ := hN2.nil_inv; subst m2'
  simp only [instanceName_plain_some] at hF2
  obtain ⟨row2, hL2, rfl, hm2⟩ := evalFn_map_lookup_inv decodeFp8_not_fn hF2; subst m2
  obtain ⟨a0, hf0, hxa0, hR2⟩ := lookup_decodeFp8_inv hL2
  rw [hR2, matchPattern_bind] at hM2; cases hM2
  simp only [List.cons_append, List.nil_append] at body
  obtain ⟨_, m3, _, hC3, hM3, body⟩ := body.letValue_inv
  obtain ⟨vs3, m3', hA3, hF3⟩ := hC3.call_inv
  obtain ⟨v3, _, m3'', rfl, hV3, hN3⟩ := hA3.cons_inv
  obtain ⟨rfl, hm3''⟩ := computes_var (world := W) (h := h) (n := "a1") rfl v3 m3'' hV3; subst m3''
  obtain ⟨rfl, hm3'⟩ := hN3.nil_inv; subst m3'
  simp only [instanceName_plain_some] at hF3
  obtain ⟨row3, hL3, rfl, hm3⟩ := evalFn_map_lookup_inv decodeFp8_not_fn hF3; subst m3
  obtain ⟨a1, hf1, hxa1, hR3⟩ := lookup_decodeFp8_inv hL3
  rw [hR3, matchPattern_bind] at hM3; cases hM3
  simp only [List.cons_append, List.nil_append] at body
  obtain ⟨rfl, rfl⟩ := apply_computes body
    (computes_add
      (computes_add (computes_var (n := "acc") rfl)
        (computes_mul (computes_var (n := "w0") rfl) (computes_var (n := "d0") rfl)))
      (computes_mul (computes_var (n := "w1") rfl) (computes_var (n := "d1") rfl)))
  refine ⟨wb, a0, a1, hf0, hf1, Value.field.inj hxw, Value.field.inj hxa0, Value.field.inj hxa1, ?_, rfl⟩
  congr 1
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, add_assoc]

/-- Helper: peel one `+ wNm * decode_int8(a[i])` off a left-associated sum. -/
private theorem peel_add_i8' {locs : Environment F Nat} {lhs : Generic.Expr F}
    {wNm : String} {wVal : F} {as : List F} {i : Nat} {xa : F} {h h' : Heap F} {r : SourceValue F}
    (hw : locs.find? (·.1 == wNm) = some (wNm, .field wVal))
    (ha : locs.find? (·.1 == "a") = some ("a", .tuple (as.map Value.field)))
    (hi : as[i]? = some xa)
    (ev : EvalExpr W [] locs
      (.binary .add lhs (.binary .mul (.var wNm)
        (.call "Int4W4A8::decode_int8" (some []) [.index (.var "a") i]))) h r h') :
    ∃ (lhsF : F) (ab : UInt8),
      EvalExpr W [] locs lhs h (.field lhsF) h' ∧
      xa = (ab.toNat : F) ∧
      r = .field (lhsF + wVal * (decodeInt8Byte ab.toNat : F)) := by
  obtain ⟨x, y, m, hL, hR, hop⟩ := ev.binary_inv
  obtain ⟨ab, hxa, rfl, rfl⟩ := eval_mul_var_decode_int8 hw ha hi hR
  cases x with
  | field lhsF =>
    simp only [evalBinOp, Except.ok.injEq] at hop
    exact ⟨lhsF, ab, hL, hxa, hop.symm⟩
  | _ => simp [evalBinOp] at hop

private theorem peel_add_fp8' {locs : Environment F Nat} {lhs : Generic.Expr F}
    {wNm : String} {wVal : F} {as : List F} {i : Nat} {xa : F} {h h' : Heap F} {r : SourceValue F}
    (hw : locs.find? (·.1 == wNm) = some (wNm, .field wVal))
    (ha : locs.find? (·.1 == "a") = some ("a", .tuple (as.map Value.field)))
    (hi : as[i]? = some xa)
    (ev : EvalExpr W [] locs
      (.binary .add lhs (.binary .mul (.var wNm)
        (.call "Int4W4A8::decode_fp8" (some []) [.index (.var "a") i]))) h r h') :
    ∃ (lhsF : F) (ab : UInt8),
      isFiniteFp8 ab ∧
      EvalExpr W [] locs lhs h (.field lhsF) h' ∧
      xa = (ab.toNat : F) ∧
      r = .field (lhsF + wVal * (decodeE4M3FNScaled ab.toNat : F)) := by
  obtain ⟨x, y, m, hL, hR, hop⟩ := ev.binary_inv
  obtain ⟨ab, hfin, hxa, rfl, rfl⟩ := eval_mul_var_decode_fp8 hw ha hi hR
  cases x with
  | field lhsF =>
    simp only [evalBinOp, Except.ok.injEq] at hop
    exact ⟨lhsF, ab, hfin, hL, hxa, hop.symm⟩
  | _ => simp [evalBinOp] at hop

/-- Exact `EvalFn` soundness of `Int4W4A8::dot_tile16_i8` (flat 16-MAC checked `W4A8-INT8` tile). -/
theorem dot_tile16_i8_eval_sound {acc : F} {xws xas : List F}
    (hwLen : xws.length = 8) (haLen : xas.length = 16)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Int4W4A8::dot_tile16_i8"
      [.field acc, .tuple (xws.map Value.field), .tuple (xas.map Value.field)] h r h') :
    ∃ ws as : List UInt8, ws.length = 8 ∧ as.length = 16 ∧
      xws = ws.map (fun u => (u.toNat : F)) ∧ xas = as.map (fun u => (u.toNat : F)) ∧
      r = .field (acc + (w4a8DotI8Z ws as : F)) ∧ h' = h := by
  rcases xws with _ | ⟨xw0, _ | ⟨xw1, _ | ⟨xw2, _ | ⟨xw3, _ | ⟨xw4, _ | ⟨xw5, _ | ⟨xw6, _ | ⟨xw7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hwLen
  rcases xas with _ | ⟨xa0, _ | ⟨xa1, _ | ⟨xa2, _ | ⟨xa3, _ | ⟨xa4, _ | ⟨xa5, _ | ⟨xa6, _ | ⟨xa7,
    _ | ⟨xa8, _ | ⟨xa9, _ | ⟨xa10, _ | ⟨xa11, _ | ⟨xa12, _ | ⟨xa13, _ | ⟨xa14, _ | ⟨xa15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at haLen
  have body := EvalFn.function_inv find_dot_tile16_i8 (by decide +kernel) ev
  dsimp only [Emitted.Int4W4A8.dot_tile16_i8] at body
  set wsL : List F := [xw0, xw1, xw2, xw3, xw4, xw5, xw6, xw7]
  set asL : List F := [xa0, xa1, xa2, xa3, xa4, xa5, xa6, xa7, xa8, xa9, xa10, xa11, xa12, xa13, xa14, xa15]
  change EvalExpr W [] [("acc", .field acc), ("w", .tuple (wsL.map Value.field)),
    ("a", .tuple (asL.map Value.field))] _ h r h' at body
  obtain ⟨w0, rfl, body⟩ := step_let_unpack_idx (i := 0) (uNm := "u0") (vNm := "v0") rfl rfl body
  obtain ⟨w1, rfl, body⟩ := step_let_unpack_idx (i := 1) (uNm := "u1") (vNm := "v1") rfl rfl body
  obtain ⟨w2, rfl, body⟩ := step_let_unpack_idx (i := 2) (uNm := "u2") (vNm := "v2") rfl rfl body
  obtain ⟨w3, rfl, body⟩ := step_let_unpack_idx (i := 3) (uNm := "u3") (vNm := "v3") rfl rfl body
  obtain ⟨w4, rfl, body⟩ := step_let_unpack_idx (i := 4) (uNm := "u4") (vNm := "v4") rfl rfl body
  obtain ⟨w5, rfl, body⟩ := step_let_unpack_idx (i := 5) (uNm := "u5") (vNm := "v5") rfl rfl body
  obtain ⟨w6, rfl, body⟩ := step_let_unpack_idx (i := 6) (uNm := "u6") (vNm := "v6") rfl rfl body
  obtain ⟨w7, rfl, body⟩ := step_let_unpack_idx (i := 7) (uNm := "u7") (vNm := "v7") rfl rfl body
  obtain ⟨s14, a15, b14, rfl, rfl⟩ := peel_add_i8' (wNm := "v7") (i := 15) rfl rfl rfl body
  obtain ⟨s13, a14, b13, rfl, h14⟩ := peel_add_i8' (wNm := "u7") (i := 14) rfl rfl rfl b14; cases h14
  obtain ⟨s12, a13, b12, rfl, h13⟩ := peel_add_i8' (wNm := "v6") (i := 13) rfl rfl rfl b13; cases h13
  obtain ⟨s11, a12, b11, rfl, h12⟩ := peel_add_i8' (wNm := "u6") (i := 12) rfl rfl rfl b12; cases h12
  obtain ⟨s10, a11, b10, rfl, h11⟩ := peel_add_i8' (wNm := "v5") (i := 11) rfl rfl rfl b11; cases h11
  obtain ⟨s9,  a10, b9,  rfl, h10⟩ := peel_add_i8' (wNm := "u5") (i := 10) rfl rfl rfl b10; cases h10
  obtain ⟨s8,  a9,  b8,  rfl, h9⟩  := peel_add_i8' (wNm := "v4") (i := 9)  rfl rfl rfl b9;  cases h9
  obtain ⟨s7,  a8,  b7,  rfl, h8⟩  := peel_add_i8' (wNm := "u4") (i := 8)  rfl rfl rfl b8;  cases h8
  obtain ⟨s6,  a7,  b6,  rfl, h7⟩  := peel_add_i8' (wNm := "v3") (i := 7)  rfl rfl rfl b7;  cases h7
  obtain ⟨s5,  a6,  b5,  rfl, h6⟩  := peel_add_i8' (wNm := "u3") (i := 6)  rfl rfl rfl b6;  cases h6
  obtain ⟨s4,  a5,  b4,  rfl, h5⟩  := peel_add_i8' (wNm := "v2") (i := 5)  rfl rfl rfl b5;  cases h5
  obtain ⟨s3,  a4,  b3,  rfl, h4⟩  := peel_add_i8' (wNm := "u2") (i := 4)  rfl rfl rfl b4;  cases h4
  obtain ⟨s2,  a3,  b2,  rfl, h3⟩  := peel_add_i8' (wNm := "v1") (i := 3)  rfl rfl rfl b3;  cases h3
  obtain ⟨s1,  a2,  b1,  rfl, h2⟩  := peel_add_i8' (wNm := "u1") (i := 2)  rfl rfl rfl b2;  cases h2
  obtain ⟨s0,  a1,  b0,  rfl, h1⟩  := peel_add_i8' (wNm := "v0") (i := 1)  rfl rfl rfl b1;  cases h1
  obtain ⟨sAcc, a0, bAcc, rfl, h0⟩ := peel_add_i8' (wNm := "u0") (i := 0)  rfl rfl rfl b0;  cases h0
  obtain ⟨hAcc, rfl⟩ := apply_computes bAcc (computes_var (n := "acc") rfl)
  cases hAcc
  refine ⟨[w0, w1, w2, w3, w4, w5, w6, w7],
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15],
    rfl, rfl, rfl, rfl, ?_, rfl⟩
  congr 1
  simp only [w4a8DotI8Z, Int.cast_add, Int.cast_mul, add_zero, add_assoc]

/-- Exact `EvalFn` soundness of `Int4W4A8::verify_dot_tile16_i8`. -/
theorem verify_dot_tile16_i8_eval_sound {xws xas : List F} {expected : F}
    (hwLen : xws.length = 8) (haLen : xas.length = 16)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Int4W4A8::verify_dot_tile16_i8"
      [.tuple (xws.map Value.field), .tuple (xas.map Value.field), .field expected] h r h') :
    ∃ ws as : List UInt8, ws.length = 8 ∧ as.length = 16 ∧
      xws = ws.map (fun u => (u.toNat : F)) ∧ xas = as.map (fun u => (u.toNat : F)) ∧
      expected = (w4a8DotI8Z ws as : F) ∧ r = .field 1 ∧ h' = h := by
  have body := EvalFn.function_inv find_verify_dot_tile16_i8 (by decide +kernel) ev
  dsimp only [Emitted.Int4W4A8.verify_dot_tile16_i8] at body
  obtain ⟨_, m1, _, hC, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs, m1', hA, hFn⟩ := hC.call_inv
  obtain ⟨v0, vs1, m0', rfl, hA0, hA1⟩ := hA.cons_inv
  obtain ⟨rfl, hm0'⟩ := hA0.literal_inv; subst m0'
  obtain ⟨v1, vs2, m1'', rfl, hVar1, hA2⟩ := hA1.cons_inv
  obtain ⟨hl1, hm1''⟩ := hVar1.var_inv; subst m1''
  change some ("w", .tuple (xws.map Value.field)) = some ("w", v1) at hl1; cases hl1
  obtain ⟨v2, _, m2'', rfl, hVar2, hNil⟩ := hA2.cons_inv
  obtain ⟨hl2, hm2''⟩ := hVar2.var_inv; subst m2''
  change some ("a", .tuple (xas.map Value.field)) = some ("a", v2) at hl2; cases hl2
  obtain ⟨rfl, hm1'⟩ := hNil.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨ws, as, hw8, ha16, hmw, hma, rfl, hm1⟩ := dot_tile16_i8_eval_sound hwLen haLen hFn
  subst m1
  rw [matchPattern_bind] at hM1; cases hM1
  simp only [List.cons_append, List.nil_append] at body
  obtain ⟨_, m2, _, hEq, hM2, body⟩ := body.letValue_inv
  obtain ⟨lx, mL, ry, hLx, hRy, hxy, _⟩ := evalExpr_assertEq_inv hEq
  obtain ⟨rfl, hmL⟩ := computes_var (world := W) (h := h) (n := "sum") rfl lx mL hLx; subst mL
  obtain ⟨rfl, hm2⟩ := computes_var (world := W) (h := h) (n := "expected") rfl ry m2 hRy; subst m2
  have hsum : (0 : F) + (w4a8DotI8Z ws as : F) = expected := Value.field.inj hxy
  rw [zero_add] at hsum
  rw [matchPattern_wildcard] at hM2; cases hM2
  obtain ⟨rfl, rfl⟩ := body.literal_inv
  exact ⟨ws, as, hw8, ha16, hmw, hma, hsum.symm, rfl, rfl⟩

/-- Exact `EvalFn` soundness of `Int4W4A8::dot_tile16_fp8` (flat 16-MAC checked `W4A8-FP8` tile,
enforcing all 16 FP8 activations are finite and rejecting NaN bytes `0x7F`/`0xFF` fail-closed). -/
theorem dot_tile16_fp8_eval_sound {acc : F} {xws xas : List F}
    (hwLen : xws.length = 8) (haLen : xas.length = 16)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Int4W4A8::dot_tile16_fp8"
      [.field acc, .tuple (xws.map Value.field), .tuple (xas.map Value.field)] h r h') :
    ∃ ws as : List UInt8, ws.length = 8 ∧ as.length = 16 ∧
      (∀ a ∈ as, isFiniteFp8 a) ∧
      xws = ws.map (fun u => (u.toNat : F)) ∧ xas = as.map (fun u => (u.toNat : F)) ∧
      r = .field (acc + (w4a8DotFp8ScaledZ ws as : F)) ∧ h' = h := by
  rcases xws with _ | ⟨xw0, _ | ⟨xw1, _ | ⟨xw2, _ | ⟨xw3, _ | ⟨xw4, _ | ⟨xw5, _ | ⟨xw6, _ | ⟨xw7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hwLen
  rcases xas with _ | ⟨xa0, _ | ⟨xa1, _ | ⟨xa2, _ | ⟨xa3, _ | ⟨xa4, _ | ⟨xa5, _ | ⟨xa6, _ | ⟨xa7,
    _ | ⟨xa8, _ | ⟨xa9, _ | ⟨xa10, _ | ⟨xa11, _ | ⟨xa12, _ | ⟨xa13, _ | ⟨xa14, _ | ⟨xa15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at haLen
  have body := EvalFn.function_inv find_dot_tile16_fp8 (by decide +kernel) ev
  dsimp only [Emitted.Int4W4A8.dot_tile16_fp8] at body
  set wsL : List F := [xw0, xw1, xw2, xw3, xw4, xw5, xw6, xw7]
  set asL : List F := [xa0, xa1, xa2, xa3, xa4, xa5, xa6, xa7, xa8, xa9, xa10, xa11, xa12, xa13, xa14, xa15]
  change EvalExpr W [] [("acc", .field acc), ("w", .tuple (wsL.map Value.field)),
    ("a", .tuple (asL.map Value.field))] _ h r h' at body
  obtain ⟨w0, rfl, body⟩ := step_let_unpack_idx (i := 0) (uNm := "u0") (vNm := "v0") rfl rfl body
  obtain ⟨w1, rfl, body⟩ := step_let_unpack_idx (i := 1) (uNm := "u1") (vNm := "v1") rfl rfl body
  obtain ⟨w2, rfl, body⟩ := step_let_unpack_idx (i := 2) (uNm := "u2") (vNm := "v2") rfl rfl body
  obtain ⟨w3, rfl, body⟩ := step_let_unpack_idx (i := 3) (uNm := "u3") (vNm := "v3") rfl rfl body
  obtain ⟨w4, rfl, body⟩ := step_let_unpack_idx (i := 4) (uNm := "u4") (vNm := "v4") rfl rfl body
  obtain ⟨w5, rfl, body⟩ := step_let_unpack_idx (i := 5) (uNm := "u5") (vNm := "v5") rfl rfl body
  obtain ⟨w6, rfl, body⟩ := step_let_unpack_idx (i := 6) (uNm := "u6") (vNm := "v6") rfl rfl body
  obtain ⟨w7, rfl, body⟩ := step_let_unpack_idx (i := 7) (uNm := "u7") (vNm := "v7") rfl rfl body
  obtain ⟨s14, a15, hf15, b14, rfl, rfl⟩ := peel_add_fp8' (wNm := "v7") (i := 15) rfl rfl rfl body
  obtain ⟨s13, a14, hf14, b13, rfl, h14⟩ := peel_add_fp8' (wNm := "u7") (i := 14) rfl rfl rfl b14; cases h14
  obtain ⟨s12, a13, hf13, b12, rfl, h13⟩ := peel_add_fp8' (wNm := "v6") (i := 13) rfl rfl rfl b13; cases h13
  obtain ⟨s11, a12, hf12, b11, rfl, h12⟩ := peel_add_fp8' (wNm := "u6") (i := 12) rfl rfl rfl b12; cases h12
  obtain ⟨s10, a11, hf11, b10, rfl, h11⟩ := peel_add_fp8' (wNm := "v5") (i := 11) rfl rfl rfl b11; cases h11
  obtain ⟨s9,  a10, hf10, b9,  rfl, h10⟩ := peel_add_fp8' (wNm := "u5") (i := 10) rfl rfl rfl b10; cases h10
  obtain ⟨s8,  a9,  hf9,  b8,  rfl, h9⟩  := peel_add_fp8' (wNm := "v4") (i := 9)  rfl rfl rfl b9;  cases h9
  obtain ⟨s7,  a8,  hf8,  b7,  rfl, h8⟩  := peel_add_fp8' (wNm := "u4") (i := 8)  rfl rfl rfl b8;  cases h8
  obtain ⟨s6,  a7,  hf7,  b6,  rfl, h7⟩  := peel_add_fp8' (wNm := "v3") (i := 7)  rfl rfl rfl b7;  cases h7
  obtain ⟨s5,  a6,  hf6,  b5,  rfl, h6⟩  := peel_add_fp8' (wNm := "u3") (i := 6)  rfl rfl rfl b6;  cases h6
  obtain ⟨s4,  a5,  hf5,  b4,  rfl, h5⟩  := peel_add_fp8' (wNm := "v2") (i := 5)  rfl rfl rfl b5;  cases h5
  obtain ⟨s3,  a4,  hf4,  b3,  rfl, h4⟩  := peel_add_fp8' (wNm := "u2") (i := 4)  rfl rfl rfl b4;  cases h4
  obtain ⟨s2,  a3,  hf3,  b2,  rfl, h3⟩  := peel_add_fp8' (wNm := "v1") (i := 3)  rfl rfl rfl b3;  cases h3
  obtain ⟨s1,  a2,  hf2,  b1,  rfl, h2⟩  := peel_add_fp8' (wNm := "u1") (i := 2)  rfl rfl rfl b2;  cases h2
  obtain ⟨s0,  a1,  hf1,  b0,  rfl, h1⟩  := peel_add_fp8' (wNm := "v0") (i := 1)  rfl rfl rfl b1;  cases h1
  obtain ⟨sAcc, a0, hf0,  bAcc, rfl, h0⟩ := peel_add_fp8' (wNm := "u0") (i := 0)  rfl rfl rfl b0;  cases h0
  obtain ⟨hAcc, rfl⟩ := apply_computes bAcc (computes_var (n := "acc") rfl)
  cases hAcc
  refine ⟨[w0, w1, w2, w3, w4, w5, w6, w7],
    [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15],
    rfl, rfl, ?_, rfl, rfl, ?_, rfl⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · congr 1
    simp only [w4a8DotFp8ScaledZ, Int.cast_add, Int.cast_mul, add_zero, add_assoc]

/-- Exact `EvalFn` soundness of `Int4W4A8::verify_dot_tile16_fp8`. -/
theorem verify_dot_tile16_fp8_eval_sound {xws xas : List F} {expected : F}
    (hwLen : xws.length = 8) (haLen : xas.length = 16)
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Int4W4A8::verify_dot_tile16_fp8"
      [.tuple (xws.map Value.field), .tuple (xas.map Value.field), .field expected] h r h') :
    ∃ ws as : List UInt8, ws.length = 8 ∧ as.length = 16 ∧
      (∀ a ∈ as, isFiniteFp8 a) ∧
      xws = ws.map (fun u => (u.toNat : F)) ∧ xas = as.map (fun u => (u.toNat : F)) ∧
      expected = (w4a8DotFp8ScaledZ ws as : F) ∧ r = .field 1 ∧ h' = h := by
  have body := EvalFn.function_inv find_verify_dot_tile16_fp8 (by decide +kernel) ev
  dsimp only [Emitted.Int4W4A8.verify_dot_tile16_fp8] at body
  obtain ⟨_, m1, _, hC, hM1, body⟩ := body.letValue_inv
  obtain ⟨vs, m1', hA, hFn⟩ := hC.call_inv
  obtain ⟨v0, vs1, m0', rfl, hA0, hA1⟩ := hA.cons_inv
  obtain ⟨rfl, hm0'⟩ := hA0.literal_inv; subst m0'
  obtain ⟨v1, vs2, m1'', rfl, hVar1, hA2⟩ := hA1.cons_inv
  obtain ⟨hl1, hm1''⟩ := hVar1.var_inv; subst m1''
  change some ("w", .tuple (xws.map Value.field)) = some ("w", v1) at hl1; cases hl1
  obtain ⟨v2, _, m2'', rfl, hVar2, hNil⟩ := hA2.cons_inv
  obtain ⟨hl2, hm2''⟩ := hVar2.var_inv; subst m2''
  change some ("a", .tuple (xas.map Value.field)) = some ("a", v2) at hl2; cases hl2
  obtain ⟨rfl, hm1'⟩ := hNil.nil_inv; subst m1'
  simp only [instanceName_plain_some] at hFn
  obtain ⟨ws, as, hw8, ha16, hfin, hmw, hma, rfl, hm1⟩ := dot_tile16_fp8_eval_sound hwLen haLen hFn
  subst m1
  rw [matchPattern_bind] at hM1; cases hM1
  simp only [List.cons_append, List.nil_append] at body
  obtain ⟨_, m2, _, hEq, hM2, body⟩ := body.letValue_inv
  obtain ⟨lx, mL, ry, hLx, hRy, hxy, _⟩ := evalExpr_assertEq_inv hEq
  obtain ⟨rfl, hmL⟩ := computes_var (world := W) (h := h) (n := "sum") rfl lx mL hLx; subst mL
  obtain ⟨rfl, hm2⟩ := computes_var (world := W) (h := h) (n := "expected") rfl ry m2 hRy; subst m2
  have hsum : (0 : F) + (w4a8DotFp8ScaledZ ws as : F) = expected := Value.field.inj hxy
  rw [zero_add] at hsum
  rw [matchPattern_wildcard] at hM2; cases hM2
  obtain ⟨rfl, rfl⟩ := body.literal_inv
  exact ⟨ws, as, hw8, ha16, hfin, hmw, hma, hsum.symm, rfl, rfl⟩

/-! ## Section 5: Headline Chained AIR Soundness Theorems (`w4a8_i8_air_sound`, `w4a8_fp8_air_sound`) -/

/-- Chained multi-tile AIR trace predicate for `Int4W4A8::dot_tile16_i8` (`K = 16 * T ≤ 2^52`). -/
def ChainedW4A8I8Trace {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized) :
    F → List (List F) → List (List F) → F → Prop
  | accIn, [], [], accOut => accIn = accOut
  | accIn, wT :: wRest, aT :: aRest, accOut =>
    ∃ (accMid : F) (rom : WireROM F) (wires : List (WireValue F))
      (output : WireValue F) (rows : List (Circuit.Row F)),
      wT.length = 8 ∧ aT.length = 16 ∧
      compiled.artifact.check rom ⟨"Int4W4A8::dot_tile16_i8", wires, output⟩ rows = .ok () ∧
      DecodesValues specialized.program.enums wires
        (entryValues [.field accIn, .tuple (wT.map Value.field), .tuple (aT.map Value.field)]) ∧
      output.decode specialized.program.enums = some (.field accMid) ∧
      ChainedW4A8I8Trace compiled accMid wRest aRest accOut
  | _, _, _, _ => False

private theorem chainedW4A8I8_aux {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    (accZ : Int) (wTiles aTiles : List (List F)) (outF : F)
    (htrace : ChainedW4A8I8Trace compiled (accZ : F) wTiles aTiles outF) :
    ∃ ws as : List UInt8,
      ws.length = wTiles.flatten.length ∧ as.length = aTiles.flatten.length ∧
      2 * ws.length = as.length ∧
      wTiles.flatten = ws.map (fun u => (u.toNat : F)) ∧
      aTiles.flatten = as.map (fun u => (u.toNat : F)) ∧
      outF = ((accZ + w4a8DotI8Z ws as : Int) : F) := by
  induction wTiles generalizing aTiles accZ with
  | nil =>
    cases aTiles with
    | nil =>
      simp only [ChainedW4A8I8Trace] at htrace
      refine ⟨[], [], rfl, rfl, rfl, rfl, rfl, ?_⟩
      simp [w4a8DotI8Z, htrace]
    | cons _ _ => exact False.elim htrace
  | cons wT wRest ih =>
    cases aTiles with
    | nil => exact False.elim htrace
    | cons aT aRest =>
      obtain ⟨accMid, rom, wires, output, rows, hw8, ha16, hchk, hargs, hdec, hrest⟩ := htrace
      obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled hchk hargs hdec
      obtain ⟨wsT, asT, hws8, has16, hmapW, hmapA, hMid, _⟩ :=
        dot_tile16_i8_eval_sound hw8 ha16 hev
      cases hMid
      have hcast : (accZ : F) + (w4a8DotI8Z wsT asT : F) =
          ((accZ + w4a8DotI8Z wsT asT : Int) : F) := by rw [Int.cast_add]
      rw [hcast] at hrest
      obtain ⟨wsR, asR, hlenW, hlenA, h2, hflatW, hflatA, hout⟩ :=
        ih (accZ + w4a8DotI8Z wsT asT) aRest hrest
      refine ⟨wsT ++ wsR, asT ++ asR, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [List.flatten_cons, hw8, hws8, hlenW]
      · simp [List.flatten_cons, ha16, has16, hlenA]
      · simp [hws8, has16]; omega
      · simp [List.flatten_cons, List.map_append, hmapW, hflatW]
      · simp [List.flatten_cons, List.map_append, hmapA, hflatA]
      · rw [w4a8DotI8Z_append (by omega), hout]
        congr 1; omega

/-- **Headline AIR Soundness Theorem (`w4a8_i8_air_sound`)**:
Any accepting chained `Int4W4A8::dot_tile16_i8` AIR trace over `K ≤ 2^52` (`8` packed weight
bytes per `16` MACs) enforces with ZERO external range assumptions:
1. Every packed weight byte unpacks two exact signed `INT4 ∈ [-8, 7]` weights (`2×` weight stream cut).
2. Every activation byte decodes an exact signed `INT8 ∈ [-128, 127]`.
3. Exact single-limb Goldilocks quire with zero wraparound: `decodeSigned outF = w4a8DotI8Z ws as`.
4. Exact signed `Int32` fit whenever `K < 2^21`. -/
theorem w4a8_i8_air_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {wTiles aTiles : List (List F)} {outF : F}
    (htrace : ChainedW4A8I8Trace compiled 0 wTiles aTiles outF)
    (hk : aTiles.flatten.length ≤ maxKInt8) :
    ∃ ws as : List UInt8,
      2 * ws.length = as.length ∧
      wTiles.flatten = ws.map (fun u => (u.toNat : F)) ∧
      aTiles.flatten = as.map (fun u => (u.toNat : F)) ∧
      decodeSigned outF = w4a8DotI8Z ws as ∧
      (as.length < maxKInt32 → isInt32 (decodeSigned outF)) := by
  obtain ⟨ws, as, _, hlenA, h2, hflatW, hflatA, hout⟩ :=
    chainedW4A8I8_aux compiled 0 wTiles aTiles outF (by simpa using htrace)
  simp only [Int.zero_add] at hout
  have hno := int4_w4a8_dot_no_overflow h2 (by omega)
  have hdec : decodeSigned outF = w4a8DotI8Z ws as := by rw [hout]; exact hno.2.2.1
  exact ⟨ws, as, h2, hflatW, hflatA, hdec, fun hlt => hdec ▸ hno.2.2.2 hlt⟩

/-- Chained multi-tile AIR trace predicate for `Int4W4A8::dot_tile16_fp8` (`K = 16 * T ≤ 2^42`). -/
def ChainedW4A8Fp8Trace {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized) :
    F → List (List F) → List (List F) → F → Prop
  | accIn, [], [], accOut => accIn = accOut
  | accIn, wT :: wRest, aT :: aRest, accOut =>
    ∃ (accMid : F) (rom : WireROM F) (wires : List (WireValue F))
      (output : WireValue F) (rows : List (Circuit.Row F)),
      wT.length = 8 ∧ aT.length = 16 ∧
      compiled.artifact.check rom ⟨"Int4W4A8::dot_tile16_fp8", wires, output⟩ rows = .ok () ∧
      DecodesValues specialized.program.enums wires
        (entryValues [.field accIn, .tuple (wT.map Value.field), .tuple (aT.map Value.field)]) ∧
      output.decode specialized.program.enums = some (.field accMid) ∧
      ChainedW4A8Fp8Trace compiled accMid wRest aRest accOut
  | _, _, _, _ => False

private theorem chainedW4A8Fp8_aux {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    (accZ : Int) (wTiles aTiles : List (List F)) (outF : F)
    (htrace : ChainedW4A8Fp8Trace compiled (accZ : F) wTiles aTiles outF) :
    ∃ ws as : List UInt8,
      ws.length = wTiles.flatten.length ∧ as.length = aTiles.flatten.length ∧
      2 * ws.length = as.length ∧
      (∀ a ∈ as, isFiniteFp8 a) ∧
      wTiles.flatten = ws.map (fun u => (u.toNat : F)) ∧
      aTiles.flatten = as.map (fun u => (u.toNat : F)) ∧
      outF = ((accZ + w4a8DotFp8ScaledZ ws as : Int) : F) := by
  induction wTiles generalizing aTiles accZ with
  | nil =>
    cases aTiles with
    | nil =>
      simp only [ChainedW4A8Fp8Trace] at htrace
      refine ⟨[], [], rfl, rfl, rfl, by simp, rfl, rfl, ?_⟩
      simp [w4a8DotFp8ScaledZ, htrace]
    | cons _ _ => exact False.elim htrace
  | cons wT wRest ih =>
    cases aTiles with
    | nil => exact False.elim htrace
    | cons aT aRest =>
      obtain ⟨accMid, rom, wires, output, rows, hw8, ha16, hchk, hargs, hdec, hrest⟩ := htrace
      obtain ⟨_, hev⟩ := genericArtifact_check_sound_field compiled hchk hargs hdec
      obtain ⟨wsT, asT, hws8, has16, hfinT, hmapW, hmapA, hMid, _⟩ :=
        dot_tile16_fp8_eval_sound hw8 ha16 hev
      cases hMid
      have hcast : (accZ : F) + (w4a8DotFp8ScaledZ wsT asT : F) =
          ((accZ + w4a8DotFp8ScaledZ wsT asT : Int) : F) := by rw [Int.cast_add]
      rw [hcast] at hrest
      obtain ⟨wsR, asR, hlenW, hlenA, h2, hfinR, hflatW, hflatA, hout⟩ :=
        ih (accZ + w4a8DotFp8ScaledZ wsT asT) aRest hrest
      refine ⟨wsT ++ wsR, asT ++ asR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [List.flatten_cons, hw8, hws8, hlenW]
      · simp [List.flatten_cons, ha16, has16, hlenA]
      · simp [hws8, has16]; omega
      · intro x hx; rcases List.mem_append.mp hx with h | h
        · exact hfinT x h
        · exact hfinR x h
      · simp [List.flatten_cons, List.map_append, hmapW, hflatW]
      · simp [List.flatten_cons, List.map_append, hmapA, hflatA]
      · rw [w4a8DotFp8ScaledZ_append (by omega), hout]
        congr 1; omega

/-- **Headline AIR Soundness Theorem (`w4a8_fp8_air_sound`)**:
Any accepting chained `Int4W4A8::dot_tile16_fp8` AIR trace over `K ≤ 2^42` enforces:
1. Every FP8 activation byte is finite (`≠ 0x7F`, `≠ 0xFF`).
2. Exact single-limb Goldilocks & signed `Int64` quire (quantum `2^-9`) with zero wraparound. -/
theorem w4a8_fp8_air_sound {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : Optimized.GenericArtifact specialized)
    {wTiles aTiles : List (List F)} {outF : F}
    (htrace : ChainedW4A8Fp8Trace compiled 0 wTiles aTiles outF)
    (hk : aTiles.flatten.length ≤ maxKFp8) :
    ∃ ws as : List UInt8,
      2 * ws.length = as.length ∧
      (∀ a ∈ as, isFiniteFp8 a) ∧
      wTiles.flatten = ws.map (fun u => (u.toNat : F)) ∧
      aTiles.flatten = as.map (fun u => (u.toNat : F)) ∧
      decodeSigned outF = w4a8DotFp8ScaledZ ws as ∧
      isInt64 (decodeSigned outF) := by
  obtain ⟨ws, as, _, hlenA, h2, hfin, hflatW, hflatA, hout⟩ :=
    chainedW4A8Fp8_aux compiled 0 wTiles aTiles outF (by simpa using htrace)
  simp only [Int.zero_add] at hout
  have hno := int4_w4a8_fp8_dot_no_overflow h2 (by omega) hfin
  have hdec : decodeSigned outF = w4a8DotFp8ScaledZ ws as := by rw [hout]; exact hno.2.2.2
  exact ⟨ws, as, h2, hfin, hflatW, hflatA, hdec, hdec ▸ hno.2.2.1⟩

/-- Single-tile `ModulesArtifact` AIR soundness for `Int4W4A8::verify_dot_tile16_i8`. -/
theorem w4a8VerifyTile16I8ModulesAir_sound {prepared : Modules.Prepared program}
    (m : Matches prepared) (compiled : Optimized.ModulesArtifact prepared)
    {rom : WireROM F} {xws xas : List F} {expected outF : F}
    {wires : List (WireValue F)} {output : WireValue F} {rows : List (Circuit.Row F)}
    (hw8 : xws.length = 8) (ha16 : xas.length = 16)
    (hres : ∀ entry, prepared.find? "Int4W4A8::verify_dot_tile16_i8" = some entry →
      entry.resolved.name = "Int4W4A8::verify_dot_tile16_i8")
    (checked : compiled.check rom "Int4W4A8::verify_dot_tile16_i8" wires output rows = .ok ())
    (arguments : DecodesValues compiled.specialized.program.enums wires
      (entryValues [.tuple (xws.map Value.field), .tuple (xas.map Value.field), .field expected]))
    (decoded : output.decode compiled.specialized.program.enums = some (.field outF)) :
    ∃ ws as : List UInt8, ws.length = 8 ∧ as.length = 16 ∧
      xws = ws.map (fun u => (u.toNat : F)) ∧ xas = as.map (fun u => (u.toNat : F)) ∧
      decodeSigned expected = w4a8DotI8Z ws as ∧ isInt32 (decodeSigned expected) ∧ outF = 1 := by
  obtain ⟨entry, _, hfind, hev⟩ :=
    modulesArtifact_check_sound_field compiled checked arguments decoded
  rw [m.world_eq, hres entry hfind] at hev
  obtain ⟨ws, as, hws8, has16, hmw, hma, hexp, hout1, _⟩ :=
    verify_dot_tile16_i8_eval_sound hw8 ha16 hev
  cases hout1
  have hno := int4_w4a8_dot_no_overflow (wBytes := ws) (aBytes := as) (by omega) (by unfold maxKInt8; omega)
  have hdec : decodeSigned expected = w4a8DotI8Z ws as := by rw [hexp]; exact hno.2.2.1
  exact ⟨ws, as, hws8, has16, hmw, hma, hdec,
    hdec ▸ hno.2.2.2 (by unfold maxKInt32; omega), rfl⟩

/-! ## Section 6: Axiom Audits -/

/-- info: 'IxCCAiurZkml.Quant.Int4W4A8.int4_w4a8_dot_no_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int4_w4a8_dot_no_overflow

/-- info: 'IxCCAiurZkml.Quant.Int4W4A8.w4a8_i8_air_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms w4a8_i8_air_sound

/-- info: 'IxCCAiurZkml.Quant.Int4W4A8.w4a8_fp8_air_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms w4a8_fp8_air_sound

/-- info: 'IxCCAiurZkml.Quant.Int4W4A8.unpack_int4_pair_rejects_oob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unpack_int4_pair_rejects_oob

/-- info: 'IxCCAiurZkml.Quant.Int4W4A8.decode_fp8_rejects_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decode_fp8_rejects_nan

end IxCCAiurZkml.Quant.Int4W4A8
