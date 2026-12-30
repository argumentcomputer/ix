/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0 / MIT compatible terms; see LICENSE.
ML format semantics adapted from FloatLib (MIT, FloatLib Team) onto IxFP.Spec.
-/

import IxFP.Spec.IEEE.Spec.Basic
import IxFP.Spec.IEEE.Spec.Bijection
import IxFP.Spec.IEEE.Format

/-!
# ML Floating-Point Formats and Exact Integer Superaccumulators

Single-carrier `Init`-only lossless specifications for all 10 numeric formats
required by `IxFP`:

* IEEE binary interchange formats (via `IEEEFloat.Format`, `Bits`, `Value`,
  with lossless `decode`/`encode` bijection):
  `F16` (`⟨5, 11⟩`), `BF16` (`⟨8, 8⟩`), `F32` (`⟨8, 24⟩`), `F64` (`⟨11, 53⟩`),
  and `FP8_E5M2` (`⟨5, 3⟩`).
* OCP / NVIDIA ML formats with dedicated lossless `decode`/`encode` bijections:
  - `FP8_E4M3FN`: 4 exponent bits, 3 fraction bits, bias 7, finite-max `±448`,
    no infinities, NaN at `0x7F` / `0xFF` (canonical qNaN `0x7F`, no sNaN).
  - `MX_E8M0`: 8-bit unsigned exponent-only scale, `0..254 ↦ 2^(b - 127)`,
    NaN at `0xFF`.
  - `NVFP4_E2M1`: 4-bit E2M1 element, bias 1, all 16 codes finite
    (`{±0, ±0.5, ±1, ±1.5, ±2, ±3, ±4, ±6}`), no infinities, no NaNs.
* Exact integer superaccumulators:
  - `QuireI32`: `Int32` exact accumulator for `INT8 × INT8` dot products
    (associative in `ℤ`, overflow-free for `K ≤ 2^17 - 1` on full `INT8` or
    `K ≤ 2^17` on symmetric `[-127, 127]`).
  - `QuireI64`: `Int64` exact accumulator for `FP8_E4M3FN × FP8_E4M3FN` dot
    products at quantum `2^(-18)` (associative in `ℤ`, overflow-free for
    `K ≤ 2^27`).

Also defines `MLFormat`, `MLBits`, `MLValue`, `mlDecode`, `mlEncode`, with
uniform lossless bijection theorems `mlDecode_mlEncode` and `mlEncode_mlDecode`,
plus `mlToRat?`.
-/

namespace IxFP
namespace Spec

open IEEEFloat

/-- OCP FP8 E5M2 as an IEEE binary interchange format (`e = 5`, `p = 3`). -/
def fp8E5m2Format : Format := ⟨5, 3⟩

theorem fp8E5m2Format_width : fp8E5m2Format.width = 8 := rfl

theorem fp8E5m2Format_wf : fp8E5m2Format.WF := by decide

instance : Format.IsWF fp8E5m2Format := ⟨fp8E5m2Format_wf⟩

/-! ## Canonical quiet NaN constants -/

def canonicalQNaNF16 : BitVec 16 := 0x7E00#16
def canonicalQNaNBF16 : BitVec 16 := 0x7FC0#16
def canonicalQNaNF32 : BitVec 32 := 0x7FC0_0000#32
def canonicalQNaNF64 : BitVec 64 := 0x7FF8_0000_0000_0000#64
def canonicalQNaNE4M3 : BitVec 8 := 0x7F#8
def canonicalQNaNE5M2 : BitVec 8 := 0x7E#8
def canonicalQNaNE8M0 : BitVec 8 := 0xFF#8

/-! ## OCP FP8 E4M3FN (finite-max `±448`, no infinities, NaN at `0x7F`/`0xFF`) -/

/-- Decoded value of an OCP FP8 E4M3FN byte. -/
inductive E4M3FNValue where
  | finite (sign : Bool) (bexp : Fin 16) (frac : Fin 8)
    (notNaN : ¬(bexp.val = 15 ∧ frac.val = 7))
  | nan (sign : Bool)
  deriving DecidableEq, Repr

namespace E4M3FN

/-- Canonical `+qNaN` encoding of E4M3FN (`0x7F`). -/
def canonicalQNaN : BitVec 8 := 0x7F#8

def signOf (b : BitVec 8) : Bool := b.getLsbD 7
def bexpOf (b : BitVec 8) : Nat := (b.toNat >>> 3) &&& 0xF
def fracOf (b : BitVec 8) : Nat := b.toNat &&& 0x7

theorem bexpOf_lt (b : BitVec 8) : bexpOf b < 16 := by
  unfold bexpOf
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

theorem fracOf_lt (b : BitVec 8) : fracOf b < 8 := by
  unfold fracOf
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

def isNaN (b : BitVec 8) : Bool := (b &&& 0x7F#8) == 0x7F#8

def isFinite (b : BitVec 8) : Bool := !isNaN b

/-- Decode an E4M3FN byte losslessly to `E4M3FNValue`. -/
def decode (b : BitVec 8) : E4M3FNValue :=
  let s := signOf b
  let e := bexpOf b
  let m := fracOf b
  if h : e = 15 ∧ m = 7 then .nan s
  else .finite s ⟨e, bexpOf_lt b⟩ ⟨m, fracOf_lt b⟩ h

/-- Encode an `E4M3FNValue` losslessly to a byte. -/
def encode : E4M3FNValue → BitVec 8
  | .nan s => BitVec.ofNat 8 ((if s then 0x80 else 0) ||| 0x7F)
  | .finite s e m _ => BitVec.ofNat 8 ((if s then 0x80 else 0) ||| (e.val <<< 3) ||| m.val)

private theorem or_encode_eq_add : ∀ (s : Bool) (e : Fin 16) (m : Fin 8),
    ((if s then 0x80 else 0) ||| (e.val <<< 3) ||| m.val) % 256 =
      (if s then 128 else 0) + e.val * 8 + m.val := by
  intro s e m
  have : ∀ (s : Bool) (e : Fin 16) (m : Fin 8),
      ((if s then 0x80 else 0) ||| (e.val <<< 3) ||| m.val) =
        (if s then 128 else 0) + e.val * 8 + m.val := by
    decide
  rw [this s e m]
  have := e.isLt; have := m.isLt
  cases s <;> simp <;> omega

private theorem toNat_encode_finite (s : Bool) (e : Fin 16) (m : Fin 8)
    (h : ¬(e.val = 15 ∧ m.val = 7)) :
    (encode (.finite s e m h)).toNat = (if s then 128 else 0) + e.val * 8 + m.val := by
  unfold encode
  simp only [BitVec.toNat_ofNat]
  exact or_encode_eq_add s e m

theorem decode_encode (v : E4M3FNValue) : decode (encode v) = v := by
  cases v with
  | nan s =>
    cases s <;> decide
  | finite s e m h =>
    have hb : (encode (.finite s e m h)).toNat =
        (if s then 128 else 0) + e.val * 8 + m.val := toNat_encode_finite s e m h
    have hs : signOf (encode (.finite s e m h)) = s := by
      unfold signOf
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, hb]
      have htb : ∀ (s' : Bool) (e' : Fin 16) (m' : Fin 8),
          ((if s' then 128 else 0) + e'.val * 8 + m'.val).testBit 7 = s' := by
        intro s' e' m'
        have := e'.isLt; have := m'.isLt
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
        cases s' <;> simp <;> omega
      exact htb s e m
    have he : bexpOf (encode (.finite s e m h)) = e.val := by
      unfold bexpOf; rw [hb]
      have htb : ∀ (s' : Bool) (e' : Fin 16) (m' : Fin 8),
          ((((if s' then 128 else 0) + e'.val * 8 + m'.val) >>> 3) &&& 0xF) = e'.val := by decide
      exact htb s e m
    have hm : fracOf (encode (.finite s e m h)) = m.val := by
      unfold fracOf; rw [hb]
      have htb : ∀ (s' : Bool) (e' : Fin 16) (m' : Fin 8),
          (((if s' then 128 else 0) + e'.val * 8 + m'.val) &&& 0x7) = m'.val := by decide
      exact htb s e m
    unfold decode
    have hnot : ¬(bexpOf (encode (.finite s e m h)) = 15 ∧
        fracOf (encode (.finite s e m h)) = 7) := by
      rw [he, hm]; exact h
    rw [dite_eq_right hnot]
    simp only [hs, he, hm]

theorem encode_decode (b : BitVec 8) : encode (decode b) = b := by
  apply BitVec.eq_of_toNat_eq
  unfold decode
  have hb_lt : b.toNat < 256 := b.isLt
  have hs : signOf b = decide (128 ≤ b.toNat) := by
    unfold signOf
    rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
      Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    by_cases h1 : 128 ≤ b.toNat <;> simp [h1] <;> omega
  have he : bexpOf b = (b.toNat / 8) % 16 := by
    unfold bexpOf
    rw [Nat.shiftRight_eq_div_pow, show (0xF : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hm : fracOf b = b.toNat % 8 := by
    unfold fracOf
    rw [show (0x7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  by_cases h : bexpOf b = 15 ∧ fracOf b = 7
  · rw [dite_eq_left h]
    rcases h with ⟨h1, h2⟩
    unfold encode; rw [hs]
    have hnan : ∀ (s' : Bool), ((if s' then 0x80 else 0) ||| 0x7F) % 256 =
        (if s' then 255 else 127) := by decide
    simp only [BitVec.toNat_ofNat, hnan]
    by_cases h128 : 128 ≤ b.toNat <;> simp [h128] <;> omega
  · rw [dite_eq_right h]
    rw [toNat_encode_finite (signOf b) ⟨bexpOf b, bexpOf_lt b⟩ ⟨fracOf b, fracOf_lt b⟩ h]
    change (if signOf b then 128 else 0) + bexpOf b * 8 + fracOf b = b.toNat
    rw [hs, he, hm]
    by_cases h128 : 128 ≤ b.toNat <;> simp [h128] <;> omega

/-- Exact integer scaled by `2^9 = 512` (so quantum `2^(-9)` becomes `1`).
Every finite E4M3FN byte has `|toIntScaled b| ≤ 448 * 512 = 229,376`. -/
def toIntScaled? (b : BitVec 8) : Option Int :=
  match decode b with
  | .nan _ => none
  | .finite s e m _ =>
    let mag : Nat := if e.val = 0 then m.val else (8 + m.val) * (2 ^ (e.val - 1))
    some (if s then -(mag : Int) else (mag : Int))

/-- Exact rational denotation of an E4M3FN byte (`none` for `0x7F`/`0xFF`). -/
def toRat? (b : BitVec 8) : Option Rat :=
  (toIntScaled? b).map fun k => (k : Rat) / (512 : Rat)

theorem toIntScaled?_bound (b : BitVec 8) (k : Int) (h : toIntScaled? b = some k) :
    -229376 ≤ k ∧ k ≤ 229376 := by
  unfold toIntScaled? decode at h
  by_cases hnn : bexpOf b = 15 ∧ fracOf b = 7
  · rw [dite_eq_left hnn] at h; cases h
  · rw [dite_eq_right hnn] at h
    simp only [Option.some.injEq] at h
    have he : bexpOf b < 16 := bexpOf_lt b
    have hm : fracOf b < 8 := fracOf_lt b
    have hmag : (if bexpOf b = 0 then fracOf b
        else (8 + fracOf b) * 2 ^ (bexpOf b - 1)) ≤ 229376 := by
      by_cases h0 : bexpOf b = 0
      · simp [h0]; omega
      · simp only [h0, ite_false]
        by_cases h15 : bexpOf b = 15
        · rw [h15] at hnn ⊢
          have hm6 : fracOf b ≤ 6 := by omega
          have h14 : (8 + fracOf b) * 2 ^ (15 - 1) ≤ 14 * 16384 :=
            Nat.mul_le_mul (by omega) (by decide)
          omega
        · have hp : 2 ^ (bexpOf b - 1) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by omega) (by omega)
          have h1 : 8 + fracOf b ≤ 15 := by omega
          calc (8 + fracOf b) * 2 ^ (bexpOf b - 1) ≤ 15 * 2 ^ 13 := Nat.mul_le_mul h1 hp
            _ ≤ 229376 := by decide
    subst h
    have hle : ((if bexpOf b = 0 then fracOf b
        else (8 + fracOf b) * 2 ^ (bexpOf b - 1) : Nat) : Int) ≤ 229376 := Int.ofNat_le.mpr hmag
    have hge : (0 : Int) ≤ ((if bexpOf b = 0 then fracOf b
        else (8 + fracOf b) * 2 ^ (bexpOf b - 1) : Nat) : Int) := Int.natCast_nonneg _
    cases signOf b <;> simp <;> omega

end E4M3FN

/-! ## OCP MX E8M0 (unsigned exponent-only scale, `0xFF` = NaN) -/

/-- Decoded value of an OCP MX E8M0 scale byte. -/
inductive E8M0Value where
  | scale (exp : Fin 255)
  | nan
  deriving DecidableEq, Repr

namespace E8M0

def canonicalQNaN : BitVec 8 := 0xFF#8

def isNaN (b : BitVec 8) : Bool := b == 0xFF#8

/-- Decode an E8M0 byte losslessly (`0..254 ↦ scale e`, `0xFF ↦ nan`). -/
def decode (b : BitVec 8) : E8M0Value :=
  if h : b.toNat < 255 then .scale ⟨b.toNat, h⟩ else .nan

/-- Encode an `E8M0Value` losslessly to a byte. -/
def encode : E8M0Value → BitVec 8
  | .scale e => BitVec.ofNat 8 e.val
  | .nan => 0xFF#8

theorem decode_encode (v : E8M0Value) : decode (encode v) = v := by
  cases v with
  | nan => decide
  | scale e =>
    unfold decode encode
    have he : e.val < 255 := e.isLt
    have hm : e.val % 256 = e.val := Nat.mod_eq_of_lt (by omega)
    simp only [BitVec.toNat_ofNat, hm, he, dite_true]

theorem encode_decode (b : BitVec 8) : encode (decode b) = b := by
  apply BitVec.eq_of_toNat_eq
  unfold decode
  have hb := b.isLt
  split
  · rename_i h
    simp [encode]
  · rename_i h
    have : b.toNat = 255 := by omega
    simp [encode, this]

/-- Exact rational value of an E8M0 scale: `2^(b - 127)` for `b < 255`, `none` for `0xFF`. -/
def toRat? (b : BitVec 8) : Option Rat :=
  match decode b with
  | .nan => none
  | .scale e => some ((2 : Rat) ^ ((e.val : Int) - 127))

/-- Apply an E8M0 scale to a rational value (`none` iff the scale is `0xFF`). -/
def scaleRat? (s : BitVec 8) (x : Rat) : Option Rat :=
  (toRat? s).map (· * x)

theorem scaleRat?_eq_mul {s : BitVec 8} (hs : s.toNat < 255) (x : Rat) :
    scaleRat? s x = some ((2 : Rat) ^ ((s.toNat : Int) - 127) * x) := by
  simp [scaleRat?, toRat?, decode, hs]

end E8M0

/-! ## OCP / NVIDIA NVFP4 E2M1 (all 16 codes finite, no inf, no NaN) -/

/-- Decoded value of a 4-bit NVFP4 E2M1 code (all 16 values finite). -/
inductive E2M1Value where
  | finite (sign : Bool) (mag : Fin 8)
  deriving DecidableEq, Repr

namespace E2M1

def signOf (b : BitVec 4) : Bool := b.getLsbD 3
def magOf (b : BitVec 4) : Nat := b.toNat &&& 0x7

theorem magOf_lt (b : BitVec 4) : magOf b < 8 := by
  unfold magOf
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

/-- Decode a 4-bit E2M1 nibble losslessly. -/
def decode (b : BitVec 4) : E2M1Value :=
  .finite (signOf b) ⟨magOf b, magOf_lt b⟩

/-- Encode an `E2M1Value` losslessly to a 4-bit nibble. -/
def encode : E2M1Value → BitVec 4
  | .finite s m => BitVec.ofNat 4 ((if s then 8 else 0) + m.val)

theorem decode_encode (v : E2M1Value) : decode (encode v) = v := by
  have hall : ∀ (s : Bool) (m : Fin 8), decode (encode (.finite s m)) = .finite s m := by decide
  cases v with
  | finite s m => exact hall s m

theorem encode_decode (b : BitVec 4) : encode (decode b) = b := by
  have hall : ∀ x : Fin 16, encode (decode (BitVec.ofNat 4 x.val)) = BitVec.ofNat 4 x.val := by
    decide
  simpa using hall ⟨b.toNat, b.isLt⟩

/-- Exact magnitude doubled (so `{0, 1, 2, 3, 4, 6, 8, 12}` corresponds to
`{0, 0.5, 1, 1.5, 2, 3, 4, 6}`). -/
def magDouble : Fin 8 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 6
  | ⟨6, _⟩ => 8
  | ⟨7, _⟩ => 12

/-- Exact signed integer value scaled by `2` (quantum `0.5`). -/
def toIntHalfScaled (b : BitVec 4) : Int :=
  match decode b with
  | .finite s m =>
    let d : Int := magDouble m
    if s then -d else d

/-- Exact rational value of a 4-bit E2M1 code (always defined; never NaN or Inf). -/
def toRat (b : BitVec 4) : Rat :=
  (toIntHalfScaled b : Rat) / (2 : Rat)

theorem toRat_never_none (b : BitVec 4) : (some (toRat b)).isSome = true := rfl

end E2M1

/-! ## Exact Integer Superaccumulators (`QuireI32`, `QuireI64`) -/

/-- Exact 32-bit two's-complement integer superaccumulator for `INT8 × INT8`
dot products. Addition is exact and associative in `ℤ` within `[-2^31, 2^31 - 1]`. -/
structure QuireI32 where
  bits : BitVec 32
  deriving DecidableEq, Repr, Inhabited

namespace QuireI32

def zero : QuireI32 := ⟨0#32⟩
def toInt (q : QuireI32) : Int := q.bits.toInt
def ofInt (x : Int) : QuireI32 := ⟨BitVec.ofInt 32 x⟩
def toRat (q : QuireI32) : Rat := (q.toInt : Rat)

def add (a b : QuireI32) : QuireI32 := ⟨a.bits + b.bits⟩

def mulAddI8 (q : QuireI32) (a b : BitVec 8) : QuireI32 :=
  let p : Int := a.toInt * b.toInt
  ⟨q.bits + BitVec.ofInt 32 p⟩

private theorem bmod_eq_self_of_bounds {w : Nat} (hw : 0 < w) {x : Int}
    (hlo : -(2 ^ (w - 1) : Int) ≤ x) (hhi : x < 2 ^ (w - 1)) :
    x.bmod (2 ^ w) = x := by
  have h1 : (2 ^ w : Nat) = 2 * 2 ^ (w - 1) := by
    match w, hw with
    | k + 1, _ =>
      show 2 ^ (k + 1) = 2 * 2 ^ k
      rw [Nat.pow_succ, Nat.mul_comm]
  have hlo' : -(((2 ^ (w - 1) : Nat) : Int)) ≤ x := by simpa using hlo
  have hhi' : x < ((2 ^ (w - 1) : Nat) : Int) := by simpa using hhi
  rw [Int.bmod_def, h1]
  have hhalf : (((2 * 2 ^ (w - 1) : Nat) : Int) + 1) / 2 = ((2 ^ (w - 1) : Nat) : Int) := by omega
  rw [hhalf]
  by_cases hx : 0 ≤ x
  · have hmod : x % ((2 * 2 ^ (w - 1) : Nat) : Int) = x :=
      Int.emod_eq_of_lt hx (by omega)
    rw [hmod, ite_eq_left (by omega)]
  · have hpos : 0 ≤ x + ((2 * 2 ^ (w - 1) : Nat) : Int) := by omega
    have hlt : x + ((2 * 2 ^ (w - 1) : Nat) : Int) < ((2 * 2 ^ (w - 1) : Nat) : Int) := by omega
    have hmod : x % ((2 * 2 ^ (w - 1) : Nat) : Int) = x + ((2 * 2 ^ (w - 1) : Nat) : Int) := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt hpos hlt]
    rw [hmod, ite_eq_right (by omega)]; omega

theorem toInt_ofInt_eq {x : Int} (hlo : -(2 ^ 31 : Int) ≤ x) (hhi : x < 2 ^ 31) :
    (ofInt x).toInt = x := by
  unfold ofInt toInt
  rw [BitVec.toInt_ofInt]
  exact bmod_eq_self_of_bounds (w := 32) (by decide) hlo hhi

theorem add_assoc (a b c : QuireI32) : add (add a b) c = add a (add b c) := by
  unfold add; simp [BitVec.add_assoc]

theorem add_comm (a b : QuireI32) : add a b = add b a := by
  unfold add; simp [BitVec.add_comm]

theorem add_zero (a : QuireI32) : add a zero = a := by
  unfold add zero; simp

theorem toInt_add_exact (a b : QuireI32)
    (hlo : -(2 ^ 31 : Int) ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 31) :
    (add a b).toInt = a.toInt + b.toInt := by
  unfold add toInt
  rw [BitVec.toInt_add]
  exact bmod_eq_self_of_bounds (w := 32) (by decide) hlo hhi

private theorem int_mul_bounds {a b M : Int} (hM : 0 ≤ M)
    (ha1 : -M ≤ a) (ha2 : a ≤ M) (hb1 : -M ≤ b) (hb2 : b ≤ M) :
    -(M * M) ≤ a * b ∧ a * b ≤ M * M := by
  have h1 : a.natAbs ≤ M.natAbs := by omega
  have h2 : b.natAbs ≤ M.natAbs := by omega
  have hprod : (a * b).natAbs ≤ M.natAbs * M.natAbs := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul h1 h2
  have hMM : ((M.natAbs * M.natAbs : Nat) : Int) = M * M := by
    rw [Int.natCast_mul]
    have : (M.natAbs : Int) = M := by omega
    rw [this]
  omega

theorem mulI8_bound (a b : BitVec 8) :
    -(16384 : Int) ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ 16384 := by
  have ha : -128 ≤ a.toInt ∧ a.toInt ≤ 128 := ⟨by have := a.le_toInt; omega, by have := a.toInt_lt; omega⟩
  have hb : -128 ≤ b.toInt ∧ b.toInt ≤ 128 := ⟨by have := b.le_toInt; omega, by have := b.toInt_lt; omega⟩
  simpa using int_mul_bounds (M := 128) (by decide) ha.1 ha.2 hb.1 hb.2

theorem toRat_mulAddI8_exact (q : QuireI32) (a b : BitVec 8)
    (hlo : -(2 ^ 31 : Int) ≤ q.toInt + a.toInt * b.toInt)
    (hhi : q.toInt + a.toInt * b.toInt < 2 ^ 31) :
    (mulAddI8 q a b).toRat = q.toRat + (a.toInt : Rat) * (b.toInt : Rat) := by
  have hp := mulI8_bound a b
  have hpi : (BitVec.ofInt 32 (a.toInt * b.toInt)).toInt = a.toInt * b.toInt := by
    rw [BitVec.toInt_ofInt]
    exact bmod_eq_self_of_bounds (w := 32) (by decide) (by omega) (by omega)
  have hsum : (mulAddI8 q a b).toInt = q.toInt + a.toInt * b.toInt := by
    unfold mulAddI8 toInt
    rw [BitVec.toInt_add, hpi]
    exact bmod_eq_self_of_bounds (w := 32) (by decide) hlo hhi
  unfold toRat
  rw [hsum]
  simp [Rat.intCast_add, Rat.intCast_mul]

/-- `K ≤ 131071` (`2^17 - 1`) arbitrary `INT8` products fit exactly in `QuireI32`. -/
theorem dotI8_bound (K : Nat) (hK : K ≤ 131071) :
    (K : Int) * 16384 < 2 ^ 31 ∧ -(2 ^ 31 : Int) ≤ -((K : Int) * 16256) := by
  omega

end QuireI32

/-- Exact 64-bit two's-complement integer superaccumulator for
`FP8_E4M3FN × FP8_E4M3FN` dot products at exact quantum `2^(-18) = 1 / 262144`.
Every finite `FP8_E4M3FN` product has `|a * b * 2^18| ≤ (448 * 512)^2 = 52,613,349,376 < 2^36`,
so up to `K ≤ 2^27` products accumulate with ZERO rounding error and strict associativity. -/
structure QuireI64 where
  bits : BitVec 64
  deriving DecidableEq, Repr, Inhabited

namespace QuireI64

def quantumDenom : Nat := 262144  -- 2^18

def zero : QuireI64 := ⟨0#64⟩
def toInt (q : QuireI64) : Int := q.bits.toInt
def ofInt (x : Int) : QuireI64 := ⟨BitVec.ofInt 64 x⟩
def toRat (q : QuireI64) : Rat := (q.toInt : Rat) / (quantumDenom : Rat)

def add (a b : QuireI64) : QuireI64 := ⟨a.bits + b.bits⟩

/-- Accumulate a finite `FP8_E4M3FN × FP8_E4M3FN` product (`none` if either operand is NaN). -/
def mulAddE4M3FN? (q : QuireI64) (a b : BitVec 8) : Option QuireI64 :=
  match E4M3FN.toIntScaled? a, E4M3FN.toIntScaled? b with
  | some ka, some kb => some ⟨q.bits + BitVec.ofInt 64 (ka * kb)⟩
  | _, _ => none

theorem toInt_ofInt_eq {x : Int} (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    (ofInt x).toInt = x := by
  unfold ofInt toInt
  rw [BitVec.toInt_ofInt]
  exact QuireI32.bmod_eq_self_of_bounds (w := 64) (by decide) hlo hhi

theorem add_assoc (a b c : QuireI64) : add (add a b) c = add a (add b c) := by
  unfold add; simp [BitVec.add_assoc]

theorem add_comm (a b : QuireI64) : add a b = add b a := by
  unfold add; simp [BitVec.add_comm]

theorem add_zero (a : QuireI64) : add a zero = a := by
  unfold add zero; simp

theorem e4m3_prod_bound {ka kb : Int}
    (ha : -229376 ≤ ka ∧ ka ≤ 229376) (hb : -229376 ≤ kb ∧ kb ≤ 229376) :
    -(52613349376 : Int) ≤ ka * kb ∧ ka * kb ≤ 52613349376 := by
  simpa using QuireI32.int_mul_bounds (M := 229376) (by decide) ha.1 ha.2 hb.1 hb.2

/-- `K ≤ 2^27` (`134,217,728`) `FP8_E4M3FN` products fit exactly in `QuireI64` without overflow. -/
theorem dotE4M3FN_bound (K : Nat) (hK : K ≤ 2 ^ 27) :
    (K : Int) * 52613349376 < 2 ^ 63 ∧ -(2 ^ 63 : Int) ≤ -((K : Int) * 52613349376) := by
  omega

theorem toRat_mulAddE4M3FN?_exact (q : QuireI64) (a b : BitVec 8)
    (ka kb : Int) (ha : E4M3FN.toIntScaled? a = some ka) (hb : E4M3FN.toIntScaled? b = some kb)
    (hlo : -(2 ^ 63 : Int) ≤ q.toInt + ka * kb) (hhi : q.toInt + ka * kb < 2 ^ 63) :
    ∃ q', mulAddE4M3FN? q a b = some q' ∧
      q'.toInt = q.toInt + ka * kb ∧
      q'.toRat = q.toRat + ((ka : Rat) / 512) * ((kb : Rat) / 512) := by
  have hp := e4m3_prod_bound (E4M3FN.toIntScaled?_bound a ka ha)
    (E4M3FN.toIntScaled?_bound b kb hb)
  have hpi : (BitVec.ofInt 64 (ka * kb)).toInt = ka * kb := by
    rw [BitVec.toInt_ofInt]
    exact QuireI32.bmod_eq_self_of_bounds (w := 64) (by decide) (by omega) (by omega)
  have hsum : (⟨q.bits + BitVec.ofInt 64 (ka * kb)⟩ : QuireI64).toInt = q.toInt + ka * kb := by
    unfold toInt
    rw [BitVec.toInt_add, hpi]
    exact QuireI32.bmod_eq_self_of_bounds (w := 64) (by decide) hlo hhi
  refine ⟨⟨q.bits + BitVec.ofInt 64 (ka * kb)⟩, by simp [mulAddE4M3FN?, ha, hb], hsum, ?_⟩
  unfold toRat quantumDenom
  rw [hsum]
  have h512 : ((512 : Rat)⁻¹) * ((512 : Rat)⁻¹) = (262144 : Rat)⁻¹ := by
    have hnz : (512 : Rat) ≠ 0 := by intro h; have := congrArg Rat.num h; simp at this
    have hmul : ((512 : Rat) * 512) * ((512 : Rat)⁻¹ * (512 : Rat)⁻¹) = 1 := by
      calc (512 : Rat) * 512 * ((512 : Rat)⁻¹ * (512 : Rat)⁻¹)
          = (512 : Rat) * ((512 : Rat) * (512 : Rat)⁻¹) * (512 : Rat)⁻¹ := by
            simp only [Rat.mul_assoc]
        _ = (512 : Rat) * 1 * (512 : Rat)⁻¹ := by rw [Rat.mul_inv_cancel 512 hnz]
        _ = (512 : Rat) * (512 : Rat)⁻¹ := by rw [Rat.mul_one]
        _ = 1 := Rat.mul_inv_cancel 512 hnz
    have h262 : (262144 : Rat) = 512 * 512 := by
      show ((262144 : Int) : Rat) = ((512 : Int) : Rat) * ((512 : Int) : Rat)
      rw [← Rat.intCast_mul]; rfl
    have h262nz : (262144 : Rat) ≠ 0 := by intro h; have := congrArg Rat.num h; simp at this
    calc ((512 : Rat)⁻¹) * ((512 : Rat)⁻¹)
        = (262144 : Rat)⁻¹ * ((262144 : Rat) * ((512 : Rat)⁻¹ * (512 : Rat)⁻¹)) := by
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel 262144 h262nz, Rat.one_mul]
      _ = (262144 : Rat)⁻¹ * 1 := by rw [h262, hmul]
      _ = (262144 : Rat)⁻¹ := Rat.mul_one _
  rw [Rat.intCast_add, Rat.intCast_mul, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def,
      Rat.add_mul]
  change (q.toInt : Rat) * (262144 : Rat)⁻¹ + (ka : Rat) * (kb : Rat) * (262144 : Rat)⁻¹ =
    (q.toInt : Rat) * (262144 : Rat)⁻¹ + (ka : Rat) * (512 : Rat)⁻¹ * ((kb : Rat) * (512 : Rat)⁻¹)
  rw [← h512]
  congr 1
  calc (ka : Rat) * (kb : Rat) * ((512 : Rat)⁻¹ * (512 : Rat)⁻¹)
      = (ka : Rat) * ((kb : Rat) * (512 : Rat)⁻¹) * (512 : Rat)⁻¹ := by simp only [Rat.mul_assoc]
    _ = (ka : Rat) * ((512 : Rat)⁻¹ * (kb : Rat)) * (512 : Rat)⁻¹ := by
        rw [Rat.mul_comm (kb : Rat) (512 : Rat)⁻¹]
    _ = (ka : Rat) * (512 : Rat)⁻¹ * ((kb : Rat) * (512 : Rat)⁻¹) := by simp only [Rat.mul_assoc]

end QuireI64

/-! ## Unified `MLFormat` Bijection Covering All 10 Formats -/

/-- All 10 deterministic numeric formats supported by `IxFP`. -/
inductive MLFormat where
  | f16
  | f32
  | f64
  | bf16
  | fp8E4m3fn
  | fp8E5m2
  | mxE8m0
  | nvfp4E2m1
  | quireI32
  | quireI64
  deriving DecidableEq, Repr, Inhabited

namespace MLFormat

/-- Exact bit width of each format. -/
def width : MLFormat → Nat
  | .f16 => 16
  | .f32 => 32
  | .f64 => 64
  | .bf16 => 16
  | .fp8E4m3fn => 8
  | .fp8E5m2 => 8
  | .mxE8m0 => 8
  | .nvfp4E2m1 => 4
  | .quireI32 => 32
  | .quireI64 => 64

/-- Corresponding IEEE interchange format, when the format is an IEEE binary interchange format. -/
def toIEEE? : MLFormat → Option Format
  | .f16 => some Format.binary16
  | .f32 => some Format.binary32
  | .f64 => some Format.binary64
  | .bf16 => some Format.bfloat16
  | .fp8E5m2 => some fp8E5m2Format
  | _ => none

end MLFormat

/-- Packed bit-vector carrier for any `MLFormat`. -/
abbrev MLBits (f : MLFormat) : Type := BitVec f.width

/-- Structured lossless semantic value for any `MLFormat`. -/
def MLValue : MLFormat → Type
  | .f16 => Value Format.binary16
  | .f32 => Value Format.binary32
  | .f64 => Value Format.binary64
  | .bf16 => Value Format.bfloat16
  | .fp8E4m3fn => E4M3FNValue
  | .fp8E5m2 => Value fp8E5m2Format
  | .mxE8m0 => E8M0Value
  | .nvfp4E2m1 => E2M1Value
  | .quireI32 => Int
  | .quireI64 => Int

/-- Validity predicate for `MLValue f` (exact integer range for quires, field bounds for floats). -/
def mlValueValid : (f : MLFormat) → MLValue f → Prop
  | .f16, v => IEEEFloat.Value.Valid (f := Format.binary16) v
  | .f32, v => IEEEFloat.Value.Valid (f := Format.binary32) v
  | .f64, v => IEEEFloat.Value.Valid (f := Format.binary64) v
  | .bf16, v => IEEEFloat.Value.Valid (f := Format.bfloat16) v
  | .fp8E4m3fn, _ => True
  | .fp8E5m2, v => IEEEFloat.Value.Valid (f := fp8E5m2Format) v
  | .mxE8m0, _ => True
  | .nvfp4E2m1, _ => True
  | .quireI32, (x : Int) => -((2 ^ 31 : Nat) : Int) ≤ x ∧ x < ((2 ^ 31 : Nat) : Int)
  | .quireI64, (x : Int) => -((2 ^ 63 : Nat) : Int) ≤ x ∧ x < ((2 ^ 63 : Nat) : Int)

/-- Lossless decode from `MLBits f` to `MLValue f`. -/
def mlDecode : (f : MLFormat) → MLBits f → MLValue f
  | .f16, b => IEEEFloat.decode (f := Format.binary16) b
  | .f32, b => IEEEFloat.decode (f := Format.binary32) b
  | .f64, b => IEEEFloat.decode (f := Format.binary64) b
  | .bf16, b => IEEEFloat.decode (f := Format.bfloat16) b
  | .fp8E4m3fn, b => E4M3FN.decode b
  | .fp8E5m2, b => IEEEFloat.decode (f := fp8E5m2Format) b
  | .mxE8m0, b => E8M0.decode b
  | .nvfp4E2m1, b => E2M1.decode b
  | .quireI32, b => b.toInt
  | .quireI64, b => b.toInt

/-- Lossless encode from `MLValue f` to `MLBits f`. -/
def mlEncode : (f : MLFormat) → MLValue f → MLBits f
  | .f16, v => IEEEFloat.encode (f := Format.binary16) v
  | .f32, v => IEEEFloat.encode (f := Format.binary32) v
  | .f64, v => IEEEFloat.encode (f := Format.binary64) v
  | .bf16, v => IEEEFloat.encode (f := Format.bfloat16) v
  | .fp8E4m3fn, v => E4M3FN.encode v
  | .fp8E5m2, v => IEEEFloat.encode (f := fp8E5m2Format) v
  | .mxE8m0, v => E8M0.encode v
  | .nvfp4E2m1, v => E2M1.encode v
  | .quireI32, x => BitVec.ofInt 32 x
  | .quireI64, x => BitVec.ofInt 64 x

/-- Left inverse: `mlEncode f (mlDecode f b) = b` for all 10 formats. -/
theorem mlEncode_mlDecode (f : MLFormat) (b : MLBits f) :
    mlEncode f (mlDecode f b) = b := by
  cases f with
  | f16 => exact IEEEFloat.encode_decode (f := Format.binary16) b
  | f32 => exact IEEEFloat.encode_decode (f := Format.binary32) b
  | f64 => exact IEEEFloat.encode_decode (f := Format.binary64) b
  | bf16 => exact IEEEFloat.encode_decode (f := Format.bfloat16) b
  | fp8E4m3fn => exact E4M3FN.encode_decode b
  | fp8E5m2 => exact IEEEFloat.encode_decode (f := fp8E5m2Format) b
  | mxE8m0 => exact E8M0.encode_decode b
  | nvfp4E2m1 => exact E2M1.encode_decode b
  | quireI32 => exact BitVec.ofInt_toInt
  | quireI64 => exact BitVec.ofInt_toInt

/-- Right inverse: `mlDecode f (mlEncode f v) = v` for every valid value of all 10 formats. -/
theorem mlDecode_mlEncode (f : MLFormat) (v : MLValue f) (hv : mlValueValid f v) :
    mlDecode f (mlEncode f v) = v := by
  cases f with
  | f16 => exact IEEEFloat.decode_encode (f := Format.binary16) hv
  | f32 => exact IEEEFloat.decode_encode (f := Format.binary32) hv
  | f64 => exact IEEEFloat.decode_encode (f := Format.binary64) hv
  | bf16 => exact IEEEFloat.decode_encode (f := Format.bfloat16) hv
  | fp8E4m3fn => exact E4M3FN.decode_encode v
  | fp8E5m2 => exact IEEEFloat.decode_encode (f := fp8E5m2Format) hv
  | mxE8m0 => exact E8M0.decode_encode v
  | nvfp4E2m1 => exact E2M1.decode_encode v
  | quireI32 => exact QuireI32.toInt_ofInt_eq hv.1 hv.2
  | quireI64 => exact QuireI64.toInt_ofInt_eq hv.1 hv.2

/-- Exact rational denotation (`Init.Data.Rat`) for all 10 formats (`none` on `±∞`/`NaN`). -/
def mlToRat? : (f : MLFormat) → MLBits f → Option Rat
  | .f16, b => (IEEEFloat.decode (f := Format.binary16) b).toRat?
  | .f32, b => (IEEEFloat.decode (f := Format.binary32) b).toRat?
  | .f64, b => (IEEEFloat.decode (f := Format.binary64) b).toRat?
  | .bf16, b => (IEEEFloat.decode (f := Format.bfloat16) b).toRat?
  | .fp8E4m3fn, b => E4M3FN.toRat? b
  | .fp8E5m2, b => (IEEEFloat.decode (f := fp8E5m2Format) b).toRat?
  | .mxE8m0, b => E8M0.toRat? b
  | .nvfp4E2m1, b => some (E2M1.toRat b)
  | .quireI32, b => some (b.toInt : Rat)
  | .quireI64, b => some ((b.toInt : Rat) / (QuireI64.quantumDenom : Rat))

end Spec
end IxFP
