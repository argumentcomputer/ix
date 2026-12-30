/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Format

/-!
# Encodings and decoded values

An encoding of format `f` is a `BitVec f.width`, laid out as IEEE 754-2019
§3.4: the sign bit (most significant), then `e` bits of biased exponent,
then `p - 1` bits of trailing significand ("fraction").

`Value f` is the decoded view.  It keeps every bit: finite values keep the
biased exponent and fraction, NaNs keep their sign and fraction (whose top
bit is the quiet bit, the rest is the payload).  `decode` and `encode` form a
bijection between encodings and valid values (`IEEEFloat.Spec.Bijection`).
-/

namespace IEEEFloat

/-- Bit patterns of format `f`. -/
abbrev Bits (f : Format) := BitVec f.width

namespace Bits

variable {f : Format}

/-- The sign bit. -/
def sign (b : Bits f) : Bool := b.toNat / 2 ^ (f.e + f.fracBits) % 2 == 1

/-- The biased exponent field. -/
def bexp (b : Bits f) : Nat := b.toNat / 2 ^ f.fracBits % 2 ^ f.e

/-- The trailing significand field. -/
def frac (b : Bits f) : Nat := b.toNat % 2 ^ f.fracBits

/-- Assemble an encoding from its fields.  Fields are not reduced; callers
pass in-range values (`be < 2^e`, `m < 2^(p-1)`). -/
def ofFields (s : Bool) (be m : Nat) : Bits f :=
  BitVec.ofNat f.width ((if s then 2 ^ (f.e + f.fracBits) else 0) + be * 2 ^ f.fracBits + m)

end Bits

/-- A decoded value.  `finite s be m` has biased exponent `be < 2^e - 1`
(zero and subnormals have `be = 0`) and fraction `m < 2^(p-1)`; `inf s` is
a signed infinity; `nan s m` is a NaN with fraction `0 < m < 2^(p-1)`. -/
inductive Value (f : Format) where
  | finite (s : Bool) (be : Nat) (m : Nat)
  | inf (s : Bool)
  | nan (s : Bool) (m : Nat)
deriving DecidableEq, Repr, Inhabited

/-- The six classes of IEEE 754 (with the sign kept separately). -/
inductive FpClass where
  | zero | subnormal | normal | infinite | qnan | snan
deriving DecidableEq, Repr, Inhabited

namespace Value

variable {f : Format}

/-- Field ranges of a value. -/
def Valid : Value f → Prop
  | finite _ be m => be < f.maxBExp ∧ m < 2 ^ f.fracBits
  | inf _ => True
  | nan _ m => 0 < m ∧ m < 2 ^ f.fracBits

instance : (v : Value f) → Decidable v.Valid
  | finite _ _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | inf _ => inferInstanceAs (Decidable True)
  | nan _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The sign bit of a value (also for NaNs and zeros). -/
def sign : Value f → Bool
  | finite s _ _ => s
  | inf s => s
  | nan s _ => s

/-- The fraction bit that distinguishes quiet from signalling NaNs. -/
def quietBit (f : Format) : Nat := 2 ^ (f.fracBits - 1)

def cls : Value f → FpClass
  | finite _ be m => if be = 0 then (if m = 0 then .zero else .subnormal) else .normal
  | inf _ => .infinite
  | nan _ m => if m / quietBit f % 2 = 1 then .qnan else .snan

def isNaN (v : Value f) : Bool := match v with | nan _ _ => true | _ => false
def isSNaN (v : Value f) : Bool := v.cls == .snan
def isQNaN (v : Value f) : Bool := v.cls == .qnan
def isInf (v : Value f) : Bool := match v with | inf _ => true | _ => false
def isFinite (v : Value f) : Bool := match v with | finite _ _ _ => true | _ => false
def isZero (v : Value f) : Bool := v.cls == .zero
def isSubnormal (v : Value f) : Bool := v.cls == .subnormal

/-- The integer significand of a finite value: the fraction, with the
hidden bit added for normal values. -/
def sig : Value f → Nat
  | finite _ be m => if be = 0 then m else 2 ^ f.fracBits + m
  | _ => 0

/-- The exponent of the least significant significand bit:
a finite value is `± sig * 2^qexp`. -/
def qexp : Value f → Int
  | finite _ be _ => ((max be 1 : Nat) : Int) - f.bias - f.fracBits
  | _ => 0

/-- `(-1)^s` as a rational. -/
def signRat (s : Bool) : Rat := if s then -1 else 1

/-- The rational value of a finite value; `none` for infinities and NaNs.
Both zeros map to `0`. -/
def toRat? (v : Value f) : Option Rat :=
  match v with
  | finite s _ _ => some (signRat s * v.sig * (2 : Rat) ^ v.qexp)
  | _ => none

/-- Positive and negative zero. -/
def zero (s : Bool) : Value f := finite s 0 0

/-- The largest finite value of the given sign. -/
def maxFinite (f : Format) (s : Bool) : Value f := finite s (f.maxBExp - 1) (2 ^ f.fracBits - 1)

end Value

namespace Core

open Float.Model.UnpackedFloat (Sign)

/-- The core sign of a sign bit. -/
def sgn (s : Bool) : Sign := if s then .negative else .positive

/-- The sign bit of a core sign. -/
def sgnBit : Sign → Bool
  | .negative => true
  | .positive => false

end Core

open Float.Model in
/-- An unpacked core value of `f.toCore`, read as the fields of a `Value f`.
`unpack` gives the canonical form: a finite value with significand below
`2^(p-1)` is subnormal (biased exponent 0), any other has the hidden bit set
and biased exponent `e + bias + (p - 1)`.  Core's payload-free NaN reads as
the quiet NaN of sign 0 and payload 0 (`decode` never asks: it reads NaNs
from the raw bits). -/
def Value.ofUnpacked (f : Format) : UnpackedFloat → Value f
  | .infinity s => .inf (Core.sgnBit s)
  | .zero s => .finite (Core.sgnBit s) 0 0
  | .notANumber => .nan false (Value.quietBit f)
  | .finite s m e _ =>
    if m < 2 ^ f.fracBits then .finite (Core.sgnBit s) 0 m
    else .finite (Core.sgnBit s) (e + f.bias + f.fracBits).toNat (m - 2 ^ f.fracBits)

/-- Decode an encoding, on Lean core's model.  A NaN keeps
its sign and its trailing significand field (quiet bit and payload), read
from the raw bits, since core's `UnpackedFloat` has a single payload-free NaN.
Every other encoding of a well-formed format is core's
`Float.Model.UnpackedFloat.unpack f.toCore`, read as fields
(`Value.ofUnpacked`).  A format that is not well-formed is outside the
domain of `toCore`, which requires `IsWF`, and is read field by field.  On every encoding the result is
the field reading `decodeFields` (`decode_eq_decodeFields`). -/
def decode {f : Format} (b : Bits f) : Value f :=
  if b.bexp = f.maxBExp ∧ b.frac ≠ 0 then .nan b.sign b.frac
  else if h : f.WF then
    haveI : f.IsWF := ⟨h⟩
    Value.ofUnpacked f (Float.Model.UnpackedFloat.unpack f.toCore b)
  else if b.bexp = f.maxBExp then .inf b.sign
  else .finite b.sign b.bexp b.frac

/-- The field assembly of a value: the sign, biased exponent and trailing
field, with an all-ones exponent for infinities and NaNs.  `encode` is this on
every value, and compiled code runs it (`encode_eq_encodeFields`). -/
def encodeFields {f : Format} : Value f → Bits f
  | .finite s be m => Bits.ofFields s be m
  | .inf s => Bits.ofFields s f.maxBExp 0
  | .nan s m => Bits.ofFields s f.maxBExp m

/-! ### The field layout -/

namespace Bijection

theorem two_pow_width (f : Format) :
    2 ^ f.width = 2 * (2 ^ f.e * 2 ^ f.fracBits) := by
  rw [Format.width, Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]

theorem two_pow_sign (f : Format) : 2 ^ (f.e + f.fracBits) = 2 ^ f.e * 2 ^ f.fracBits :=
  Nat.pow_add _ _ _

theorem maxBExp_lt (f : Format) : f.maxBExp < 2 ^ f.e := by
  have := Nat.two_pow_pos f.e
  unfold Format.maxBExp
  lia

end Bijection

theorem Bits.toNat_ofFields {f : Format} {s : Bool} {be m : Nat} (hbe : be < 2 ^ f.e)
    (hm : m < 2 ^ f.fracBits) :
    (Bits.ofFields s be m : Bits f).toNat =
      (if s then 2 ^ (f.e + f.fracBits) else 0) + be * 2 ^ f.fracBits + m := by
  unfold Bits.ofFields
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [Bijection.two_pow_width, Bijection.two_pow_sign]
  generalize 2 ^ f.e = E at hbe ⊢
  generalize 2 ^ f.fracBits = F at hm ⊢
  have h1 : be * F + m < E * F := by
    have : be * F + m < be * F + F := Nat.add_lt_add_left hm _
    have h2 : be * F + F = (be + 1) * F := by rw [Nat.succ_mul]
    have h3 : (be + 1) * F ≤ E * F := Nat.mul_le_mul_right _ hbe
    lia
  cases s
  · rw [ite_eq_right (by decide)]; lia
  · rw [ite_eq_left rfl]; lia

namespace Core

open Float.Model UnpackedFloat

variable {f : Format}

/-- The projection of a decoded value to Lean core's canonical model: every
NaN is core's payload-free `notANumber`, a zero keeps its sign, and a nonzero
finite value is `±sig · 2^qexp`.  `ofValue (decode b)` is core's `unpack` of
`b` (`Core.unpack_eq`). -/
def ofValue : Value f → UnpackedFloat
  | .nan _ _ => .notANumber
  | .inf s => .infinity (sgn s)
  | .finite s be m =>
    if h : (Value.finite s be m : Value f).sig = 0 then .zero (sgn s)
    else .finite (sgn s) (Value.finite s be m : Value f).sig (Value.finite s be m : Value f).qexp
      (Nat.pos_of_ne_zero h)

/-! ### `decode` is the field reading -/

private theorem frac_lt' (b : Bits f) : b.frac < 2 ^ f.fracBits := Nat.mod_lt _ (Nat.two_pow_pos _)

variable [hf : f.IsWF]

theorem toNat_unpackExponent (b : Bits f) :
    (unpackExponent (spec := f.toCore) b).toNat = b.bexp := by
  show (b.toNat >>> f.fracBits) % 2 ^ f.e = _
  rw [Nat.shiftRight_eq_div_pow]; rfl

theorem toNat_unpackMantissa (b : Bits f) :
    (unpackMantissa (spec := f.toCore) b).toNat = b.frac := by
  show (b.toNat >>> 0) % 2 ^ f.fracBits = _
  rw [Nat.shiftRight_zero]; rfl

theorem ofBitVec_unpackSign (b : Bits f) :
    Sign.ofBitVec (unpackSign (spec := f.toCore) b) = sgn b.sign := by
  have h : (unpackSign (spec := f.toCore) b).toNat = b.toNat / 2 ^ (f.e + f.fracBits) % 2 := by
    show (b.toNat >>> (f.fracBits + f.e)) % 2 ^ 1 = _
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.add_comm]
  unfold Sign.ofBitVec sgn Bits.sign
  have h2 := Nat.mod_lt (b.toNat / 2 ^ (f.e + f.fracBits)) (show 0 < 2 by decide)
  have e0 : (unpackSign (spec := f.toCore) b = 0#1) ↔ b.toNat / 2 ^ (f.e + f.fracBits) % 2 = 0 := by
    rw [← BitVec.toNat_inj, h]; simp
  by_cases hz : b.toNat / 2 ^ (f.e + f.fracBits) % 2 = 0
  · rw [ite_eq_left (e0.2 hz), hz]; rfl
  · rw [ite_eq_right (fun h' => hz (e0.1 h'))]
    have : b.toNat / 2 ^ (f.e + f.fracBits) % 2 = 1 := by lia
    rw [this]; rfl

theorem sgnBit_sgn (s : Bool) : sgnBit (sgn s) = s := by cases s <;> rfl

/-- Core's `unpack` of an encoding that is not a NaN, read as fields, is the
field reading. -/
theorem ofUnpacked_unpack (b : Bits f) (hn : ¬ (b.bexp = f.maxBExp ∧ b.frac ≠ 0)) :
    Value.ofUnpacked f (unpack f.toCore b) =
      if b.bexp = f.maxBExp then .inf b.sign else .finite b.sign b.bexp b.frac := by
  have hE := toNat_unpackExponent b
  have hM := toNat_unpackMantissa b
  have hS := ofBitVec_unpackSign b
  have hfl := frac_lt' b
  have eE : (unpackExponent (spec := f.toCore) b = -1#_) ↔ b.bexp = f.maxBExp := by
    rw [← BitVec.toNat_inj, hE, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]; rfl
  have eZ : (unpackExponent (spec := f.toCore) b = 0#_) ↔ b.bexp = 0 := by
    rw [← BitVec.toNat_inj, hE]; simp
  have eM : (unpackMantissa (spec := f.toCore) b = 0#_) ↔ b.frac = 0 := by
    rw [← BitVec.toNat_inj, hM]; simp
  unfold UnpackedFloat.unpack
  simp only [hS]
  by_cases h1 : b.bexp = f.maxBExp
  · have h2 : b.frac = 0 := Classical.byContradiction fun h => hn ⟨h1, h⟩
    rw [ite_eq_left (eE.2 h1), ite_eq_left h1, ite_eq_left (eM.2 h2)]
    simp only [Value.ofUnpacked, sgnBit_sgn]
  · rw [ite_eq_right (fun h => h1 (eE.1 h)), ite_eq_right h1]
    by_cases h3 : b.bexp = 0
    · rw [ite_eq_left (eZ.2 h3)]
      by_cases h4 : b.frac = 0
      · rw [dite_eq_left (eM.2 h4)]
        simp only [Value.ofUnpacked, sgnBit_sgn, h3, h4]
      · rw [dite_eq_right (fun h => h4 (eM.1 h))]
        simp only [Value.ofUnpacked, sgnBit_sgn, hM, h3, hfl, ite_true]
    · rw [ite_eq_right (fun h => h3 (eZ.1 h))]
      have hA : (1#1 ++ unpackMantissa (spec := f.toCore) b).toNat = 2 ^ f.fracBits + b.frac := by
        rw [BitVec.toNat_append_eq_mul_add, hM]; simp [Format.toCore_mantissaBitsWithoutImplicit]
      simp only [Value.ofUnpacked, sgnBit_sgn, hA]
      rw [ite_eq_right (by lia)]
      congr 1
      · simp only [Format.exponentBias, Format.toCore_exponentBits, Format.toCore_mantissaBitsWithoutImplicit]
        erw [hE]; unfold Format.bias; lia
      · lia

/-! ### Packing is the field assembly -/

theorem toNat_toBitVec_sgn (s : Bool) : (sgn s).toBitVec.toNat = if s then 1 else 0 := by
  cases s <;> rfl

theorem toNat_packComponents (s : Bool) {be m : Nat} (hbe : be < 2 ^ f.e) (hm : m < 2 ^ f.fracBits) :
    (packComponents f.toCore (sgn s) (BitVec.ofNat _ be) (BitVec.ofNat _ m)).toNat =
      (if s then 2 ^ (f.e + f.fracBits) else 0) + be * 2 ^ f.fracBits + m := by
  unfold packComponents
  rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_append_eq_mul_add, toNat_toBitVec_sgn,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Format.toCore_exponentBits, Format.toCore_mantissaBitsWithoutImplicit]
  rw [Nat.mod_eq_of_lt hbe, Nat.mod_eq_of_lt hm]
  cases s
  · simp
  · simp only [ite_true, Nat.one_mul, Nat.pow_add]; rw [Nat.add_mul]

theorem packComponents_eq (s : Bool) {be m : Nat} (hbe : be < 2 ^ f.e) (hm : m < 2 ^ f.fracBits) :
    (packComponents f.toCore (sgn s) (BitVec.ofNat _ be) (BitVec.ofNat _ m) : Bits f) =
      Bits.ofFields s be m :=
  BitVec.eq_of_toNat_eq ((toNat_packComponents s hbe hm).trans (Bits.toNat_ofFields hbe hm).symm)

theorem neg_one_eq_ofNat : (-1#f.toCore.exponentBits) = BitVec.ofNat _ f.maxBExp := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes, BitVec.toNat_ofNat, Format.toCore_exponentBits,
    Nat.mod_eq_of_lt (Bijection.maxBExp_lt f)]; rfl

/-- Core's `pack` of the unpacked view of a value, as an encoding. -/
def packValue (v : Value f) : Bits f := pack f.toCore (ofValue v)

/-- Core's `pack` of the unpacked view of a valid value that is not a NaN is
its field assembly. -/
private theorem pack_ofValue_fields {v : Value f} (hv : v.Valid) (hn : v.isNaN = false) :
    (pack f.toCore (ofValue v) : Bits f) = encodeFields v := by
  cases v with
  | nan _ _ => simp [Value.isNaN] at hn
  | inf s =>
    show (packedInfinity f.toCore (sgn s) : Bits f) = Bits.ofFields s f.maxBExp 0
    unfold packedInfinity
    rw [neg_one_eq_ofNat, show (0 : BitVec f.toCore.mantissaBitsWithoutImplicit) = BitVec.ofNat _ 0 from rfl]
    exact packComponents_eq s (Bijection.maxBExp_lt f) (Nat.two_pow_pos _)
  | finite s be m =>
    obtain ⟨hbe, hm⟩ := hv
    have hbe' : be < 2 ^ f.e := Nat.lt_trans hbe (Bijection.maxBExp_lt f)
    have hmaxB : f.maxBExp = 2 ^ f.e - 1 := rfl
    have hF := Nat.two_pow_pos f.fracBits
    show (pack f.toCore (ofValue (.finite s be m)) : Bits f) = Bits.ofFields s be m
    dsimp only [ofValue]
    split
    · rename_i h
      have h0 : be = 0 ∧ m = 0 := by
        by_cases hb : be = 0
        · simp only [Value.sig, hb, ite_true] at h; exact ⟨hb, h⟩
        · simp only [Value.sig, hb, ite_false] at h; lia
      obtain ⟨rfl, rfl⟩ := h0
      exact packComponents_eq s (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    · rename_i h
      rw [UnpackedFloat.pack.eq_4]
      have hbias : f.toCore.exponentBias = f.bias := rfl
      have hmB : f.toCore.mantissaBits = 1 + f.fracBits := rfl
      simp only [hbias, Format.toCore_exponentBits, Format.toCore_mantissaBitsWithoutImplicit, hmB]
      have hB : ((Value.finite s be m : Value f).qexp + f.bias + f.fracBits).toNat = max be 1 := by
        simp only [Value.qexp]
        rw [show ((max be 1 : Nat) : Int) - f.bias - f.fracBits + f.bias + f.fracBits =
          ((max be 1 : Nat) : Int) by lia]
        rfl
      rw [hB]
      have h4 : 4 ≤ 2 ^ f.e := by
        have := Nat.pow_le_pow_right (n := 2) (by lia) hf.wf.1; simpa using this
      rw [ite_eq_right (by lia)]
      by_cases h0 : be = 0
      · subst h0
        have hs : (Value.finite s 0 m : Value f).sig = m := by simp [Value.sig]
        have hl : m.log2 < f.fracBits := (Nat.log2_lt (by simp_all)).2 hm
        rw [ite_eq_right (by rw [hs]; lia)]
        rw [hs]; exact packComponents_eq s (Nat.two_pow_pos _) hm
      · have hs : (Value.finite s be m : Value f).sig = 2 ^ f.fracBits + m := by simp [Value.sig, h0]
        have hl : (2 ^ f.fracBits + m).log2 = f.fracBits :=
          (Nat.log2_eq_iff (by lia)).2 ⟨by lia, by rw [Nat.pow_succ]; lia⟩
        rw [hs, ite_eq_left (by rw [hl]; lia), show max be 1 = be by lia]
        have e1 : (BitVec.ofNat f.fracBits (2 ^ f.fracBits + m)) = BitVec.ofNat _ m := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_left]
        erw [e1]; exact packComponents_eq s hbe' hm

end Core

/-- The field reading of an encoding: the biased exponent selects infinities
and NaNs (all ones) and finite values, and the fields are kept.  `decode` is
this on every encoding (`decode_eq_decodeFields`), and compiled code runs it. -/
def decodeFields {f : Format} (b : Bits f) : Value f :=
  if b.bexp = f.maxBExp then
    (if b.frac = 0 then .inf b.sign else .nan b.sign b.frac)
  else .finite b.sign b.bexp b.frac

/-- `decode` is the field reading. -/
theorem decode_eq_decodeFields : @decode = @decodeFields := by
  funext f b
  unfold decode decodeFields
  by_cases hn : b.bexp = f.maxBExp ∧ b.frac ≠ 0
  · rw [ite_eq_left hn, ite_eq_left hn.1, ite_eq_right hn.2]
  · rw [ite_eq_right hn]
    have hn' : b.bexp = f.maxBExp → b.frac = 0 := fun h1 => Classical.byContradiction fun h => hn ⟨h1, h⟩
    split
    · rename_i h
      haveI : f.IsWF := ⟨h⟩
      rw [Core.ofUnpacked_unpack b hn]
      by_cases h1 : b.bexp = f.maxBExp
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (hn' h1)]
      · rw [ite_eq_right h1, ite_eq_right h1]
    · by_cases h1 : b.bexp = f.maxBExp
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (hn' h1)]
      · rw [ite_eq_right h1, ite_eq_right h1]

/-- Encode a value.  On a valid value that is not a NaN, in a well-formed
format, this is Lean core's `Float.Model.UnpackedFloat.pack f.toCore` of its
unpacked view (`Core.packValue`).  A NaN keeps its sign and payload, which
core's single NaN would drop.  An invalid value, and any value of a format
that is not well-formed (outside the domain of `toCore`, which requires
`IsWF`), is assembled from its fields.  On every value the result is the
field assembly `encodeFields` (`encode_eq_encodeFields`). -/
def encode {f : Format} (v : Value f) : Bits f :=
  if h : f.WF ∧ v.Valid ∧ v.isNaN = false then
    haveI : f.IsWF := ⟨h.1⟩
    Core.packValue v
  else encodeFields v

/-- `encode` is the field assembly. -/
theorem encode_eq_encodeFields : @encode = @encodeFields := by
  funext f v
  unfold encode
  by_cases h : f.WF ∧ v.Valid ∧ v.isNaN = false
  · rw [dite_eq_left h]
    haveI : f.IsWF := ⟨h.1⟩
    exact Core.pack_ofValue_fields h.2.1 h.2.2
  · rw [dite_eq_right h]

/-- For a well-formed format, core's `pack` of the unpacked view of a valid
value that is not a NaN is its encoding. -/
theorem Core.pack_ofValue {f : Format} [f.IsWF] {v : Value f} (hv : v.Valid)
    (hn : v.isNaN = false) :
    (Float.Model.UnpackedFloat.pack f.toCore (Core.ofValue v) : Bits f) = encode v := by
  rw [encode_eq_encodeFields]; exact Core.pack_ofValue_fields hv hn

/-! ### Core's `unpack` and `pack` on encodings -/

namespace Core

open Float.Model UnpackedFloat

variable {f : Format} [hf : f.IsWF]

private theorem finite_congr {s s' : Sign} {m m' : Nat} {e e' : Int} {h : 0 < m} {h' : 0 < m'}
    (hs : s = s') (hm : m = m') (he : e = e') : UnpackedFloat.finite s m e h = .finite s' m' e' h' := by
  subst hs hm he; rfl

/-- Core's `unpack` is `ofValue ∘ decode`. -/
theorem unpack_eq (b : Bits f) : UnpackedFloat.unpack f.toCore b = ofValue (decode b) := by
  have hE := toNat_unpackExponent b
  have hM := toNat_unpackMantissa b
  have hS := ofBitVec_unpackSign b
  have eE : (unpackExponent (spec := f.toCore) b = -1#_) ↔ b.bexp = f.maxBExp := by
    rw [← BitVec.toNat_inj, hE, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]; rfl
  have eZ : (unpackExponent (spec := f.toCore) b = 0#_) ↔ b.bexp = 0 := by
    rw [← BitVec.toNat_inj, hE]; simp
  have eM : (unpackMantissa (spec := f.toCore) b = 0#_) ↔ b.frac = 0 := by
    rw [← BitVec.toNat_inj, hM]; simp
  unfold UnpackedFloat.unpack; rw [decode_eq_decodeFields, decodeFields]
  simp only [hS]
  by_cases h1 : b.bexp = f.maxBExp
  · rw [ite_eq_left (eE.2 h1), ite_eq_left h1]
    by_cases h2 : b.frac = 0
    · rw [ite_eq_left (eM.2 h2), ite_eq_left h2]; rfl
    · rw [ite_eq_right (fun h => h2 (eM.1 h)), ite_eq_right h2]; rfl
  · rw [ite_eq_right (fun h => h1 (eE.1 h)), ite_eq_right h1]
    by_cases h3 : b.bexp = 0
    · rw [ite_eq_left (eZ.2 h3)]
      by_cases h4 : b.frac = 0
      · rw [dite_eq_left (eM.2 h4)]
        dsimp only [ofValue]; rw [dite_eq_left (by simp [Value.sig, h3, h4])]
      · rw [dite_eq_right (fun h => h4 (eM.1 h))]
        dsimp only [ofValue]
        rw [dite_eq_right (by simp [Value.sig, h3, h4])]
        apply finite_congr rfl
        · simp [hM, Value.sig, h3]
        · simp only [Value.qexp, Format.exponentBias, Format.toCore_exponentBits, Format.toCore_mantissaBitsWithoutImplicit, h3, Format.bias]
          erw [hE]; lia
    · rw [ite_eq_right (fun h => h3 (eZ.1 h))]
      dsimp only [ofValue]
      rw [dite_eq_right (by simp [Value.sig, h3])]
      apply finite_congr rfl
      · rw [BitVec.toNat_append_eq_mul_add, hM]; simp [Value.sig, h3, Format.toCore_mantissaBitsWithoutImplicit]
      · simp only [Value.qexp, Format.exponentBias, Format.toCore_exponentBits, Format.bias, Format.toCore_mantissaBitsWithoutImplicit]
        have : max b.bexp 1 = b.bexp := by lia
        rw [this]; erw [hE]; lia

theorem pack_zero_eq (s : Bool) :
    (pack f.toCore (.zero (sgn s)) : Bits f) = encode (Value.zero s : Value f) := by
  rw [Value.zero, encode_eq_encodeFields, encodeFields]
  exact packComponents_eq s (Nat.two_pow_pos _) (Nat.two_pow_pos _)

theorem pack_infinity_eq (s : Bool) :
    (pack f.toCore (.infinity (sgn s)) : Bits f) = encode (Value.inf s : Value f) := by
  show (packedInfinity f.toCore (sgn s) : Bits f) = _
  unfold packedInfinity
  rw [neg_one_eq_ofNat, show (0 : BitVec f.toCore.mantissaBitsWithoutImplicit) = BitVec.ofNat _ 0 from rfl]
  rw [encode_eq_encodeFields, encodeFields]
  exact packComponents_eq s (Bijection.maxBExp_lt f) (Nat.two_pow_pos _)

/-- Core's NaN is the quiet NaN of sign 0 and payload 0. -/
theorem pack_notANumber_eq :
    (pack f.toCore .notANumber : Bits f) = encode (Value.nan false (Value.quietBit f)) := by
  have hq : Value.quietBit f < 2 ^ f.fracBits := by
    have := hf.wf.2; unfold Value.quietBit Format.fracBits
    exact Nat.pow_lt_pow_right (by decide) (by lia)
  show (packedNaN f.toCore : Bits f) = _
  unfold packedNaN
  have e : (1#f.toCore.mantissaBitsWithoutImplicit <<< (f.toCore.mantissaBitsWithoutImplicit - 1)) =
      BitVec.ofNat _ (Value.quietBit f) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Format.toCore_mantissaBitsWithoutImplicit, Value.quietBit, Nat.shiftLeft_eq]
    have : 1 % 2 ^ f.fracBits = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow
      (by have := hf.wf.2; unfold Format.fracBits; lia))
    rw [this, Nat.one_mul]
  rw [neg_one_eq_ofNat, e, encode_eq_encodeFields, encodeFields]
  exact packComponents_eq false (Bijection.maxBExp_lt f) hq

end Core

/-! ## Predicates on encodings

After `decode_eq_decodeFields`, so that their compiled code runs the field
reading. -/

namespace Bits

variable {f : Format}

def cls (b : Bits f) : FpClass := (decode b).cls
def isNaN (b : Bits f) : Bool := (decode b).isNaN
def isSNaN (b : Bits f) : Bool := (decode b).isSNaN
def isQNaN (b : Bits f) : Bool := (decode b).isQNaN
def isInf (b : Bits f) : Bool := (decode b).isInf
def isZero (b : Bits f) : Bool := (decode b).isZero
def isSubnormal (b : Bits f) : Bool := (decode b).isSubnormal
def isFinite (b : Bits f) : Bool := (decode b).isFinite
def toRat? (b : Bits f) : Option Rat := (decode b).toRat?

/-- The quiet-bit mask. -/
def quietMask (f : Format) : Bits f := BitVec.ofNat f.width (Value.quietBit f)

/-- The sign-bit mask. -/
def signMask (f : Format) : Bits f := BitVec.ofNat f.width (2 ^ (f.e + f.fracBits))

/-- Set the quiet bit (used when an SNaN is propagated). -/
def quiet (b : Bits f) : Bits f := b ||| quietMask f

end Bits

namespace Core

variable {f : Format}

/-- Core's canonical NaN for every NaN encoding, every other encoding unchanged. -/
def canon (b : Bits f) : Bits f :=
  if b.isNaN then encode (Value.nan false (Value.quietBit f)) else b

end Core

end IEEEFloat
