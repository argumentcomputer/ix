/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Spec.IEEE.Spec.Value

/-!
# `decode` and `encode` are a bijection

Every bit pattern decodes to a valid value and re-encodes to itself, and
every valid value encodes to a bit pattern that decodes back to it.  No
well-formedness hypothesis on the format is needed.

We also characterise the bit-level classification predicates in terms of the
fields.
-/

namespace IEEEFloat

/-! ## Arithmetic on the field layout -/

namespace Bijection

/-- The layout arithmetic, with the powers abstracted: `F = 2^fracBits`,
`E = 2^e`, a number `S * (E * F) + be * F + m` with `be < E`, `m < F`. -/
theorem div_mod_layout (S be m E F : Nat) (hbe : be < E) (hm : m < F) :
    (S * (E * F) + be * F + m) % F = m ∧
    (S * (E * F) + be * F + m) / F % E = be ∧
    (S * (E * F) + be * F + m) / (E * F) = S := by
  have hF : 0 < F := Nat.lt_of_le_of_lt (Nat.zero_le _) hm
  have hE : 0 < E := Nat.lt_of_le_of_lt (Nat.zero_le _) hbe
  have h1 : S * (E * F) + be * F + m = m + F * (S * E + be) := by
    rw [Nat.mul_add, Nat.mul_comm F (S * E), Nat.mul_assoc, Nat.mul_comm F be]
    lia
  have hdivF : (S * (E * F) + be * F + m) / F = S * E + be := by
    rw [h1, Nat.add_mul_div_left _ _ hF, Nat.div_eq_of_lt hm, Nat.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
  · rw [hdivF, Nat.mul_comm S E, Nat.add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hbe]
  · have hd : (S * (E * F) + be * F + m) / (E * F) = (S * (E * F) + be * F + m) / F / E := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm F E]
    rw [hd, hdivF, Nat.add_comm, Nat.add_mul_div_right _ _ hE, Nat.div_eq_of_lt hbe,
      Nat.zero_add]

end Bijection

open Bijection

namespace Bits

variable {f : Format}

/-! ## Fields of an encoding -/

theorem bexp_lt (b : Bits f) : b.bexp < 2 ^ f.e :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem frac_lt (b : Bits f) : b.frac < 2 ^ f.fracBits :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- An encoding is the sum of its fields. -/
theorem toNat_eq_fields (b : Bits f) :
    b.toNat = (if b.sign then 2 ^ (f.e + f.fracBits) else 0) + b.bexp * 2 ^ f.fracBits
      + b.frac := by
  have hlt := b.isLt
  rw [two_pow_width] at hlt
  unfold sign bexp frac
  rw [two_pow_sign]
  generalize b.toNat = n at hlt ⊢
  generalize 2 ^ f.e = E at hlt ⊢
  generalize 2 ^ f.fracBits = F at hlt ⊢
  have hF : 0 < F := by
    cases F with
    | zero => rw [Nat.mul_zero, Nat.mul_zero] at hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ => exact Nat.succ_pos _
  have hE : 0 < E := by
    cases E with
    | zero => rw [Nat.zero_mul, Nat.mul_zero] at hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ => exact Nat.succ_pos _
  -- `n / F / E < 2`
  have hq : n / F / E < 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm F E]
    exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hE hF)).2 hlt
  have h1 := Nat.div_add_mod n F
  have h2 := Nat.div_add_mod (n / F) E
  have hS : n / (E * F) = n / F / E := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm F E]
  rw [hS]
  generalize n / F / E = q at hq h2
  generalize n / F = r at h1 h2
  generalize n % F = m at h1
  generalize r % E = be at h2
  subst h2
  subst h1
  have hq' : q = 0 ∨ q = 1 := by lia
  rcases hq' with rfl | rfl
  · simp only [Nat.zero_mod, Nat.mul_zero, Nat.zero_add]
    show F * be + m = _
    rw [Nat.mul_comm, ite_eq_right (by decide)]
    lia
  · simp only [Nat.one_mod, Nat.mul_one]
    rw [ite_eq_left (show (1 == 1) = true from rfl), Nat.mul_add, Nat.mul_comm F be, Nat.mul_comm F E]

/-- `ofFields` written uniformly with a numeric sign. -/
private theorem toNat_ofFields' {s : Bool} {be m : Nat} (hbe : be < 2 ^ f.e)
    (hm : m < 2 ^ f.fracBits) :
    (ofFields s be m : Bits f).toNat =
      (if s then 1 else 0) * (2 ^ f.e * 2 ^ f.fracBits) + be * 2 ^ f.fracBits + m := by
  rw [toNat_ofFields hbe hm, two_pow_sign]
  cases s
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), Nat.zero_mul]
  · rw [ite_eq_left rfl, ite_eq_left rfl, Nat.one_mul]

theorem frac_ofFields {s : Bool} {be m : Nat} (hbe : be < 2 ^ f.e) (hm : m < 2 ^ f.fracBits) :
    (ofFields s be m : Bits f).frac = m := by
  unfold frac
  rw [toNat_ofFields' hbe hm]
  exact (div_mod_layout _ _ _ _ _ hbe hm).1

theorem bexp_ofFields {s : Bool} {be m : Nat} (hbe : be < 2 ^ f.e) (hm : m < 2 ^ f.fracBits) :
    (ofFields s be m : Bits f).bexp = be := by
  unfold bexp
  rw [toNat_ofFields' hbe hm]
  exact (div_mod_layout _ _ _ _ _ hbe hm).2.1

theorem sign_ofFields {s : Bool} {be m : Nat} (hbe : be < 2 ^ f.e) (hm : m < 2 ^ f.fracBits) :
    (ofFields s be m : Bits f).sign = s := by
  unfold sign
  rw [toNat_ofFields' hbe hm, two_pow_sign, (div_mod_layout _ _ _ _ _ hbe hm).2.2]
  cases s <;> rfl

/-- Every encoding is assembled from its own fields. -/
theorem ofFields_fields (b : Bits f) : ofFields b.sign b.bexp b.frac = b := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ofFields b.bexp_lt b.frac_lt, ← toNat_eq_fields]

/-- Two encodings with the same fields are equal. -/
theorem ext_fields {a b : Bits f} (hs : a.sign = b.sign) (he : a.bexp = b.bexp)
    (hm : a.frac = b.frac) : a = b := by
  rw [← ofFields_fields a, ← ofFields_fields b, hs, he, hm]

end Bits

/-! ## The round trips -/

/-- Decoding then encoding is the identity on every bit pattern, including
every NaN payload. -/
theorem encode_decode {f : Format} (b : Bits f) : encode (decode b) = b := by
  simp only [decode_eq_decodeFields, decodeFields]
  by_cases he : b.bexp = f.maxBExp
  · rw [ite_eq_left he]
    by_cases hm : b.frac = 0
    · rw [ite_eq_left hm]
      rw [encode_eq_encodeFields, encodeFields]; show Bits.ofFields b.sign f.maxBExp 0 = b
      rw [← he, ← hm]; exact Bits.ofFields_fields b
    · rw [ite_eq_right hm]
      rw [encode_eq_encodeFields, encodeFields]; show Bits.ofFields b.sign f.maxBExp b.frac = b
      rw [← he]; exact Bits.ofFields_fields b
  · rw [ite_eq_right he, encode_eq_encodeFields, encodeFields]
    exact Bits.ofFields_fields b

/-- Every bit pattern decodes to a valid value. -/
theorem decode_valid {f : Format} (b : Bits f) : (decode b).Valid := by
  simp only [decode_eq_decodeFields, decodeFields]
  by_cases he : b.bexp = f.maxBExp
  · rw [ite_eq_left he]
    by_cases hm : b.frac = 0
    · rw [ite_eq_left hm]; exact True.intro
    · rw [ite_eq_right hm]
      exact ⟨Nat.pos_of_ne_zero hm, b.frac_lt⟩
  · rw [ite_eq_right he]
    refine ⟨?_, b.frac_lt⟩
    have h1 := b.bexp_lt
    have h2 := Nat.two_pow_pos f.e
    unfold Format.maxBExp at he ⊢
    lia

/-- Encoding then decoding is the identity on valid values. -/
theorem decode_encode {f : Format} {v : Value f} (h : v.Valid) : decode (encode v) = v := by
  cases v with
  | finite s be m =>
    obtain ⟨hbe, hm⟩ := h
    have hbe' : be < 2 ^ f.e := Nat.lt_trans hbe (maxBExp_lt f)
    rw [encode_eq_encodeFields, encodeFields]; show decode (Bits.ofFields s be m) = _
    simp only [decode_eq_decodeFields, decodeFields]
    rw [Bits.bexp_ofFields hbe' hm, Bits.frac_ofFields hbe' hm, Bits.sign_ofFields hbe' hm,
      ite_eq_right (Nat.ne_of_lt hbe)]
  | inf s =>
    have h0 : 0 < 2 ^ f.fracBits := Nat.two_pow_pos _
    rw [encode_eq_encodeFields, encodeFields]; show decode (Bits.ofFields s f.maxBExp 0) = _
    simp only [decode_eq_decodeFields, decodeFields]
    rw [Bits.bexp_ofFields (maxBExp_lt f) h0, Bits.frac_ofFields (maxBExp_lt f) h0,
      Bits.sign_ofFields (maxBExp_lt f) h0, ite_eq_left rfl, ite_eq_left rfl]
  | nan s m =>
    obtain ⟨hpos, hm⟩ := h
    rw [encode_eq_encodeFields, encodeFields]; show decode (Bits.ofFields s f.maxBExp m) = _
    simp only [decode_eq_decodeFields, decodeFields]
    rw [Bits.bexp_ofFields (maxBExp_lt f) hm, Bits.frac_ofFields (maxBExp_lt f) hm,
      Bits.sign_ofFields (maxBExp_lt f) hm, ite_eq_left rfl, ite_eq_right (Nat.ne_of_gt hpos)]

/-! ## Corollaries -/

theorem decode_injective {f : Format} {a b : Bits f} (h : decode a = decode b) : a = b := by
  rw [← encode_decode a, ← encode_decode b, h]

theorem encode_injective_on_valid {f : Format} {v w : Value f} (hv : v.Valid) (hw : w.Valid)
    (h : encode v = encode w) : v = w := by
  rw [← decode_encode hv, ← decode_encode hw, h]

theorem encode_surjective {f : Format} (b : Bits f) : ∃ v : Value f, v.Valid ∧ encode v = b :=
  ⟨decode b, decode_valid b, encode_decode b⟩

theorem decode_surjective_on_valid {f : Format} {v : Value f} (h : v.Valid) :
    ∃ b : Bits f, decode b = v :=
  ⟨encode v, decode_encode h⟩

/-- A bijection between two types, packaged with both round trips. -/
structure Bijection.Equiv (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- The valid values of a format. -/
abbrev ValidValue (f : Format) := { v : Value f // v.Valid }

/-- Decoding, into valid values. -/
def decodeValid {f : Format} (b : Bits f) : ValidValue f := ⟨decode b, decode_valid b⟩

/-- Encoding, from valid values. -/
def encodeValid {f : Format} (v : ValidValue f) : Bits f := encode v.1

theorem encodeValid_decodeValid {f : Format} (b : Bits f) : encodeValid (decodeValid b) = b :=
  encode_decode b

theorem decodeValid_encodeValid {f : Format} (v : ValidValue f) :
    decodeValid (encodeValid v) = v :=
  Subtype.ext (decode_encode v.2)

/-- Encodings and valid values are in bijection. -/
def bitsEquivValid (f : Format) : Bijection.Equiv (Bits f) (ValidValue f) where
  toFun := decodeValid
  invFun := encodeValid
  left_inv := encodeValid_decodeValid
  right_inv := decodeValid_encodeValid

/-! ## Classification of encodings -/

namespace Bits

variable {f : Format}

theorem isNaN_iff (b : Bits f) : b.isNaN = true ↔ b.bexp = f.maxBExp ∧ b.frac ≠ 0 := by
  unfold isNaN; simp only [decode_eq_decodeFields, decodeFields]
  by_cases he : b.bexp = f.maxBExp
  · rw [ite_eq_left he]
    by_cases hm : b.frac = 0
    · rw [ite_eq_left hm]
      exact ⟨fun h => (nomatch h), fun h => absurd hm h.2⟩
    · rw [ite_eq_right hm]
      exact ⟨fun _ => ⟨he, hm⟩, fun _ => rfl⟩
  · rw [ite_eq_right he]
    exact ⟨fun h => (nomatch h), fun h => absurd h.1 he⟩

theorem isInf_iff (b : Bits f) : b.isInf = true ↔ b.bexp = f.maxBExp ∧ b.frac = 0 := by
  unfold isInf; simp only [decode_eq_decodeFields, decodeFields]
  by_cases he : b.bexp = f.maxBExp
  · rw [ite_eq_left he]
    by_cases hm : b.frac = 0
    · rw [ite_eq_left hm]
      exact ⟨fun _ => ⟨he, hm⟩, fun _ => rfl⟩
    · rw [ite_eq_right hm]
      exact ⟨fun h => (nomatch h), fun h => absurd h.2 hm⟩
  · rw [ite_eq_right he]
    exact ⟨fun h => (nomatch h), fun h => absurd h.1 he⟩

theorem isFinite_iff (b : Bits f) : b.isFinite = true ↔ b.bexp ≠ f.maxBExp := by
  unfold isFinite; simp only [decode_eq_decodeFields, decodeFields]
  by_cases he : b.bexp = f.maxBExp
  · rw [ite_eq_left he]
    by_cases hm : b.frac = 0
    · rw [ite_eq_left hm]
      exact ⟨fun h => (nomatch h), fun h => absurd he h⟩
    · rw [ite_eq_right hm]
      exact ⟨fun h => (nomatch h), fun h => absurd he h⟩
  · rw [ite_eq_right he]
    exact ⟨fun _ => he, fun _ => rfl⟩

/-- The class of an encoding, by fields.  This holds for every format; for
`e = 0` the all-zero exponent is also the all-ones exponent, so the first
two cases take priority. -/
theorem cls_eq (b : Bits f) :
    b.cls =
      if b.bexp = f.maxBExp then
        (if b.frac = 0 then .infinite
         else if b.frac / Value.quietBit f % 2 = 1 then .qnan else .snan)
      else if b.bexp = 0 then (if b.frac = 0 then .zero else .subnormal)
      else .normal := by
  unfold cls; simp only [decode_eq_decodeFields, decodeFields]
  by_cases he : b.bexp = f.maxBExp
  · rw [ite_eq_left he, ite_eq_left he]
    by_cases hm : b.frac = 0
    · rw [ite_eq_left hm, ite_eq_left hm]; rfl
    · rw [ite_eq_right hm, ite_eq_right hm]; rfl
  · rw [ite_eq_right he, ite_eq_right he]; rfl

/-- A zero exponent is never the all-ones exponent once `e ≥ 1`. -/
theorem zero_ne_maxBExp (he : 0 < f.e) : (0 : Nat) ≠ f.maxBExp := by
  have : 2 ≤ 2 ^ f.e := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) he
    rwa [Nat.pow_one] at this
  unfold Format.maxBExp
  lia

theorem isZero_iff (b : Bits f) (he : 0 < f.e) :
    b.isZero = true ↔ b.bexp = 0 ∧ b.frac = 0 := by
  show (b.cls == .zero) = true ↔ _
  rw [beq_iff_eq, cls_eq]
  by_cases hx : b.bexp = f.maxBExp
  · have h0 : b.bexp ≠ 0 := fun h => zero_ne_maxBExp he (h ▸ hx)
    rw [ite_eq_left hx]
    refine ⟨fun h => ?_, fun h => absurd h.1 h0⟩
    split at h
    · exact nomatch h
    · split at h <;> exact nomatch h
  · rw [ite_eq_right hx]
    by_cases h0 : b.bexp = 0
    · rw [ite_eq_left h0]
      by_cases hm : b.frac = 0
      · rw [ite_eq_left hm]; exact ⟨fun _ => ⟨h0, hm⟩, fun _ => rfl⟩
      · rw [ite_eq_right hm]; exact ⟨fun h => (nomatch h), fun h => absurd h.2 hm⟩
    · rw [ite_eq_right h0]; exact ⟨fun h => (nomatch h), fun h => absurd h.1 h0⟩

theorem isSubnormal_iff (b : Bits f) (he : 0 < f.e) :
    b.isSubnormal = true ↔ b.bexp = 0 ∧ b.frac ≠ 0 := by
  show (b.cls == .subnormal) = true ↔ _
  rw [beq_iff_eq, cls_eq]
  by_cases hx : b.bexp = f.maxBExp
  · have h0 : b.bexp ≠ 0 := fun h => zero_ne_maxBExp he (h ▸ hx)
    rw [ite_eq_left hx]
    refine ⟨fun h => ?_, fun h => absurd h.1 h0⟩
    split at h
    · exact nomatch h
    · split at h <;> exact nomatch h
  · rw [ite_eq_right hx]
    by_cases h0 : b.bexp = 0
    · rw [ite_eq_left h0]
      by_cases hm : b.frac = 0
      · rw [ite_eq_left hm]; exact ⟨fun h => (nomatch h), fun h => absurd hm h.2⟩
      · rw [ite_eq_right hm]; exact ⟨fun _ => ⟨h0, hm⟩, fun _ => rfl⟩
    · rw [ite_eq_right h0]; exact ⟨fun h => (nomatch h), fun h => absurd h.1 h0⟩

theorem isNormal_iff (b : Bits f) :
    b.cls = .normal ↔ b.bexp ≠ 0 ∧ b.bexp ≠ f.maxBExp := by
  rw [cls_eq]
  by_cases hx : b.bexp = f.maxBExp
  · rw [ite_eq_left hx]
    refine ⟨fun h => ?_, fun h => absurd hx h.2⟩
    split at h
    · exact nomatch h
    · split at h <;> exact nomatch h
  · rw [ite_eq_right hx]
    by_cases h0 : b.bexp = 0
    · rw [ite_eq_left h0]
      refine ⟨fun h => ?_, fun h => absurd h0 h.1⟩
      split at h <;> exact nomatch h
    · rw [ite_eq_right h0]; exact ⟨fun _ => ⟨h0, hx⟩, fun _ => rfl⟩

theorem isQNaN_iff (b : Bits f) :
    b.isQNaN = true ↔
      b.bexp = f.maxBExp ∧ b.frac ≠ 0 ∧ b.frac / Value.quietBit f % 2 = 1 := by
  show (b.cls == .qnan) = true ↔ _
  rw [beq_iff_eq, cls_eq]
  by_cases hx : b.bexp = f.maxBExp
  · rw [ite_eq_left hx]
    by_cases hm : b.frac = 0
    · rw [ite_eq_left hm]; exact ⟨fun h => (nomatch h), fun h => absurd hm h.2.1⟩
    · rw [ite_eq_right hm]
      by_cases hq : b.frac / Value.quietBit f % 2 = 1
      · rw [ite_eq_left hq]; exact ⟨fun _ => ⟨hx, hm, hq⟩, fun _ => rfl⟩
      · rw [ite_eq_right hq]; exact ⟨fun h => (nomatch h), fun h => absurd h.2.2 hq⟩
  · rw [ite_eq_right hx]
    refine ⟨fun h => ?_, fun h => absurd h.1 hx⟩
    split at h
    · split at h <;> exact nomatch h
    · exact nomatch h

theorem isSNaN_iff (b : Bits f) :
    b.isSNaN = true ↔
      b.bexp = f.maxBExp ∧ b.frac ≠ 0 ∧ b.frac / Value.quietBit f % 2 = 0 := by
  show (b.cls == .snan) = true ↔ _
  rw [beq_iff_eq, cls_eq]
  by_cases hx : b.bexp = f.maxBExp
  · rw [ite_eq_left hx]
    by_cases hm : b.frac = 0
    · rw [ite_eq_left hm]; exact ⟨fun h => (nomatch h), fun h => absurd hm h.2.1⟩
    · rw [ite_eq_right hm]
      by_cases hq : b.frac / Value.quietBit f % 2 = 1
      · rw [ite_eq_left hq]
        exact ⟨fun h => (nomatch h), fun h => absurd (h.2.2 ▸ hq) (by decide)⟩
      · rw [ite_eq_right hq]
        exact ⟨fun _ => ⟨hx, hm, by lia⟩, fun _ => rfl⟩
  · rw [ite_eq_right hx]
    refine ⟨fun h => ?_, fun h => absurd h.1 hx⟩
    split at h
    · split at h <;> exact nomatch h
    · exact nomatch h

end Bits

end IEEEFloat
