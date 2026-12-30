/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

/-!
# Binary floating-point formats

A format is given by its exponent width `e` and its precision `p`, where `p`
*includes* the hidden bit (IEEE 754-2019 §3.3).  An encoding has
`1 + e + (p - 1)` bits: the sign, the biased exponent and the trailing
significand field.
-/

namespace IEEEFloat

/-- A binary interchange-style format: `e` exponent bits and precision `p`
(including the hidden bit). -/
structure Format where
  /-- Exponent field width. -/
  e : Nat
  /-- Precision, including the hidden bit. -/
  p : Nat
deriving DecidableEq, Repr, Inhabited

namespace Format

/-- Well-formedness: `e ≥ 2` and `p ≥ 3`.  Three precision bits leave two
fraction bits, enough for a quiet bit and a nonzero signalling payload. -/
def WF (f : Format) : Prop := 2 ≤ f.e ∧ 3 ≤ f.p

instance (f : Format) : Decidable f.WF := inferInstanceAs (Decidable (_ ∧ _))

/-- Width of the trailing significand field. -/
def fracBits (f : Format) : Nat := f.p - 1

/-- Total width of an encoding. -/
def width (f : Format) : Nat := 1 + f.e + f.fracBits

/-- The exponent bias, `2^(e-1) - 1`. -/
def bias (f : Format) : Nat := 2 ^ (f.e - 1) - 1

/-- The all-ones biased exponent, used by infinities and NaNs. -/
def maxBExp (f : Format) : Nat := 2 ^ f.e - 1

/-- Largest unbiased exponent of a finite value. -/
def emax (f : Format) : Int := f.bias

/-- Smallest unbiased exponent of a normal value. -/
def emin (f : Format) : Int := 1 - (f.bias : Int)

/-- binary16 (IEEE half precision). -/
def binary16 : Format := ⟨5, 11⟩
/-- bfloat16. -/
def bfloat16 : Format := ⟨8, 8⟩
/-- binary32 (`float`). -/
def binary32 : Format := ⟨8, 24⟩
/-- binary64 (`double`). -/
def binary64 : Format := ⟨11, 53⟩
/-- binary128.  Specified, but never tested against hardware. -/
def binary128 : Format := ⟨15, 113⟩
/-- The values of the x87 double extended-precision format: 15 exponent bits
and 64 bits of precision.  Its canonical 80-bit encodings are those of this
format with the integer bit made explicit (`IEEEFloat.XBits`); `width` is 79. -/
def x87 : Format := ⟨15, 64⟩

/-- The smallest well-formed format: 64 encodings, every class present. -/
def tiny33 : Format := ⟨3, 3⟩

theorem binary32_width : binary32.width = 32 := rfl
theorem binary64_width : binary64.width = 64 := rfl
theorem binary16_width : binary16.width = 16 := rfl
theorem bfloat16_width : bfloat16.width = 16 := rfl

theorem binary32_wf : binary32.WF := by decide
theorem binary64_wf : binary64.WF := by decide
theorem binary16_wf : binary16.WF := by decide
theorem bfloat16_wf : bfloat16.WF := by decide
theorem binary128_wf : binary128.WF := by decide
theorem x87_wf : x87.WF := by decide
theorem x87_width : x87.width = 79 := rfl
theorem tiny33_wf : tiny33.WF := by decide

/-- Well-formedness as a class, so that a lemma assuming it is found by
instance resolution, by direct application and as a `simp` rule alike.
Every named format is an instance; for a variable format with `hf : f.WF`,
use `haveI : f.IsWF := ⟨hf⟩`. -/
class IsWF (f : Format) : Prop where
  wf : f.WF

instance : IsWF binary16 := ⟨binary16_wf⟩
instance : IsWF bfloat16 := ⟨bfloat16_wf⟩
instance : IsWF binary32 := ⟨binary32_wf⟩
instance : IsWF binary64 := ⟨binary64_wf⟩
instance : IsWF binary128 := ⟨binary128_wf⟩
instance : IsWF x87 := ⟨x87_wf⟩
instance : IsWF tiny33 := ⟨tiny33_wf⟩

/-! ## Lean core's model formats

Lean core's `Float.Model.Format` (`Init/Data/Float/Model/Format`) has
`mantissaBitsWithoutImplicit` trailing significand bits (at least 1) and
`exponentBits` exponent bits (at least 2).  `toCore` sends a well-formed
format to the core format with the same fields, so `f.toCore.numBits` is
`f.width` by definition and `Bits f` is core's bit vector type
(`numBits_toCore`).  It is injective, and its image is the core formats with
at least two stored mantissa bits (`exists_toCore_iff`); `ofCore` is its
inverse there.  `toCore` is defined only for well-formed formats (`IsWF`).
Core can represent some formats that are not well-formed (`ofCore` sends 2
exponent bits and 1 stored mantissa bit to `⟨2, 2⟩`), but they are outside
the domain of `toCore`, and the library keeps them: nothing here narrows
`Format`. -/

/-- Lean core's model format of a well-formed format: `p - 1` trailing
significand bits and `e` exponent bits. -/
def toCore (f : Format) [h : f.IsWF] : Float.Model.Format where
  mantissaBitsWithoutImplicit := f.fracBits
  hm := by have := h.wf; unfold Format.WF at this; unfold Format.fracBits; lia
  exponentBits := f.e
  he := h.wf.1

/-- The format of a core model format: `exponentBits` exponent bits and
precision `mantissaBitsWithoutImplicit + 1`. -/
def ofCore (g : Float.Model.Format) : Format := ⟨g.exponentBits, g.mantissaBitsWithoutImplicit + 1⟩

theorem numBits_toCore (f : Format) [f.IsWF] : f.toCore.numBits = f.width := rfl
theorem toCore_mantissaBitsWithoutImplicit (f : Format) [f.IsWF] :
    f.toCore.mantissaBitsWithoutImplicit = f.fracBits := rfl
theorem toCore_exponentBits (f : Format) [f.IsWF] : f.toCore.exponentBits = f.e := rfl

theorem width_ofCore (g : Float.Model.Format) : (ofCore g).width = g.numBits := by
  unfold ofCore width fracBits Float.Model.Format.numBits; simp only [Nat.add_sub_cancel]

private theorem wf_ofCore_iff (g : Float.Model.Format) :
    (ofCore g).WF ↔ 2 ≤ g.mantissaBitsWithoutImplicit := by
  have := g.he; unfold ofCore WF; simp only; lia

theorem ofCore_toCore (f : Format) [f.IsWF] : ofCore f.toCore = f := by
  have := (IsWF.wf (f := f)).2
  cases f with | mk e p => unfold ofCore toCore fracBits; simp only at this ⊢; congr 1; lia

theorem toCore_ofCore (g : Float.Model.Format) [(ofCore g).IsWF] : (ofCore g).toCore = g := by
  cases g with
  | mk m hm e he => unfold toCore ofCore fracBits; simp only [Nat.add_sub_cancel]

/-- `toCore` is injective. -/
theorem toCore_injective {f g : Format} [f.IsWF] [g.IsWF] (h : f.toCore = g.toCore) : f = g := by
  rw [← ofCore_toCore f, ← ofCore_toCore g, h]

/-- The image of `toCore`: the core formats with at least two stored mantissa bits. -/
theorem exists_toCore_iff (g : Float.Model.Format) :
    (∃ (f : Format) (_ : f.IsWF), f.toCore = g) ↔ 2 ≤ g.mantissaBitsWithoutImplicit := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    have := hf.wf.2; show 2 ≤ f.p - 1; lia
  · intro h
    have : (ofCore g).IsWF := ⟨(wf_ofCore_iff g).2 h⟩
    exact ⟨ofCore g, this, toCore_ofCore g⟩

theorem binary64_toCore : binary64.toCore = Float.Model.Format.binary64 := rfl
theorem binary32_toCore : binary32.toCore = Float.Model.Format.binary32 := rfl

end Format

end IEEEFloat
