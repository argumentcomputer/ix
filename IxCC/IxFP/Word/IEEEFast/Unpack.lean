/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.Basic
import IxFP.Spec.IEEE.Policy

/-!
# Operands that the policy's unpacking leaves alone

The policy-generic fast operations (`addUP`, …) take their fast path only
for finite nonzero operands that input flushing does not change: any such
operand when the policy does not flush inputs of the format, a normal one
when it does (`unflushedU`).  Then the policy's unpacking is the identity
and raises nothing (`unpack1_keep`, `unpack2_keep`, `unpack3_keep`), and
lawful NaN rules select nothing.
-/

namespace IEEEFloat
namespace Fast

/-- Input flushing leaves a finite operand with biased exponent `be` alone:
the policy does not flush the format, or the operand is normal. -/
@[inline] def unflushedU (P : Policy) (f : Format) (be : UInt64) : Bool :=
  (P.flushInput f).isNone || be != 0

/-- The fast-path guard of a two-operand operation: both operands finite,
nonzero and left alone by input flushing. -/
@[inline] def fastGuard2 (P : Policy) (f : Format) (C : Consts) (ua ub : UInt64) : Bool :=
  let bea := bexpU C ua
  let beb := bexpU C ub
  finNZ C bea (fracU C ua) && finNZ C beb (fracU C ub) && (unflushedU P f bea && unflushedU P f beb)

/-- The fast-path guard of a one-operand operation. -/
@[inline] def fastGuard1 (P : Policy) (f : Format) (C : Consts) (ua : UInt64) : Bool :=
  let bea := bexpU C ua
  finNZ C bea (fracU C ua) && unflushedU P f bea

/-- The fast-path guard of a three-operand operation. -/
@[inline] def fastGuard3 (P : Policy) (f : Format) (C : Consts) (ux uy uz : UInt64) : Bool :=
  let bx := bexpU C ux
  let by_ := bexpU C uy
  let bz := bexpU C uz
  finNZ C bx (fracU C ux) && finNZ C by_ (fracU C uy) && finNZ C bz (fracU C uz) &&
    (unflushedU P f bx && unflushedU P f by_ && unflushedU P f bz)

section
variable {f : Format}

/-- A finite nonzero operand that `unflushedU` accepts is not flushed. -/
theorem keep_of_unflushed (P : Policy) (hf : Good f) (a : Bits f)
    (h : unflushedU P f (bexpU (Consts.of f) a.toNat.toUInt64) = true) :
    P.flushInput f = none ∨ a.isSubnormal = false := by
  unfold unflushedU at h
  rcases hfl : P.flushInput f with _ | fl
  · exact Or.inl rfl
  · right
    rw [hfl] at h
    simp only [Option.isNone_some, Bool.false_or, bne_iff_ne, ne_eq] at h
    have hb : a.bexp ≠ 0 := by
      intro h0; apply h; apply UInt64.toNat_inj.1; rw [bexpU_toNat hf]; simpa using h0
    simp only [Bits.isSubnormal, Value.isSubnormal]
    simp only [decode_eq_decodeFields, decodeFields]; split
    · split <;> simp only [Value.cls] <;> (try split) <;> rfl
    · simp only [Value.cls]; split <;> simp_all

theorem flushIn_keep {fl : Flags} {a : Bits f} (h : a.isSubnormal = false) :
    flushIn fl a = (a, {}) := by
  simp [flushIn, h]

theorem unpack1_keep (P : Policy) {α : Type} (k : Bits f → α × Flags) (a : Bits f)
    (h : P.flushInput f = none ∨ a.isSubnormal = false) : P.unpack1 a k = k a := by
  unfold Policy.unpack1
  rcases hfl : P.flushInput f with _ | fl
  · rfl
  · have ha := h.resolve_left (by simp [hfl])
    simp only [flushIn_keep ha, Flags.or_empty]

theorem unpack2_keep (P : Policy) {α : Type} (k : Bits f → Bits f → α × Flags) (a b : Bits f)
    (ha : P.flushInput f = none ∨ a.isSubnormal = false)
    (hb : P.flushInput f = none ∨ b.isSubnormal = false) : P.unpack2 a b k = k a b := by
  unfold Policy.unpack2
  rcases hfl : P.flushInput f with _ | fl
  · rfl
  · have ha := ha.resolve_left (by simp [hfl])
    have hb := hb.resolve_left (by simp [hfl])
    simp only [flushIn_keep ha, flushIn_keep hb, Flags.or_empty]

theorem unpack3_keep (P : Policy) {α : Type} (k : Bits f → Bits f → Bits f → α × Flags)
    (x y z : Bits f) (hx : P.flushInput f = none ∨ x.isSubnormal = false)
    (hy : P.flushInput f = none ∨ y.isSubnormal = false)
    (hz : P.flushInput f = none ∨ z.isSubnormal = false) : P.unpack3 x y z k = k x y z := by
  unfold Policy.unpack3
  rcases hfl : P.flushInput f with _ | fl
  · rfl
  · have hx := hx.resolve_left (by simp [hfl])
    have hy := hy.resolve_left (by simp [hfl])
    have hz := hz.resolve_left (by simp [hfl])
    simp only [flushIn_keep hx, flushIn_keep hy, flushIn_keep hz, Flags.or_empty]

/-- The policy's denormal flag of finite operands, from the fields. -/
theorem denormalFlag_finite (P : Policy) {a b : Bits f} {sa sb : Bool}
    (hda : decode a = .finite sa a.bexp a.frac) (hdb : decode b = .finite sb b.bexp b.frac) :
    P.denormalFlag f [a, b] =
      { denormal := P.denormalOperand && ((a.bexp == 0 && a.frac != 0) || (b.bexp == 0 && b.frac != 0)) } := by
  unfold Policy.denormalFlag
  cases P.denormalOperand
  · rfl
  · simp [Spec.denormalFlag, isSubnormal_of_finite hda, isSubnormal_of_finite hdb]

end

end Fast
end IEEEFloat
