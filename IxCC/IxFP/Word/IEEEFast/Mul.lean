/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.Basic
import IxFP.Word.IEEEFast.U128
import IxFP.Word.IEEEFast.Norm
import IxFP.Word.IEEEFast.RoundP
import IxFP.Word.IEEEFast.Unpack
import IxFP.Spec.IEEE.Ref.Generic

/-!
# Fast multiplication, under any policy

Both operands finite and nonzero: normalise the significands to
`[2^62, 2^63)` (`norm62`), take the exact 128-bit product, round it to odd
at `2^64` (a 62-bit value with a sticky bit, at least `p + 2` bits), and
round with `roundCoreWith` at the policy's rounding choices (`mulFinW`).
The compression theorem `roundBitsP_of_rto` says rounding the compressed
product gives the same result and flags as rounding the exact one.

`mulFinW_spec` proves the kernel equal to the reference rounding
`Ref.roundBitsP P` of the exact product for every policy `P`; `mulUP_eq`
proves the policy-generic operation `mulUP` (the kernel on finite nonzero
operands that input flushing leaves alone, the reference `Ref.mul P`
otherwise) equal to `Ref.mul P`.  The x86 kernel `X86Float.Fast.mulFin` is
the instance at the x86 choices.
-/

namespace IEEEFloat
namespace Fast

open Ref

/-- The product of finite nonzero operands, rounding with the choices `t`,
`et`, `fl` (`roundCoreWith`); `dn`: raise the denormal flag for a subnormal
operand. -/
@[inline] def mulFinW (C : Consts) (t : Tininess) (et : Bool) (fl : Option Flags) (dn : Bool)
    (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  let bea := bexpU C ua
  let fra := fracU C ua
  let beb := bexpU C ub
  let frb := fracU C ub
  let ma := sigU C bea fra
  let mb := sigU C beb frb
  let P := U128.mul64 (norm62 ma) (norm62 mb)
  let c := (U128.shrSticky P 64).lo
  let j : Int := qexpU C bea + qexpU C beb + (((log2U ma).toNat + (log2U mb).toNat : Nat) : Int) - 60
  let r := roundCoreWith C t et fl rm (signU C ua != signU C ub) c j
  (r.1, r.2 ||| { denormal := dn && (bea == 0 || beb == 0) })

/-- Multiplication under the policy `P` on encodings in `UInt64`: the kernel
for finite nonzero operands that input flushing leaves alone, the reference
`Ref.mul P` otherwise. -/
@[inline] def mulUP (P : Policy) (f : Format) (C : Consts) (rm : RoundingMode) (ua ub : UInt64) :
    UInt64 × Flags :=
  if fastGuard2 P f C ua ub then
    mulFinW C P.tininess P.exactTinyUnderflow (P.flushOutput f) P.denormalOperand rm ua ub
  else
    let r := Ref.mul P f rm (BitVec.ofNat _ ua.toNat) (BitVec.ofNat _ ub.toNat)
    (r.1.toNat.toUInt64, r.2)

/-! ## Correctness -/

section
variable {f : Format}

theorem fallback_eq (hf : Good f) (r : Bits f × Flags) :
    (BitVec.ofNat f.width r.1.toNat.toUInt64.toNat, r.2) = r := by
  rw [toU_toNat hf, ofNat_toNat_bits]

theorem ofNat_toU (hf : Good f) (a : Bits f) : (BitVec.ofNat f.width a.toNat.toUInt64.toNat : Bits f) = a := by
  rw [toU_toNat hf, ofNat_toNat_bits]

/-- The product, rounded to odd at `2^64`, is the compression `rtoAt` of the
exact product at the corresponding exponent. -/
private theorem mul_compress (mx my : Nat) (hx0 : 0 < mx) (hy0 : 0 < my) (hx : mx < 2 ^ 63) (hy : my < 2 ^ 63)
    (k : Int) :
    rto (mx * 2 ^ (62 - Nat.log2 mx) * (my * 2 ^ (62 - Nat.log2 my))) (2 ^ 64) =
      rtoAt (mx * my) 1 (k - (k + ((Nat.log2 mx + Nat.log2 my : Nat) : Int) - 60)) := by
  have hLx := (Nat.log2_lt (Nat.ne_of_gt hx0)).2 hx
  have hLy := (Nat.log2_lt (Nat.ne_of_gt hy0)).2 hy
  unfold rtoAt
  apply rto_ratio (Nat.two_pow_pos _) (by rw [scale_snd]; exact Nat.mul_pos Nat.one_pos (Nat.two_pow_pos _))
  rw [scale_fst, scale_snd]
  generalize hs : k - (k + ((Nat.log2 mx + Nat.log2 my : Nat) : Int) - 60) = s
  have e : 2 ^ (62 - Nat.log2 mx) * 2 ^ (62 - Nat.log2 my) * 2 ^ (-s).toNat = 2 ^ s.toNat * 2 ^ 64 := by
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; lia
  calc mx * 2 ^ (62 - Nat.log2 mx) * (my * 2 ^ (62 - Nat.log2 my)) * (1 * 2 ^ (-s).toNat)
      = mx * my * (2 ^ (62 - Nat.log2 mx) * 2 ^ (62 - Nat.log2 my) * 2 ^ (-s).toNat) := by grind
    _ = mx * my * 2 ^ s.toNat * 2 ^ 64 := by rw [e]; grind

theorem denormalFlag_two (a b : Bits f) :
    Spec.denormalFlag f [a, b] = { denormal := a.isSubnormal || b.isSubnormal } := by
  simp [Spec.denormalFlag]

/-- The fast product, for finite nonzero operands, as `Ref` computes it. -/
theorem mulFinW_spec (P : Policy) (dn : Bool) (hf : Good f) (rm : RoundingMode) (a b : Bits f)
    (hza : a.bexp ≠ 0 ∨ a.frac ≠ 0) (hzb : b.bexp ≠ 0 ∨ b.frac ≠ 0) :
    (BitVec.ofNat f.width (mulFinW (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) dn
        rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (mulFinW (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) dn
        rm a.toNat.toUInt64 b.toNat.toUInt64).2) =
    ((roundBitsP P f rm (a.sign != b.sign)
        ((Value.finite a.sign a.bexp a.frac : Value f).sig * (Value.finite b.sign b.bexp b.frac : Value f).sig) 1
        ((Value.finite a.sign a.bexp a.frac : Value f).qexp + (Value.finite b.sign b.bexp b.frac : Value f).qexp)).1,
     (roundBitsP P f rm (a.sign != b.sign)
        ((Value.finite a.sign a.bexp a.frac : Value f).sig * (Value.finite b.sign b.bexp b.frac : Value f).sig) 1
        ((Value.finite a.sign a.bexp a.frac : Value f).qexp + (Value.finite b.sign b.bexp b.frac : Value f).qexp)).2 |||
      { denormal := dn && ((a.bexp == 0 && a.frac != 0) || (b.bexp == 0 && b.frac != 0)) }) := by
  unfold mulFinW
  simp only
  have hmx := sigU_toNat hf a a.sign
  have hmy := sigU_toNat hf b b.sign
  have hmxl := sigU_lt hf a
  have hmyl := sigU_lt hf b
  have hqx := qexpU_eq hf a a.sign
  have hqy := qexpU_eq hf b b.sign
  have hp53 : 2 ^ f.p ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hf.p53
  rw [subn_eq hf a hza, subn_eq hf b hzb, signU_eq hf, signU_eq hf, ← hmx, ← hmy, ← hqx, ← hqy]
  generalize sigU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64)
    (fracU (Consts.of f) a.toNat.toUInt64) = ma at hmx hmxl ⊢
  generalize sigU (Consts.of f) (bexpU (Consts.of f) b.toNat.toUInt64)
    (fracU (Consts.of f) b.toNat.toUInt64) = mb at hmy hmyl ⊢
  have hx0 : 0 < ma.toNat := hmx ▸ sig_pos_of_nz _ _ _ hza
  have hy0 : 0 < mb.toNat := hmy ▸ sig_pos_of_nz _ _ _ hzb
  obtain ⟨nx, nx1, nx2, nx3⟩ := norm62_toNat ma hx0 (by lia)
  obtain ⟨ny, ny1, ny2, ny3⟩ := norm62_toNat mb hy0 (by lia)
  have hP := U128.mul64_toNat (norm62 ma) (norm62 mb)
  have hPlo : 2 ^ 124 ≤ (norm62 ma).toNat * (norm62 mb).toNat := by
    have := Nat.mul_le_mul nx1 ny1; exact Nat.le_trans (by decide) this
  have hPhi : (norm62 ma).toNat * (norm62 mb).toNat < 2 ^ 126 := by
    have := Nat.mul_lt_mul_of_lt_of_le nx2 (Nat.le_of_lt ny2) (by lia)
    exact Nat.lt_of_lt_of_le this (by decide)
  have hS := U128.shrSticky_toNat (U128.mul64 (norm62 ma) (norm62 mb)) 64
  rw [hP] at hS
  have hb := rto_bounds ((norm62 ma).toNat * (norm62 mb).toNat) (2 ^ 64)
  have ht1 : 2 ^ 60 ≤ (norm62 ma).toNat * (norm62 mb).toNat / 2 ^ 64 :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (Nat.le_trans (by decide) hPlo)
  have ht2 : (norm62 ma).toNat * (norm62 mb).toNat / 2 ^ 64 < 2 ^ 62 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (Nat.lt_of_lt_of_le hPhi (by decide))
  have hc := U128.lo_toNat_of_lt _ (show _ < 2 ^ 64 by rw [hS]; lia)
  rw [hS] at hc
  generalize (U128.shrSticky (U128.mul64 (norm62 ma) (norm62 mb)) 64).lo = c at hc ⊢
  have hcl : 2 ^ 60 ≤ c.toNat := by lia
  have hcu : c.toNat < 2 ^ 63 := by lia
  rw [nx, ny, mul_compress _ _ hx0 hy0 (by lia) (by lia)
    (qexpU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) +
      qexpU (Consts.of f) (bexpU (Consts.of f) b.toNat.toUInt64))] at hc
  have hcore := roundCoreWith_eqP P f hf rm (a.sign != b.sign)
    c (qexpU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) +
      qexpU (Consts.of f) (bexpU (Consts.of f) b.toNat.toUInt64) +
      (((log2U ma).toNat + (log2U mb).toNat : Nat) : Int) - 60) (by lia) hcu
  simp only [toNat_log2U] at hcore ⊢
  rw [← roundBitsP_of_rto P f rm _ (ma.toNat * mb.toNat) 1 c.toNat _ _ Nat.one_pos
    (by have := hf.p3; lia) hc (Or.inl (by
      have : 2 ^ (f.p + 1) ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) (by have := hf.p53; lia)
      lia))] at hcore
  rw [← hcore]

/-- **Multiplication under any policy with lawful NaN rules**: `mulUP` is
`Ref.mul P`. -/
theorem mulUP_eq (P : Policy) (hN : P.nan.Lawful) (hf : Good f) (rm : RoundingMode) (a b : Bits f) :
    (BitVec.ofNat f.width (mulUP P f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (mulUP P f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).2) = Ref.mul P f rm a b := by
  unfold mulUP
  by_cases hg : fastGuard2 P f (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 = true
  · rw [ite_eq_left hg]
    simp only [fastGuard2, Bool.and_eq_true] at hg
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hg
    obtain ⟨hda, -, hza⟩ := finNZ_spec hf a h1
    obtain ⟨hdb, -, hzb⟩ := finNZ_spec hf b h2
    have hn := hN.nan2_none a b (isNaN_of_finite hda) (isNaN_of_finite hdb)
    have hx0 := sig_pos_of_nz (f := f) a.sign _ _ hza
    have hy0 := sig_pos_of_nz (f := f) b.sign _ _ hzb
    rw [mulFinW_spec P P.denormalOperand hf rm a b hza hzb]
    unfold Ref.mul
    rw [unpack2_keep P _ a b (keep_of_unflushed P hf a h3) (keep_of_unflushed P hf b h4)]
    simp only [hn, hda, hdb, Nat.mul_ne_zero (Nat.ne_of_gt hx0) (Nat.ne_of_gt hy0), ite_false,
      denormalFlag_finite P hda hdb]
  · rw [ite_eq_right hg, ofNat_toU hf a, ofNat_toU hf b, fallback_eq hf]

end

end Fast
end IEEEFloat
