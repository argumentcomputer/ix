/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.Basic
import IxFP.Word.IEEEFast.RoundP
import IxFP.Word.IEEEFast.Unpack
import IxFP.Spec.IEEE.Ref.Generic

/-!
# Fast division, under any policy

Both operands finite and nonzero: the significands are normalised to
`X, Y ∈ [2^52, 2^53)` and the quotient `⌊X · 2^60 / Y⌋` is computed by
long division in six chunks of ten bits (`divLoop`).  Each step shifts the
remainder `r < Y < 2^53` left by ten bits, which stays below `2^63`, so
`UInt64` division is exact.  The invariant is `q · Y + r = X · 2^(10 i)`
with `r < Y`, so at the end `q = ⌊X · 2^60 / Y⌋` and `r = X · 2^60 mod Y`.

**Sticky bit.**  The value handed to the rounding core is `q` with its last
bit set when `r ≠ 0` (and `q` even): exactly the round-to-odd `rto` of the
exact quotient `X · 2^60 / Y`.  Since `q ≥ 2^59` has far more than `p + 2`
bits, the compression theorem `roundBitsP_of_rto` says rounding it gives
the same result and flags as rounding the exact quotient, in every mode and
under every policy's tininess, exact-tiny underflow and flushing choices;
the remainder being nonzero is exactly the information "strictly between
two multiples of the last kept bit" that every rounding mode needs.  The
kernel rounds with `roundCoreWith` at the policy's choices (`divFinW`).

`divFinW_spec` proves the kernel equal to the reference rounding
`Ref.roundBitsP P` of the exact quotient for every policy `P`; `divUP_eq`
proves the policy-generic operation `divUP` (the kernel on finite nonzero
operands that input flushing leaves alone, the reference `Ref.div P`
otherwise) equal to `Ref.div P`.  The x86 kernel `X86Float.Fast.divFin` is
the instance at the x86 choices.
-/

namespace IEEEFloat
namespace Fast

open Ref

/-- Long division in ten-bit chunks. -/
def divLoop (Y : UInt64) : Nat → UInt64 → UInt64 → UInt64 × UInt64
  | 0, q, r => (q, r)
  | n + 1, q, r =>
    let r' := r <<< 10
    divLoop Y n ((q <<< 10) + r' / Y) (r' % Y)

/-- The quotient significand with its sticky bit, for significands
`0 < sa, sb < 2^53`: round-to-odd of `X · 2^60 / Y` with `X, Y` the
significands normalised to `[2^52, 2^53)`. -/
@[inline] def divSig (sa sb : UInt64) : UInt64 :=
  let X := sa <<< (52 - log2U sa)
  let Y := sb <<< (52 - log2U sb)
  let qr := divLoop Y 6 (X / Y) (X % Y)
  if qr.2 != 0 && qr.1 % 2 == 0 then qr.1 + 1 else qr.1

/-- The quotient of finite nonzero operands, rounding with the choices `t`,
`et`, `fl` (`roundCoreWith`); `dn`: raise the denormal flag for a subnormal
operand. -/
@[inline] def divFinW (C : Consts) (t : Tininess) (et : Bool) (fl : Option Flags) (dn : Bool)
    (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  let bea := bexpU C ua
  let fra := fracU C ua
  let beb := bexpU C ub
  let frb := fracU C ub
  let sa := sigU C bea fra
  let sb := sigU C beb frb
  let c := divSig sa sb
  let j : Int := (qexpU C bea - ((52 - (log2U sa).toNat : Nat) : Int)) -
    (qexpU C beb - ((52 - (log2U sb).toNat : Nat) : Int)) - 60
  let res := roundCoreWith C t et fl rm (signU C ua != signU C ub) c j
  (res.1, res.2 ||| { denormal := dn && ((bea == 0) || (beb == 0)) })

/-- Division under the policy `P` on encodings in `UInt64`: the kernel for
finite nonzero operands that input flushing leaves alone, the reference
`Ref.div P` otherwise. -/
@[inline] def divUP (P : Policy) (f : Format) (C : Consts) (rm : RoundingMode) (ua ub : UInt64) :
    UInt64 × Flags :=
  if fastGuard2 P f C ua ub then
    divFinW C P.tininess P.exactTinyUnderflow (P.flushOutput f) P.denormalOperand rm ua ub
  else
    let r := Ref.div P f rm (BitVec.ofNat _ ua.toNat) (BitVec.ofNat _ ub.toNat)
    (r.1.toNat.toUInt64, r.2)

/-! ## The long division -/

private theorem div_step (N Y : Nat) (hY : 0 < Y) :
    N / Y * 2 ^ 10 + N % Y * 2 ^ 10 / Y = N * 2 ^ 10 / Y ∧
      N % Y * 2 ^ 10 % Y = N * 2 ^ 10 % Y := by
  have e : N * 2 ^ 10 = N % Y * 2 ^ 10 + Y * (N / Y * 2 ^ 10) := by
    have := Nat.div_add_mod N Y
    calc N * 2 ^ 10 = (Y * (N / Y) + N % Y) * 2 ^ 10 := by rw [this]
      _ = _ := by grind
  rw [e, Nat.add_mul_div_left _ _ hY, Nat.add_mul_mod_self_left]
  exact ⟨Nat.add_comm _ _, rfl⟩

theorem shl10 (q : UInt64) (h : q.toNat * 2 ^ 10 < 2 ^ 64) : (q <<< 10).toNat = q.toNat * 2 ^ 10 := by
  rw [UInt64.toNat_shiftLeft, show (10 : UInt64).toNat = 10 from rfl, Nat.shiftLeft_eq,
    show 10 % 64 = 10 from rfl, Nat.mod_eq_of_lt h]

private theorem divLoop_spec (Y : UInt64) (hY : 0 < Y.toNat) (hY53 : Y.toNat < 2 ^ 53) :
    ∀ (n N : Nat) (q r : UInt64), q.toNat = N / Y.toNat → r.toNat = N % Y.toNat →
      N * 2 ^ (10 * n) / Y.toNat < 2 ^ 61 →
      (divLoop Y n q r).1.toNat = N * 2 ^ (10 * n) / Y.toNat ∧
        (divLoop Y n q r).2.toNat = N * 2 ^ (10 * n) % Y.toNat := by
  intro n
  induction n with
  | zero => intro N q r hq hr _; simp [divLoop, hq, hr]
  | succ n ih =>
    intro N q r hq hr hb
    have hr' := Nat.mod_lt N hY
    have hmono : N * 2 ^ 10 / Y.toNat ≤ N * 2 ^ (10 * (n + 1)) / Y.toNat := by
      apply Nat.div_le_div_right
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_right (by decide) (by lia)
    have ⟨s1, s2⟩ := div_step N Y.toNat hY
    have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
    have hrs : (r <<< 10).toNat = N % Y.toNat * 2 ^ 10 :=
      shl10 r (by rw [hr]; have : N % Y.toNat * 2 ^ 10 < 2 ^ 53 * 2 ^ 10 :=
        Nat.mul_lt_mul_of_pos_right (by lia) (by decide)
                  have : (2 : Nat) ^ 53 * 2 ^ 10 = 2 ^ 63 := by decide
                  lia) |>.trans (by rw [hr])
    have hqs : (q <<< 10).toNat = N / Y.toNat * 2 ^ 10 :=
      shl10 q (by
        rw [hq]
        have e0 := Nat.zero_le (N % Y.toNat * 2 ^ 10 / Y.toNat)
        have : N / Y.toNat * 2 ^ 10 ≤ N * 2 ^ 10 / Y.toNat := by lia
        have : (2 : Nat) ^ 61 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
        lia) |>.trans (by rw [hq])
    have hd : ((r <<< 10) / Y).toNat = N % Y.toNat * 2 ^ 10 / Y.toNat := by
      rw [UInt64.toNat_div, hrs]
    have hbd : (q <<< 10).toNat + ((r <<< 10) / Y).toNat < 2 ^ 64 := by
      rw [hqs, hd, s1]
      have : (2 : Nat) ^ 61 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
      lia
    have hq' : ((q <<< 10) + (r <<< 10) / Y).toNat = N * 2 ^ 10 / Y.toNat := by
      rw [add_toNat_of_lt _ _ hbd, hqs, hd, s1]
    have hr'' : ((r <<< 10) % Y).toNat = N * 2 ^ 10 % Y.toNat := by
      rw [UInt64.toNat_mod, hrs, s2]
    have e : N * 2 ^ 10 * 2 ^ (10 * n) = N * 2 ^ (10 * (n + 1)) := by
      rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; lia
    have := ih (N * 2 ^ 10) _ _ hq' hr'' (by rw [e]; exact hb)
    simp only [divLoop]
    rw [e] at this; exact this

private theorem shl_norm (s : UInt64) (hs : 0 < s.toNat) (hs53 : s.toNat < 2 ^ 53) :
    (s <<< (52 - log2U s)).toNat = s.toNat * 2 ^ (52 - Nat.log2 s.toNat) ∧
      2 ^ 52 ≤ s.toNat * 2 ^ (52 - Nat.log2 s.toNat) ∧
      s.toNat * 2 ^ (52 - Nat.log2 s.toNat) < 2 ^ 53 := by
  have hL1 := Nat.log2_self_le (Nat.ne_of_gt hs)
  have hL2 := @Nat.lt_log2_self s.toNat
  have hL : Nat.log2 s.toNat < 53 := (Nat.log2_lt (Nat.ne_of_gt hs)).2 hs53
  have hl : (log2U s).toNat = Nat.log2 s.toNat := toNat_log2U s
  generalize Nat.log2 s.toNat = L at hL1 hL2 hL hl
  have hsub : ((52 : UInt64) - log2U s).toNat = 52 - L := by
    rw [sub_toNat_of_le _ _ (by simp; lia), hl]; rfl
  have b1 : 2 ^ 52 ≤ s.toNat * 2 ^ (52 - L) := by
    calc 2 ^ 52 = 2 ^ L * 2 ^ (52 - L) := by rw [← Nat.pow_add]; congr 1; lia
      _ ≤ _ := Nat.mul_le_mul_right _ hL1
  have b2 : s.toNat * 2 ^ (52 - L) < 2 ^ 53 := by
    calc s.toNat * 2 ^ (52 - L) < 2 ^ (L + 1) * 2 ^ (52 - L) :=
          Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos _)
      _ = 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; lia
  refine ⟨?_, b1, b2⟩
  have h64 : (2 : Nat) ^ 53 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
  rw [UInt64.toNat_shiftLeft, hsub, Nat.mod_eq_of_lt (show 52 - L < 64 by lia), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show s.toNat * 2 ^ (52 - L) < 2 ^ 64 by lia)]

/-- The quotient with its sticky bit is the round-to-odd of `X · 2^60 / Y`. -/
private theorem div_quot (X Y : UInt64) (hX1 : 2 ^ 52 ≤ X.toNat) (hX2 : X.toNat < 2 ^ 53)
    (hY1 : 2 ^ 52 ≤ Y.toNat) (hY2 : Y.toNat < 2 ^ 53) :
    let qr := divLoop Y 6 (X / Y) (X % Y)
    let c := if qr.2 != 0 && qr.1 % 2 == 0 then qr.1 + 1 else qr.1
    c.toNat = rto (X.toNat * 2 ^ 60) Y.toNat ∧ 2 ^ 59 ≤ c.toNat ∧ c.toNat < 2 ^ 63 := by
  intro qr c
  have hY : 0 < Y.toNat := by lia
  have hlo : 2 ^ 59 ≤ X.toNat * 2 ^ 60 / Y.toNat := by
    rw [Nat.le_div_iff_mul_le hY]
    calc 2 ^ 59 * Y.toNat ≤ 2 ^ 59 * 2 ^ 53 := Nat.mul_le_mul_left _ (by lia)
      _ = 2 ^ 52 * 2 ^ 60 := by decide
      _ ≤ _ := Nat.mul_le_mul_right _ hX1
  have hhi : X.toNat * 2 ^ 60 / Y.toNat < 2 ^ 61 := by
    rw [Nat.div_lt_iff_lt_mul hY]
    calc X.toNat * 2 ^ 60 < 2 ^ 53 * 2 ^ 60 := Nat.mul_lt_mul_of_pos_right hX2 (by decide)
      _ = 2 ^ 61 * 2 ^ 52 := by decide
      _ ≤ _ := Nat.mul_le_mul_left _ hY1
  have hs := divLoop_spec Y hY hY2 6 X.toNat (X / Y) (X % Y) (UInt64.toNat_div _ _)
    (UInt64.toNat_mod _ _) (by simpa using hhi)
  simp only [show 10 * 6 = 60 from rfl] at hs
  have h1 : qr.1.toNat = X.toNat * 2 ^ 60 / Y.toNat := hs.1
  have h2 : qr.2.toNat = X.toNat * 2 ^ 60 % Y.toNat := hs.2
  have hmod : (qr.1 % 2 == 0) = (qr.1.toNat % 2 == 0) := by
    rw [beq_toNat, UInt64.toNat_mod]; rfl
  have hc : c.toNat = rto (X.toNat * 2 ^ 60) Y.toNat := by
    show (if qr.2 != 0 && qr.1 % 2 == 0 then qr.1 + 1 else qr.1).toNat = _
    rw [rto_eq, bne_zero, hmod, h1, h2]
    have h63 : (2 : Nat) ^ 61 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
    generalize X.toNat * 2 ^ 60 / Y.toNat = Q at *
    generalize X.toNat * 2 ^ 60 % Y.toNat = R at *
    by_cases hr : R = 0
    · simp [hr, h1]
    · by_cases hq : Q % 2 = 1
      · simp [hr, hq, h1]
      · have : (Q % 2 == 0) = true := by simp; lia
        have hr' : (R != 0) = true := by simp [hr]
        rw [hr', this, Bool.and_self, ite_eq_left rfl, ite_eq_right (by lia), add_toNat_of_lt, h1] <;>
          simp [h1] <;> lia
  refine ⟨hc, ?_, ?_⟩ <;> rw [hc, rto_eq] <;> split <;> lia

/-! ## Correctness -/

section
variable {f : Format}

theorem isZero_finite_false {s : Bool} {be m : Nat} (h : be ≠ 0 ∨ m ≠ 0) :
    (Value.finite s be m : Value f).isZero = false := by
  simp only [Value.isZero, Value.cls]
  cases be <;> cases m <;> simp_all <;> decide

/-- The fast quotient, for finite nonzero operands, as `Ref` computes it. -/
theorem divFinW_spec (P : Policy) (dn : Bool) (hf : Good f) (rm : RoundingMode) (a b : Bits f)
    (hza : a.bexp ≠ 0 ∨ a.frac ≠ 0) (hzb : b.bexp ≠ 0 ∨ b.frac ≠ 0) :
    (BitVec.ofNat f.width (divFinW (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) dn
        rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (divFinW (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) dn
        rm a.toNat.toUInt64 b.toNat.toUInt64).2) =
    ((roundBitsP P f rm (a.sign != b.sign)
        (Value.finite a.sign a.bexp a.frac : Value f).sig (Value.finite b.sign b.bexp b.frac : Value f).sig
        ((Value.finite a.sign a.bexp a.frac : Value f).qexp - (Value.finite b.sign b.bexp b.frac : Value f).qexp)).1,
     (roundBitsP P f rm (a.sign != b.sign)
        (Value.finite a.sign a.bexp a.frac : Value f).sig (Value.finite b.sign b.bexp b.frac : Value f).sig
        ((Value.finite a.sign a.bexp a.frac : Value f).qexp - (Value.finite b.sign b.bexp b.frac : Value f).qexp)).2 |||
      { denormal := dn && ((a.bexp == 0 && a.frac != 0) || (b.bexp == 0 && b.frac != 0)) }) := by
  unfold divFinW
  simp only
  have hsa := sigU_toNat hf a a.sign
  have hsb := sigU_toNat hf b b.sign
  have hla := sigU_lt hf a
  have hlb := sigU_lt hf b
  have hqa := qexpU_eq hf a a.sign
  have hqb := qexpU_eq hf b b.sign
  rw [subn_eq hf a hza, subn_eq hf b hzb, signU_eq hf a, signU_eq hf b]
  have hxs := sig_pos_of_nz (f := f) a.sign _ _ hza
  have hys := sig_pos_of_nz (f := f) b.sign _ _ hzb
  rw [hqa, hqb, toNat_log2U, toNat_log2U]
  generalize sigU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64)
    (fracU (Consts.of f) a.toNat.toUInt64) = sa at *
  generalize sigU (Consts.of f) (bexpU (Consts.of f) b.toNat.toUInt64)
    (fracU (Consts.of f) b.toNat.toUInt64) = sb at *
  rw [← hsa, ← hsb]
  rw [← hsa] at hxs; rw [← hsb] at hys
  have h53 : 2 ^ f.p ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hf.p53
  obtain ⟨hXe, hX1, hX2⟩ := shl_norm sa hxs (by lia)
  obtain ⟨hYe, hY1, hY2⟩ := shl_norm sb hys (by lia)
  obtain ⟨hc, hc1, hc2⟩ := div_quot _ _ (hXe ▸ hX1) (hXe ▸ hX2) (hYe ▸ hY1) (hYe ▸ hY2)
  have hcd : divSig sa sb = (let X := sa <<< (52 - log2U sa)
      let Y := sb <<< (52 - log2U sb)
      let qr := divLoop Y 6 (X / Y) (X % Y)
      if qr.2 != 0 && qr.1 % 2 == 0 then qr.1 + 1 else qr.1) := rfl
  rw [← hcd] at hc hc1 hc2
  generalize divSig sa sb = c at hc hc1 hc2 ⊢
  rw [hXe, hYe] at hc
  generalize Nat.log2 sa.toNat = La at *
  generalize Nat.log2 sb.toNat = Lb at *
  generalize (Value.finite a.sign a.bexp a.frac : Value f).qexp = qa
  generalize (Value.finite b.sign b.bexp b.frac : Value f).qexp = qb
  have hcr : c.toNat = rtoAt sa.toNat sb.toNat
      (qa - qb - (qa - ((52 - La : Nat) : Int) - (qb - ((52 - Lb : Nat) : Int)) - 60)) := by
    rw [hc]; unfold rtoAt
    apply rto_ratio (by lia) (scale_den_pos _ _ _ hys)
    rw [scale_eq]
    have et : qa - qb - (qa - ((52 - La : Nat) : Int) - (qb - ((52 - Lb : Nat) : Int)) - 60) =
        ((60 + (52 - La) - (52 - Lb) : Nat) : Int) := by lia
    rw [et]
    simp only [Int.toNat_natCast, Int.toNat_neg_natCast, Nat.pow_zero, Nat.mul_one]
    have ep : 2 ^ (52 - La) * 2 ^ 60 = 2 ^ (60 + (52 - La) - (52 - Lb)) * 2 ^ (52 - Lb) := by
      rw [← Nat.pow_add, ← Nat.pow_add,
        show 52 - La + 60 = 60 + (52 - La) - (52 - Lb) + (52 - Lb) by lia]
    calc sa.toNat * 2 ^ (52 - La) * 2 ^ 60 * sb.toNat
        = sa.toNat * sb.toNat * (2 ^ (52 - La) * 2 ^ 60) := by grind
      _ = sa.toNat * sb.toNat * (2 ^ (60 + (52 - La) - (52 - Lb)) * 2 ^ (52 - Lb)) := by rw [ep]
      _ = _ := by grind
  rw [roundBitsP_of_rto P f rm _ sa.toNat sb.toNat c.toNat _ _ hys (by have := hf.p3; lia) hcr
    (Or.inl (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by have := hf.p53; lia)) hc1)),
    ← roundCoreWith_eqP P f hf rm _ c _ (by lia) hc2]

/-- **Division under any policy with lawful NaN rules**: `divUP` is
`Ref.div P`. -/
theorem divUP_eq (P : Policy) (hN : P.nan.Lawful) (hf : Good f) (rm : RoundingMode) (a b : Bits f) :
    (BitVec.ofNat f.width (divUP P f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (divUP P f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).2) = Ref.div P f rm a b := by
  unfold divUP
  by_cases hg : fastGuard2 P f (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 = true
  · rw [ite_eq_left hg]
    simp only [fastGuard2, Bool.and_eq_true] at hg
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hg
    obtain ⟨hda, -, hza⟩ := finNZ_spec hf a h1
    obtain ⟨hdb, -, hzb⟩ := finNZ_spec hf b h2
    have hn := hN.nan2_none a b (isNaN_of_finite hda) (isNaN_of_finite hdb)
    have hx0 := sig_pos_of_nz (f := f) a.sign _ _ hza
    rw [divFinW_spec P P.denormalOperand hf rm a b hza hzb]
    unfold Ref.div
    rw [unpack2_keep P _ a b (keep_of_unflushed P hf a h3) (keep_of_unflushed P hf b h4)]
    simp only [hn, hda, hdb, isZero_finite_false hzb, Nat.ne_of_gt hx0, ite_false, Bool.false_eq_true,
      denormalFlag_finite P hda hdb]
  · rw [ite_eq_right hg]
    simp only [toU_toNat hf, ofNat_toNat_bits]

end

end Fast
end IEEEFloat
