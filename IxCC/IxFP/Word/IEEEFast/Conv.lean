/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.Add

/-!
# Fast conversions under any policy: between formats, and from integers

A finite nonzero source value `sig · 2^qexp` is rounded directly by
`roundCoreWith` at the policy's rounding choices (its significand has at
most 53 bits; `convertFinW`).  An integer of magnitude below `2^63` is
rounded directly; a magnitude in `[2^63, 2^64)` is first halved with a
sticky bit (round to odd), which has 63 bits and so rounds identically
under every policy (`roundBitsP_of_rto`; `ofMagW`).  A larger magnitude
(from a 128-bit integer) is compressed the same way by `2^s` with
`s = log2 m - 62` (`stickyShift`, `ofNatMagW`), so `ofIntWP`, the
conversion of an integer of any size, never falls back to the reference
(`ofIntWP_eq`).

`convertUP_eq` and `ofIntUP_eq` prove the policy-generic operations
`convertUP` (the kernel for finite nonzero sources that input flushing
leaves alone and that the policy's conversion hook does not take,
`convertGuard`; the reference `Ref.convert P` otherwise) and `ofIntUP` equal to the reference.
The x86 conversions (`X86Float.Fast.convertU`, `ofMagU`, `ofIntU`) use the
kernels at the x86 choices.
-/

namespace IEEEFloat
namespace Fast

open Ref

/-- Convert the finite nonzero encoding `ua` of the source format (constants
`Cs`) to the destination format (constants `Cd`), rounding with the choices
`t`, `et`, `fl`; `dn`: raise the denormal flag for a subnormal source. -/
@[inline] def convertFinW (Cs Cd : Consts) (t : Tininess) (et : Bool) (fl : Option Flags)
    (dn : Bool) (rm : RoundingMode) (ua : UInt64) : UInt64 × Flags :=
  let be := bexpU Cs ua
  let r := roundCoreWith Cd t et fl rm (signU Cs ua) (sigU Cs be (fracU Cs ua)) (qexpU Cs be)
  (r.1, r.2 ||| { denormal := dn && be == 0 })

/-- The fast-path guard of `convertUP`: a finite nonzero source that input
flushing leaves alone (`fastGuard1`) and that the policy's conversion hook
does not take. -/
@[inline] def convertGuard (P : Policy) (src dst : Format) (Cs : Consts) (rm : RoundingMode)
    (ua : UInt64) : Bool :=
  fastGuard1 P src Cs ua && (P.convertHook rm src dst (BitVec.ofNat _ ua.toNat)).isNone

/-- Conversion between formats under the policy `P` on encodings in
`UInt64`: the kernel when `convertGuard` holds, the reference
`Ref.convert P` otherwise. -/
@[inline] def convertUP (P : Policy) (src dst : Format) (Cs Cd : Consts) (rm : RoundingMode)
    (ua : UInt64) : UInt64 × Flags :=
  if convertGuard P src dst Cs rm ua then
    convertFinW Cs Cd P.tininess P.exactTinyUnderflow (P.flushOutput dst) P.denormalOperand rm ua
  else
    let r := Ref.convert P rm src dst (BitVec.ofNat _ ua.toNat)
    (r.1.toNat.toUInt64, r.2)

/-- Round `(-1)^neg · mag` (`mag < 2^64`) with the choices `t`, `et`, `fl`. -/
@[inline] def ofMagW (C : Consts) (t : Tininess) (et : Bool) (fl : Option Flags)
    (rm : RoundingMode) (neg : Bool) (mag : UInt64) : UInt64 × Flags :=
  if mag = 0 then (0, {})
  else if mag < 0x8000000000000000 then roundCoreWith C t et fl rm neg mag 0
  else roundCoreWith C t et fl rm neg ((mag >>> 1) ||| (mag &&& 1)) 1

/-- The round-to-odd compression of `m` by `2^s`: `⌊m / 2^s⌋` with a sticky
bit for the discarded part. -/
@[inline] def stickyShift (m s : Nat) : Nat := m >>> s ||| (if m % 2 ^ s = 0 then 0 else 1)

/-- Round `(-1)^neg · m` for a magnitude `m` of any size, with the choices
`t`, `et`, `fl`: below `2^64` as `ofMagW`; from `2^64` on, `m` is first
compressed to 63 bits by `stickyShift m s` with `s = log2 m - 62` (round to
odd), which rounds identically under every policy (`roundBitsP_of_rto`). -/
@[inline] def ofNatMagW (C : Consts) (t : Tininess) (et : Bool) (fl : Option Flags)
    (rm : RoundingMode) (neg : Bool) (m : Nat) : UInt64 × Flags :=
  if m < 2 ^ 64 then ofMagW C t et fl rm neg m.toUInt64
  else
    let s := m.log2 - 62
    roundCoreWith C t et fl rm neg (stickyShift m s).toUInt64 s

/-- Integer to float under the policy `P` for an integer of any size: the
kernel `ofNatMagW`, with no fallback to the reference. -/
@[inline] def ofIntWP (P : Policy) (C : Consts) (rm : RoundingMode) (f : Format) (n : Int) :
    UInt64 × Flags :=
  ofNatMagW C P.tininess P.exactTinyUnderflow (P.flushOutput f) rm (decide (n < 0)) n.natAbs

/-- The fast-path guard of `ofIntUP`: a magnitude below `2^64`. -/
@[inline] def ofIntGuard (n : Int) : Bool := decide (n.natAbs < 2 ^ 64)

/-- Integer to float under the policy `P`: the kernel when `ofIntGuard`
holds, the reference `Ref.ofInt P` otherwise. -/
@[inline] def ofIntUP (P : Policy) (f : Format) (C : Consts) (rm : RoundingMode) (n : Int) :
    UInt64 × Flags :=
  if ofIntGuard n then
    ofMagW C P.tininess P.exactTinyUnderflow (P.flushOutput f) rm (decide (n < 0)) n.natAbs.toUInt64
  else
    let r := Ref.ofInt P f rm n
    (r.1.toNat.toUInt64, r.2)

/-! ## Correctness -/

section
variable {f : Format}

theorem isSubnormal_finite_nz {s : Bool} {be m : Nat} (h : be ≠ 0 ∨ m ≠ 0) :
    (Value.finite s be m : Value f).isSubnormal = (be == 0) := by
  simp only [Value.isSubnormal, Value.cls]
  cases be with
  | zero => have : m ≠ 0 := by lia
            simp [this]
  | succ => simp

/-- The conversion kernel, for a finite nonzero source that input flushing
leaves alone and the conversion hook does not take, is `Ref.convert P`. -/
theorem convertFinW_eq (P : Policy) {src dst : Format} (hs : Good src) (hd : Good dst)
    (rm : RoundingMode) (a : Bits src)
    (h : finNZ (Consts.of src) (bexpU (Consts.of src) a.toNat.toUInt64)
      (fracU (Consts.of src) a.toNat.toUInt64) = true)
    (hk : unflushedU P src (bexpU (Consts.of src) a.toNat.toUInt64) = true)
    (hh : P.convertHook rm src dst a = none) :
    (BitVec.ofNat dst.width (convertFinW (Consts.of src) (Consts.of dst) P.tininess
        P.exactTinyUnderflow (P.flushOutput dst) P.denormalOperand rm a.toNat.toUInt64).1.toNat,
      (convertFinW (Consts.of src) (Consts.of dst) P.tininess P.exactTinyUnderflow
        (P.flushOutput dst) P.denormalOperand rm a.toNat.toUInt64).2) =
      Ref.convert P rm src dst a := by
  obtain ⟨hda, -, hza⟩ := finNZ_spec hs a h
  unfold convertFinW Ref.convert
  rw [hh]
  simp only
  rw [unpack1_keep P _ a (keep_of_unflushed P hs a hk)]
  have hsig := sigU_toNat hs a a.sign
  have hq := qexpU_eq hs a a.sign
  have hl := sigU_lt hs a
  have hp := sig_pos_of_nz (f := src) a.sign _ _ hza
  rw [← hsig] at hp
  have hne : (Value.finite a.sign a.bexp a.frac : Value src).sig ≠ 0 := by lia
  simp only [hda, hne, ite_false]
  have h63 : (sigU (Consts.of src) (bexpU (Consts.of src) a.toNat.toUInt64)
      (fracU (Consts.of src) a.toNat.toUInt64)).toNat < 2 ^ 63 := by
    have : 2 ^ src.p ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hs.p53
    have : 2 ^ 53 < 2 ^ 63 := by decide
    lia
  have := roundCoreWith_eqP P dst hd rm a.sign _
    (qexpU (Consts.of src) (bexpU (Consts.of src) a.toNat.toUInt64)) hp h63
  rw [hsig, hq] at this
  simp only [Value.sign]
  rw [signU_eq hs, hq, ← this, beq_toNat, bexpU_toNat hs]
  unfold Policy.denormalValue
  rw [isSubnormal_finite_nz hza]
  cases P.denormalOperand <;> rfl

/-- **Conversion between formats under any policy**: `convertUP` is
`Ref.convert P`. -/
theorem convertUP_eq (P : Policy) {src dst : Format} (hs : Good src) (hd : Good dst)
    (rm : RoundingMode) (a : Bits src) :
    (BitVec.ofNat dst.width
        (convertUP P src dst (Consts.of src) (Consts.of dst) rm a.toNat.toUInt64).1.toNat,
      (convertUP P src dst (Consts.of src) (Consts.of dst) rm a.toNat.toUInt64).2) =
      Ref.convert P rm src dst a := by
  unfold convertUP
  by_cases hg : convertGuard P src dst (Consts.of src) rm a.toNat.toUInt64 = true
  · rw [ite_eq_left hg]
    simp only [convertGuard, fastGuard1, Bool.and_eq_true, Option.isNone_iff_eq_none] at hg
    rw [toU_toNat hs, ofNat_toNat_bits] at hg
    exact convertFinW_eq P hs hd rm a hg.1.1 hg.1.2 hg.2
  · rw [ite_eq_right hg]
    simp [toU_toNat hs, toU_toNat hd]

theorem lor_and_one (m : Nat) : m / 2 ||| m % 2 = rto m 2 := by
  rw [rto_eq]
  have := Nat.mod_two_eq_zero_or_one m
  rcases this with h | h
  · rw [h, Nat.or_zero]; simp
  · rw [h, lor_one]; split <;> lia

theorem ofMagW_spec (P : Policy) (hf : Good f) (rm : RoundingMode) (neg : Bool) (mag : UInt64) :
    (BitVec.ofNat f.width (ofMagW (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f)
        rm neg mag).1.toNat,
      (ofMagW (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) rm neg mag).2)
      = finiteIntP P f rm (if neg ∧ mag.toNat ≠ 0 then -(mag.toNat : Int) else mag.toNat) 0 false := by
  unfold ofMagW finiteIntP
  by_cases h0 : mag = 0
  · subst h0; simp [encode_eq_encodeFields, encodeFields, Value.zero, ofFields_eq]
  · have h0' : mag.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.1 (by simpa using h))
    have hne : (if neg ∧ mag.toNat ≠ 0 then -(mag.toNat : Int) else mag.toNat) ≠ 0 := by
      split <;> lia
    have hneg : decide ((if neg ∧ mag.toNat ≠ 0 then -(mag.toNat : Int) else mag.toNat) < 0) = neg := by
      cases neg <;> simp [h0'] <;> lia
    have habs : (if neg ∧ mag.toNat ≠ 0 then -(mag.toNat : Int) else mag.toNat).natAbs = mag.toNat := by
      split <;> simp
    simp only [h0, hne, ite_false, hneg, habs]
    split
    · rename_i hlt
      rw [UInt64.lt_iff_toNat_lt] at hlt
      exact roundCoreWith_eqP P f hf rm neg mag 0 (by lia) (by simpa using hlt)
    · rename_i hge
      rw [UInt64.lt_iff_toNat_lt] at hge
      simp only [UInt64.toNat_ofNat] at hge
      have hc : ((mag >>> 1) ||| (mag &&& 1)).toNat = rto mag.toNat 2 := by
        rw [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_and, Nat.shiftRight_eq_div_pow]
        simp only [UInt64.toNat_one]
        rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        exact lor_and_one _
      have hlt := mag.toNat_lt
      have hc1 : 2 ^ 62 ≤ rto mag.toNat 2 := by
        have := (rto_even mag.toNat 2 (2 ^ 62) (by decide) (by decide)).1
        false_or_by_contra; rename_i h; have := this.2 (by lia); lia
      have hc2 : rto mag.toNat 2 < 2 ^ 63 := by
        have := (rto_even mag.toNat 2 (2 ^ 63) (by decide) (by decide)).1
        exact this.1 (by lia)
      rw [roundBitsP_of_rto P f rm neg mag.toNat 1 (rto mag.toNat 2) 0 1 Nat.one_pos
        (by have := hf.p3; lia) (by unfold rtoAt; rw [scale_eq]; simp)
        (Or.inl (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by have := hf.p53; lia)) hc1))]
      rw [← hc]
      exact roundCoreWith_eqP P f hf rm neg _ 1 (by rw [hc]; lia) (by rw [hc]; exact hc2)

private theorem stickyShift_eq (m s : Nat) : stickyShift m s = rto m (2 ^ s) := by
  unfold stickyShift
  rw [Nat.shiftRight_eq_div_pow, rto_eq]
  by_cases h : m % 2 ^ s = 0
  · simp [h]
  · simp only [h, ite_false, false_or, lor_one]
    have := Nat.mod_two_eq_zero_or_one (m / 2 ^ s)
    split <;> lia

theorem ofNatMagW_spec (P : Policy) (hf : Good f) (rm : RoundingMode) (neg : Bool) (m : Nat) :
    (BitVec.ofNat f.width (ofNatMagW (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f)
        rm neg m).1.toNat,
      (ofNatMagW (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) rm neg m).2)
      = finiteIntP P f rm (if neg ∧ m ≠ 0 then -(m : Int) else m) 0 false := by
  unfold ofNatMagW
  split
  · rename_i h
    rw [ofMagW_spec P hf, toNat_toUInt64_of_lt h]
  · rename_i hge
    have h0 : m ≠ 0 := by intro h; subst h; exact hge (by decide)
    unfold finiteIntP
    have hne : (if neg ∧ m ≠ 0 then -(m : Int) else m) ≠ 0 := by split <;> lia
    have hneg : decide ((if neg ∧ m ≠ 0 then -(m : Int) else m) < 0) = neg := by
      cases neg <;> simp [h0] <;> lia
    have habs : (if neg ∧ m ≠ 0 then -(m : Int) else m).natAbs = m := by split <;> simp
    simp only [hne, ite_false, hneg, habs]
    have hL1 := Nat.log2_self_le h0
    have hL2 := @Nat.lt_log2_self m
    have hL : 64 ≤ m.log2 := by
      false_or_by_contra; rename_i h
      have : 2 ^ (m.log2 + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by lia)
      lia
    generalize hs : m.log2 - 62 = s
    have hc := stickyShift_eq m s
    have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
    have hlo : 2 ^ 62 * 2 ^ s ≤ m := by
      rw [← Nat.pow_add]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) hL1
    have hhi : m < 2 ^ 63 * 2 ^ s := by
      rw [← Nat.pow_add]; exact Nat.lt_of_lt_of_le hL2 (Nat.pow_le_pow_right (by decide) (by lia))
    have hc1 : 2 ^ 62 ≤ stickyShift m s := by
      have := (rto_even m (2 ^ s) (2 ^ 62) hpos (by decide)).1
      rw [hc]; false_or_by_contra; rename_i h; have := this.2 (by lia); lia
    have hc2 : stickyShift m s < 2 ^ 63 := by
      have := (rto_even m (2 ^ s) (2 ^ 63) hpos (by decide)).1
      rw [hc]; exact this.1 hhi
    have hlt64 : stickyShift m s < 2 ^ 64 := by lia
    rw [roundBitsP_of_rto P f rm neg m 1 (stickyShift m s) 0 (s : Int) Nat.one_pos
      (by have := hf.p3; lia)
      (by unfold rtoAt; rw [scale_eq, hc]; simp)
      (Or.inl (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by have := hf.p53; lia)) hc1))]
    have := roundCoreWith_eqP P f hf rm neg (stickyShift m s).toUInt64 (s : Int)
      (by rw [toNat_toUInt64_of_lt hlt64]; lia) (by rw [toNat_toUInt64_of_lt hlt64]; exact hc2)
    rw [toNat_toUInt64_of_lt hlt64] at this
    exact this

/-- **Integer to float of any size under any policy**: `ofIntWP` is `Ref.ofInt P`. -/
theorem ofIntWP_eq (P : Policy) (hf : Good f) (rm : RoundingMode) (n : Int) :
    (BitVec.ofNat f.width (ofIntWP P (Consts.of f) rm f n).1.toNat, (ofIntWP P (Consts.of f) rm f n).2)
      = Ref.ofInt P f rm n := by
  unfold ofIntWP
  rw [ofNatMagW_spec P hf]
  unfold Ref.ofInt
  congr 1
  by_cases hn : n < 0
  · simp [hn]; lia
  · simp [hn]; lia

/-- **Integer to float under any policy**: `ofIntUP` is `Ref.ofInt P`. -/
theorem ofIntUP_eq (P : Policy) (hf : Good f) (rm : RoundingMode) (n : Int) :
    (BitVec.ofNat f.width (ofIntUP P f (Consts.of f) rm n).1.toNat, (ofIntUP P f (Consts.of f) rm n).2)
      = Ref.ofInt P f rm n := by
  unfold ofIntUP
  by_cases hg : ofIntGuard n = true
  · rw [ite_eq_left hg]
    have h : n.natAbs < 2 ^ 64 := of_decide_eq_true hg
    rw [ofMagW_spec P hf]
    unfold Ref.ofInt
    congr 1
    rw [toNat_toUInt64_of_lt h]
    by_cases hn : n < 0
    · simp [hn]; lia
    · simp [hn]; lia
  · rw [ite_eq_right hg]
    simp [toU_toNat hf]

end

end Fast
end IEEEFloat
