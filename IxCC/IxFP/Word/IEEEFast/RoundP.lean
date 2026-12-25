/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.CoreWith
import IxFP.Word.IEEEFast.Round
import IxFP.Spec.IEEE.Ref.Generic

/-!
# Compression and the fast rounding core under a policy

The fast operations compute an integer `c` (a significand with a sticky
bit) and an exponent `j`, then round `c · 2^j`.  `round_of_rto` says that
this gives the reference rounding of the exact result when `c` is the
round-to-odd compression of the exact value with at least `p + 2` bits, or
an exact one.  This file extends that to the rounding of any policy
(`Ref.roundBitsP P`): the policy's tininess rule (before or after
rounding), exact-tiny underflow and output flushing see the same thing in
the exact value and in its compression (`tiny_of_rto`,
`roundBitsP_of_rto`).  With `roundCoreWith_eqP`, the fast rounding core at a
policy's choices is `Ref.roundBitsP` of `c · 2^j`, so each fast operation is
proved once for every policy.
-/

namespace IEEEFloat
namespace Fast

open Ref

/-- The tininess test of the reference rounding (nonzero, and tiny under
the rule `t`) sees the same thing in an exact value and in its round-to-odd
compression with `p + 2` bits, or an exact compression. -/
theorem tiny_of_rto (t : Tininess) (f : Format) (rm : RoundingMode) (neg : Bool) (n d c : Nat)
    (k j : Int) (hd : 0 < d) (hp : 1 ≤ f.p) (hc : c = rtoAt n d (k - j))
    (h : 2 ^ (f.p + 1) ≤ c ∨ (scale n d (k - j)).1 % (scale n d (k - j)).2 = 0) :
    (n != 0 && tinyWith t f rm neg n d k) = (c != 0 && tinyWith t f rm neg c 1 j) := by
  have hD := scale_den_pos n d (k - j) hd
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : c = 0 := by rw [hc]; unfold rtoAt; rw [rto_eq]; simp [scale_eq]
    subst this; rfl
  have hn' : (n != 0) = true := by simp; lia
  rcases h with h | h
  · -- a compression with `p + 2` bits: the same binade, and the same rounding
    -- at the unbounded quantum, two or more bits above `j`
    have hc0 : 0 < c := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h
    have hc' : (c != 0) = true := by simp; lia
    have h2 : 2 ≤ rtoAt n d (k - j) := by
      rw [← hc]; exact Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ f.p + 1 by lia)) h
    have hE := log2_rto n d k j hd h2
    rw [← hc] at hE
    have hE' := log2_c c j hc0
    have hL : f.p + 1 ≤ Nat.log2 c := (Nat.le_log2 (Nat.ne_of_gt hc0)).2 h
    rw [hn', hc', Bool.true_and, Bool.true_and]
    cases t
    · simp only [tinyWith, hE, hE']
    · simp only [tinyWith, hE, hE']
      have hsu : ∃ s : Nat, 2 ≤ s ∧ (Nat.log2 c : Int) + j - f.fracBits = j + s :=
        ⟨((Nat.log2 c : Int) - f.fracBits).toNat, by unfold Format.fracBits; lia,
          by unfold Format.fracBits; lia⟩
      obtain ⟨s, hs, hsQu⟩ := hsu
      have r := roundDiv_requant rm neg n d k j s hd hs
      rw [← hc, ← hsQu] at r
      rw [r]
  · -- an exact compression: the same rational
    have hcq : c = (scale n d (k - j)).1 / (scale n d (k - j)).2 := by
      rw [hc]; unfold rtoAt; rw [rto_eq]; simp [h]
    have hmul : (scale n d (k - j)).1 = c * (scale n d (k - j)).2 := by
      rw [hcq]; exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)).symm
    have hN := scale_pos_fst (d := d) (k - j) hn
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, Nat.zero_mul] at hmul; lia
      · exact h0
    have hc' : (c != 0) = true := by simp; lia
    rw [hn', hc', Bool.true_and, Bool.true_and, tinyWith_eq t f rm neg n d k hd hn,
      tinyWith_eq t f rm neg c 1 j Nat.one_pos hc0, val_of_exact neg n d c k j hd hmul]

/-- **The compression theorem under a policy**: the rounding `Ref.roundBitsP
P` of an exact value `n/d · 2^k` equals that of its round-to-odd
compression `c · 2^j` with at least `p + 2` bits, or of an exact
compression, for every policy `P`. -/
theorem roundBitsP_of_rto (P : Policy) (f : Format) (rm : RoundingMode) (neg : Bool) (n d c : Nat)
    (k j : Int) (hd : 0 < d) (hp : 1 ≤ f.p) (hc : c = rtoAt n d (k - j))
    (h : 2 ^ (f.p + 1) ≤ c ∨ (scale n d (k - j)).1 % (scale n d (k - j)).2 = 0) :
    roundBitsP P f rm neg n d k = roundBitsP P f rm neg c 1 j := by
  have hR := round_of_rto f rm neg n d c k j hd hp hc h
  have hT := fun t => tiny_of_rto t f rm neg n d c k j hd hp hc h
  have hRT : ∀ t, roundT t f rm neg n d k = roundT t f rm neg c 1 j := by
    intro t
    cases t
    · simp only [roundT, Ref.roundWith, hR, hT]
    · simp only [roundT, hR]
  unfold roundBitsP roundP tinyP
  rcases P.flushOutput f with _ | fl
  · simp only [hRT, hT]
  · simp only [hRT, hT]

/-- The fast rounding core at a policy's choices rounds `(-1)^neg · c · 2^j`
as `Ref.roundBitsP` does. -/
theorem roundCoreWith_eqP (P : Policy) (f : Format) (hf : Good f) (rm : RoundingMode) (neg : Bool)
    (c : UInt64) (j : Int) (hc : 0 < c.toNat) (hc63 : c.toNat < 2 ^ 63) :
    (BitVec.ofNat f.width
        (roundCoreWith (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) rm neg c j).1.toNat,
      (roundCoreWith (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) rm neg c j).2) =
      roundBitsP P f rm neg c.toNat 1 j := by
  rw [roundCoreWith_eq P f hf rm neg c j hc hc63, roundBitsP_eq P f rm neg c.toNat 1 j Nat.one_pos]

end Fast
end IEEEFloat
