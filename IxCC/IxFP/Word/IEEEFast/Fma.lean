/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.Add
import IxFP.Word.IEEEFast.Norm
import IxFP.Word.IEEEFast.U128

/-!
# Fast fused multiply-add, under any policy

All three operands finite and nonzero (`fmaFinW`): the product `X · Y` of
the significands normalised to `[2^62, 2^63)` (`norm62`) is exact in 128
bits (`[2^124, 2^126)`); the addend is normalised to `[2^61, 2^62)`
(`norm61`) and placed at `[2^125, 2^126)`.  The term with the smaller
exponent is shifted right by the exponent difference `d` with a sticky bit
(round to odd), the two are added or subtracted (`alignAddF`), and the
128-bit sum is compressed (again by round to odd) to at most 63 bits
(`compressF`) and rounded with `roundCoreWith` at the policy's rounding
choices (`fmaTailW`).

Correctness of the sticky arithmetic: both terms are multiples of `2^10`,
so for `d ≤ 10` the shift is exact; for `d > 10` the shifted term is below
`2^116`, so the sum keeps at least 123 bits and the compression keeps
`p + 2`.  Round-to-odd commutes with adding an even integer
(`rto_add_even`, `rto_sub_even`) and composes (`rto_rto`), so the result is
the round-to-odd compression of the exact `x · y + z`, and
`roundBitsP_of_rto` applies.

`fmaFinW_spec` proves the kernel equal to the reference rounding
`Ref.finiteIntP P` of the exact `x · y + z` (`fmaExact`) for every policy
`P`; `fmaUP_eq` proves the policy-generic operation `fmaUP` (the kernel on
finite nonzero operands that input flushing leaves alone, the reference
`Ref.fma P` otherwise) equal to `Ref.fma P`.  The x86 kernels
(`X86Float.Fast.fmaTail`, `fmaFin`) are the instances at the x86 choices.
-/

namespace IEEEFloat
namespace Fast

open Ref

/-- `(-1)^s` as an integer. -/
def sgnI (s : Bool) : Int := if s then -1 else 1

theorem rto_one (N : Nat) : rto N 1 = N := by rw [rto_eq]; simp [Nat.mod_one]

theorem rto_sub_even' (A B D : Nat) (hD : 0 < D) (hA : A % 2 = 0) (hB : A * D ≤ B) :
    rto (B - A * D) D = rto B D - A := by
  have := rto_add_even A (B - A * D) D hD hA
  rw [show A * D + (B - A * D) = B by lia] at this
  lia

/-- Add or subtract two signed magnitudes. -/
@[inline] def combine (σA σB : Bool) (A B' : U128) : U128 × Bool :=
  if σA == σB then (U128.add A B', σA)
  else if U128.ble B' A then (U128.sub A B', σA) else (U128.sub B' A, σB)

theorem two_sum (A B : U128) (σA σB : Bool) (d : Nat)
    (hA1 : 2 ^ 124 ≤ A.toNat) (hA2 : A.toNat < 2 ^ 126) (hB1 : 2 ^ 124 ≤ B.toNat)
    (hB2 : B.toNat < 2 ^ 126) (hBd : B.toNat % 2 ^ 10 = 0) (hAe : A.toNat % 2 = 0)
    (N : Int) (hNd : N = sgnI σA * ((A.toNat * 2 ^ d : Nat) : Int) + sgnI σB * (B.toNat : Int)) :
    (combine σA σB A (U128.shrSticky B d)).1.toNat = rto N.natAbs (2 ^ d) ∧
      ((combine σA σB A (U128.shrSticky B d)).1.toNat = 0 ↔ N = 0) ∧
      (N ≠ 0 → (combine σA σB A (U128.shrSticky B d)).2 = decide (N < 0)) ∧
      (combine σA σB A (U128.shrSticky B d)).1.toNat < 2 ^ 127 ∧
      ((combine σA σB A (U128.shrSticky B d)).1.toNat < 2 ^ 123 → N.natAbs % 2 ^ d = 0) := by
  have hD : 0 < 2 ^ d := Nat.two_pow_pos d
  have hb' := U128.shrSticky_toNat B d
  generalize hBdef : U128.shrSticky B d = B' at hb' ⊢
  generalize ha : A.toNat = a at *
  generalize hbn : B.toNat = b at *
  have hbb := rto_bounds b (2 ^ d)
  -- the shifted term
  have hb'le : rto b (2 ^ d) < 2 ^ 126 := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; rw [Nat.pow_zero, rto_one]; exact hB2
    · have : b / 2 ^ d ≤ b / 2 := Nat.div_le_div_left (Nat.le_trans (by decide)
        (Nat.pow_le_pow_right (by decide) h0)) (by decide)
      have : b / 2 < 2 ^ 125 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by lia)
      lia
  -- for `d > 10` the shifted term is small
  have hsmall : 10 < d → rto b (2 ^ d) < 2 ^ 116 := by
    intro h
    have : b / 2 ^ d ≤ b / 2 ^ 11 := Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) h) (by decide)
    have : b / 2 ^ 11 < 2 ^ 115 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by lia)
    lia
  -- for `d ≤ 10` the shift is exact
  have hexact : d ≤ 10 → b % 2 ^ d = 0 := by
    intro h
    have e : (2 : Nat) ^ 10 = 2 ^ d * 2 ^ (10 - d) := by rw [← Nat.pow_add]; congr 1; lia
    rw [e] at hBd
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_of_mod_eq_zero hBd))
  have hadD : a * 2 ^ d % 2 ^ d = 0 := Nat.mul_mod_left _ _
  have hD11 : 10 < d → 2 ^ 11 ≤ 2 ^ d := fun h => Nat.pow_le_pow_right (by decide) (by lia)
  generalize 2 ^ d = D at *
  by_cases hs : σA = σB
  · subst hs
    have hR : combine σA σA A B' = (U128.add A B', σA) := by simp [combine]
    rw [hR]
    have hN : N.natAbs = a * D + b := by
      rw [hNd]; cases σA <;> simp [sgnI] <;> lia
    have hadd := U128.add_toNat A B' (by rw [hb', ha]; lia)
    rw [hb', ha] at hadd
    simp only
    rw [hadd, hN, Nat.mul_comm a, Nat.mul_comm (D), rto_add_even _ _ _ hD hAe]
    refine ⟨rfl, ⟨fun h => by lia, fun h => by rw [hNd] at h; simp [sgnI] at h; cases σA <;> simp at h <;> lia⟩,
      fun _ => by rw [hNd]; simp only [sgnI]; cases σA <;> simp <;> lia, by lia, fun h => by lia⟩
  · have hne : (σA == σB) = false := by simp [hs]
    by_cases hle : rto b (D) ≤ a
    · have hR : combine σA σB A B' = (U128.sub A B', σA) := by
        simp only [combine, hne, U128.ble_eq, hb', hle, ha]; simp
      rw [hR]
      have hK := rto_even b (D) a hD hAe
      have hb_le : b ≤ a * D := by
        rcases Nat.lt_or_eq_of_le hle with h | h
        · exact Nat.le_of_lt (hK.1.2 h)
        · exact Nat.le_of_eq (hK.2.2 h)
      have hσB : σB = !σA := by cases σA <;> cases σB <;> simp_all
      subst hσB
      have hN : N.natAbs = a * D - b := by
        rw [hNd]; cases σA <;> simp [sgnI] <;> lia
      have hsub := U128.sub_toNat A B' (by rw [hb', ha]; lia)
      rw [hb', ha] at hsub
      simp only
      rw [hsub, hN, rto_sub_even _ _ _ hD hAe hb_le]
      refine ⟨rfl, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, by lia, fun h => ?_⟩
      · have : rto b (D) = a := by lia
        have := hK.2.2 this
        rw [hNd]; simp only [sgnI]; cases σA <;> simp <;> lia
      · have : b = a * D := by
          rw [hNd] at h; simp only [sgnI] at h; cases σA <;> simp at h <;> lia
        have := hK.2.1 this; lia
      · have : b < a * D := by
          rcases Nat.lt_or_eq_of_le hb_le with h' | h'
          · exact h'
          · exact absurd (by rw [hNd]; simp only [sgnI]; cases σA <;> simp <;> lia) h
        rw [hNd]; simp only [sgnI]; cases σA <;> simp <;> lia
      · rcases Nat.lt_or_ge 10 d with hd | hd
        · have := hsmall hd
          have : 2 ^ 116 + 2 ^ 123 ≤ 2 ^ 124 := by decide
          lia
        · have := hexact hd
          rw [Nat.sub_mod_eq_zero_of_mod_eq (by lia)]
    · have hR : combine σA σB A B' = (U128.sub B' A, σB) := by
        simp only [combine, hne, U128.ble_eq, hb', hle, ha]; simp
      rw [hR]
      have hK := rto_even b (D) a hD hAe
      have hb_gt : a * D < b := by
        rcases Nat.lt_or_ge (a * D) b with h | h
        · exact h
        · exfalso; rcases Nat.lt_or_eq_of_le h with h | h
          · have := hK.1.1 h; lia
          · have := hK.2.1 h; lia
      have hσB : σB = !σA := by cases σA <;> cases σB <;> simp_all
      subst hσB
      have hN : N.natAbs = b - a * D := by
        rw [hNd]; cases σA <;> simp [sgnI] <;> lia
      have hsub := U128.sub_toNat B' A (by rw [hb', ha]; lia)
      rw [hb', ha] at hsub
      -- here `d ≤ 1`, so everything is exact
      have hd1 : d ≤ 10 := by
        false_or_by_contra; rename_i h
        have := Nat.mul_le_mul hA1 (hD11 (by lia))
        have : (2 : Nat) ^ 124 * 2 ^ 11 = 2 ^ 135 := by decide
        have : (2 : Nat) ^ 126 < 2 ^ 135 := by decide
        lia
      have hbx := hexact hd1
      simp only
      rw [hsub, hN, rto_sub_even' _ _ _ hD hAe (Nat.le_of_lt hb_gt)]
      have hrb : rto b (D) = b / D := by rw [rto_eq]; simp [hbx]
      have hq : a < b / D := by
        rw [← hrb]; lia
      refine ⟨rfl, ⟨fun h => by lia, fun h => ?_⟩, fun _ => ?_, by lia, fun _ => ?_⟩
      · rw [hNd] at h; simp only [sgnI] at h; cases σA <;> simp at h <;> lia
      · rw [hNd]; simp only [sgnI]; cases σA <;> simp <;> lia
      · exact Nat.sub_mod_eq_zero_of_mod_eq (by rw [hbx, hadD])

theorem lo_shr (S : U128) (sh : Nat) (h : rto S.toNat (2 ^ sh) < 2 ^ 64) :
    (U128.shrSticky S sh).lo.toNat = rto S.toNat (2 ^ sh) := by
  rw [U128.lo_toNat_of_lt _ (by rw [U128.shrSticky_toNat]; exact h), U128.shrSticky_toNat]

theorem compress_big (N sh : Nat) (hL : 62 < Nat.log2 N) (hsh : Nat.log2 N - 62 = sh) (h0 : 0 < N) :
    2 ^ 62 ≤ rto N (2 ^ sh) ∧ rto N (2 ^ sh) < 2 ^ 63 := by
  have h1 := Nat.log2_self_le (Nat.ne_of_gt h0)
  have h2 := @Nat.lt_log2_self N
  have hb := rto_bounds N (2 ^ sh)
  have e1 : 2 ^ Nat.log2 N = 2 ^ 62 * 2 ^ sh := by rw [← Nat.pow_add]; congr 1; lia
  have e2 : 2 ^ (Nat.log2 N + 1) = 2 ^ 63 * 2 ^ sh := by rw [← Nat.pow_add]; congr 1; lia
  have t1 : 2 ^ 62 ≤ N / 2 ^ sh := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by lia)
  have hK := rto_even N (2 ^ sh) (2 ^ 63) (Nat.two_pow_pos _) (Nat.two_pow_mod_two_eq_zero.2 (by decide))
  exact ⟨by lia, hK.1.1 (by rw [Nat.mul_comm]; lia)⟩
/-- Compress a nonzero 128-bit value to at most 63 bits by round to odd;
returns the value and the shift. -/
@[inline] def compress (S : U128) : UInt64 × Nat :=
  let L := S.log2
  if L ≤ 62 then (S.lo, 0) else ((U128.shrSticky S (L - 62)).lo, L - 62)

theorem compress_spec (S : U128) (h0 : 0 < S.toNat) :
    (compress S).1.toNat = rto S.toNat (2 ^ (compress S).2) ∧ 0 < (compress S).1.toNat ∧
      (compress S).1.toNat < 2 ^ 63 ∧
      ((compress S).2 = 0 ∧ S.toNat < 2 ^ 63 ∨ 1 ≤ (compress S).2 ∧ 2 ^ 62 ≤ (compress S).1.toNat) := by
  unfold compress; dsimp only
  have e := U128.log2_eq S
  split
  · rename_i hL
    rw [e] at hL
    have h2 := @Nat.lt_log2_self S.toNat
    have hlt : S.toNat < 2 ^ 63 := Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by lia))
    have := U128.lo_toNat_of_lt S (Nat.lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide)))
    rw [Nat.pow_zero, rto_one, this]
    exact ⟨rfl, h0, hlt, Or.inl ⟨rfl, hlt⟩⟩
  · rename_i hL
    rw [e] at hL
    have hc := compress_big S.toNat (S.log2 - 62) (Nat.lt_of_not_le hL) (by rw [e]) h0
    rw [lo_shr S _ (Nat.lt_trans hc.2 (Nat.pow_lt_pow_right (by decide) (by decide)))]
    exact ⟨rfl, Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hc.1, hc.2,
      Or.inr ⟨by have := Nat.lt_of_not_le hL; lia, hc.1⟩⟩

/-- Normalise a nonzero significand `m < 2^62` to `[2^61, 2^62)`. -/
@[inline] def norm61 (m : UInt64) : UInt64 := m <<< (61 - log2U m)

theorem norm61_toNat (m : UInt64) (h0 : 0 < m.toNat) (h : m.toNat < 2 ^ 62) :
    (norm61 m).toNat = m.toNat * 2 ^ (61 - Nat.log2 m.toNat) ∧
      2 ^ 61 ≤ (norm61 m).toNat ∧ (norm61 m).toNat < 2 ^ 62 := by
  have hL := (Nat.log2_lt (Nat.ne_of_gt h0)).2 h
  have h1 := Nat.log2_self_le (Nat.ne_of_gt h0)
  have h2 := @Nat.lt_log2_self m.toNat
  have hs : (61 - log2U m) = (61 - Nat.log2 m.toNat).toUInt64 := by
    apply UInt64.toNat_inj.1
    rw [sub_toNat_of_le _ _ (by rw [toNat_log2U]; simp; lia), toNat_log2U,
      toNat_toUInt64_of_lt (by lia)]; rfl
  have lo : 2 ^ 61 ≤ m.toNat * 2 ^ (61 - Nat.log2 m.toNat) := by
    have := Nat.mul_le_mul_right (2 ^ (61 - Nat.log2 m.toNat)) h1
    rw [← Nat.pow_add, show Nat.log2 m.toNat + (61 - Nat.log2 m.toNat) = 61 by lia] at this
    exact this
  have hi : m.toNat * 2 ^ (61 - Nat.log2 m.toNat) < 2 ^ 62 := by
    have := Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos (61 - Nat.log2 m.toNat))
    rw [← Nat.pow_add, show Nat.log2 m.toNat + 1 + (61 - Nat.log2 m.toNat) = 62 by lia] at this
    exact this
  have e : (norm61 m).toNat = m.toNat * 2 ^ (61 - Nat.log2 m.toNat) := by
    unfold norm61; rw [hs, shl_toNat _ _ (by lia) (Nat.lt_trans hi (by decide))]
  exact ⟨e, e ▸ lo, e ▸ hi⟩

theorem fin_step (S : U128) (n d : Nat) (jb ja : Int) (hd : ja - jb = d)
    (hS : S.toNat = rto n (2 ^ d)) (h0 : 0 < S.toNat) (hex : S.toNat < 2 ^ 123 → n % 2 ^ d = 0) :
    (compress S).1.toNat = rtoAt n 1 (jb - (ja + ((compress S).2 : Nat))) ∧ 0 < (compress S).1.toNat ∧
      (compress S).1.toNat < 2 ^ 63 ∧
      (2 ^ 62 ≤ (compress S).1.toNat ∨
        (scale n 1 (jb - (ja + ((compress S).2 : Nat)))).1 %
          (scale n 1 (jb - (ja + ((compress S).2 : Nat)))).2 = 0) := by
  obtain ⟨hc, hc0, hc63, halt⟩ := compress_spec S h0
  generalize (compress S).1 = c at *
  generalize (compress S).2 = sh at *
  have e1 : (jb - (ja + (sh : Int))).toNat = 0 := by lia
  have e2 : (-(jb - (ja + (sh : Int)))).toNat = d + sh := by lia
  unfold rtoAt
  rw [scale_fst, scale_snd, e1, e2, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
  refine ⟨?_, hc0, hc63, ?_⟩
  · rcases halt with ⟨rfl, _⟩ | ⟨h1, _⟩
    · rw [hc, Nat.pow_zero, rto_one, hS, Nat.add_zero]
    · rw [hc, hS, rto_rto _ _ _ (Nat.two_pow_pos _) h1, Nat.pow_add]
  · rcases halt with ⟨rfl, h⟩ | ⟨_, h⟩
    · right; rw [Nat.add_zero]; exact hex (Nat.lt_trans h (Nat.pow_lt_pow_right (by decide) (by decide)))
    · exact Or.inl h

/-- Align and add the two terms; the one with the smaller exponent is shifted. -/
@[inline] def alignAdd (ps sz : Bool) (P Z : U128) (jp jz : Int) : U128 × Bool :=
  if jz ≤ jp then combine ps sz P (U128.shrSticky Z (jp - jz).toNat)
  else combine sz ps Z (U128.shrSticky P (jz - jp).toNat)

theorem alignAdd_spec (ps sz : Bool) (P Z : U128) (jp jz : Int)
    (hP1 : 2 ^ 124 ≤ P.toNat) (hP2 : P.toNat < 2 ^ 126) (hZ1 : 2 ^ 124 ≤ Z.toNat)
    (hZ2 : Z.toNat < 2 ^ 126) (hPd : P.toNat % 2 ^ 10 = 0) (hZd : Z.toNat % 2 ^ 10 = 0) (N : Int)
    (hN : N = sgnI ps * ((P.toNat * 2 ^ (jp - min jp jz).toNat : Nat) : Int) +
      sgnI sz * ((Z.toNat * 2 ^ (jz - min jp jz).toNat : Nat) : Int)) :
    ((alignAdd ps sz P Z jp jz).1.toNat = 0 ↔ N = 0) ∧
      (N ≠ 0 → (alignAdd ps sz P Z jp jz).2 = decide (N < 0) ∧
        (alignAdd ps sz P Z jp jz).1.toNat = rto N.natAbs (2 ^ (max jp jz - min jp jz).toNat) ∧
        ((alignAdd ps sz P Z jp jz).1.toNat < 2 ^ 123 →
          N.natAbs % 2 ^ (max jp jz - min jp jz).toNat = 0)) := by
  have ev : ∀ x : Nat, x % 2 ^ 10 = 0 → x % 2 = 0 := fun x h => by lia
  unfold alignAdd
  split
  · rename_i h
    have e0 : (jz - min jp jz).toNat = 0 := by lia
    have e1 : (jp - min jp jz).toNat = (jp - jz).toNat := by lia
    have e2 : (max jp jz - min jp jz).toNat = (jp - jz).toNat := by lia
    rw [e0, Nat.pow_zero, Nat.mul_one, e1] at hN
    rw [e2]
    obtain ⟨t1, t2, t3, -, t5⟩ := two_sum P Z ps sz (jp - jz).toNat hP1 hP2 hZ1 hZ2 hZd (ev _ hPd) N hN
    exact ⟨t2, fun h => ⟨t3 h, t1, t5⟩⟩
  · rename_i h
    have e0 : (jp - min jp jz).toNat = 0 := by lia
    have e1 : (jz - min jp jz).toNat = (jz - jp).toNat := by lia
    have e2 : (max jp jz - min jp jz).toNat = (jz - jp).toNat := by lia
    rw [e0, Nat.pow_zero, Nat.mul_one, e1, Int.add_comm] at hN
    rw [e2]
    obtain ⟨t1, t2, t3, -, t5⟩ := two_sum Z P sz ps (jz - jp).toNat hZ1 hZ2 hP1 hP2 hPd (ev _ hZd) N hN
    exact ⟨t2, fun h => ⟨t3 h, t1, t5⟩⟩

theorem fma_N (ps sz : Bool) (mx my mz Lx Ly Lz : Nat) (qx qy qz jp jz : Int)
    (hLx : Lx ≤ 62) (hLy : Ly ≤ 62) (hLz : Lz ≤ 61)
    (hjp : jp = qx + qy + ((Lx + Ly : Nat) : Int) - 124) (hjz : jz = qz + (Lz : Int) - 125) :
    sgnI ps * ((mx * 2 ^ (62 - Lx) * (my * 2 ^ (62 - Ly)) * 2 ^ (jp - min jp jz).toNat : Nat) : Int) +
      sgnI sz * ((mz * 2 ^ (61 - Lz) * 2 ^ 64 * 2 ^ (jz - min jp jz).toNat : Nat) : Int) =
    ((if ps then -1 else 1) * ((mx * my : Nat) : Int) * 2 ^ (qx + qy - min (qx + qy) qz).toNat +
      (if sz then -(mz : Int) else mz) * 2 ^ (qz - min (qx + qy) qz).toNat) *
        2 ^ (min (qx + qy) qz - min jp jz).toNat := by
  have a1 : (62 - Lx) + (62 - Ly) + (jp - min jp jz).toNat =
      (qx + qy - min (qx + qy) qz).toNat + (min (qx + qy) qz - min jp jz).toNat := by lia
  have a2 : (61 - Lz) + 64 + (jz - min jp jz).toNat =
      (qz - min (qx + qy) qz).toNat + (min (qx + qy) qz - min jp jz).toNat := by lia
  have b1 : mx * 2 ^ (62 - Lx) * (my * 2 ^ (62 - Ly)) * 2 ^ (jp - min jp jz).toNat =
      mx * my * 2 ^ (qx + qy - min (qx + qy) qz).toNat * 2 ^ (min (qx + qy) qz - min jp jz).toNat := by
    rw [Nat.mul_assoc (mx * my), ← Nat.pow_add, ← a1, Nat.pow_add, Nat.pow_add]
    grind
  have b2 : mz * 2 ^ (61 - Lz) * 2 ^ 64 * 2 ^ (jz - min jp jz).toNat =
      mz * 2 ^ (qz - min (qx + qy) qz).toNat * 2 ^ (min (qx + qy) qz - min jp jz).toNat := by
    have : 2 ^ (61 - Lz) * 2 ^ 64 * 2 ^ (jz - min jp jz).toNat =
        2 ^ (qz - min (qx + qy) qz).toNat * 2 ^ (min (qx + qy) qz - min jp jz).toNat := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, a2]
    rw [Nat.mul_assoc mz, Nat.mul_assoc mz, this, Nat.mul_assoc]
  rw [b1, b2]
  push_cast
  generalize (2 : Int) ^ (qx + qy - min (qx + qy) qz).toNat = u
  generalize (2 : Int) ^ (qz - min (qx + qy) qz).toNat = v
  generalize (2 : Int) ^ (min (qx + qy) qz - min jp jz).toNat = w
  cases ps <;> cases sz <;> simp only [sgnI] <;> grind

/-- `compress` with no `U128`-valued branch (`compressF_eq`); a shift of
`0` leaves the value unchanged. -/
@[inline] def compressF (S : U128) : UInt64 × Nat :=
  let sh := S.log2 - 62
  ((U128.shrStickyF S sh).lo, sh)

theorem compressF_eq (S : U128) : compressF S = compress S := by
  unfold compressF compress
  simp only [U128.shrStickyF_eq]
  split
  · rename_i h
    rw [show S.log2 - 62 = 0 by lia]
    unfold U128.shrSticky U128.shr U128.lowNZ
    simp [U128.oddify_eq]
  · rfl

/-- `alignAdd` with no `U128`-valued branch (`alignAddF_eq`): the operands
are selected field by field and all three of the sum and the two
differences are formed. -/
@[inline] def alignAddF (ps sz : Bool) (P Z : U128) (jp jz : Int) : U128 × Bool :=
  let c := decide (jz ≤ jp)
  let A : U128 := ⟨if c then P.hi else Z.hi, if c then P.lo else Z.lo⟩
  let B : U128 := ⟨if c then Z.hi else P.hi, if c then Z.lo else P.lo⟩
  let σA := if c then ps else sz
  let σB := if c then sz else ps
  let B' := U128.shrStickyF B (if c then (jp - jz).toNat else (jz - jp).toNat)
  let same := σA == σB
  let le := U128.ble B' A
  let s := U128.add A B'
  let d1 := U128.sub A B'
  let d2 := U128.sub B' A
  (⟨if same then s.hi else if le then d1.hi else d2.hi, if same then s.lo else if le then d1.lo else d2.lo⟩,
    if same || le then σA else σB)

theorem alignAddF_eq (ps sz : Bool) (P Z : U128) (jp jz : Int) :
    alignAddF ps sz P Z jp jz = alignAdd ps sz P Z jp jz := by
  unfold alignAddF alignAdd combine
  by_cases h : jz ≤ jp
  · simp only [h, decide_true, ite_true, U128.shrStickyF_eq]
    by_cases h1 : (ps == sz) = true
    · simp [h1]
    · by_cases h2 : U128.ble (U128.shrSticky Z (jp - jz).toNat) P = true <;> simp [h1, h2]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, U128.shrStickyF_eq]
    by_cases h1 : (sz == ps) = true
    · simp [h1]
    · by_cases h2 : U128.ble (U128.shrSticky P (jz - jp).toNat) Z = true <;> simp [h1, h2]

theorem U128.eta (v : U128) : U128.mk v.hi v.lo = v := rfl

/-- The end of the main path: the sum `(-1)^neg · ⟨hi, lo⟩ · 2^j` compressed
and rounded with the choices `t`, `et`, `fl` (`roundCoreWith`); `den`: raise
the denormal flag. -/
@[inline] def fmaTailW (C : Consts) (t : Tininess) (et : Bool) (fl : Option Flags) (rm : RoundingMode)
    (neg : Bool) (hi lo : UInt64) (j : Int) (den : Bool) : UInt64 × Flags :=
  if hi == 0 && lo == 0 then
    ((if rm == .down then C.signBit else 0), ({} : Flags) ||| { denormal := den })
  else
    let cs := compressF ⟨hi, lo⟩
    let r := roundCoreWith C t et fl rm neg cs.1 (j + (cs.2 : Int))
    (r.1, r.2 ||| { denormal := den })

/-- The main path of `x · y + z` for finite nonzero operands, ending in
`tail` (an instance of `fmaTailW`: a separate function with scalar
arguments in the x86 instance, so that the sum is never allocated as a
`U128`); `dn`: raise the denormal flag for a subnormal operand. -/
@[inline] def fmaFinWith (C : Consts) (tail : Bool → UInt64 → UInt64 → Int → Bool → UInt64 × Flags)
    (dn : Bool) (ux uy uz : UInt64) : UInt64 × Flags :=
  let bex := bexpU C ux
  let frx := fracU C ux
  let bey := bexpU C uy
  let fry := fracU C uy
  let bez := bexpU C uz
  let frz := fracU C uz
  let mx := sigU C bex frx
  let my := sigU C bey fry
  let mz := sigU C bez frz
  let P := U128.mul64 (norm62 mx) (norm62 my)
  let Z : U128 := ⟨norm61 mz, 0⟩
  let jp : Int := qexpU C bex + qexpU C bey + (((log2U mx).toNat + (log2U my).toNat : Nat) : Int) - 124
  let jz : Int := qexpU C bez + ((log2U mz).toNat : Int) - 125
  let R := alignAddF (signU C ux != signU C uy) (signU C uz) P Z jp jz
  tail R.2 R.1.hi R.1.lo (max jp jz) (dn && (bex == 0 || bey == 0 || bez == 0))

/-- Fused multiply-add `x · y + z` of finite nonzero operands, rounding with
the choices `t`, `et`, `fl`; `dn`: raise the denormal flag for a subnormal
operand. -/
@[inline] def fmaFinW (C : Consts) (t : Tininess) (et : Bool) (fl : Option Flags) (dn : Bool)
    (rm : RoundingMode) (ux uy uz : UInt64) : UInt64 × Flags :=
  fmaFinWith C (fmaTailW C t et fl rm) dn ux uy uz

/-- Fused multiply-add `x · y + z` under the policy `P` on encodings in
`UInt64`: the kernel for finite nonzero operands that input flushing leaves
alone, the reference `Ref.fma P` otherwise. -/
@[inline] def fmaUP (P : Policy) (f : Format) (C : Consts) (rm : RoundingMode) (ux uy uz : UInt64) :
    UInt64 × Flags :=
  if fastGuard3 P f C ux uy uz then
    fmaFinW C P.tininess P.exactTinyUnderflow (P.flushOutput f) P.denormalOperand rm ux uy uz
  else
    let r := Ref.fma P f rm (BitVec.ofNat _ ux.toNat) (BitVec.ofNat _ uy.toNat) (BitVec.ofNat _ uz.toNat)
    (r.1.toNat.toUInt64, r.2)

/-! ## Correctness -/

section
variable {f : Format}

theorem denormalFlag_three (a b c : Bits f) :
    Spec.denormalFlag f [a, b, c] = { denormal := a.isSubnormal || b.isSubnormal || c.isSubnormal } := by
  simp [Spec.denormalFlag, Bool.or_assoc]

theorem isInf_finite (s : Bool) (be m : Nat) : (Value.finite s be m : Value f).isInf = false := by
  simp [Value.isInf]

/-- An exact compression can have any number of bits, under any policy. -/
theorem roundBitsP_exact (P : Policy) (f : Format) (rm : RoundingMode) (neg : Bool) (n d c : Nat)
    (k j : Int) (hd : 0 < d) (h : (scale n d (k - j)).1 = c * (scale n d (k - j)).2) :
    roundBitsP P f rm neg n d k = roundBitsP P f rm neg c 1 j := by
  rw [roundBitsP_eq P f rm neg n d k hd, roundBitsP_eq P f rm neg c 1 j Nat.one_pos,
    val_of_exact neg n d c k j hd h]

/-- The exact `x · y + z` of the fields of `x`, `y`, `z` as `s · 2^k`, as
`Ref.fma` forms it for finite operands. -/
def fmaExact (f : Format) (x y z : Bits f) : Int × Int :=
  let vx : Value f := .finite x.sign x.bexp x.frac
  let vy : Value f := .finite y.sign y.bexp y.frac
  let vz : Value f := .finite z.sign z.bexp z.frac
  let p : Int := (if x.sign != y.sign then -1 else 1) * ((vx.sig * vy.sig : Nat) : Int)
  let kp := vx.qexp + vy.qexp
  let k := min kp vz.qexp
  (p * 2 ^ (kp - k).toNat + sint f vz * 2 ^ (vz.qexp - k).toNat, k)

/-- The fast fused multiply-add, for finite nonzero operands, as `Ref`
rounds the exact result under the policy `P`. -/
theorem fmaFinW_spec (P : Policy) (dn : Bool) (hf : Good f) (rm : RoundingMode) (x y z : Bits f)
    (hnzx : x.bexp ≠ 0 ∨ x.frac ≠ 0) (hnzy : y.bexp ≠ 0 ∨ y.frac ≠ 0)
    (hnzz : z.bexp ≠ 0 ∨ z.frac ≠ 0) :
    (BitVec.ofNat f.width (fmaFinW (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) dn
        rm x.toNat.toUInt64 y.toNat.toUInt64 z.toNat.toUInt64).1.toNat,
      (fmaFinW (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) dn
        rm x.toNat.toUInt64 y.toNat.toUInt64 z.toNat.toUInt64).2) =
    ((finiteIntP P f rm (fmaExact f x y z).1 (fmaExact f x y z).2 (rm == .down)).1,
      (finiteIntP P f rm (fmaExact f x y z).1 (fmaExact f x y z).2 (rm == .down)).2 |||
        { denormal := dn && ((x.bexp == 0 && x.frac != 0) || (y.bexp == 0 && y.frac != 0) ||
          (z.bexp == 0 && z.frac != 0)) }) := by
  unfold fmaFinW fmaFinWith fmaTailW fmaExact
  simp only [alignAddF_eq, compressF_eq, U128.eta, subn_eq hf x hnzx, subn_eq hf y hnzy,
    subn_eq hf z hnzz]
  have hmx := sigU_toNat hf x x.sign
  have hmy := sigU_toNat hf y y.sign
  have hmz := sigU_toNat hf z z.sign
  have hmxl := sigU_lt hf x
  have hmyl := sigU_lt hf y
  have hmzl := sigU_lt hf z
  have hqx := qexpU_eq hf x x.sign
  have hqy := qexpU_eq hf y y.sign
  have hqz := qexpU_eq hf z z.sign
  have hp53 : 2 ^ f.p ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hf.p53
  dsimp only [sint]
  rw [show (Value.finite z.sign z.bexp z.frac : Value f).sign = z.sign from rfl]
  rw [← hmx, ← hmy, ← hmz, ← hqx, ← hqy, ← hqz, signU_eq hf, signU_eq hf, signU_eq hf]
  generalize sigU (Consts.of f) (bexpU (Consts.of f) x.toNat.toUInt64)
    (fracU (Consts.of f) x.toNat.toUInt64) = mx at hmx hmxl ⊢
  generalize sigU (Consts.of f) (bexpU (Consts.of f) y.toNat.toUInt64)
    (fracU (Consts.of f) y.toNat.toUInt64) = my at hmy hmyl ⊢
  generalize sigU (Consts.of f) (bexpU (Consts.of f) z.toNat.toUInt64)
    (fracU (Consts.of f) z.toNat.toUInt64) = mz at hmz hmzl ⊢
  have hx0 : 0 < mx.toNat := hmx ▸ sig_pos_of_nz _ _ _ hnzx
  have hy0 : 0 < my.toNat := hmy ▸ sig_pos_of_nz _ _ _ hnzy
  have hz0 : 0 < mz.toNat := hmz ▸ sig_pos_of_nz _ _ _ hnzz
  have hLx := (Nat.log2_lt (Nat.ne_of_gt hx0)).2 (Nat.lt_of_lt_of_le hmxl hp53)
  have hLy := (Nat.log2_lt (Nat.ne_of_gt hy0)).2 (Nat.lt_of_lt_of_le hmyl hp53)
  have hLz := (Nat.log2_lt (Nat.ne_of_gt hz0)).2 (Nat.lt_of_lt_of_le hmzl hp53)
  obtain ⟨nx, nx1, nx2, -⟩ := norm62_toNat mx hx0 (by lia)
  obtain ⟨ny, ny1, ny2, -⟩ := norm62_toNat my hy0 (by lia)
  obtain ⟨nz, nz1, nz2⟩ := norm61_toNat mz hz0 (by lia)
  have hP := U128.mul64_toNat (norm62 mx) (norm62 my)
  have hPlo : 2 ^ 124 ≤ (U128.mul64 (norm62 mx) (norm62 my)).toNat := by
    rw [hP]; have := Nat.mul_le_mul nx1 ny1; exact Nat.le_trans (by decide) this
  have hPhi : (U128.mul64 (norm62 mx) (norm62 my)).toNat < 2 ^ 126 := by
    rw [hP]
    have := Nat.mul_lt_mul_of_lt_of_le nx2 (Nat.le_of_lt ny2) (by lia)
    exact Nat.lt_of_lt_of_le this (by decide)
  have hPd : (U128.mul64 (norm62 mx) (norm62 my)).toNat % 2 ^ 10 = 0 := by
    rw [hP, nx]
    apply Nat.mod_eq_zero_of_dvd
    exact Nat.dvd_trans (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by lia : 10 ≤ 62 - Nat.log2 mx.toNat))
      (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
  have hZ : (U128.mk (norm61 mz) 0).toNat = mz.toNat * 2 ^ (61 - Nat.log2 mz.toNat) * 2 ^ 64 := by
    rw [U128.toNat_mk, nz, UInt64.toNat_zero, Nat.add_zero]
  have hZlo : 2 ^ 124 ≤ (U128.mk (norm61 mz) 0).toNat := by
    rw [U128.toNat_mk, UInt64.toNat_zero, Nat.add_zero]
    exact Nat.le_trans (by decide) (Nat.mul_le_mul_right (2 ^ 64) nz1)
  have hZhi : (U128.mk (norm61 mz) 0).toNat < 2 ^ 126 := by
    rw [U128.toNat_mk, UInt64.toNat_zero, Nat.add_zero]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right nz2 (Nat.two_pow_pos 64)) (by decide)
  have hZd : (U128.mk (norm61 mz) 0).toNat % 2 ^ 10 = 0 := by
    rw [U128.toNat_mk, UInt64.toNat_zero, Nat.add_zero]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by decide : 10 ≤ 64))
      (Nat.dvd_mul_left _ _))
  simp only [toNat_log2U]
  generalize ({ denormal := dn && ((x.bexp == 0 && x.frac != 0) || (y.bexp == 0 && y.frac != 0) ||
    (z.bexp == 0 && z.frac != 0)) } : Flags) = dnf
  generalize qexpU (Consts.of f) (bexpU (Consts.of f) x.toNat.toUInt64) = qx
  generalize qexpU (Consts.of f) (bexpU (Consts.of f) y.toNat.toUInt64) = qy
  generalize qexpU (Consts.of f) (bexpU (Consts.of f) z.toNat.toUInt64) = qz
  have hNs := fma_N (x.sign != y.sign) z.sign mx.toNat my.toNat mz.toNat (Nat.log2 mx.toNat)
    (Nat.log2 my.toNat) (Nat.log2 mz.toNat) qx qy qz _ _ (by lia) (by lia) (by lia) rfl rfl
  have hA := alignAdd_spec (x.sign != y.sign) z.sign (U128.mul64 (norm62 mx) (norm62 my))
    ⟨norm61 mz, 0⟩ (qx + qy + ((Nat.log2 mx.toNat + Nat.log2 my.toNat : Nat) : Int) - 124)
    (qz + ((Nat.log2 mz.toNat : Nat) : Int) - 125) hPlo hPhi hZlo hZhi hPd hZd _ (by rw [hP, nx, ny, hZ])
  simp only [U128.isZero_eq]
  have hjb : Min.min (qx + qy + ((Nat.log2 mx.toNat + Nat.log2 my.toNat : Nat) : Int) - 124)
      (qz + ((Nat.log2 mz.toNat : Nat) : Int) - 125) ≤ Min.min (qx + qy) qz := by lia
  generalize hjp : qx + qy + ((Nat.log2 mx.toNat + Nat.log2 my.toNat : Nat) : Int) - 124 = jp
    at hNs hA hjb ⊢
  generalize hjz : qz + ((Nat.log2 mz.toNat : Nat) : Int) - 125 = jz at hNs hA hjb ⊢
  generalize alignAdd (x.sign != y.sign) z.sign (U128.mul64 (norm62 mx) (norm62 my)) ⟨norm61 mz, 0⟩
    jp jz = R at hA ⊢
  generalize Min.min (qx + qy) qz = k at hNs hjb ⊢
  generalize ((if (x.sign != y.sign) = true then -1 else 1) * ((mx.toNat * my.toNat : Nat) : Int) *
    2 ^ (qx + qy - k).toNat + (if z.sign = true then -(mz.toNat : Int) else mz.toNat) *
      2 ^ (qz - k).toNat) = s at hNs ⊢
  rw [hNs] at hA
  have hw : (0 : Int) < 2 ^ (k - Min.min jp jz).toNat := Int.pow_pos (by decide)
  unfold finiteIntP
  by_cases hR : R.1.toNat = 0
  · have hs0 : s = 0 := by
      have := hA.1.1 hR
      rcases Int.mul_eq_zero.1 this with h | h
      · exact h
      · lia
    rw [ite_eq_left (by simp [hR]), ite_eq_left hs0]
    have hzb : BitVec.ofNat f.width (if (rm == .down) = true then (Consts.of f).signBit else 0).toNat =
        encode (Value.zero (rm == .down) : Value f) := by
      rw [sgn_toNat hf, Value.zero, encode_eq_encodeFields, encodeFields, ofFields_eq]; simp
    rw [hzb]
  · rw [ite_eq_right (by simp [hR])]
    have hN0 : s * 2 ^ (k - Min.min jp jz).toNat ≠ 0 := fun h => hR (hA.1.2 h)
    have hs0 : s ≠ 0 := fun h => hN0 (by rw [h, Int.zero_mul])
    rw [ite_eq_right hs0]
    obtain ⟨hsg, hrto, hex⟩ := hA.2 hN0
    obtain ⟨hc, hc0, hc63, halt⟩ :=
      fin_step R.1 _ _ (Min.min jp jz) (Max.max jp jz) (by lia) hrto (by lia) hex
    have hcore := roundCoreWith_eqP P f hf rm R.2 (compress R.1).1
      (Max.max jp jz + ((compress R.1).2 : Int)) hc0 hc63
    rw [← roundBitsP_of_rto P f rm R.2 _ 1 _ (Min.min jp jz) _ Nat.one_pos (by have := hf.p3; lia) hc
      (halt.imp_left fun h => Nat.le_trans (Nat.pow_le_pow_right (by decide)
        (by have := hf.p53; lia)) h)] at hcore
    have hneg : (s * 2 ^ (k - Min.min jp jz).toNat < 0) ↔ s < 0 :=
      ⟨fun h => by
        false_or_by_contra
        exact absurd h (Int.not_lt.2 (Int.mul_nonneg (by lia) (Int.le_of_lt hw))),
       fun h => Int.mul_neg_of_neg_of_pos h hw⟩
    rw [hsg, decide_eq_decide.2 hneg] at hcore ⊢
    have hround : roundBitsP P f rm (decide (s < 0)) s.natAbs 1 k =
        roundBitsP P f rm (decide (s < 0)) (s * 2 ^ (k - Min.min jp jz).toNat).natAbs 1
          (Min.min jp jz) := by
      rw [roundBitsP_exact P f rm _ s.natAbs 1 (s * 2 ^ (k - Min.min jp jz).toNat).natAbs k
        (Min.min jp jz) Nat.one_pos (by
        rw [scale_fst, scale_snd, Int.natAbs_mul, Int.natAbs_pow,
          show (-(k - Min.min jp jz)).toNat = 0 by lia, Nat.pow_zero, Nat.mul_one,
          show Int.natAbs 2 = 2 from rfl])]
    rw [hround, ← hcore]

/-- The policy's denormal flag of three finite operands, from the fields. -/
private theorem denormalFlag_finite3 (P : Policy) {x y z : Bits f} {sx sy sz : Bool}
    (hdx : decode x = .finite sx x.bexp x.frac) (hdy : decode y = .finite sy y.bexp y.frac)
    (hdz : decode z = .finite sz z.bexp z.frac) :
    P.denormalFlag f [x, y, z] =
      { denormal := P.denormalOperand && ((x.bexp == 0 && x.frac != 0) || (y.bexp == 0 && y.frac != 0) ||
        (z.bexp == 0 && z.frac != 0)) } := by
  unfold Policy.denormalFlag
  cases P.denormalOperand
  · rfl
  · simp [denormalFlag_three, isSubnormal_of_finite hdx, isSubnormal_of_finite hdy,
      isSubnormal_of_finite hdz]

/-- **Fused multiply-add under any policy with lawful NaN rules**: `fmaUP`
is `Ref.fma P`. -/
theorem fmaUP_eq (P : Policy) (hN : P.nan.Lawful) (hf : Good f) (rm : RoundingMode) (x y z : Bits f) :
    (BitVec.ofNat f.width
        (fmaUP P f (Consts.of f) rm x.toNat.toUInt64 y.toNat.toUInt64 z.toNat.toUInt64).1.toNat,
      (fmaUP P f (Consts.of f) rm x.toNat.toUInt64 y.toNat.toUInt64 z.toNat.toUInt64).2) =
      Ref.fma P f rm x y z := by
  unfold fmaUP
  by_cases hg : fastGuard3 P f (Consts.of f) x.toNat.toUInt64 y.toNat.toUInt64 z.toNat.toUInt64 = true
  · rw [ite_eq_left hg]
    have h := hg
    simp only [fastGuard3, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩ := h
    obtain ⟨hdx, -, hnzx⟩ := finNZ_spec hf x h1
    obtain ⟨hdy, -, hnzy⟩ := finNZ_spec hf y h2
    obtain ⟨hdz, -, hnzz⟩ := finNZ_spec hf z h3
    rw [fmaFinW_spec P P.denormalOperand hf rm x y z hnzx hnzy hnzz]
    unfold Ref.fma
    rw [unpack3_keep P _ x y z (keep_of_unflushed P hf x h4) (keep_of_unflushed P hf y h5)
      (keep_of_unflushed P hf z h6)]
    rw [hN.nan3_none x y z (isNaN_of_finite hdx) (isNaN_of_finite hdy) (isNaN_of_finite hdz),
      denormalFlag_finite3 P hdx hdy hdz, hdx, hdy, hdz]
    simp only [isInf_finite, isZero_finite_nz hnzx, isZero_finite_nz hnzy, Bool.and_false,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hp0 : ((if (x.sign != y.sign) = true then -1 else 1) *
        (((Value.finite x.sign x.bexp x.frac : Value f).sig *
          (Value.finite y.sign y.bexp y.frac : Value f).sig : Nat) : Int)) ≠ 0 := by
      have := sig_pos_of_nz (f := f) x.sign _ _ hnzx
      have := sig_pos_of_nz (f := f) y.sign _ _ hnzy
      have : ((Value.finite x.sign x.bexp x.frac : Value f).sig *
          (Value.finite y.sign y.bexp y.frac : Value f).sig : Nat) ≠ 0 :=
        Nat.mul_ne_zero (by lia) (by lia)
      split <;> lia
    rw [show (Value.finite x.sign x.bexp x.frac : Value f).sign = x.sign from rfl,
      show (Value.finite y.sign y.bexp y.frac : Value f).sign = y.sign from rfl]
    simp only [hp0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rw [ite_eq_right hg]
    simp [toU_toNat hf]
end

end Fast
end IEEEFloat
