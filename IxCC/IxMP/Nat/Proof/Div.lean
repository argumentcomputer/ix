import IxMP.Nat.Div
import IxMP.Nat.Proof.DivSmall
import IxMP.Nat.Proof.Div22
import IxMP.Mpn.Proof.DivN

/-!
# Division of naturals is Lean's `/` and `%` (`IxMP.Nat.Proof.Div`)

`div_mod_ok`: `IxMP.Spec.DivModOk x.toNat y.toNat (div x y).toNat (mod x y).toNat` for all `x`, `y`
(the divisor `0` included); hence `toNat_div` (`= x.toNat / y.toNat`) and `toNat_mod`
(`= x.toNat % y.toNat`).

The long division (`divModCore_spec`): with `s = clz` of the divisor's top limb, `P = 2^s`, the
working array holds `Q` above `R` with `Q (B P) + R = A P` and `R < B P`, so `Q B + R / P = A` and
`R / P < B` (`div_scaled`). The steps: the shifted divisor has `b.size` limbs (its carry limb is `0`)
with top limb `v ≥ 2^63`, built in the code by word operations from `b`'s top two limbs
(`limbAt_lshiftPush`); the shifted numerator's top `b.size` limbs are below the shifted divisor;
`IxMP.Mpn.divLoop_post` does the rest (`divN_ok`).

Two limbs by two limbs (`toNat_div22`, `toNat_mod22`): whatever the estimate, an accepted check gives
`q y + r = x` with `r < y` (`IxMP.Nat.Proof.Div22`), and a refused one runs the long division.
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

/-! ## The limbs of a left shift -/

theorem lshiftLoop_limbs (a : Array UInt64) (s : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64), a.size - i = k → dst.size = i →
      (∀ j, j < i → limbAt (Mpn.lshiftLoop dst a s i c) j = limbAt dst j) ∧
      (∀ j, i ≤ j → j < a.size → limbAt (Mpn.lshiftLoop dst a s i c) j =
        (limbAt a j <<< s) + (if j = i then c else (limbAt a (j - 1) >>> 1) >>> (63 - s))) := by
  intro k
  induction k with
  | zero =>
    intro dst i c hk hd
    rw [Mpn.lshiftLoop, dite_eq_right (show ¬ i < a.size by omega)]
    refine ⟨fun j hj => ?_, fun j hj1 hj2 => by omega⟩
    rw [limbAt_push, ite_eq_right (show ¬ j = dst.size by omega)]
  | succ k ih =>
    intro dst i c hk hd
    have hin : i < a.size := by omega
    rw [Mpn.lshiftLoop_step dst a s i c hin]
    obtain ⟨hf, hl⟩ := ih (dst.push (((a[i]'hin) <<< s) + c)) (i + 1)
      (((a[i]'hin) >>> 1) >>> (63 - s)) (by omega) (by rw [Array.size_push, hd])
    refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
    · rw [hf j (by omega), limbAt_push, ite_eq_right (show ¬ j = dst.size by omega)]
    · by_cases hji : j = i
      · rw [hji, hf i (by omega), limbAt_push, ite_eq_left (show i = dst.size by omega),
          ite_eq_left rfl, limbAt_of_lt hin]
      · rw [hl j (by omega) hj2, ite_eq_right hji]
        by_cases hj1 : j = i + 1
        · rw [ite_eq_left hj1, hj1, show i + 1 - 1 = i by omega, limbAt_of_lt hin]
        · rw [ite_eq_right hj1]

/-- **A limb of `lshiftPush`** above the lowest: the limb shifted, plus the bits shifted out of the
limb below. -/
theorem limbAt_lshiftPush (a : Array UInt64) (s : UInt64) (j : Nat) (hj : j < a.size)
    (hj0 : 0 < j) :
    limbAt (Mpn.lshiftPush a s) j =
      (limbAt a j <<< s) + ((limbAt a (j - 1) >>> 1) >>> (63 - s)) := by
  have h := (lshiftLoop_limbs a s a.size (Array.emptyWithCapacity (a.size + 1)) 0 0
    (Nat.sub_zero _) (Mpn.size_emptyWithCapacity _)).2 j (Nat.zero_le _) hj
  rw [ite_eq_right (show ¬ j = 0 by omega)] at h
  exact h

/-! ## The long division

Cutting an array (`popTo`, `popTo_spec`) is in `IxMP.Nat.Basic`, shared with `IxMP.Nat.MulFast`. -/

/-- **The long division divides**, before unnormalizing: for `2 ≤ b.size ≤ a.size` and a canonical
`b`, with `P = 2^(clz of b's top limb)`, the result has `a.size + 1` limbs, and its limbs
`[b.size, a.size + 1)` (`Q`) and `[0, b.size)` (`R`) satisfy `Q (B P) + R = A P` and `R < B P`. -/
theorem divModCore_spec (a b : Array UInt64) (h2 : 2 ≤ b.size) (hab : b.size ≤ a.size)
    (hc : Canonical b.toList) :
    (divModCore a b).size = a.size + 1 ∧
    natOfWindow (divModCore a b) b.size (a.size + 1 - b.size) *
        (natOfLimbs b.toList * 2 ^ (IxMP.Word.clz (limbAt b (b.size - 1))).toNat) +
      natOfWindow (divModCore a b) 0 b.size =
      natOfLimbs a.toList * 2 ^ (IxMP.Word.clz (limbAt b (b.size - 1))).toNat ∧
    natOfWindow (divModCore a b) 0 b.size <
      natOfLimbs b.toList * 2 ^ (IxMP.Word.clz (limbAt b (b.size - 1))).toNat := by
  have hb1 : b.size - 1 < b.size := by omega
  have hb2 : b.size - 2 < b.size := by omega
  have htop : limbAt b (b.size - 1) ≠ 0 := by
    rcases (canonical_toList_iff b).mp hc with h | h
    · omega
    · exact h
  have hBge := le_natOfLimbs_of_canonical b hc (by omega)
  have hBv := natOfLimbs_toList b
  have hAv := natOfLimbs_toList a
  have hAlt := natOfWindow_lt a 0 a.size
  have hBhi := natOfWindow_succ_high b 0 (b.size - 1)
  have hBlow := natOfWindow_lt b 0 (b.size - 1)
  rw [Nat.zero_add, Nat.sub_add_cancel (by omega : 1 ≤ b.size)] at hBhi
  unfold divModCore
  rw [dite_eq_left h2]
  dsimp only
  rw [← limbAt_of_lt hb1, ← limbAt_of_lt hb2]
  generalize ht : limbAt b (b.size - 1) = t at htop hBhi ⊢
  generalize ht2 : limbAt b (b.size - 2) = t2
  -- the shift `s` and the scale `2^s`
  have hT : t.toNat ≠ 0 := fun h => htop (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
  have hs : (IxMP.Word.clz t).toNat = 63 - Nat.log2 t.toNat := by
    rw [IxMP.Word.clz_toNat, ite_eq_right hT]
  have hL : Nat.log2 t.toNat < 64 := (Nat.log2_lt hT).mpr (UInt64.toNat_lt t)
  have hl1 := Nat.log2_self_le hT
  have hl2 := Nat.lt_log2_self (n := t.toNat)
  generalize IxMP.Word.clz t = s at hs ⊢
  have hS64 : s.toNat < 64 := by omega
  have hP0 : 0 < 2 ^ s.toNat := Nat.pow_pos (by decide)
  have htlo : 2 ^ 63 ≤ t.toNat * 2 ^ s.toNat := by
    have := Nat.mul_le_mul_right (2 ^ s.toNat) hl1
    rwa [← Nat.pow_add, show Nat.log2 t.toNat + s.toNat = 63 by omega] at this
  have hthi : (t.toNat + 1) * 2 ^ s.toNat ≤ 2 ^ 64 := by
    have := Nat.mul_le_mul_right (2 ^ s.toNat)
      (show t.toNat + 1 ≤ 2 ^ (Nat.log2 t.toNat + 1) by omega)
    rwa [← Nat.pow_add, show Nat.log2 t.toNat + 1 + s.toNat = 64 by omega] at this
  have hthi' : t.toNat * 2 ^ s.toNat + 2 ^ s.toNat ≤ 2 ^ 64 := by
    rw [Nat.add_mul, Nat.one_mul] at hthi
    exact hthi
  -- the shifted divisor: `b.size` limbs of value `B 2^s` (its carry limb is zero)
  obtain ⟨hbsz, hbval⟩ := Mpn.lshiftPush_spec b s hS64
  have hBn : natOfWindow b 0 b.size * 2 ^ s.toNat < (2 ^ 64) ^ b.size := by
    have h1 : natOfWindow b 0 b.size < (2 ^ 64) ^ (b.size - 1) * (t.toNat + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h3 := Nat.mul_lt_mul_of_pos_right h1 hP0
    have h4 : (2 ^ 64) ^ (b.size - 1) * (t.toNat + 1) * 2 ^ s.toNat ≤
        (2 ^ 64) ^ (b.size - 1) * 2 ^ 64 := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hthi
    have h5 : (2 ^ 64) ^ (b.size - 1) * 2 ^ 64 = (2 ^ 64) ^ b.size := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    omega
  have hzero : (limbAt (Mpn.lshiftPush b s) b.size).toNat = 0 := by
    have e := natOfWindow_succ_high (Mpn.lshiftPush b s) 0 b.size
    rw [hbval, Nat.zero_add] at e
    rcases Nat.eq_zero_or_pos (limbAt (Mpn.lshiftPush b s) b.size).toNat with h | h
    · exact h
    · have := Nat.le_mul_of_pos_right ((2 ^ 64) ^ b.size) h
      omega
  have hbnsz : (Mpn.lshiftPush b s).pop.size = b.size := by
    rw [Array.size_pop, hbsz]
    omega
  have hbnv : natOfWindow (Mpn.lshiftPush b s).pop 0 b.size =
      natOfWindow b 0 b.size * 2 ^ s.toNat := by
    have e := natOfWindow_succ_high (Mpn.lshiftPush b s) 0 b.size
    rw [hbval, Nat.zero_add, hzero, Nat.mul_zero, Nat.add_zero] at e
    rw [e]
    apply natOfWindow_congr
    intro i hi
    exact limbAt_pop _ _ (by rw [hbsz]; omega)
  -- its top limb is the `v` of the code, at least `2^63`
  have hvtop : limbAt (Mpn.lshiftPush b s).pop (b.size - 1) =
      (t <<< s) + ((t2 >>> 1) >>> (63 - s)) := by
    rw [limbAt_pop (Mpn.lshiftPush b s) (b.size - 1) (by rw [hbsz]; omega),
      limbAt_lshiftPush b s (b.size - 1) hb1 (by omega), ht,
      show b.size - 1 - 1 = b.size - 2 by omega, ht2]
  have hlo : t2.toNat / 2 ^ (64 - s.toNat) < 2 ^ s.toNat := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [Mpn.pow_split _ hS64]
    exact UInt64.toNat_lt t2
  have hv63 : 2 ^ 63 ≤
      (limbAt (Mpn.lshiftPush b s).pop ((Mpn.lshiftPush b s).pop.size - 1)).toNat := by
    rw [hbnsz, hvtop, UInt64.toNat_add, IxMP.Word.toNat_shl _ _ hS64, Mpn.toNat_shlOut _ _ hS64]
    generalize t2.toNat / 2 ^ (64 - s.toNat) = r at hlo ⊢
    rw [Nat.mod_eq_of_lt (show t.toNat * 2 ^ s.toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show t.toNat * 2 ^ s.toNat + r < 2 ^ 64 by omega)]
    omega
  -- the shifted numerator, and the top of it below the shifted divisor
  obtain ⟨hasz, haval⟩ := Mpn.lshiftPush_spec a s hS64
  have hpre : natOfWindow (Mpn.lshiftPush a s) (a.size + 1 - b.size) (Mpn.lshiftPush b s).pop.size <
      natOfWindow (Mpn.lshiftPush b s).pop 0 (Mpn.lshiftPush b s).pop.size := by
    rw [hbnsz, hbnv]
    have e := natOfWindow_add (Mpn.lshiftPush a s) 0 (a.size + 1 - b.size) b.size
    rw [show a.size + 1 - b.size + b.size = a.size + 1 by omega, haval, Nat.zero_add] at e
    have hA2 := Nat.mul_lt_mul_of_pos_right hAlt hP0
    have hpow : (2 ^ 64) ^ a.size =
        (2 ^ 64) ^ (a.size + 1 - b.size) * (2 ^ 64) ^ (b.size - 1) := by
      rw [← Nat.pow_add, show a.size + 1 - b.size + (b.size - 1) = a.size by omega]
    rw [hpow, Nat.mul_assoc] at hA2
    have h3 : (2 ^ 64) ^ (a.size + 1 - b.size) *
          natOfWindow (Mpn.lshiftPush a s) (a.size + 1 - b.size) b.size <
        (2 ^ 64) ^ (a.size + 1 - b.size) * ((2 ^ 64) ^ (b.size - 1) * 2 ^ s.toNat) := by
      omega
    have h4 := Nat.lt_of_mul_lt_mul_left h3
    have h5 := Nat.mul_le_mul_right (2 ^ s.toNat)
      (show (2 ^ 64) ^ (b.size - 1) ≤ natOfWindow b 0 b.size by rw [← hBv]; exact hBge)
    omega
  -- the digit loop
  have hdl := Mpn.divLoop_post (Mpn.lshiftPush b s).pop (by rw [hbnsz]; exact h2) hv63
    (a.size + 1 - b.size) (Mpn.lshiftPush a s) (by rw [hbnsz, hasz]; omega) hpre
  rw [hbnsz, hvtop] at hdl
  unfold Mpn.DivLoopPost at hdl
  rw [hbnsz, hbnv] at hdl
  obtain ⟨hs1, -, hv1, hlt1⟩ := hdl
  rw [show a.size + 1 - b.size + b.size = a.size + 1 by omega, haval] at hv1
  refine ⟨by rw [hs1, hasz], ?_, ?_⟩
  · rw [hBv, hAv]
    exact hv1
  · rw [hBv]
    exact hlt1

/-- Undoing the scale: the quotient of `A` by `B` is the quotient of `A P` by `B P`. -/
theorem natOfLimbs_drop_eq (a : Array UInt64) (n : Nat) :
    natOfLimbs (a.toList.drop n) = natOfWindow a n (a.size - n) := by
  rw [natOfWindow_eq_natOfLimbs, List.take_of_length_le]
  rw [List.length_drop, Array.length_toList]
  omega

/-- The value of `divLimbsN`: the limbs `[b.size, a.size + 1)` of the working array. -/
theorem natOfLimbs_divLimbsN (a b : Array UInt64) :
    natOfLimbs (divLimbsN a b).toList =
      natOfWindow (divModCore a b) b.size ((divModCore a b).size - b.size) := by
  unfold divLimbsN
  rw [toList_appendFrom _ _ _ _ rfl]
  show natOfLimbs ([] ++ (divModCore a b).toList.drop b.size) = _
  rw [List.nil_append, natOfLimbs_drop_eq]

/-- The value of `modLimbsN`: the limbs `[0, b.size)` of the working array, shifted back. -/
theorem natOfLimbs_modLimbsN (a b : Array UInt64) (h2 : 2 ≤ b.size) (hab : b.size ≤ a.size)
    (hc : Canonical b.toList) :
    natOfLimbs (modLimbsN a b).toList =
      natOfWindow (divModCore a b) 0 b.size / 2 ^ (IxMP.Word.clz (limbAt b (b.size - 1))).toNat := by
  have hsz := (divModCore_spec a b h2 hab hc).1
  have hb1 : b.size - 1 < b.size := by omega
  have hS64 : (IxMP.Word.clz (limbAt b (b.size - 1))).toNat < 64 := by
    rw [IxMP.Word.clz_toNat]
    split
    · rename_i h
      exfalso
      rcases (canonical_toList_iff b).mp hc with h' | h'
      · omega
      · exact h' (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
    · omega
  obtain ⟨hp1, hp2⟩ := popTo_spec b.size (divModCore a b).size (divModCore a b) rfl (by omega)
  unfold modLimbsN
  rw [dite_eq_left (show 0 < b.size by omega)]
  dsimp only
  rw [← limbAt_of_lt hb1]
  obtain ⟨hr1, hr2⟩ := Mpn.rshiftPush_spec (popTo (divModCore a b) b.size)
    (IxMP.Word.clz (limbAt b (b.size - 1))) hS64
  rw [natOfLimbs_toList, hr1, hr2, hp1]
  congr 1
  apply natOfWindow_congr
  intro i hi
  exact hp2 (0 + i) (by omega)

/-! ## Division with remainder -/

/-- The value of a one-limb natural. -/
theorem toNat_of_size_one (y : Natural) (h : y.limbs.size = 1) :
    y.toNat = (limbAt y.limbs 0).toNat := by
  unfold toNat
  have e : natOfWindow y.limbs 0 y.limbs.size = natOfWindow y.limbs 0 (0 + 1) :=
    congrArg (natOfWindow y.limbs 0) h
  rw [natOfLimbs_toList, e, natOfWindow_succ, natOfWindow_zero, Nat.mul_zero, Nat.add_zero]

/-- The zero built by `appendFrom` from the end of an array. -/
theorem toNat_zeroOf (a : Array UInt64) :
    (ofLimbs (appendFrom (Array.emptyWithCapacity 0) a a.size)).toNat = 0 := by
  rw [toNat_ofLimbs, toList_appendFrom _ _ _ _ rfl,
    List.drop_of_length_le (by rw [Array.length_toList]; omega), List.append_nil]
  rfl

/-- **The long division** (`divLimbsN`, `modLimbsN`) is Lean's division with remainder, for
`2 ≤ y.limbs.size ≤ x.limbs.size`. -/
theorem divN_ok (x y : Natural) (hy2 : 2 ≤ y.limbs.size) (hab : y.limbs.size ≤ x.limbs.size) :
    DivModOk x.toNat y.toNat (ofLimbs (divLimbsN x.limbs y.limbs)).toNat
      (ofLimbs (modLimbsN x.limbs y.limbs)).toNat := by
  have hyge := le_natOfLimbs_of_canonical y.limbs y.canonical (by omega)
  have hypos : 0 < y.toNat := by
    have : 0 < (2 ^ 64) ^ (y.limbs.size - 1) := Nat.pow_pos (by decide)
    unfold toNat
    omega
  obtain ⟨hsz, hval, hrem⟩ := divModCore_spec x.limbs y.limbs hy2 hab y.canonical
  have hP : 0 < 2 ^ (IxMP.Word.clz (limbAt y.limbs (y.limbs.size - 1))).toNat :=
    Nat.pow_pos (by decide)
  obtain ⟨e1, e2⟩ := div_scaled _ _ _ _ _ hP hval hrem
  right
  refine ⟨hypos, ?_, ?_⟩
  · rw [toNat_ofLimbs, toNat_ofLimbs, natOfLimbs_divLimbsN,
      natOfLimbs_modLimbsN x.limbs y.limbs hy2 hab y.canonical, hsz]
    exact e1
  · rw [toNat_ofLimbs, natOfLimbs_modLimbsN x.limbs y.limbs hy2 hab y.canonical]
    exact e2

/-! ## Two limbs by two limbs -/

/-- The value of a two-limb natural. -/
theorem toNat_limbs2 (x : Natural) (h : x.limbs.size = 2) :
    x.toNat = (x.limbs[0]'(by omega)).toNat + 2 ^ 64 * (x.limbs[1]'(by omega)).toNat := by
  unfold toNat
  rw [natOfLimbs_size2 x.limbs h, limbAt_of_lt (show 0 < x.limbs.size by omega),
    limbAt_of_lt (show 1 < x.limbs.size by omega)]

theorem toNat_push2 (u v : UInt64) :
    (ofLimbs (((Array.emptyWithCapacity 2).push u).push v)).toNat = u.toNat + 2 ^ 64 * v.toNat := by
  rw [toNat_ofLimbs, toList_push2, natOfLimbs_cons, natOfLimbs_cons, natOfLimbs_nil, Nat.mul_zero,
    Nat.add_zero]

/-- **`div22` is `x / y`** for `2 ≤ y.limbs.size ≤ x.limbs.size` (the check accepts or the long
division runs). -/
theorem toNat_div22 (x y : Natural) (hy2 : 2 ≤ y.limbs.size) (hab : y.limbs.size ≤ x.limbs.size) :
    (div22 x y).toNat = x.toNat / y.toNat := by
  have hN := (divModOk_iff.mp (divN_ok x y hy2 hab)).1
  unfold div22
  by_cases hx : x.limbs.size = 2
  · have hy : y.limbs.size = 2 := by omega
    rw [dite_eq_left hx, dite_eq_left hy]
    have ex := toNat_limbs2 x hx
    have ey := toNat_limbs2 y hy
    dsimp only
    generalize x.limbs[1]'(by omega) = x1 at ex ⊢
    generalize x.limbs[0]'(by omega) = x0 at ex ⊢
    generalize y.limbs[1]'(by omega) = y1 at ey ⊢
    generalize y.limbs[0]'(by omega) = y0 at ey ⊢
    generalize est22 x1 x0 y1 y0 = q
    generalize hp0 : IxMP.Word.mulWideLo q y0 = p0
    generalize hc0 : IxMP.Word.mulWideHi q y0 = c0
    generalize hm1 : IxMP.Word.mulWideLo q y1 = m1
    generalize hp2 : IxMP.Word.mulWideHi q y1 = p2
    generalize hp1 : IxMP.Word.addCarryLo m1 c0 0 = p1
    generalize hk : IxMP.Word.addCarryOut m1 c0 0 = k
    generalize hr0 : IxMP.Word.subBorrowLo x0 p0 0 = r0
    generalize hb0 : IxMP.Word.subBorrowOut x0 p0 0 = b0
    generalize hr1 : IxMP.Word.subBorrowLo x1 p1 b0 = r1
    generalize hb1 : IxMP.Word.subBorrowOut x1 p1 b0 = b1
    have e := check22 hp0 hc0 hm1 hp2 hp1 hk hr0 hb0 hr1 hb1
    rw [← ex, ← ey] at e
    have hR : r0.toNat + 2 ^ 64 * r1.toNat < 2 ^ 128 := by
      have := UInt64.toNat_lt r0
      have := UInt64.toNat_lt r1
      omega
    generalize p2 + k + b1 = o at e ⊢
    by_cases h0 : o = 0
    · rw [ite_eq_left h0]
      by_cases hl : IxMP.Word.subBorrowOut r1 y1 (IxMP.Word.subBorrowOut r0 y0 0) = 1
      · rw [ite_eq_left hl, toNat_push1]
        have hlt := lt22 hl
        rw [← ey] at hlt
        rw [h0, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero] at e
        exact (divMod_of_check _ _ _ _ e hlt).1
      · rw [ite_eq_right hl]
        exact hN
    · rw [ite_eq_right h0]
      by_cases h1 : o = 1
      · rw [ite_eq_left h1]
        by_cases hkc : IxMP.Word.addCarryOut r1 y1 (IxMP.Word.addCarryOut r0 y0 0) = 1
        · rw [ite_eq_left hkc, toNat_push1]
          have hS := carry22 hkc
          rw [← ey] at hS
          rw [h1, UInt64.toNat_one, Nat.mul_one] at e
          obtain ⟨hq1, hq, _⟩ := divMod_of_check1 _ _ _ _ _ e hR hS
          rw [toNat_word_sub_one q hq1]
          exact hq
        · rw [ite_eq_right hkc]
          exact hN
      · rw [ite_eq_right h1]
        exact hN
  · rw [dite_eq_right hx]
    exact hN

/-- **`mod22` is `x % y`** for `2 ≤ y.limbs.size ≤ x.limbs.size`. -/
theorem toNat_mod22 (x y : Natural) (hy2 : 2 ≤ y.limbs.size) (hab : y.limbs.size ≤ x.limbs.size) :
    (mod22 x y).toNat = x.toNat % y.toNat := by
  have hN := (divModOk_iff.mp (divN_ok x y hy2 hab)).2
  unfold mod22
  by_cases hx : x.limbs.size = 2
  · have hy : y.limbs.size = 2 := by omega
    rw [dite_eq_left hx, dite_eq_left hy]
    have ex := toNat_limbs2 x hx
    have ey := toNat_limbs2 y hy
    dsimp only
    generalize x.limbs[1]'(by omega) = x1 at ex ⊢
    generalize x.limbs[0]'(by omega) = x0 at ex ⊢
    generalize y.limbs[1]'(by omega) = y1 at ey ⊢
    generalize y.limbs[0]'(by omega) = y0 at ey ⊢
    generalize est22 x1 x0 y1 y0 = q
    generalize hp0 : IxMP.Word.mulWideLo q y0 = p0
    generalize hc0 : IxMP.Word.mulWideHi q y0 = c0
    generalize hm1 : IxMP.Word.mulWideLo q y1 = m1
    generalize hp2 : IxMP.Word.mulWideHi q y1 = p2
    generalize hp1 : IxMP.Word.addCarryLo m1 c0 0 = p1
    generalize hk : IxMP.Word.addCarryOut m1 c0 0 = k
    generalize hr0 : IxMP.Word.subBorrowLo x0 p0 0 = r0
    generalize hb0 : IxMP.Word.subBorrowOut x0 p0 0 = b0
    generalize hr1 : IxMP.Word.subBorrowLo x1 p1 b0 = r1
    generalize hb1 : IxMP.Word.subBorrowOut x1 p1 b0 = b1
    have e := check22 hp0 hc0 hm1 hp2 hp1 hk hr0 hb0 hr1 hb1
    rw [← ex, ← ey] at e
    have hR : r0.toNat + 2 ^ 64 * r1.toNat < 2 ^ 128 := by
      have := UInt64.toNat_lt r0
      have := UInt64.toNat_lt r1
      omega
    generalize p2 + k + b1 = o at e ⊢
    by_cases h0 : o = 0
    · rw [ite_eq_left h0]
      by_cases hl : IxMP.Word.subBorrowOut r1 y1 (IxMP.Word.subBorrowOut r0 y0 0) = 1
      · rw [ite_eq_left hl, toNat_push2]
        have hlt := lt22 hl
        rw [← ey] at hlt
        rw [h0, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero] at e
        exact (divMod_of_check _ _ _ _ e hlt).2
      · rw [ite_eq_right hl]
        exact hN
    · rw [ite_eq_right h0]
      by_cases h1 : o = 1
      · rw [ite_eq_left h1]
        by_cases hkc : IxMP.Word.addCarryOut r1 y1 (IxMP.Word.addCarryOut r0 y0 0) = 1
        · rw [ite_eq_left hkc, toNat_push2]
          have hS := carry22 hkc
          rw [← ey] at hS
          rw [h1, UInt64.toNat_one, Nat.mul_one] at e
          exact (divMod_of_check1 _ _ _ _ _ e hR hS).2.2
        · rw [ite_eq_right hkc]
          exact hN
      · rw [ite_eq_right h1]
        exact hN
  · rw [dite_eq_right hx]
    exact hN

/-- **Division of naturals is Lean's division with remainder**, the divisor `0` included. -/
theorem div_mod_ok (x y : Natural) :
    DivModOk x.toNat y.toNat (div x y).toNat (mod x y).toNat := by
  unfold div mod
  by_cases h0 : y.limbs.size = 0
  · rw [dite_eq_left h0, dite_eq_left h0]
    left
    refine ⟨?_, toNat_zeroOf x.limbs, rfl⟩
    unfold toNat
    have e : natOfWindow y.limbs 0 y.limbs.size = natOfWindow y.limbs 0 0 :=
      congrArg (natOfWindow y.limbs 0) h0
    rw [natOfLimbs_toList, e, natOfWindow_zero]
  · rw [dite_eq_right h0, dite_eq_right h0]
    by_cases h1 : y.limbs.size = 1
    · rw [dite_eq_left h1, dite_eq_left h1]
      have hy : y.toNat = (y.limbs[0]'(by omega)).toNat := by
        rw [toNat_of_size_one y h1, limbAt_of_lt (show 0 < y.limbs.size by omega)]
      rw [hy]
      have hpos : 0 < (y.limbs[0]'(by omega)).toNat := by
        rw [← hy]
        have hge := le_natOfLimbs_of_canonical y.limbs y.canonical (by omega)
        rw [h1, Nat.sub_self, Nat.pow_zero] at hge
        unfold toNat
        omega
      exact divW_modW x _ hpos
    · rw [dite_eq_right h1, dite_eq_right h1]
      have hy2 : 2 ≤ y.limbs.size := by omega
      have hyge := le_natOfLimbs_of_canonical y.limbs y.canonical (by omega)
      have hypos : 0 < y.toNat := by
        have : 0 < (2 ^ 64) ^ (y.limbs.size - 1) := Nat.pow_pos (by decide)
        unfold toNat
        omega
      by_cases hlt : x.limbs.size < y.limbs.size
      · rw [ite_eq_left hlt, ite_eq_left hlt, toNat_zeroOf]
        right
        refine ⟨hypos, by omega, ?_⟩
        have hx := toNat_lt x
        have hp : (2 ^ 64) ^ x.limbs.size ≤ (2 ^ 64) ^ (y.limbs.size - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        unfold toNat at hx hyge ⊢
        omega
      · rw [ite_eq_right hlt, ite_eq_right hlt]
        have hab : y.limbs.size ≤ x.limbs.size := by omega
        by_cases hx2 : x.limbs.size = 2
        · rw [ite_eq_left hx2, ite_eq_left hx2]
          exact divModOk_iff.mpr ⟨toNat_div22 x y hy2 hab, toNat_mod22 x y hy2 hab⟩
        · rw [ite_eq_right hx2, ite_eq_right hx2]
          exact divN_ok x y hy2 hab

theorem toNat_div (x y : Natural) : (div x y).toNat = x.toNat / y.toNat :=
  (divModOk_iff.mp (div_mod_ok x y)).1

theorem toNat_mod (x y : Natural) : (mod x y).toNat = x.toNat % y.toNat :=
  (divModOk_iff.mp (div_mod_ok x y)).2

theorem toNat_hDiv (x y : Natural) : (x / y).toNat = x.toNat / y.toNat := toNat_div x y

theorem toNat_hMod (x y : Natural) : (x % y).toNat = x.toNat % y.toNat := toNat_mod x y

/-- **`divMod` is Lean's division with remainder** (one long division gives both). -/
theorem divMod_ok (x y : Natural) :
    DivModOk x.toNat y.toNat (divMod x y).1.toNat (divMod x y).2.toNat := by
  have hdm := div_mod_ok x y
  unfold div mod at hdm
  unfold divMod
  by_cases h0 : y.limbs.size = 0
  · rw [dite_eq_left h0, dite_eq_left h0] at hdm
    rw [dite_eq_left h0]
    exact hdm
  · rw [dite_eq_right h0, dite_eq_right h0] at hdm
    rw [dite_eq_right h0]
    by_cases h1 : y.limbs.size = 1
    · rw [dite_eq_left h1, dite_eq_left h1] at hdm
      rw [dite_eq_left h1]
      exact hdm
    · rw [dite_eq_right h1, dite_eq_right h1] at hdm
      rw [dite_eq_right h1]
      by_cases hlt : x.limbs.size < y.limbs.size
      · rw [ite_eq_left hlt, ite_eq_left hlt] at hdm
        rw [ite_eq_left hlt]
        exact hdm
      · rw [ite_eq_right hlt, ite_eq_right hlt] at hdm
        rw [ite_eq_right hlt]
        by_cases hx2 : x.limbs.size = 2
        · rw [ite_eq_left hx2, ite_eq_left hx2] at hdm
          rw [ite_eq_left hx2]
          exact hdm
        · rw [ite_eq_right hx2, ite_eq_right hx2] at hdm
          rw [ite_eq_right hx2]
          have e : modLimbsN x.limbs y.limbs = Mpn.rshiftPush (popTo (divModCore x.limbs y.limbs)
              y.limbs.size) (IxMP.Word.clz (y.limbs[y.limbs.size - 1]'(by omega))) := by
            unfold modLimbsN
            rw [dite_eq_left (show 0 < y.limbs.size by omega)]
          rw [e] at hdm
          exact hdm

theorem toNat_divMod_fst (x y : Natural) : (divMod x y).1.toNat = x.toNat / y.toNat :=
  (divModOk_iff.mp (divMod_ok x y)).1

theorem toNat_divMod_snd (x y : Natural) : (divMod x y).2.toNat = x.toNat % y.toNat :=
  (divModOk_iff.mp (divMod_ok x y)).2

end IxMP.Natural
