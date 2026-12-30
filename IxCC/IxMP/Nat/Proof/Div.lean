import IxMP.Nat.Div
import IxMP.Nat.Proof.DivSmall
import IxMP.Nat.Proof.Div22
import IxMP.Mpn.Proof.DivN
import IxMP.Nat.Proof.MulFast
import IxMP.Nat.Proof.Add
import IxMP.Nat.Proof.Sub
import IxMP.Nat.Proof.Cmp
import IxMP.Nat.Proof.Bits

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

local macro "somega" : tactic =>
  `(tactic| first
    | rfl
    | assumption
    | exact Nat.le_refl _
    | exact Nat.zero_le _
    | omega -splitDisjunctions -splitNatSub -splitNatAbs -splitMinMax
    | omega -splitDisjunctions
    | omega)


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
    rw [Mpn.lshiftLoop, dite_eq_right (show ¬ i < a.size by somega)]
    refine ⟨fun j hj => ?_, fun j hj1 hj2 => by omega⟩
    rw [limbAt_push, ite_eq_right (show ¬ j = dst.size by somega)]
  | succ k ih =>
    intro dst i c hk hd
    have hin : i < a.size := by somega
    rw [Mpn.lshiftLoop_step dst a s i c hin]
    obtain ⟨hf, hl⟩ := ih (dst.push (((a[i]'hin) <<< s) + c)) (i + 1)
      (((a[i]'hin) >>> 1) >>> (63 - s)) (by somega) (by rw [Array.size_push, hd])
    refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
    · rw [hf j (by somega), limbAt_push, ite_eq_right (show ¬ j = dst.size by somega)]
    · by_cases hji : j = i
      · rw [hji, hf i (by somega), limbAt_push, ite_eq_left (show i = dst.size by somega),
          ite_eq_left rfl, limbAt_of_lt hin]
      · rw [hl j (by somega) hj2, ite_eq_right hji]
        by_cases hj1 : j = i + 1
        · rw [ite_eq_left hj1, hj1, show i + 1 - 1 = i by somega, limbAt_of_lt hin]
        · rw [ite_eq_right hj1]

/-- **A limb of `lshiftPush`** above the lowest: the limb shifted, plus the bits shifted out of the
limb below. -/
theorem limbAt_lshiftPush (a : Array UInt64) (s : UInt64) (j : Nat) (hj : j < a.size)
    (hj0 : 0 < j) :
    limbAt (Mpn.lshiftPush a s) j =
      (limbAt a j <<< s) + ((limbAt a (j - 1) >>> 1) >>> (63 - s)) := by
  rw [Mpn.lshiftPush_eq_loop]
  have h := (lshiftLoop_limbs a s a.size (Array.emptyWithCapacity (a.size + 1)) 0 0
    (Nat.sub_zero _) (Mpn.size_emptyWithCapacity _)).2 j (Nat.zero_le _) hj
  rw [ite_eq_right (show ¬ j = 0 by somega)] at h
  exact h

/-! ## The long division

Cutting an array (`popTo`, `popTo_spec`) is in `IxMP.Nat.Basic`, shared with `IxMP.Nat.MulFast`. -/

theorem divModCore_eq_shifted (a b : Array UInt64) (h : 2 ≤ b.size) :
    divModCore a b =
      let t := b[b.size - 1]
      let s := IxMP.Word.clz t
      let sh := 63 - s
      let t2 := b[b.size - 2]
      let lo := (t2 >>> 1) >>> sh
      let v := (t <<< s) + lo
      Mpn.divLoop (Mpn.lshiftPush a s) (Mpn.lshiftPush b s).pop (Mpn.recip v) (a.size + 1 - b.size) := by
  unfold divModCore
  rw [dite_eq_left h]
  dsimp only
  by_cases hs0 : IxMP.Word.clz (b[b.size - 1]'(by omega)) = 0
  · rw [ite_eq_left hs0, hs0]
    have hl_a : Mpn.lshiftPush a 0 = a.push 0 := by unfold Mpn.lshiftPush; rw [ite_eq_left rfl]
    have hl_b : (Mpn.lshiftPush b 0).pop = b := by
      unfold Mpn.lshiftPush; rw [ite_eq_left rfl, Array.pop_push]
    have hv : (b[b.size - 1]'(by omega) <<< (0 : UInt64)) +
        (((b[b.size - 2]'(by omega)) >>> 1) >>> (63 - (0 : UInt64))) =
        b[b.size - 1]'(by omega) := by
      have h1 : (b[b.size - 1]'(by omega)) <<< (0 : UInt64) = b[b.size - 1]'(by omega) := by
        apply UInt64.toNat_inj.mp
        rw [IxMP.Word.toNat_shl _ 0 (by decide), UInt64.toNat_zero, Nat.pow_zero, Nat.mul_one,
          Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
      have h2 : ((b[b.size - 2]'(by omega)) >>> 1) >>> (63 - (0 : UInt64)) = 0 := by
        apply UInt64.toNat_inj.mp
        rw [Mpn.toNat_shlOut _ 0 (by decide), UInt64.toNat_zero, Nat.sub_zero,
          Nat.div_eq_of_lt (UInt64.toNat_lt _)]
      rw [h1, h2, UInt64.add_zero]
    rw [hl_a, hl_b, hv]
  · rw [ite_eq_right hs0]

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
  have hb1 : b.size - 1 < b.size := by somega
  have hb2 : b.size - 2 < b.size := by somega
  have htop : limbAt b (b.size - 1) ≠ 0 := by
    rcases (canonical_toList_iff b).mp hc with h | h
    · omega
    · exact h
  have hBge := le_natOfLimbs_of_canonical b hc (by somega)
  have hBv := natOfLimbs_toList b
  have hAv := natOfLimbs_toList a
  have hAlt := natOfWindow_lt a 0 a.size
  have hBhi := natOfWindow_succ_high b 0 (b.size - 1)
  have hBlow := natOfWindow_lt b 0 (b.size - 1)
  rw [Nat.zero_add, Nat.sub_add_cancel (by omega : 1 ≤ b.size)] at hBhi
  rw [divModCore_eq_shifted a b h2]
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
  have hS64 : s.toNat < 64 := by somega
  have hP0 : 0 < 2 ^ s.toNat := Nat.pow_pos (by decide)
  have htlo : 2 ^ 63 ≤ t.toNat * 2 ^ s.toNat := by
    have := Nat.mul_le_mul_right (2 ^ s.toNat) hl1
    rwa [← Nat.pow_add, show Nat.log2 t.toNat + s.toNat = 63 by somega] at this
  have hthi : (t.toNat + 1) * 2 ^ s.toNat ≤ 2 ^ 64 := by
    have := Nat.mul_le_mul_right (2 ^ s.toNat)
      (show t.toNat + 1 ≤ 2 ^ (Nat.log2 t.toNat + 1) by somega)
    rwa [← Nat.pow_add, show Nat.log2 t.toNat + 1 + s.toNat = 64 by somega] at this
  have hthi' : t.toNat * 2 ^ s.toNat + 2 ^ s.toNat ≤ 2 ^ 64 := by
    rw [Nat.add_mul, Nat.one_mul] at hthi
    exact hthi
  -- the shifted divisor: `b.size` limbs of value `B 2^s` (its carry limb is zero)
  obtain ⟨hbsz, hbval⟩ := Mpn.lshiftPush_spec b s hS64
  have hBn : natOfWindow b 0 b.size * 2 ^ s.toNat < (2 ^ 64) ^ b.size := by
    have h1 : natOfWindow b 0 b.size < (2 ^ 64) ^ (b.size - 1) * (t.toNat + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      somega
    have h3 := Nat.mul_lt_mul_of_pos_right h1 hP0
    have h4 : (2 ^ 64) ^ (b.size - 1) * (t.toNat + 1) * 2 ^ s.toNat ≤
        (2 ^ 64) ^ (b.size - 1) * 2 ^ 64 := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hthi
    have h5 : (2 ^ 64) ^ (b.size - 1) * 2 ^ 64 = (2 ^ 64) ^ b.size := by
      rw [← Nat.pow_succ]
      congr 1
      somega
    somega
  have hzero : (limbAt (Mpn.lshiftPush b s) b.size).toNat = 0 := by
    have e := natOfWindow_succ_high (Mpn.lshiftPush b s) 0 b.size
    rw [hbval, Nat.zero_add] at e
    rcases Nat.eq_zero_or_pos (limbAt (Mpn.lshiftPush b s) b.size).toNat with h | h
    · exact h
    · have := Nat.le_mul_of_pos_right ((2 ^ 64) ^ b.size) h
      somega
  have hbnsz : (Mpn.lshiftPush b s).pop.size = b.size := by
    rw [Array.size_pop, hbsz]
    somega
  have hbnv : natOfWindow (Mpn.lshiftPush b s).pop 0 b.size =
      natOfWindow b 0 b.size * 2 ^ s.toNat := by
    have e := natOfWindow_succ_high (Mpn.lshiftPush b s) 0 b.size
    rw [hbval, Nat.zero_add, hzero, Nat.mul_zero, Nat.add_zero] at e
    rw [e]
    apply natOfWindow_congr
    intro i hi
    exact limbAt_pop _ _ (by rw [hbsz]; somega)
  -- its top limb is the `v` of the code, at least `2^63`
  have hvtop : limbAt (Mpn.lshiftPush b s).pop (b.size - 1) =
      (t <<< s) + ((t2 >>> 1) >>> (63 - s)) := by
    rw [limbAt_pop (Mpn.lshiftPush b s) (b.size - 1) (by rw [hbsz]; somega),
      limbAt_lshiftPush b s (b.size - 1) hb1 (by somega), ht,
      show b.size - 1 - 1 = b.size - 2 by somega, ht2]
  have hlo : t2.toNat / 2 ^ (64 - s.toNat) < 2 ^ s.toNat := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [Mpn.pow_split _ hS64]
    exact UInt64.toNat_lt t2
  have hv63 : 2 ^ 63 ≤
      (limbAt (Mpn.lshiftPush b s).pop ((Mpn.lshiftPush b s).pop.size - 1)).toNat := by
    rw [hbnsz, hvtop, UInt64.toNat_add, IxMP.Word.toNat_shl _ _ hS64, Mpn.toNat_shlOut _ _ hS64]
    generalize t2.toNat / 2 ^ (64 - s.toNat) = r at hlo ⊢
    rw [Nat.mod_eq_of_lt (show t.toNat * 2 ^ s.toNat < 2 ^ 64 by somega),
      Nat.mod_eq_of_lt (show t.toNat * 2 ^ s.toNat + r < 2 ^ 64 by somega)]
    somega
  -- the shifted numerator, and the top of it below the shifted divisor
  obtain ⟨hasz, haval⟩ := Mpn.lshiftPush_spec a s hS64
  have hpre : natOfWindow (Mpn.lshiftPush a s) (a.size + 1 - b.size) (Mpn.lshiftPush b s).pop.size <
      natOfWindow (Mpn.lshiftPush b s).pop 0 (Mpn.lshiftPush b s).pop.size := by
    rw [hbnsz, hbnv]
    have e := natOfWindow_add (Mpn.lshiftPush a s) 0 (a.size + 1 - b.size) b.size
    rw [show a.size + 1 - b.size + b.size = a.size + 1 by somega, haval, Nat.zero_add] at e
    have hA2 := Nat.mul_lt_mul_of_pos_right hAlt hP0
    have hpow : (2 ^ 64) ^ a.size =
        (2 ^ 64) ^ (a.size + 1 - b.size) * (2 ^ 64) ^ (b.size - 1) := by
      rw [← Nat.pow_add, show a.size + 1 - b.size + (b.size - 1) = a.size by somega]
    rw [hpow, Nat.mul_assoc] at hA2
    have h3 : (2 ^ 64) ^ (a.size + 1 - b.size) *
          natOfWindow (Mpn.lshiftPush a s) (a.size + 1 - b.size) b.size <
        (2 ^ 64) ^ (a.size + 1 - b.size) * ((2 ^ 64) ^ (b.size - 1) * 2 ^ s.toNat) := by
      somega
    have h4 := Nat.lt_of_mul_lt_mul_left h3
    have h5 := Nat.mul_le_mul_right (2 ^ s.toNat)
      (show (2 ^ 64) ^ (b.size - 1) ≤ natOfWindow b 0 b.size by rw [← hBv]; exact hBge)
    somega
  -- the digit loop
  have hdl := Mpn.divLoop_post (Mpn.lshiftPush b s).pop (by rw [hbnsz]; exact h2) hv63
    (a.size + 1 - b.size) (Mpn.lshiftPush a s) (by rw [hbnsz, hasz]; somega) hpre
  rw [hbnsz, hvtop] at hdl
  unfold Mpn.DivLoopPost at hdl
  rw [hbnsz, hbnv] at hdl
  obtain ⟨hs1, -, hv1, hlt1⟩ := hdl
  rw [show a.size + 1 - b.size + b.size = a.size + 1 by somega, haval] at hv1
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
  somega

/-- The value of `divLimbsN`: the limbs `[b.size, a.size + 1)` of the working array. -/
theorem natOfLimbs_divLimbsN (a b : Array UInt64) :
    natOfLimbs (divLimbsN a b).toList =
      natOfWindow (divModCore a b) b.size ((divModCore a b).size - b.size) := by
  unfold divLimbsN
  dsimp only
  rw [Array.toList_extract, List.extract_eq_take_drop,
    List.take_of_length_le (by rw [List.length_drop, Array.length_toList]; omega),
    natOfLimbs_drop_eq]

/-- The value of `modLimbsN`: the limbs `[0, b.size)` of the working array, shifted back. -/
theorem natOfLimbs_modLimbsN (a b : Array UInt64) (h2 : 2 ≤ b.size) (hab : b.size ≤ a.size)
    (hc : Canonical b.toList) :
    natOfLimbs (modLimbsN a b).toList =
      natOfWindow (divModCore a b) 0 b.size / 2 ^ (IxMP.Word.clz (limbAt b (b.size - 1))).toNat := by
  have hsz := (divModCore_spec a b h2 hab hc).1
  have hb1 : b.size - 1 < b.size := by somega
  have hS64 : (IxMP.Word.clz (limbAt b (b.size - 1))).toNat < 64 := by
    rw [IxMP.Word.clz_toNat]
    split
    · rename_i h
      exfalso
      rcases (canonical_toList_iff b).mp hc with h' | h'
      · omega
      · exact h' (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
    · omega
  obtain ⟨hp1, hp2⟩ := popTo_spec b.size (divModCore a b).size (divModCore a b) rfl (by somega)
  unfold modLimbsN
  rw [dite_eq_left (show 0 < b.size by somega)]
  dsimp only
  rw [← limbAt_of_lt hb1]
  obtain ⟨hr1, hr2⟩ := Mpn.rshiftPush_spec (popTo (divModCore a b) b.size)
    (IxMP.Word.clz (limbAt b (b.size - 1))) hS64
  rw [natOfLimbs_toList, hr1, hr2, hp1]
  congr 1
  apply natOfWindow_congr
  intro i hi
  exact hp2 (0 + i) (by somega)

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
    List.drop_of_length_le (by rw [Array.length_toList]; somega), List.append_nil]
  rfl

/-- **The long division** (`divLimbsN`, `modLimbsN`) is Lean's division with remainder, for
`2 ≤ y.limbs.size ≤ x.limbs.size`. -/
theorem divN_ok (x y : Natural) (hy2 : 2 ≤ y.limbs.size) (hab : y.limbs.size ≤ x.limbs.size) :
    DivModOk x.toNat y.toNat (ofLimbs (divLimbsN x.limbs y.limbs)).toNat
      (ofLimbs (modLimbsN x.limbs y.limbs)).toNat := by
  have hyge := le_natOfLimbs_of_canonical y.limbs y.canonical (by somega)
  have hypos : 0 < y.toNat := by
    have : 0 < (2 ^ 64) ^ (y.limbs.size - 1) := Nat.pow_pos (by decide)
    unfold toNat
    somega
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
    x.toNat = (x.limbs[0]'(by somega)).toNat + 2 ^ 64 * (x.limbs[1]'(by somega)).toNat := by
  unfold toNat
  rw [natOfLimbs_size2 x.limbs h, limbAt_of_lt (show 0 < x.limbs.size by somega),
    limbAt_of_lt (show 1 < x.limbs.size by somega)]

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
  · have hy : y.limbs.size = 2 := by somega
    rw [dite_eq_left hx, dite_eq_left hy]
    have ex := toNat_limbs2 x hx
    have ey := toNat_limbs2 y hy
    dsimp only
    generalize x.limbs[1]'(by somega) = x1 at ex ⊢
    generalize x.limbs[0]'(by somega) = x0 at ex ⊢
    generalize y.limbs[1]'(by somega) = y1 at ey ⊢
    generalize y.limbs[0]'(by somega) = y0 at ey ⊢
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
      somega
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
  · have hy : y.limbs.size = 2 := by somega
    rw [dite_eq_left hx, dite_eq_left hy]
    have ex := toNat_limbs2 x hx
    have ey := toNat_limbs2 y hy
    dsimp only
    generalize x.limbs[1]'(by somega) = x1 at ex ⊢
    generalize x.limbs[0]'(by somega) = x0 at ex ⊢
    generalize y.limbs[1]'(by somega) = y1 at ey ⊢
    generalize y.limbs[0]'(by somega) = y0 at ey ⊢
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
      somega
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

/-! ## Burnikel-Ziegler recursive division -/

private def QROk (x y : Natural) (res : QR) : Prop :=
  DivModOk x.toNat y.toNat res.q.toNat res.r.toNat

private theorem toList_takeLimbsLoop (src : Array UInt64) (n : Nat) (hn : n ≤ src.size) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat), n - i = k →
      (takeLimbsLoop dst src i n).toList = dst.toList ++ (src.toList.drop i).take (n - i) := by
  intro k
  induction k with
  | zero =>
    intro dst i hk
    rw [takeLimbsLoop, dite_eq_right (show ¬ i < n by somega), hk, List.take_zero, List.append_nil]
  | succ k ih =>
    intro dst i hk
    have hi : i < n := by somega
    have hs : i < src.size := by somega
    rw [takeLimbsLoop, dite_eq_left hi, dite_eq_left hs, ih (dst.push src[i]) (i + 1) (by somega),
      Array.toList_push, List.append_assoc]
    congr 1
    have hdrop : src.toList.drop i = src[i] :: src.toList.drop (i + 1) := by
      conv => lhs; rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hs)]
      rw [Array.getElem_toList]
    rw [hdrop, hk, List.take_succ_cons, show n - (i + 1) = k by somega]
    rfl

private theorem toNat_loNat (x : Natural) (m : Nat) :
    (loNat x m).toNat = natOfLimbs (x.limbs.toList.take m) := by
  unfold loNat
  rw [toNat_ofLimbs, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  by_cases hm : m ≤ x.limbs.size
  · rw [Nat.min_eq_left hm]
  · rw [Nat.min_eq_right (by somega), List.take_of_length_le (by rw [Array.length_toList]; somega),
      List.take_of_length_le (by rw [Array.length_toList]; somega)]

private theorem toNat_hiNat (x : Natural) (m : Nat) :
    (hiNat x m).toNat = natOfLimbs (x.limbs.toList.drop m) := by
  unfold hiNat
  rw [toNat_ofLimbs, Array.toList_extract, List.extract_eq_take_drop,
    List.take_of_length_le (by rw [List.length_drop, Array.length_toList]; somega)]

private theorem split_hiNat_loNat (x : Natural) (m : Nat) :
    x.toNat = (hiNat x m).toNat * (2 ^ 64) ^ m + (loNat x m).toNat := by
  rw [toNat_hiNat, toNat_loNat, toNat]
  by_cases hm : m ≤ x.limbs.size
  · have happ := natOfLimbs_append (x.limbs.toList.take m) (x.limbs.toList.drop m)
    rw [List.take_append_drop, List.length_take_of_le (by rw [Array.length_toList]; exact hm)] at happ
    rw [happ, Nat.mul_comm ((2 ^ 64) ^ m)]
    somega
  · rw [List.drop_of_length_le (by rw [Array.length_toList]; somega),
      List.take_of_length_le (by rw [Array.length_toList]; somega),
      natOfLimbs_nil, Nat.zero_mul, Nat.zero_add]

private theorem toNat_shiftAddNat (hi lo : Natural) (m : Nat) :
    (shiftAddNat hi lo m).toNat = hi.toNat * (2 ^ 64) ^ m + lo.toNat := by
  unfold shiftAddNat
  by_cases h0 : hi.limbs.size = 0
  · rw [ite_eq_left h0]
    have hhi0 : hi.toNat = 0 := by
      unfold toNat
      rw [natOfLimbs_toList, h0, natOfWindow_zero]
    rw [hhi0, Nat.zero_mul, Nat.zero_add]
  · rw [ite_eq_right h0]
    have hz : (UInt64.ofNat m - UInt64.ofNat m).toNat = 0 := by
      rw [UInt64.sub_self, UInt64.toNat_zero]
    by_cases hle : lo.limbs.size ≤ m
    · rw [ite_eq_left hle]
      dsimp only
      rw [toNat_ofLimbs, toList_appendFrom hi.limbs hi.limbs.size _ 0 (Nat.sub_zero _),
        toList_zeroPush, toList_appendFrom lo.limbs lo.limbs.size _ 0 (Nat.sub_zero _)]
      have he : (Array.emptyWithCapacity (m + hi.limbs.size) : Array UInt64).toList = [] := rfl
      rw [he, List.nil_append, List.drop_zero, List.drop_zero, natOfLimbs_append,
        natOfLimbs_append, natOfLimbs_replicate_zero _ hz, Nat.mul_zero, Nat.add_zero,
        List.length_append, Array.length_toList, List.length_replicate,
        show lo.limbs.size + (m - lo.limbs.size) = m by somega, Nat.mul_comm ((2 ^ 64) ^ m)]
      unfold toNat
      somega
    · rw [ite_eq_right hle]
      dsimp only
      rw [toNat_add, toNat_ofLimbs, toList_appendFrom hi.limbs hi.limbs.size _ 0 (Nat.sub_zero _),
        toList_zeroPush]
      have he : (Array.emptyWithCapacity (m + hi.limbs.size) : Array UInt64).toList = [] := rfl
      rw [he, List.nil_append, List.drop_zero, natOfLimbs_append, natOfLimbs_replicate_zero _ hz,
        List.length_replicate, Nat.zero_add, Nat.mul_comm ((2 ^ 64) ^ m)]
      rfl

/-- `divModSchool` satisfies `DivModOk` with no side condition. -/
theorem divModSchool_ok (x y : Natural) :
    DivModOk x.toNat y.toNat (divModSchool x y).q.toNat (divModSchool x y).r.toNat := by
  change QROk x y (divModSchool x y)
  unfold divModSchool
  by_cases h0 : y.limbs.size = 0
  · rw [dite_eq_left h0]
    dsimp only [QROk]
    left
    refine ⟨?_, toNat_zeroOf x.limbs, rfl⟩
    unfold toNat
    rw [natOfLimbs_toList, h0, natOfWindow_zero]
  · rw [dite_eq_right h0]
    by_cases h1 : y.limbs.size = 1
    · rw [dite_eq_left h1]
      dsimp only [QROk]
      have hy : y.toNat = (y.limbs[0]'(by somega)).toNat := by
        rw [toNat_of_size_one y h1, limbAt_of_lt (show 0 < y.limbs.size by somega)]
      rw [hy]
      have hpos : 0 < (y.limbs[0]'(by somega)).toNat := by
        rw [← hy]
        have hge := le_natOfLimbs_of_canonical y.limbs y.canonical (by somega)
        rw [h1, Nat.sub_self, Nat.pow_zero] at hge
        unfold toNat
        somega
      exact divW_modW x _ hpos
    · rw [dite_eq_right h1]
      have hy2 : 2 ≤ y.limbs.size := by somega
      have hyge := le_natOfLimbs_of_canonical y.limbs y.canonical (by somega)
      have hypos : 0 < y.toNat := by
        have : 0 < (2 ^ 64) ^ (y.limbs.size - 1) := Nat.pow_pos (by decide)
        unfold toNat
        somega
      by_cases hlt : x.limbs.size < y.limbs.size
      · rw [ite_eq_left hlt]
        dsimp only [QROk]
        rw [toNat_zeroOf]
        right
        refine ⟨hypos, by somega, ?_⟩
        have hx := toNat_lt x
        have hp : (2 ^ 64) ^ x.limbs.size ≤ (2 ^ 64) ^ (y.limbs.size - 1) :=
          Nat.pow_le_pow_right (by decide) (by somega)
        unfold toNat at hx hyge ⊢
        somega
      · rw [ite_eq_right hlt]
        have hab : y.limbs.size ≤ x.limbs.size := by somega
        by_cases hx2 : x.limbs.size = 2
        · rw [ite_eq_left hx2]
          dsimp only [QROk]
          exact divModOk_iff.mpr ⟨toNat_div22 x y hy2 hab, toNat_mod22 x y hy2 hab⟩
        · rw [ite_eq_right hx2]
          dsimp only [QROk]
          have hN := divN_ok x y hy2 hab
          have e : modLimbsN x.limbs y.limbs = Mpn.rshiftPush (popTo (divModCore x.limbs y.limbs)
              y.limbs.size) (IxMP.Word.clz (y.limbs[y.limbs.size - 1]'(by somega))) := by
            unfold modLimbsN
            rw [dite_eq_left (show 0 < y.limbs.size by somega)]
          rw [e] at hN
          exact hN

private theorem bzAddBack_ok : ∀ (fuel : Nat) (x y q r d : Natural),
    0 < y.toNat → q.toNat * y.toNat + r.toNat = x.toNat + d.toNat →
    DivModOk x.toNat y.toNat (bzAddBack fuel x y q r d).q.toNat (bzAddBack fuel x y q r d).r.toNat
  | fuel, x, y, q, r, d, hy, heq => by
    change QROk x y (bzAddBack fuel x y q r d)
    unfold bzAddBack
    by_cases hlt : r.toNat < d.toNat
    · rw [blt_eq, decide_eq_true hlt, ite_eq_left (rfl : true = true)]
      cases fuel with
      | zero =>
        dsimp only
        exact divModSchool_ok x y
      | succ fuel' =>
        dsimp only
        by_cases hq0 : q.limbs.size = 0
        · rw [ite_eq_left hq0]
          exact divModSchool_ok x y
        · rw [ite_eq_right hq0]
          have hqpos : 0 < q.toNat := by
            have hge := le_natOfLimbs_of_canonical q.limbs q.canonical (by somega)
            have : 0 < (2 ^ 64) ^ (q.limbs.size - 1) := Nat.pow_pos (by decide)
            unfold toNat
            somega
          apply bzAddBack_ok fuel' x y (pred q) (addIn r y) d hy
          rw [toNat_pred, toNat_addIn, Nat.sub_mul, Nat.one_mul]
          have hqy : y.toNat ≤ q.toNat * y.toNat := by
            have := Nat.mul_le_mul_right y.toNat hqpos
            rwa [Nat.one_mul] at this
          somega
    · rw [blt_eq, decide_eq_false hlt, ite_eq_right (by decide : ¬ false = true)]
      dsimp only
      by_cases hrem : (subIn r d).toNat < y.toNat
      · rw [blt_eq, decide_eq_true hrem, ite_eq_left (rfl : true = true)]
        dsimp only [QROk]
        right
        refine ⟨hy, ?_, hrem⟩
        rw [toNat_subIn]
        somega
      · rw [blt_eq, decide_eq_false hrem, ite_eq_right (by decide : ¬ false = true)]
        exact divModSchool_ok x y

/-- **`divModBZ` satisfies `DivModOk`** at every depth bound, with no side condition. -/
theorem divModBZ_ok : ∀ (depth : Nat) (x y : Natural),
    DivModOk x.toNat y.toNat (divModBZ depth x y).q.toNat (divModBZ depth x y).r.toNat
  | 0, x, y => divModSchool_ok x y
  | depth + 1, x, y => by
    change QROk x y (divModBZ (depth + 1) x y)
    unfold divModBZ
    by_cases hbase : y.limbs.size < bzThreshold ∨ x.limbs.size < y.limbs.size + bzMinQ ∨ y.limbs.size < 4
    · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; somega)]
      exact divModSchool_ok x y
    · rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; somega)]
      dsimp only
      have hy4 : 4 ≤ y.limbs.size := by somega
      have hypos : 0 < y.toNat := by
        have hge := le_natOfLimbs_of_canonical y.limbs y.canonical (by somega)
        have : 0 < (2 ^ 64) ^ (y.limbs.size - 1) := Nat.pow_pos (by decide)
        unfold toNat
        somega
      by_cases htall : y.limbs.size + y.limbs.size / 2 < x.limbs.size
      · rw [ite_eq_left htall]
        let m := y.limbs.size / 2
        have h1 := divModBZ_ok depth (hiNat x m) y
        rcases h1 with ⟨hy0, _, _⟩ | ⟨_, heq1, _⟩
        · omega
        have h2 := divModBZ_ok depth (shiftAddNat (divModBZ depth (hiNat x m) y).r (loNat x m) m) y
        rcases h2 with ⟨hy0, _, _⟩ | ⟨_, heq2, hlt2⟩
        · omega
        dsimp only [QROk]
        change DivModOk x.toNat y.toNat
          (shiftAddNat (divModBZ depth (hiNat x m) y).q
            (divModBZ depth (shiftAddNat (divModBZ depth (hiNat x m) y).r (loNat x m) m) y).q m).toNat
          (divModBZ depth (shiftAddNat (divModBZ depth (hiNat x m) y).r (loNat x m) m) y).r.toNat
        right
        refine ⟨hypos, ?_, hlt2⟩
        rw [toNat_shiftAddNat] at heq2 ⊢
        have hsp := split_hiNat_loNat x m
        rw [Nat.add_mul, Nat.mul_right_comm _ ((2 ^ 64) ^ m)]
        have h1m : ((divModBZ depth (hiNat x m) y).q.toNat * y.toNat +
            (divModBZ depth (hiNat x m) y).r.toNat) * (2 ^ 64) ^ m =
            (hiNat x m).toNat * (2 ^ 64) ^ m := by rw [heq1]
        rw [Nat.add_mul] at h1m
        somega
      · rw [ite_eq_right htall]
        let m := y.limbs.size / 2
        have hy1pos : 0 < (hiNat y m).toNat := by
          have hsp := split_hiNat_loNat y m
          have hlo : (loNat y m).toNat < (2 ^ 64) ^ m := by
            rw [toNat_loNat]
            have hlt := natOfLimbs_lt (y.limbs.toList.take m)
            have hlen : (y.limbs.toList.take m).length = m :=
              List.length_take_of_le (by rw [Array.length_toList]; somega)
            rw [hlen] at hlt
            exact hlt
          have hge := le_natOfLimbs_of_canonical y.limbs y.canonical (by somega)
          have hpow : (2 ^ 64) ^ m ≤ (2 ^ 64) ^ (y.limbs.size - 1) :=
            Nat.pow_le_pow_right (by decide) (by somega)
          have hgt : (2 ^ 64) ^ m ≤ y.toNat := by
            unfold toNat
            somega
          cases h0 : (hiNat y m).toNat with
          | zero =>
            rw [h0, Nat.zero_mul, Nat.zero_add] at hsp
            somega
          | succ _ => omega
        have h1 := divModBZ_ok depth (hiNat x m) (hiNat y m)
        rcases h1 with ⟨hy10, _, _⟩ | ⟨_, heq1, _⟩
        · omega
        change QROk x y (bzAddBack 6 x y (divModBZ depth (hiNat x m) (hiNat y m)).q
          (shiftAddNat (divModBZ depth (hiNat x m) (hiNat y m)).r (loNat x m) m)
          (mulFast (divModBZ depth (hiNat x m) (hiNat y m)).q (loNat y m)))
        apply bzAddBack_ok 6 x y _ _ _ hypos
        rw [toNat_shiftAddNat, toNat_mulFast]
        have hsx := split_hiNat_loNat x m
        have hsy := split_hiNat_loNat y m
        have h1m : ((divModBZ depth (hiNat x m) (hiNat y m)).q.toNat * (hiNat y m).toNat +
            (divModBZ depth (hiNat x m) (hiNat y m)).r.toNat) * (2 ^ 64) ^ m =
            (hiNat x m).toNat * (2 ^ 64) ^ m := by rw [heq1]
        rw [Nat.add_mul, Nat.mul_assoc] at h1m
        rw [hsy, Nat.mul_add]
        somega

/-- **`divModFast` satisfies `DivModOk`** with no side condition. -/
theorem divModFast_ok (x y : Natural) :
    DivModOk x.toNat y.toNat (divModFast x y).q.toNat (divModFast x y).r.toNat := by
  change QROk x y (divModFast x y)
  unfold divModFast
  by_cases hbase : (y.limbs.size < bzThreshold || x.limbs.size < y.limbs.size + bzMinQ || y.limbs.size < 4) = true
  · rw [ite_eq_left hbase]
    exact divModSchool_ok x y
  · rw [ite_eq_right hbase]
    by_cases hy : 0 < y.limbs.size
    · rw [dite_eq_left hy]
      dsimp only
      have htop : (y.limbs[y.limbs.size - 1]'(by somega)).toNat ≠ 0 := by
        have hc := (canonical_toList_iff y.limbs).mp y.canonical
        rcases hc with h0 | hne
        · omega
        · intro h
          apply hne
          rw [limbAt_of_lt (show y.limbs.size - 1 < y.limbs.size by somega)]
          exact UInt64.toNat_inj.mp h
      have hs : (IxMP.Word.clz (y.limbs[y.limbs.size - 1]'(by somega))).toNat =
          63 - Nat.log2 (y.limbs[y.limbs.size - 1]'(by somega)).toNat := by
        rw [IxMP.Word.clz_toNat, ite_eq_right htop]
      have hs64 : (IxMP.Word.clz (y.limbs[y.limbs.size - 1]'(by somega))).toNat < 64 := by somega
      by_cases hs0 : IxMP.Word.clz (y.limbs[y.limbs.size - 1]'(by somega)) = 0
      · rw [ite_eq_left hs0]
        exact divModBZ_ok _ x y
      · rw [ite_eq_right hs0]
        let s := IxMP.Word.clz (y.limbs[y.limbs.size - 1]'(by somega))
        let xn := ofLimbs (Mpn.lshiftPush x.limbs s)
        let yn := ofLimbs (Mpn.lshiftPush y.limbs s)
        have hxn : xn.toNat = x.toNat * 2 ^ s.toNat := by
          obtain ⟨hsz, hv⟩ := Mpn.lshiftPush_spec x.limbs s hs64
          rw [toNat_ofLimbs, natOfLimbs_toList, hsz, hv, toNat, natOfLimbs_toList]
        have hyn : yn.toNat = y.toNat * 2 ^ s.toNat := by
          obtain ⟨hsz, hv⟩ := Mpn.lshiftPush_spec y.limbs s hs64
          rw [toNat_ofLimbs, natOfLimbs_toList, hsz, hv, toNat, natOfLimbs_toList]
        have hP : 0 < 2 ^ s.toNat := Nat.pow_pos (by decide)
        have hypos : 0 < y.toNat := by
          have hge := le_natOfLimbs_of_canonical y.limbs y.canonical hy
          have : 0 < (2 ^ 64) ^ (y.limbs.size - 1) := Nat.pow_pos (by decide)
          unfold toNat
          somega
        have hbz := divModBZ_ok (xn.limbs.size + yn.limbs.size) xn yn
        change DivModOk x.toNat y.toNat (divModBZ (xn.limbs.size + yn.limbs.size) xn yn).q.toNat
          (ofLimbs (Mpn.rshiftPush (divModBZ (xn.limbs.size + yn.limbs.size) xn yn).r.limbs s)).toNat
        generalize divModBZ (xn.limbs.size + yn.limbs.size) xn yn = res at hbz ⊢
        rcases hbz with ⟨hyn0, _, _⟩ | ⟨_, heq, hlt⟩
        · have : 0 < yn.toNat := by rw [hyn]; exact Nat.mul_pos hypos hP
          somega
        rw [hxn] at heq
        rw [hyn] at heq hlt
        obtain ⟨hrsz, hrv⟩ := Mpn.rshiftPush_spec res.r.limbs s hs64
        have hr : (ofLimbs (Mpn.rshiftPush res.r.limbs s)).toNat = res.r.toNat / 2 ^ s.toNat := by
          rw [toNat_ofLimbs, natOfLimbs_toList, hrsz, hrv, toNat, natOfLimbs_toList]
        right
        refine ⟨hypos, ?_, ?_⟩
        · rw [hr]
          have hdiv : res.r.toNat % 2 ^ s.toNat = 0 := by
            have e1 : (res.q.toNat * y.toNat) * 2 ^ s.toNat + res.r.toNat = x.toNat * 2 ^ s.toNat := by
              rw [Nat.mul_assoc]; exact heq
            have e2 : res.r.toNat = (x.toNat - res.q.toNat * y.toNat) * 2 ^ s.toNat := by
              rw [Nat.sub_mul]; somega
            rw [e2, Nat.mul_mod_left]
          have hdm := Nat.div_add_mod res.r.toNat (2 ^ s.toNat)
          rw [hdiv, Nat.add_zero] at hdm
          have e3 : (res.q.toNat * y.toNat + res.r.toNat / 2 ^ s.toNat) * 2 ^ s.toNat =
              x.toNat * 2 ^ s.toNat := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (res.r.toNat / 2 ^ s.toNat), hdm]
            exact heq
          exact Nat.eq_of_mul_eq_mul_right hP e3
        · rw [hr]
          exact (Nat.div_lt_iff_lt_mul hP).mpr hlt
    · rw [dite_eq_right hy]
      exact divModSchool_ok x y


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
      have hy : y.toNat = (y.limbs[0]'(by somega)).toNat := by
        rw [toNat_of_size_one y h1, limbAt_of_lt (show 0 < y.limbs.size by somega)]
      rw [hy]
      have hpos : 0 < (y.limbs[0]'(by somega)).toNat := by
        rw [← hy]
        have hge := le_natOfLimbs_of_canonical y.limbs y.canonical (by somega)
        rw [h1, Nat.sub_self, Nat.pow_zero] at hge
        unfold toNat
        somega
      exact divW_modW x _ hpos
    · rw [dite_eq_right h1, dite_eq_right h1]
      have hy2 : 2 ≤ y.limbs.size := by somega
      have hyge := le_natOfLimbs_of_canonical y.limbs y.canonical (by somega)
      have hypos : 0 < y.toNat := by
        have : 0 < (2 ^ 64) ^ (y.limbs.size - 1) := Nat.pow_pos (by decide)
        unfold toNat
        somega
      by_cases hlt : x.limbs.size < y.limbs.size
      · rw [ite_eq_left hlt, ite_eq_left hlt, toNat_zeroOf]
        right
        refine ⟨hypos, by somega, ?_⟩
        have hx := toNat_lt x
        have hp : (2 ^ 64) ^ x.limbs.size ≤ (2 ^ 64) ^ (y.limbs.size - 1) :=
          Nat.pow_le_pow_right (by decide) (by somega)
        unfold toNat at hx hyge ⊢
        somega
      · rw [ite_eq_right hlt, ite_eq_right hlt]
        have hab : y.limbs.size ≤ x.limbs.size := by somega
        by_cases hx2 : x.limbs.size = 2
        · rw [ite_eq_left hx2, ite_eq_left hx2]
          exact divModOk_iff.mpr ⟨toNat_div22 x y hy2 hab, toNat_mod22 x y hy2 hab⟩
        · rw [ite_eq_right hx2, ite_eq_right hx2]
          by_cases hbz : bzThreshold ≤ y.limbs.size
          · rw [ite_eq_left hbz, ite_eq_left hbz]
            exact divModFast_ok x y
          · rw [ite_eq_right hbz, ite_eq_right hbz]
            exact divN_ok x y hy2 hab

theorem toNat_div (x y : Natural) : (div x y).toNat = x.toNat / y.toNat :=
  (divModOk_iff.mp (div_mod_ok x y)).1

theorem toNat_mod (x y : Natural) : (mod x y).toNat = x.toNat % y.toNat :=
  (divModOk_iff.mp (div_mod_ok x y)).2

theorem toNat_hDiv (x y : Natural) : (x / y).toNat = x.toNat / y.toNat := toNat_div x y

theorem toNat_hMod (x y : Natural) : (x % y).toNat = x.toNat % y.toNat := toNat_mod x y

/-- **`divMod` is Lean's division with remainder** (one division gives both). -/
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
          by_cases hbz : bzThreshold ≤ y.limbs.size
          · rw [ite_eq_left hbz, ite_eq_left hbz] at hdm
            rw [ite_eq_left hbz]
            exact hdm
          · rw [ite_eq_right hbz, ite_eq_right hbz] at hdm
            rw [ite_eq_right hbz]
            have hN := divN_ok x y (by somega) (by somega)
            have e : modLimbsN x.limbs y.limbs = Mpn.rshiftPush (popTo (divModCore x.limbs y.limbs)
                y.limbs.size) (IxMP.Word.clz (y.limbs[y.limbs.size - 1]'(by somega))) := by
              unfold modLimbsN
              rw [dite_eq_left (show 0 < y.limbs.size by somega)]
            rw [e] at hN
            exact hN

theorem toNat_divMod_fst (x y : Natural) : (divMod x y).1.toNat = x.toNat / y.toNat :=
  (divModOk_iff.mp (divMod_ok x y)).1

theorem toNat_divMod_snd (x y : Natural) : (divMod x y).2.toNat = x.toNat % y.toNat :=
  (divModOk_iff.mp (divMod_ok x y)).2

end IxMP.Natural
