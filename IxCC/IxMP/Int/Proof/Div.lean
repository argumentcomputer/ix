import IxMP.Int.Div
import IxMP.Int.Proof.Ops
import IxMP.Spec.Check
import IxMP.Nat.Proof.Div

/-!
# The integer divisions are Lean's (`IxMP.Int.Proof.Div`)

For any natural division `div`, `mod` with Lean's meaning (`NatDivModOk div mod`: `DivModOk` on every
pair, so `x / 0 = 0` and `x % 0 = x`), each of `edivWith`, `emodWith`, `tdivWith`, `tmodWith`, `fdivWith`,
`fmodWith`, `bdivWith`, `bmodWith` equals Lean's `Int` function, with no other hypothesis.

The arithmetic core is `neg_ediv_emod_nat`: Euclidean division of `-A` by `B > 0` is
`-(A / B + [A % B ≠ 0])` with remainder `B - A % B` (or `0`); every other case is Lean's own sign
lemmas (`Int.ediv_neg`, `Int.emod_neg`, `Int.tdiv_neg`, `Int.neg_tdiv`, `Int.tmod_neg`, `Int.neg_tmod`,
`Int.neg_fdiv_neg`, `Int.neg_fmod_neg`, `Int.fdiv_eq_ediv_of_nonneg`, `Int.fmod_eq_emod_of_nonneg`).
-/

set_option autoImplicit false

namespace IxMP.Integer

open IxMP.Spec

/-- **The interface** the integer divisions are proved against: a natural division with Lean's
meaning on every pair of naturals (lane M's `Natural.div`, `Natural.mod` satisfy it: `div_mod_ok`). -/
def NatDivModOk (div mod : Natural → Natural → Natural) : Prop :=
  ∀ a b : Natural, DivModOk a.toNat b.toNat (div a b).toNat (mod a b).toNat

section
variable {div mod : Natural → Natural → Natural}

theorem toNat_div_of_ok (h : NatDivModOk div mod) (a b : Natural) :
    (div a b).toNat = a.toNat / b.toNat := (divModOk_sound (h a b)).1

theorem toNat_mod_of_ok (h : NatDivModOk div mod) (a b : Natural) :
    (mod a b).toNat = a.toNat % b.toNat := (divModOk_sound (h a b)).2

end

theorem toNat_succN (q : Natural) : (succN q).toNat = q.toNat + 1 := by
  unfold succN
  rw [Natural.toNat_add, Natural.toNat_ofNat]

theorem signed_zero (b : Bool) : signed b 0 = 0 := by
  cases b <;> rfl

/-- An integer with an empty magnitude is zero. -/
theorem toInt_of_size_zero (x : Integer) (h : x.mag.limbs.size = 0) : x.toInt = 0 := by
  rw [toInt_def, (natural_toNat_eq_zero_iff x.mag).mpr h, signed_zero]

/-- A natural with a non-empty limb array is positive. -/
theorem pos_of_size_ne (m : Natural) (h : ¬ m.limbs.size = 0) : 0 < m.toNat := by
  have := (not_congr (natural_toNat_eq_zero_iff m)).mpr h
  omega

/-- **Euclidean division of `-A` by `B > 0`.** -/
theorem neg_ediv_emod_nat (A B : Nat) (hB : 0 < B) :
    (-(A : Int)) / (B : Int) = -(((A / B + (if A % B = 0 then 0 else 1) : Nat)) : Int) ∧
    (-(A : Int)) % (B : Int) = (((if A % B = 0 then 0 else B - A % B) : Nat) : Int) := by
  have hd := Nat.div_add_mod A B
  have hm := Nat.mod_lt A hB
  apply (Int.ediv_emod_unique (by omega : (0 : Int) < (B : Int))).mpr
  by_cases hr : A % B = 0
  · rw [ite_eq_left hr, ite_eq_left hr, Nat.add_zero]
    refine ⟨?_, by omega, by omega⟩
    rw [Int.mul_neg, ← Int.natCast_mul]
    generalize B * (A / B) = P at hd ⊢
    omega
  · rw [ite_eq_right hr, ite_eq_right hr]
    refine ⟨?_, by omega, by omega⟩
    rw [Int.mul_neg, ← Int.natCast_mul, Nat.mul_add, Nat.mul_one]
    generalize B * (A / B) = P at hd ⊢
    omega

section
variable (div mod : Natural → Natural → Natural)

/-- **Euclidean division** is `Int.ediv` (`/`). -/
theorem toInt_edivWith (hok : NatDivModOk div mod) (x y : Integer) :
    (edivWith div mod x y).toInt = x.toInt / y.toInt := by
  have hq := toNat_div_of_ok hok x.mag y.mag
  have hr := toNat_mod_of_ok hok x.mag y.mag
  unfold edivWith
  by_cases hy : y.mag.limbs.size = 0
  · rw [ite_eq_left hy, toInt_of_size_zero y hy, Int.ediv_zero]
  rw [ite_eq_right hy]
  dsimp only
  have hB := pos_of_size_ne y.mag hy
  have K := neg_ediv_emod_nat x.mag.toNat y.mag.toNat hB
  rw [toInt_def x, toInt_def y]
  cases hs : x.isNeg
  · rw [ite_eq_right Bool.false_ne_true, toInt_mk', hq]
    cases y.isNeg
    · rfl
    · rw [signed_true, signed_true, Int.ediv_neg]
      rfl
  · rw [ite_eq_left rfl]
    by_cases hr0 : (mod x.mag y.mag).limbs.size = 0
    · have h0 : x.mag.toNat % y.mag.toNat = 0 := by
        rw [← hr]; exact (natural_toNat_eq_zero_iff _).mpr hr0
      rw [ite_eq_left hr0, toInt_mk', hq]
      rw [ite_eq_left h0, ite_eq_left h0, Nat.add_zero] at K
      cases y.isNeg
      · rw [Bool.not_false, signed_true, signed_true, signed_false, K.1]
      · rw [Bool.not_true, signed_false, signed_true, signed_true, Int.ediv_neg, K.1, Int.neg_neg]
    · have h0 : ¬ x.mag.toNat % y.mag.toNat = 0 := by
        rw [← hr]; exact (not_congr (natural_toNat_eq_zero_iff _)).mpr hr0
      rw [ite_eq_right hr0, toInt_mk', toNat_succN, hq]
      rw [ite_eq_right h0, ite_eq_right h0] at K
      cases y.isNeg
      · rw [Bool.not_false, signed_true, signed_true, signed_false, K.1]
      · rw [Bool.not_true, signed_false, signed_true, signed_true, Int.ediv_neg, K.1, Int.neg_neg]

/-- **Euclidean remainder** is `Int.emod` (`%`). -/
theorem toInt_emodWith (hok : NatDivModOk div mod) (x y : Integer) :
    (emodWith mod x y).toInt = x.toInt % y.toInt := by
  have hr := toNat_mod_of_ok hok x.mag y.mag
  unfold emodWith
  by_cases hy : y.mag.limbs.size = 0
  · rw [ite_eq_left hy, toInt_of_size_zero y hy, Int.emod_zero]
  rw [ite_eq_right hy]
  dsimp only
  have hB := pos_of_size_ne y.mag hy
  have K := neg_ediv_emod_nat x.mag.toNat y.mag.toNat hB
  rw [toInt_def x, toInt_def y]
  cases hs : x.isNeg
  · rw [ite_eq_right Bool.false_ne_true, toInt_ofNatural, hr]
    cases y.isNeg
    · rfl
    · rw [signed_true, Int.emod_neg]
      rfl
  · rw [ite_eq_left rfl]
    by_cases hr0 : (mod x.mag y.mag).limbs.size = 0
    · have h0 : x.mag.toNat % y.mag.toNat = 0 := by
        rw [← hr]; exact (natural_toNat_eq_zero_iff _).mpr hr0
      rw [ite_eq_left hr0, toInt_ofNatural, hr, h0]
      rw [ite_eq_left h0, ite_eq_left h0] at K
      cases y.isNeg
      · rw [signed_true, signed_false, K.2]
      · rw [signed_true, signed_true, Int.emod_neg, K.2]
    · have h0 : ¬ x.mag.toNat % y.mag.toNat = 0 := by
        rw [← hr]; exact (not_congr (natural_toNat_eq_zero_iff _)).mpr hr0
      rw [ite_eq_right hr0, toInt_ofNatural, Natural.toNat_sub, hr]
      rw [ite_eq_right h0, ite_eq_right h0] at K
      cases y.isNeg
      · rw [signed_true, signed_false, K.2]
      · rw [signed_true, signed_true, Int.emod_neg, K.2]

/-- **Truncating division** is `Int.tdiv`. -/
theorem toInt_tdivWith (hok : NatDivModOk div mod) (x y : Integer) :
    (tdivWith div x y).toInt = x.toInt.tdiv y.toInt := by
  have hq := toNat_div_of_ok hok x.mag y.mag
  unfold tdivWith
  rw [toInt_mk', hq, toInt_def x, toInt_def y]
  cases x.isNeg <;> cases y.isNeg
  · rfl
  · rw [signed_true, Int.tdiv_neg]
    rfl
  · rw [signed_true, Int.neg_tdiv]
    rfl
  · rw [signed_true, signed_true, Int.tdiv_neg, Int.neg_tdiv, Int.neg_neg]
    rfl

/-- **Truncating remainder** is `Int.tmod`. -/
theorem toInt_tmodWith (hok : NatDivModOk div mod) (x y : Integer) :
    (tmodWith mod x y).toInt = x.toInt.tmod y.toInt := by
  have hr := toNat_mod_of_ok hok x.mag y.mag
  unfold tmodWith
  rw [toInt_mk', hr, toInt_def x, toInt_def y]
  cases x.isNeg <;> cases y.isNeg
  · rfl
  · rw [signed_true, Int.tmod_neg]
    rfl
  · rw [signed_true, signed_true, Int.neg_tmod]
    rfl
  · rw [signed_true, signed_true, signed_true, Int.tmod_neg, Int.neg_tmod]
    rfl

/-- **Floor division** is `Int.fdiv`. -/
theorem toInt_fdivWith (hok : NatDivModOk div mod) (x y : Integer) :
    (fdivWith div mod x y).toInt = x.toInt.fdiv y.toInt := by
  have hq := toNat_div_of_ok hok x.mag y.mag
  have hr := toNat_mod_of_ok hok x.mag y.mag
  unfold fdivWith
  by_cases hy : y.mag.limbs.size = 0
  · rw [ite_eq_left hy, toInt_of_size_zero y hy, Int.fdiv_zero]
  rw [ite_eq_right hy]
  dsimp only
  have hB := pos_of_size_ne y.mag hy
  have hB' : (0 : Int) ≤ ((y.mag.toNat : Nat) : Int) := by omega
  have K := neg_ediv_emod_nat x.mag.toNat y.mag.toNat hB
  rw [toInt_def x, toInt_def y]
  have hA : ((x.mag.toNat : Nat) : Int) = -(-((x.mag.toNat : Nat) : Int)) := (Int.neg_neg _).symm
  by_cases hr0 : (mod x.mag y.mag).limbs.size = 0
  · have h0 : x.mag.toNat % y.mag.toNat = 0 := by
      rw [← hr]; exact (natural_toNat_eq_zero_iff _).mpr hr0
    rw [ite_eq_left h0, ite_eq_left h0, Nat.add_zero] at K
    cases x.isNeg <;> cases y.isNeg
    · rw [ite_eq_left (show (false == false) = true from rfl), toInt_ofNatural, hq]
      exact Int.ofNat_fdiv _ _
    · rw [ite_eq_right (show ¬ (false == true) = true by decide), ite_eq_left hr0, toInt_mk', hq, signed_true,
        signed_true, signed_false]
      rw [hA, Int.neg_fdiv_neg, Int.fdiv_eq_ediv_of_nonneg _ hB', K.1]
    · rw [ite_eq_right (show ¬ (true == false) = true by decide), ite_eq_left hr0, toInt_mk', hq, signed_true,
        signed_true, signed_false, Int.fdiv_eq_ediv_of_nonneg _ hB', K.1]
    · rw [ite_eq_left (show (true == true) = true from rfl), toInt_ofNatural, hq, signed_true, signed_true, Int.neg_fdiv_neg]
      exact Int.ofNat_fdiv _ _
  · have h0 : ¬ x.mag.toNat % y.mag.toNat = 0 := by
      rw [← hr]; exact (not_congr (natural_toNat_eq_zero_iff _)).mpr hr0
    rw [ite_eq_right h0, ite_eq_right h0] at K
    cases x.isNeg <;> cases y.isNeg
    · rw [ite_eq_left (show (false == false) = true from rfl), toInt_ofNatural, hq]
      exact Int.ofNat_fdiv _ _
    · rw [ite_eq_right (show ¬ (false == true) = true by decide), ite_eq_right hr0, toInt_mk', toNat_succN, hq,
        signed_true, signed_true, signed_false]
      rw [hA, Int.neg_fdiv_neg, Int.fdiv_eq_ediv_of_nonneg _ hB', K.1]
    · rw [ite_eq_right (show ¬ (true == false) = true by decide), ite_eq_right hr0, toInt_mk', toNat_succN, hq,
        signed_true, signed_true, signed_false, Int.fdiv_eq_ediv_of_nonneg _ hB', K.1]
    · rw [ite_eq_left (show (true == true) = true from rfl), toInt_ofNatural, hq, signed_true, signed_true, Int.neg_fdiv_neg]
      exact Int.ofNat_fdiv _ _

/-- **Floor remainder** is `Int.fmod`. -/
theorem toInt_fmodWith (hok : NatDivModOk div mod) (x y : Integer) :
    (fmodWith mod x y).toInt = x.toInt.fmod y.toInt := by
  have hr := toNat_mod_of_ok hok x.mag y.mag
  unfold fmodWith
  by_cases hy : y.mag.limbs.size = 0
  · rw [ite_eq_left hy, toInt_of_size_zero y hy, Int.fmod_zero]
  rw [ite_eq_right hy]
  dsimp only
  have hB := pos_of_size_ne y.mag hy
  have hB' : (0 : Int) ≤ ((y.mag.toNat : Nat) : Int) := by omega
  have K := neg_ediv_emod_nat x.mag.toNat y.mag.toNat hB
  rw [toInt_def x, toInt_def y]
  have hA : ((x.mag.toNat : Nat) : Int) = -(-((x.mag.toNat : Nat) : Int)) := (Int.neg_neg _).symm
  by_cases hr0 : (mod x.mag y.mag).limbs.size = 0
  · have h0 : x.mag.toNat % y.mag.toNat = 0 := by
      rw [← hr]; exact (natural_toNat_eq_zero_iff _).mpr hr0
    rw [ite_eq_left h0, ite_eq_left h0] at K
    cases x.isNeg <;> cases y.isNeg
    · rw [ite_eq_left (show (false == false) = true from rfl), toInt_mk', hr]
      exact Int.ofNat_fmod _ _
    · rw [ite_eq_right (show ¬ (false == true) = true by decide), ite_eq_left hr0, toInt_ofNatural, hr, h0,
        signed_true, signed_false]
      rw [hA, Int.neg_fmod_neg, Int.fmod_eq_emod_of_nonneg _ hB', K.2]
      rfl
    · rw [ite_eq_right (show ¬ (true == false) = true by decide), ite_eq_left hr0, toInt_ofNatural, hr, h0,
        signed_true, signed_false, Int.fmod_eq_emod_of_nonneg _ hB', K.2]
    · rw [ite_eq_left (show (true == true) = true from rfl), toInt_mk', hr, signed_true, signed_true, signed_true,
        Int.neg_fmod_neg, ← Int.ofNat_fmod]
  · have h0 : ¬ x.mag.toNat % y.mag.toNat = 0 := by
      rw [← hr]; exact (not_congr (natural_toNat_eq_zero_iff _)).mpr hr0
    rw [ite_eq_right h0, ite_eq_right h0] at K
    cases x.isNeg <;> cases y.isNeg
    · rw [ite_eq_left (show (false == false) = true from rfl), toInt_mk', hr]
      exact Int.ofNat_fmod _ _
    · rw [ite_eq_right (show ¬ (false == true) = true by decide), ite_eq_right hr0, toInt_mk', Natural.toNat_sub, hr,
        signed_true, signed_true, signed_false]
      rw [hA, Int.neg_fmod_neg, Int.fmod_eq_emod_of_nonneg _ hB', K.2]
    · rw [ite_eq_right (show ¬ (true == false) = true by decide), ite_eq_right hr0, toInt_mk', Natural.toNat_sub, hr,
        signed_true, signed_false, signed_false, Int.fmod_eq_emod_of_nonneg _ hB', K.2]
    · rw [ite_eq_left (show (true == true) = true from rfl), toInt_mk', hr, signed_true, signed_true, signed_true,
        Int.neg_fmod_neg, ← Int.ofNat_fmod]

/-- The Euclidean remainder by a positive natural is a non-negative integer below it. -/
theorem emodWith_nat (hok : NatDivModOk div mod) (x : Integer) (m : Natural)
    (hm : ¬ m.limbs.size = 0) :
    (emodWith mod x (ofNatural m)).toInt = ((emodWith mod x (ofNatural m)).mag.toNat : Int) ∧
    (emodWith mod x (ofNatural m)).mag.toNat < m.toNat := by
  have hM := pos_of_size_ne m hm
  have he := toInt_emodWith div mod hok x (ofNatural m)
  rw [toInt_ofNatural] at he
  have hnn : 0 ≤ x.toInt % ((m.toNat : Nat) : Int) := Int.emod_nonneg _ (by omega)
  have hlt : x.toInt % ((m.toNat : Nat) : Int) < ((m.toNat : Nat) : Int) :=
    Int.emod_lt_of_pos _ (by omega)
  have hneg : (emodWith mod x (ofNatural m)).isNeg = false := by
    cases h : (emodWith mod x (ofNatural m)).isNeg
    · rfl
    · have := (isNeg_iff _).mp h
      omega
  have hv : (emodWith mod x (ofNatural m)).toInt =
      ((emodWith mod x (ofNatural m)).mag.toNat : Int) := by
    rw [toInt_def, hneg, signed_false]
  refine ⟨hv, ?_⟩
  have := hv.symm.trans he
  omega

/-- **Balanced remainder** is `Int.bmod`. -/
theorem toInt_bmodWith (hok : NatDivModOk div mod) (x : Integer) (m : Natural) :
    (bmodWith mod x m).toInt = x.toInt.bmod m.toNat := by
  unfold bmodWith
  by_cases hm : m.limbs.size = 0
  · rw [ite_eq_left hm, (natural_toNat_eq_zero_iff m).mpr hm, Int.bmod_zero]
  rw [ite_eq_right hm]
  dsimp only
  have hM := pos_of_size_ne m hm
  obtain ⟨hv, hlt⟩ := emodWith_nat div mod hok x m hm
  have he := toInt_emodWith div mod hok x (ofNatural m)
  rw [toInt_ofNatural] at he
  generalize emodWith mod x (ofNatural m) = r at hv hlt he
  have hrx : x.toInt % ((m.toNat : Nat) : Int) = ((r.mag.toNat : Nat) : Int) := he.symm.trans hv
  unfold Int.bmod
  dsimp only
  rw [hrx, Natural.blt_eq, Natural.toNat_add]
  by_cases hc : r.mag.toNat + r.mag.toNat < m.toNat
  · rw [decide_eq_true hc, ite_eq_left rfl, hv,
      ite_eq_left (show ((r.mag.toNat : Nat) : Int) < (((m.toNat : Nat) : Int) + 1) / 2 by omega)]
  · rw [decide_eq_false hc, ite_eq_right Bool.false_ne_true, toInt_mk', Natural.toNat_sub,
      signed_true,
      ite_eq_right (show ¬ ((r.mag.toNat : Nat) : Int) < (((m.toNat : Nat) : Int) + 1) / 2 by omega)]
    omega

/-- **Balanced division** is `Int.bdiv`. -/
theorem toInt_bdivWith (hok : NatDivModOk div mod) (x : Integer) (m : Natural) :
    (bdivWith div mod x m).toInt = x.toInt.bdiv m.toNat := by
  unfold bdivWith
  by_cases hm : m.limbs.size = 0
  · have h0 : m.toNat = 0 := (natural_toNat_eq_zero_iff m).mpr hm
    rw [ite_eq_left hm, toInt_ofNatural, h0]
    simp [Int.bdiv]
  rw [ite_eq_right hm]
  dsimp only
  have hM := pos_of_size_ne m hm
  obtain ⟨hv, hlt⟩ := emodWith_nat div mod hok x m hm
  have he := toInt_emodWith div mod hok x (ofNatural m)
  have hq := toInt_edivWith div mod hok x (ofNatural m)
  rw [toInt_ofNatural] at he hq
  generalize emodWith mod x (ofNatural m) = r at hv hlt he
  generalize edivWith div mod x (ofNatural m) = q at hq
  have hrx : x.toInt % ((m.toNat : Nat) : Int) = ((r.mag.toNat : Nat) : Int) := he.symm.trans hv
  have hm0 : ¬ m.toNat = 0 := by omega
  unfold Int.bdiv
  rw [ite_eq_right hm0]
  dsimp only
  rw [hrx, ← hq, Natural.blt_eq, Natural.toNat_add]
  by_cases hc : r.mag.toNat + r.mag.toNat < m.toNat
  · rw [decide_eq_true hc, ite_eq_left rfl,
      ite_eq_left (show ((r.mag.toNat : Nat) : Int) < (((m.toNat : Nat) : Int) + 1) / 2 by omega)]
  · rw [decide_eq_false hc, ite_eq_right Bool.false_ne_true, toInt_add, toInt_ofNat,
      ite_eq_right (show ¬ ((r.mag.toNat : Nat) : Int) < (((m.toNat : Nat) : Int) + 1) / 2 by omega)]
    rfl

end

/-! ## The divisions on lane M's `Natural.div`, `Natural.mod` -/

/-- Lane M's natural division meets the interface (`div_mod_ok`). -/
theorem natDivModOk : NatDivModOk Natural.div Natural.mod := fun a b => Natural.div_mod_ok a b

/-- **Multiplying back decides exactness**: `(a / b) * b = a` exactly when `a % b` is empty (the test the
concrete `ediv`, `fdiv` used before `Natural.divMod`; kept, fenced). -/
theorem beq_mulFast_div (a b : Natural) :
    Natural.beq (Natural.mulFast (Natural.div a b) b) a = decide ((Natural.mod a b).limbs.size = 0) := by
  rw [Natural.beq_eq, Natural.toNat_mulFast, Natural.toNat_div]
  have hz := natural_toNat_eq_zero_iff (Natural.mod a b)
  rw [Natural.toNat_mod] at hz
  have hd := Nat.div_add_mod a.toNat b.toNat
  rw [Nat.mul_comm]
  generalize b.toNat * (a.toNat / b.toNat) = P at hd ⊢
  by_cases h : a.toNat % b.toNat = 0
  · rw [decide_eq_true (hz.mp h), decide_eq_true (by omega)]
  · rw [decide_eq_false (fun e => h (hz.mpr e)), decide_eq_false (by omega)]

theorem beq_mulFast_div_iff (a b : Natural) :
    Natural.beq (Natural.mulFast (Natural.div a b) b) a = true ↔ (Natural.mod a b).limbs.size = 0 := by
  rw [beq_mulFast_div, decide_eq_true_eq]

/-- `divMod`'s quotient is `div`'s. -/
theorem divMod_fst_eq (a b : Natural) : (Natural.divMod a b).1 = Natural.div a b :=
  natural_eq_of_toNat_eq (by rw [Natural.toNat_divMod_fst, Natural.toNat_div])

/-- `divMod`'s remainder is `mod`'s. -/
theorem divMod_snd_eq (a b : Natural) : (Natural.divMod a b).2 = Natural.mod a b :=
  natural_eq_of_toNat_eq (by rw [Natural.toNat_divMod_snd, Natural.toNat_mod])

theorem ediv_eq_with (x y : Integer) : ediv x y = edivWith Natural.div Natural.mod x y := by
  unfold ediv edivWith
  dsimp only
  rw [divMod_fst_eq, divMod_snd_eq]

theorem emod_eq_with (x y : Integer) : emod x y = emodWith Natural.mod x y := rfl
theorem tdiv_eq_with (x y : Integer) : tdiv x y = tdivWith Natural.div x y := rfl
theorem tmod_eq_with (x y : Integer) : tmod x y = tmodWith Natural.mod x y := rfl

theorem fdiv_eq_with (x y : Integer) : fdiv x y = fdivWith Natural.div Natural.mod x y := by
  unfold fdiv fdivWith
  dsimp only
  rw [divMod_fst_eq, divMod_snd_eq]

theorem fmod_eq_with (x y : Integer) : fmod x y = fmodWith Natural.mod x y := rfl
theorem bmod_eq_with (x : Integer) (m : Natural) : bmod x m = bmodWith Natural.mod x m := rfl

theorem toInt_ediv (x y : Integer) : (ediv x y).toInt = x.toInt / y.toInt :=
  (congrArg toInt (ediv_eq_with x y)).trans (toInt_edivWith _ _ natDivModOk x y)

theorem toInt_emod (x y : Integer) : (emod x y).toInt = x.toInt % y.toInt :=
  (congrArg toInt (emod_eq_with x y)).trans (toInt_emodWith _ _ natDivModOk x y)

theorem toInt_tdiv (x y : Integer) : (tdiv x y).toInt = x.toInt.tdiv y.toInt :=
  (congrArg toInt (tdiv_eq_with x y)).trans (toInt_tdivWith _ _ natDivModOk x y)

theorem toInt_tmod (x y : Integer) : (tmod x y).toInt = x.toInt.tmod y.toInt :=
  (congrArg toInt (tmod_eq_with x y)).trans (toInt_tmodWith _ _ natDivModOk x y)

theorem toInt_fdiv (x y : Integer) : (fdiv x y).toInt = x.toInt.fdiv y.toInt :=
  (congrArg toInt (fdiv_eq_with x y)).trans (toInt_fdivWith _ _ natDivModOk x y)

theorem toInt_fmod (x y : Integer) : (fmod x y).toInt = x.toInt.fmod y.toInt :=
  (congrArg toInt (fmod_eq_with x y)).trans (toInt_fmodWith _ _ natDivModOk x y)

theorem toInt_bmod (x : Integer) (m : Natural) : (bmod x m).toInt = x.toInt.bmod m.toNat :=
  (congrArg toInt (bmod_eq_with x m)).trans (toInt_bmodWith _ _ natDivModOk x m)

/-- **`edivEmod`** is `ediv` and `emod` (one long division for both). -/
theorem edivEmod_eq (x y : Integer) : edivEmod x y = (ediv x y, emod x y) := by
  unfold edivEmod ediv emod
  dsimp only
  rw [divMod_fst_eq, divMod_snd_eq]
  by_cases h0 : y.mag.limbs.size = 0
  · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0]
    cases x.isNeg
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
      by_cases hr : (Natural.mod x.mag y.mag).limbs.size = 0
      · rw [ite_eq_left hr, ite_eq_left hr, ite_eq_left hr]
      · rw [ite_eq_right hr, ite_eq_right hr, ite_eq_right hr]

/-- **`tdivTmod`** is `tdiv` and `tmod`. -/
theorem tdivTmod_eq (x y : Integer) : tdivTmod x y = (tdiv x y, tmod x y) := by
  unfold tdivTmod tdiv tmod
  dsimp only
  rw [divMod_fst_eq, divMod_snd_eq]

/-- **`fdivFmod`** is `fdiv` and `fmod`. -/
theorem fdivFmod_eq (x y : Integer) : fdivFmod x y = (fdiv x y, fmod x y) := by
  unfold fdivFmod fdiv fmod
  dsimp only
  rw [divMod_fst_eq, divMod_snd_eq]
  by_cases h0 : y.mag.limbs.size = 0
  · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0]
    by_cases he : (x.isNeg == y.isNeg) = true
    · rw [ite_eq_left he, ite_eq_left he, ite_eq_left he]
    · rw [ite_eq_right he, ite_eq_right he, ite_eq_right he]
      by_cases hr : (Natural.mod x.mag y.mag).limbs.size = 0
      · rw [ite_eq_left hr, ite_eq_left hr, ite_eq_left hr]
      · rw [ite_eq_right hr, ite_eq_right hr, ite_eq_right hr]

theorem bdiv_eq_with (x : Integer) (m : Natural) : bdiv x m = bdivWith Natural.div Natural.mod x m := by
  unfold bdiv bdivWith
  dsimp only
  rw [edivEmod_eq]
  dsimp only
  rw [← ediv_eq_with, ← emod_eq_with]

/-- **Balanced division** is `Int.bdiv` (through `bdivWith`; one long division, `edivEmod`). -/
theorem toInt_bdiv (x : Integer) (m : Natural) : (bdiv x m).toInt = x.toInt.bdiv m.toNat := by
  rw [bdiv_eq_with]
  exact toInt_bdivWith _ _ natDivModOk x m

/-- **`bdivBmod`** is `bdiv` and `bmod`. -/
theorem bdivBmod_eq (x : Integer) (m : Natural) : bdivBmod x m = (bdiv x m, bmod x m) := by
  unfold bdivBmod bdiv bmod
  dsimp only
  rw [edivEmod_eq]
  by_cases h0 : m.limbs.size = 0
  · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0]
    dsimp only
    by_cases hb : Natural.blt (Natural.add (emod x (ofNatural m)).mag (emod x (ofNatural m)).mag) m = true
    · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left hb]
    · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb]

/-- **Both results of one division** are Lean's: truncating. -/
theorem toInt_tdivTmod (x y : Integer) :
    ((tdivTmod x y).1.toInt, (tdivTmod x y).2.toInt) = (x.toInt.tdiv y.toInt, x.toInt.tmod y.toInt) := by
  simp only [tdivTmod_eq, toInt_tdiv, toInt_tmod]

/-- **Both results of one division** are Lean's: Euclidean (`/`, `%`). -/
theorem toInt_edivEmod (x y : Integer) :
    ((edivEmod x y).1.toInt, (edivEmod x y).2.toInt) = (x.toInt / y.toInt, x.toInt % y.toInt) := by
  simp only [edivEmod_eq, toInt_ediv, toInt_emod]

/-- **Both results of one division** are Lean's: floor. -/
theorem toInt_fdivFmod (x y : Integer) :
    ((fdivFmod x y).1.toInt, (fdivFmod x y).2.toInt) = (x.toInt.fdiv y.toInt, x.toInt.fmod y.toInt) := by
  simp only [fdivFmod_eq, toInt_fdiv, toInt_fmod]

/-- **Both results of one division** are Lean's: balanced, the modulus a natural. -/
theorem toInt_bdivBmod (x : Integer) (m : Natural) :
    ((bdivBmod x m).1.toInt, (bdivBmod x m).2.toInt) = (x.toInt.bdiv m.toNat, x.toInt.bmod m.toNat) := by
  simp only [bdivBmod_eq, toInt_bdiv, toInt_bmod]

theorem toInt_hDiv (x y : Integer) : (x / y).toInt = x.toInt / y.toInt := toInt_ediv x y

theorem toInt_hMod (x y : Integer) : (x % y).toInt = x.toInt % y.toInt := toInt_emod x y

end IxMP.Integer
