import IxMP.Mpn.MontModPow
import IxMP.Mpn.Proof.Window
import IxMP.Mpn.Proof.Cmp
import IxMP.Mpn.Proof.Sub
import IxMP.Nat.Proof.Add
import IxMP.Nat.Proof.Sub
import IxMP.Nat.Proof.Cmp
import IxMP.Nat.Proof.Bits
import IxMP.Nat.Proof.MulFast
import IxMP.Nat.Proof.Div

/-!
# Correctness of CIOS Montgomery multiplication and `montModPow` (`IxMP.Mpn.Proof.MontModPow`)

Proves:
* `montInv64_spec`: `(m0.toNat * (montInv64 m0).toNat + 1) % 2^64 = 0` for odd `m0`;
* `montMulCiosOff_spec` / `montMulCios_spec`: size `n`, result `< m`, and
  `(res * (2^64)^n) % m = (a * b) % m` for odd `m`;
* `toNat_montModPow` and `toNat_montModPow_all`.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec
open IxMP.Natural

/-! ## 1. Newton inverse `-m₀⁻¹ mod 2⁶⁴` -/

private theorem montInvStep_spec (m0 x : UInt64) (k : Nat) (hk1 : 1 ≤ k) (hk : 2 * k ≤ 64)
    (h : (m0.toNat * x.toNat) % 2 ^ k = 1) :
    (m0.toNat * (x * (2 - m0 * x)).toNat) % 2 ^ (2 * k) = 1 := by
  have hsub : (2 - m0 * x).toNat = (2 ^ 64 + 2 - (m0.toNat * x.toNat) % 2 ^ 64) % 2 ^ 64 := by
    rw [UInt64.toNat_sub, UInt64.toNat_mul, show (2 : UInt64).toNat = 2 by decide]
    have hlt := Nat.mod_lt (m0.toNat * x.toNat) (show 0 < 2 ^ 64 by decide)
    omega
  have hmod_le : 2 ^ (2 * k) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hk
  have hprod_eq : (m0.toNat * (x * (2 - m0 * x)).toNat) % 2 ^ (2 * k) =
      (((m0.toNat * x.toNat) % 2 ^ 64) *
        (2 ^ 64 + 2 - (m0.toNat * x.toNat) % 2 ^ 64)) % 2 ^ (2 * k) := by
    rw [UInt64.toNat_mul, hsub]
    have hm1 : ∀ a b, (a * (b % 2 ^ 64)) % 2 ^ (2 * k) = (a * b) % 2 ^ (2 * k) := by
      intro a b
      rw [Nat.mul_mod a (b % 2 ^ 64), Nat.mod_mod_of_dvd b hmod_le, ← Nat.mul_mod]
    have hm2 : ∀ a b, ((a % 2 ^ 64) * b) % 2 ^ (2 * k) = (a * b) % 2 ^ (2 * k) := by
      intro a b
      rw [Nat.mul_mod (a % 2 ^ 64) b, Nat.mod_mod_of_dvd a hmod_le, ← Nat.mul_mod]
    rw [hm1, ← Nat.mul_assoc, hm2, hm1]
  rw [hprod_eq]
  have hr_eq : (m0.toNat * x.toNat) % 2 ^ 64 % 2 ^ k = 1 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]; exact h
  have hr_ge : 1 ≤ (m0.toNat * x.toNat) % 2 ^ 64 := by
    by_cases hz : (m0.toNat * x.toNat) % 2 ^ 64 = 0
    · rw [hz, Nat.zero_mod] at hr_eq; exact absurd hr_eq (by omega)
    · omega
  have hdvd : 2 ^ k ∣ (m0.toNat * x.toNat) % 2 ^ 64 - 1 := by
    have hq := Nat.div_add_mod ((m0.toNat * x.toNat) % 2 ^ 64) (2 ^ k)
    exact ⟨(m0.toNat * x.toNat) % 2 ^ 64 / 2 ^ k, by omega⟩
  obtain ⟨t, ht⟩ := hdvd
  let r := (m0.toNat * x.toNat) % 2 ^ 64
  have hrt : r = 1 + 2 ^ k * t := by omega
  have hr_lt : r < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hpow : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← Nat.pow_add, Nat.two_mul]
  have hsq : (2 ^ k * t) * (2 ^ k * t) = 2 ^ (2 * k) * (t * t) := by
    calc (2 ^ k * t) * (2 ^ k * t) = 2 ^ k * (t * (2 ^ k * t)) := Nat.mul_assoc _ _ _
      _ = 2 ^ k * (2 ^ k * (t * t)) := by rw [Nat.mul_left_comm t (2 ^ k) t]
      _ = (2 ^ k * 2 ^ k) * (t * t) := (Nat.mul_assoc _ _ _).symm
      _ = 2 ^ (2 * k) * (t * t) := by rw [hpow]
  have hid : r * (2 ^ 64 + 2 - r) + 2 ^ (2 * k) * (t * t) = 1 + r * 2 ^ 64 := by
    rw [← hsq, hrt]
    have hsub2 : 2 ^ 64 + 2 - (1 + 2 ^ k * t) = 2 ^ 64 + 1 - 2 ^ k * t := by omega
    rw [hsub2, Nat.mul_sub_left_distrib]
    have hle1 : (1 + 2 ^ k * t) * (2 ^ k * t) ≤ (1 + 2 ^ k * t) * (2 ^ 64 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have ha : (1 + 2 ^ k * t) * (2 ^ 64 + 1) = (1 + 2 ^ k * t) * 2 ^ 64 + 1 + 2 ^ k * t := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hb : (1 + 2 ^ k * t) * (2 ^ k * t) = 2 ^ k * t + (2 ^ k * t) * (2 ^ k * t) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [ha, hb] at hle1 ⊢
    omega
  have h1 : (r * (2 ^ 64 + 2 - r) + 2 ^ (2 * k) * (t * t)) % 2 ^ (2 * k) =
      (1 + r * 2 ^ 64) % 2 ^ (2 * k) := congrArg (· % 2 ^ (2 * k)) hid
  rw [Nat.add_mul_mod_self_left] at h1
  obtain ⟨u, hu⟩ := hmod_le
  have hru : r * 2 ^ 64 = 2 ^ (2 * k) * (r * u) := by
    calc r * 2 ^ 64 = r * (2 ^ (2 * k) * u) := by rw [hu]
      _ = 2 ^ (2 * k) * (r * u) := Nat.mul_left_comm r (2 ^ (2 * k)) u
  rw [hru, Nat.add_mul_mod_self_left] at h1
  have hgt1 : 1 < 2 ^ (2 * k) := by
    have : 2 ^ 1 ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [Nat.mod_eq_of_lt hgt1] at h1
  exact h1

/-- **`montInv64` computes `-m₀⁻¹ mod 2⁶⁴`** for any odd `m₀`. -/
theorem montInv64_spec (m0 : UInt64) (hodd : m0.toNat % 2 = 1) :
    (m0.toNat * (montInv64 m0).toNat + 1) % 2 ^ 64 = 0 := by
  unfold montInv64
  dsimp only
  let step := fun (x : UInt64) => x * (2 - m0 * x)
  have h1 : (m0.toNat * (1 : UInt64).toNat) % 2 ^ 1 = 1 := by
    rw [UInt64.toNat_one, Nat.mul_one]; exact hodd
  have h2 := montInvStep_spec m0 1 1 (by decide) (by decide) h1
  have h4 := montInvStep_spec m0 _ 2 (by decide) (by decide) h2
  have h8 := montInvStep_spec m0 _ 4 (by decide) (by decide) h4
  have h16 := montInvStep_spec m0 _ 8 (by decide) (by decide) h8
  have h32 := montInvStep_spec m0 _ 16 (by decide) (by decide) h16
  have h64 := montInvStep_spec m0 _ 32 (by decide) (by decide) h32
  have hneg_ok : ∀ x : UInt64, (m0.toNat * x.toNat) % 2 ^ 64 = 1 →
      (m0.toNat * (0 - x).toNat + 1) % 2 ^ 64 = 0 := by
    intro x hx
    have hneg : (0 - x).toNat = (2 ^ 64 - x.toNat) % 2 ^ 64 := by
      rw [UInt64.toNat_sub, UInt64.toNat_zero]
      have := UInt64.toNat_lt x; omega
    rw [hneg]
    have hmod : (m0.toNat * ((2 ^ 64 - x.toNat) % 2 ^ 64) + 1) % 2 ^ 64 =
        (m0.toNat * (2 ^ 64 - x.toNat) + 1) % 2 ^ 64 := by
      rw [Nat.add_mod, Nat.mul_mod m0.toNat, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    rw [hmod]
    have hx_lt := UInt64.toNat_lt x
    have hq := Nat.div_add_mod (m0.toNat * x.toNat) (2 ^ 64)
    have hmx : m0.toNat * x.toNat = 2 ^ 64 * (m0.toNat * x.toNat / 2 ^ 64) + 1 := by omega
    have heq : m0.toNat * (2 ^ 64 - x.toNat) + 1 + 2 ^ 64 * (m0.toNat * x.toNat / 2 ^ 64) =
        m0.toNat * 2 ^ 64 := by
      rw [Nat.mul_sub_left_distrib]
      have : m0.toNat * x.toNat ≤ m0.toNat * 2 ^ 64 := Nat.mul_le_mul_left _ (by omega)
      omega
    have hsum := congrArg (· % 2 ^ 64) heq
    rw [Nat.add_mul_mod_self_left, Nat.mul_mod_left] at hsum
    exact hsum
  exact hneg_ok _ h64

/-! ## 2. Word-multiply-add and window helpers -/

private theorem mulAddWord_spec (x y t c : UInt64) :
    (IxMP.Word.addCarryLo (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo x y) t 0) c 0).toNat +
      (IxMP.Word.mulWideHi x y +
        IxMP.Word.addCarryOut (IxMP.Word.mulWideLo x y) t 0 +
        IxMP.Word.addCarryOut (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo x y) t 0) c 0).toNat * 2 ^ 64 =
      x.toNat * y.toNat + t.toNat + c.toNat := by
  have hm := IxMP.Word.mulWide_spec x y
  have ha0 := IxMP.Word.addCarry_spec (IxMP.Word.mulWideLo x y) t 0
  have ha1 := IxMP.Word.addCarry_spec (IxMP.Word.addCarryLo (IxMP.Word.mulWideLo x y) t 0) c 0
  rw [show carryOf (0 : UInt64).toNat = 0 by decide, Nat.add_zero] at ha0 ha1
  have hbound : x.toNat * y.toNat + t.toNat + c.toNat < 2 ^ 64 * 2 ^ 64 := by
    have hx := UInt64.toNat_lt x
    have hy := UInt64.toNat_lt y
    have ht := UInt64.toNat_lt t
    have hc := UInt64.toNat_lt c
    have hxy : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (Nat.le_sub_one_of_lt hx) (Nat.le_sub_one_of_lt hy)
    have h1 : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) + (2 ^ 64 - 1) < 2 ^ 64 * 2 ^ 64 := by
      have hB : 2 ≤ 2 ^ 64 := Nat.le_self_pow (by decide) 2
      have := Nat.mul_sub_right_distrib (2 ^ 64) 1 (2 ^ 64 - 1)
      have := Nat.mul_sub_left_distrib (2 ^ 64) (2 ^ 64) 1
      omega
    omega
  let pLo := IxMP.Word.mulWideLo x y
  let pHi := IxMP.Word.mulWideHi x y
  let s0 := IxMP.Word.addCarryLo pLo t 0
  let k0 := IxMP.Word.addCarryOut pLo t 0
  let s1 := IxMP.Word.addCarryLo s0 c 0
  let k1 := IxMP.Word.addCarryOut s0 c 0
  have he : s1.toNat + (pHi.toNat + k0.toNat + k1.toNat) * 2 ^ 64 =
      x.toNat * y.toNat + t.toNat + c.toNat := by
    calc s1.toNat + (pHi.toNat + k0.toNat + k1.toNat) * 2 ^ 64
        = (s1.toNat + k1.toNat * 2 ^ 64) + k0.toNat * 2 ^ 64 + pHi.toNat * 2 ^ 64 := by
            rw [Nat.add_mul, Nat.add_mul]; ac_rfl
      _ = (s0.toNat + c.toNat) + k0.toNat * 2 ^ 64 + pHi.toNat * 2 ^ 64 := by
            rw [show s1.toNat + k1.toNat * 2 ^ 64 = s0.toNat + c.toNat from ha1]
      _ = (s0.toNat + k0.toNat * 2 ^ 64) + pHi.toNat * 2 ^ 64 + c.toNat := by ac_rfl
      _ = (pLo.toNat + t.toNat) + pHi.toNat * 2 ^ 64 + c.toNat := by
            rw [show s0.toNat + k0.toNat * 2 ^ 64 = pLo.toNat + t.toNat from ha0]
      _ = (pLo.toNat + pHi.toNat * 2 ^ 64) + t.toNat + c.toNat := by ac_rfl
      _ = x.toNat * y.toNat + t.toNat + c.toNat := by
            rw [show pLo.toNat + pHi.toNat * 2 ^ 64 = x.toNat * y.toNat from hm]
  have hc'_lt : pHi.toNat + k0.toNat + k1.toNat < 2 ^ 64 := by
    apply Nat.lt_of_not_le; intro hge
    have hmul := Nat.mul_le_mul_right (2 ^ 64) hge
    rw [← he] at hbound
    exact Nat.not_lt.mpr (Nat.le_trans hmul (Nat.le_add_left _ s1.toNat)) hbound
  have hk0_lt : pHi.toNat + k0.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc'_lt
  rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt hk0_lt, Nat.mod_eq_of_lt hc'_lt]
  exact he

private theorem limbAt_zero_of_lt_bound (a : Array UInt64) (off len : Nat)
    (h : natOfWindow a off (len + 1) < (2 ^ 64) ^ len) :
    (limbAt a (off + len)).toNat = 0 := by
  rw [natOfWindow_succ_high] at h
  by_cases hz : (limbAt a (off + len)).toNat = 0
  · exact hz
  · exfalso
    have h1 := Nat.mul_le_mul_left ((2 ^ 64) ^ len) (show 1 ≤ (limbAt a (off + len)).toNat by omega)
    rw [Nat.mul_one] at h1
    omega

private theorem natOfWindow_drop_top_zero (a : Array UInt64) (off len : Nat)
    (hz : (limbAt a (off + len)).toNat = 0) :
    natOfWindow a off (len + 1) = natOfWindow a off len := by
  rw [natOfWindow_succ_high, hz, Nat.mul_zero, Nat.add_zero]

private theorem natOfWindow_push_eq (a : Array UInt64) (v : UInt64) :
    ∀ (len off : Nat), off + len = a.size →
      natOfWindow (a.push v) off (len + 1) = natOfWindow a off len + (2 ^ 64) ^ len * v.toNat
  | 0, off, hoff => by
    rw [natOfWindow_succ, natOfWindow_zero, natOfWindow_zero, Nat.mul_zero, Nat.add_zero,
      Nat.pow_zero, Nat.one_mul, Nat.zero_add, limbAt_push, ite_eq_left (by omega)]
  | l + 1, off, hoff => by
    conv => lhs; rw [natOfWindow_succ]
    conv => rhs; arg 1; rw [natOfWindow_succ]
    rw [natOfWindow_push_eq a v l (off + 1) (by omega),
      limbAt_push, ite_eq_right (by omega), Nat.mul_add, ← Nat.add_assoc]
    congr 1
    rw [Nat.pow_succ (2 ^ 64) l, Nat.mul_assoc ((2 ^ 64) ^ l) (2 ^ 64) v.toNat,
      Nat.mul_comm (2 ^ 64) v.toNat, Nat.mul_left_comm (2 ^ 64) ((2 ^ 64) ^ l) v.toNat,
      Nat.mul_comm (2 ^ 64) v.toNat]

/-! ## 3. Pass 1 (`ciosAddMulLoop`) and Pass 2 (`ciosReduceLoop`) -/

private theorem ciosAddMulLoop_spec (a : Array UInt64) (aOff n : Nat) (bi : UInt64) :
    ∀ (k : Nat) (t : Array UInt64) (j : Nat) (c : UInt64) (ht : n + 2 ≤ t.size),
      n - j ≤ k → j ≤ n → (limbAt t (n + 1)).toNat = 0 →
      (∀ i, i < j → limbAt (ciosAddMulLoop t a aOff n j bi c ht) i = limbAt t i) ∧
      (∀ i, n + 2 ≤ i → limbAt (ciosAddMulLoop t a aOff n j bi c ht) i = limbAt t i) ∧
      natOfWindow (ciosAddMulLoop t a aOff n j bi c ht) j (n + 2 - j) =
        natOfWindow t j (n + 2 - j) + natOfWindow a (aOff + j) (n - j) * bi.toNat + c.toNat
  | 0, t, j, c, ht, hk, hjn, htn1 => by
    have hje : j = n := by omega
    rw [hje] at hk hjn ⊢
    rw [ciosAddMulLoop, dite_eq_right (show ¬ n < n by omega)]
    dsimp only
    let tn := t[n]'(by omega)
    let s := IxMP.Word.addCarryLo tn c 0
    let carry := IxMP.Word.addCarryOut tn c 0
    let t1 := t.set n s (by omega)
    have ht1_sz : n + 2 ≤ t1.size := by rw [Array.size_set]; exact ht
    have htn1_t1 : t1[n + 1]'(by omega) = t[n + 1]'(by omega) := by
      dsimp only [t1]; exact Array.getElem_set_ne (by omega) (by omega) (by omega)
    have htn1_0 : (t1[n + 1]'(by omega)).toNat = 0 := by
      rw [htn1_t1, ← limbAt_of_lt (show n + 1 < t.size by omega)]; exact htn1
    have hcarry_le := IxMP.Word.addCarryOut_le_one tn c 0
    have ha_sum := IxMP.Word.addCarry_spec tn c 0
    rw [show carryOf (0 : UInt64).toNat = 0 by decide, Nat.add_zero] at ha_sum
    have hcarry_lt : carry.toNat < 2 ^ 64 := UInt64.toNat_lt carry
    have hadd_n1 : (t1[n + 1]'(by omega) + carry).toNat = carry.toNat := by
      rw [UInt64.toNat_add, htn1_0, Nat.zero_add, Nat.mod_eq_of_lt hcarry_lt]
    let v := t1[n + 1]'(by omega) + carry
    let t2 := t1.set (n + 1) v (by omega)
    change (∀ i, i < n → limbAt t2 i = limbAt t i) ∧
      (∀ i, n + 2 ≤ i → limbAt t2 i = limbAt t i) ∧
      natOfWindow t2 n (n + 2 - n) =
        natOfWindow t n (n + 2 - n) + natOfWindow a (aOff + n) (n - n) * bi.toNat + c.toNat
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rw [limbAt_set_ne t1 (n + 1) v _ i (by omega), limbAt_set_ne t n s _ i (by omega)]
    · intro i hi
      rw [limbAt_set_ne t1 (n + 1) v _ i (by omega), limbAt_set_ne t n s _ i (by omega)]
    · have hl0 : limbAt t2 n = s := by
        rw [limbAt_set_ne t1 (n + 1) v _ n (by omega), limbAt_set_self t n s _]
      have hl1 : limbAt t2 (n + 1) = v := limbAt_set_self t1 (n + 1) v _
      rw [show n + 2 - n = 2 by omega, Nat.sub_self, natOfWindow_zero, Nat.zero_mul, Nat.add_zero,
        natOfWindow_succ t2 n 1, natOfWindow_succ t2 (n + 1) 0, natOfWindow_zero,
        Nat.mul_zero, Nat.add_zero,
        natOfWindow_succ t n 1, natOfWindow_succ t (n + 1) 0, natOfWindow_zero,
        Nat.mul_zero, Nat.add_zero,
        hl0, hl1, show v.toNat = carry.toNat from hadd_n1,
        limbAt_of_lt (show n < t.size by omega), htn1, Nat.mul_zero, Nat.add_zero]
      have htn_eq : (t[n]'(by omega)).toNat = tn.toNat := rfl
      rw [htn_eq]
      have hsc : s.toNat + 2 ^ 64 * carry.toNat = tn.toNat + c.toNat := by
        rw [Nat.mul_comm (2 ^ 64) carry.toNat]; exact ha_sum
      exact hsc
  | k + 1, t, j, c, ht, hk, hjn, htn1 => by
    by_cases hj : j < n
    · rw [ciosAddMulLoop, dite_eq_left hj]
      dsimp only
      let aj : UInt64 := if ha : aOff + j < a.size then a[aOff + j] else 0
      have haj : aj.toNat = (limbAt a (aOff + j)).toNat := rfl
      let tj := t[j]'(by omega)
      let pLo := IxMP.Word.mulWideLo aj bi
      let pHi := IxMP.Word.mulWideHi aj bi
      let s0 := IxMP.Word.addCarryLo pLo tj 0
      let k0 := IxMP.Word.addCarryOut pLo tj 0
      let s1 := IxMP.Word.addCarryLo s0 c 0
      let k1 := IxMP.Word.addCarryOut s0 c 0
      let c' := pHi + k0 + k1
      let t' := t.set j s1 (by omega)
      have ht' : n + 2 ≤ t'.size := by rw [Array.size_set]; exact ht
      have htn1' : (limbAt t' (n + 1)).toNat = 0 := by
        rw [limbAt_set_ne t j s1 _ (n + 1) (by omega)]; exact htn1
      obtain ⟨hlow, hhigh, hval⟩ := ciosAddMulLoop_spec a aOff n bi k t' (j + 1) c' ht'
        (by omega) (by omega) htn1'
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        rw [hlow i (by omega), limbAt_set_ne t j s1 _ i (by omega)]
      · intro i hi
        rw [hhigh i hi, limbAt_set_ne t j s1 _ i (by omega)]
      · have h1 : s1.toNat + 2 ^ 64 * c'.toNat = aj.toNat * bi.toNat + tj.toNat + c.toNat := by
          rw [Nat.mul_comm (2 ^ 64) c'.toNat]; exact mulAddWord_spec aj bi tj c
        have htail_t : natOfWindow t' (j + 1) (n + 2 - (j + 1)) =
            natOfWindow t (j + 1) (n + 2 - (j + 1)) :=
          natOfWindow_congr fun i _ => limbAt_set_ne t j s1 _ (j + 1 + i) (by omega)
        rw [show n + 2 - j = (n + 2 - (j + 1)) + 1 by omega,
          show n - j = (n - (j + 1)) + 1 by omega,
          natOfWindow_succ _ j _, natOfWindow_succ t j _, natOfWindow_succ a (aOff + j) _,
          hlow j (by omega), limbAt_set_self t j s1 _, limbAt_of_lt (show j < t.size by omega),
          hval, htail_t, ← haj, show aOff + j + 1 = aOff + (j + 1) by omega,
          Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_assoc (2 ^ 64)]
        have htj_eq : (t[j]'(by omega)).toNat = tj.toNat := rfl
        rw [htj_eq] at h1 ⊢
        omega
    · have hje : j = n := by omega
      rw [hje]
      exact ciosAddMulLoop_spec a aOff n bi 0 t n c ht (by omega) (Nat.le_refl _) htn1

private theorem ciosReduceLoop_spec (m : Array UInt64) (n : Nat) (q : UInt64) (hm : n ≤ m.size) :
    ∀ (k : Nat) (t : Array UInt64) (j : Nat) (c : UInt64) (ht : n + 2 ≤ t.size),
      n - j ≤ k → 1 ≤ j → j ≤ n →
      (∀ i, i < j - 1 → limbAt (ciosReduceLoop t m n j q c ht hm) i = limbAt t i) ∧
      (∀ i, n + 2 ≤ i → limbAt (ciosReduceLoop t m n j q c ht hm) i = limbAt t i) ∧
      natOfWindow (ciosReduceLoop t m n j q c ht hm) (j - 1) (n + 3 - j) =
        natOfWindow t j (n + 2 - j) + natOfWindow m j (n - j) * q.toNat + c.toNat
  | 0, t, j, c, ht, hk, hj1, hjn => by
    have hje : j = n := by omega
    rw [hje] at hk hj1 hjn ⊢
    have hpos : 0 < n := by omega
    rw [ciosReduceLoop, dite_eq_right (show ¬ n < n by omega), dite_eq_left hpos]
    dsimp only
    let tn := t[n]'(by omega)
    let s := IxMP.Word.addCarryLo tn c 0
    let carry := IxMP.Word.addCarryOut tn c 0
    let t1 := t.set (n - 1) s (by omega)
    have ht1 : n + 2 ≤ t1.size := by rw [Array.size_set]; exact ht
    let tn1 := t1[n + 1]'(by omega)
    let s' := IxMP.Word.addCarryLo tn1 carry 0
    let k' := IxMP.Word.addCarryOut tn1 carry 0
    let t2 := t1.set n s' (by omega)
    have ht2 : n + 2 ≤ t2.size := by rw [Array.size_set]; exact ht1
    let t3 := t2.set (n + 1) k' (by omega)
    change (∀ i, i < n - 1 → limbAt t3 i = limbAt t i) ∧
      (∀ i, n + 2 ≤ i → limbAt t3 i = limbAt t i) ∧
      natOfWindow t3 (n - 1) (n + 3 - n) =
        natOfWindow t n (n + 2 - n) + natOfWindow m n (n - n) * q.toNat + c.toNat
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rw [limbAt_set_ne t2 (n + 1) k' _ i (by omega), limbAt_set_ne t1 n s' _ i (by omega),
        limbAt_set_ne t (n - 1) s _ i (by omega)]
    · intro i hi
      rw [limbAt_set_ne t2 (n + 1) k' _ i (by omega), limbAt_set_ne t1 n s' _ i (by omega),
        limbAt_set_ne t (n - 1) s _ i (by omega)]
    · have ha1 := IxMP.Word.addCarry_spec tn c 0
      have ha2 := IxMP.Word.addCarry_spec tn1 carry 0
      rw [show carryOf (0 : UInt64).toNat = 0 by decide, Nat.add_zero] at ha1 ha2
      have htn1_eq : tn1 = t[n + 1]'(by omega) := by
        dsimp only [tn1, t1]; exact Array.getElem_set_ne (by omega) (by omega) (by omega)
      have ha2' : s'.toNat + k'.toNat * 2 ^ 64 = (t[n + 1]'(by omega)).toNat + carry.toNat := by
        rw [← htn1_eq]; exact ha2
      have hl0 : limbAt t3 (n - 1) = s := by
        rw [limbAt_set_ne t2 (n + 1) k' _ (n - 1) (by omega),
          limbAt_set_ne t1 n s' _ (n - 1) (by omega), limbAt_set_self t (n - 1) s _]
      have hl1 : limbAt t3 n = s' := by
        rw [limbAt_set_ne t2 (n + 1) k' _ n (by omega), limbAt_set_self t1 n s' _]
      have hl2 : limbAt t3 (n + 1) = k' := limbAt_set_self t2 (n + 1) k' _
      rw [show n + 3 - n = 3 by omega, show n + 2 - n = 2 by omega, Nat.sub_self,
        natOfWindow_zero, Nat.zero_mul, Nat.add_zero,
        natOfWindow_succ t3 (n - 1) 2, natOfWindow_succ t3 (n - 1 + 1) 1,
        natOfWindow_succ t3 (n - 1 + 1 + 1) 0, natOfWindow_zero, Nat.mul_zero, Nat.add_zero,
        show n - 1 + 1 = n by omega,
        natOfWindow_succ t n 1, natOfWindow_succ t (n + 1) 0, natOfWindow_zero,
        Nat.mul_zero, Nat.add_zero,
        hl0, hl1, hl2,
        limbAt_of_lt (show n < t.size by omega), limbAt_of_lt (show n + 1 < t.size by omega)]
      have h2 : s'.toNat + 2 ^ 64 * k'.toNat = (t[n + 1]'(by omega)).toNat + carry.toNat := by
        rw [Nat.mul_comm (2 ^ 64) k'.toNat]; exact ha2'
      have h1 : s.toNat + 2 ^ 64 * carry.toNat = tn.toNat + c.toNat := by
        rw [Nat.mul_comm (2 ^ 64) carry.toNat]; exact ha1
      have htn_eq : (t[n]'(by omega)).toNat = tn.toNat := rfl
      rw [htn_eq, h2, Nat.mul_add]
      omega
  | k + 1, t, j, c, ht, hk, hj1, hjn => by
    by_cases hj : j < n
    · rw [ciosReduceLoop, dite_eq_left hj]
      dsimp only
      let mj := m[j]'(by omega)
      let tj := t[j]'(by omega)
      let pLo := IxMP.Word.mulWideLo mj q
      let pHi := IxMP.Word.mulWideHi mj q
      let s0 := IxMP.Word.addCarryLo pLo tj 0
      let k0 := IxMP.Word.addCarryOut pLo tj 0
      let s1 := IxMP.Word.addCarryLo s0 c 0
      let k1 := IxMP.Word.addCarryOut s0 c 0
      let c' := pHi + k0 + k1
      let t' := t.set (j - 1) s1 (by omega)
      have ht' : n + 2 ≤ t'.size := by rw [Array.size_set]; exact ht
      obtain ⟨hlow, hhigh, hval⟩ := ciosReduceLoop_spec m n q hm k t' (j + 1) c' ht'
        (by omega) (by omega) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        rw [hlow i (by omega), limbAt_set_ne t (j - 1) s1 _ i (by omega)]
      · intro i hi
        rw [hhigh i hi, limbAt_set_ne t (j - 1) s1 _ i (by omega)]
      · have h1 : s1.toNat + 2 ^ 64 * c'.toNat = mj.toNat * q.toNat + tj.toNat + c.toNat := by
          rw [Nat.mul_comm (2 ^ 64) c'.toNat]; exact mulAddWord_spec mj q tj c
        have htail_t : natOfWindow t' (j + 1) (n + 2 - (j + 1)) =
            natOfWindow t (j + 1) (n + 2 - (j + 1)) :=
          natOfWindow_congr fun i _ => limbAt_set_ne t (j - 1) s1 _ (j + 1 + i) (by omega)
        rw [show n + 3 - j = (n + 3 - (j + 1)) + 1 by omega,
          show n + 2 - j = (n + 2 - (j + 1)) + 1 by omega,
          show n - j = (n - (j + 1)) + 1 by omega,
          natOfWindow_succ _ (j - 1) _, natOfWindow_succ t j _, natOfWindow_succ m j _,
          show j - 1 + 1 = j + 1 - 1 by omega,
          hlow (j - 1) (by omega), limbAt_set_self t (j - 1) s1 _,
          hval, htail_t,
          limbAt_of_lt (show j < t.size by omega), limbAt_of_lt (show j < m.size by omega),
          Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_assoc (2 ^ 64)]
        have htj_eq : (t[j]'(by omega)).toNat = tj.toNat := rfl
        have hmj_eq : (m[j]'(by omega)).toNat = mj.toNat := rfl
        rw [htj_eq, hmj_eq] at h1 ⊢
        omega
    · have hje : j = n := by omega
      rw [hje]
      exact ciosReduceLoop_spec m n q hm 0 t n c ht (by omega) (by omega) (Nat.le_refl _)

/-! ## 4. Outer CIOS loop (`ciosLoop`) and `montMulCiosOff` -/

private theorem ciosLoop_inv (a b m : Array UInt64) (aOff bOff n : Nat) (mPrime : UInt64)
    (hm : n ≤ m.size) (hn : 0 < n)
    (hinv : ((m[0]'(by omega)).toNat * mPrime.toNat + 1) % 2 ^ 64 = 0)
    (ha_lt : natOfWindow a aOff n < natOfWindow m 0 n) :
    ∀ (k : Nat) (t : Array UInt64) (i : Nat) (ht : n + 2 ≤ t.size),
      n - i ≤ k → i ≤ n →
      (limbAt t (n + 1)).toNat = 0 →
      natOfWindow t 0 (n + 1) < 2 * natOfWindow m 0 n →
      let res := ciosLoop t a b m aOff bOff n i mPrime ht hm
      (limbAt res (n + 1)).toNat = 0 ∧
      natOfWindow res 0 (n + 1) < 2 * natOfWindow m 0 n ∧
      (natOfWindow res 0 (n + 1) * (2 ^ 64) ^ (n - i)) % natOfWindow m 0 n =
        (natOfWindow t 0 (n + 1) +
          natOfWindow a aOff n * natOfWindow b (bOff + i) (n - i)) % natOfWindow m 0 n
  | 0, t, i, ht, hk, hin, htn1, htb => by
    have hie : i = n := by omega
    rw [hie] at hk hin ⊢
    rw [ciosLoop, dite_eq_right (show ¬ n < n by omega)]
    simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, natOfWindow_zero]
    exact ⟨htn1, htb, rfl⟩
  | k + 1, t, i, ht, hk, hin, htn1, htb => by
    by_cases hi : i < n
    · rw [ciosLoop, dite_eq_left hi]
      dsimp only
      let bi : UInt64 := if hb : bOff + i < b.size then b[bOff + i] else 0
      have hbi : bi.toNat = (limbAt b (bOff + i)).toNat := rfl
      let t1 := ciosAddMulLoop t a aOff n 0 bi 0 ht
      have ht1 : n + 2 ≤ t1.size := by
        change n + 2 ≤ (ciosAddMulLoop t a aOff n 0 bi 0 ht).size
        rw [size_ciosAddMulLoop a aOff n bi n t 0 0 ht (by omega)]; exact ht
      obtain ⟨_, _, ht1_eq⟩ := ciosAddMulLoop_spec a aOff n bi n t 0 0 ht (by omega) (by omega) htn1
      rw [Nat.sub_zero, Nat.add_zero, Nat.sub_zero, UInt64.toNat_zero, Nat.add_zero] at ht1_eq
      have ht_eq : natOfWindow t 0 (n + 2) = natOfWindow t 0 (n + 1) :=
        natOfWindow_drop_top_zero t 0 (n + 1) (by rw [Nat.zero_add]; exact htn1)
      have ht1_val : natOfWindow t1 0 (n + 2) =
          natOfWindow t 0 (n + 1) + natOfWindow a aOff n * bi.toNat := by
        rw [← ht_eq]; exact ht1_eq
      let t0 := t1[0]'(by omega)
      let q := t0 * mPrime
      let m0 := m[0]'(by omega)
      let pLo := IxMP.Word.mulWideLo m0 q
      let pHi := IxMP.Word.mulWideHi m0 q
      let k0 := IxMP.Word.addCarryOut pLo t0 0
      let c0 := pHi + k0
      let t2 := ciosReduceLoop t1 m n 1 q c0 ht1 hm
      have ht2 : n + 2 ≤ t2.size := by
        change n + 2 ≤ (ciosReduceLoop t1 m n 1 q c0 ht1 hm).size
        rw [size_ciosReduceLoop m n q hm n t1 1 c0 ht1 (by omega)]; exact ht1
      obtain ⟨_, _, ht2_eq⟩ := ciosReduceLoop_spec m n q hm n t1 1 c0 ht1 (by omega) (by omega) (by omega)
      rw [Nat.sub_self] at ht2_eq
      have hc0_eq : c0.toNat * 2 ^ 64 = m0.toNat * q.toNat + t0.toNat := by
        have ha0 := IxMP.Word.addCarry_spec pLo t0 0
        have hm0 := IxMP.Word.mulWide_spec m0 q
        rw [show carryOf (0 : UInt64).toNat = 0 by decide, Nat.add_zero] at ha0
        have hs0_zero : (IxMP.Word.addCarryLo pLo t0 0).toNat = 0 := by
          have hsum_mod : (m0.toNat * q.toNat + t0.toNat) % 2 ^ 64 = 0 := by
            have hq_val : q.toNat = (t0.toNat * mPrime.toNat) % 2 ^ 64 := UInt64.toNat_mul t0 mPrime
            rw [hq_val, Nat.add_mod, Nat.mul_mod m0.toNat, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
            have hfac : m0.toNat * (t0.toNat * mPrime.toNat) + t0.toNat =
                t0.toNat * (m0.toNat * mPrime.toNat + 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm m0.toNat t0.toNat mPrime.toNat]
            rw [hfac, Nat.mul_mod, hinv, Nat.mul_zero, Nat.zero_mod]
          have htot : (IxMP.Word.addCarryLo pLo t0 0).toNat + (k0.toNat + pHi.toNat) * 2 ^ 64 =
              m0.toNat * q.toNat + t0.toNat := by
            rw [Nat.add_mul, ← Nat.add_assoc, ha0, Nat.add_right_comm pLo.toNat t0.toNat, hm0]
          have hm := congrArg (· % 2 ^ 64) htot
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (UInt64.toNat_lt _), hsum_mod] at hm
          exact hm
        rw [hs0_zero, Nat.zero_add] at ha0
        have hbound : m0.toNat * q.toNat + t0.toNat < 2 ^ 64 * 2 ^ 64 := by
          have hm0l := UInt64.toNat_lt m0
          have hql := UInt64.toNat_lt q
          have ht0l := UInt64.toNat_lt t0
          have hmul : m0.toNat * q.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
            Nat.mul_le_mul (Nat.le_sub_one_of_lt hm0l) (Nat.le_sub_one_of_lt hql)
          have h1 : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) < 2 ^ 64 * 2 ^ 64 := by
            have hB : 2 ≤ 2 ^ 64 := Nat.le_self_pow (by decide) 2
            have := Nat.mul_sub_right_distrib (2 ^ 64) 1 (2 ^ 64 - 1)
            have := Nat.mul_sub_left_distrib (2 ^ 64) (2 ^ 64) 1
            omega
          omega
        have he : (pHi.toNat + k0.toNat) * 2 ^ 64 = m0.toNat * q.toNat + t0.toNat := by
          rw [Nat.add_mul, ha0, Nat.add_comm pLo.toNat t0.toNat, ← Nat.add_assoc,
            Nat.add_right_comm (pHi.toNat * 2 ^ 64) t0.toNat pLo.toNat,
            Nat.add_comm (pHi.toNat * 2 ^ 64) pLo.toNat, hm0]
        have hc0_lt : pHi.toNat + k0.toNat < 2 ^ 64 := by
          apply Nat.lt_of_not_le; intro hge
          have hmul := Nat.mul_le_mul_right (2 ^ 64) hge
          rw [← he] at hbound
          exact Nat.not_lt.mpr hmul hbound
        have hc0_val : c0.toNat = pHi.toNat + k0.toNat := by
          change (pHi + k0).toNat = pHi.toNat + k0.toNat
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt hc0_lt]
        rw [hc0_val]; exact he
      have ht2_full : natOfWindow t2 0 (n + 2) * 2 ^ 64 =
          natOfWindow t1 0 (n + 2) + natOfWindow m 0 n * q.toNat := by
        rw [show n + 3 - 1 = n + 2 by omega, show n + 2 - 1 = n + 1 by omega] at ht2_eq
        have ht1_split : natOfWindow t1 0 (n + 2) =
            t0.toNat + 2 ^ 64 * natOfWindow t1 1 (n + 1) := by
          rw [natOfWindow_succ, limbAt_of_lt (show 0 < t1.size by omega)]
        have hm_split : natOfWindow m 0 n =
            m0.toNat + 2 ^ 64 * natOfWindow m 1 (n - 1) := by
          conv => lhs; rw [show n = (n - 1) + 1 by omega]
          rw [natOfWindow_succ, limbAt_of_lt (show 0 < m.size by omega)]
        have hc' : 2 ^ 64 * c0.toNat = m0.toNat * q.toNat + t0.toNat := by
          rw [Nat.mul_comm]; exact hc0_eq
        calc natOfWindow t2 0 (n + 2) * 2 ^ 64
            = (natOfWindow t1 1 (n + 1) + natOfWindow m 1 (n - 1) * q.toNat + c0.toNat) * 2 ^ 64 :=
                congrArg (· * 2 ^ 64) ht2_eq
          _ = 2 ^ 64 * natOfWindow t1 1 (n + 1) +
                2 ^ 64 * natOfWindow m 1 (n - 1) * q.toNat + 2 ^ 64 * c0.toNat := by
                rw [Nat.add_mul, Nat.add_mul,
                  Nat.mul_comm (natOfWindow t1 1 (n + 1)) (2 ^ 64),
                  Nat.mul_comm c0.toNat (2 ^ 64),
                  Nat.mul_right_comm (natOfWindow m 1 (n - 1)) q.toNat (2 ^ 64),
                  Nat.mul_comm (natOfWindow m 1 (n - 1)) (2 ^ 64)]
          _ = 2 ^ 64 * natOfWindow t1 1 (n + 1) +
                2 ^ 64 * natOfWindow m 1 (n - 1) * q.toNat + (m0.toNat * q.toNat + t0.toNat) := by
                rw [hc']
          _ = (t0.toNat + 2 ^ 64 * natOfWindow t1 1 (n + 1)) +
                (m0.toNat + 2 ^ 64 * natOfWindow m 1 (n - 1)) * q.toNat := by
                rw [Nat.add_mul]; ac_rfl
          _ = natOfWindow t1 0 (n + 2) + natOfWindow m 0 n * q.toNat := by
                rw [← ht1_split, ← hm_split]
      have hM_lt : natOfWindow m 0 n < (2 ^ 64) ^ n := natOfWindow_lt m 0 n
      have hbi_lt := UInt64.toNat_lt bi
      have hq_lt := UInt64.toNat_lt q
      have hsum_lt : natOfWindow t1 0 (n + 2) + natOfWindow m 0 n * q.toNat <
          2 * natOfWindow m 0 n * 2 ^ 64 := by
        rw [ht1_val]
        have h1 : natOfWindow a aOff n * bi.toNat ≤ natOfWindow m 0 n * (2 ^ 64 - 1) :=
          Nat.mul_le_mul (Nat.le_of_lt ha_lt) (by omega)
        have h2 : natOfWindow m 0 n * q.toNat ≤ natOfWindow m 0 n * (2 ^ 64 - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hB : 2 * natOfWindow m 0 n * 2 ^ 64 =
            natOfWindow m 0 n * 2 + natOfWindow m 0 n * (2 ^ 64 - 1) +
            natOfWindow m 0 n * (2 ^ 64 - 1) := by
          have hB2 : 2 ≤ 2 ^ 64 := Nat.le_self_pow (by decide) 2
          rw [Nat.mul_comm 2 (natOfWindow m 0 n), Nat.mul_assoc (natOfWindow m 0 n) 2 (2 ^ 64),
            ← Nat.mul_add, ← Nat.mul_add]
        have hlt_a := Nat.add_lt_add_right ha_lt (natOfWindow m 0 n)
        have hsum1 : natOfWindow t 0 (n + 1) + natOfWindow a aOff n * bi.toNat +
            natOfWindow m 0 n * q.toNat <
            2 * natOfWindow m 0 n + natOfWindow m 0 n * (2 ^ 64 - 1) +
            natOfWindow m 0 n * (2 ^ 64 - 1) :=
          Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le htb h1) h2
        rw [Nat.mul_comm 2 (natOfWindow m 0 n), ← hB] at hsum1
        exact hsum1
      have ht2_lt : natOfWindow t2 0 (n + 2) < 2 * natOfWindow m 0 n :=
        Nat.lt_of_mul_lt_mul_right (by rw [ht2_full]; exact hsum_lt)
      have ht2_n1 : (limbAt t2 (n + 1)).toNat = 0 := by
        have hle_B : 2 * natOfWindow m 0 n ≤ (2 ^ 64) ^ (n + 1) := by
          have h2B : 2 ≤ 2 ^ 64 := Nat.le_self_pow (by decide) 2
          have hs1 : 2 * natOfWindow m 0 n ≤ 2 * (2 ^ 64) ^ n :=
            Nat.mul_le_mul_left 2 (Nat.le_of_lt hM_lt)
          have hs2 : 2 * (2 ^ 64) ^ n ≤ 2 ^ 64 * (2 ^ 64) ^ n :=
            Nat.mul_le_mul_right ((2 ^ 64) ^ n) h2B
          have hs3 : 2 ^ 64 * (2 ^ 64) ^ n = (2 ^ 64) ^ (n + 1) := by
            rw [Nat.pow_succ (2 ^ 64) n, Nat.mul_comm]
          exact Nat.le_trans hs1 (hs3 ▸ hs2)
        have hz := limbAt_zero_of_lt_bound t2 0 (n + 1) (Nat.lt_of_lt_of_le ht2_lt hle_B)
        rwa [Nat.zero_add] at hz
      have ht2_0n1 : natOfWindow t2 0 (n + 1) = natOfWindow t2 0 (n + 2) :=
        (natOfWindow_drop_top_zero t2 0 (n + 1) (by rw [Nat.zero_add]; exact ht2_n1)).symm
      obtain ⟨r1, r2, r3⟩ := ciosLoop_inv a b m aOff bOff n mPrime hm hn hinv ha_lt k t2 (i + 1) ht2
        (by omega) (by omega) ht2_n1 (by rw [ht2_0n1]; exact ht2_lt)
      refine ⟨r1, r2, ?_⟩
      let res := ciosLoop t2 a b m aOff bOff n (i + 1) mPrime ht2 hm
      have hstep := congrArg (fun v => (v * 2 ^ 64) % natOfWindow m 0 n) r3
      rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_succ (2 ^ 64) (n - (i + 1)),
        show (n - (i + 1)).succ = n - i by omega] at hstep
      have ht2_mod : (natOfWindow t2 0 (n + 1) * 2 ^ 64) % natOfWindow m 0 n =
          (natOfWindow t 0 (n + 1) + natOfWindow a aOff n * bi.toNat) % natOfWindow m 0 n := by
        rw [ht2_0n1, ht2_full, ht1_val, Nat.add_mul_mod_self_left]
      have hstep2 : (natOfWindow res 0 (n + 1) * (2 ^ 64) ^ (n - i)) % natOfWindow m 0 n =
          (natOfWindow t 0 (n + 1) + natOfWindow a aOff n * bi.toNat +
            natOfWindow a aOff n * natOfWindow b (bOff + (i + 1)) (n - (i + 1)) * 2 ^ 64) %
            natOfWindow m 0 n := by
        rw [hstep, Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod, ht2_mod, ← Nat.add_mod]
      rw [show (ciosLoop t2 a b m aOff bOff n (i + 1) mPrime ht2 hm) = res from rfl, hstep2]
      apply congrArg (· % natOfWindow m 0 n)
      rw [show n - i = (n - (i + 1)) + 1 by omega, natOfWindow_succ b (bOff + i) _, ← hbi,
        Nat.mul_add, ← Nat.add_assoc,
        Nat.mul_right_comm (natOfWindow a aOff n) (natOfWindow b (bOff + i + 1) (n - (i + 1))) (2 ^ 64),
        Nat.mul_comm (2 ^ 64) (natOfWindow b (bOff + i + 1) (n - (i + 1)))]
      ac_rfl
    · have hie : i = n := by omega
      rw [hie]
      exact ciosLoop_inv a b m aOff bOff n mPrime hm hn hinv ha_lt 0 t n ht (by omega)
        (Nat.le_refl _) htn1 htb

private theorem natOfWindow_zeroPush_zero (dst : Array UInt64) (z : UInt64) (hz : z.toNat = 0) :
    ∀ k : Nat, natOfWindow (zeroPush dst z k) 0 (dst.size + k) = natOfWindow dst 0 dst.size
  | 0 => rfl
  | k + 1 => by
    rw [zeroPush_succ, show dst.size + (k + 1) = (dst.push z).size + k by rw [Array.size_push]; omega,
      natOfWindow_zeroPush_zero (dst.push z) z hz k, Array.size_push,
      natOfWindow_push_eq dst z dst.size 0 (Nat.zero_add _), hz, Nat.mul_zero, Nat.add_zero]

private theorem size_zeroPush_eq (dst : Array UInt64) (z : UInt64) :
    ∀ k : Nat, (zeroPush dst z k).size = dst.size + k
  | 0 => by simp only [zeroPush, Nat.add_zero]
  | k + 1 => by rw [zeroPush_succ, size_zeroPush_eq (dst.push z) z k, Array.size_push]; omega

/-- **Exact specification of `montMulCiosOff`** for odd `m` of `n ≥ 1` limbs. -/
theorem montMulCiosOff_spec (a : Array UInt64) (aOff : Nat) (b : Array UInt64) (bOff : Nat)
    (m : Array UInt64) (mPrime : UInt64) (n : Nat)
    (hn : 0 < n) (hm : n ≤ m.size)
    (hinv : ((m[0]'(by omega)).toNat * mPrime.toNat + 1) % 2 ^ 64 = 0)
    (ha : natOfWindow a aOff n < natOfWindow m 0 n) :
    let res := montMulCiosOff a aOff b bOff m mPrime n
    res.size = n ∧
    natOfWindow res 0 n < natOfWindow m 0 n ∧
    (natOfWindow res 0 n * (2 ^ 64) ^ n) % natOfWindow m 0 n =
      (natOfWindow a aOff n * natOfWindow b bOff n) % natOfWindow m 0 n := by
  dsimp only
  unfold montMulCiosOff
  rw [dite_eq_left hm]
  dsimp only
  let z : UInt64 := mPrime - mPrime
  have hz : z.toNat = 0 := by
    rw [UInt64.toNat_sub]; have := UInt64.toNat_lt mPrime; omega
  let t0 := zeroPush (Array.emptyWithCapacity (n + 2)) z (n + 2)
  have ht0_sz : t0.size = n + 2 := by
    rw [size_zeroPush_eq, size_emptyWithCapacity, Nat.zero_add]
  have ht0_val : natOfWindow t0 0 (n + 2) = 0 := by
    have h := natOfWindow_zeroPush_zero (Array.emptyWithCapacity (n + 2)) z hz (n + 2)
    rw [size_emptyWithCapacity, Nat.zero_add, natOfWindow_zero] at h
    exact h
  have ht0_n1 : (limbAt t0 (n + 1)).toNat = 0 := by
    have h := limbAt_zero_of_lt_bound t0 0 (n + 1) (by rw [ht0_val]; exact Nat.pow_pos (Nat.two_pow_pos 64))
    rwa [Nat.zero_add] at h
  have ht0_0n1 : natOfWindow t0 0 (n + 1) = 0 := by
    have hdrop := natOfWindow_drop_top_zero t0 0 (n + 1) (by rw [Nat.zero_add]; exact ht0_n1)
    rw [← hdrop, ht0_val]
  have hM_pos : 0 < natOfWindow m 0 n := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  obtain ⟨_, ht_lt, ht_mod⟩ := ciosLoop_inv a b m aOff bOff n mPrime hm hn hinv ha
    n t0 0 (by omega) (by omega) (by omega) ht0_n1 (by rw [ht0_0n1]; omega)
  let t := ciosLoop t0 a b m aOff bOff n 0 mPrime (by omega) hm
  have ht_sz : t.size = n + 2 := by
    change (ciosLoop t0 a b m aOff bOff n 0 mPrime (by omega) hm).size = n + 2
    rw [size_ciosLoop a b m aOff bOff n mPrime hm n t0 0 (by omega) (by omega), ht0_sz]
  have ht_lt' : natOfWindow t 0 (n + 1) < 2 * natOfWindow m 0 n := ht_lt
  have ht_mod' : (natOfWindow t 0 (n + 1) * (2 ^ 64) ^ n) % natOfWindow m 0 n =
      (natOfWindow a aOff n * natOfWindow b bOff n) % natOfWindow m 0 n := by
    change (natOfWindow (ciosLoop t0 a b m aOff bOff n 0 mPrime (by omega) hm) 0 (n + 1) * (2 ^ 64) ^ n) %
      natOfWindow m 0 n = _
    have := ht_mod
    rw [show n - 0 = n from Nat.sub_zero n, show bOff + 0 = bOff from Nat.add_zero bOff,
      ht0_0n1, Nat.zero_add] at this
    exact this
  have hM_lt : natOfWindow m 0 n < (2 ^ 64) ^ n := natOfWindow_lt m 0 n
  have hsub_ok : natOfWindow m 0 n ≤ natOfWindow t 0 (n + 1) →
      let t' := subNIn t 0 m 0 n (n + 1) false (by omega) (by omega) (by omega)
      t'.size = n + 2 ∧
      natOfWindow t' 0 n < natOfWindow m 0 n ∧
      (natOfWindow t' 0 n * (2 ^ 64) ^ n) % natOfWindow m 0 n =
        (natOfWindow a aOff n * natOfWindow b bOff n) % natOfWindow m 0 n := by
    intro hge
    let t' := subNIn t 0 m 0 n (n + 1) false (by omega) (by omega) (by omega)
    obtain ⟨hsz', _, _⟩ := subNIn_spec t 0 m 0 n (n + 1) false (by omega) (by omega) (by omega)
    have hv := natOfWindow_subNIn t 0 m 0 n (n + 1) false (by omega) (by omega) (by omega)
      (by simp only [Bool.toNat_false, Nat.add_zero]; exact hge)
    simp only [Bool.toNat_false, Nat.sub_zero] at hv
    change natOfWindow t' 0 (n + 1) = natOfWindow t 0 (n + 1) - natOfWindow m 0 n at hv
    have hdiff_lt : natOfWindow t' 0 (n + 1) < natOfWindow m 0 n := by
      have := ht_lt'; omega
    have htn_0 : (limbAt t' n).toNat = 0 := by
      have h := limbAt_zero_of_lt_bound t' 0 n (Nat.lt_trans hdiff_lt hM_lt)
      rwa [Nat.zero_add] at h
    have heq_n : natOfWindow t' 0 n = natOfWindow t 0 (n + 1) - natOfWindow m 0 n := by
      rw [← natOfWindow_drop_top_zero t' 0 n (by rw [Nat.zero_add]; exact htn_0)]; exact hv
    refine ⟨by omega, by rw [heq_n]; omega, ?_⟩
    rw [heq_n, ← ht_mod']
    have hsplit : natOfWindow t 0 (n + 1) =
        (natOfWindow t 0 (n + 1) - natOfWindow m 0 n) + natOfWindow m 0 n := by omega
    conv => rhs; rw [hsplit]
    rw [Nat.add_mul, Nat.add_mul_mod_self_left]
  let t' := if t[n]'(by omega) ≠ 0 then
      subNIn t 0 m 0 n (n + 1) false (by omega) (by omega) (by omega)
    else match cmpN t 0 m 0 n (by omega) (by omega) with
      | .lt => t
      | _ => subNIn t 0 m 0 n (n + 1) false (by omega) (by omega) (by omega)
  have hcase : ∀ (u : Array UInt64),
      u = t' →
      u.size = n + 2 ∧ natOfWindow u 0 n < natOfWindow m 0 n ∧
      (natOfWindow u 0 n * (2 ^ 64) ^ n) % natOfWindow m 0 n =
        (natOfWindow a aOff n * natOfWindow b bOff n) % natOfWindow m 0 n := by
    intro u hu
    rw [hu]
    dsimp only [t']
    by_cases htn : t[n]'(by omega) ≠ 0
    · rw [ite_eq_left htn]
      apply hsub_ok
      have hsp := natOfWindow_succ_high t 0 n
      rw [Nat.zero_add, limbAt_of_lt (show n < t.size by omega)] at hsp
      have hpos_tn : 1 ≤ (t[n]'(by omega)).toNat := by
        by_cases h0 : (t[n]'(by omega)).toNat = 0
        · exact absurd (UInt64.toNat_inj.mp (h0.trans UInt64.toNat_zero.symm)) htn
        · omega
      have hgeB := Nat.mul_le_mul_left ((2 ^ 64) ^ n) hpos_tn
      rw [Nat.mul_one] at hgeB
      omega
    · have htn_eq0 : t[n]'(by omega) = 0 := Classical.not_not.mp htn
      have htn0 : (limbAt t (0 + n)).toNat = 0 := by
        rw [Nat.zero_add, limbAt_of_lt (show n < t.size by omega), htn_eq0, UInt64.toNat_zero]
      have ht_eq_n : natOfWindow t 0 (n + 1) = natOfWindow t 0 n :=
        natOfWindow_drop_top_zero t 0 n htn0
      rw [ite_eq_right htn, cmpN_eq]
      rcases Nat.lt_trichotomy (natOfWindow t 0 n) (natOfWindow m 0 n) with hlt | heq | hgt
      · rw [Nat.compare_eq_lt.mpr hlt]
        exact ⟨ht_sz, hlt, by rw [← ht_eq_n]; exact ht_mod'⟩
      · rw [Nat.compare_eq_eq.mpr heq]
        exact hsub_ok (by rw [ht_eq_n, heq]; exact Nat.le_refl _)
      · rw [Nat.compare_eq_gt.mpr hgt]
        exact hsub_ok (by rw [ht_eq_n]; omega)
  obtain ⟨hsz', hlt', hmod'⟩ := hcase t' rfl
  obtain ⟨hpsz, hplimb⟩ := popTo_spec n t'.size t' rfl (by omega)
  have heq_win : natOfWindow (popTo t' n) 0 n = natOfWindow t' 0 n :=
    natOfWindow_congr fun i hi => hplimb (0 + i) (by omega)
  change (popTo t' n).size = n ∧
    natOfWindow (popTo t' n) 0 n < natOfWindow m 0 n ∧
    (natOfWindow (popTo t' n) 0 n * (2 ^ 64) ^ n) % natOfWindow m 0 n =
      (natOfWindow a aOff n * natOfWindow b bOff n) % natOfWindow m 0 n
  exact ⟨hpsz, by rw [heq_win]; exact hlt', by rw [heq_win]; exact hmod'⟩

/-- **Exact specification of `montMulCios`** for odd `m` of `n` limbs. -/
theorem montMulCios_spec (a b m : Array UInt64) (mPrime : UInt64) (n : Nat)
    (hn : 0 < n) (hm : m.size = n)
    (hinv : ((m[0]'(by omega)).toNat * mPrime.toNat + 1) % 2 ^ 64 = 0)
    (ha : natOfWindow a 0 n < natOfWindow m 0 n) :
    let res := montMulCios a b m mPrime n
    res.size = n ∧
    natOfWindow res 0 n < natOfWindow m 0 n ∧
    (natOfWindow res 0 n * (2 ^ 64) ^ n) % natOfWindow m 0 n =
      (natOfWindow a 0 n * natOfWindow b 0 n) % natOfWindow m 0 n :=
  montMulCiosOff_spec a 0 b 0 m mPrime n hn (by omega) hinv ha

/-! ## 5. Montgomery representation & `montModPow` -/

private theorem coprime_two_pow_odd (k M : Nat) (hodd : M % 2 = 1) :
    Nat.Coprime (2 ^ k) M := by
  apply Nat.Coprime.pow_left
  unfold Nat.Coprime
  rw [Nat.gcd_rec 2 M, hodd]
  decide

private theorem mont_cancel {M R x y : Nat} (hcop : Nat.Coprime R M)
    (hx : x < M) (h : (x * R) % M = (y * R) % M) : x = y % M := by
  let z := y % M
  have hz : z < M := Nat.mod_lt y (by omega)
  have h' : (x * R) % M = (z * R) % M := by
    rw [h, Nat.mul_mod y R M, ← Nat.mod_mod y M, ← Nat.mul_mod]
  by_cases hle : z ≤ x
  · have hdvd : M ∣ (x - z) * R := by
      have hxR := Nat.div_add_mod (x * R) M
      have hzR := Nat.div_add_mod (z * R) M
      have hge : z * R ≤ x * R := Nat.mul_le_mul_right R hle
      have hqge : z * R / M ≤ x * R / M := Nat.div_le_div_right hge
      refine ⟨x * R / M - z * R / M, ?_⟩
      rw [Nat.sub_mul, Nat.mul_sub_left_distrib]; omega
    have hd : M ∣ x - z := Nat.Coprime.dvd_of_dvd_mul_right hcop.symm hdvd
    have h0 : x - z = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have hdvd : M ∣ (z - x) * R := by
      have hxR := Nat.div_add_mod (x * R) M
      have hzR := Nat.div_add_mod (z * R) M
      have hge : x * R ≤ z * R := Nat.mul_le_mul_right R (by omega)
      have hqge : x * R / M ≤ z * R / M := Nat.div_le_div_right hge
      refine ⟨z * R / M - x * R / M, ?_⟩
      rw [Nat.sub_mul, Nat.mul_sub_left_distrib]; omega
    have hd : M ∣ z - x := Nat.Coprime.dvd_of_dvd_mul_right hcop.symm hdvd
    have h0 : z - x = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

private def MontRep (M R x v : Nat) : Prop := x < M ∧ x = (v * R) % M

private theorem odd_window_of_odd_limb0 (m : Array UInt64) (n : Nat) (hn : 0 < n) (hm : m.size = n)
    (hodd : (m[0]'(by omega)).toNat % 2 = 1) : natOfWindow m 0 n % 2 = 1 := by
  conv => lhs; arg 1; arg 3; rw [show n = (n - 1) + 1 by omega]
  rw [natOfWindow_succ, limbAt_of_lt (show 0 < m.size by omega),
    show 2 ^ 64 = 2 * 2 ^ 63 by decide, Nat.mul_assoc, Nat.add_mul_mod_self_left, hodd]

private theorem montRep_mul {a b m : Array UInt64} {aOff bOff n : Nat} {mPrime : UInt64} {u v : Nat}
    (hn : 0 < n) (hm : m.size = n)
    (hodd : (m[0]'(by omega)).toNat % 2 = 1)
    (hinv : ((m[0]'(by omega)).toNat * mPrime.toNat + 1) % 2 ^ 64 = 0)
    (ha : MontRep (natOfWindow m 0 n) ((2 ^ 64) ^ n) (natOfWindow a aOff n) u)
    (hb : MontRep (natOfWindow m 0 n) ((2 ^ 64) ^ n) (natOfWindow b bOff n) v) :
    let res := montMulCiosOff a aOff b bOff m mPrime n
    res.size = n ∧ MontRep (natOfWindow m 0 n) ((2 ^ 64) ^ n) (natOfWindow res 0 n) (u * v) := by
  obtain ⟨hsz, hlt, hmod⟩ := montMulCiosOff_spec a aOff b bOff m mPrime n hn (by omega) hinv ha.1
  have hModd := odd_window_of_odd_limb0 m n hn hm hodd
  have hcop : Nat.Coprime ((2 ^ 64) ^ n) (natOfWindow m 0 n) := by
    rw [← Nat.pow_mul]; exact coprime_two_pow_odd _ _ hModd
  refine ⟨hsz, hlt, ?_⟩
  apply mont_cancel hcop hlt
  rw [hmod, ha.2, hb.2, Nat.mod_mul_mod, Nat.mul_mod_mod]
  congr 1
  calc u * (2 ^ 64) ^ n * (v * (2 ^ 64) ^ n)
      = u * ((2 ^ 64) ^ n * (v * (2 ^ 64) ^ n)) := Nat.mul_assoc _ _ _
    _ = u * (v * ((2 ^ 64) ^ n * (2 ^ 64) ^ n)) := by
          rw [Nat.mul_left_comm ((2 ^ 64) ^ n) v ((2 ^ 64) ^ n)]
    _ = u * v * (2 ^ 64) ^ n * (2 ^ 64) ^ n := by
          rw [← Nat.mul_assoc u v, Nat.mul_assoc (u * v)]

private theorem size_pushWindowPad (src : Array UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (off : Nat), (pushWindowPad dst src off k).size = dst.size + k
  | 0, dst, _ => by simp only [pushWindowPad, Nat.add_zero]
  | k + 1, dst, off => by
    rw [pushWindowPad, size_pushWindowPad src k _ (off + 1), Array.size_push]; omega

private theorem limbAt_pushWindowPad_lt (src : Array UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (off j : Nat), j < dst.size →
      limbAt (pushWindowPad dst src off k) j = limbAt dst j
  | 0, _, _, _, _ => rfl
  | k + 1, dst, off, j, hj => by
    rw [pushWindowPad, limbAt_pushWindowPad_lt src k _ (off + 1) j (by rw [Array.size_push]; omega),
      limbAt_push, ite_eq_right (by omega)]

private theorem limbAt_pushWindowPad_new (src : Array UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (off i : Nat), i < k →
      limbAt (pushWindowPad dst src off k) (dst.size + i) = limbAt src (off + i)
  | 0, _, _, _, hi => absurd hi (by omega)
  | k + 1, dst, off, 0, _ => by
    rw [pushWindowPad, Nat.add_zero, Nat.add_zero]
    let w : UInt64 := if h : off < src.size then src[off] else 0
    have hlt : dst.size < (dst.push w).size := by rw [Array.size_push]; omega
    change limbAt (pushWindowPad (dst.push w) src (off + 1) k) dst.size = limbAt src off
    rw [limbAt_pushWindowPad_lt src k (dst.push w) (off + 1) dst.size hlt,
      limbAt_push, ite_eq_left rfl]
    rfl
  | k + 1, dst, off, i + 1, hi => by
    rw [pushWindowPad]
    let w : UInt64 := if h : off < src.size then src[off] else 0
    rw [show dst.size + (i + 1) = (dst.push w).size + i by rw [Array.size_push]; omega,
      limbAt_pushWindowPad_new src k (dst.push w) (off + 1) i (by omega),
      show off + 1 + i = off + (i + 1) by omega]

private theorem buildMontTableLoop_spec (baseM m : Array UInt64) (mPrime : UInt64) (n base : Nat)
    (hn : 0 < n) (hm : m.size = n)
    (hodd : (m[0]'(by omega)).toNat % 2 = 1)
    (hinv : ((m[0]'(by omega)).toNat * mPrime.toNat + 1) % 2 ^ 64 = 0)
    (hb : MontRep (natOfWindow m 0 n) ((2 ^ 64) ^ n) (natOfWindow baseM 0 n) base) :
    ∀ (rem : Nat) (tbl : Array UInt64) (k : Nat),
      0 < k → tbl.size = k * n →
      (∀ w, w < k → MontRep (natOfWindow m 0 n) ((2 ^ 64) ^ n) (natOfWindow tbl (w * n) n) (base ^ w)) →
      let out := buildMontTableLoop tbl baseM m mPrime n k rem
      out.size = (k + rem) * n ∧
      (∀ w, w < k + rem → MontRep (natOfWindow m 0 n) ((2 ^ 64) ^ n) (natOfWindow out (w * n) n) (base ^ w))
  | 0, tbl, k, _, hsz, hall => by
    simp only [buildMontTableLoop, Nat.add_zero]; exact ⟨hsz, hall⟩
  | rem + 1, tbl, k, hk, hsz, hall => by
    rw [buildMontTableLoop]
    have hprev := hall (k - 1) (by omega)
    obtain ⟨_, hnext⟩ := montRep_mul hn hm hodd hinv hprev hb
    let next := montMulCiosOff tbl ((k - 1) * n) baseM 0 m mPrime n
    let tbl' := pushWindowPad tbl next 0 n
    have hsz' : tbl'.size = (k + 1) * n := by
      rw [size_pushWindowPad, hsz, Nat.add_mul, Nat.one_mul]
    have hall' : ∀ w, w < k + 1 →
        MontRep (natOfWindow m 0 n) ((2 ^ 64) ^ n) (natOfWindow tbl' (w * n) n) (base ^ w) := by
      intro w hw
      by_cases hlt : w < k
      · have hwin : natOfWindow tbl' (w * n) n = natOfWindow tbl (w * n) n := by
          apply natOfWindow_congr; intro i hi
          apply limbAt_pushWindowPad_lt
          rw [hsz]
          have : (w + 1) * n ≤ k * n := Nat.mul_le_mul_right n (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        rw [hwin]; exact hall w hlt
      · have hwe : w = k := by omega
        rw [hwe]
        have hwin : natOfWindow tbl' (k * n) n = natOfWindow next 0 n := by
          apply natOfWindow_congr; intro i hi
          have h := limbAt_pushWindowPad_new next n tbl 0 i hi
          rw [hsz] at h
          exact h
        rw [hwin, show base ^ k = base ^ (k - 1) * base by
          conv => lhs; rw [show k = (k - 1) + 1 by omega]
          rw [Nat.pow_succ]]
        exact hnext
    have hrec := buildMontTableLoop_spec baseM m mPrime n base hn hm hodd hinv hb rem tbl' (k + 1)
      (by omega) hsz' hall'
    rw [show k + 1 + rem = k + (rem + 1) by omega] at hrec
    exact hrec

private theorem nibble_toNat (word : UInt64) (k : Nat) (hk : k < 16) :
    ((word >>> UInt64.ofNat (k * 4)) &&& 15).toUInt8.toNat = word.toNat / 16 ^ k % 16 := by
  have hk4 : k * 4 < 64 := by omega
  have hsh : (word >>> UInt64.ofNat (k * 4)).toNat = word.toNat / 2 ^ (k * 4) := by
    rw [UInt64.toNat_shiftRight, uint64_toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k * 4 < 2 ^ 64),
      Nat.mod_eq_of_lt hk4, Nat.shiftRight_eq_div_pow]
  have hand : ((word >>> UInt64.ofNat (k * 4)) &&& 15).toNat = word.toNat / 16 ^ k % 16 := by
    rw [UInt64.toNat_and, hsh, show (15 : UInt64).toNat = 2 ^ 4 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 4 = 16 by decide,
      show 2 ^ (k * 4) = 16 ^ k by rw [Nat.mul_comm, Nat.pow_mul]]
  have hlt256 : ((word >>> UInt64.ofNat (k * 4)) &&& 15).toNat < 256 := by
    rw [hand]; have := Nat.mod_lt (word.toNat / 16 ^ k) (by decide : 0 < 16); omega
  rw [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt hlt256, hand]

private theorem montNibbleLoop_spec (tbl m : Array UInt64) (mPrime : UInt64) (n base : Nat)
    (word : UInt64) (hn : 0 < n) (hm : m.size = n)
    (hodd : (m[0]'(by omega)).toNat % 2 = 1)
    (hinv : ((m[0]'(by omega)).toNat * mPrime.toNat + 1) % 2 ^ 64 = 0)
    (htbl : ∀ w, w < 16 → MontRep (natOfWindow m 0 n) ((2 ^ 64) ^ n) (natOfWindow tbl (w * n) n) (base ^ w)) :
    ∀ (k : Nat) (acc : Array UInt64) (e : Nat),
      k ≤ 16 → MontRep (natOfWindow m 0 n) ((2 ^ 64) ^ n) (natOfWindow acc 0 n) (base ^ e) →
      MontRep (natOfWindow m 0 n) ((2 ^ 64) ^ n)
        (natOfWindow (montNibbleLoop acc tbl m mPrime n word k) 0 n)
        (base ^ (e * 16 ^ k + word.toNat % 16 ^ k))
  | 0, acc, e, _, hacc => by
    simp only [montNibbleLoop, Nat.pow_zero, Nat.mul_one, Nat.mod_one, Nat.add_zero]
    exact hacc
  | k + 1, acc, e, hk, hacc => by
    rw [montNibbleLoop]
    obtain ⟨_, h2⟩ := montRep_mul hn hm hodd hinv hacc hacc
    obtain ⟨_, h4⟩ := montRep_mul hn hm hodd hinv h2 h2
    obtain ⟨_, h8⟩ := montRep_mul hn hm hodd hinv h4 h4
    obtain ⟨_, h16⟩ := montRep_mul hn hm hodd hinv h8 h8
    have h16' : MontRep (natOfWindow m 0 n) ((2 ^ 64) ^ n)
        (natOfWindow (montMulCios
          (montMulCios (montMulCios (montMulCios acc acc m mPrime n)
            (montMulCios acc acc m mPrime n) m mPrime n)
            (montMulCios (montMulCios acc acc m mPrime n)
              (montMulCios acc acc m mPrime n) m mPrime n) m mPrime n)
          (montMulCios (montMulCios (montMulCios acc acc m mPrime n)
            (montMulCios acc acc m mPrime n) m mPrime n)
            (montMulCios (montMulCios acc acc m mPrime n)
              (montMulCios acc acc m mPrime n) m mPrime n) m mPrime n) m mPrime n) 0 n)
        (base ^ (e * 16)) := by
      have he : base ^ e * base ^ e * (base ^ e * base ^ e) *
          (base ^ e * base ^ e * (base ^ e * base ^ e)) *
          (base ^ e * base ^ e * (base ^ e * base ^ e) *
            (base ^ e * base ^ e * (base ^ e * base ^ e))) = base ^ (e * 16) := by
        simp only [← Nat.pow_add]; congr 1; omega
      rwa [he] at h16
    let w := ((word >>> UInt64.ofNat (k * 4)) &&& 15).toUInt8.toNat
    have hw_eq : w = word.toNat / 16 ^ k % 16 := nibble_toNat word k (by omega)
    have hw_lt : w < 16 := by rw [hw_eq]; exact Nat.mod_lt _ (by decide)
    let acc4 := montMulCios
      (montMulCios (montMulCios (montMulCios acc acc m mPrime n)
        (montMulCios acc acc m mPrime n) m mPrime n)
        (montMulCios (montMulCios acc acc m mPrime n)
          (montMulCios acc acc m mPrime n) m mPrime n) m mPrime n)
      (montMulCios (montMulCios (montMulCios acc acc m mPrime n)
        (montMulCios acc acc m mPrime n) m mPrime n)
        (montMulCios (montMulCios acc acc m mPrime n)
          (montMulCios acc acc m mPrime n) m mPrime n) m mPrime n) m mPrime n
    have hstep : MontRep (natOfWindow m 0 n) ((2 ^ 64) ^ n)
        (natOfWindow (if w = 0 then acc4 else montMulCiosOff acc4 0 tbl (w * n) m mPrime n) 0 n)
        (base ^ (e * 16 + w)) := by
      by_cases hw0 : w = 0
      · rw [ite_eq_left hw0, hw0, Nat.add_zero]; exact h16'
      · rw [ite_eq_right hw0]
        obtain ⟨_, hm'⟩ := montRep_mul hn hm hodd hinv h16' (htbl w hw_lt)
        rwa [← Nat.pow_add] at hm'
    have hrec := montNibbleLoop_spec tbl m mPrime n base word hn hm hodd hinv htbl k _ (e * 16 + w)
      (by omega) hstep
    have hexp : (e * 16 + w) * 16 ^ k + word.toNat % 16 ^ k =
        e * 16 ^ (k + 1) + word.toNat % 16 ^ (k + 1) := by
      rw [hw_eq, Nat.add_mul, Nat.mul_assoc,
        show 16 * 16 ^ k = 16 ^ (k + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
      have hd : word.toNat % 16 ^ (k + 1) =
          word.toNat / 16 ^ k % 16 * 16 ^ k + word.toNat % 16 ^ k := by
        have hdm := Nat.div_add_mod (word.toNat % 16 ^ (k + 1)) (16 ^ k)
        have hdiv : word.toNat % 16 ^ (k + 1) / 16 ^ k = word.toNat / 16 ^ k % 16 := by
          rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
        have hmd : word.toNat % 16 ^ (k + 1) % 16 ^ k = word.toNat % 16 ^ k := by
          rw [Nat.pow_succ, Nat.mod_mul_right_mod]
        rw [hdiv, hmd, Nat.mul_comm (16 ^ k)] at hdm
        exact hdm.symm
      omega
    rwa [hexp] at hrec

private theorem montExpLimbLoop_spec (tbl exp m : Array UInt64) (mPrime : UInt64) (n base : Nat)
    (hn : 0 < n) (hm : m.size = n)
    (hodd : (m[0]'(by omega)).toNat % 2 = 1)
    (hinv : ((m[0]'(by omega)).toNat * mPrime.toNat + 1) % 2 ^ 64 = 0)
    (htbl : ∀ w, w < 16 → MontRep (natOfWindow m 0 n) ((2 ^ 64) ^ n) (natOfWindow tbl (w * n) n) (base ^ w)) :
    ∀ (i : Nat) (acc : Array UInt64) (e : Nat),
      MontRep (natOfWindow m 0 n) ((2 ^ 64) ^ n) (natOfWindow acc 0 n) (base ^ e) →
      MontRep (natOfWindow m 0 n) ((2 ^ 64) ^ n)
        (natOfWindow (montExpLimbLoop acc tbl exp m mPrime n i) 0 n)
        (base ^ (e * (2 ^ 64) ^ i + natOfWindow exp 0 i))
  | 0, acc, e, hacc => by
    simp only [montExpLimbLoop, Nat.pow_zero, Nat.mul_one, natOfWindow_zero, Nat.add_zero]
    exact hacc
  | i + 1, acc, e, hacc => by
    rw [montExpLimbLoop]
    let word : UInt64 := if hi : i < exp.size then exp[i] else 0
    have hword : word.toNat = (limbAt exp i).toNat := rfl
    have hnib := montNibbleLoop_spec tbl m mPrime n base word hn hm hodd hinv htbl 16 acc e
      (Nat.le_refl _) hacc
    rw [show 16 ^ 16 = 2 ^ 64 by rw [show 16 = 2 ^ 4 by decide, ← Nat.pow_mul],
      Nat.mod_eq_of_lt (UInt64.toNat_lt word)] at hnib
    have hrec := montExpLimbLoop_spec tbl exp m mPrime n base hn hm hodd hinv htbl i _
      (e * 2 ^ 64 + word.toNat) hnib
    have hexp : (e * 2 ^ 64 + word.toNat) * (2 ^ 64) ^ i + natOfWindow exp 0 i =
        e * (2 ^ 64) ^ (i + 1) + natOfWindow exp 0 (i + 1) := by
      have hpow : 2 ^ 64 * (2 ^ 64) ^ i = (2 ^ 64) ^ (i + 1) := by
        rw [Nat.pow_succ (2 ^ 64) i, Nat.mul_comm]
      rw [natOfWindow_succ_high, Nat.zero_add, hword, Nat.add_mul, Nat.mul_assoc, hpow,
        Nat.mul_comm ((2 ^ 64) ^ i) (limbAt exp i).toNat]
      omega
    rwa [hexp] at hrec

/-! ## 6. Even-modulus binary fallback -/

private theorem modPowBitSq_spec (b m : Natural) :
    ∀ k : Nat, (modPowBitSq b m k).toNat = b.toNat ^ 2 ^ k % m.toNat ∨
      (k = 0 ∧ (modPowBitSq b m k).toNat = b.toNat)
  | 0 => Or.inr ⟨rfl, rfl⟩
  | k + 1 => by
    left
    rw [modPowBitSq]
    rcases modPowBitSq_spec (Natural.mod (mulFast b b) m) m k with h | ⟨hk0, h⟩
    · rw [h, toNat_mod, toNat_mulFast, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod,
        ← Nat.pow_two, ← Nat.pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
    · subst hk0
      rw [h, toNat_mod, toNat_mulFast, ← Nat.pow_two]

private theorem modPowBitSq_eq (b m : Natural) (k : Nat) (hk : 0 < k) :
    (modPowBitSq b m k).toNat = b.toNat ^ 2 ^ k % m.toNat := by
  rcases modPowBitSq_spec b m k with h | ⟨hk0, _⟩
  · exact h
  · omega

private theorem modPowWordLoop_spec (mod : Natural) :
    ∀ (k : Nat) (acc base : Natural) (word : UInt64),
      acc.toNat < mod.toNat →
      (modPowWordLoop acc base mod word k).toNat =
        (acc.toNat * base.toNat ^ (word.toNat % 2 ^ k)) % mod.toNat
  | 0, acc, base, word, hacc => by
    simp only [modPowWordLoop, Nat.pow_zero, Nat.mod_one, Nat.mul_one]
    exact (Nat.mod_eq_of_lt hacc).symm
  | k + 1, acc, base, word, hacc => by
    rw [modPowWordLoop]
    have hbit : ((word &&& 1) = 1) ↔ word.toNat % 2 = 1 := by
      constructor
      · intro he
        have := congrArg UInt64.toNat he
        rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod] at this
        exact this
      · intro hm1
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod, hm1]
    have hshr : (word >>> 1).toNat = word.toNat / 2 := by
      rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat = 1 by decide,
        Nat.mod_eq_of_lt (by decide : 1 < 64), Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hmod_lt : 0 < mod.toNat := by omega
    have hacc'_lt : (if (word &&& 1) = 1 then Natural.mod (mulFast acc base) mod else acc).toNat <
        mod.toNat := by
      by_cases hb : (word &&& 1) = 1
      · rw [ite_eq_left hb, toNat_mod]; exact Nat.mod_lt _ hmod_lt
      · rw [ite_eq_right hb]; exact hacc
    rw [modPowWordLoop_spec mod k _ _ (word >>> 1) hacc'_lt, toNat_mod, toNat_mulFast, hshr]
    have hsplit : word.toNat % 2 ^ (k + 1) = word.toNat % 2 + 2 * (word.toNat / 2 % 2 ^ k) := by
      have hd := Nat.div_add_mod (word.toNat % 2 ^ (k + 1)) 2
      have hdiv : word.toNat % 2 ^ (k + 1) / 2 = word.toNat / 2 % 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
      have hm2 : word.toNat % 2 ^ (k + 1) % 2 = word.toNat % 2 := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_mod]
      omega
    have hsq_mod : (base.toNat * base.toNat % mod.toNat) ^ (word.toNat / 2 % 2 ^ k) % mod.toNat =
        base.toNat ^ (2 * (word.toNat / 2 % 2 ^ k)) % mod.toNat := by
      rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
    rw [Nat.mul_mod, hsq_mod, ← Nat.mul_mod]
    by_cases hb : (word &&& 1) = 1
    · rw [ite_eq_left hb, toNat_mod, toNat_mulFast, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_assoc, hsplit, hbit.mp hb, Nat.pow_add, Nat.pow_one]
    · rw [ite_eq_right hb]
      have hm0 : word.toNat % 2 = 0 := by
        have := Nat.mod_lt word.toNat (by decide : 0 < 2)
        have hne : word.toNat % 2 ≠ 1 := fun h => hb (hbit.mpr h)
        omega
      rw [hsplit, hm0, Nat.zero_add]

private theorem modPowLimbLoop_spec (mod : Natural) (exp : Array UInt64) :
    ∀ (k : Nat) (acc base : Natural) (i : Nat),
      exp.size - i ≤ k → acc.toNat < mod.toNat →
      (modPowLimbLoop acc base mod exp i).toNat =
        (acc.toNat * base.toNat ^ natOfWindow exp i (exp.size - i)) % mod.toNat
  | 0, acc, base, i, hk, hacc => by
    rw [modPowLimbLoop, dite_eq_right (show ¬ i < exp.size by omega),
      show exp.size - i = 0 by omega, natOfWindow_zero, Nat.pow_zero, Nat.mul_one,
      Nat.mod_eq_of_lt hacc]
  | k + 1, acc, base, i, hk, hacc => by
    by_cases hi : i < exp.size
    · rw [modPowLimbLoop, dite_eq_left hi]
      have hmod_lt : 0 < mod.toNat := by omega
      have hacc'_val := modPowWordLoop_spec mod 64 acc base exp[i] hacc
      rw [Nat.mod_eq_of_lt (UInt64.toNat_lt exp[i])] at hacc'_val
      have hacc'_lt : (modPowWordLoop acc base mod exp[i] 64).toNat < mod.toNat := by
        rw [hacc'_val]; exact Nat.mod_lt _ hmod_lt
      have hbase'_val := modPowBitSq_eq base mod 64 (by decide)
      rw [modPowLimbLoop_spec mod exp k _ _ (i + 1) (by omega) hacc'_lt, hacc'_val, hbase'_val]
      rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod,
        ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add,
        show exp.size - i = (exp.size - (i + 1)) + 1 by omega, natOfWindow_succ,
        limbAt_of_lt hi]
    · rw [modPowLimbLoop, dite_eq_right hi,
        show exp.size - i = 0 by omega, natOfWindow_zero, Nat.pow_zero, Nat.mul_one,
        Nat.mod_eq_of_lt hacc]

/-! ## 7. Capstone theorems -/

private theorem toNat_eq_zero_of_sz0 {x : Natural} (h : x.limbs.size = 0) : x.toNat = 0 := by
  unfold Natural.toNat; rw [natOfLimbs_toList, h, natOfWindow_zero]

private theorem toNat_eq_one_of_sz1 {x : Natural} (hs : x.limbs.size = 1)
    (hw : x.limbs[0]'(by omega) = 1) : x.toNat = 1 := by
  unfold Natural.toNat
  rw [natOfLimbs_toList, show natOfWindow x.limbs 0 x.limbs.size = natOfWindow x.limbs 0 1 by rw [hs],
    natOfWindow_succ, natOfWindow_zero, Nat.mul_zero, Nat.add_zero,
    limbAt_of_lt (by omega), hw, UInt64.toNat_one]

private theorem natOfWindow_zero_above (a : Array UInt64) :
    ∀ (off len : Nat), a.size ≤ off → natOfWindow a off len = 0
  | _, 0, _ => rfl
  | off, len + 1, hoff => by
    rw [natOfWindow_succ, limbAt_of_le hoff, UInt64.toNat_zero, Nat.zero_add,
      natOfWindow_zero_above a (off + 1) len (by omega), Nat.mul_zero]

private theorem natOfWindow_eq_toNat_of_le (x : Natural) (n : Nat) (h : x.limbs.size ≤ n) :
    natOfWindow x.limbs 0 n = x.toNat := by
  rw [Natural.toNat, natOfLimbs_toList,
    show n = x.limbs.size + (n - x.limbs.size) by omega,
    natOfWindow_add,
    natOfWindow_zero_above x.limbs (0 + x.limbs.size) (n - x.limbs.size) (by rw [Nat.zero_add]; exact Nat.le_refl _),
    Nat.mul_zero, Nat.add_zero]

private theorem size_le_of_toNat_lt_bound (x : Natural) (n : Nat)
    (h : x.toNat < (2 ^ 64) ^ n) : x.limbs.size ≤ n := by
  by_cases hle : x.limbs.size ≤ n
  · exact hle
  · exfalso
    have hlb := le_natOfLimbs_of_canonical x.limbs x.canonical (by omega)
    have hp : (2 ^ 64) ^ n ≤ (2 ^ 64) ^ (x.limbs.size - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    unfold Natural.toNat at h
    omega

/-- **`montModPow` computes `base ^ exp % mod` for all `mod > 0`.** -/
theorem toNat_montModPow (base exp mod : Natural) (hm : 0 < mod.toNat) :
    (montModPow base exp mod).toNat = base.toNat ^ exp.toNat % mod.toNat := by
  unfold montModPow
  by_cases h0 : mod.limbs.size = 0
  · exfalso; rw [toNat_eq_zero_of_sz0 h0] at hm; omega
  rw [dite_eq_right h0]
  by_cases h1 : mod.limbs.size = 1 ∧ mod.limbs[0]'(by omega) = 1
  · rw [dite_eq_left h1, toNat_ofNat, toNat_eq_one_of_sz1 h1.1 h1.2, Nat.mod_one]
  rw [dite_eq_right h1]
  have hm_ge2 : 2 ≤ mod.toNat := by
    by_cases hlt : 2 ≤ mod.toNat
    · exact hlt
    exfalso
    have hmeq1 : mod.toNat = 1 := by omega
    have hsz1 : mod.limbs.size = 1 := by
      have hle := size_le_of_toNat_lt_bound mod 1 (by rw [hmeq1, Nat.pow_one]; exact Nat.one_lt_two_pow (by decide))
      omega
    have hw : mod.limbs[0]'(by omega) = 1 := by
      apply UInt64.toNat_inj.mp
      have hval : mod.toNat = (mod.limbs[0]'(by omega)).toNat := by
        unfold Natural.toNat
        rw [natOfLimbs_toList,
          show natOfWindow mod.limbs 0 mod.limbs.size = natOfWindow mod.limbs 0 1 by rw [hsz1],
          natOfWindow_succ, natOfWindow_zero, Nat.mul_zero, Nat.add_zero, limbAt_of_lt (by omega)]
      rw [← hval, hmeq1, UInt64.toNat_one]
    exact h1 ⟨hsz1, hw⟩
  by_cases he0 : exp.limbs.size = 0
  · rw [ite_eq_left he0, toNat_eq_zero_of_sz0 he0, Nat.pow_zero, toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  rw [ite_eq_right he0]
  let m0 := mod.limbs[0]'(by omega)
  by_cases heven : (m0 &&& 1) = 0
  · rw [ite_eq_left heven]
    have hspec := modPowLimbLoop_spec mod exp.limbs exp.limbs.size (ofNat 1)
      (Natural.mod base mod) 0 (by omega) (by rw [toNat_ofNat]; omega)
    rw [hspec, toNat_ofNat, Nat.one_mul, toNat_mod, Nat.sub_zero,
      ← natOfLimbs_toList, ← Natural.toNat, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
  · rw [ite_eq_right heven]
    dsimp only
    have hodd : m0.toNat % 2 = 1 := by
      have := Nat.mod_lt m0.toNat (by decide : 0 < 2)
      by_cases h1m : m0.toNat % 2 = 1
      · exact h1m
      exfalso; apply heven; apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod, UInt64.toNat_zero]
      omega
    let n := mod.limbs.size
    let m := mod.limbs
    let mPrime := montInv64 m0
    have hn : 0 < n := by omega
    have hinv : ((m[0]'(by omega)).toNat * mPrime.toNat + 1) % 2 ^ 64 = 0 := montInv64_spec m0 hodd
    have hM_eq : natOfWindow m 0 n = mod.toNat := by
      rw [Natural.toNat, natOfLimbs_toList]
    have hModd := odd_window_of_odd_limb0 m n hn rfl hodd
    have hcop : Nat.Coprime ((2 ^ 64) ^ n) (natOfWindow m 0 n) := by
      rw [← Nat.pow_mul]; exact coprime_two_pow_odd _ _ hModd
    let R := (2 ^ 64) ^ n
    let r2 := Natural.mod (shiftLeft (ofNat 1) (128 * n)) mod
    have hr2_val : r2.toNat = (R * R) % natOfWindow m 0 n := by
      have hRR : 2 ^ (128 * n) = R * R := by
        change 2 ^ (128 * n) = (2 ^ 64) ^ n * (2 ^ 64) ^ n
        rw [← Nat.pow_mul 2 64 n, ← Nat.pow_add 2 (64 * n) (64 * n),
          show 64 * n + 64 * n = 128 * n by omega]
      rw [toNat_mod, toNat_shiftLeft, toNat_ofNat, Nat.one_mul, hM_eq, hRR]
    have h1_win : natOfWindow (ofNat 1).limbs 0 n = 1 := by
      have h1lt : (ofNat 1).toNat < (2 ^ 64) ^ 1 := by
        rw [toNat_ofNat, Nat.pow_one]; exact Nat.one_lt_two_pow (by decide)
      have hsz1 : (ofNat 1).limbs.size ≤ n :=
        Nat.le_trans (size_le_of_toNat_lt_bound (ofNat 1) 1 h1lt) hn
      rw [natOfWindow_eq_toNat_of_le (ofNat 1) n hsz1, toNat_ofNat]
    have h1_lt : natOfWindow (ofNat 1).limbs 0 n < natOfWindow m 0 n := by
      rw [h1_win, hM_eq]; exact Nat.lt_of_lt_of_le (by decide : 1 < 2) hm_ge2
    have hM_lt : natOfWindow m 0 n < (2 ^ 64) ^ n := natOfWindow_lt m 0 n
    have hr2_win : natOfWindow r2.limbs 0 n = r2.toNat :=
      natOfWindow_eq_toNat_of_le r2 n (size_le_of_toNat_lt_bound r2 n (by
        rw [toNat_mod]; exact Nat.lt_trans (Nat.mod_lt _ hm) (by rwa [← hM_eq])))
    let oneM := montMulCios (ofNat 1).limbs r2.limbs m mPrime n
    have honeM_rep : MontRep (natOfWindow m 0 n) R (natOfWindow oneM 0 n) 1 := by
      obtain ⟨_, hlt, hmod⟩ := montMulCios_spec (ofNat 1).limbs r2.limbs m mPrime n hn rfl hinv h1_lt
      refine ⟨hlt, mont_cancel hcop hlt ?_⟩
      rw [hmod, h1_win, hr2_win, hr2_val, Nat.one_mul, Nat.mod_mod, Nat.one_mul]
    let baseMod := Natural.mod base mod
    have hbw : natOfWindow baseMod.limbs 0 n = base.toNat % mod.toNat := by
      rw [natOfWindow_eq_toNat_of_le baseMod n (size_le_of_toNat_lt_bound baseMod n (by
        rw [toNat_mod]; exact Nat.lt_trans (Nat.mod_lt _ hm) (by rwa [← hM_eq]))), toNat_mod]
    have hbm_lt : natOfWindow baseMod.limbs 0 n < natOfWindow m 0 n := by
      rw [hbw, hM_eq]; exact Nat.mod_lt _ hm
    let baseM := montMulCios baseMod.limbs r2.limbs m mPrime n
    have hbaseM_rep : MontRep (natOfWindow m 0 n) R (natOfWindow baseM 0 n) base.toNat := by
      obtain ⟨_, hlt, hmod⟩ := montMulCios_spec baseMod.limbs r2.limbs m mPrime n hn rfl hinv hbm_lt
      refine ⟨hlt, mont_cancel hcop hlt ?_⟩
      rw [hmod, hbw, hr2_win, hr2_val, ← hM_eq, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
    let tbl0 := pushWindowPad (Array.emptyWithCapacity (16 * n)) oneM 0 n
    let tbl1 := pushWindowPad tbl0 baseM 0 n
    have ht0_sz : tbl0.size = n := by rw [size_pushWindowPad, size_emptyWithCapacity, Nat.zero_add]
    have ht1_sz : tbl1.size = 2 * n := by rw [size_pushWindowPad, ht0_sz, Nat.two_mul]
    have htbl1 : ∀ w, w < 2 →
        MontRep (natOfWindow m 0 n) R (natOfWindow tbl1 (w * n) n) (base.toNat ^ w) := by
      intro w hw
      match w with
      | 0 =>
        have hwin : natOfWindow tbl1 (0 * n) n = natOfWindow oneM 0 n := by
          apply natOfWindow_congr; intro i hi
          rw [Nat.zero_mul, limbAt_pushWindowPad_lt baseM n tbl0 0 (0 + i) (by omega)]
          have := limbAt_pushWindowPad_new oneM n (Array.emptyWithCapacity (16 * n)) 0 i hi
          rw [size_emptyWithCapacity, Nat.zero_add] at this
          simp only [Nat.zero_add]; exact this
        rw [hwin, Nat.pow_zero]; exact honeM_rep
      | 1 =>
        have hwin : natOfWindow tbl1 (1 * n) n = natOfWindow baseM 0 n := by
          apply natOfWindow_congr; intro i hi
          have := limbAt_pushWindowPad_new baseM n tbl0 0 i hi
          rw [ht0_sz, Nat.zero_add] at this
          rw [Nat.one_mul, Nat.zero_add]; exact this
        rw [hwin, Nat.pow_one]; exact hbaseM_rep
      | _ + 2 => omega
    have htbl := (buildMontTableLoop_spec baseM m mPrime n base.toNat hn rfl hodd hinv hbaseM_rep
      14 tbl1 2 (by decide) ht1_sz htbl1).2
    have htbl_eq : buildMontTable oneM baseM m mPrime n =
        buildMontTableLoop tbl1 baseM m mPrime n 2 14 := rfl
    rw [← htbl_eq] at htbl
    have hexp_rep := montExpLimbLoop_spec (buildMontTable oneM baseM m mPrime n) exp.limbs m mPrime
      n base.toNat hn rfl hodd hinv htbl exp.limbs.size oneM 0 (by rwa [Nat.pow_zero])
    rw [Nat.zero_mul, Nat.zero_add,
      show natOfWindow exp.limbs 0 exp.limbs.size = exp.toNat from by rw [Natural.toNat, natOfLimbs_toList]] at hexp_rep
    let acc := montExpLimbLoop oneM (buildMontTable oneM baseM m mPrime n) exp.limbs m mPrime n
      exp.limbs.size
    obtain ⟨hfsz, hflt, hfmod⟩ := montMulCios_spec acc (ofNat 1).limbs m mPrime n hn rfl hinv hexp_rep.1
    rw [toNat_ofLimbs, natOfLimbs_toList, hfsz, ← hM_eq]
    apply mont_cancel hcop hflt
    rw [hfmod, h1_win, Nat.mul_one, hexp_rep.2, Nat.mod_mod]

/-- **`montModPow` computes `if mod = 0 then 0 else base ^ exp % mod`.** -/
theorem toNat_montModPow_all (base exp mod : Natural) :
    (montModPow base exp mod).toNat = if mod.toNat = 0 then 0 else base.toNat ^ exp.toNat % mod.toNat := by
  by_cases h0 : mod.toNat = 0
  · rw [ite_eq_left h0]
    have hsz : mod.limbs.size = 0 := by
      by_cases hne : mod.limbs.size = 0
      · exact hne
      exfalso
      have hge := le_natOfLimbs_of_canonical mod.limbs mod.canonical (by omega)
      have hp : 0 < (2 ^ 64) ^ (mod.limbs.size - 1) := Nat.pow_pos (by decide)
      unfold Natural.toNat at h0; omega
    unfold montModPow
    rw [dite_eq_left hsz, toNat_ofNat]
  · rw [ite_eq_right h0]
    exact toNat_montModPow base exp mod (Nat.pos_of_ne_zero h0)

end IxMP.Mpn

/-- info: 'IxMP.Mpn.montInv64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Mpn.montInv64_spec

/-- info: 'IxMP.Mpn.montMulCios_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Mpn.montMulCios_spec

/-- info: 'IxMP.Mpn.toNat_montModPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Mpn.toNat_montModPow

/-- info: 'IxMP.Mpn.toNat_montModPow_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Mpn.toNat_montModPow_all
