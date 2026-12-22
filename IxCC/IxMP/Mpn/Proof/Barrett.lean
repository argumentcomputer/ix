import IxMP.Mpn.Barrett
import IxMP.Spec.Check
import IxMP.Nat.Proof.Add
import IxMP.Nat.Proof.Sub
import IxMP.Nat.Proof.Cmp
import IxMP.Nat.Proof.Bits
import IxMP.Nat.Proof.MulFast
import IxMP.Nat.Proof.Div
import IxMP.Mpn.Proof.Shift

/-!
# Soundness of Barrett / Newton division (`IxMP.Mpn.Proof.Barrett`)

Proves `barrettDivModNorm_ok` and `barrettDivMod_ok` unconditionally: `invertAppr` is treated as
an untrusted oracle whose output is checked against `q * y + r = x ∧ r < y` (with fallback to
`divModBZ` / `divModFast`).
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec
open IxMP.Natural

private theorem toNat_pos_of_size_ne {y : Natural} (h : ¬ y.limbs.size = 0) : 0 < y.toNat := by
  have hge := le_natOfLimbs_of_canonical y.limbs y.canonical (by omega)
  have hp : 0 < (2 ^ 64) ^ (y.limbs.size - 1) := Nat.pow_pos (by decide)
  unfold Natural.toNat
  omega

private theorem toNat_eq_zero_of_size_eq {y : Natural} (h : y.limbs.size = 0) : y.toNat = 0 := by
  unfold Natural.toNat
  rw [natOfLimbs_toList, h, natOfWindow_zero]

private theorem toList_takeLimbsLoop (src : Array UInt64) (n : Nat) (hn : n ≤ src.size) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat), n - i = k →
      (takeLimbsLoop dst src i n).toList = dst.toList ++ (src.toList.drop i).take (n - i) := by
  intro k
  induction k with
  | zero =>
    intro dst i hk
    rw [takeLimbsLoop, dite_eq_right (show ¬ i < n by omega), hk, List.take_zero, List.append_nil]
  | succ k ih =>
    intro dst i hk
    have hi : i < n := by omega
    have hs : i < src.size := by omega
    rw [takeLimbsLoop, dite_eq_left hi, dite_eq_left hs, ih (dst.push src[i]) (i + 1) (by omega),
      Array.toList_push, List.append_assoc]
    congr 1
    have hdrop : src.toList.drop i = src[i] :: src.toList.drop (i + 1) := by
      conv => lhs; rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hs)]
      rw [Array.getElem_toList]
    rw [hdrop, hk, List.take_succ_cons, show n - (i + 1) = k by omega]
    rfl

private theorem toNat_loNat_eq (x : Natural) (m : Nat) :
    (loNat x m).toNat = natOfLimbs (x.limbs.toList.take m) := by
  unfold loNat
  dsimp only
  rw [toNat_ofLimbs, toList_takeLimbsLoop x.limbs (min m x.limbs.size) (Nat.min_le_right _ _) _ _ 0
    (Nat.sub_zero _), List.drop_zero, Nat.sub_zero]
  change natOfLimbs ([] ++ x.limbs.toList.take (min m x.limbs.size)) = _
  rw [List.nil_append]
  by_cases hm : m ≤ x.limbs.size
  · rw [Nat.min_eq_left hm]
  · rw [Nat.min_eq_right (by omega),
      List.take_of_length_le (by rw [Array.length_toList]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [Array.length_toList]; omega)]

private theorem toNat_hiNat_eq (x : Natural) (m : Nat) :
    (hiNat x m).toNat = x.toNat / (2 ^ 64) ^ m := by
  unfold hiNat
  rw [toNat_ofLimbs, toList_appendFrom _ _ _ _ rfl]
  change natOfLimbs ([] ++ x.limbs.toList.drop m) = _
  rw [List.nil_append, natOfLimbs_drop, Natural.toNat]

private theorem toNat_loNat_add_hiNat (x : Natural) (m : Nat) :
    (hiNat x m).toNat * (2 ^ 64) ^ m + (loNat x m).toNat = x.toNat := by
  rw [toNat_hiNat_eq, toNat_loNat_eq]
  have hsplit : x.limbs.toList = x.limbs.toList.take m ++ x.limbs.toList.drop m :=
    (List.take_append_drop m x.limbs.toList).symm
  have hx : x.toNat =
      natOfLimbs (x.limbs.toList.take m) +
      (2 ^ 64) ^ (x.limbs.toList.take m).length * natOfLimbs (x.limbs.toList.drop m) := by
    unfold Natural.toNat
    conv => lhs; rw [hsplit]
    exact natOfLimbs_append _ _
  have hdiv := natOfLimbs_drop x.limbs.toList m
  by_cases hm : m ≤ x.limbs.toList.length
  · rw [List.length_take_of_le hm] at hx
    rw [show x.toNat / (2 ^ 64) ^ m = natOfLimbs (x.limbs.toList.drop m) from hdiv.symm,
      Nat.mul_comm (natOfLimbs (x.limbs.toList.drop m)) ((2 ^ 64) ^ m)]
    omega
  · have hd : x.limbs.toList.drop m = [] := List.drop_eq_nil_of_le (by omega)
    have ht : x.limbs.toList.take m = x.limbs.toList := List.take_of_length_le (by omega)
    rw [Natural.toNat, ← hdiv, hd, ht]
    simp only [natOfLimbs, Nat.zero_mul, Nat.zero_add]

private theorem toNat_zeroPush_eq (dst : Array UInt64) (z : UInt64) (hz : z.toNat = 0) :
    ∀ k : Nat, natOfLimbs (zeroPush dst z k).toList = natOfLimbs dst.toList
  | 0 => rfl
  | k + 1 => by
    rw [zeroPush, toNat_zeroPush_eq (dst.push z) z hz k, Array.toList_push, natOfLimbs_append]
    simp only [natOfLimbs, hz, Nat.mul_zero, Nat.add_zero]

private theorem length_zeroPush (dst : Array UInt64) (z : UInt64) :
    ∀ k : Nat, (zeroPush dst z k).toList.length = dst.toList.length + k
  | 0 => rfl
  | k + 1 => by
    rw [zeroPush, length_zeroPush (dst.push z) z k, Array.toList_push, List.length_append,
      List.length_singleton]
    omega

private theorem toNat_shiftAddNat_eq (hi lo : Natural) (m : Nat) :
    (shiftAddNat hi lo m).toNat = hi.toNat * (2 ^ 64) ^ m + lo.toNat := by
  unfold shiftAddNat
  by_cases hh : hi.limbs.size = 0
  · rw [ite_eq_left hh, toNat_eq_zero_of_size_eq hh, Nat.zero_mul, Nat.zero_add]
  · rw [ite_eq_right hh]
    have hz : (UInt64.ofNat m - UInt64.ofNat m).toNat = 0 := by
      rw [Mpn.u64_toNat_sub]
      have := UInt64.toNat_lt (UInt64.ofNat m)
      omega
    by_cases hlm : lo.limbs.size ≤ m
    · rw [ite_eq_left hlm]
      dsimp only
      rw [toNat_ofLimbs, toList_appendFrom _ _ _ 0 rfl, List.drop_zero, natOfLimbs_append]
      have hlen : (zeroPush (appendFrom (Array.emptyWithCapacity (m + hi.limbs.size)) lo.limbs 0)
          (UInt64.ofNat m - UInt64.ofNat m) (m - lo.limbs.size)).toList.length = m := by
        rw [length_zeroPush, toList_appendFrom _ _ _ 0 rfl, List.drop_zero]
        change ([] ++ lo.limbs.toList).length + (m - lo.limbs.size) = m
        rw [List.nil_append, Array.length_toList]
        omega
      have hval : natOfLimbs (zeroPush (appendFrom (Array.emptyWithCapacity (m + hi.limbs.size))
          lo.limbs 0) (UInt64.ofNat m - UInt64.ofNat m) (m - lo.limbs.size)).toList = lo.toNat := by
        rw [toNat_zeroPush_eq _ _ hz, toList_appendFrom _ _ _ 0 rfl, List.drop_zero]
        change natOfLimbs ([] ++ lo.limbs.toList) = _
        rw [List.nil_append]
        rfl
      rw [hlen, hval]
      change lo.toNat + (2 ^ 64) ^ m * hi.toNat = hi.toNat * (2 ^ 64) ^ m + lo.toNat
      rw [Nat.mul_comm ((2 ^ 64) ^ m) hi.toNat, Nat.add_comm]
    · rw [ite_eq_right hlm]
      dsimp only
      rw [toNat_add, toNat_ofLimbs, toList_appendFrom _ _ _ 0 rfl, List.drop_zero, natOfLimbs_append]
      have hlen : (zeroPush (Array.emptyWithCapacity (m + hi.limbs.size))
          (UInt64.ofNat m - UInt64.ofNat m) m).toList.length = m := by
        rw [length_zeroPush]
        change ([] : List UInt64).length + m = m
        simp only [List.length_nil, Nat.zero_add]
      have hval : natOfLimbs (zeroPush (Array.emptyWithCapacity (m + hi.limbs.size))
          (UInt64.ofNat m - UInt64.ofNat m) m).toList = 0 := by
        rw [toNat_zeroPush_eq _ _ hz]
        rfl
      rw [hlen, hval, Nat.zero_add]
      change (2 ^ 64) ^ m * hi.toNat + lo.toNat = hi.toNat * (2 ^ 64) ^ m + lo.toNat
      rw [Nat.mul_comm ((2 ^ 64) ^ m) hi.toNat]

private theorem barrettAdjustUp_ok : ∀ (fuel : Nat) (x y q r : Natural),
    0 < y.toNat → q.toNat * y.toNat + r.toNat = x.toNat →
    DivModOk x.toNat y.toNat (barrettAdjustUp fuel x y q r).q.toNat (barrettAdjustUp fuel x y q r).r.toNat
  | 0, x, y, q, r, hy, heq => by
    unfold barrettAdjustUp
    by_cases hlt : Natural.blt r y = true
    · rw [ite_eq_left hlt]
      rw [blt_eq] at hlt
      exact Or.inr ⟨hy, heq, of_decide_eq_true hlt⟩
    · rw [ite_eq_right hlt]
      exact divModBZ_ok _ x y
  | fuel + 1, x, y, q, r, hy, heq => by
    unfold barrettAdjustUp
    by_cases hlt : Natural.blt r y = true
    · rw [ite_eq_left hlt]
      rw [blt_eq] at hlt
      exact Or.inr ⟨hy, heq, of_decide_eq_true hlt⟩
    · rw [ite_eq_right hlt]
      rw [blt_eq] at hlt
      have hge : y.toNat ≤ r.toNat := Nat.le_of_not_lt fun h => hlt (decide_eq_true h)
      apply barrettAdjustUp_ok fuel x y (Natural.addIn q (ofNat 1)) (Natural.subIn r y) hy
      rw [toNat_addIn, toNat_ofNat, toNat_subIn, Nat.add_mul, Nat.one_mul]
      omega

private theorem barrettAdjust_ok : ∀ (fuel : Nat) (x y q p : Natural),
    0 < y.toNat → p.toNat = q.toNat * y.toNat →
    DivModOk x.toNat y.toNat (barrettAdjust fuel x y q p).q.toNat (barrettAdjust fuel x y q p).r.toNat
  | 0, x, y, q, p, hy, hp => by
    unfold barrettAdjust
    by_cases hlt : Natural.blt x p = true
    · rw [ite_eq_left hlt]
      exact divModBZ_ok _ x y
    · rw [ite_eq_right hlt]
      dsimp only
      rw [blt_eq] at hlt
      have hle : p.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hlt (decide_eq_true h)
      have heq : q.toNat * y.toNat + (Natural.sub x p).toNat = x.toNat := by
        rw [toNat_sub, ← hp]; omega
      by_cases hrem : Natural.blt (Natural.sub x p) y = true
      · rw [ite_eq_left hrem]
        rw [blt_eq] at hrem
        exact Or.inr ⟨hy, heq, of_decide_eq_true hrem⟩
      · rw [ite_eq_right hrem]
        exact barrettAdjustUp_ok 0 x y q (Natural.sub x p) hy heq
  | fuel + 1, x, y, q, p, hy, hp => by
    unfold barrettAdjust
    by_cases hlt : Natural.blt x p = true
    · rw [ite_eq_left hlt]
      dsimp only
      by_cases hq0 : q.limbs.size = 0
      · rw [ite_eq_left hq0]
        exact divModBZ_ok _ x y
      · rw [ite_eq_right hq0]
        have hqpos : 1 ≤ q.toNat := toNat_pos_of_size_ne hq0
        apply barrettAdjust_ok fuel x y (Natural.pred q) (Natural.subIn p y) hy
        rw [toNat_subIn, toNat_pred, hp, Nat.sub_mul, Nat.one_mul]
    · rw [ite_eq_right hlt]
      dsimp only
      rw [blt_eq] at hlt
      have hle : p.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hlt (decide_eq_true h)
      have heq : q.toNat * y.toNat + (Natural.sub x p).toNat = x.toNat := by
        rw [toNat_sub, ← hp]; omega
      by_cases hrem : Natural.blt (Natural.sub x p) y = true
      · rw [ite_eq_left hrem]
        rw [blt_eq] at hrem
        exact Or.inr ⟨hy, heq, of_decide_eq_true hrem⟩
      · rw [ite_eq_right hrem]
        exact barrettAdjustUp_ok (fuel + 1) x y q (Natural.sub x p) hy heq

private theorem barrettDivModBlock_ok (x y mu : Natural) :
    DivModOk x.toNat y.toNat (barrettDivModBlock x y mu).q.toNat (barrettDivModBlock x y mu).r.toNat := by
  unfold barrettDivModBlock
  by_cases h0 : y.limbs.size = 0
  · rw [ite_eq_left h0]
    exact divModBZ_ok _ x y
  · rw [ite_eq_right h0]
    exact barrettAdjust_ok 4 x y _ _ (toNat_pos_of_size_ne h0) (toNat_mulFast _ _)

private theorem barrettDivModNormFuel_ok : ∀ (fuel : Nat) (x y mu : Natural),
    DivModOk x.toNat y.toNat
      (barrettDivModNormFuel fuel x y mu).q.toNat
      (barrettDivModNormFuel fuel x y mu).r.toNat
  | 0, x, y, mu => by
    unfold barrettDivModNormFuel
    dsimp only
    by_cases h0 : y.limbs.size = 0
    · rw [ite_eq_left h0]; exact divModSchool_ok x y
    · rw [ite_eq_right h0]
      by_cases h2 : x.limbs.size ≤ 2 * y.limbs.size
      · rw [ite_eq_left h2]; exact barrettDivModBlock_ok x y mu
      · rw [ite_eq_right h2]; exact divModBZ_ok _ x y
  | fuel + 1, x, y, mu => by
    unfold barrettDivModNormFuel
    dsimp only
    by_cases h0 : y.limbs.size = 0
    · rw [ite_eq_left h0]; exact divModSchool_ok x y
    · rw [ite_eq_right h0]
      by_cases h2 : x.limbs.size ≤ 2 * y.limbs.size
      · rw [ite_eq_left h2]; exact barrettDivModBlock_ok x y mu
      · rw [ite_eq_right h2]
        dsimp only
        have hypos : 0 < y.toNat := toNat_pos_of_size_ne h0
        have h1 := barrettDivModNormFuel_ok fuel (hiNat x y.limbs.size) y mu
        have hqr1 : (barrettDivModNormFuel fuel (hiNat x y.limbs.size) y mu).q.toNat * y.toNat +
            (barrettDivModNormFuel fuel (hiNat x y.limbs.size) y mu).r.toNat =
            (hiNat x y.limbs.size).toNat := by
          rcases h1 with ⟨hz, _⟩ | ⟨_, hqr, _⟩
          · omega
          · exact hqr
        let u := shiftAddNat (barrettDivModNormFuel fuel (hiNat x y.limbs.size) y mu).r
          (loNat x y.limbs.size) y.limbs.size
        have h2ok : DivModOk u.toNat y.toNat
            (if u.limbs.size ≤ 2 * y.limbs.size then barrettDivModBlock u y mu
             else divModBZ (u.limbs.size + y.limbs.size) u y).q.toNat
            (if u.limbs.size ≤ 2 * y.limbs.size then barrettDivModBlock u y mu
             else divModBZ (u.limbs.size + y.limbs.size) u y).r.toNat := by
          by_cases hu : u.limbs.size ≤ 2 * y.limbs.size
          · rw [ite_eq_left hu]; exact barrettDivModBlock_ok u y mu
          · rw [ite_eq_right hu]; exact divModBZ_ok _ u y
        rcases h2ok with ⟨hz, _⟩ | ⟨_, hqr2, hr2⟩
        · omega
        · right
          refine ⟨hypos, ?_, hr2⟩
          rw [toNat_shiftAddNat_eq]
          have hu_eq : u.toNat =
              (barrettDivModNormFuel fuel (hiNat x y.limbs.size) y mu).r.toNat *
                (2 ^ 64) ^ y.limbs.size + (loNat x y.limbs.size).toNat :=
            toNat_shiftAddNat_eq _ _ _
          have hx_eq := toNat_loNat_add_hiNat x y.limbs.size
          rw [Nat.add_mul]
          have hstep :
              (barrettDivModNormFuel fuel (hiNat x y.limbs.size) y mu).q.toNat *
                (2 ^ 64) ^ y.limbs.size * y.toNat +
              (barrettDivModNormFuel fuel (hiNat x y.limbs.size) y mu).r.toNat *
                (2 ^ 64) ^ y.limbs.size =
              (hiNat x y.limbs.size).toNat * (2 ^ 64) ^ y.limbs.size := by
            rw [Nat.mul_right_comm _ ((2 ^ 64) ^ y.limbs.size) y.toNat, ← Nat.add_mul, hqr1]
          have hqr2' :
              (if u.limbs.size ≤ 2 * y.limbs.size then barrettDivModBlock u y mu
               else divModBZ (u.limbs.size + y.limbs.size) u y).q.toNat * y.toNat +
              (if u.limbs.size ≤ 2 * y.limbs.size then barrettDivModBlock u y mu
               else divModBZ (u.limbs.size + y.limbs.size) u y).r.toNat =
              (barrettDivModNormFuel fuel (hiNat x y.limbs.size) y mu).r.toNat *
                (2 ^ 64) ^ y.limbs.size + (loNat x y.limbs.size).toNat := by
            rw [hqr2, hu_eq]
          change (barrettDivModNormFuel fuel (hiNat x y.limbs.size) y mu).q.toNat *
              (2 ^ 64) ^ y.limbs.size * y.toNat +
            (if u.limbs.size ≤ 2 * y.limbs.size then barrettDivModBlock u y mu
             else divModBZ (u.limbs.size + y.limbs.size) u y).q.toNat * y.toNat +
            (if u.limbs.size ≤ 2 * y.limbs.size then barrettDivModBlock u y mu
             else divModBZ (u.limbs.size + y.limbs.size) u y).r.toNat = x.toNat
          omega

/-- **`barrettDivModNorm` satisfies `DivModOk`** unconditionally for any candidate `mu`. -/
theorem barrettDivModNorm_ok (x y mu : Natural) :
    DivModOk x.toNat y.toNat (barrettDivModNorm x y mu).q.toNat (barrettDivModNorm x y mu).r.toNat :=
  barrettDivModNormFuel_ok (x.limbs.size + 1) x y mu

/-- **`barrettDivMod` satisfies `DivModOk`** unconditionally. -/
theorem barrettDivMod_ok (x y : Natural) :
    DivModOk x.toNat y.toNat (barrettDivMod x y).q.toNat (barrettDivMod x y).r.toNat := by
  unfold barrettDivMod
  by_cases hbase : (y.limbs.size < barrettThreshold || x.limbs.size < y.limbs.size) = true
  · rw [ite_eq_left hbase]
    exact divModFast_ok x y
  · rw [ite_eq_right hbase]
    by_cases hy : 0 < y.limbs.size
    · rw [dite_eq_left hy]
      dsimp only
      have htop : (y.limbs[y.limbs.size - 1]'(by omega)).toNat ≠ 0 := by
        have hc := (canonical_toList_iff y.limbs).mp y.canonical
        rcases hc with h0 | hne
        · omega
        · intro hz
          rw [limbAt_of_lt (by omega)] at hne
          exact hne (UInt64.toNat_inj.mp (hz.trans UInt64.toNat_zero.symm))
      have hs64 : (IxMP.Word.clz (y.limbs[y.limbs.size - 1]'(by omega))).toNat < 64 := by
        rw [IxMP.Word.clz_toNat, ite_eq_right htop]
        omega
      let s := IxMP.Word.clz (y.limbs[y.limbs.size - 1]'(by omega))
      by_cases hs0 : s = 0
      · rw [ite_eq_left hs0]
        exact barrettDivModNorm_ok x y _
      · rw [ite_eq_right hs0]
        dsimp only
        let xn := ofLimbs (Mpn.lshiftPush x.limbs s)
        let yn := ofLimbs (Mpn.lshiftPush y.limbs s)
        let mu := invertAppr yn.limbs.size yn.limbs
        let res := barrettDivModNorm xn yn mu
        have hxn : xn.toNat = x.toNat * 2 ^ s.toNat := by
          obtain ⟨hsz, hv⟩ := Mpn.lshiftPush_spec x.limbs s hs64
          rw [toNat_ofLimbs, natOfLimbs_toList, hsz, hv, Natural.toNat, natOfLimbs_toList]
        have hyn : yn.toNat = y.toNat * 2 ^ s.toNat := by
          obtain ⟨hsz, hv⟩ := Mpn.lshiftPush_spec y.limbs s hs64
          rw [toNat_ofLimbs, natOfLimbs_toList, hsz, hv, Natural.toNat, natOfLimbs_toList]
        have hok := barrettDivModNorm_ok xn yn mu
        have hypos : 0 < y.toNat := toNat_pos_of_size_ne (by omega)
        have hp2 : 0 < 2 ^ s.toNat := Nat.two_pow_pos _
        have hynpos : 0 < yn.toNat := by
          rw [hyn]; exact Nat.mul_pos hypos hp2
        rcases hok with ⟨hz, _⟩ | ⟨_, hqr, hr⟩
        · omega
        · right
          have hresr : (ofLimbs (Mpn.rshiftPush res.r.limbs s)).toNat = res.r.toNat / 2 ^ s.toNat := by
            obtain ⟨hsz, hv⟩ := Mpn.rshiftPush_spec res.r.limbs s hs64
            rw [toNat_ofLimbs, natOfLimbs_toList, hsz, hv, Natural.toNat, natOfLimbs_toList]
          rw [hresr]
          rw [hxn, hyn] at hqr
          rw [hyn] at hr
          have hdvd : 2 ^ s.toNat ∣ res.r.toNat := by
            have h1 : res.r.toNat = x.toNat * 2 ^ s.toNat - res.q.toNat * y.toNat * 2 ^ s.toNat := by
              rw [← Nat.mul_assoc] at hqr
              exact Nat.eq_sub_of_add_eq' hqr
            rw [h1, ← Nat.sub_mul]
            exact Nat.dvd_mul_left _ _
          have hmuldiv : res.r.toNat / 2 ^ s.toNat * 2 ^ s.toNat = res.r.toNat :=
            Nat.div_mul_cancel hdvd
          have hmul_eq : (res.q.toNat * y.toNat + res.r.toNat / 2 ^ s.toNat) * 2 ^ s.toNat =
              x.toNat * 2 ^ s.toNat := by
            rw [Nat.add_mul, Nat.mul_assoc, hmuldiv, hqr]
          refine ⟨hypos, Nat.eq_of_mul_eq_mul_right hp2 hmul_eq, ?_⟩
          have hlt' : res.r.toNat / 2 ^ s.toNat * 2 ^ s.toNat < y.toNat * 2 ^ s.toNat := by
            rw [hmuldiv]; exact hr
          exact Nat.lt_of_mul_lt_mul_right hlt'
    · rw [dite_eq_right hy]
      exact divModFast_ok x y

end IxMP.Mpn

/-- info: 'IxMP.Mpn.barrettDivModNorm_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Mpn.barrettDivModNorm_ok

/-- info: 'IxMP.Mpn.barrettDivMod_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Mpn.barrettDivMod_ok
