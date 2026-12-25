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
  by_cases hbase : (y.limbs.size < barrettThreshold || x.limbs.size < y.limbs.size + barrettMinQ) = true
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

/-! ## Soundness of `divTopFast` and `barrettDiv` -/

private theorem lshiftLoop_top_limb (a : Array UInt64) (s : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64),
      a.size - i = k → i ≤ a.size → dst.size = i →
      limbAt (Mpn.lshiftLoop dst a s i c) a.size =
        if h : i < a.size then ((a[a.size - 1]'(by omega)) >>> 1) >>> (63 - s) else c := by
  intro k
  induction k with
  | zero =>
    intro dst i c hk hi hd
    have hni : ¬ i < a.size := by omega
    rw [Mpn.lshiftLoop, dite_eq_right hni, dite_eq_right hni, limbAt_push,
      ite_eq_left (show a.size = dst.size by omega)]
  | succ k ih =>
    intro dst i c hk hi hd
    have hin : i < a.size := by omega
    rw [Mpn.lshiftLoop_step dst a s i c hin, dite_eq_left hin]
    have hrec := ih (dst.push (((a[i]'hin) <<< s) + c)) (i + 1)
      (((a[i]'hin) >>> 1) >>> (63 - s)) (by omega) hin (by rw [Array.size_push, hd])
    rw [hrec]
    by_cases h1 : i + 1 < a.size
    · rw [dite_eq_left h1]
    · rw [dite_eq_right h1]
      congr 2
      have : i = a.size - 1 := by omega
      subst this
      rfl

private theorem limbAt_lshiftPush_top (a : Array UInt64) (s : UInt64) (h0 : 0 < a.size) :
    limbAt (Mpn.lshiftPush a s) a.size = ((a[a.size - 1]'(by omega)) >>> 1) >>> (63 - s) := by
  rw [Mpn.lshiftPush_eq_loop]
  have h := lshiftLoop_top_limb a s a.size (Array.emptyWithCapacity (a.size + 1)) 0 0
    (Nat.sub_zero _) (Nat.zero_le _) (Mpn.size_emptyWithCapacity _)
  rw [dite_eq_left h0] at h
  exact h

private theorem toNat_ofLimbs_single (q : UInt64) :
    (ofLimbs ((Array.emptyWithCapacity 1).push q)).toNat = q.toNat := by
  rw [toNat_ofLimbs, Array.toList_push]
  change natOfLimbs ([] ++ [q]) = q.toNat
  simp only [List.nil_append, natOfLimbs, Nat.mul_zero, Nat.add_zero]

private theorem div_exact_of_top_sandwich {x y P M : Nat} {v1 u2 u1 : UInt64}
    (_hP : 0 < P) (hM : 0 < M)
    (hv63 : 2 ^ 63 ≤ v1.toNat) (hu2 : u2 < v1)
    (hy_lo : v1.toNat * M ≤ y * P) (hy_hi : y * P < (v1.toNat + 1) * M)
    (hx_lo : (u2.toNat * 2 ^ 64 + u1.toNat) * M ≤ x * P)
    (hx_hi : x * P < (u2.toNat * 2 ^ 64 + u1.toNat + 1) * M)
    (hqr : Mpn.divQ v1 (Mpn.recip v1) u2 u1 ≤ Mpn.divR v1 (Mpn.recip v1) u2 u1) :
    (Mpn.divQ v1 (Mpn.recip v1) u2 u1).toNat = x / y := by
  obtain ⟨hrec1, hrec2⟩ := Mpn.recip_spec v1 hv63
  obtain ⟨hdq, hdr⟩ := Mpn.div_limb v1 (Mpn.recip v1) u2 u1 hv63 hrec1 hrec2
    (UInt64.lt_iff_toNat_lt.mp hu2)
  have hqrN : (Mpn.divQ v1 (Mpn.recip v1) u2 u1).toNat ≤ (Mpn.divR v1 (Mpn.recip v1) u2 u1).toNat :=
    UInt64.le_iff_toNat_le.mp hqr
  generalize Mpn.divQ v1 (Mpn.recip v1) u2 u1 = q at hdq hqrN ⊢
  generalize Mpn.divR v1 (Mpn.recip v1) u2 u1 = r at hdq hdr hqrN
  have hypos : 0 < y := by
    have hvpos : 0 < v1.toNat * M := Nat.mul_pos (by omega) hM
    cases hy0 : y with
    | zero => rw [hy0, Nat.zero_mul] at hy_lo; omega
    | succ _ => exact Nat.succ_pos _
  -- Upper bound: x < (q + 1) * y
  have hupper : x < (q.toNat + 1) * y := by
    have h1 : x * P < (q.toNat * v1.toNat + r.toNat + 1) * M := by rw [hdq]; exact hx_hi
    have h2 : (q.toNat * v1.toNat + r.toNat + 1) * M ≤ ((q.toNat + 1) * v1.toNat) * M := by
      apply Nat.mul_le_mul_right M
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have h3 : ((q.toNat + 1) * v1.toNat) * M = (q.toNat + 1) * (v1.toNat * M) := Nat.mul_assoc ..
    have h4 : (q.toNat + 1) * (v1.toNat * M) ≤ (q.toNat + 1) * (y * P) :=
      Nat.mul_le_mul_left _ hy_lo
    have h5 : (q.toNat + 1) * (y * P) = ((q.toNat + 1) * y) * P := (Nat.mul_assoc ..).symm
    exact Nat.lt_of_mul_lt_mul_right (by omega : x * P < ((q.toNat + 1) * y) * P)
  -- Lower bound: q * y ≤ x
  have hlower : q.toNat * y ≤ x := by
    rcases Nat.eq_zero_or_pos q.toNat with hq0 | hqpos
    · rw [hq0, Nat.zero_mul]; exact Nat.zero_le _
    · have h1 : q.toNat * (y * P) < q.toNat * ((v1.toNat + 1) * M) :=
        Nat.mul_lt_mul_of_pos_left hy_hi hqpos
      have h2 : q.toNat * ((v1.toNat + 1) * M) = (q.toNat * v1.toNat + q.toNat) * M := by
        rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      have h3 : (q.toNat * v1.toNat + q.toNat) * M ≤ (q.toNat * v1.toNat + r.toNat) * M :=
        Nat.mul_le_mul_right M (by omega)
      have h4 : (q.toNat * v1.toNat + r.toNat) * M = (u2.toNat * 2 ^ 64 + u1.toNat) * M := by
        rw [hdq]
      have h5 : (q.toNat * y) * P = q.toNat * (y * P) := Nat.mul_assoc ..
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right (by omega : (q.toNat * y) * P < x * P))
  -- Exact quotient from q * y ≤ x < (q + 1) * y
  have hdm : DivModOk x y q.toNat (x - q.toNat * y) := by
    right
    refine ⟨hypos, by omega, ?_⟩
    rw [Nat.add_mul, Nat.one_mul] at hupper
    omega
  exact (divModOk_iff.mp hdm).1

/-- **`divTopFast` equals `x.toNat / y.toNat`** for all `x, y` with `y.limbs.size ≤ x.limbs.size`. -/
theorem toNat_divTopFast (x y : Natural) (hy2 : 2 ≤ y.limbs.size) (hxy : y.limbs.size ≤ x.limbs.size) :
    (divTopFast x y).toNat = x.toNat / y.toNat := by
  have hfallback : (ofLimbs (divLimbsN x.limbs y.limbs)).toNat = x.toNat / y.toNat :=
    (divModOk_iff.mp (divN_ok x y hy2 hxy)).1
  unfold divTopFast
  rw [dite_eq_left hy2]
  dsimp only
  have hn1 : y.limbs.size - 1 < y.limbs.size := by omega
  have hn2 : y.limbs.size - 2 < y.limbs.size := by omega
  have htop_ne : y.limbs[y.limbs.size - 1]'hn1 ≠ 0 := by
    have hc := (canonical_toList_iff y.limbs).mp y.canonical
    rcases hc with h0 | hne
    · omega
    · rw [limbAt_of_lt hn1] at hne; exact hne
  have htop : (y.limbs[y.limbs.size - 1]'hn1).toNat ≠ 0 := fun h =>
    htop_ne (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
  generalize hy1 : y.limbs[y.limbs.size - 1]'hn1 = y1 at htop ⊢
  generalize hy0 : y.limbs[y.limbs.size - 2]'hn2 = y0
  have hs : (IxMP.Word.clz y1).toNat = 63 - Nat.log2 y1.toNat := by
    rw [IxMP.Word.clz_toNat, ite_eq_right htop]
  have hL : Nat.log2 y1.toNat < 64 := (Nat.log2_lt htop).mpr (UInt64.toNat_lt y1)
  have hl1 := Nat.log2_self_le htop
  have hl2 := Nat.lt_log2_self (n := y1.toNat)
  generalize IxMP.Word.clz y1 = s at hs ⊢
  have hs64 : s.toNat < 64 := by omega
  have hP0 : 0 < 2 ^ s.toNat := Nat.two_pow_pos _
  have hM0 : 0 < (2 ^ 64) ^ (y.limbs.size - 1) := Nat.pow_pos (by decide)
  have htlo : 2 ^ 63 ≤ y1.toNat * 2 ^ s.toNat := by
    have := Nat.mul_le_mul_right (2 ^ s.toNat) hl1
    rwa [← Nat.pow_add, show Nat.log2 y1.toNat + s.toNat = 63 by omega] at this
  have hthi : (y1.toNat + 1) * 2 ^ s.toNat ≤ 2 ^ 64 := by
    have := Nat.mul_le_mul_right (2 ^ s.toNat)
      (show y1.toNat + 1 ≤ 2 ^ (Nat.log2 y1.toNat + 1) by omega)
    rwa [← Nat.pow_add, show Nat.log2 y1.toNat + 1 + s.toNat = 64 by omega] at this
  have hthi' : y1.toNat * 2 ^ s.toNat + 2 ^ s.toNat ≤ 2 ^ 64 := by
    rw [Nat.add_mul, Nat.one_mul] at hthi; exact hthi
  have hlo_y0 : y0.toNat / 2 ^ (64 - s.toNat) < 2 ^ s.toNat := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    rw [Mpn.pow_split _ hs64]; exact UInt64.toNat_lt y0
  let v1 := (y1 <<< s) + ((y0 >>> 1) >>> (63 - s))
  have hv63 : 2 ^ 63 ≤ v1.toNat := by
    change 2 ^ 63 ≤ ((y1 <<< s) + ((y0 >>> 1) >>> (63 - s))).toNat
    rw [UInt64.toNat_add, IxMP.Word.toNat_shl _ _ hs64, Mpn.toNat_shlOut _ _ hs64]
    generalize y0.toNat / 2 ^ (64 - s.toNat) = r0 at hlo_y0 ⊢
    rw [Nat.mod_eq_of_lt (show y1.toNat * 2 ^ s.toNat < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show y1.toNat * 2 ^ s.toNat + r0 < 2 ^ 64 by omega)]
    omega
  -- Sandwich for y * 2^s via lshiftPush
  obtain ⟨hysz, hyval⟩ := Mpn.lshiftPush_spec y.limbs s hs64
  have hy_lt_n : y.toNat * 2 ^ s.toNat < (2 ^ 64) ^ y.limbs.size := by
    have hBhi := natOfWindow_succ_high y.limbs 0 (y.limbs.size - 1)
    have hBlow := natOfWindow_lt y.limbs 0 (y.limbs.size - 1)
    rw [Nat.zero_add, Nat.sub_add_cancel (by omega : 1 ≤ y.limbs.size), limbAt_of_lt hn1, hy1] at hBhi
    have h1 : y.toNat < (2 ^ 64) ^ (y.limbs.size - 1) * (y1.toNat + 1) := by
      unfold Natural.toNat; rw [natOfLimbs_toList, Nat.mul_add, Nat.mul_one]; omega
    have h2 := Nat.mul_lt_mul_of_pos_right h1 hP0
    have h3 : (2 ^ 64) ^ (y.limbs.size - 1) * (y1.toNat + 1) * 2 ^ s.toNat ≤
        (2 ^ 64) ^ (y.limbs.size - 1) * 2 ^ 64 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hthi
    have h4 : (2 ^ 64) ^ (y.limbs.size - 1) * 2 ^ 64 = (2 ^ 64) ^ y.limbs.size := by
      rw [← Nat.pow_succ]; congr 1; omega
    omega
  have hy_top0 : (limbAt (Mpn.lshiftPush y.limbs s) y.limbs.size).toNat = 0 := by
    have e := natOfWindow_succ_high (Mpn.lshiftPush y.limbs s) 0 y.limbs.size
    rw [hyval, Nat.zero_add, ← natOfLimbs_toList y.limbs] at e
    change y.toNat * 2 ^ s.toNat = _ at e
    rcases Nat.eq_zero_or_pos (limbAt (Mpn.lshiftPush y.limbs s) y.limbs.size).toNat with hz | hp
    · exact hz
    · have := Nat.le_mul_of_pos_right ((2 ^ 64) ^ y.limbs.size) hp
      omega
  have hy_split : y.toNat * 2 ^ s.toNat =
      natOfWindow (Mpn.lshiftPush y.limbs s) 0 (y.limbs.size - 1) +
      (2 ^ 64) ^ (y.limbs.size - 1) * v1.toNat := by
    have e1 := natOfWindow_succ_high (Mpn.lshiftPush y.limbs s) 0 y.limbs.size
    rw [hyval, Nat.zero_add, hy_top0, Nat.mul_zero, Nat.add_zero, ← natOfLimbs_toList y.limbs] at e1
    have e2 := natOfWindow_succ_high (Mpn.lshiftPush y.limbs s) 0 (y.limbs.size - 1)
    rw [Nat.zero_add, Nat.sub_add_cancel (by omega : 1 ≤ y.limbs.size)] at e2
    have hvlimb : limbAt (Mpn.lshiftPush y.limbs s) (y.limbs.size - 1) = v1 := by
      rw [limbAt_lshiftPush y.limbs s (y.limbs.size - 1) hn1 (by omega),
          limbAt_of_lt hn1, hy1, show y.limbs.size - 1 - 1 = y.limbs.size - 2 by omega,
          limbAt_of_lt hn2, hy0]
    rw [hvlimb] at e2
    exact e1.trans e2
  have hy_low_lt := natOfWindow_lt (Mpn.lshiftPush y.limbs s) 0 (y.limbs.size - 1)
  have hy_lo : v1.toNat * (2 ^ 64) ^ (y.limbs.size - 1) ≤ y.toNat * 2 ^ s.toNat := by
    rw [hy_split, Nat.mul_comm v1.toNat]; omega
  have hy_hi : y.toNat * 2 ^ s.toNat < (v1.toNat + 1) * (2 ^ 64) ^ (y.limbs.size - 1) := by
    rw [hy_split, Nat.add_mul, Nat.one_mul, Nat.mul_comm v1.toNat]; omega
  -- Now split on x.limbs.size = y.limbs.size vs y.limbs.size + 1
  by_cases hx0 : x.limbs.size = y.limbs.size
  · rw [dite_eq_left hx0]
    let x1 := x.limbs[y.limbs.size - 1]'(by omega)
    let x0 := x.limbs[y.limbs.size - 2]'(by omega)
    let u2 := (x1 >>> 1) >>> (63 - s)
    let u1 := (x1 <<< s) + ((x0 >>> 1) >>> (63 - s))
    by_cases hu2 : u2 < v1
    · rw [ite_eq_left hu2]
      by_cases hqr : Mpn.divQ v1 (Mpn.recip v1) u2 u1 ≤ Mpn.divR v1 (Mpn.recip v1) u2 u1
      · rw [ite_eq_left hqr, toNat_ofLimbs_single]
        obtain ⟨hxsz, hxval⟩ := Mpn.lshiftPush_spec x.limbs s hs64
        have hx_split : x.toNat * 2 ^ s.toNat =
            natOfWindow (Mpn.lshiftPush x.limbs s) 0 (y.limbs.size - 1) +
            (2 ^ 64) ^ (y.limbs.size - 1) * (u2.toNat * 2 ^ 64 + u1.toNat) := by
          have e1 := natOfWindow_succ_high (Mpn.lshiftPush x.limbs s) 0 y.limbs.size
          have e2 := natOfWindow_succ_high (Mpn.lshiftPush x.limbs s) 0 (y.limbs.size - 1)
          rw [Nat.zero_add, Nat.sub_add_cancel (by omega : 1 ≤ y.limbs.size)] at e2
          rw [← hx0, hxval, Nat.zero_add, ← natOfLimbs_toList x.limbs] at e1
          have hl_top : limbAt (Mpn.lshiftPush x.limbs s) x.limbs.size = u2 := by
            rw [limbAt_lshiftPush_top x.limbs s (by omega)]
            show (x.limbs[x.limbs.size - 1]'(by omega) >>> 1) >>> (63 - s) =
                 (x.limbs[y.limbs.size - 1]'(by omega) >>> 1) >>> (63 - s)
            congr 2
            simp only [hx0]
          have hl_hi : limbAt (Mpn.lshiftPush x.limbs s) (y.limbs.size - 1) = u1 := by
            rw [limbAt_lshiftPush x.limbs s (y.limbs.size - 1) (by omega) (by omega),
                limbAt_of_lt (by omega : y.limbs.size - 1 < x.limbs.size),
                show y.limbs.size - 1 - 1 = y.limbs.size - 2 by omega,
                limbAt_of_lt (by omega : y.limbs.size - 2 < x.limbs.size)]
          rw [hl_top, hx0, e2, hl_hi] at e1
          have hpow : (2 ^ 64) ^ y.limbs.size = (2 ^ 64) ^ (y.limbs.size - 1) * 2 ^ 64 := by
            rw [← Nat.pow_succ]; congr 1; omega
          rw [hpow] at e1
          unfold Natural.toNat
          rw [e1, Nat.mul_add]
          have hc : (2 ^ 64) ^ (y.limbs.size - 1) * 2 ^ 64 * u2.toNat =
              (2 ^ 64) ^ (y.limbs.size - 1) * (u2.toNat * 2 ^ 64) := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 64) u2.toNat]
          omega
        have hx_low_lt := natOfWindow_lt (Mpn.lshiftPush x.limbs s) 0 (y.limbs.size - 1)
        have hx_lo : (u2.toNat * 2 ^ 64 + u1.toNat) * (2 ^ 64) ^ (y.limbs.size - 1) ≤
            x.toNat * 2 ^ s.toNat := by
          rw [hx_split, Nat.mul_comm (u2.toNat * 2 ^ 64 + u1.toNat)]; omega
        have hx_hi : x.toNat * 2 ^ s.toNat <
            (u2.toNat * 2 ^ 64 + u1.toNat + 1) * (2 ^ 64) ^ (y.limbs.size - 1) := by
          rw [hx_split, Nat.add_mul, Nat.one_mul, Nat.mul_comm (u2.toNat * 2 ^ 64 + u1.toNat)]; omega
        exact div_exact_of_top_sandwich hP0 hM0 hv63 hu2 hy_lo hy_hi hx_lo hx_hi hqr
      · rw [ite_eq_right hqr]; exact hfallback
    · rw [ite_eq_right hu2]; exact hfallback
  · rw [dite_eq_right hx0]
    by_cases hx1 : x.limbs.size = y.limbs.size + 1
    · rw [dite_eq_left hx1]
      let x2 := x.limbs[y.limbs.size]'(by omega)
      let ov := (x2 >>> 1) >>> (63 - s)
      by_cases hov : ov = 0
      · rw [ite_eq_left hov]
        let x1 := x.limbs[y.limbs.size - 1]'(by omega)
        let x0 := x.limbs[y.limbs.size - 2]'(by omega)
        let u2 := (x2 <<< s) + ((x1 >>> 1) >>> (63 - s))
        let u1 := (x1 <<< s) + ((x0 >>> 1) >>> (63 - s))
        by_cases hu2 : u2 < v1
        · rw [ite_eq_left hu2]
          by_cases hqr : Mpn.divQ v1 (Mpn.recip v1) u2 u1 ≤ Mpn.divR v1 (Mpn.recip v1) u2 u1
          · rw [ite_eq_left hqr, toNat_ofLimbs_single]
            obtain ⟨hxsz, hxval⟩ := Mpn.lshiftPush_spec x.limbs s hs64
            have hx_split : x.toNat * 2 ^ s.toNat =
                natOfWindow (Mpn.lshiftPush x.limbs s) 0 (y.limbs.size - 1) +
                (2 ^ 64) ^ (y.limbs.size - 1) * (u2.toNat * 2 ^ 64 + u1.toNat) := by
              have e0 := natOfWindow_succ_high (Mpn.lshiftPush x.limbs s) 0 x.limbs.size
              rw [hxval, Nat.zero_add, ← natOfLimbs_toList x.limbs] at e0
              have hl_ov : limbAt (Mpn.lshiftPush x.limbs s) x.limbs.size = ov := by
                rw [limbAt_lshiftPush_top x.limbs s (by omega)]
                show (x.limbs[x.limbs.size - 1]'(by omega) >>> 1) >>> (63 - s) =
                     (x.limbs[y.limbs.size]'(by omega) >>> 1) >>> (63 - s)
                congr 2
                simp only [hx1, Nat.add_sub_cancel]
              rw [hl_ov, hov, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero, hx1] at e0
              have e1 := natOfWindow_succ_high (Mpn.lshiftPush x.limbs s) 0 y.limbs.size
              rw [Nat.zero_add] at e1
              have e2 := natOfWindow_succ_high (Mpn.lshiftPush x.limbs s) 0 (y.limbs.size - 1)
              rw [Nat.zero_add, Nat.sub_add_cancel (by omega : 1 ≤ y.limbs.size)] at e2
              have hl_u2 : limbAt (Mpn.lshiftPush x.limbs s) y.limbs.size = u2 := by
                rw [limbAt_lshiftPush x.limbs s y.limbs.size (by omega) (by omega),
                    limbAt_of_lt (by omega : y.limbs.size < x.limbs.size),
                    limbAt_of_lt (by omega : y.limbs.size - 1 < x.limbs.size)]
              have hl_u1 : limbAt (Mpn.lshiftPush x.limbs s) (y.limbs.size - 1) = u1 := by
                rw [limbAt_lshiftPush x.limbs s (y.limbs.size - 1) (by omega) (by omega),
                    limbAt_of_lt (by omega : y.limbs.size - 1 < x.limbs.size),
                    show y.limbs.size - 1 - 1 = y.limbs.size - 2 by omega,
                    limbAt_of_lt (by omega : y.limbs.size - 2 < x.limbs.size)]
              rw [e1, e2, hl_u2, hl_u1] at e0
              have hpow : (2 ^ 64) ^ y.limbs.size = (2 ^ 64) ^ (y.limbs.size - 1) * 2 ^ 64 := by
                rw [← Nat.pow_succ]; congr 1; omega
              rw [hpow] at e0
              unfold Natural.toNat
              rw [e0, Nat.mul_add]
              have hc : (2 ^ 64) ^ (y.limbs.size - 1) * 2 ^ 64 * u2.toNat =
                  (2 ^ 64) ^ (y.limbs.size - 1) * (u2.toNat * 2 ^ 64) := by
                rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 64) u2.toNat]
              omega
            have hx_low_lt := natOfWindow_lt (Mpn.lshiftPush x.limbs s) 0 (y.limbs.size - 1)
            have hx_lo : (u2.toNat * 2 ^ 64 + u1.toNat) * (2 ^ 64) ^ (y.limbs.size - 1) ≤
                x.toNat * 2 ^ s.toNat := by
              rw [hx_split, Nat.mul_comm (u2.toNat * 2 ^ 64 + u1.toNat)]; omega
            have hx_hi : x.toNat * 2 ^ s.toNat <
                (u2.toNat * 2 ^ 64 + u1.toNat + 1) * (2 ^ 64) ^ (y.limbs.size - 1) := by
              rw [hx_split, Nat.add_mul, Nat.one_mul, Nat.mul_comm (u2.toNat * 2 ^ 64 + u1.toNat)]; omega
            exact div_exact_of_top_sandwich hP0 hM0 hv63 hu2 hy_lo hy_hi hx_lo hx_hi hqr
          · rw [ite_eq_right hqr]; exact hfallback
        · rw [ite_eq_right hu2]; exact hfallback
      · rw [ite_eq_right hov]; exact hfallback
    · rw [dite_eq_right hx1]; exact hfallback

/-- **`barrettDiv` computes `x.toNat / y.toNat`** unconditionally. -/
theorem toNat_barrettDiv (x y : Natural) : (barrettDiv x y).toNat = x.toNat / y.toNat := by
  unfold barrettDiv
  by_cases h0 : y.limbs.size = 0
  · rw [dite_eq_left h0, toNat_zeroOf, toNat_eq_zero_of_size_eq h0, Nat.div_zero]
  · rw [dite_eq_right h0]
    by_cases h1 : y.limbs.size = 1
    · rw [dite_eq_left h1]
      have hy : y.toNat = (y.limbs[0]'(by omega)).toNat := by
        rw [toNat_of_size_one y h1, limbAt_of_lt (show 0 < y.limbs.size by omega)]
      have hpos : 0 < (y.limbs[0]'(by omega)).toNat := by
        rw [← hy]; exact toNat_pos_of_size_ne h0
      rw [hy]
      exact (divModOk_iff.mp (divW_modW x _ hpos)).1
    · rw [dite_eq_right h1]
      have hy2 : 2 ≤ y.limbs.size := by omega
      by_cases hlt : x.limbs.size < y.limbs.size
      · rw [ite_eq_left hlt, toNat_zeroOf]
        have hx := toNat_lt x
        have hyge := le_natOfLimbs_of_canonical y.limbs y.canonical (by omega)
        have hp : (2 ^ 64) ^ x.limbs.size ≤ (2 ^ 64) ^ (y.limbs.size - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hxy : x.toNat < y.toNat := by unfold Natural.toNat at hx hyge ⊢; omega
        exact (Nat.div_eq_of_lt hxy).symm
      · rw [ite_eq_right hlt]
        have hxy : y.limbs.size ≤ x.limbs.size := by omega
        by_cases hx2 : x.limbs.size = 2
        · rw [ite_eq_left hx2]
          exact toNat_div22 x y hy2 hxy
        · rw [ite_eq_right hx2]
          by_cases htop1 : x.limbs.size ≤ y.limbs.size + 1
          · rw [ite_eq_left htop1]
            exact toNat_divTopFast x y hy2 hxy
          · rw [ite_eq_right htop1]
            by_cases hbar : (y.limbs.size < barrettThreshold || x.limbs.size < y.limbs.size + barrettMinQ) = true
            · rw [ite_eq_left hbar]
              by_cases hbz : (y.limbs.size < bzThreshold || x.limbs.size < y.limbs.size + bzMinQ) = true
              · rw [ite_eq_left hbz]
                exact (divModOk_iff.mp (divN_ok x y hy2 hxy)).1
              · rw [ite_eq_right hbz]
                exact (divModOk_iff.mp (divModFast_ok x y)).1
            · rw [ite_eq_right hbar]
              have hypos_sz : 0 < y.limbs.size := by omega
              rw [dite_eq_left hypos_sz]
              dsimp only
              have htop_ne : (y.limbs[y.limbs.size - 1]'(by omega)).toNat ≠ 0 := by
                have hc := (canonical_toList_iff y.limbs).mp y.canonical
                rcases hc with hz | hne
                · omega
                · intro h
                  rw [limbAt_of_lt (by omega)] at hne
                  exact hne (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))
              have hs64 : (IxMP.Word.clz (y.limbs[y.limbs.size - 1]'(by omega))).toNat < 64 := by
                rw [IxMP.Word.clz_toNat, ite_eq_right htop_ne]
                omega
              let s := IxMP.Word.clz (y.limbs[y.limbs.size - 1]'(by omega))
              by_cases hs0 : s = 0
              · rw [ite_eq_left hs0]
                exact (divModOk_iff.mp (barrettDivModNorm_ok x y _)).1
              · rw [ite_eq_right hs0]
                let xn := ofLimbs (Mpn.lshiftPush x.limbs s)
                let yn := ofLimbs (Mpn.lshiftPush y.limbs s)
                let mu := invertAppr yn.limbs.size yn.limbs
                have hxn : xn.toNat = x.toNat * 2 ^ s.toNat := by
                  obtain ⟨hsz, hv⟩ := Mpn.lshiftPush_spec x.limbs s hs64
                  rw [toNat_ofLimbs, natOfLimbs_toList, hsz, hv, Natural.toNat, natOfLimbs_toList]
                have hyn : yn.toNat = y.toNat * 2 ^ s.toNat := by
                  obtain ⟨hsz, hv⟩ := Mpn.lshiftPush_spec y.limbs s hs64
                  rw [toNat_ofLimbs, natOfLimbs_toList, hsz, hv, Natural.toNat, natOfLimbs_toList]
                have hq := (divModOk_iff.mp (barrettDivModNorm_ok xn yn mu)).1
                rw [hxn, hyn, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)] at hq
                exact hq

end IxMP.Mpn

/-- info: 'IxMP.Mpn.barrettDivModNorm_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Mpn.barrettDivModNorm_ok

/-- info: 'IxMP.Mpn.barrettDivMod_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Mpn.barrettDivMod_ok

/-- info: 'IxMP.Mpn.toNat_divTopFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Mpn.toNat_divTopFast

/-- info: 'IxMP.Mpn.toNat_barrettDiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Mpn.toNat_barrettDiv
