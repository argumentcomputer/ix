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
  rw [toNat_ofLimbs, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  by_cases hm : m ≤ x.limbs.size
  · rw [Nat.min_eq_left hm]
  · rw [Nat.min_eq_right (by omega),
      List.take_of_length_le (by rw [Array.length_toList]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [Array.length_toList]; omega)]

private theorem toNat_hiNat_eq (x : Natural) (m : Nat) :
    (hiNat x m).toNat = x.toNat / (2 ^ 64) ^ m := by
  unfold hiNat
  rw [toNat_ofLimbs, Array.toList_extract, List.extract_eq_take_drop,
    List.take_of_length_le (by rw [List.length_drop, Array.length_toList]; omega),
    natOfLimbs_drop, Natural.toNat]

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
    rw [zeroPush_succ, toNat_zeroPush_eq (dst.push z) z hz k, Array.toList_push, natOfLimbs_append]
    simp only [natOfLimbs, hz, Nat.mul_zero, Nat.add_zero]

private theorem length_zeroPush (dst : Array UInt64) (z : UInt64) :
    ∀ k : Nat, (zeroPush dst z k).toList.length = dst.toList.length + k
  | 0 => rfl
  | k + 1 => by
    rw [zeroPush_succ, length_zeroPush (dst.push z) z k, Array.toList_push, List.length_append,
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

private theorem makeNttCtx_n (k : Nat) (hk1 : 1 ≤ k) (hk28 : k ≤ 28) :
    (NttFast.makeNttCtx k).n = 2 ^ k := by
  have hctxCond : (decide (1 ≤ k) && decide (k ≤ 28)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hk1, hk28⟩
  unfold NttFast.makeNttCtx
  rw [dite_eq_left hctxCond]
  exact NttFast.pow2Nat_eq k

private theorem nttFwdWithCtx_len_makeNttCtx (k : Nat) (a : Array UInt64)
    (hk1 : 1 ≤ k) (hk28 : k ≤ 28) (ha : a.size ≤ 2 ^ k) :
    (NttFast.nttFwdWithCtx (NttFast.makeNttCtx k) a).len = a.size := by
  have hctxCond : (decide (1 ≤ k) && decide (k ≤ 28)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hk1, hk28⟩
  unfold NttFast.makeNttCtx
  rw [dite_eq_left hctxCond]
  dsimp only
  have hn := NttFast.pow2Nat_eq k
  have h2k28 : 2 ^ k ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hk28
  have h32 : 2 * NttFast.pow2Nat k < 2 ^ 32 := by omega
  have h2k : 2 * (NttFast.pow2Nat k / 2) = NttFast.pow2Nat k := by
    have h2 : 2 ^ k = 2 ^ (k - 1) * 2 := by
      cases k with
      | zero => omega
      | succ k' => rw [Nat.pow_succ]; simp
    omega
  have hp1 : (NttFast.buildPowsU32 NttFast.q1 NttFast.q1Norm NttFast.q1Recip
      (NttFast.sqrNShoup NttFast.q1 NttFast.q1Norm NttFast.q1Recip NttFast.w1 (32 - k))
      (NttFast.pow2Nat k / 2) (by omega)).size = 2 * NttFast.pow2Nat k := by rw [NttFast.buildPowsU32_size]; omega
  have hp2 : (NttFast.buildPowsU32 NttFast.q2 NttFast.q2Norm NttFast.q2Recip
      (NttFast.sqrNShoup NttFast.q2 NttFast.q2Norm NttFast.q2Recip NttFast.w2 (32 - k))
      (NttFast.pow2Nat k / 2) (by omega)).size = 2 * NttFast.pow2Nat k := by rw [NttFast.buildPowsU32_size]; omega
  have hp3 : (NttFast.buildPowsU32 NttFast.q3 NttFast.q3Norm NttFast.q3Recip
      (NttFast.sqrNShoup NttFast.q3 NttFast.q3Norm NttFast.q3Recip NttFast.w3 (32 - k))
      (NttFast.pow2Nat k / 2) (by omega)).size = 2 * NttFast.pow2Nat k := by rw [NttFast.buildPowsU32_size]; omega
  have ha' : a.size ≤ NttFast.pow2Nat k := by rw [hn]; exact ha
  unfold NttFast.nttFwdWithCtx
  rw [dite_eq_left rfl, dite_eq_left h32, dite_eq_left ha', dite_eq_left hp1, dite_eq_left hp2, dite_eq_left hp3]

/-- `mulYWithCtx` computes exact `q.toNat * y.toNat` whenever `ctx = makeNttCtx k` (`1 ≤ k ≤ 28`),
`fy0 = nttFwdWithCtx ctx (loNat y s).limbs`, `fy1 = nttFwdWithCtx ctx (hiNat y s).limbs`, and both
halves of `y` fit in `2^k`. -/
private theorem toNat_mulYWithCtx (k s : Nat) (y q : Natural) (hk1 : 1 ≤ k) (hk28 : k ≤ 28)
    (hy0 : (loNat y s).limbs.size ≤ 2 ^ k) (hy1 : (hiNat y s).limbs.size ≤ 2 ^ k) :
    let ctx := NttFast.makeNttCtx k
    let fy0 := NttFast.nttFwdWithCtx ctx (loNat y s).limbs
    let fy1 := NttFast.nttFwdWithCtx ctx (hiNat y s).limbs
    (mulYWithCtx ctx fy0 fy1 y s q).toNat = q.toNat * y.toNat := by
  dsimp only
  unfold mulYWithCtx
  by_cases hq0 : q.limbs.size = 0
  · rw [ite_eq_left hq0]
    have hq : q.toNat = 0 := by
      unfold Natural.toNat; rw [natOfLimbs_toList, hq0, natOfWindow_zero]
    rw [hq, Nat.zero_mul]
  · rw [ite_eq_right hq0]
    by_cases hfit : (decide (q.limbs.size + (NttFast.nttFwdWithCtx (NttFast.makeNttCtx k) (loNat y s).limbs).len ≤
        (NttFast.makeNttCtx k).n) &&
        decide (q.limbs.size + (NttFast.nttFwdWithCtx (NttFast.makeNttCtx k) (hiNat y s).limbs).len ≤
        (NttFast.makeNttCtx k).n)) = true
    · rw [ite_eq_left hfit]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
      rw [nttFwdWithCtx_len_makeNttCtx k _ hk1 hk28 hy0,
          nttFwdWithCtx_len_makeNttCtx k _ hk1 hk28 hy1, makeNttCtx_n k hk1 hk28] at hfit
      have hlo := (NttFast.nttMulFwdWithCtx_spec k q.limbs (loNat y s).limbs hk1 hk28 hfit.1).2
      have hhi := (NttFast.nttMulFwdConsumeWithCtx_spec k q.limbs (hiNat y s).limbs hk1 hk28 hfit.2).2
      rw [toNat_shiftAddNat_eq, toNat_ofLimbs, toNat_ofLimbs, hhi, hlo]
      have hySp := toNat_loNat_add_hiNat y s
      change q.toNat * (hiNat y s).toNat * (2 ^ 64) ^ s + q.toNat * (loNat y s).toNat = q.toNat * y.toNat
      rw [Nat.mul_assoc, ← Nat.mul_add, ← hySp]
    · rw [ite_eq_right hfit]
      exact toNat_mulFast q y

private theorem toNat_scaleSmall (qTop x : Natural) :
    (scaleSmall qTop x).toNat = qTop.toNat * x.toNat := by
  unfold scaleSmall
  by_cases h0 : qTop.limbs.size = 0
  · rw [dite_eq_left h0, toNat_eq_zero_of_size_eq h0, Nat.zero_mul]
  · rw [dite_eq_right h0]
    by_cases h1 : qTop.limbs.size = 1
    · rw [dite_eq_left h1]
      dsimp only
      have hq : qTop.toNat = (qTop.limbs[0]'(by omega)).toNat := by
        rw [toNat_of_size_one qTop h1, limbAt_of_lt (show 0 < qTop.limbs.size by omega)]
      by_cases hd1 : qTop.limbs[0]'(by omega) = 1
      · rw [ite_eq_left hd1, hq, hd1, show (1 : UInt64).toNat = 1 by decide, Nat.one_mul]
      · rw [ite_eq_right hd1]
        by_cases hd2 : qTop.limbs[0]'(by omega) = 2
        · rw [ite_eq_left hd2, toNat_shiftLeft, hq, hd2, show (2 : UInt64).toNat = 2 by decide,
            Nat.pow_one, Nat.mul_comm]
        · rw [ite_eq_right hd2]; exact toNat_mulFast qTop x
    · rw [dite_eq_right h1]; exact toNat_mulFast qTop x

/-! ## Soundness of certified `mulmod_bnm1` remainder recovery & 2-block Barrett division -/

private theorem toNat_foldOnceBnm1_mod (x : Natural) (bigN : Nat) :
    (foldOnceBnm1 x bigN).toNat % ((2 ^ 64) ^ bigN - 1) = x.toNat % ((2 ^ 64) ^ bigN - 1) := by
  unfold foldOnceBnm1
  by_cases hle : x.limbs.size ≤ bigN
  · rw [ite_eq_left hle]
  · rw [ite_eq_right hle, toNat_add]
    have hsp := (toNat_loNat_add_hiNat x bigN).symm
    have hBnPos : 1 ≤ (2 ^ 64) ^ bigN := Nat.one_le_pow _ _ (by decide)
    let M := (2 ^ 64) ^ bigN - 1
    have hBn : (2 ^ 64) ^ bigN = M + 1 := (Nat.sub_add_cancel hBnPos).symm
    change ((loNat x bigN).toNat + (hiNat x bigN).toNat) % M = x.toNat % M
    rw [hsp, hBn, Nat.mul_add, Nat.mul_one, Nat.add_assoc,
      Nat.add_comm ((hiNat x bigN).toNat * M), Nat.add_comm (hiNat x bigN).toNat,
      Nat.add_mul_mod_self_right]

private theorem toNat_foldBnm1_mod (x : Natural) (bigN : Nat) :
    (foldBnm1 x bigN).toNat % ((2 ^ 64) ^ bigN - 1) = x.toNat % ((2 ^ 64) ^ bigN - 1) := by
  unfold foldBnm1
  rw [toNat_foldOnceBnm1_mod, toNat_foldOnceBnm1_mod]

private theorem complLimbsLoop_spec (a : Array UInt64) :
    ∀ (rem i : Nat) (dst : Array UInt64),
      dst.size = i →
      (complLimbsLoop a dst i rem).size = i + rem ∧
      (∀ j, j < i → limbAt (complLimbsLoop a dst i rem) j = limbAt dst j) ∧
      natOfWindow (complLimbsLoop a dst i rem) i rem + natOfWindow a i rem = (2 ^ 64) ^ rem - 1
  | 0, i, dst, hsz => ⟨hsz, fun _ _ => rfl, by simp [natOfWindow]⟩
  | rem' + 1, i, dst, hsz => by
    unfold complLimbsLoop
    dsimp only
    let v : UInt64 := if h : i < a.size then a[i]'h else 0
    let dst' := dst.push ((0 - 1 : UInt64) - v)
    have hsz' : dst'.size = i + 1 := by dsimp only [dst']; rw [Array.size_push, hsz]
    obtain ⟨h1, hkeep, hsum⟩ := complLimbsLoop_spec a rem' (i + 1) dst' hsz'
    refine ⟨by dsimp only [dst'] at h1; rw [h1]; omega, fun j hj => ?_, ?_⟩
    · rw [hkeep j (by omega)]
      dsimp only [dst']
      have hjLt : j < (dst.push ((0 - 1 : UInt64) - v)).size := by rw [Array.size_push]; omega
      rw [limbAt_of_lt hjLt, limbAt_of_lt (by omega : j < dst.size), Array.getElem_push_lt (by omega)]
    · rw [natOfWindow_succ, natOfWindow_succ, hkeep i (by omega)]
      have hli : limbAt dst' i = (0 - 1 : UInt64) - v := by
        dsimp only [dst']
        have hlt : i < (dst.push ((0 - 1 : UInt64) - v)).size := by rw [Array.size_push]; omega
        rw [limbAt_of_lt hlt]
        have : i = dst.size := hsz.symm
        subst this
        exact Array.getElem_push_eq
      have hv : limbAt a i = v := by unfold limbAt; rfl
      have hmax : (0 - 1 : UInt64).toNat = 2 ^ 64 - 1 := by decide
      have hvLt := UInt64.toNat_lt v
      have hsub : ((0 - 1 : UInt64) - v).toNat + v.toNat = 2 ^ 64 - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmax]; omega
      have hpow1 : 1 ≤ (2 ^ 64) ^ rem' := Nat.one_le_pow _ _ (by decide)
      have hpowS : (2 ^ 64) ^ (rem' + 1) = 2 ^ 64 * (2 ^ 64) ^ rem' := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hli, hv]
      have hcalc : ((0 - 1 : UInt64) - v).toNat + 2 ^ 64 * natOfWindow (complLimbsLoop a dst' (i + 1) rem') (i + 1) rem' +
          (v.toNat + 2 ^ 64 * natOfWindow a (i + 1) rem') =
          (((0 - 1 : UInt64) - v).toNat + v.toNat) +
            2 ^ 64 * (natOfWindow (complLimbsLoop a dst' (i + 1) rem') (i + 1) rem' + natOfWindow a (i + 1) rem') := by
        rw [Nat.mul_add]; omega
      rw [hcalc, hsub, hsum, hpowS]
      have hmul : 2 ^ 64 * ((2 ^ 64) ^ rem' - 1) + 2 ^ 64 = 2 ^ 64 * (2 ^ 64) ^ rem' := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_add_cancel]
        exact Nat.le_mul_of_pos_right _ hpow1
      omega

private theorem toNat_complBnm1 (d : Natural) (bigN : Nat) (hd : d.limbs.size ≤ bigN) :
    (complBnm1 d bigN).toNat + d.toNat = (2 ^ 64) ^ bigN - 1 := by
  unfold complBnm1
  have he : (Array.emptyWithCapacity (α := UInt64) bigN).size = 0 := rfl
  obtain ⟨hsz, _, hsum⟩ := complLimbsLoop_spec d.limbs bigN 0 (Array.emptyWithCapacity bigN) he
  rw [toNat_ofLimbs, natOfLimbs_toList, hsz, Nat.zero_add]
  have hdEq : natOfWindow d.limbs 0 bigN = d.toNat := by
    have aux : ∀ k, natOfWindow d.limbs 0 (d.limbs.size + k) = natOfWindow d.limbs 0 d.limbs.size := by
      intro k; induction k with
      | zero => rfl
      | succ k' ih =>
        rw [← Nat.add_assoc, natOfWindow_succ_high, Nat.zero_add,
          limbAt_of_le (by omega : d.limbs.size ≤ d.limbs.size + k'),
          UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero, ih]
    have hbig : bigN = d.limbs.size + (bigN - d.limbs.size) := by omega
    rw [hbig, aux, ← natOfLimbs_toList]; rfl
  rwa [hdEq] at hsum

private theorem toNat_ofLimbs_pair (c0 c1 : UInt64) :
    (ofLimbs (((Array.emptyWithCapacity 2).push c0).push c1)).toNat = c0.toNat + c1.toNat * 2 ^ 64 := by
  rw [toNat_ofLimbs, Array.toList_push, Array.toList_push]
  change natOfLimbs (([] ++ [c0]) ++ [c1]) = _
  simp only [List.nil_append, List.singleton_append, natOfLimbs, Nat.mul_zero, Nat.add_zero]
  rw [Nat.mul_comm]

private theorem mod_add_left_cancel {a b c M : Nat} (ha : a < M) (hb : b < M) (hc : c < M)
    (h : (a + b) % M = (a + c) % M) : b = c := by
  by_cases h1 : a + b < M <;> by_cases h2 : a + c < M
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · have hs : a + c = (a + c - M) + M := by omega
    rw [Nat.mod_eq_of_lt h1, hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
  · have hs : a + b = (a + b - M) + M := by omega
    rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h; omega
  · have hs1 : a + b = (a + b - M) + M := by omega
    have hs2 : a + c = (a + c - M) + M := by omega
    rw [hs1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        hs2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega

/-- Exact remainder recovery modulo `B^bigN - 1`: when `q * y ≤ u < (q + 1) * y` and `y ≤ B^bigN - 1`,
`subModBnm1Core uMod pMod bigN y` returns exact `u - q * y`. -/
private theorem toNat_subModBnm1Core_exact {u q bigN : Nat} {uMod pMod y : Natural}
    (h1 : 1 ≤ bigN) (hyLe : y.toNat ≤ (2 ^ 64) ^ bigN - 1)
    (hlo : q * y.toNat ≤ u) (hhi : u < (q + 1) * y.toNat)
    (huSz : uMod.limbs.size ≤ bigN) (hpSz : pMod.limbs.size ≤ bigN)
    (huMod : uMod.toNat % ((2 ^ 64) ^ bigN - 1) = u % ((2 ^ 64) ^ bigN - 1))
    (hpMod : pMod.toNat % ((2 ^ 64) ^ bigN - 1) = (q * y.toNat) % ((2 ^ 64) ^ bigN - 1)) :
    (subModBnm1Core uMod pMod bigN y).toNat = u - q * y.toNat := by
  let M := (2 ^ 64) ^ bigN - 1
  let r := u - q * y.toNat
  have hMpos : 0 < M := by
    have hge : 2 ^ 64 ≤ (2 ^ 64) ^ bigN := by
      calc 2 ^ 64 = (2 ^ 64) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (2 ^ 64) ^ bigN := Nat.pow_le_pow_right (by decide) h1
    dsimp only [M]; omega
  have hrLtY : r < y.toNat := by
    rw [Nat.add_mul, Nat.one_mul] at hhi; dsimp only [r]; omega
  have hrLtM : r < M := Nat.lt_of_lt_of_le hrLtY hyLe
  have huEq : u = q * y.toNat + r := by dsimp only [r]; omega
  have huModLe : uMod.toNat ≤ M := by
    have hlt := Nat.lt_of_lt_of_le (toNat_lt uMod) (Nat.pow_le_pow_right (by decide) huSz)
    dsimp only [M]; omega
  have hpModLe : pMod.toNat ≤ M := by
    have hlt := Nat.lt_of_lt_of_le (toNat_lt pMod) (Nat.pow_le_pow_right (by decide) hpSz)
    dsimp only [M]; omega
  have hcong : uMod.toNat % M = (pMod.toNat + r) % M := by
    rw [huMod, huEq, Nat.add_mod, ← hpMod, ← Nat.add_mod]
  unfold subModBnm1Core
  by_cases hlt : Natural.blt uMod pMod = true
  · rw [ite_eq_left hlt]
    rw [blt_eq, decide_eq_true_eq] at hlt
    let d := Natural.sub pMod uMod
    have hdVal : d.toNat = pMod.toNat - uMod.toNat := toNat_sub pMod uMod
    have hdSz : d.limbs.size ≤ bigN := by
      by_cases hgt : bigN < d.limbs.size
      · have hge := le_natOfLimbs_of_canonical d.limbs d.canonical (by omega)
        have hltD : d.toNat < (2 ^ 64) ^ bigN := by
          have := Nat.lt_of_lt_of_le (toNat_lt pMod) (Nat.pow_le_pow_right (by decide) hpSz)
          omega
        have hp := Nat.pow_le_pow_right (show 0 < 2 ^ 64 by decide) (show bigN ≤ d.limbs.size - 1 by omega)
        unfold Natural.toNat at hltD; omega
      · omega
    have hcompl := toNat_complBnm1 d bigN hdSz
    have hsumMod : (uMod.toNat + (d.toNat + r)) % M = uMod.toNat % M := by
      have : uMod.toNat + (d.toNat + r) = pMod.toNat + r := by omega
      rw [this]; exact hcong.symm
    have hdr_le : d.toNat + r < 2 * M := by omega
    have hdr_pos : 1 ≤ d.toNat + r := by omega
    have hdr_eq : d.toNat + r = M := by
      by_cases hltM : d.toNat + r < M
      · have h1 : (uMod.toNat % M + (d.toNat + r)) % M = uMod.toNat % M := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsumMod
        have huLt := Nat.mod_lt uMod.toNat hMpos
        by_cases h2 : uMod.toNat % M + (d.toNat + r) < M
        · rw [Nat.mod_eq_of_lt h2] at h1; omega
        · have hsub : uMod.toNat % M + (d.toNat + r) = (uMod.toNat % M + (d.toNat + r) - M) + M := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · by_cases hgtM : M < d.toNat + r
        · have hsub : d.toNat + r = (d.toNat + r - M) + M := by omega
          have h1 : (uMod.toNat % M + (d.toNat + r - M)) % M = uMod.toNat % M := by
            rw [hsub, ← Nat.add_assoc, Nat.add_mod_right] at hsumMod
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsumMod
          have huLt := Nat.mod_lt uMod.toNat hMpos
          by_cases h2 : uMod.toNat % M + (d.toNat + r - M) < M
          · rw [Nat.mod_eq_of_lt h2] at h1; omega
          · have hsub2 : uMod.toNat % M + (d.toNat + r - M) = (uMod.toNat % M + (d.toNat + r - M) - M) + M := by omega
            rw [hsub2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
        · omega
    change (complBnm1 d bigN).toNat = r
    omega
  · rw [ite_eq_right hlt]
    rw [blt_eq, decide_eq_true_eq] at hlt
    let diff := Natural.sub uMod pMod
    have hdiffVal : diff.toNat = uMod.toNat - pMod.toNat := toNat_sub uMod pMod
    have hdiffLe : diff.toNat ≤ M := by omega
    have hdiffMod : diff.toNat % M = r := by
      have hpLt := Nat.mod_lt pMod.toNat hMpos
      have hdLt := Nat.mod_lt diff.toNat hMpos
      have h2 : (pMod.toNat % M + diff.toNat % M) % M = (pMod.toNat % M + r) % M := by
        calc (pMod.toNat % M + diff.toNat % M) % M
            = (pMod.toNat + diff.toNat) % M := (Nat.add_mod pMod.toNat diff.toNat M).symm
          _ = uMod.toNat % M := by rw [show pMod.toNat + diff.toNat = uMod.toNat by omega]
          _ = (pMod.toNat + r) % M := hcong
          _ = (pMod.toNat % M + r) % M := by rw [Nat.add_mod pMod.toNat r M, Nat.add_mod (pMod.toNat % M) r M, Nat.mod_mod]
      exact mod_add_left_cancel hpLt hdLt hrLtM h2
    by_cases hdy : Natural.blt diff y = true
    · rw [ite_eq_left hdy]
      rw [blt_eq, decide_eq_true_eq] at hdy
      have hdiffLtM : diff.toNat < M := Nat.lt_of_lt_of_le hdy hyLe
      rwa [Nat.mod_eq_of_lt hdiffLtM] at hdiffMod
    · rw [ite_eq_right hdy, toNat_ofNat]
      rw [blt_eq, decide_eq_true_eq] at hdy
      have hdiffEqM : diff.toNat = M := by
        by_cases hltM : diff.toNat < M
        · rw [Nat.mod_eq_of_lt hltM] at hdiffMod; omega
        · omega
      rw [hdiffEqM, Nat.mod_self] at hdiffMod
      exact hdiffMod

/-! ## Soundness of certified 2-block Barrett division (`barrett2DivModNorm` & `barrett2DivNorm`) -/

private theorem toNat_loNat_lt (x : Natural) (m : Nat) : (loNat x m).toNat < (2 ^ 64) ^ m := by
  rw [toNat_loNat_eq]
  have hlt := natOfLimbs_lt (x.limbs.toList.take m)
  have hlen : (x.limbs.toList.take m).length ≤ m := by rw [List.length_take]; exact Nat.min_le_left ..
  exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hlen)

private theorem natOfLimbs_take_eq_natOfWindow (a : Array UInt64) :
    ∀ s : Nat, natOfLimbs (a.toList.take s) = natOfWindow a 0 s
  | 0 => by simp only [List.take_zero, natOfLimbs, natOfWindow_zero]
  | s + 1 => by
    have hsp := natOfWindow_succ_high a 0 s
    rw [Nat.zero_add] at hsp
    rw [hsp, ← natOfLimbs_take_eq_natOfWindow a s]
    by_cases hs : s < a.size
    · have hlen : s < a.toList.length := by rw [Array.length_toList]; exact hs
      have htk : a.toList.take (s + 1) = a.toList.take s ++ [a.toList[s]'hlen] :=
        List.take_succ_eq_append_getElem hlen
      rw [htk, natOfLimbs_append, List.length_take_of_le (by omega), Array.getElem_toList,
        limbAt_of_lt hs]
      simp only [natOfLimbs, Nat.mul_zero, Nat.add_zero]
    · have htk : a.toList.take (s + 1) = a.toList.take s := by
        rw [List.take_of_length_le (by rw [Array.length_toList]; omega),
            List.take_of_length_le (by rw [Array.length_toList]; omega)]
      have hl0 : limbAt a s = 0 := by unfold limbAt; rw [dite_eq_right hs]
      rw [htk, hl0, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]

private theorem toNat_loNat_top_sandwich (z : Natural) (s : Nat) (hs : 1 ≤ s) :
    let zTop := if hsz : s - 1 < z.limbs.size then z.limbs[s - 1]'hsz else 0
    zTop.toNat * (2 ^ 64) ^ (s - 1) ≤ (loNat z s).toNat ∧
    (loNat z s).toNat < (zTop.toNat + 1) * (2 ^ 64) ^ (s - 1) := by
  dsimp only
  have hlo : (loNat z s).toNat = natOfWindow z.limbs 0 s := by
    rw [toNat_loNat_eq, natOfLimbs_take_eq_natOfWindow]
  have hsp := natOfWindow_succ_high z.limbs 0 (s - 1)
  rw [Nat.zero_add, Nat.sub_add_cancel hs] at hsp
  have hlow := natOfWindow_lt z.limbs 0 (s - 1)
  have hlimb : limbAt z.limbs (s - 1) = if hsz : s - 1 < z.limbs.size then z.limbs[s - 1]'hsz else 0 := by
    unfold limbAt; rfl
  rw [hlo, hsp, hlimb]
  constructor
  · rw [Nat.mul_comm _ ((2 ^ 64) ^ (s - 1))]; omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ ((2 ^ 64) ^ (s - 1))]; omega

/-- Pure arithmetic exactness certificate for Chunk 0 of `barrett2DivNorm`:
given `B^E - 8 * y1 < mu * y1 < B^E` (`2 * y1 ≥ B^h`), `z = uTop * mu = q0 * B^s + zLo`, and
`1 ≤ zTop ≤ B - 12`, proves `q0 * y ≤ u1 < (q0 + 1) * y` and hence `q0 = u1 / y`. -/
private theorem div_exact_of_cert_mu {u1 y y0 y1 mu uTop uRest z q0 zLo zTop s h m E : Nat}
    (hsh : s ≤ h) (hm : m + 3 = s) (hE : E = h + m + 1)
    (hy_eq : y = y1 * (2 ^ 64) ^ s + y0) (hy0_lt : y0 < (2 ^ 64) ^ s)
    (hy1_ge : (2 ^ 64) ^ h ≤ 2 * y1)
    (hmu_hi : mu * y1 < (2 ^ 64) ^ E) (hmu_lo : (2 ^ 64) ^ E < mu * y1 + 8 * y1)
    (hu1_eq : u1 = uTop * (2 ^ 64) ^ E + uRest) (huRest_lt : uRest < (2 ^ 64) ^ E)
    (huTop_lt : uTop < (2 ^ 64) ^ (s - 1))
    (hz_eq : z = uTop * mu) (hz_sp : z = q0 * (2 ^ 64) ^ s + zLo)
    (hq0_lt : q0 < (2 ^ 64) ^ m)
    (hzLo_lo : zTop * (2 ^ 64) ^ (s - 1) ≤ zLo)
    (hzLo_hi : zLo < (zTop + 1) * (2 ^ 64) ^ (s - 1))
    (hzTop_lo : 1 ≤ zTop) (hzTop_hi : zTop + 12 ≤ 2 ^ 64) :
    q0 = u1 / y := by
  have hy1_pos : 0 < y1 := by
    have hp : 0 < (2 ^ 64) ^ h := Nat.pow_pos (by decide)
    omega
  have hy_pos : 0 < y := by
    have hp : 0 < (2 ^ 64) ^ s := Nat.pow_pos (by decide)
    have : 0 < y1 * (2 ^ 64) ^ s := Nat.mul_pos hy1_pos hp
    omega
  have hs1 : (2 ^ 64) ^ s = (2 ^ 64) ^ (s - 1) * 2 ^ 64 := by
    rw [← Nat.pow_succ]; congr 1; omega
  -- Lower bound: q0 * y ≤ u1
  have hlower : q0 * y ≤ u1 := by
    have h1 : (q0 * (2 ^ 64) ^ s + zLo) * y1 = uTop * (mu * y1) := by
      rw [← hz_sp, hz_eq, Nat.mul_assoc]
    have h2 : uTop * (mu * y1) ≤ uTop * (2 ^ 64) ^ E :=
      Nat.mul_le_mul_left uTop (Nat.le_of_lt hmu_hi)
    have hq0y0_lt : q0 * y0 < (2 ^ 64) ^ (m + s) := by
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hq0_lt hy0_lt
    have h2q0y0 : 2 * (q0 * y0) < (2 ^ 64) ^ (s - 1 + h) := by
      have hA : 2 * (q0 * y0) < 2 * (2 ^ 64) ^ (m + s) := Nat.mul_lt_mul_of_pos_left hq0y0_lt (by decide)
      have hB : 2 * (2 ^ 64) ^ (m + s) ≤ (2 ^ 64) ^ (m + s + 1) := by
        rw [Nat.pow_succ (2 ^ 64) (m + s), Nat.mul_comm _ (2 ^ 64)]
        exact Nat.mul_le_mul_right _ (by decide)
      have hC : (2 ^ 64) ^ (m + s + 1) ≤ (2 ^ 64) ^ (s - 1 + h) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h2zLo : (2 ^ 64) ^ (s - 1 + h) ≤ 2 * (zLo * y1) := by
      have hA : (2 ^ 64) ^ (s - 1) ≤ zLo := by
        have := Nat.le_mul_of_pos_left ((2 ^ 64) ^ (s - 1)) (show 0 < zTop by omega)
        omega
      have hB : (2 ^ 64) ^ (s - 1 + h) ≤ zLo * (2 * y1) := by
        rw [Nat.pow_add]; exact Nat.mul_le_mul hA hy1_ge
      have hC : zLo * (2 * y1) = 2 * (zLo * y1) := by ac_rfl
      omega
    have hqy_le : q0 * y0 ≤ zLo * y1 := by omega
    have hqy_eq : q0 * y = q0 * (2 ^ 64) ^ s * y1 + q0 * y0 := by
      rw [hy_eq, Nat.mul_add]; congr 1; ac_rfl
    rw [Nat.add_mul] at h1
    omega
  -- Upper bound: u1 < (q0 + 1) * y
  have hupper : u1 < (q0 + 1) * y := by
    have h1 : uTop * (2 ^ 64) ^ E ≤ uTop * (mu * y1 + 8 * y1) :=
      Nat.mul_le_mul_left uTop (Nat.le_of_lt hmu_lo)
    have h2 : uTop * (mu * y1 + 8 * y1) = (q0 * (2 ^ 64) ^ s + zLo + 8 * uTop) * y1 := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← hz_eq, hz_sp, Nat.add_mul, Nat.add_mul, Nat.add_mul]
      have : uTop * (8 * y1) = 8 * uTop * y1 := by ac_rfl
      omega
    have hgap : zLo + 8 * uTop + 3 * (2 ^ 64) ^ (s - 1) ≤ (2 ^ 64) ^ s := by
      have hz_hi' : zLo < (2 ^ 64 - 11) * (2 ^ 64) ^ (s - 1) := by
        have := Nat.mul_le_mul_right ((2 ^ 64) ^ (s - 1)) (show zTop + 1 ≤ 2 ^ 64 - 11 by omega)
        omega
      have hu_hi' : 8 * uTop < 8 * (2 ^ 64) ^ (s - 1) := Nat.mul_lt_mul_of_pos_left huTop_lt (by decide)
      have htot : (2 ^ 64 - 11) * (2 ^ 64) ^ (s - 1) + 8 * (2 ^ 64) ^ (s - 1) + 3 * (2 ^ 64) ^ (s - 1) =
          (2 ^ 64) ^ s := by
        rw [← Nat.add_mul, ← Nat.add_mul, show 2 ^ 64 - 11 + 8 + 3 = 2 ^ 64 by decide,
          Nat.mul_comm (2 ^ 64), ← hs1]
      omega
    have h3 : (q0 * (2 ^ 64) ^ s + zLo + 8 * uTop) * y1 + 3 * (2 ^ 64) ^ (s - 1) * y1 ≤
        (q0 + 1) * (2 ^ 64) ^ s * y1 := by
      have hA : (q0 * (2 ^ 64) ^ s + (zLo + 8 * uTop + 3 * (2 ^ 64) ^ (s - 1))) * y1 ≤
          (q0 * (2 ^ 64) ^ s + (2 ^ 64) ^ s) * y1 :=
        Nat.mul_le_mul_right y1 (Nat.add_le_add_left hgap _)
      have hB : (q0 * (2 ^ 64) ^ s + (2 ^ 64) ^ s) * y1 = (q0 + 1) * (2 ^ 64) ^ s * y1 := by
        rw [Nat.add_mul q0 1, Nat.one_mul]
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at hA
      rw [Nat.add_mul, Nat.add_mul]
      omega
    have hrest : uRest < 3 * (2 ^ 64) ^ (s - 1) * y1 := by
      have hA : 2 * uRest < 2 * (2 ^ 64) ^ E := Nat.mul_lt_mul_of_pos_left huRest_lt (by decide)
      have hB : (2 ^ 64) ^ E ≤ (2 ^ 64) ^ (s - 1 + h) := Nat.pow_le_pow_right (by decide) (by omega)
      have hC : 3 * (2 ^ 64) ^ (s - 1 + h) ≤ 2 * (3 * (2 ^ 64) ^ (s - 1) * y1) := by
        rw [Nat.pow_add]
        have hM := Nat.mul_le_mul_left (3 * (2 ^ 64) ^ (s - 1)) hy1_ge
        have hL : 3 * ((2 ^ 64) ^ (s - 1) * (2 ^ 64) ^ h) = 3 * (2 ^ 64) ^ (s - 1) * (2 ^ 64) ^ h := by ac_rfl
        have hR : 3 * (2 ^ 64) ^ (s - 1) * (2 * y1) = 2 * (3 * (2 ^ 64) ^ (s - 1) * y1) := by ac_rfl
        omega
      have hp : 0 < (2 ^ 64) ^ (s - 1 + h) := Nat.pow_pos (by decide)
      omega
    have h4 : (q0 + 1) * (2 ^ 64) ^ s * y1 ≤ (q0 + 1) * y := by
      rw [hy_eq, Nat.mul_add]
      have : (q0 + 1) * (2 ^ 64) ^ s * y1 = (q0 + 1) * (y1 * (2 ^ 64) ^ s) := by ac_rfl
      omega
    omega
  have hdm : DivModOk u1 y q0 (u1 - q0 * y) := by
    right
    refine ⟨hy_pos, by omega, ?_⟩
    rw [Nat.add_mul, Nat.one_mul] at hupper
    omega
  exact (divModOk_iff.mp hdm).1

private theorem shiftAddNat_scaleSmall_hi_sandwich (a mu prodHi : Natural) (m : Nat)
    (hlo : prodHi.toNat * (2 ^ 64) ^ m ≤ a.toNat * (loNat mu (m + 1)).toNat)
    (hhi : a.toNat * (loNat mu (m + 1)).toNat < prodHi.toNat * (2 ^ 64) ^ m + (2 ^ 64) ^ (m + 2)) :
    let zHi := shiftAddNat (scaleSmall (hiNat mu (m + 1)) a) prodHi 1
    zHi.toNat * (2 ^ 64) ^ m ≤ a.toNat * mu.toNat ∧
    a.toNat * mu.toNat < zHi.toNat * (2 ^ 64) ^ m + (2 ^ 64) ^ (m + 2) := by
  dsimp only
  rw [toNat_shiftAddNat_eq, toNat_scaleSmall, Nat.pow_one, Nat.add_mul, Nat.mul_assoc]
  have hpm1 : 2 ^ 64 * (2 ^ 64) ^ m = (2 ^ 64) ^ (m + 1) := by
    rw [Nat.pow_succ (2 ^ 64) m, Nat.mul_comm]
  rw [hpm1]
  have hmuSp := toNat_loNat_add_hiNat mu (m + 1)
  have hprod : a.toNat * mu.toNat =
      (hiNat mu (m + 1)).toNat * a.toNat * (2 ^ 64) ^ (m + 1) +
        a.toNat * (loNat mu (m + 1)).toNat := by
    rw [← hmuSp, Nat.mul_add, Nat.mul_comm (hiNat mu (m + 1)).toNat a.toNat, Nat.mul_assoc]
  rw [hprod]
  constructor <;> omega

private theorem div_exact_of_cert_mu_hi {u y mu uTop zHi : Natural} {m s h E : Nat}
    (hsh : s ≤ h) (hm : m + 3 = s) (hE : E = h + m + 1)
    (hy1_ge : (2 ^ 64) ^ h ≤ 2 * (hiNat y s).toNat)
    (hmu_hi : mu.toNat * (hiNat y s).toNat < (2 ^ 64) ^ E)
    (hmu_lo : (2 ^ 64) ^ E < mu.toNat * (hiNat y s).toNat + 8 * (hiNat y s).toNat)
    (huTop_eq : uTop = hiNat u E)
    (huTopSz : uTop.limbs.size ≤ s - 1)
    (hz_lo : zHi.toNat * (2 ^ 64) ^ m ≤ uTop.toNat * mu.toNat)
    (hz_hi : uTop.toNat * mu.toNat < zHi.toNat * (2 ^ 64) ^ m + (2 ^ 64) ^ (m + 2))
    (hqSz : (hiNat zHi 3).limbs.size ≤ m)
    (hzTop_lo : (1 : UInt64) ≤ (if hsz : 2 < zHi.limbs.size then zHi.limbs[2]'hsz else 0))
    (hzTop_hi : (if hsz : 2 < zHi.limbs.size then zHi.limbs[2]'hsz else 0) ≤ (0 - 13 : UInt64)) :
    (hiNat zHi 3).toNat = u.toNat / y.toNat := by
  let q := hiNat zHi 3
  let zTop := if hsz : 2 < zHi.limbs.size then zHi.limbs[2]'hsz else 0
  have hs1 : m + 2 = s - 1 := by omega
  have hBs : (2 ^ 64) ^ 3 * (2 ^ 64) ^ m = (2 ^ 64) ^ s := by
    rw [← Nat.pow_add]; congr 1; omega
  have hBs1 : (2 ^ 64) ^ 2 * (2 ^ 64) ^ m = (2 ^ 64) ^ (s - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  let err := uTop.toNat * mu.toNat - zHi.toNat * (2 ^ 64) ^ m
  have herrLt : err < (2 ^ 64) ^ (s - 1) := by rw [← hs1]; omega
  let zLo := (loNat zHi 3).toNat * (2 ^ 64) ^ m + err
  have hz_sp : uTop.toNat * mu.toNat = q.toNat * (2 ^ 64) ^ s + zLo := by
    have h3 := (toNat_loNat_add_hiNat zHi 3).symm
    have hm3 := congrArg (· * (2 ^ 64) ^ m) h3
    rw [Nat.add_mul, Nat.mul_assoc, hBs] at hm3
    dsimp only [q, zLo, err]
    omega
  have ⟨hlo3_lo, hlo3_hi⟩ := toNat_loNat_top_sandwich zHi 3 (by decide)
  change zTop.toNat * (2 ^ 64) ^ 2 ≤ (loNat zHi 3).toNat at hlo3_lo
  change (loNat zHi 3).toNat < (zTop.toNat + 1) * (2 ^ 64) ^ 2 at hlo3_hi
  have hP : 0 < (2 ^ 64) ^ m := Nat.pow_pos (by decide)
  have hP1 : 0 < (2 ^ 64) ^ (s - 1) := Nat.pow_pos (by decide)
  have hzLo_lb : zTop.toNat * (2 ^ 64) ^ (s - 1) ≤ zLo := by
    have h1 := Nat.mul_le_mul_right ((2 ^ 64) ^ m) hlo3_lo
    rw [Nat.mul_assoc, hBs1] at h1
    dsimp only [zLo]; omega
  have hzLo_ub : zLo < (zTop.toNat + 2) * (2 ^ 64) ^ (s - 1) := by
    have h1 := Nat.mul_lt_mul_of_pos_right hlo3_hi hP
    rw [Nat.mul_assoc, hBs1] at h1
    have hadd : (zTop.toNat + 2) * (2 ^ 64) ^ (s - 1) =
        (zTop.toNat + 1) * (2 ^ 64) ^ (s - 1) + (2 ^ 64) ^ (s - 1) := by
      rw [show zTop.toNat + 2 = (zTop.toNat + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    dsimp only [zLo]; omega
  let t := zLo / (2 ^ 64) ^ (s - 1)
  have ht_lo : t * (2 ^ 64) ^ (s - 1) ≤ zLo := Nat.div_mul_le_self zLo _
  have ht_hi : zLo < (t + 1) * (2 ^ 64) ^ (s - 1) := by
    have hdm := Nat.div_add_mod zLo ((2 ^ 64) ^ (s - 1))
    have hmlt := Nat.mod_lt zLo hP1
    rw [Nat.mul_comm ((2 ^ 64) ^ (s - 1))] at hdm
    rw [Nat.add_mul, Nat.one_mul]
    dsimp only [t]; omega
  have ht_ge : zTop.toNat ≤ t := (Nat.le_div_iff_mul_le hP1).mpr hzLo_lb
  have ht_le : t ≤ zTop.toNat + 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hP1).mpr hzLo_ub)
  have hzTop_lo' : 1 ≤ zTop.toNat := by
    have := UInt64.le_iff_toNat_le.mp hzTop_lo
    have h1 : (1 : UInt64).toNat = 1 := by decide
    dsimp only [zTop]; omega
  have hzTop_hi' : zTop.toNat + 13 ≤ 2 ^ 64 := by
    have := UInt64.le_iff_toNat_le.mp hzTop_hi
    have h13 : (0 - 13 : UInt64).toNat = 2 ^ 64 - 13 := by decide
    dsimp only [zTop]; omega
  have hq_lt : q.toNat < (2 ^ 64) ^ m :=
    Nat.lt_of_lt_of_le (toNat_lt q) (Nat.pow_le_pow_right (by decide) hqSz)
  have huTop_lt : uTop.toNat < (2 ^ 64) ^ (s - 1) :=
    Nat.lt_of_lt_of_le (toNat_lt uTop) (Nat.pow_le_pow_right (by decide) huTopSz)
  subst huTop_eq
  exact div_exact_of_cert_mu hsh hm hE (toNat_loNat_add_hiNat y s).symm
    (toNat_loNat_lt y s) hy1_ge hmu_hi hmu_lo
    (toNat_loNat_add_hiNat u E).symm (toNat_loNat_lt u E) huTop_lt
    rfl hz_sp hq_lt ht_lo ht_hi (by omega) (by omega)

private theorem barrettCertStepQR_ok (k m s h E : Nat) (u y mu : Natural) (certOk : Bool)
    (hy0 : y.limbs.size ≠ 0) (hk1 : 1 ≤ k) (hk28 : k ≤ 28)
    (hyLe : y.limbs.size ≤ 2 ^ k) (hmuLo : (loNat mu (m + 1)).limbs.size ≤ 2 ^ k)
    (hsh : s ≤ h) (hm : m + 3 = s) (hE : E = h + m + 1)
    (hy1_ge : (2 ^ 64) ^ h ≤ 2 * (hiNat y s).toNat)
    (hcert : certOk = true →
      mu.toNat * (hiNat y s).toNat < (2 ^ 64) ^ E ∧
      (2 ^ 64) ^ E < mu.toNat * (hiNat y s).toNat + 8 * (hiNat y s).toNat) :
    let ctx := NttFast.makeNttCtx k
    let fmu := NttFast.nttFwdWithCtx ctx (loNat mu (m + 1)).limbs
    let fy := NttFast.nttFwdWithCtx ctx y.limbs
    let res := barrettCertStepQR u y ctx fmu fy (hiNat mu (m + 1)) m s E certOk
    DivModOk u.toNat y.toNat res.q.toNat res.r.toNat := by
  dsimp only
  unfold barrettCertStepQR
  have hypos : 0 < y.toNat := toNat_pos_of_size_ne hy0
  let ctx := NttFast.makeNttCtx k
  let fmu := NttFast.nttFwdWithCtx ctx (loNat mu (m + 1)).limbs
  let fy := NttFast.nttFwdWithCtx ctx y.limbs
  let uTop := hiNat u E
  by_cases hu0 : uTop.limbs.size = 0
  · rw [ite_eq_left hu0]
    by_cases hlt : Natural.blt u y = true
    · rw [ite_eq_left hlt]
      rw [blt_eq, decide_eq_true_eq] at hlt
      right
      refine ⟨hypos, ?_, hlt⟩
      rw [toNat_eq_zero_of_size_eq hu0, Nat.zero_mul, Nat.zero_add]
    · rw [ite_eq_right hlt]
      exact barrettAdjust_ok 12 u y (ofNat 0) (ofNat 0) hypos (by simp [toNat_ofNat])
  · rw [ite_eq_right hu0]
    by_cases hfast : (certOk && decide (uTop.limbs.size ≤ s - 1) &&
        decide (m ≤ uTop.limbs.size + fmu.len) &&
        decide (uTop.limbs.size + fmu.len ≤ ctx.n)) = true
    · rw [ite_eq_left hfast]
      dsimp only
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
      have hcertT : certOk = true := hfast.1.1.1
      have huTopSz : uTop.limbs.size ≤ s - 1 := hfast.1.1.2
      have hcn : ctx.n = 2 ^ k := makeNttCtx_n k hk1 hk28
      have hlen : fmu.len = (loNat mu (m + 1)).limbs.size :=
        nttFwdWithCtx_len_makeNttCtx k (loNat mu (m + 1)).limbs hk1 hk28 hmuLo
      have hmLe : m ≤ uTop.limbs.size + (loNat mu (m + 1)).limbs.size := by
        have h1 := hfast.1.2
        dsimp only [fmu] at h1; rw [hlen] at h1; exact h1
      have hfit : uTop.limbs.size + (loNat mu (m + 1)).limbs.size ≤ 2 ^ k := by
        have h2 := hfast.2
        dsimp only [fmu, ctx] at h2
        rw [hlen, hcn] at h2; exact h2
      have hz_sand :
          let prodHi := ofLimbs (NttFast.nttMulFwdHiConsumeWithCtx ctx (NttFast.nttFwdWithCtx ctx uTop.limbs) fmu m)
          let zHi := shiftAddNat (scaleSmall (hiNat mu (m + 1)) uTop) prodHi 1
          zHi.toNat * (2 ^ 64) ^ m ≤ uTop.toNat * mu.toNat ∧
          uTop.toNat * mu.toNat < zHi.toNat * (2 ^ 64) ^ m + (2 ^ 64) ^ (m + 2) := by
        have ⟨_, hlo, hhi⟩ :=
          NttFast.nttMulFwdHiConsumeWithCtx_spec k uTop.limbs (loNat mu (m + 1)).limbs m hk1 hk28 hfit hmLe
        dsimp only [fmu, ctx]
        apply shiftAddNat_scaleSmall_hi_sandwich uTop mu _ m
        · rw [toNat_ofLimbs]; exact hlo
        · rw [toNat_ofLimbs]; exact hhi
      have hbody : ∀ zHi : Natural,
          zHi.toNat * (2 ^ 64) ^ m ≤ uTop.toNat * mu.toNat →
          uTop.toNat * mu.toNat < zHi.toNat * (2 ^ 64) ^ m + (2 ^ 64) ^ (m + 2) →
          let q := hiNat zHi 3
          let zTop := if hsz : 2 < zHi.limbs.size then zHi.limbs[2]'hsz else 0
          let res :=
            if q.limbs.size ≤ m && (1 : UInt64) ≤ zTop && zTop ≤ (0 - 13 : UInt64) then
              if q.limbs.size = 0 then ⟨q, u⟩
              else if q.limbs.size ≤ ctx.n && fy.len ≤ ctx.n then
                let fq := NttFast.nttFwdWithCtx ctx q.limbs
                let g := NttFast.nttCyclicModBnm1ConsumeWithCtx ctx fq fy
                let cy := ofLimbs (((Array.emptyWithCapacity 2).push g.cy0).push g.cy1)
                let pSum := Natural.add (ofLimbs g.out) cy
                let uMod := foldBnm1 u ctx.n
                let pMod := foldBnm1 pSum ctx.n
                if uMod.limbs.size ≤ ctx.n && pMod.limbs.size ≤ ctx.n then
                  ⟨q, subModBnm1Core uMod pMod ctx.n y⟩
                else barrettAdjust 12 u y q (mulFast q y)
              else barrettAdjust 12 u y q (mulFast q y)
            else barrettAdjust 12 u y q (mulFast q y)
          DivModOk u.toNat y.toNat res.q.toNat res.r.toNat := by
        intro zHi hz_lo hz_hi
        dsimp only
        let q := hiNat zHi 3
        let zTop := if hsz : 2 < zHi.limbs.size then zHi.limbs[2]'hsz else 0
        by_cases hchk : (decide (q.limbs.size ≤ m) && decide ((1 : UInt64) ≤ zTop) &&
            decide (zTop ≤ (0 - 13 : UInt64))) = true
        · rw [ite_eq_left hchk]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
          have ⟨hmu_hi, hmu_lo⟩ := hcert hcertT
          have hqEq : q.toNat = u.toNat / y.toNat :=
            div_exact_of_cert_mu_hi hsh hm hE hy1_ge hmu_hi hmu_lo rfl huTopSz hz_lo hz_hi
              hchk.1.1 hchk.1.2 hchk.2
          have hqLo : q.toNat * y.toNat ≤ u.toNat := by
            rw [hqEq]; exact Nat.div_mul_le_self u.toNat y.toNat
          have hqHi : u.toNat < (q.toNat + 1) * y.toNat := by
            rw [hqEq, Nat.add_mul, Nat.one_mul]
            have hdm := Nat.div_add_mod u.toNat y.toNat
            have hmlt := Nat.mod_lt u.toNat hypos
            rw [Nat.mul_comm y.toNat] at hdm; omega
          by_cases hq0 : q.limbs.size = 0
          · rw [ite_eq_left hq0]
            right
            have hqz : q.toNat = 0 := toNat_eq_zero_of_size_eq hq0
            rw [hqz, Nat.zero_add, Nat.one_mul] at hqHi
            exact ⟨hypos, by rw [hqz, Nat.zero_mul, Nat.zero_add], hqHi⟩
          · rw [ite_eq_right hq0]
            by_cases hcyc : (decide (q.limbs.size ≤ ctx.n) && decide (fy.len ≤ ctx.n)) = true
            · rw [ite_eq_left hcyc]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcyc
              have hqLeN : q.limbs.size ≤ 2 ^ k := by rw [← hcn]; exact hcyc.1
              have ⟨_, _, hcycMod⟩ := NttFast.nttCyclicModBnm1ConsumeWithCtx_spec k q.limbs y.limbs hk1 hk28 hqLeN hyLe
              let g := NttFast.nttCyclicModBnm1ConsumeWithCtx ctx (NttFast.nttFwdWithCtx ctx q.limbs) fy
              let cy := ofLimbs (((Array.emptyWithCapacity 2).push g.cy0).push g.cy1)
              let pSum := Natural.add (ofLimbs g.out) cy
              let uMod := foldBnm1 u ctx.n
              let pMod := foldBnm1 pSum ctx.n
              by_cases hmodSz : (decide (uMod.limbs.size ≤ ctx.n) && decide (pMod.limbs.size ≤ ctx.n)) = true
              · rw [ite_eq_left hmodSz]
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hmodSz
                have h1N : 1 ≤ ctx.n := by rw [hcn]; exact Nat.one_le_pow k 2 (by decide)
                have hyLeM : y.toNat ≤ (2 ^ 64) ^ ctx.n - 1 := by
                  have hyLeN : y.limbs.size ≤ ctx.n := by rw [hcn]; exact hyLe
                  have hlt := Nat.lt_of_lt_of_le (toNat_lt y) (Nat.pow_le_pow_right (by decide) hyLeN)
                  omega
                have hpSumMod : pSum.toNat % ((2 ^ 64) ^ ctx.n - 1) = (q.toNat * y.toNat) % ((2 ^ 64) ^ ctx.n - 1) := by
                  dsimp only [pSum, cy, g]
                  rw [toNat_add, toNat_ofLimbs, toNat_ofLimbs_pair, ← Nat.add_assoc, hcn]
                  exact hcycMod
                have hrEq : (subModBnm1Core uMod pMod ctx.n y).toNat = u.toNat - q.toNat * y.toNat :=
                  toNat_subModBnm1Core_exact h1N hyLeM hqLo hqHi hmodSz.1 hmodSz.2
                    (toNat_foldBnm1_mod u ctx.n)
                    ((toNat_foldBnm1_mod pSum ctx.n).trans hpSumMod)
                dsimp only [q] at hrEq hqLo hqHi
                right
                refine ⟨hypos, by dsimp only; rw [hrEq]; omega, ?_⟩
                dsimp only; rw [hrEq]; rw [Nat.add_mul, Nat.one_mul] at hqHi; omega
              · rw [ite_eq_right hmodSz]
                exact barrettAdjust_ok 12 u y q (mulFast q y) hypos (toNat_mulFast q y)
            · rw [ite_eq_right hcyc]
              exact barrettAdjust_ok 12 u y q (mulFast q y) hypos (toNat_mulFast q y)
        · rw [ite_eq_right hchk]
          exact barrettAdjust_ok 12 u y q (mulFast q y) hypos (toNat_mulFast q y)
      exact hbody _ hz_sand.1 hz_sand.2
    · rw [ite_eq_right hfast]
      let qHat := estQDivWithCtx ctx fmu (hiNat mu (m + 1)) m s uTop
      exact barrettAdjust_ok 12 u y qHat (mulFast qHat y) hypos (toNat_mulFast qHat y)

private theorem toNat_barrettCertStepQ (k m s h E : Nat) (u y mu : Natural) (certOk : Bool)
    (hy0 : y.limbs.size ≠ 0) (hk1 : 1 ≤ k) (hk28 : k ≤ 28)
    (hmuLo : (loNat mu (m + 1)).limbs.size ≤ 2 ^ k)
    (hsh : s ≤ h) (hm : m + 3 = s) (hE : E = h + m + 1)
    (hy1_ge : (2 ^ 64) ^ h ≤ 2 * (hiNat y s).toNat)
    (hcert : certOk = true →
      mu.toNat * (hiNat y s).toNat < (2 ^ 64) ^ E ∧
      (2 ^ 64) ^ E < mu.toNat * (hiNat y s).toNat + 8 * (hiNat y s).toNat) :
    let ctx := NttFast.makeNttCtx k
    let fmu := NttFast.nttFwdWithCtx ctx (loNat mu (m + 1)).limbs
    (barrettCertStepQ u y ctx fmu (hiNat mu (m + 1)) m s E certOk).toNat = u.toNat / y.toNat := by
  dsimp only
  unfold barrettCertStepQ
  have hypos : 0 < y.toNat := toNat_pos_of_size_ne hy0
  let ctx := NttFast.makeNttCtx k
  let fmu := NttFast.nttFwdWithCtx ctx (loNat mu (m + 1)).limbs
  let uTop := hiNat u E
  by_cases hu0 : uTop.limbs.size = 0
  · rw [ite_eq_left hu0]
    by_cases hlt : Natural.blt u y = true
    · rw [ite_eq_left hlt]
      rw [blt_eq] at hlt
      rw [toNat_eq_zero_of_size_eq hu0, Nat.div_eq_of_lt (of_decide_eq_true hlt)]
    · rw [ite_eq_right hlt]
      exact (divModOk_iff.mp (barrettAdjust_ok 12 u y (ofNat 0) (ofNat 0) hypos (by simp [toNat_ofNat]))).1
  · rw [ite_eq_right hu0]
    by_cases hfast : (certOk && decide (uTop.limbs.size ≤ s - 1) &&
        decide (m ≤ uTop.limbs.size + fmu.len) &&
        decide (uTop.limbs.size + fmu.len ≤ ctx.n)) = true
    · rw [ite_eq_left hfast]
      dsimp only
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
      have hcertT : certOk = true := hfast.1.1.1
      have huTopSz : uTop.limbs.size ≤ s - 1 := hfast.1.1.2
      have hlen : fmu.len = (loNat mu (m + 1)).limbs.size :=
        nttFwdWithCtx_len_makeNttCtx k (loNat mu (m + 1)).limbs hk1 hk28 hmuLo
      have hmLe : m ≤ uTop.limbs.size + (loNat mu (m + 1)).limbs.size := by
        have h1 := hfast.1.2
        dsimp only [fmu] at h1; rw [hlen] at h1; exact h1
      have hfit : uTop.limbs.size + (loNat mu (m + 1)).limbs.size ≤ 2 ^ k := by
        have hcn := makeNttCtx_n k hk1 hk28
        have h2 := hfast.2
        dsimp only [fmu, ctx] at h2
        rw [hlen, hcn] at h2; exact h2
      have hz_sand :
          let prodHi := ofLimbs (NttFast.nttMulFwdHiConsumeWithCtx ctx (NttFast.nttFwdWithCtx ctx uTop.limbs) fmu m)
          let zHi := shiftAddNat (scaleSmall (hiNat mu (m + 1)) uTop) prodHi 1
          zHi.toNat * (2 ^ 64) ^ m ≤ uTop.toNat * mu.toNat ∧
          uTop.toNat * mu.toNat < zHi.toNat * (2 ^ 64) ^ m + (2 ^ 64) ^ (m + 2) := by
        have ⟨_, hlo, hhi⟩ :=
          NttFast.nttMulFwdHiConsumeWithCtx_spec k uTop.limbs (loNat mu (m + 1)).limbs m hk1 hk28 hfit hmLe
        dsimp only [fmu, ctx]
        apply shiftAddNat_scaleSmall_hi_sandwich uTop mu _ m
        · rw [toNat_ofLimbs]; exact hlo
        · rw [toNat_ofLimbs]; exact hhi
      have hbody : ∀ zHi : Natural,
          zHi.toNat * (2 ^ 64) ^ m ≤ uTop.toNat * mu.toNat →
          uTop.toNat * mu.toNat < zHi.toNat * (2 ^ 64) ^ m + (2 ^ 64) ^ (m + 2) →
          let q := hiNat zHi 3
          let zTop := if hsz : 2 < zHi.limbs.size then zHi.limbs[2]'hsz else 0
          (if q.limbs.size ≤ m && (1 : UInt64) ≤ zTop && zTop ≤ (0 - 13 : UInt64) then q
           else (barrettAdjust 12 u y q (mulFast q y)).q).toNat = u.toNat / y.toNat := by
        intro zHi hz_lo hz_hi
        dsimp only
        let q := hiNat zHi 3
        let zTop := if hsz : 2 < zHi.limbs.size then zHi.limbs[2]'hsz else 0
        by_cases hchk : (decide (q.limbs.size ≤ m) && decide ((1 : UInt64) ≤ zTop) &&
            decide (zTop ≤ (0 - 13 : UInt64))) = true
        · rw [ite_eq_left hchk]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
          have ⟨hmu_hi, hmu_lo⟩ := hcert hcertT
          exact div_exact_of_cert_mu_hi hsh hm hE hy1_ge hmu_hi hmu_lo rfl huTopSz hz_lo hz_hi
            hchk.1.1 hchk.1.2 hchk.2
        · rw [ite_eq_right hchk]
          exact (divModOk_iff.mp (barrettAdjust_ok 12 u y q (mulFast q y) hypos (toNat_mulFast q y))).1
      exact hbody _ hz_sand.1 hz_sand.2
    · rw [ite_eq_right hfast]
      let qHat := estQDivWithCtx ctx fmu (hiNat mu (m + 1)) m s uTop
      exact (divModOk_iff.mp (barrettAdjust_ok 12 u y qHat (mulFast qHat y) hypos (toNat_mulFast qHat y))).1

private theorem barrett2DivModBlockBody_ok (k m s h E : Nat) (u y mu : Natural) (certOk : Bool)
    (hk1 : 1 ≤ k) (hk28 : k ≤ 28)
    (hyLe : y.limbs.size ≤ 2 ^ k) (hmuLo : (loNat mu (m + 1)).limbs.size ≤ 2 ^ k)
    (hsh : s ≤ h) (hm : m + 3 = s) (hE : E = h + m + 1)
    (hy1_ge : (2 ^ 64) ^ h ≤ 2 * (hiNat y s).toNat)
    (hcert : certOk = true →
      mu.toNat * (hiNat y s).toNat < (2 ^ 64) ^ E ∧
      (2 ^ 64) ^ E < mu.toNat * (hiNat y s).toNat + 8 * (hiNat y s).toNat) :
    let ctx := NttFast.makeNttCtx k
    let fmu := NttFast.nttFwdWithCtx ctx (loNat mu (m + 1)).limbs
    let fy := NttFast.nttFwdWithCtx ctx y.limbs
    let res := barrett2DivModBlockBody u y ctx fmu fy (hiNat mu (m + 1)) m s E certOk
    DivModOk u.toNat y.toNat res.q.toNat res.r.toNat := by
  dsimp only
  unfold barrett2DivModBlockBody
  by_cases h0 : y.limbs.size = 0
  · rw [ite_eq_left h0]; exact divModSchool_ok u y
  · rw [ite_eq_right h0]
    dsimp only
    have hypos : 0 < y.toNat := toNat_pos_of_size_ne h0
    let ctx := NttFast.makeNttCtx k
    let fmu := NttFast.nttFwdWithCtx ctx (loNat mu (m + 1)).limbs
    let fy := NttFast.nttFwdWithCtx ctx y.limbs
    let uHi := hiNat u m
    let uLo := loNat u m
    let qr1 := barrettCertStepQR uHi y ctx fmu fy (hiNat mu (m + 1)) m s E certOk
    have hqr1ok : DivModOk uHi.toNat y.toNat qr1.q.toNat qr1.r.toNat :=
      barrettCertStepQR_ok k m s h E uHi y mu certOk h0 hk1 hk28 hyLe hmuLo hsh hm hE hy1_ge hcert
    rcases hqr1ok with ⟨hz, _⟩ | ⟨_, hqr1, _⟩
    · omega
    let u1 := shiftAddNat qr1.r uLo m
    let qr0 := barrettCertStepQR u1 y ctx fmu fy (hiNat mu (m + 1)) m s E certOk
    have hqr0ok : DivModOk u1.toNat y.toNat qr0.q.toNat qr0.r.toNat :=
      barrettCertStepQR_ok k m s h E u1 y mu certOk h0 hk1 hk28 hyLe hmuLo hsh hm hE hy1_ge hcert
    rcases hqr0ok with ⟨hz, _⟩ | ⟨_, hqr0, hr0⟩
    · omega
    right
    refine ⟨hypos, ?_, hr0⟩
    change (shiftAddNat qr1.q qr0.q m).toNat * y.toNat + qr0.r.toNat = u.toNat
    rw [toNat_shiftAddNat_eq]
    have hu1_eq : u1.toNat = qr1.r.toNat * (2 ^ 64) ^ m + uLo.toNat := toNat_shiftAddNat_eq _ _ _
    have hu_eq : u.toNat = uHi.toNat * (2 ^ 64) ^ m + uLo.toNat := (toNat_loNat_add_hiNat u m).symm
    have hstep : qr1.q.toNat * (2 ^ 64) ^ m * y.toNat + qr1.r.toNat * (2 ^ 64) ^ m =
        uHi.toNat * (2 ^ 64) ^ m := by
      rw [Nat.mul_right_comm _ ((2 ^ 64) ^ m) y.toNat, ← Nat.add_mul, hqr1]
    rw [Nat.add_mul]
    rw [hu1_eq] at hqr0
    omega

private theorem barrett2DivModBlockFuel_ok (k m s h E : Nat) (y mu : Natural) (certOk : Bool)
    (hk1 : 1 ≤ k) (hk28 : k ≤ 28)
    (hyLe : y.limbs.size ≤ 2 ^ k) (hmuLo : (loNat mu (m + 1)).limbs.size ≤ 2 ^ k)
    (hsh : s ≤ h) (hm : m + 3 = s) (hE : E = h + m + 1)
    (hy1_ge : (2 ^ 64) ^ h ≤ 2 * (hiNat y s).toNat)
    (hcert : certOk = true →
      mu.toNat * (hiNat y s).toNat < (2 ^ 64) ^ E ∧
      (2 ^ 64) ^ E < mu.toNat * (hiNat y s).toNat + 8 * (hiNat y s).toNat) :
    ∀ (fuel : Nat) (x : Natural),
      let ctx := NttFast.makeNttCtx k
      let fmu := NttFast.nttFwdWithCtx ctx (loNat mu (m + 1)).limbs
      let fy := NttFast.nttFwdWithCtx ctx y.limbs
      let res := barrett2DivModBlockFuel fuel x y ctx fmu fy (hiNat mu (m + 1)) m s E certOk
      DivModOk x.toNat y.toNat res.q.toNat res.r.toNat
  | fuel, x => by
    dsimp only
    unfold barrett2DivModBlockFuel
    by_cases h0 : y.limbs.size = 0
    · rw [ite_eq_left h0]; exact divModSchool_ok x y
    · rw [ite_eq_right h0]
      by_cases hfit : (decide (x.limbs.size ≤ y.limbs.size + 2 * m) &&
          Natural.blt (hiNat x (2 * m)) y) = true
      · rw [ite_eq_left hfit]
        exact barrett2DivModBlockBody_ok k m s h E x y mu certOk hk1 hk28 hyLe hmuLo hsh hm hE hy1_ge hcert
      · rw [ite_eq_right hfit]
        cases fuel with
        | zero => exact divModBZ_ok _ x y
        | succ f =>
          dsimp only
          have hypos : 0 < y.toNat := toNat_pos_of_size_ne h0
          let ctx := NttFast.makeNttCtx k
          let fmu := NttFast.nttFwdWithCtx ctx (loNat mu (m + 1)).limbs
          let fy := NttFast.nttFwdWithCtx ctx y.limbs
          let xTop := hiNat x (2 * m)
          let xBot := loNat x (2 * m)
          have htopOk : DivModOk xTop.toNat y.toNat
              (if xTop.limbs.size < y.limbs.size + bzMinQ then divModSchool xTop y
               else barrett2DivModBlockFuel f xTop y ctx fmu fy (hiNat mu (m + 1)) m s E certOk).q.toNat
              (if xTop.limbs.size < y.limbs.size + bzMinQ then divModSchool xTop y
               else barrett2DivModBlockFuel f xTop y ctx fmu fy (hiNat mu (m + 1)) m s E certOk).r.toNat := by
            by_cases hsh' : xTop.limbs.size < y.limbs.size + bzMinQ
            · rw [ite_eq_left hsh']; exact divModSchool_ok xTop y
            · rw [ite_eq_right hsh']
              exact barrett2DivModBlockFuel_ok k m s h E y mu certOk hk1 hk28 hyLe hmuLo hsh hm hE hy1_ge hcert f xTop
          generalize
              (if xTop.limbs.size < y.limbs.size + bzMinQ then divModSchool xTop y
               else barrett2DivModBlockFuel f xTop y ctx fmu fy (hiNat mu (m + 1)) m s E certOk) = qrTop at htopOk ⊢
          rcases htopOk with ⟨hz, _⟩ | ⟨_, hqrTop, _⟩
          · omega
          let u := shiftAddNat qrTop.r xBot (2 * m)
          let qrLow := barrett2DivModBlockBody u y ctx fmu fy (hiNat mu (m + 1)) m s E certOk
          have hlowOk : DivModOk u.toNat y.toNat qrLow.q.toNat qrLow.r.toNat :=
            barrett2DivModBlockBody_ok k m s h E u y mu certOk hk1 hk28 hyLe hmuLo hsh hm hE hy1_ge hcert
          rcases hlowOk with ⟨hz, _⟩ | ⟨_, hqrLow, hrLow⟩
          · omega
          right
          refine ⟨hypos, ?_, hrLow⟩
          change (shiftAddNat qrTop.q qrLow.q (2 * m)).toNat * y.toNat + qrLow.r.toNat = x.toNat
          rw [toNat_shiftAddNat_eq]
          have hu_eq : u.toNat = qrTop.r.toNat * (2 ^ 64) ^ (2 * m) + xBot.toNat :=
            toNat_shiftAddNat_eq _ _ _
          have hx_eq : x.toNat = xTop.toNat * (2 ^ 64) ^ (2 * m) + xBot.toNat :=
            (toNat_loNat_add_hiNat x (2 * m)).symm
          have hstep : qrTop.q.toNat * (2 ^ 64) ^ (2 * m) * y.toNat +
              qrTop.r.toNat * (2 ^ 64) ^ (2 * m) = xTop.toNat * (2 ^ 64) ^ (2 * m) := by
            rw [Nat.mul_right_comm _ ((2 ^ 64) ^ (2 * m)) y.toNat, ← Nat.add_mul, hqrTop]
          rw [Nat.add_mul]
          rw [hu_eq] at hqrLow
          omega

private theorem toNat_barrett2DivBlockBody (k m s h E : Nat) (u y mu : Natural) (certOk : Bool)
    (hk1 : 1 ≤ k) (hk28 : k ≤ 28)
    (hyLe : y.limbs.size ≤ 2 ^ k) (hmuLo : (loNat mu (m + 1)).limbs.size ≤ 2 ^ k)
    (hsh : s ≤ h) (hm : m + 3 = s) (hE : E = h + m + 1)
    (hy1_ge : (2 ^ 64) ^ h ≤ 2 * (hiNat y s).toNat)
    (hcert : certOk = true →
      mu.toNat * (hiNat y s).toNat < (2 ^ 64) ^ E ∧
      (2 ^ 64) ^ E < mu.toNat * (hiNat y s).toNat + 8 * (hiNat y s).toNat) :
    let ctx := NttFast.makeNttCtx k
    let fmu := NttFast.nttFwdWithCtx ctx (loNat mu (m + 1)).limbs
    let fy := NttFast.nttFwdWithCtx ctx y.limbs
    (barrett2DivBlockBody u y ctx fmu fy (hiNat mu (m + 1)) m s E certOk).toNat =
      u.toNat / y.toNat := by
  dsimp only
  unfold barrett2DivBlockBody
  by_cases h0 : y.limbs.size = 0
  · rw [ite_eq_left h0]; exact (divModOk_iff.mp (divModSchool_ok u y)).1
  · rw [ite_eq_right h0]
    dsimp only
    have hypos : 0 < y.toNat := toNat_pos_of_size_ne h0
    let ctx := NttFast.makeNttCtx k
    let fmu := NttFast.nttFwdWithCtx ctx (loNat mu (m + 1)).limbs
    let fy := NttFast.nttFwdWithCtx ctx y.limbs
    let uHi := hiNat u m
    let uLo := loNat u m
    let qr1 := barrettCertStepQR uHi y ctx fmu fy (hiNat mu (m + 1)) m s E certOk
    have hqr1ok : DivModOk uHi.toNat y.toNat qr1.q.toNat qr1.r.toNat :=
      barrettCertStepQR_ok k m s h E uHi y mu certOk h0 hk1 hk28 hyLe hmuLo hsh hm hE hy1_ge hcert
    rcases hqr1ok with ⟨hz, _⟩ | ⟨_, hqr1, _⟩
    · omega
    let u1 := shiftAddNat qr1.r uLo m
    have hq0 : (barrettCertStepQ u1 y ctx fmu (hiNat mu (m + 1)) m s E certOk).toNat = u1.toNat / y.toNat :=
      toNat_barrettCertStepQ k m s h E u1 y mu certOk h0 hk1 hk28 hmuLo hsh hm hE hy1_ge hcert
    change (shiftAddNat qr1.q (barrettCertStepQ u1 y ctx fmu (hiNat mu (m + 1)) m s E certOk) m).toNat = u.toNat / y.toNat
    rw [toNat_shiftAddNat_eq, hq0]
    have hu_decomp : u.toNat = qr1.q.toNat * (2 ^ 64) ^ m * y.toNat + u1.toNat := by
      have hu1_eq : u1.toNat = qr1.r.toNat * (2 ^ 64) ^ m + uLo.toNat := toNat_shiftAddNat_eq _ _ _
      have hu_eq : u.toNat = uHi.toNat * (2 ^ 64) ^ m + uLo.toNat := (toNat_loNat_add_hiNat u m).symm
      have hstep : qr1.q.toNat * (2 ^ 64) ^ m * y.toNat + qr1.r.toNat * (2 ^ 64) ^ m =
          uHi.toNat * (2 ^ 64) ^ m := by
        rw [Nat.mul_right_comm _ ((2 ^ 64) ^ m) y.toNat, ← Nat.add_mul, hqr1]
      omega
    rw [hu_decomp, Nat.add_comm (qr1.q.toNat * (2 ^ 64) ^ m * y.toNat) u1.toNat,
      Nat.add_mul_div_right _ _ hypos, Nat.add_comm]

private theorem toNat_barrett2DivBlockFuel (k m s h E : Nat) (y mu : Natural) (certOk : Bool)
    (hk1 : 1 ≤ k) (hk28 : k ≤ 28)
    (hyLe : y.limbs.size ≤ 2 ^ k) (hmuLo : (loNat mu (m + 1)).limbs.size ≤ 2 ^ k)
    (hsh : s ≤ h) (hm : m + 3 = s) (hE : E = h + m + 1)
    (hy1_ge : (2 ^ 64) ^ h ≤ 2 * (hiNat y s).toNat)
    (hcert : certOk = true →
      mu.toNat * (hiNat y s).toNat < (2 ^ 64) ^ E ∧
      (2 ^ 64) ^ E < mu.toNat * (hiNat y s).toNat + 8 * (hiNat y s).toNat) :
    ∀ (fuel : Nat) (x : Natural),
      let ctx := NttFast.makeNttCtx k
      let fmu := NttFast.nttFwdWithCtx ctx (loNat mu (m + 1)).limbs
      let fy := NttFast.nttFwdWithCtx ctx y.limbs
      (barrett2DivBlockFuel fuel x y ctx fmu fy (hiNat mu (m + 1)) m s E certOk).toNat =
        x.toNat / y.toNat
  | fuel, x => by
    dsimp only
    unfold barrett2DivBlockFuel
    by_cases h0 : y.limbs.size = 0
    · rw [ite_eq_left h0]; exact (divModOk_iff.mp (divModSchool_ok x y)).1
    · rw [ite_eq_right h0]
      by_cases hfit : (decide (x.limbs.size ≤ y.limbs.size + 2 * m) &&
          Natural.blt (hiNat x (2 * m)) y) = true
      · rw [ite_eq_left hfit]
        exact toNat_barrett2DivBlockBody k m s h E x y mu certOk hk1 hk28 hyLe hmuLo hsh hm hE hy1_ge hcert
      · rw [ite_eq_right hfit]
        cases fuel with
        | zero => exact (divModOk_iff.mp (divModBZ_ok _ x y)).1
        | succ f =>
          dsimp only
          have hypos : 0 < y.toNat := toNat_pos_of_size_ne h0
          let ctx := NttFast.makeNttCtx k
          let fmu := NttFast.nttFwdWithCtx ctx (loNat mu (m + 1)).limbs
          let fy := NttFast.nttFwdWithCtx ctx y.limbs
          let xTop := hiNat x (2 * m)
          let xBot := loNat x (2 * m)
          have htopOk : DivModOk xTop.toNat y.toNat
              (if xTop.limbs.size < y.limbs.size + bzMinQ then divModSchool xTop y
               else barrett2DivModBlockFuel f xTop y ctx fmu fy (hiNat mu (m + 1)) m s E certOk).q.toNat
              (if xTop.limbs.size < y.limbs.size + bzMinQ then divModSchool xTop y
               else barrett2DivModBlockFuel f xTop y ctx fmu fy (hiNat mu (m + 1)) m s E certOk).r.toNat := by
            by_cases hsh' : xTop.limbs.size < y.limbs.size + bzMinQ
            · rw [ite_eq_left hsh']; exact divModSchool_ok xTop y
            · rw [ite_eq_right hsh']
              exact barrett2DivModBlockFuel_ok k m s h E y mu certOk hk1 hk28 hyLe hmuLo hsh hm hE hy1_ge hcert f xTop
          generalize
              (if xTop.limbs.size < y.limbs.size + bzMinQ then divModSchool xTop y
               else barrett2DivModBlockFuel f xTop y ctx fmu fy (hiNat mu (m + 1)) m s E certOk) = qrTop at htopOk ⊢
          rcases htopOk with ⟨hz, _⟩ | ⟨_, hqrTop, _⟩
          · omega
          let u := shiftAddNat qrTop.r xBot (2 * m)
          have hlow := toNat_barrett2DivBlockBody k m s h E u y mu certOk hk1 hk28 hyLe hmuLo hsh hm hE hy1_ge hcert
          rw [toNat_shiftAddNat_eq, hlow]
          have hx_decomp : x.toNat = qrTop.q.toNat * (2 ^ 64) ^ (2 * m) * y.toNat + u.toNat := by
            have hu_eq : u.toNat = qrTop.r.toNat * (2 ^ 64) ^ (2 * m) + xBot.toNat := toNat_shiftAddNat_eq _ _ _
            have hx_eq : x.toNat = xTop.toNat * (2 ^ 64) ^ (2 * m) + xBot.toNat := (toNat_loNat_add_hiNat x (2 * m)).symm
            have hstep : qrTop.q.toNat * (2 ^ 64) ^ (2 * m) * y.toNat +
                qrTop.r.toNat * (2 ^ 64) ^ (2 * m) = xTop.toNat * (2 ^ 64) ^ (2 * m) := by
              rw [Nat.mul_right_comm _ ((2 ^ 64) ^ (2 * m)) y.toNat, ← Nat.add_mul, hqrTop]
            omega
          rw [hx_decomp, Nat.add_comm (qrTop.q.toNat * (2 ^ 64) ^ (2 * m) * y.toNat) u.toNat,
            Nat.add_mul_div_right _ _ hypos, Nat.add_comm]

/-- Pure arithmetic wrapper turning the high-slice `pHi` certificate check into
`B^E - 8 * y1 < mu * y1 < B^E` without unfolding NTT terms in `omega`. -/
private theorem cert_bounds_of_hi (y1 mu pHi : Natural) (m E : Nat) (hmE : m ≤ E)
    (hlo : pHi.toNat * (2 ^ 64) ^ m ≤ y1.toNat * mu.toNat)
    (hhi : y1.toNat * mu.toNat < pHi.toNat * (2 ^ 64) ^ m + (2 ^ 64) ^ (m + 2))
    (hsz : pHi.limbs.size ≤ E - m)
    (hdiffSz : 2 < (Natural.sub (shiftLeft (ofNat 1) (64 * (E - m))) pHi).limbs.size)
    (hblt : Natural.blt (Natural.sub (shiftLeft (ofNat 1) (64 * (E - m))) pHi)
      (shiftLeft (hiNat y1 m) 3) = true) :
    mu.toNat * y1.toNat < (2 ^ 64) ^ E ∧
    (2 ^ 64) ^ E < mu.toNat * y1.toNat + 8 * y1.toNat := by
  let eHi := E - m
  let diffHi := Natural.sub (shiftLeft (ofNat 1) (64 * eHi)) pHi
  have hpHiLt : pHi.toNat < (2 ^ 64) ^ eHi :=
    Nat.lt_of_lt_of_le (toNat_lt pHi) (Nat.pow_le_pow_right (by decide) hsz)
  have hdiffEq : diffHi.toNat = (2 ^ 64) ^ eHi - pHi.toNat := by
    dsimp only [diffHi]
    rw [toNat_sub, toNat_shiftLeft, toNat_ofNat, Nat.one_mul, Nat.pow_mul]
  have hdiffGe : (2 ^ 64) ^ 2 ≤ diffHi.toNat := by
    change 2 < diffHi.limbs.size at hdiffSz
    have hcan := le_natOfLimbs_of_canonical diffHi.limbs diffHi.canonical (by omega)
    have hpow2 : (2 ^ 64) ^ 2 ≤ (2 ^ 64) ^ (diffHi.limbs.size - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    unfold Natural.toNat; omega
  have hdiffLt : diffHi.toNat < 8 * (hiNat y1 m).toNat := by
    rw [blt_eq, decide_eq_true_eq, toNat_shiftLeft, show (2 : Nat) ^ 3 = 8 by decide,
      Nat.mul_comm _ 8] at hblt
    exact hblt
  have hEeq : eHi + m = E := by dsimp only [eHi]; omega
  have hBE : (2 ^ 64) ^ eHi * (2 ^ 64) ^ m = (2 ^ 64) ^ E := by rw [← Nat.pow_add, hEeq]
  have hB2m : (2 ^ 64) ^ 2 * (2 ^ 64) ^ m = (2 ^ 64) ^ (m + 2) := by
    rw [← Nat.pow_add, Nat.add_comm]
  have hy1m : (hiNat y1 m).toNat * (2 ^ 64) ^ m ≤ y1.toNat := by
    have hsp := toNat_loNat_add_hiNat y1 m; omega
  have hPm : 0 < (2 ^ 64) ^ m := Nat.pow_pos (by decide)
  have hupper : mu.toNat * y1.toNat < (2 ^ 64) ^ E := by
    have h1 : pHi.toNat + (2 ^ 64) ^ 2 ≤ (2 ^ 64) ^ eHi := by omega
    have h2 := Nat.mul_le_mul_right ((2 ^ 64) ^ m) h1
    rw [Nat.add_mul, hB2m, hBE] at h2
    have hhi' : mu.toNat * y1.toNat < pHi.toNat * (2 ^ 64) ^ m + (2 ^ 64) ^ (m + 2) := by
      rw [Nat.mul_comm]; exact hhi
    omega
  have hlower : (2 ^ 64) ^ E < mu.toNat * y1.toNat + 8 * y1.toNat := by
    have h1 : (2 ^ 64) ^ eHi < pHi.toNat + 8 * (hiNat y1 m).toNat := by omega
    have h2 := Nat.mul_lt_mul_of_pos_right h1 hPm
    rw [hBE, Nat.add_mul, Nat.mul_assoc] at h2
    have h3 : 8 * ((hiNat y1 m).toNat * (2 ^ 64) ^ m) ≤ 8 * y1.toNat :=
      Nat.mul_le_mul_left 8 hy1m
    have hlo' : pHi.toNat * (2 ^ 64) ^ m ≤ mu.toNat * y1.toNat := by
      rw [Nat.mul_comm mu.toNat y1.toNat]; exact hlo
    omega
  exact ⟨hupper, hlower⟩

/-- Shared certificate-check soundness for `barrett2DivModNorm` and `barrett2DivNorm`:
proves `2 * y1 ≥ B^h`, `(loNat mu (m + 1)).size ≤ 2^kN`, and `certOk = true → B^E - 8 * y1 < mu * y1 < B^E`. -/
private theorem barrett2_cert_setup (y mu : Natural)
    (hlt : ¬ y.limbs.size < 8) (hnorm : ¬ (y.limbs[y.limbs.size - 1]'(by omega) >>> 63) ≠ 1)
    (hk1 : 1 ≤ NttFast.nextLog2 y.limbs.size) (hk28 : NttFast.nextLog2 y.limbs.size ≤ 28)
    (hnLe : y.limbs.size ≤ NttFast.pow2Nat (NttFast.nextLog2 y.limbs.size)) :
    let kN := NttFast.nextLog2 y.limbs.size
    let bigN := NttFast.pow2Nat kN
    let s := y.limbs.size / 2
    let h := y.limbs.size - s
    let m := s - 3
    let E := h + m + 1
    let y1 := hiNat y s
    let ctx := NttFast.makeNttCtx kN
    let fmu := NttFast.nttFwdWithCtx ctx (loNat mu (m + 1)).limbs
    let fy1 := NttFast.nttFwdWithCtx ctx y1.limbs
    let certOk : Bool :=
      if m ≤ (loNat mu (m + 1)).limbs.size + y1.limbs.size &&
          (loNat mu (m + 1)).limbs.size + y1.limbs.size ≤ bigN then
        let pLoHi := ofLimbs (NttFast.nttMulFwdHiConsumeWithCtx ctx fy1 fmu m)
        let pHi := shiftAddNat (scaleSmall (hiNat mu (m + 1)) y1) pLoHi 1
        let eHi := E - m
        let diffHi := Natural.sub (shiftLeft (ofNat 1) (64 * eHi)) pHi
        pHi.limbs.size ≤ eHi && 2 < diffHi.limbs.size &&
          Natural.blt diffHi (shiftLeft (hiNat y1 m) 3)
      else false
    (2 ^ 64) ^ h ≤ 2 * y1.toNat ∧
    (loNat mu (m + 1)).limbs.size ≤ 2 ^ kN ∧
    (certOk = true →
      mu.toNat * y1.toNat < (2 ^ 64) ^ E ∧
      (2 ^ 64) ^ E < mu.toNat * y1.toNat + 8 * y1.toNat) := by
  dsimp only
  let kN := NttFast.nextLog2 y.limbs.size
  let bigN := NttFast.pow2Nat kN
  let s := y.limbs.size / 2
  let h := y.limbs.size - s
  let m := s - 3
  let E := h + m + 1
  have hpow : bigN = 2 ^ kN := NttFast.pow2Nat_eq kN
  have htop1 : (y.limbs[y.limbs.size - 1]'(by omega) >>> 63) = 1 :=
    Classical.byContradiction hnorm
  have htopGe : 2 ^ 63 ≤ (y.limbs[y.limbs.size - 1]'(by omega)).toNat := by
    have hshr : (y.limbs[y.limbs.size - 1]'(by omega) >>> 63).toNat =
        (y.limbs[y.limbs.size - 1]'(by omega)).toNat / 2 ^ 63 := by
      rw [IxMP.Word.toNat_shr _ _ (by decide)]; rfl
    rw [htop1, show (1 : UInt64).toNat = 1 by decide] at hshr
    have hlt64 := UInt64.toNat_lt (y.limbs[y.limbs.size - 1]'(by omega))
    omega
  have hy1_ge : (2 ^ 64) ^ h ≤ 2 * (hiNat y s).toNat := by
    have hsp := natOfWindow_succ_high y.limbs 0 (y.limbs.size - 1)
    rw [Nat.zero_add, Nat.sub_add_cancel (by omega : 1 ≤ y.limbs.size),
      limbAt_of_lt (by omega : y.limbs.size - 1 < y.limbs.size)] at hsp
    have hyGe : (2 ^ 64) ^ (y.limbs.size - 1) * 2 ^ 63 ≤ y.toNat := by
      have hA := Nat.mul_le_mul_left ((2 ^ 64) ^ (y.limbs.size - 1)) htopGe
      unfold Natural.toNat; rw [natOfLimbs_toList]; omega
    have hpowSp : (2 ^ 64) ^ (y.limbs.size - 1) * 2 ^ 63 =
        ((2 ^ 64) ^ (h - 1) * 2 ^ 63) * (2 ^ 64) ^ s := by
      have : (2 ^ 64) ^ (y.limbs.size - 1) = (2 ^ 64) ^ (h - 1) * (2 ^ 64) ^ s := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [this]; ac_rfl
    have hy1Div : (2 ^ 64) ^ (h - 1) * 2 ^ 63 ≤ (hiNat y s).toNat := by
      rw [toNat_hiNat_eq]
      have hpos : 0 < (2 ^ 64) ^ s := Nat.pow_pos (by decide)
      rw [hpowSp] at hyGe
      exact (Nat.le_div_iff_mul_le hpos).mpr hyGe
    have h2h : (2 ^ 64) ^ h = 2 * ((2 ^ 64) ^ (h - 1) * 2 ^ 63) := by
      have : (2 ^ 64) ^ h = (2 ^ 64) ^ (h - 1) * 2 ^ 64 := by
        rw [← Nat.pow_succ]; congr 1; omega
      rw [this, show (2 : Nat) ^ 64 = 2 * 2 ^ 63 by decide]; ac_rfl
    omega
  have hnLePow : y.limbs.size ≤ 2 ^ kN := by rw [← hpow]; exact hnLe
  have hmuLo : (loNat mu (m + 1)).limbs.size ≤ 2 ^ kN := by
    have h1 : (loNat mu (m + 1)).limbs.size ≤ m + 1 := by
      by_cases hgt' : m + 1 < (loNat mu (m + 1)).limbs.size
      · have hge := le_natOfLimbs_of_canonical (loNat mu (m + 1)).limbs (loNat mu (m + 1)).canonical (by omega)
        have hlt' := toNat_loNat_lt mu (m + 1)
        have hp := Nat.pow_le_pow_right (show 0 < 2 ^ 64 by decide) (show m + 1 ≤ (loNat mu (m + 1)).limbs.size - 1 by omega)
        unfold Natural.toNat at hlt'; omega
      · omega
    have hms : m + 1 ≤ y.limbs.size := by dsimp only [m, s]; omega
    omega
  refine ⟨hy1_ge, hmuLo, ?_⟩
  intro hcert
  by_cases hfit : (decide (m ≤ (loNat mu (m + 1)).limbs.size + (hiNat y s).limbs.size) &&
      decide ((loNat mu (m + 1)).limbs.size + (hiNat y s).limbs.size ≤ bigN)) = true
  · rw [ite_eq_left hfit] at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit hcert
    have hmLe : m ≤ (hiNat y s).limbs.size + (loNat mu (m + 1)).limbs.size := by omega
    have hfit' : (hiNat y s).limbs.size + (loNat mu (m + 1)).limbs.size ≤ 2 ^ kN := by
      have h2 := hfit.2
      rw [hpow] at h2
      omega
    have ⟨_, hlo, hhi⟩ :=
      NttFast.nttMulFwdHiConsumeWithCtx_spec kN (hiNat y s).limbs (loNat mu (m + 1)).limbs m hk1 hk28 hfit' hmLe
    have hpSand := shiftAddNat_scaleSmall_hi_sandwich (hiNat y s) mu
      (ofLimbs (NttFast.nttMulFwdHiConsumeWithCtx (NttFast.makeNttCtx kN)
        (NttFast.nttFwdWithCtx (NttFast.makeNttCtx kN) (hiNat y s).limbs)
        (NttFast.nttFwdWithCtx (NttFast.makeNttCtx kN) (loNat mu (m + 1)).limbs) m)) m
      (by rw [toNat_ofLimbs]; exact hlo) (by rw [toNat_ofLimbs]; exact hhi)
    dsimp only at hpSand
    exact cert_bounds_of_hi (hiNat y s) mu _ m E (by dsimp only [E]; omega)
      hpSand.1 hpSand.2 hcert.1.1 hcert.1.2 hcert.2
  · rw [ite_eq_right hfit] at hcert; cases hcert

/-- **`barrett2DivModNorm` satisfies `DivModOk`** unconditionally. -/
theorem barrett2DivModNorm_ok (x y : Natural) :
    DivModOk x.toNat y.toNat (barrett2DivModNorm x y).q.toNat (barrett2DivModNorm x y).r.toNat := by
  unfold barrett2DivModNorm
  by_cases hlt : y.limbs.size < 8
  · rw [dite_eq_left hlt]; exact divModBZ_ok _ x y
  · rw [dite_eq_right hlt]
    by_cases hgt : 268435456 < y.limbs.size
    · rw [dite_eq_left hgt]; exact divModBZ_ok _ x y
    · rw [dite_eq_right hgt]
      by_cases hnorm : (y.limbs[y.limbs.size - 1]'(by omega) >>> 63) ≠ 1
      · rw [dite_eq_left hnorm]; exact divModBZ_ok _ x y
      · rw [dite_eq_right hnorm]
        dsimp only
        let kN := NttFast.nextLog2 y.limbs.size
        let bigN := NttFast.pow2Nat kN
        let s := y.limbs.size / 2
        let h := y.limbs.size - s
        let m := s - 3
        let E := h + m + 1
        by_cases hok : (decide (1 ≤ kN) && decide (kN ≤ 28) &&
            decide ((hiNat y s).limbs.size ≤ bigN) && decide (y.limbs.size ≤ bigN)) = true
        · rw [ite_eq_left hok]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          have hpow : bigN = 2 ^ kN := NttFast.pow2Nat_eq kN
          have hk1 : 1 ≤ kN := hok.1.1.1
          have hk28 : kN ≤ 28 := hok.1.1.2
          have hnLe : y.limbs.size ≤ bigN := hok.2
          have hnLePow : y.limbs.size ≤ 2 ^ kN := by rw [← hpow]; exact hnLe
          let dRec := h - m - 2
          let y1Rec := hiNat (hiNat y s) dRec
          let muRaw := invertApprFast y1Rec.limbs.size y1Rec.limbs
          let mu := Natural.sub (hiNat muRaw 1) (ofNat 4)
          obtain ⟨hy1_ge, hmuLo, hcert⟩ := barrett2_cert_setup y mu hlt hnorm hk1 hk28 hnLe
          exact barrett2DivModBlockFuel_ok kN m s h E y mu _ hk1 hk28 hnLePow hmuLo
            (by omega) (by omega) rfl hy1_ge hcert (x.limbs.size + 1) x
        · rw [ite_eq_right hok]; exact divModBZ_ok _ x y

/-- **`barrett2DivNorm` computes `x.toNat / y.toNat`** unconditionally. -/
theorem toNat_barrett2DivNorm (x y : Natural) : (barrett2DivNorm x y).toNat = x.toNat / y.toNat := by
  unfold barrett2DivNorm
  by_cases hlt : y.limbs.size < 8
  · rw [dite_eq_left hlt]; exact (divModOk_iff.mp (divModBZ_ok _ x y)).1
  · rw [dite_eq_right hlt]
    by_cases hgt : 268435456 < y.limbs.size
    · rw [dite_eq_left hgt]; exact (divModOk_iff.mp (divModBZ_ok _ x y)).1
    · rw [dite_eq_right hgt]
      by_cases hnorm : (y.limbs[y.limbs.size - 1]'(by omega) >>> 63) ≠ 1
      · rw [dite_eq_left hnorm]; exact (divModOk_iff.mp (divModBZ_ok _ x y)).1
      · rw [dite_eq_right hnorm]
        dsimp only
        let kN := NttFast.nextLog2 y.limbs.size
        let bigN := NttFast.pow2Nat kN
        let s := y.limbs.size / 2
        let h := y.limbs.size - s
        let m := s - 3
        let E := h + m + 1
        by_cases hok : (decide (1 ≤ kN) && decide (kN ≤ 28) &&
            decide ((hiNat y s).limbs.size ≤ bigN) && decide (y.limbs.size ≤ bigN)) = true
        · rw [ite_eq_left hok]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          have hpow : bigN = 2 ^ kN := NttFast.pow2Nat_eq kN
          have hk1 : 1 ≤ kN := hok.1.1.1
          have hk28 : kN ≤ 28 := hok.1.1.2
          have hnLe : y.limbs.size ≤ bigN := hok.2
          have hnLePow : y.limbs.size ≤ 2 ^ kN := by rw [← hpow]; exact hnLe
          let dRec := h - m - 2
          let y1Rec := hiNat (hiNat y s) dRec
          let muRaw := invertApprFast y1Rec.limbs.size y1Rec.limbs
          let mu := Natural.sub (hiNat muRaw 1) (ofNat 4)
          obtain ⟨hy1_ge, hmuLo, hcert⟩ := barrett2_cert_setup y mu hlt hnorm hk1 hk28 hnLe
          exact toNat_barrett2DivBlockFuel kN m s h E y mu _ hk1 hk28 hnLePow hmuLo
            (by omega) (by omega) rfl hy1_ge hcert (x.limbs.size + 1) x
        · rw [ite_eq_right hok]; exact (divModOk_iff.mp (divModBZ_ok _ x y)).1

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
        exact barrett2DivModNorm_ok x y
      · rw [ite_eq_right hs0]
        dsimp only
        let xn := ofLimbs (Mpn.lshiftPush x.limbs s)
        let yn := ofLimbs (Mpn.lshiftPush y.limbs s)
        let res := barrett2DivModNorm xn yn
        have hxn : xn.toNat = x.toNat * 2 ^ s.toNat := by
          obtain ⟨hsz, hv⟩ := Mpn.lshiftPush_spec x.limbs s hs64
          rw [toNat_ofLimbs, natOfLimbs_toList, hsz, hv, Natural.toNat, natOfLimbs_toList]
        have hyn : yn.toNat = y.toNat * 2 ^ s.toNat := by
          obtain ⟨hsz, hv⟩ := Mpn.lshiftPush_spec y.limbs s hs64
          rw [toNat_ofLimbs, natOfLimbs_toList, hsz, hv, Natural.toNat, natOfLimbs_toList]
        have hok := barrett2DivModNorm_ok xn yn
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
                exact toNat_barrett2DivNorm x y
              · rw [ite_eq_right hs0]
                let xn := ofLimbs (Mpn.lshiftPush x.limbs s)
                let yn := ofLimbs (Mpn.lshiftPush y.limbs s)
                have hxn : xn.toNat = x.toNat * 2 ^ s.toNat := by
                  obtain ⟨hsz, hv⟩ := Mpn.lshiftPush_spec x.limbs s hs64
                  rw [toNat_ofLimbs, natOfLimbs_toList, hsz, hv, Natural.toNat, natOfLimbs_toList]
                have hyn : yn.toNat = y.toNat * 2 ^ s.toNat := by
                  obtain ⟨hsz, hv⟩ := Mpn.lshiftPush_spec y.limbs s hs64
                  rw [toNat_ofLimbs, natOfLimbs_toList, hsz, hv, Natural.toNat, natOfLimbs_toList]
                have hq := toNat_barrett2DivNorm xn yn
                rw [hxn, hyn, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)] at hq
                exact hq

end IxMP.Mpn

/-- info: 'IxMP.Mpn.barrett2DivModNorm_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Mpn.barrett2DivModNorm_ok

/-- info: 'IxMP.Mpn.toNat_barrett2DivNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Mpn.toNat_barrett2DivNorm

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
