import IxMP.Mpn.Shift
import IxMP.Mpn.Proof.Window
import IxMP.Mpn.Proof.Limb
import IxMP.Mpn.Proof.Push

/-!
# Shifts are multiplication and division by `2^s` (`IxMP.Mpn.Proof.Shift`)

* `lshiftPush_spec`: for `s < 64`, `a.size + 1` limbs with the value `a * 2^s`;
* `rshiftPush_spec`: for `s < 64`, `a.size` limbs with the value `a / 2^s`.

With `P = 2^s` and `Q = 2^(64 - s)` (`P Q = 2^64`): `x P = P (x mod Q) + 2^64 (x / Q)`, and the two
parts of an output limb occupy disjoint bits, so their sum does not wrap.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

theorem mod_mul_mod' (a b n : Nat) : a % n * b % n = a * b % n := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem toNat_63_sub (s : UInt64) (hs : s.toNat < 64) : (63 - s).toNat = 63 - s.toNat := by
  rw [u64_toNat_sub]
  show (2 ^ 64 - s.toNat + 63) % 2 ^ 64 = 63 - s.toNat
  omega

theorem pow_split (S : Nat) (hS : S < 64) : 2 ^ S * 2 ^ (64 - S) = 2 ^ 64 := by
  rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hS)]

/-- The bits of `x` shifted out by `x <<< s`: `x / 2^(64 - s)`. -/
theorem toNat_shlOut (x s : UInt64) (hs : s.toNat < 64) :
    ((x >>> 1) >>> (63 - s)).toNat = x.toNat / 2 ^ (64 - s.toNat) := by
  rw [IxMP.Word.toNat_shr _ _ (by rw [toNat_63_sub s hs]; omega), toNat_63_sub s hs,
    IxMP.Word.toNat_shr x 1 (by decide), Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 2
  show 1 + (63 - s.toNat) = 64 - s.toNat
  omega

/-- The bits of `y` shifted in by `x >>> s`: `y * 2^(64 - s)` modulo `2^64`. -/
theorem toNat_shrIn (y s : UInt64) (hs : s.toNat < 64) :
    ((y <<< 1) <<< (63 - s)).toNat = y.toNat * 2 ^ (64 - s.toNat) % 2 ^ 64 := by
  rw [IxMP.Word.toNat_shl _ _ (by rw [toNat_63_sub s hs]; omega), toNat_63_sub s hs,
    IxMP.Word.toNat_shl y 1 (by decide), mod_mul_mod', Nat.mul_assoc, ← Nat.pow_add]
  congr 3
  show 1 + (63 - s.toNat) = 64 - s.toNat
  omega

/-- One limb of a left shift. -/
theorem lshift_limb (X C S : Nat) (hX : X < 2 ^ 64) (hS : S < 64) (hC : C < 2 ^ S) :
    (X * 2 ^ S % 2 ^ 64 + C) % 2 ^ 64 + 2 ^ 64 * (X / 2 ^ (64 - S)) = X * 2 ^ S + C ∧
    X / 2 ^ (64 - S) < 2 ^ S := by
  have hPQ := pow_split S hS
  have hQ : 0 < 2 ^ (64 - S) := Nat.pow_pos (by decide)
  have hP : 0 < 2 ^ S := Nat.pow_pos (by decide)
  rw [← hPQ] at hX ⊢
  generalize 2 ^ S = P at hPQ hP hC hX ⊢
  generalize 2 ^ (64 - S) = Q at hPQ hQ hX ⊢
  have hm : X * P % (P * Q) = P * (X % Q) := by rw [Nat.mul_comm X P, Nat.mul_mod_mul_left]
  have hd : X * P / (P * Q) = X / Q := by rw [Nat.mul_comm X P, Nat.mul_div_mul_left _ _ hP]
  have hdm := Nat.div_add_mod (X * P) (P * Q)
  rw [hm, hd] at hdm
  have hxq := Nat.mod_lt X hQ
  have hle : P * (X % Q) ≤ P * (Q - 1) := Nat.mul_le_mul_left P (by omega)
  have hs1 : P * (Q - 1) = P * Q - P := Nat.mul_sub_one P Q
  have hPle : P ≤ P * Q := Nat.le_mul_of_pos_right P hQ
  rw [hm, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, ?_⟩
  exact (Nat.div_lt_iff_lt_mul hQ).mpr hX

/-- One limb of a right shift: `x` with the window `A'` above it. -/
theorem rshift_limb (X A S : Nat) (hX : X < 2 ^ 64) (hS : S < 64) :
    (X / 2 ^ S + A % 2 ^ 64 * 2 ^ (64 - S) % 2 ^ 64) % 2 ^ 64 + 2 ^ 64 * (A / 2 ^ S) =
      (X + 2 ^ 64 * A) / 2 ^ S := by
  have hPQ := pow_split S hS
  have hQ : 0 < 2 ^ (64 - S) := Nat.pow_pos (by decide)
  have hP : 0 < 2 ^ S := Nat.pow_pos (by decide)
  rw [← hPQ] at hX ⊢
  generalize 2 ^ S = P at hPQ hP hX ⊢
  generalize 2 ^ (64 - S) = Q at hPQ hQ hX ⊢
  have hmm : A % (P * Q) % P = A % P := Nat.mod_mod_of_dvd A (Nat.dvd_mul_right P Q)
  have hm : A % (P * Q) * Q % (P * Q) = A % P * Q := by
    rw [Nat.mul_mod_mul_right, hmm]
  have hxp : X / P < Q := (Nat.div_lt_iff_lt_mul hP).mpr (by rw [Nat.mul_comm]; exact hX)
  have hap := Nat.mod_lt A hP
  have hle : A % P * Q ≤ (P - 1) * Q := Nat.mul_le_mul_right Q (by omega)
  have hs1 : (P - 1) * Q = P * Q - Q := by rw [Nat.sub_mul, Nat.one_mul]
  have hQle : Q ≤ P * Q := Nat.le_mul_of_pos_left Q hP
  have hdiv : (X + P * Q * A) / P = X / P + Q * A := by
    rw [Nat.mul_assoc, Nat.add_mul_div_left X (Q * A) hP]
  have hda := Nat.div_add_mod A P
  have hQA : Q * A = P * Q * (A / P) + A % P * Q := by
    have h2 : Q * (P * (A / P) + A % P) = Q * A := by rw [hda]
    rw [Nat.mul_add, Nat.mul_left_comm Q P, Nat.mul_comm Q (A % P)] at h2
    rw [← h2, Nat.mul_assoc]
  rw [hm, Nat.mod_eq_of_lt (by omega), hdiv, hQA]
  omega

/-! ## Left shift -/

theorem lshiftLoop_step (dst a : Array UInt64) (s : UInt64) (i : Nat) (c : UInt64)
    (hin : i < a.size) :
    lshiftLoop dst a s i c =
      lshiftLoop (dst.push (((a[i]'hin) <<< s) + c)) a s (i + 1) (((a[i]'hin) >>> 1) >>> (63 - s)) := by
  conv => lhs; rw [lshiftLoop]
  exact dite_eq_left hin

/-- What the loop of `lshiftLoop` from limb `i` establishes about its result `res`. -/
def LshiftPost (dst res a : Array UInt64) (s : UInt64) (i : Nat) (c : UInt64) : Prop :=
  res.size = a.size + 1 ∧ (∀ j, j < i → limbAt res j = limbAt dst j) ∧
  natOfWindow res i (a.size + 1 - i) = natOfWindow a i (a.size - i) * 2 ^ s.toNat + c.toNat

theorem lshiftLoop_post (a : Array UInt64) (s : UInt64) (hs : s.toNat < 64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64), a.size - i = k → i ≤ a.size →
      dst.size = i → c.toNat < 2 ^ s.toNat → LshiftPost dst (lshiftLoop dst a s i c) a s i c := by
  intro k
  induction k with
  | zero =>
    intro dst i c hk hi hd hc
    rw [lshiftLoop, dite_eq_right (show ¬ i < a.size by omega)]
    refine ⟨by rw [Array.size_push]; omega, ?_, ?_⟩
    · intro j hj
      rw [limbAt_push, ite_eq_right (show ¬ j = dst.size by omega)]
    · rw [show a.size + 1 - i = 0 + 1 by omega, natOfWindow_succ, natOfWindow_zero, hk,
        natOfWindow_zero, limbAt_push, ite_eq_left (show i = dst.size by omega)]
      omega
  | succ k ih =>
    intro dst i c hk hi hd hc
    have hin : i < a.size := by omega
    have hxl := u64_toNat_lt (a[i]'hin)
    obtain ⟨hl1, hl2⟩ := lshift_limb (a[i]'hin).toNat c.toNat s.toNat hxl hs hc
    have hout := toNat_shlOut (a[i]'hin) s hs
    have ih' := ih (dst.push (((a[i]'hin) <<< s) + c)) (i + 1) (((a[i]'hin) >>> 1) >>> (63 - s))
      (by omega) hin (by rw [Array.size_push, hd]) (by rw [hout]; exact hl2)
    rw [lshiftLoop_step dst a s i c hin]
    generalize lshiftLoop (dst.push (((a[i]'hin) <<< s) + c)) a s (i + 1)
      (((a[i]'hin) >>> 1) >>> (63 - s)) = res at ih' ⊢
    obtain ⟨hsz, hf, hv⟩ := ih'
    refine ⟨hsz, ?_, ?_⟩
    · intro j hj
      rw [hf j (by omega), limbAt_push, ite_eq_right (show ¬ j = dst.size by omega)]
    · have hri : limbAt res i = ((a[i]'hin) <<< s) + c := by
        rw [hf i (by omega), limbAt_push, ite_eq_left (show i = dst.size by omega)]
      rw [show a.size + 1 - i = (a.size + 1 - (i + 1)) + 1 by omega, natOfWindow_succ, hri, hv,
        show a.size - i = (a.size - (i + 1)) + 1 by omega, natOfWindow_succ a, limbAt_of_lt hin,
        hout, UInt64.toNat_add, IxMP.Word.toNat_shl _ _ hs]
      generalize natOfWindow a (i + 1) (a.size - (i + 1)) = W
      generalize (a[i]'hin).toNat = X at hl1 ⊢
      have e1 : (X + 2 ^ 64 * W) * 2 ^ s.toNat = X * 2 ^ s.toNat + 2 ^ 64 * (W * 2 ^ s.toNat) := by
        rw [Nat.add_mul, Nat.mul_assoc]
      rw [e1]
      omega

theorem lshiftFast_eq_loop (a : Array UInt64) (s : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64) (ha : a.size ≤ a.size),
      a.size - i = k → i ≤ a.size →
      lshiftFast dst a a.size s ha i c = lshiftLoop dst a s i c
  | 0, dst, i, c, ha, hk, hi => by
    have hni : ¬ i < a.size := by omega
    rw [lshiftFast, dite_eq_right hni, lshiftLoop, dite_eq_right hni]
  | k + 1, dst, i, c, ha, hk, hi => by
    have hin : i < a.size := by omega
    rw [lshiftFast, dite_eq_left hin, lshiftLoop, dite_eq_left hin]
    exact lshiftFast_eq_loop a s k _ (i + 1) _ ha (by omega) hin

private theorem shl_zero_eq (x : UInt64) : x <<< 0 = x := by
  apply UInt64.toNat_inj.mp
  rw [IxMP.Word.toNat_shl x 0 (by decide), UInt64.toNat_zero, Nat.pow_zero, Nat.mul_one,
    Nat.mod_eq_of_lt (u64_toNat_lt x)]

private theorem shlOut_zero_eq (x : UInt64) : (x >>> 1) >>> (63 - (0 : UInt64)) = 0 := by
  apply UInt64.toNat_inj.mp
  rw [toNat_shlOut x 0 (by decide), UInt64.toNat_zero, Nat.sub_zero,
    Nat.div_eq_of_lt (u64_toNat_lt x)]

private theorem lshiftLoop_zero (a : Array UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat), a.size - i = k → i ≤ a.size →
      (lshiftLoop dst a 0 i 0).toList = dst.toList ++ a.toList.drop i ++ [0] := by
  intro k
  induction k with
  | zero =>
    intro dst i hk hi
    rw [lshiftLoop, dite_eq_right (show ¬ i < a.size by omega), Array.toList_push,
      List.drop_of_length_le (by rw [Array.length_toList]; omega), List.append_nil]
  | succ k ih =>
    intro dst i hk hi
    have hin : i < a.size := by omega
    rw [lshiftLoop_step dst a 0 i 0 hin, shl_zero_eq, UInt64.add_zero, shlOut_zero_eq,
      ih (dst.push (a[i]'hin)) (i + 1) (by omega) hin, Array.toList_push]
    simp only [List.append_assoc]
    congr 1
    conv => rhs; rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hin)]
    rw [Array.getElem_toList]
    rfl

theorem lshiftPush_eq_loop (a : Array UInt64) (s : UInt64) :
    lshiftPush a s = lshiftLoop (Array.emptyWithCapacity (a.size + 1)) a s 0 0 := by
  unfold lshiftPush
  by_cases hs0 : s = 0
  · rw [ite_eq_left hs0, hs0]
    apply Array.ext'
    rw [lshiftLoop_zero a a.size (Array.emptyWithCapacity (a.size + 1)) 0 (Nat.sub_zero _) (Nat.zero_le _),
      Array.toList_push, List.drop_zero]
    rfl
  · rw [ite_eq_right hs0]
    exact lshiftFast_eq_loop a s a.size (Array.emptyWithCapacity (a.size + 1)) 0 0 (Nat.le_refl _)
      (Nat.sub_zero _) (Nat.zero_le _)

/-- **`lshiftPush` multiplies by `2^s`**: for `s < 64`, `a.size + 1` limbs with the value `a * 2^s`. -/
theorem lshiftPush_spec (a : Array UInt64) (s : UInt64) (hs : s.toNat < 64) :
    (lshiftPush a s).size = a.size + 1 ∧
    natOfWindow (lshiftPush a s) 0 (a.size + 1) = natOfWindow a 0 a.size * 2 ^ s.toNat := by
  rw [lshiftPush_eq_loop]
  obtain ⟨hsz, -, hv⟩ := lshiftLoop_post a s hs a.size (Array.emptyWithCapacity (a.size + 1)) 0 0
    (Nat.sub_zero _) (Nat.zero_le _) (size_emptyWithCapacity _)
    (by rw [UInt64.toNat_zero]; exact Nat.pow_pos (by decide))
  rw [Nat.sub_zero, Nat.sub_zero, UInt64.toNat_zero, Nat.add_zero] at hv
  exact ⟨hsz, hv⟩

/-! ## Right shift -/

theorem rshiftLoop_unfold (dst a : Array UInt64) (s : UInt64) (i : Nat) (x : UInt64) :
    rshiftLoop dst a s i x =
      if hi : i + 1 < a.size then
        rshiftLoop (dst.push ((x >>> s) + (((a[i + 1]'hi) <<< 1) <<< (63 - s)))) a s (i + 1)
          (a[i + 1]'hi)
      else dst.push (x >>> s) := by
  unfold rshiftLoop
  rw [rshiftLoopN]
  by_cases hi : i + 1 < a.size
  · rw [dite_eq_left hi, dite_eq_left (show i < a.size - 1 by omega)]
  · rw [dite_eq_right hi, dite_eq_right (show ¬ i < a.size - 1 by omega)]

theorem rshiftLoop_step (dst a : Array UInt64) (s : UInt64) (i : Nat) (x : UInt64)
    (hin : i + 1 < a.size) :
    rshiftLoop dst a s i x =
      rshiftLoop (dst.push ((x >>> s) + (((a[i + 1]'hin) <<< 1) <<< (63 - s)))) a s (i + 1)
        (a[i + 1]'hin) := by
  rw [rshiftLoop_unfold, dite_eq_left hin]

/-- What the loop of `rshiftLoop` from limb `i` establishes about its result `res`. -/
def RshiftPost (dst res a : Array UInt64) (s : UInt64) (i : Nat) : Prop :=
  res.size = a.size ∧ (∀ j, j < i → limbAt res j = limbAt dst j) ∧
  natOfWindow res i (a.size - i) = natOfWindow a i (a.size - i) / 2 ^ s.toNat

theorem rshiftLoop_post (a : Array UInt64) (s : UInt64) (hs : s.toNat < 64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (x : UInt64), a.size - i = k + 1 →
      dst.size = i → limbAt a i = x → RshiftPost dst (rshiftLoop dst a s i x) a s i := by
  intro k
  induction k with
  | zero =>
    intro dst i x hk hd hx
    rw [rshiftLoop_unfold, dite_eq_right (show ¬ i + 1 < a.size by omega)]
    refine ⟨by rw [Array.size_push]; omega, ?_, ?_⟩
    · intro j hj
      rw [limbAt_push, ite_eq_right (show ¬ j = dst.size by omega)]
    · rw [hk, natOfWindow_succ, natOfWindow_zero, natOfWindow_succ a, natOfWindow_zero, hx,
        limbAt_push, ite_eq_left (show i = dst.size by omega), IxMP.Word.toNat_shr _ _ hs]
      simp only [Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    intro dst i x hk hd hx
    have hin : i + 1 < a.size := by omega
    have ih' := ih (dst.push ((x >>> s) + (((a[i + 1]'hin) <<< 1) <<< (63 - s)))) (i + 1)
      (a[i + 1]'hin) (by omega) (by rw [Array.size_push, hd]) (limbAt_of_lt hin)
    rw [rshiftLoop_step dst a s i x hin]
    generalize rshiftLoop (dst.push ((x >>> s) + (((a[i + 1]'hin) <<< 1) <<< (63 - s)))) a s (i + 1)
      (a[i + 1]'hin) = res at ih' ⊢
    obtain ⟨hsz, hf, hv⟩ := ih'
    refine ⟨hsz, ?_, ?_⟩
    · intro j hj
      rw [hf j (by omega), limbAt_push, ite_eq_right (show ¬ j = dst.size by omega)]
    · have hri : limbAt res i = (x >>> s) + (((a[i + 1]'hin) <<< 1) <<< (63 - s)) := by
        rw [hf i (by omega), limbAt_push, ite_eq_left (show i = dst.size by omega)]
      have hm : a.size - i = (a.size - (i + 1)) + 1 := by omega
      have hA1 : (a[i + 1]'hin).toNat = natOfWindow a (i + 1) (a.size - (i + 1)) % 2 ^ 64 := by
        rw [show a.size - (i + 1) = (a.size - (i + 1) - 1) + 1 by omega, natOfWindow_succ,
          limbAt_of_lt hin]
        have := u64_toNat_lt (a[i + 1]'hin)
        omega
      rw [hm, natOfWindow_succ res, natOfWindow_succ a, hri, hv, hx, UInt64.toNat_add,
        IxMP.Word.toNat_shr _ _ hs, toNat_shrIn _ _ hs, hA1]
      exact rshift_limb x.toNat _ s.toNat (u64_toNat_lt x) hs

theorem rshiftFast_eq_loop (a : Array UInt64) (s : UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (x : UInt64) (ha : a.size ≤ a.size),
      a.size - i = k + 1 →
      rshiftFast dst a a.size s ha i x = rshiftLoop dst a s i x
  | 0, dst, i, x, ha, hk => by
    have hni : ¬ i + 1 < a.size := by omega
    rw [rshiftLoop_unfold, dite_eq_right hni, rshiftFast, dite_eq_left (show 0 < a.size by omega),
      rshiftFastN, dite_eq_right (show ¬ i < a.size - 1 by omega)]
  | k + 1, dst, i, x, ha, hk => by
    have hin : i + 1 < a.size := by omega
    have hpos : 0 < a.size := by omega
    rw [rshiftLoop_unfold, dite_eq_left hin, rshiftFast, dite_eq_left hpos,
      rshiftFastN, dite_eq_left (show i < a.size - 1 by omega)]
    exact (by rw [rshiftFast, dite_eq_left hpos] at *; exact ·)
      (rshiftFast_eq_loop a s k _ (i + 1) _ ha (by omega))

private theorem shr_zero_eq (x : UInt64) : x >>> 0 = x := by
  apply UInt64.toNat_inj.mp
  rw [IxMP.Word.toNat_shr x 0 (by decide), UInt64.toNat_zero, Nat.pow_zero, Nat.div_one]

private theorem shrIn_zero_eq (y : UInt64) : (y <<< 1) <<< (63 - (0 : UInt64)) = 0 := by
  apply UInt64.toNat_inj.mp
  rw [toNat_shrIn y 0 (by decide), UInt64.toNat_zero, Nat.sub_zero, Nat.mul_mod_left]

private theorem rshiftLoop_zero (a : Array UInt64) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (hk : a.size - i = k + 1),
      (rshiftLoop dst a 0 i (a[i]'(by omega))).toList = dst.toList ++ a.toList.drop i := by
  intro k
  induction k with
  | zero =>
    intro dst i hk
    have hi : i < a.size := by omega
    rw [rshiftLoop_unfold, dite_eq_right (show ¬ i + 1 < a.size by omega), shr_zero_eq,
      Array.toList_push]
    congr 1
    conv => rhs; rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hi),
      List.drop_of_length_le (by rw [Array.length_toList]; omega)]
    rw [Array.getElem_toList]
  | succ k ih =>
    intro dst i hk
    have hi : i < a.size := by omega
    have hin : i + 1 < a.size := by omega
    rw [rshiftLoop_step dst a 0 i (a[i]'hi) hin, shr_zero_eq, shrIn_zero_eq, UInt64.add_zero,
      ih (dst.push (a[i]'hi)) (i + 1) (by omega), Array.toList_push, List.append_assoc]
    congr 1
    conv => rhs; rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact hi)]
    rw [Array.getElem_toList]
    rfl

theorem rshiftPush_eq_loop (a : Array UInt64) (s : UInt64) (h : 0 < a.size) :
    rshiftPush a s = rshiftLoop (Array.emptyWithCapacity a.size) a s 0 (a[0]'h) := by
  unfold rshiftPush
  by_cases hs0 : s = 0
  · rw [ite_eq_left hs0, hs0]
    apply Array.ext'
    rw [rshiftLoop_zero a (a.size - 1) (Array.emptyWithCapacity a.size) 0 (by omega), List.drop_zero]
    rfl
  · rw [ite_eq_right hs0, dite_eq_left h]
    exact rshiftFast_eq_loop a s (a.size - 1) (Array.emptyWithCapacity a.size) 0 (a[0]'h)
      (Nat.le_refl _) (by omega)

/-- **`rshiftPush` divides by `2^s`**: for `s < 64`, `a.size` limbs with the value `a / 2^s`. -/
theorem rshiftPush_spec (a : Array UInt64) (s : UInt64) (hs : s.toNat < 64) :
    (rshiftPush a s).size = a.size ∧
    natOfWindow (rshiftPush a s) 0 a.size = natOfWindow a 0 a.size / 2 ^ s.toNat := by
  by_cases h : 0 < a.size
  · rw [rshiftPush_eq_loop a s h]
    obtain ⟨hsz, -, hv⟩ := rshiftLoop_post a s hs (a.size - 1) (Array.emptyWithCapacity a.size) 0
      (a[0]'h) (by omega) (size_emptyWithCapacity _) (limbAt_of_lt h)
    rw [Nat.sub_zero] at hv
    exact ⟨hsz, hv⟩
  · unfold rshiftPush
    by_cases hs0 : s = 0
    · rw [ite_eq_left hs0]
      have h0 : a.size = 0 := by omega
      refine ⟨rfl, ?_⟩
      rw [h0, natOfWindow_zero, Nat.zero_div]
    · rw [ite_eq_right hs0, dite_eq_right h]
      have h0 : a.size = 0 := by omega
      refine ⟨rfl, ?_⟩
      rw [h0, natOfWindow_zero, Nat.zero_div]

end IxMP.Mpn
