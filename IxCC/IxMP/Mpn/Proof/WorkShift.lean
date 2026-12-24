import IxMP.Mpn.WorkShift
import IxMP.Mpn.Proof.Work
import IxMP.Mpn.Proof.Shift

/-!
# The shifts and the exact division by 3 compute what they say (`IxMP.Mpn.Proof.WorkShift`)

* `lshW_spec`: `w'[d, n + 1) = w[a, n) · 2^s + c`;
* `rshInW_spec`: `w'[d, n) = w[d, n) / 2^s`;
* `divExact3InW_spec`: when `3` divides `w[d, n)`, `3 · w'[d, n) = w[d, n)`
  (`divExact3Loop_spec`: in general `3 · w'[d, n) + c = w[d, n) + c' · B^n` for a final borrow `c' ≤ 3`).

Each with the size and the frame. The per-limb arithmetic of the shifts is lane M's (`lshift_limb`,
`rshift_limb`, `toNat_shlOut`, `toNat_shrIn` in `IxMP.Mpn.Proof.Shift`).
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

/-! ## Left shift into another window -/

theorem lshW_step (w : Array UInt64) (d a e : Nat) (s c : UInt64) (hae : a < e) (hd : d < w.size)
    (ha : a < w.size) :
    lshW w d a e s c =
      lshW (w.set d ((w[a] <<< s) + c) hd) (d + 1) (a + 1) e s ((w[a] >>> 1) >>> (63 - s)) := by
  conv => lhs; rw [lshW]
  rw [ite_eq_left hae, dite_eq_left hd, dite_eq_left ha]

/-- **`lshW` shifts left**: `w'[d, n + 1) = w[a, n) · 2^s + c` for `s < 64`, `c < 2^s`, the rest
unchanged. -/
theorem lshW_spec : ∀ (n : Nat) (w : Array UInt64) (d a e : Nat) (s c : UInt64), e = a + n →
    s.toNat < 64 → c.toNat < 2 ^ s.toNat → d + n < w.size → e ≤ w.size → (d ≤ a ∨ e ≤ d) →
    (lshW w d a e s c).size = w.size ∧
    (∀ j, j < d ∨ d + n < j → limbAt (lshW w d a e s c) j = limbAt w j) ∧
    natOfWindow (lshW w d a e s c) d (n + 1) = natOfWindow w a n * 2 ^ s.toNat + c.toNat := by
  intro n
  induction n with
  | zero =>
    intro w d a e s c he _ _ hd _ _
    have hd0 : d < w.size := by omega
    rw [lshW, ite_eq_right (by omega : ¬ a < e), dite_eq_left hd0]
    refine ⟨Array.size_set .., fun j hj => limbAt_set_ne w d c hd0 j (by omega), ?_⟩
    rw [natOfWindow_succ, natOfWindow_zero, natOfWindow_zero, limbAt_set_self]
    all_goals omega
  | succ n ih =>
    intro w d a e s c he hs hc hd hew hda
    have hae : a < e := by omega
    have hd' : d < w.size := by omega
    have ha' : a < w.size := by omega
    rw [lshW_step w d a e s c hae hd' ha']
    have hax : limbAt w a = w[a] := limbAt_of_lt ha'
    generalize hx : w[a] = x at hax ⊢
    have hxl := u64_toNat_lt x
    have hout := toNat_shlOut x s hs
    have hlimb := lshift_limb x.toNat c.toNat s.toNat hxl hs hc
    have hr : ((x <<< s) + c).toNat = (x.toNat * 2 ^ s.toNat % 2 ^ 64 + c.toNat) % 2 ^ 64 := by
      rw [UInt64.toNat_add, IxMP.Word.toNat_shl x s hs]
    rw [← hout] at hlimb
    have hs1 : (w.set d ((x <<< s) + c) hd').size = w.size := Array.size_set ..
    obtain ⟨h1, h2, h4⟩ := ih (w.set d ((x <<< s) + c) hd') (d + 1) (a + 1) e s
      ((x >>> 1) >>> (63 - s)) (by omega) hs hlimb.2 (by rw [hs1]; omega) (by rw [hs1]; omega)
      (by omega)
    generalize hres : lshW (w.set d ((x <<< s) + c) hd') (d + 1) (a + 1) e s
      ((x >>> 1) >>> (63 - s)) = r at h1 h2 h4 ⊢
    refine ⟨by rw [h1, hs1], ?_, ?_⟩
    · intro j hj
      rw [h2 j (by omega)]
      exact limbAt_set_ne w d _ hd' j (by omega)
    · have hrd : limbAt r d = (x <<< s) + c := by
        rw [h2 d (by omega)]
        exact limbAt_set_self w d _ hd'
      rw [natOfWindow_set_of_le_or w d _ hd' (a + 1) n (by omega)] at h4
      rw [natOfWindow_succ r d (n + 1), natOfWindow_succ w a n, hrd, hax, add_mul_base, h4, hr,
        Nat.mul_add]
      have h5 := hlimb.1
      omega

/-! ## Right shift in place -/

theorem rshInLoop_step (w : Array UInt64) (d e : Nat) (s x : UInt64) (hde : d + 1 < e)
    (hd : d + 1 < w.size) :
    rshInLoop w d e s x =
      rshInLoop (w.set d ((x >>> s) + ((w[d + 1] <<< 1) <<< (63 - s))) (by omega)) (d + 1) e s
        w[d + 1] := by
  unfold rshInLoop; rw [rshInLoopN, ite_eq_left (show d < e - 1 by omega), dite_eq_left hd]

/-- The loop of `rshInW` at `d`, holding the old limb `x = w[d]`, shifts `w[d, n)` right in place. -/
theorem rshInLoop_spec : ∀ (n : Nat) (w : Array UInt64) (d e : Nat) (s x : UInt64), e = d + n →
    0 < n → s.toNat < 64 → e ≤ w.size → limbAt w d = x →
    (rshInLoop w d e s x).size = w.size ∧
    (∀ j, j < d ∨ d + n ≤ j → limbAt (rshInLoop w d e s x) j = limbAt w j) ∧
    natOfWindow (rshInLoop w d e s x) d n = natOfWindow w d n / 2 ^ s.toNat := by
  intro n
  induction n with
  | zero => intro w d e s x _ hn; omega
  | succ n ih =>
    intro w d e s x he _ hs hew hx
    by_cases hn : n = 0
    · subst hn
      have hd0 : d < w.size := by omega
      rw [rshInLoop, rshInLoopN, ite_eq_right (by omega : ¬ d < e - 1), dite_eq_left hd0]
      refine ⟨Array.size_set .., fun j hj => limbAt_set_ne w d _ hd0 j (by omega), ?_⟩
      rw [natOfWindow_succ, natOfWindow_succ w d, natOfWindow_zero, natOfWindow_zero,
        limbAt_set_self, hx, IxMP.Word.toNat_shr x s hs]
      simp only [Nat.mul_zero, Nat.add_zero]
      all_goals omega
    · have hde : d + 1 < e := by omega
      have hd1 : d + 1 < w.size := by omega
      rw [rshInLoop_step w d e s x hde hd1]
      have hy : limbAt w (d + 1) = w[d + 1] := limbAt_of_lt hd1
      generalize hyv : w[d + 1] = y at hy ⊢
      have hs1 : (w.set d ((x >>> s) + ((y <<< 1) <<< (63 - s))) (by omega)).size = w.size :=
        Array.size_set ..
      obtain ⟨h1, h2, h4⟩ := ih (w.set d ((x >>> s) + ((y <<< 1) <<< (63 - s))) (by omega)) (d + 1)
        e s y (by omega) (by omega) hs (by rw [hs1]; omega)
        (by rw [limbAt_set_ne w d _ (by omega) (d + 1) (by omega)]; exact hy)
      generalize hres : rshInLoop (w.set d ((x >>> s) + ((y <<< 1) <<< (63 - s))) (by omega)) (d + 1)
        e s y = r at h1 h2 h4 ⊢
      refine ⟨by rw [h1, hs1], ?_, ?_⟩
      · intro j hj
        rw [h2 j (by omega)]
        exact limbAt_set_ne w d _ (by omega) j (by omega)
      · have hrd : limbAt r d = (x >>> s) + ((y <<< 1) <<< (63 - s)) := by
          rw [h2 d (by omega)]
          exact limbAt_set_self w d _ (by omega)
        rw [natOfWindow_set_of_le_or w d _ (by omega) (d + 1) n (by omega)] at h4
        have hn1 : n = (n - 1) + 1 := by omega
        have hA : natOfWindow w (d + 1) n % 2 ^ 64 = y.toNat := by
          rw [hn1, natOfWindow_succ, hy, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (u64_toNat_lt y)]
        have hlimb := rshift_limb x.toNat (natOfWindow w (d + 1) n) s.toNat (u64_toNat_lt x) hs
        rw [hA, ← toNat_shrIn y s hs, ← IxMP.Word.toNat_shr x s hs, ← UInt64.toNat_add] at hlimb
        rw [natOfWindow_succ r d n, hrd, h4, hlimb, natOfWindow_succ w d n, hx]

/-- **`rshInW` shifts right in place**: `w'[d, n) = w[d, n) / 2^s` for `s < 64`, the rest
unchanged. -/
theorem rshInW_spec (n : Nat) (w : Array UInt64) (d e : Nat) (s : UInt64) (he : e = d + n)
    (hs : s.toNat < 64) (hew : e ≤ w.size) :
    (rshInW w d e s).size = w.size ∧
    (∀ j, j < d ∨ d + n ≤ j → limbAt (rshInW w d e s) j = limbAt w j) ∧
    natOfWindow (rshInW w d e s) d n = natOfWindow w d n / 2 ^ s.toNat := by
  unfold rshInW
  by_cases hn : 0 < n
  · have hd : d < w.size := by omega
    rw [ite_eq_left (by omega : d < e), dite_eq_left hd]
    exact rshInLoop_spec n w d e s w[d] he hn hs hew (limbAt_of_lt hd)
  · rw [ite_eq_right (by omega : ¬ d < e)]
    have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨rfl, fun _ _ => rfl, by rw [natOfWindow_zero, Nat.zero_div]⟩

/-! ## Exact division by 3 -/

theorem inv3_mul_three : inv3 * 3 = 1 := by decide

theorem divExact3Loop_step (w : Array UInt64) (d e : Nat) (c : UInt64) (hde : d < e)
    (hd : d < w.size) :
    divExact3Loop w d e c =
      divExact3Loop (w.set d (inv3 * (w[d] - c)) hd) (d + 1) e
        (IxMP.Word.mulWideHi (inv3 * (w[d] - c)) 3 + IxMP.Word.subBorrowOut w[d] c 0) := by
  conv => lhs; rw [divExact3Loop]
  rw [ite_eq_left hde, dite_eq_left hd]

/-- One limb of the exact division: `3 q + c = x + c' · 2^64`, `c' ≤ 3`. -/
theorem divExact3_limb (x c : UInt64) (hc : c.toNat ≤ 3) :
    (inv3 * (x - c)).toNat * 3 + c.toNat =
      x.toNat + (IxMP.Word.mulWideHi (inv3 * (x - c)) 3 + IxMP.Word.subBorrowOut x c 0).toNat *
        2 ^ 64 ∧
    (IxMP.Word.mulWideHi (inv3 * (x - c)) 3 + IxMP.Word.subBorrowOut x c 0).toNat ≤ 3 := by
  generalize hq : inv3 * (x - c) = q
  have hq3 : q * 3 = x - c := by
    rw [← hq, UInt64.mul_comm inv3 (x - c), UInt64.mul_assoc, inv3_mul_three, UInt64.mul_one]
  have hlo : (q * 3).toNat = q.toNat * 3 % 2 ^ 64 := by
    rw [UInt64.toNat_mul]; all_goals rfl
  have hk : (IxMP.Word.mulWideHi q 3).toNat = q.toNat * 3 / 2 ^ 64 := by
    rw [IxMP.Word.mulWideHi_toNat]; all_goals rfl
  have hql := u64_toNat_lt q
  have hxl := u64_toNat_lt x
  have hsub : (x - c).toNat = (2 ^ 64 - c.toNat + x.toNat) % 2 ^ 64 := u64_toNat_sub x c
  have hb : (IxMP.Word.subBorrowOut x c 0).toNat = if x.toNat < c.toNat then 1 else 0 := by
    rw [IxMP.Word.subBorrowOut_toNat, carryOf_zero_word, Nat.add_zero]
  have hdm := Nat.div_add_mod (q.toNat * 3) (2 ^ 64)
  rw [hq3] at hlo
  have hk3 : q.toNat * 3 / 2 ^ 64 ≤ 2 := by omega
  have hsum : (IxMP.Word.mulWideHi q 3 + IxMP.Word.subBorrowOut x c 0).toNat =
      (IxMP.Word.mulWideHi q 3).toNat + (IxMP.Word.subBorrowOut x c 0).toNat := by
    rw [UInt64.toNat_add, hk, hb]
    apply Nat.mod_eq_of_lt
    split <;> omega
  rw [hsum, hk, hb]
  split <;> omega

/-- **The loop of the exact division by 3**: `3 · w'[d, n) + c = w[d, n) + c' · B^n` for some final
borrow `c' ≤ 3`, the rest unchanged. -/
theorem divExact3Loop_spec : ∀ (n : Nat) (w : Array UInt64) (d e : Nat) (c : UInt64), e = d + n →
    e ≤ w.size → c.toNat ≤ 3 →
    (divExact3Loop w d e c).size = w.size ∧
    (∀ j, j < d ∨ d + n ≤ j → limbAt (divExact3Loop w d e c) j = limbAt w j) ∧
    ∃ c' : Nat, c' ≤ 3 ∧
      3 * natOfWindow (divExact3Loop w d e c) d n + c.toNat = natOfWindow w d n + c' * (2 ^ 64) ^ n := by
  intro n
  induction n with
  | zero =>
    intro w d e c he _ hc
    rw [divExact3Loop, ite_eq_right (by omega : ¬ d < e)]
    refine ⟨rfl, fun _ _ => rfl, c.toNat, hc, ?_⟩
    rw [natOfWindow_zero, Nat.pow_zero]
    omega
  | succ n ih =>
    intro w d e c he hew hc
    have hd : d < w.size := by omega
    rw [divExact3Loop_step w d e c (by omega) hd]
    have hdx : limbAt w d = w[d] := limbAt_of_lt hd
    generalize hx : w[d] = x at hdx ⊢
    have hl := divExact3_limb x c hc
    generalize hqv : inv3 * (x - c) = q at hl ⊢
    generalize hcv : IxMP.Word.mulWideHi q 3 + IxMP.Word.subBorrowOut x c 0 = c1 at hl ⊢
    have hs1 : (w.set d q hd).size = w.size := Array.size_set ..
    obtain ⟨h1, h2, c', hc', h4⟩ := ih (w.set d q hd) (d + 1) e c1 (by omega) (by rw [hs1]; omega)
      hl.2
    generalize hres : divExact3Loop (w.set d q hd) (d + 1) e c1 = r at h1 h2 h4 ⊢
    refine ⟨by rw [h1, hs1], ?_, c', hc', ?_⟩
    · intro j hj
      rw [h2 j (by omega)]
      exact limbAt_set_ne w d _ hd j (by omega)
    · have hrd : limbAt r d = q := by
        rw [h2 d (by omega)]
        exact limbAt_set_self w d _ hd
      rw [natOfWindow_set_of_le_or w d _ hd (d + 1) n (by omega)] at h4
      rw [natOfWindow_succ r d n, natOfWindow_succ w d n, hrd, hdx, mul_pow_succ]
      have h5 : 2 ^ 64 * (3 * natOfWindow r (d + 1) n + c1.toNat) =
          2 ^ 64 * (natOfWindow w (d + 1) n + c' * (2 ^ 64) ^ n) := by rw [h4]
      rw [Nat.mul_add, Nat.mul_add] at h5
      have h6 := hl.1
      have e1 : 3 * (q.toNat + 2 ^ 64 * natOfWindow r (d + 1) n) =
          3 * q.toNat + 2 ^ 64 * (3 * natOfWindow r (d + 1) n) := by
        rw [Nat.mul_add, Nat.mul_left_comm]
      rw [e1]
      omega

theorem pow_base_mod_three (n : Nat) : (2 ^ 64) ^ n % 3 = 1 := by
  rw [Nat.pow_mod]
  have h : (2 : Nat) ^ 64 % 3 = 1 := by decide
  rw [h, Nat.one_pow]

/-- **`divExact3InW` divides by 3**: when `3` divides `w[d, n)`, `3 · w'[d, n) = w[d, n)`; only
`w[d, d + n)` is written. -/
theorem divExact3InW_spec (n : Nat) (w : Array UInt64) (d e : Nat) (he : e = d + n)
    (hew : e ≤ w.size) (hdvd : natOfWindow w d n % 3 = 0) :
    (divExact3InW w d e).size = w.size ∧
    (∀ j, j < d ∨ d + n ≤ j → limbAt (divExact3InW w d e) j = limbAt w j) ∧
    3 * natOfWindow (divExact3InW w d e) d n = natOfWindow w d n := by
  obtain ⟨h1, h2, c', hc', h3⟩ := divExact3Loop_spec n w d e 0 he hew (by decide)
  refine ⟨h1, h2, ?_⟩
  unfold divExact3InW
  rw [UInt64.toNat_zero, Nat.add_zero] at h3
  have hlt := natOfWindow_lt (divExact3Loop w d e 0) d n
  have hpos : 0 < (2 ^ 64) ^ n := Nat.lt_of_le_of_lt (Nat.zero_le _) (natOfWindow_lt w d n)
  -- `c' · B^n = 3 Q - X` is divisible by 3 and below `3 B^n`, and `B^n ≡ 1 (mod 3)`
  have hmod : c' * (2 ^ 64) ^ n % 3 = c' % 3 := by
    rw [Nat.mul_mod, pow_base_mod_three, Nat.mul_one, Nat.mod_mod]
  have hc3 : c' % 3 = 0 := by
    rw [← hmod]
    omega
  have hcz : c' = 0 := by
    rcases Nat.lt_or_ge c' 3 with h | h
    · omega
    · have h3B : 3 * (2 ^ 64) ^ n ≤ c' * (2 ^ 64) ^ n := Nat.mul_le_mul_right _ h
      omega
  rw [hcz, Nat.zero_mul, Nat.add_zero] at h3
  exact h3

end IxMP.Mpn
