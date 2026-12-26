import IxMP.Mpn.Proof.Toom4Eval
import IxMP.Mpn.Proof.Toom4Finish
import IxMP.Mpn.Proof.Sqr

/-!
# Toom-4 squaring specification (`IxMP.Mpn.Proof.Toom4Sqr`)

Proves `sqrT4W_post` and `sqrT4W_spec`: for all thresholds `t2, t3, t4`,
`sqrT4W t2 t3 t4 w d a n s` satisfies `SqrPost` under `SqrPre`.
Does NOT import `IxMP.Mpn.Proof.Toom4Mul`, so it builds in parallel with `Toom4Mul`.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

set_option hygiene false in
local macro "t4omega" : tactic =>
  `(tactic| first
    | rfl
    | assumption
    | exact Nat.le_refl _
    | exact Nat.zero_le _
    | omega -splitDisjunctions -splitNatSub -splitNatAbs -splitMinMax
    | omega -splitDisjunctions
    | omega)

set_option maxHeartbeats 2500000 in
/-- **Toom-4 (with Toom-3, Karatsuba, schoolbook) squares**, unconditionally for all thresholds. -/
theorem sqrT4W_post (t2 t3 t4 : Nat) : ∀ (K : Nat) (w : Array UInt64) (d a n s : Nat), n < K →
    SqrPre w d a n s → SqrPost w (sqrT4W t2 t3 t4 w d a n s) d a n s := by
  intro K
  induction K with
  | zero => intro w d a n s hK; exact absurd hK (Nat.not_lt_zero _)
  | succ K ih =>
    intro w d a n s hK hp
    have hp0 := hp
    obtain ⟨hd, ha, hs, hda⟩ := hp0
    rw [sqrT4W]
    by_cases c1 : n < 2 ∨ n < t2
    · rw [ite_eq_left (by simp only [Bool.or_eq_true, decide_eq_true_eq]; t4omega)]
      exact sqrBaseW_post w d a n s hp
    rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; t4omega)]
    by_cases cT4 : t4 ≤ n ∧ 3 * ((n + 3) / 4) < n ∧ s + 15 * ((n + 3) / 4) + 15 ≤ w.size
    · rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; t4omega)]
      dsimp only
      obtain ⟨_, ck, cs⟩ := cT4
      generalize hk : (n + 3) / 4 = k at ck cs ⊢
      have hk1 : 1 ≤ k := by t4omega
      have hn4 : n ≤ 4 * k := by t4omega
      generalize hKK : k + 1 = KK at *
      generalize hp' : 2 * KK = p at *
      generalize hr : s + 5 * KK = r at *
      generalize hsubS : r + 5 * p = subS at *
      have hpos : 0 < (2 ^ 64) ^ k := Nat.pow_pos (Nat.two_pow_pos 64)
      have hlk : (2 ^ 64) ^ (n - 3 * k) ≤ (2 ^ 64) ^ k := Nat.pow_le_pow_right (Nat.two_pow_pos 64) (by t4omega)
      have hA0 := natOfWindow_lt w a k
      have hA1 := natOfWindow_lt w (a + k) k
      have hA2 := natOfWindow_lt w (a + 2 * k) k
      have hA3 := Nat.lt_of_lt_of_le (natOfWindow_lt w (a + 3 * k) (n - 3 * k)) hlk
      have hAval := natOfWindow_four w a k (n - 3 * k)
      rw [show 3 * k + (n - 3 * k) = n by t4omega] at hAval
      clear hlk
      generalize hxA0 : natOfWindow w a k = A0 at hA0 hAval
      generalize hxA1 : natOfWindow w (a + k) k = A1 at hA1 hAval
      generalize hxA2 : natOfWindow w (a + 2 * k) k = A2 at hA2 hAval
      generalize hxA3 : natOfWindow w (a + 3 * k) (n - 3 * k) = A3 at hA3 hAval
      obtain ⟨s1, f1, v1⟩ := ih w d a k s (by t4omega) ⟨by t4omega, by t4omega, hs, by t4omega⟩
      generalize sqrT4W t2 t3 t4 w d a k s = w1 at s1 f1 v1 ⊢
      rw [hxA0] at v1
      obtain ⟨s2, f2, v2⟩ := ih w1 (d + 6 * k) (a + 3 * k) (n - 3 * k) s (by t4omega)
        ⟨by t4omega, by t4omega, by rw [s1]; exact hs, by t4omega⟩
      generalize sqrT4W t2 t3 t4 w1 (d + 6 * k) (a + 3 * k) (n - 3 * k) s = w2 at s2 f2 v2 ⊢
      rw [s1] at s2
      have hop1 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + 2 * n ≤ off) →
          natOfWindow w1 off len = natOfWindow w off len := fun off len h1 h2 =>
        natOfWindow_eq_of_agree (fun j _ _ => f1 j (by t4omega) (by t4omega))
      rw [hop1 _ _ (by t4omega) (by t4omega), hxA3] at v2
      have hc0w2 : natOfWindow w2 d (2 * k) = A0 * A0 := by
        rw [← v1]; exact natOfWindow_eq_of_agree (fun j _ _ => f2 j (by t4omega) (by t4omega))
      have hf12 : ∀ j, j < s → (j < d ∨ d + 2 * n ≤ j) → limbAt w2 j = limbAt w j := fun j hj1 hj2 => by
        rw [f2 j hj1 (by t4omega), f1 j hj1 (by t4omega)]
      have hop2 : ∀ off len, off + len ≤ s → (off + len ≤ d ∨ d + 2 * n ≤ off) →
          natOfWindow w2 off len = natOfWindow w off len := fun off len h1 h2 =>
        natOfWindow_eq_of_agree (fun j _ _ => hf12 j (by t4omega) (by t4omega))
      clear s1 f1 v1 f2 hop1
      obtain ⟨s3, f3, ea1, ea2, _, ea3, ea4, _, eah⟩ :=
        toom4Eval_spec_ordered w2 a k (n - 3 * k) s (s + KK) (s + p) (s + 3 * KK) (s + 4 * KK)
          r (r + KK + 1) (r + p + 2) (r + 3 * KK + 3) (r + 3 * KK + 4)
          (by t4omega) hk1
          ⟨by t4omega, by t4omega, by t4omega, by t4omega, by t4omega, by t4omega⟩
          ⟨by t4omega, by t4omega, by rw [s2]; t4omega⟩
          ⟨by t4omega, by rw [s2]; t4omega, Or.inr (by t4omega)⟩
          ⟨by t4omega, by rw [s2]; t4omega, Or.inr (by t4omega)⟩
          (by t4omega)
      generalize toom4Eval w2 a k (n - 3 * k) s (s + KK) (s + p) (s + 3 * KK) (s + 4 * KK)
        r (r + KK + 1) (r + p + 2) (r + 3 * KK + 3) (r + 3 * KK + 4) = w3 at s3 f3 ea1 ea2 ea3 ea4 eah ⊢
      rw [s2] at s3
      rw [hop2 a k (by t4omega) (by t4omega), hop2 (a + k) k (by t4omega) (by t4omega),
          hop2 (a + 2 * k) k (by t4omega) (by t4omega), hop2 (a + 3 * k) (n - 3 * k) (by t4omega) (by t4omega),
          hxA0, hxA1, hxA2, hxA3] at ea1 ea2 ea3 ea4 eah
      rw [hKK] at ea1 ea2 ea3 ea4 eah
      have hkeep23 : ∀ j, j < s → limbAt w3 j = limbAt w2 j := fun j hj =>
        f3 j (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega) (by t4omega)
      clear s2 f3 hop2
      obtain ⟨s4, f4, v4⟩ := ih w3 r s KK subS (by t4omega)
        ⟨by t4omega, by t4omega, by rw [s3]; t4omega, by t4omega⟩
      generalize sqrT4W t2 t3 t4 w3 r s KK subS = w4 at s4 f4 v4 ⊢
      rw [s3] at s4; rw [ea1, hp'] at v4
      have k4 : ∀ off len, off + len ≤ r → natOfWindow w4 off len = natOfWindow w3 off len :=
        fun off len h => natOfWindow_eq_of_agree (fun j _ _ => f4 j (by t4omega) (by t4omega))
      obtain ⟨s5, f5, v5⟩ := ih w4 (r + p) (s + KK) KK subS (by t4omega)
        ⟨by t4omega, by t4omega, by rw [s4]; t4omega, by t4omega⟩
      generalize sqrT4W t2 t3 t4 w4 (r + p) (s + KK) KK subS = w5 at s5 f5 v5 ⊢
      rw [s4] at s5; rw [k4 _ _ (by t4omega), ea2, hp'] at v5
      have k5 : ∀ off len, off + len ≤ r → natOfWindow w5 off len = natOfWindow w3 off len :=
        fun off len h => by rw [← k4 off len h]; exact natOfWindow_eq_of_agree (fun j _ _ => f5 j (by t4omega) (by t4omega))
      obtain ⟨s6, f6, v6⟩ := ih w5 (r + 2 * p) (s + p) KK subS (by t4omega)
        ⟨by t4omega, by t4omega, by rw [s5]; t4omega, by t4omega⟩
      generalize sqrT4W t2 t3 t4 w5 (r + 2 * p) (s + p) KK subS = w6 at s6 f6 v6 ⊢
      rw [s5] at s6; rw [k5 _ _ (by t4omega), ea3, hp'] at v6
      have k6 : ∀ off len, off + len ≤ r → natOfWindow w6 off len = natOfWindow w3 off len :=
        fun off len h => by rw [← k5 off len h]; exact natOfWindow_eq_of_agree (fun j _ _ => f6 j (by t4omega) (by t4omega))
      obtain ⟨s7, f7, v7⟩ := ih w6 (r + 3 * p) (s + 3 * KK) KK subS (by t4omega)
        ⟨by t4omega, by t4omega, by rw [s6]; t4omega, by t4omega⟩
      generalize sqrT4W t2 t3 t4 w6 (r + 3 * p) (s + 3 * KK) KK subS = w7 at s7 f7 v7 ⊢
      rw [s6] at s7; rw [k6 _ _ (by t4omega), ea4, hp'] at v7
      have k7 : ∀ off len, off + len ≤ r → natOfWindow w7 off len = natOfWindow w3 off len :=
        fun off len h => by rw [← k6 off len h]; exact natOfWindow_eq_of_agree (fun j _ _ => f7 j (by t4omega) (by t4omega))
      obtain ⟨s8, f8, v8⟩ := ih w7 (r + 4 * p) (s + 4 * KK) KK subS (by t4omega)
        ⟨by t4omega, by t4omega, by rw [s7]; t4omega, by t4omega⟩
      generalize sqrT4W t2 t3 t4 w7 (r + 4 * p) (s + 4 * KK) KK subS = w8 at s8 f8 v8 ⊢
      rw [s7] at s8; rw [k7 _ _ (by t4omega), eah, hp'] at v8
      clear s3 s4 s5 s6 s7 k4 k5 k6 k7 ea1 ea2 ea3 ea4 eah
      have hkeep8 : ∀ j, j < r → limbAt w8 j = limbAt w3 j := fun j hj => by
        rw [f8 j (by t4omega) (by t4omega), f7 j (by t4omega) (by t4omega),
            f6 j (by t4omega) (by t4omega), f5 j (by t4omega) (by t4omega),
            f4 j (by t4omega) (by t4omega)]
      have hc0w8 : natOfWindow w8 d (2 * k) = A0 * A0 := by
        rw [← hc0w2]; exact natOfWindow_eq_of_agree (fun j _ _ => by
          rw [hkeep8 j (by t4omega), hkeep23 j (by t4omega)])
      have hc6w8 : natOfWindow w8 (d + 6 * k) (n - 3 * k + (n - 3 * k)) = A3 * A3 := by
        rw [← show 2 * (n - 3 * k) = n - 3 * k + (n - 3 * k) by t4omega, ← v2]
        exact natOfWindow_eq_of_agree (fun j _ _ => by
          rw [hkeep8 j (by t4omega), hkeep23 j (by t4omega)])
      have hp1w8 : natOfWindow w8 r p = ((A0 + A2) + (A1 + A3)) * ((A0 + A2) + (A1 + A3)) := by
        rw [← v4]; exact natOfWindow_eq_of_agree (fun j _ _ => by
          rw [f8 j (by t4omega) (by t4omega), f7 j (by t4omega) (by t4omega),
              f6 j (by t4omega) (by t4omega), f5 j (by t4omega) (by t4omega)])
      have hm1w8 : natOfWindow w8 (r + p) p = adiff (A0 + A2) (A1 + A3) * adiff (A0 + A2) (A1 + A3) := by
        rw [← v5]; exact natOfWindow_eq_of_agree (fun j _ _ => by
          rw [f8 j (by t4omega) (by t4omega), f7 j (by t4omega) (by t4omega),
              f6 j (by t4omega) (by t4omega)])
      have hp2w8 : natOfWindow w8 (r + 2 * p) p = ((A0 + 4 * A2) + (2 * A1 + 8 * A3)) * ((A0 + 4 * A2) + (2 * A1 + 8 * A3)) := by
        rw [← v6]; exact natOfWindow_eq_of_agree (fun j _ _ => by
          rw [f8 j (by t4omega) (by t4omega), f7 j (by t4omega) (by t4omega)])
      have hm2w8 : natOfWindow w8 (r + 3 * p) p = adiff (A0 + 4 * A2) (2 * A1 + 8 * A3) * adiff (A0 + 4 * A2) (2 * A1 + 8 * A3) := by
        rw [← v7]; exact natOfWindow_eq_of_agree (fun j _ _ => f8 j (by t4omega) (by t4omega))
      have hp2k2 : p = 2 * k + 2 := by t4omega
      have hfin := toom4Node_finish w w8 d a a n n s k r true true
        A0 A1 A2 A3 A0 A1 A2 A3 s8
        (fun j hj1 hj2 => by
          rw [hkeep8 j (by t4omega), hkeep23 j hj1, hf12 j hj1 (by t4omega)])
        hpos hk1 (Nat.le_refl n) ck hn4 (by t4omega) (Or.inr ⟨rfl, by t4omega⟩) (by t4omega)
        hA0 hA1 hA2 hA3 hA0 hA1 hA2 hA3 hAval hAval hc0w8 hc6w8
        (by rw [hp2k2] at hp1w8; exact hp1w8)
        (by rw [hp2k2] at hm1w8; exact hm1w8)
        (by simp only [beq_self_eq_true])
        (by rw [hp2k2] at hp2w8; exact hp2w8)
        (by rw [hp2k2] at hm2w8; exact hm2w8)
        (by simp only [beq_self_eq_true])
        (by rw [hp2k2] at v8; exact v8)
      simpa only [SqrPost, MulPost, show n + n = 2 * n by t4omega,
        show n - 3 * k + (n - 3 * k) = 2 * (n - 3 * k) by t4omega, hp2k2] using hfin
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; t4omega)]
    exact sqrTW_post t2 t3 (n + 1) w d a n s (Nat.lt_succ_self n) hp

/-- **Toom-4 (with Toom-3, Karatsuba, schoolbook) squares**, unconditionally for all thresholds. -/
theorem sqrT4W_spec (t2 t3 t4 : Nat) (w : Array UInt64) (d a n s : Nat) (hp : SqrPre w d a n s) :
    SqrPost w (sqrT4W t2 t3 t4 w d a n s) d a n s :=
  sqrT4W_post t2 t3 t4 (n + 1) w d a n s (Nat.lt_succ_self n) hp

end IxMP.Mpn
