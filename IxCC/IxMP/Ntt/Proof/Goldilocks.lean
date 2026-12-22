import IxMP.Ntt.Goldilocks

/-!
# Soundness Proofs for `IxMP.Ntt.Goldilocks`

Machine-checked verification of:
1. Two-adic root table (`twoAdicGen_zero`, `twoAdicGen_one`, `twoAdicGen_sq`,
   `twoAdicGen_pow_half`, `twoAdicGen_pow_order`, `twoAdicGen_order` for all `k ≤ 32`,
   covering `k ≤ 20` and beyond, plus inverse generator analogues and `invTwoPow_mul_twoPow`).
2. Bit-reversal bijection & involution (`bitRev_lt`, `bitRev_bitRev`, `bitRev_inj`,
   `bitRevPermute_get`).
3. Radix-2 DIT forward/inverse NTT correctness (`nttDit_eq_dft`, `nttDitNoBitRev_eq_dft_bitRev`).
4. Radix-2 DIF forward/inverse NTT correctness (`nttDifBitRev_eq_bitRev_dft`, `nttDif_eq_dft`).
5. DIT/DIF equivalence (`nttDit_eq_nttDif`, `nttDifBitRev_eq_bitRev_nttDit`).
6. Round-trip identities (`intt_ntt_id`, `ntt_intt_id`, `inttDif_nttDif_id`, `nttDif_inttDif_id`,
   `inttFromBitRev_nttDifBitRev_id`).
7. Coset NTT and coset LDE evaluation theorems (`cosetNtt_eq_dft`, `cosetLde_eval`,
   `cosetLdeFromEvals_eval`).

All proofs use zero `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide` and strictly standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxMP.Ntt.Goldilocks

open IxMP.Field IxMP.Field.Goldilocks

/-! ## 1. Basic `Goldilocks` Algebraic & Power Helpers -/

theorem canonicalize_of_canonical_gl {a : Goldilocks} (ha : a.Canonical) :
    a.canonicalize = a :=
  eq_of_toNat_eq (canonical_canonicalize a) ha (toNat_canonicalize a)

theorem add_canonicalize_left (a b : Goldilocks) : add a.canonicalize b = add a b :=
  eq_of_toNat_eq (canonical_add _ _) (canonical_add _ _) (by
    rw [toNat_add, toNat_add, toNat_canonicalize])

theorem add_canonicalize_right (a b : Goldilocks) : add a b.canonicalize = add a b :=
  eq_of_toNat_eq (canonical_add _ _) (canonical_add _ _) (by
    rw [toNat_add, toNat_add, toNat_canonicalize])

theorem sub_canonicalize_left (a b : Goldilocks) : sub a.canonicalize b = sub a b :=
  eq_of_toNat_eq (canonical_sub _ _) (canonical_sub _ _) (by
    rw [toNat_sub, toNat_sub, toNat_canonicalize])

theorem sub_canonicalize_right (a b : Goldilocks) : sub a b.canonicalize = sub a b :=
  eq_of_toNat_eq (canonical_sub _ _) (canonical_sub _ _) (by
    rw [toNat_sub, toNat_sub, toNat_canonicalize])

theorem mul_canonicalize_left (a b : Goldilocks) : mul a.canonicalize b = mul a b :=
  eq_of_toNat_eq (canonical_mul _ _) (canonical_mul _ _) (by
    rw [toNat_mul, toNat_mul, toNat_canonicalize])

theorem mul_canonicalize_right (a b : Goldilocks) : mul a b.canonicalize = mul a b :=
  eq_of_toNat_eq (canonical_mul _ _) (canonical_mul _ _) (by
    rw [toNat_mul, toNat_mul, toNat_canonicalize])

theorem mul_neg (a b : Goldilocks) : mul a (neg b) = neg (mul a b) := by
  have h : add (mul a b) (mul a (neg b)) = zero := by
    rw [← mul_add, add_neg_cancel, mul_zero]
  calc mul a (neg b)
    _ = (mul a (neg b)).canonicalize := (canonicalize_of_canonical_gl (canonical_mul _ _)).symm
    _ = add zero (mul a (neg b)) := (zero_add _).symm
    _ = add (add (neg (mul a b)) (mul a b)) (mul a (neg b)) := by
        rw [add_comm (neg _), add_neg_cancel]
    _ = add (neg (mul a b)) (add (mul a b) (mul a (neg b))) := add_assoc _ _ _
    _ = add (neg (mul a b)) zero := by rw [h]
    _ = (neg (mul a b)).canonicalize := add_zero _
    _ = neg (mul a b) := canonicalize_of_canonical_gl (canonical_neg _)

theorem neg_mul (a b : Goldilocks) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : Goldilocks) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, mul_add, mul_neg]

theorem sub_mul (a b c : Goldilocks) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem sub_self (a : Goldilocks) : sub a a = zero := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem add_sub_cancel (a b : Goldilocks) : add (sub a b) b = a.canonicalize := by
  rw [sub_eq_add_neg, add_assoc, add_comm (neg b), add_neg_cancel, add_zero]

theorem add_shuffle4 (a b c d : Goldilocks) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

private theorem canonical_powLoop (e : Nat) :
    ∀ (acc base : Goldilocks), acc.Canonical → (powLoop acc base e).Canonical := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro acc base hacc
    match e with
    | 0 => unfold powLoop; exact hacc
    | e + 1 =>
      rw [powLoop]
      have hlt : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by decide)
      apply ih ((e + 1) / 2) hlt
      split
      · exact canonical_mul acc base
      · exact hacc

theorem canonical_pow (a : Goldilocks) (e : Nat) : (pow a e).Canonical :=
  canonical_powLoop e one a canonical_one

theorem pow_zero (a : Goldilocks) : pow a 0 = one := by
  apply eq_of_toNat_eq (canonical_pow _ _) canonical_one
  rw [toNat_pow, Nat.pow_zero, toNat_one]; decide

theorem pow_one (a : Goldilocks) : pow a 1 = a.canonicalize := by
  apply eq_of_toNat_eq (canonical_pow _ _) (canonical_canonicalize _)
  rw [toNat_pow, Nat.pow_one, toNat_canonicalize, Nat.mod_eq_of_lt (toNat_lt a)]

theorem pow_add (a : Goldilocks) (e1 e2 : Nat) :
    pow a (e1 + e2) = mul (pow a e1) (pow a e2) := by
  apply eq_of_toNat_eq (canonical_pow _ _) (canonical_mul _ _)
  rw [toNat_pow, toNat_mul, toNat_pow, toNat_pow, ← Nat.mul_mod, ← Nat.pow_add]

theorem pow_succ (a : Goldilocks) (e : Nat) : pow a (e + 1) = mul (pow a e) a := by
  rw [pow_add, pow_one, mul_canonicalize_right]

theorem pow_mul (a : Goldilocks) (e1 e2 : Nat) :
    pow a (e1 * e2) = pow (pow a e1) e2 := by
  apply eq_of_toNat_eq (canonical_pow _ _) (canonical_pow _ _)
  rw [toNat_pow, toNat_pow, toNat_pow, ← Nat.pow_mod, ← Nat.pow_mul]

theorem mul_pow (a b : Goldilocks) (e : Nat) :
    pow (mul a b) e = mul (pow a e) (pow b e) := by
  apply eq_of_toNat_eq (canonical_pow _ _) (canonical_mul _ _)
  rw [toNat_pow, toNat_mul, toNat_mul, toNat_pow, toNat_pow, ← Nat.mul_mod,
    ← Nat.pow_mod, Nat.mul_pow]

theorem one_pow (e : Nat) : pow one e = one := by
  apply eq_of_toNat_eq (canonical_pow _ _) canonical_one
  rw [toNat_pow, toNat_one, Nat.one_pow]; decide

theorem pow_congr_mod {ω : Goldilocks} {n e1 e2 : Nat}
    (hn : pow ω n = one) (hmod : e1 % n = e2 % n) :
    pow ω e1 = pow ω e2 := by
  have hred : ∀ e : Nat, pow ω e = pow ω (e % n) := fun e => by
    conv => lhs; rw [← Nat.div_add_mod e n]
    rw [pow_add, pow_mul, hn, one_pow, one_mul, canonicalize_of_canonical_gl (canonical_pow _ _)]
  rw [hred e1, hred e2, hmod]

theorem pow_inv_eq (a : Goldilocks) (e : Nat) : pow (inv a) e = inv (pow a e) := by
  apply eq_of_toNat_eq (canonical_pow _ _) (canonical_inv _)
  rw [toNat_pow, toNat_inv, toNat_inv, toNat_pow, ← Nat.pow_mod (a.toNat ^ (modulus - 2)),
    ← Nat.pow_mod (a.toNat ^ e), ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]

theorem pow_inv_mul (a : Goldilocks) (ha : a.toNat ≠ 0) (e : Nat) :
    mul (pow a e) (pow (inv a) e) = one := by
  rw [← mul_pow, mul_inv_cancel ha, one_pow]

theorem toNat_ne_zero_of_mul_eq_one {a b : Goldilocks} (h : mul a b = one) : a.toNat ≠ 0 := by
  intro hz
  have := congrArg Goldilocks.toNat h
  rw [toNat_mul, hz, Nat.zero_mul, Nat.zero_mod, toNat_one] at this
  omega

theorem inv_canonicalize (a : Goldilocks) : inv a.canonicalize = inv a :=
  eq_of_toNat_eq (canonical_inv _) (canonical_inv _) (by
    rw [toNat_inv, toNat_inv, toNat_canonicalize])

theorem inv_inv (a : Goldilocks) : inv (inv a) = a.canonicalize := by
  by_cases ha : a.toNat = 0
  · have haz : a.canonicalize = zero :=
      eq_of_toNat_eq (canonical_canonicalize a) canonical_zero (by rw [toNat_canonicalize, ha]; rfl)
    rw [← inv_canonicalize a, haz, inv_zero, inv_zero]
  · have hia : (inv a).toNat ≠ 0 := toNat_ne_zero_of_mul_eq_one (inv_mul_cancel ha)
    calc inv (inv a)
      _ = (inv (inv a)).canonicalize := (canonicalize_of_canonical_gl (canonical_inv _)).symm
      _ = mul (inv (inv a)) one := (mul_one _).symm
      _ = mul (inv (inv a)) (mul (inv a) a) := by rw [inv_mul_cancel ha]
      _ = mul (mul (inv (inv a)) (inv a)) a := (mul_assoc _ _ _).symm
      _ = mul one a := by rw [inv_mul_cancel hia]
      _ = a.canonicalize := one_mul a

theorem ofNat_pow (m e : Nat) : pow (ofNat m) e = ofNat (m ^ e) :=
  eq_of_toNat_eq (canonical_pow _ _) (canonical_ofNat _) (by
    rw [toNat_pow, toNat_ofNat, toNat_ofNat, ← Nat.pow_mod])

theorem inv2_mul_two : mul INV2 (ofNat 2) = one := by
  apply eq_of_toNat_eq (canonical_mul _ _) canonical_one
  rw [toNat_mul, toNat_ofNat, toNat_one]; decide

theorem invTwoPow_mul_twoPow (logN : Nat) :
    mul (invTwoPow logN) (ofNat (2 ^ logN)) = one := by
  unfold invTwoPow
  rw [← ofNat_pow 2 logN, ← mul_pow, inv2_mul_two, one_pow]

theorem twoPow_mul_invTwoPow (logN : Nat) :
    mul (ofNat (2 ^ logN)) (invTwoPow logN) = one := by
  rw [mul_comm, invTwoPow_mul_twoPow]

/-! ## 2. Two-Adic Generator Table Verification (`k ≤ 32`) -/

theorem twoAdicGenerators_size : twoAdicGenerators.size = 33 := rfl

theorem twoAdicGen_canonical (k : Nat) : (twoAdicGenerator k).Canonical := by
  unfold twoAdicGenerator
  split
  · exact canonical_ofUInt64 _
  · exact canonical_zero

theorem twoAdicGen_zero : twoAdicGenerator 0 = one := by
  apply eq_of_toNat_eq (twoAdicGen_canonical 0) canonical_one
  decide

theorem twoAdicGen_one : twoAdicGenerator 1 = neg one := by
  apply eq_of_toNat_eq (twoAdicGen_canonical 1) (canonical_neg one)
  decide

private theorem checkTwoAdicSq_bool :
    ((List.range 32).all fun k =>
      ((twoAdicGenerator (k + 1)).toNat * (twoAdicGenerator (k + 1)).toNat) % modulus ==
        (twoAdicGenerator k).toNat) = true := by
  decide

theorem twoAdicGen_sq (k : Nat) (hk : k < 32) :
    sqr (twoAdicGenerator (k + 1)) = twoAdicGenerator k := by
  apply eq_of_toNat_eq (canonical_sqr _) (twoAdicGen_canonical k)
  rw [toNat_sqr]
  exact beq_iff_eq.mp (List.all_eq_true.mp checkTwoAdicSq_bool k (List.mem_range.mpr hk))

theorem twoAdicGen_pow_step : ∀ (k m : Nat), m ≤ k → k ≤ 32 →
    pow (twoAdicGenerator k) (2 ^ (k - m)) = twoAdicGenerator m
  | k, m, hmk, hk => by
    by_cases heq : k = m
    · subst heq
      rw [Nat.sub_self, Nat.pow_zero, pow_one,
        canonicalize_of_canonical_gl (twoAdicGen_canonical k)]
    · have hsucc : k = (k - 1) + 1 := by omega
      have hsub : k - m = 1 + ((k - 1) - m) := by omega
      rw [show 2 ^ (k - m) = 2 * 2 ^ ((k - 1) - m) by
        rw [hsub, Nat.pow_add, Nat.pow_one]]
      rw [pow_mul, show pow (twoAdicGenerator k) 2 = sqr (twoAdicGenerator k) by
        rw [show (2 : Nat) = 1 + 1 from rfl, pow_succ, pow_one,
          mul_canonicalize_left, sqr]]
      have hsq : sqr (twoAdicGenerator k) = twoAdicGenerator (k - 1) := by
        rw [hsucc]; exact twoAdicGen_sq (k - 1) (by omega)
      rw [hsq]
      exact twoAdicGen_pow_step (k - 1) m (by omega) (by omega)
termination_by k => k

theorem twoAdicGen_pow_half (k : Nat) (hk1 : 1 ≤ k) (hk32 : k ≤ 32) :
    pow (twoAdicGenerator k) (2 ^ (k - 1)) = neg one := by
  have h := twoAdicGen_pow_step k 1 hk1 hk32
  rwa [twoAdicGen_one] at h

theorem twoAdicGen_pow_order (k : Nat) (hk : k ≤ 32) :
    pow (twoAdicGenerator k) (2 ^ k) = one := by
  have h := twoAdicGen_pow_step k 0 (Nat.zero_le k) hk
  rw [Nat.sub_zero, twoAdicGen_zero] at h
  exact h

theorem twoAdicGen_ne_zero (k : Nat) (hk : k ≤ 32) : (twoAdicGenerator k).toNat ≠ 0 := by
  intro hz
  have h := twoAdicGen_pow_order k hk
  have hpos : 2 ^ k = 2 ^ k - 1 + 1 := by have := Nat.two_pow_pos k; omega
  rw [hpos, pow_succ] at h
  have ht := congrArg Goldilocks.toNat h
  rw [toNat_mul, hz, Nat.mul_zero, Nat.zero_mod, toNat_one] at ht
  omega

/-- Primitive `2^k`-th root of unity predicate. -/
def IsPrimTwoAdicRoot (k : Nat) (ω : Goldilocks) : Prop :=
  ω.Canonical ∧ pow ω (2 ^ k) = one ∧
    ∀ d : Nat, 0 < d → d < 2 ^ k → pow ω d ≠ one

theorem IsPrimTwoAdicRoot.ne_zero {k : Nat} {ω : Goldilocks} (h : IsPrimTwoAdicRoot k ω) :
    ω.toNat ≠ 0 := by
  intro hz
  have h1 := h.2.1
  have hpos : 2 ^ k = (2 ^ k - 1) + 1 := by have := Nat.two_pow_pos k; omega
  rw [hpos, pow_succ] at h1
  have ht := congrArg Goldilocks.toNat h1
  rw [toNat_mul, hz, Nat.mul_zero, Nat.zero_mod, toNat_one] at ht
  omega

theorem IsPrimTwoAdicRoot.pow_half {k : Nat} {ω : Goldilocks}
    (h : IsPrimTwoAdicRoot k ω) (hk : 1 ≤ k) :
    pow ω (2 ^ (k - 1)) = neg one := by
  have hsq : mul (pow ω (2 ^ (k - 1))) (pow ω (2 ^ (k - 1))) = one := by
    rw [← pow_add, show 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k by
      rw [← Nat.two_mul, show (2 : Nat) = 2 ^ 1 from rfl, ← Nat.pow_add,
        show 1 + (k - 1) = k by omega]]
    exact h.2.1
  have hdiff : mul (sub (pow ω (2 ^ (k - 1))) one) (add (pow ω (2 ^ (k - 1))) one) = zero := by
    rw [sub_mul, mul_add, mul_add, mul_one, one_mul,
      show mul one one = one by rw [one_mul, canonicalize_of_canonical_gl canonical_one],
      canonicalize_of_canonical_gl (canonical_pow _ _), hsq,
      sub_eq_add_neg,
      show neg (add (pow ω (2 ^ (k - 1))) one) =
        add (neg (pow ω (2 ^ (k - 1)))) (neg one) from
        eq_of_toNat_eq (canonical_neg _) (canonical_add _ _) (by
          rw [toNat_neg, toNat_add, toNat_add, toNat_neg, toNat_neg]
          have h1 := toNat_lt (pow ω (2 ^ (k - 1))); have h2 := toNat_lt one
          dsimp only [modulus, goldilocksMod] at h1 h2 ⊢; omega),
      add_comm (neg (pow ω (2 ^ (k - 1)))) (neg one), add_shuffle4, add_neg_cancel,
      add_neg_cancel, zero_add, canonicalize_of_canonical_gl canonical_zero]
  have hz : (sub (pow ω (2 ^ (k - 1))) one).toNat = 0 ∨
      (add (pow ω (2 ^ (k - 1))) one).toNat = 0 :=
    (mul_eq_zero_iff _ _).mp (by rw [hdiff]; rfl)
  rcases hz with h1 | h2
  · exfalso
    have heq : pow ω (2 ^ (k - 1)) = one := by
      have hs : sub (pow ω (2 ^ (k - 1))) one = zero :=
        eq_of_toNat_eq (canonical_sub _ _) canonical_zero h1
      calc pow ω (2 ^ (k - 1))
        _ = (pow ω (2 ^ (k - 1))).canonicalize :=
            (canonicalize_of_canonical_gl (canonical_pow _ _)).symm
        _ = add (sub (pow ω (2 ^ (k - 1))) one) one := (add_sub_cancel _ _).symm
        _ = add zero one := by rw [hs]
        _ = one := by rw [zero_add, canonicalize_of_canonical_gl canonical_one]
    have hlt : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
    exact h.2.2 (2 ^ (k - 1)) (Nat.two_pow_pos (k - 1)) hlt heq
  · have hs : add (pow ω (2 ^ (k - 1))) one = zero :=
      eq_of_toNat_eq (canonical_add _ _) canonical_zero h2
    calc pow ω (2 ^ (k - 1))
      _ = (pow ω (2 ^ (k - 1))).canonicalize :=
          (canonicalize_of_canonical_gl (canonical_pow _ _)).symm
      _ = add (pow ω (2 ^ (k - 1))) zero := (add_zero _).symm
      _ = add (pow ω (2 ^ (k - 1))) (add one (neg one)) := by rw [add_neg_cancel]
      _ = add (add (pow ω (2 ^ (k - 1))) one) (neg one) := (add_assoc _ _ _).symm
      _ = add zero (neg one) := by rw [hs]
      _ = neg one := by rw [zero_add, canonicalize_of_canonical_gl (canonical_neg one)]

private theorem dvd_two_pow_le {m k : Nat} (hdvd : m ∣ 2 ^ k) (hlt : m < 2 ^ k) (hk : 1 ≤ k) :
    m ∣ 2 ^ (k - 1) := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    simp only [Nat.add_sub_cancel]
    have h2 : m ∣ 2 * 2 ^ k := by rw [← Nat.pow_succ'] ; exact hdvd
    by_cases he : m % 2 = 0
    · obtain ⟨q, hq⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
      rw [hq] at h2 hlt
      have hqd : q ∣ 2 ^ k := by
        rcases h2 with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [Nat.mul_assoc] at hc
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hc
      by_cases hk0 : k = 0
      · subst hk0
        have hq0 : q = 0 := by omega
        subst hq0
        have := Nat.eq_zero_of_zero_dvd hqd
        omega
      · have hqlt : q < 2 ^ k := by rw [Nat.pow_succ'] at hlt; omega
        have hqsub : q ∣ 2 ^ (k - 1) := ih hqd hqlt (by omega)
        rw [hq, show k = (k - 1) + 1 by omega, Nat.pow_succ']
        exact Nat.mul_dvd_mul_left 2 hqsub
    · have hcop : Nat.Coprime m 2 := by
        rw [Nat.Coprime, Nat.gcd_comm]
        have := Nat.gcd_rec 2 m
        rw [show m % 2 = 1 by omega] at this
        simpa using this
      have hm1 : m ∣ 1 := by
        clear ih hlt hk
        induction k with
        | zero => simpa only [Nat.pow_zero, Nat.mul_one] using hcop.dvd_of_dvd_mul_left h2
        | succ k ihk =>
          exact ihk (hcop.dvd_of_dvd_mul_left h2) (by
            have h' : m ∣ 2 ^ (k + 1) := hcop.dvd_of_dvd_mul_left h2
            rwa [Nat.pow_succ'] at h')
      rw [Nat.dvd_one.mp hm1]
      exact Nat.one_dvd _

/-- Exact multiplicative order theorem for every `twoAdicGenerator k` with `k ≤ 32`. -/
theorem twoAdicGen_order (k : Nat) (hk : k ≤ 32) :
    ∀ d : Nat, 0 < d → d < 2 ^ k → pow (twoAdicGenerator k) d ≠ one := by
  intro d hd0 hdlt hd1
  by_cases hk0 : k = 0
  · subst hk0; omega
  · have hhalf_neg := twoAdicGen_pow_half k (by omega) hk
    have hpow_gcd : ∀ x y : Nat, pow (twoAdicGenerator k) x = one →
        pow (twoAdicGenerator k) y = one → pow (twoAdicGenerator k) (Nat.gcd x y) = one := by
      intro x y hx hy
      induction x, y using Nat.gcd.induction with
      | H0 y => rw [Nat.gcd_zero_left]; exact hy
      | H1 x y _ ih =>
        rw [Nat.gcd_rec]
        apply ih _ hx
        have hdm := Nat.div_add_mod y x
        have hy' : pow (twoAdicGenerator k) (x * (y / x) + y % x) = one := by rw [hdm]; exact hy
        rw [pow_add, pow_mul, hx, one_pow, one_mul,
          canonicalize_of_canonical_gl (canonical_pow _ _)] at hy'
        exact hy'
    have hg1 := hpow_gcd d (2 ^ k) hd1 (twoAdicGen_pow_order k hk)
    have hgle : Nat.gcd d (2 ^ k) ≤ d := Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d (2 ^ k))
    have hgdvd : Nat.gcd d (2 ^ k) ∣ 2 ^ (k - 1) :=
      dvd_two_pow_le (Nat.gcd_dvd_right d (2 ^ k)) (by omega) (by omega)
    rcases hgdvd with ⟨c, hc⟩
    have hhalf1 : pow (twoAdicGenerator k) (2 ^ (k - 1)) = one := by
      rw [hc, pow_mul, hg1, one_pow]
    rw [hhalf_neg] at hhalf1
    have ht := congrArg Goldilocks.toNat hhalf1
    rw [toNat_neg, toNat_one] at ht
    dsimp only [modulus, goldilocksMod] at ht
    omega

theorem isPrimTwoAdicRoot_twoAdicGen (k : Nat) (hk : k ≤ 32) :
    IsPrimTwoAdicRoot k (twoAdicGenerator k) :=
  ⟨twoAdicGen_canonical k, twoAdicGen_pow_order k hk, twoAdicGen_order k hk⟩

theorem isPrimTwoAdicRoot_inv {k : Nat} {ω : Goldilocks} (h : IsPrimTwoAdicRoot k ω) :
    IsPrimTwoAdicRoot k (inv ω) := by
  have hinv1 : inv one = one := eq_of_toNat_eq (canonical_inv one) canonical_one
    (by rw [toNat_inv, toNat_one, Nat.one_pow]; decide)
  refine ⟨canonical_inv ω, ?_, ?_⟩
  · rw [pow_inv_eq, h.2.1, hinv1]
  · intro d hd0 hdlt hd1
    rw [pow_inv_eq] at hd1
    have h1 := congrArg inv hd1
    rw [inv_inv, canonicalize_of_canonical_gl (canonical_pow ω d), hinv1] at h1
    exact h.2.2 d hd0 hdlt h1

theorem isPrimTwoAdicRoot_invTwoAdicGen (k : Nat) (hk : k ≤ 32) :
    IsPrimTwoAdicRoot k (invTwoAdicGenerator k) :=
  isPrimTwoAdicRoot_inv (isPrimTwoAdicRoot_twoAdicGen k hk)

theorem mul_inv_eq_inv_mul (a b : Goldilocks) : mul (inv a) (inv b) = inv (mul a b) := by
  by_cases ha : a.toNat = 0
  · have haz : a.canonicalize = zero :=
      eq_of_toNat_eq (canonical_canonicalize a) canonical_zero (by rw [toNat_canonicalize, ha]; rfl)
    rw [← inv_canonicalize a, haz, inv_zero, zero_mul]
    have hmz : (mul a b).toNat = 0 := (mul_eq_zero_iff a b).mpr (Or.inl ha)
    have hcz : (mul a b).canonicalize = zero :=
      eq_of_toNat_eq (canonical_canonicalize _) canonical_zero (by rw [toNat_canonicalize, hmz]; rfl)
    rw [← inv_canonicalize (mul a b), hcz, inv_zero]
  · by_cases hb : b.toNat = 0
    · have hbz : b.canonicalize = zero :=
        eq_of_toNat_eq (canonical_canonicalize b) canonical_zero (by rw [toNat_canonicalize, hb]; rfl)
      rw [← inv_canonicalize b, hbz, inv_zero, mul_zero]
      have hmz : (mul a b).toNat = 0 := (mul_eq_zero_iff a b).mpr (Or.inr hb)
      have hcz : (mul a b).canonicalize = zero :=
        eq_of_toNat_eq (canonical_canonicalize _) canonical_zero (by rw [toNat_canonicalize, hmz]; rfl)
      rw [← inv_canonicalize (mul a b), hcz, inv_zero]
    · have hab : (mul a b).toNat ≠ 0 := fun h => by
        rcases (mul_eq_zero_iff a b).mp h with h1 | h2
        · exact ha h1
        · exact hb h2
      have hprod : mul (mul a b) (mul (inv a) (inv b)) = one := by
        calc mul (mul a b) (mul (inv a) (inv b))
          _ = mul (mul a (inv a)) (mul b (inv b)) := by
              rw [mul_assoc, ← mul_assoc b (inv a), mul_comm b (inv a),
                mul_assoc (inv a) b, ← mul_assoc]
          _ = mul one one := by rw [mul_inv_cancel ha, mul_inv_cancel hb]
          _ = one := by rw [one_mul, canonicalize_of_canonical_gl canonical_one]
      calc mul (inv a) (inv b)
        _ = (mul (inv a) (inv b)).canonicalize := (canonicalize_of_canonical_gl (canonical_mul _ _)).symm
        _ = mul one (mul (inv a) (inv b)) := (one_mul _).symm
        _ = mul (mul (inv (mul a b)) (mul a b)) (mul (inv a) (inv b)) := by rw [inv_mul_cancel hab]
        _ = mul (inv (mul a b)) (mul (mul a b) (mul (inv a) (inv b))) := mul_assoc _ _ _
        _ = mul (inv (mul a b)) one := by rw [hprod]
        _ = inv (mul a b) := by rw [mul_one, canonicalize_of_canonical_gl (canonical_inv _)]

theorem invTwoAdicGen_sq (k : Nat) (hk : k < 32) :
    sqr (invTwoAdicGenerator (k + 1)) = invTwoAdicGenerator k := by
  unfold invTwoAdicGenerator
  rw [← twoAdicGen_sq k hk, sqr, sqr, mul_inv_eq_inv_mul]

private def stageRoot (inverse : Bool) (k : Nat) : Goldilocks :=
  if inverse then invTwoAdicGenerator k else twoAdicGenerator k

private theorem stageRoot_isPrim (inverse : Bool) (k : Nat) (hk : k ≤ 32) :
    IsPrimTwoAdicRoot k (stageRoot inverse k) := by
  unfold stageRoot
  cases inverse
  · exact isPrimTwoAdicRoot_twoAdicGen k hk
  · exact isPrimTwoAdicRoot_invTwoAdicGen k hk

private theorem stageRoot_sq (inverse : Bool) (k : Nat) (hk : k < 32) :
    sqr (stageRoot inverse (k + 1)) = stageRoot inverse k := by
  unfold stageRoot
  cases inverse
  · exact twoAdicGen_sq k hk
  · exact invTwoAdicGen_sq k hk

private theorem stageRoot_pow_step (inverse : Bool) : ∀ (k m : Nat), m ≤ k → k ≤ 32 →
    pow (stageRoot inverse k) (2 ^ (k - m)) = stageRoot inverse m
  | k, m, hmk, hk => by
    by_cases heq : k = m
    · subst heq
      rw [Nat.sub_self, Nat.pow_zero, pow_one,
        canonicalize_of_canonical_gl (stageRoot_isPrim inverse k hk).1]
    · have hsucc : k = (k - 1) + 1 := by omega
      have hsub : k - m = 1 + ((k - 1) - m) := by omega
      rw [show 2 ^ (k - m) = 2 * 2 ^ ((k - 1) - m) by rw [hsub, Nat.pow_add, Nat.pow_one],
        pow_mul,
        show pow (stageRoot inverse k) 2 = sqr (stageRoot inverse k) by
          rw [show (2 : Nat) = 1 + 1 from rfl, pow_succ, pow_one, mul_canonicalize_left, sqr],
        show sqr (stageRoot inverse k) = stageRoot inverse (k - 1) by
          rw [hsucc]; exact stageRoot_sq inverse (k - 1) (by omega)]
      exact stageRoot_pow_step inverse (k - 1) m (by omega) (by omega)
termination_by k => k

/-! ## 3. Bit-Reversal Bijection, Involution & In-Place Array Spec -/

private theorem bitRevLoop_step (k x acc : Nat) :
    bitRevLoop (k + 1) x acc = bitRevLoop k (x / 2) (acc * 2 + x % 2) := by
  rw [bitRevLoop]
  have h1 : x >>> 1 = x / 2 := Nat.shiftRight_eq_div_pow x 1
  have h2 : x &&& 1 = x % 2 := by
    rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h3 : (acc <<< 1) ||| (x % 2) = acc * 2 + x % 2 := by
    have hlt : x % 2 < 2 := Nat.mod_lt x (by decide)
    have hsh : acc <<< 1 = acc * 2 := Nat.shiftLeft_eq acc 1
    rw [hsh]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or, show acc * 2 = 2 ^ 1 * acc + 0 by rw [Nat.mul_comm]; omega]
    conv => rhs; rw [show 2 ^ 1 * acc + 0 + x % 2 = 2 ^ 1 * acc + x % 2 by omega]
    rw [Nat.testBit_two_pow_mul_add acc (by decide : 0 < 2 ^ 1),
      Nat.testBit_two_pow_mul_add acc hlt]
    by_cases hj : j < 1
    · have hj0 : j = 0 := by omega
      subst hj0
      rw [ite_eq_left (by decide), ite_eq_left (by decide), Nat.zero_testBit, Bool.false_or]
    · rw [ite_eq_right hj, ite_eq_right hj]
      have h0 : (x % 2).testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (by
          rw [show (2 : Nat) = 2 ^ 1 from rfl]; exact Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h0, Bool.or_false]
  rw [h1, h2, h3]

private theorem bitRevLoop_lt : ∀ (k x acc m : Nat),
    acc < 2 ^ m → bitRevLoop k x acc < 2 ^ (m + k)
  | 0, _, acc, m, hacc => by unfold bitRevLoop; simpa only [Nat.add_zero] using hacc
  | k + 1, x, acc, m, hacc => by
    rw [bitRevLoop_step]
    have hlt : acc * 2 + x % 2 < 2 ^ (m + 1) := by
      have hm := Nat.mod_lt x (by decide : 0 < 2)
      rw [Nat.pow_succ]; omega
    have h := bitRevLoop_lt k (x / 2) (acc * 2 + x % 2) (m + 1) hlt
    rwa [show m + 1 + k = m + (k + 1) by omega] at h

theorem bitRev_lt (logN i : Nat) : bitRev logN i < 2 ^ logN := by
  unfold bitRev
  have h := bitRevLoop_lt logN i 0 0 (by decide)
  rwa [Nat.zero_add] at h

private theorem bitRevLoop_eq : ∀ (k x acc : Nat),
    bitRevLoop k x acc = acc * 2 ^ k + bitRevLoop k x 0
  | 0, _, acc => by unfold bitRevLoop; simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  | k + 1, x, acc => by
    rw [bitRevLoop_step, bitRevLoop_step,
      bitRevLoop_eq k (x / 2) (acc * 2 + x % 2),
      bitRevLoop_eq k (x / 2) (0 * 2 + x % 2),
      Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc,
      show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ'], Nat.add_assoc]

theorem bitRev_even (m b : Nat) : bitRev (m + 1) (2 * b) = bitRev m b := by
  unfold bitRev
  rw [bitRevLoop_step, show (2 * b) / 2 = b by omega, show (2 * b) % 2 = 0 by omega,
    Nat.zero_mul, Nat.zero_add]

theorem bitRev_odd (m b : Nat) : bitRev (m + 1) (2 * b + 1) = bitRev m b + 2 ^ m := by
  unfold bitRev
  rw [bitRevLoop_step, show (2 * b + 1) / 2 = b by omega, show (2 * b + 1) % 2 = 1 by omega,
    Nat.zero_mul, Nat.zero_add, bitRevLoop_eq m b 1, Nat.one_mul, Nat.add_comm]

theorem testBit_bitRev : ∀ (logN i j : Nat),
    (bitRev logN i).testBit j = if j < logN then i.testBit (logN - 1 - j) else false
  | 0, i, j => by
    unfold bitRev bitRevLoop
    rw [ite_eq_right (by omega), Nat.zero_testBit]
  | m + 1, i, j => by
    have hsplit : i = 2 * (i / 2) + i % 2 := by omega
    have hmod := Nat.mod_lt i (by decide : 0 < 2)
    have hbr : bitRev (m + 1) i = bitRev m (i / 2) + (i % 2) * 2 ^ m := by
      conv => lhs; rw [hsplit]
      by_cases h0 : i % 2 = 0
      · rw [h0, Nat.add_zero, Nat.zero_mul, Nat.add_zero]; exact bitRev_even m (i / 2)
      · have h1 : i % 2 = 1 := by omega
        rw [h1, Nat.one_mul]; exact bitRev_odd m (i / 2)
    rw [hbr, Nat.mul_comm (i % 2), Nat.add_comm,
      Nat.testBit_two_pow_mul_add (i % 2) (bitRev_lt m (i / 2))]
    by_cases hj : j < m
    · rw [ite_eq_left hj, ite_eq_left (by omega : j < m + 1), testBit_bitRev m (i / 2) j,
        ite_eq_left hj, show m + 1 - 1 - j = (m - 1 - j) + 1 by omega, Nat.testBit_succ]
    · rw [ite_eq_right hj]
      by_cases hjm : j = m
      · subst hjm
        rw [ite_eq_left (by omega : j < j + 1), show j + 1 - 1 - j = 0 by omega,
          Nat.sub_self, Nat.testBit_zero, Nat.testBit_zero]
        by_cases h0 : i % 2 = 0 <;> simp [h0]
      · rw [ite_eq_right (by omega : ¬ j < m + 1)]
        have hjge : 1 ≤ j - m := by omega
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hmod
          (by rw [show (2 : Nat) = 2 ^ 1 from rfl]; exact Nat.pow_le_pow_right (by decide) hjge))

theorem bitRev_bitRev (logN i : Nat) (hi : i < 2 ^ logN) :
    bitRev logN (bitRev logN i) = i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bitRev]
  by_cases hj : j < logN
  · rw [ite_eq_left hj, testBit_bitRev, ite_eq_left (by omega),
      show logN - 1 - (logN - 1 - j) = j by omega]
  · rw [ite_eq_right hj]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem bitRev_inj (logN i j : Nat) (hi : i < 2 ^ logN) (hj : j < 2 ^ logN)
    (h : bitRev logN i = bitRev logN j) : i = j := by
  have := congrArg (bitRev logN) h
  rwa [bitRev_bitRev logN i hi, bitRev_bitRev logN j hj] at this

private theorem getD_eq_getElem (a : Array Goldilocks) (i : Nat) (h : i < a.size) :
    a.getD i zero = a[i]'h := by
  simp only [Array.getD, h, ↓reduceDIte]; rfl

private theorem getD_set_self (a : Array Goldilocks) (i : Nat) (v : Goldilocks) (h : i < a.size) :
    (a.set i v h).getD i zero = v := by
  rw [getD_eq_getElem _ _ (by rw [Array.size_set]; exact h), Array.getElem_set_self]

private theorem getD_set_ne (a : Array Goldilocks) (i j : Nat) (v : Goldilocks)
    (h : i < a.size) (hj : j < a.size) (hne : i ≠ j) :
    (a.set i v h).getD j zero = a.getD j zero := by
  rw [getD_eq_getElem _ _ (by rw [Array.size_set]; exact hj),
    getD_eq_getElem _ _ hj, Array.getElem_set_ne h hj hne]

private theorem bitRevSwapLoop_getD (logN : Nat) (orig : Array Goldilocks)
    (_horig : orig.size = 2 ^ logN) :
    ∀ (i : Nat) (a : Array Goldilocks) (hsz : a.size = 2 ^ logN),
      (∀ k, k < 2 ^ logN →
        a.getD k zero =
          if k < i ∨ bitRev logN k < i then orig.getD (bitRev logN k) zero
          else orig.getD k zero) →
      ∀ k, k < 2 ^ logN →
        (bitRevSwapLoop logN (2 ^ logN) i a hsz).val.getD k zero =
          orig.getD (bitRev logN k) zero := by
  intro i
  induction hrem : 2 ^ logN - i generalizing i with
  | zero =>
    intro a hsz hinv k hk
    rw [bitRevSwapLoop, dite_eq_right (by omega), hinv k hk, ite_eq_left (Or.inl (by omega))]
  | succ rem ih =>
    intro a hsz hinv k hk
    have hi : i < 2 ^ logN := by omega
    rw [bitRevSwapLoop, dite_eq_left hi]
    dsimp only
    let j := bitRev logN i
    have hjlt : j < 2 ^ logN := bitRev_lt logN i
    have hji : bitRev logN j = i := bitRev_bitRev logN i hi
    by_cases hswap : i < j ∧ j < 2 ^ logN
    · rw [dite_eq_left hswap]
      apply ih (i + 1) (by omega) _ _ _ k hk
      intro m hm
      have hmi := hinv m hm
      have hget_i : a[i]'(by omega) = orig.getD i zero := by
        rw [← getD_eq_getElem a _ (by omega), hinv i hi, ite_eq_right (by omega)]
      have hget_j : a[j]'(by omega) = orig.getD j zero := by
        rw [← getD_eq_getElem a _ (by omega), hinv j hjlt,
          ite_eq_right (by rw [hji]; omega)]
      by_cases hmeq_i : m = i
      · subst hmeq_i
        rw [getD_set_ne _ j m _ (by rw [Array.size_set]; omega) (by rw [Array.size_set]; omega) (by omega),
          getD_set_self, ite_eq_left (Or.inl (by omega)), hget_j]
      · by_cases hmeq_j : m = j
        · subst hmeq_j
          rw [getD_set_self, ite_eq_left (Or.inr (by rw [hji]; omega)), hji, hget_i]
        · rw [getD_set_ne _ j m _ (by rw [Array.size_set]; omega) (by rw [Array.size_set]; omega) (by omega),
            getD_set_ne _ i m _ (by omega) (by omega) (by omega), hmi]
          have hbm_ne_i : bitRev logN m ≠ i := fun h => hmeq_j (by
            have := congrArg (bitRev logN) h; rw [bitRev_bitRev logN m hm] at this; exact this)
          simp only [show (m < i + 1 ∨ bitRev logN m < i + 1) ↔ (m < i ∨ bitRev logN m < i) by omega]
    · rw [dite_eq_right hswap]
      apply ih (i + 1) (by omega) _ _ _ k hk
      intro m hm
      have hmi := hinv m hm
      by_cases hcond_new : m < i + 1 ∨ bitRev logN m < i + 1
      · rw [ite_eq_left hcond_new]
        by_cases hcond_old : m < i ∨ bitRev logN m < i
        · rw [hmi, ite_eq_left hcond_old]
        · have hjle : j ≤ i := by omega
          by_cases hmeq_i : m = i
          · subst hmeq_i
            by_cases hjeq : bitRev logN m = m
            · rw [hmi, ite_eq_right hcond_old, hjeq]
            · exfalso; exact hcond_old (Or.inr (by omega))
          · have hbmeq : bitRev logN m = i := by omega
            have hmj : m = j := by
              have := congrArg (bitRev logN) hbmeq
              rw [bitRev_bitRev logN m hm] at this; exact this
            by_cases hjeq : j = i
            · rw [hmj, hjeq] at hmeq_i; exact absurd rfl hmeq_i
            · exfalso; exact hcond_old (Or.inl (by omega))
      · rw [ite_eq_right hcond_new, hmi, ite_eq_right (by omega)]

private theorem bitRevSwapLoop_spec (logN : Nat) (orig : Array Goldilocks)
    (horig : orig.size = 2 ^ logN)
    (i : Nat) (a : Array Goldilocks) (hsz : a.size = 2 ^ logN)
    (hinv : ∀ k (hk : k < 2 ^ logN),
      a[k]'(by rw [hsz]; exact hk) =
        if k < i ∨ bitRev logN k < i then
          orig[bitRev logN k]'(by rw [horig]; exact bitRev_lt logN k)
        else orig[k]'(by rw [horig]; exact hk))
    (k : Nat) (hk : k < 2 ^ logN) :
    (bitRevSwapLoop logN (2 ^ logN) i a hsz).val[k]'(by
      rw [(bitRevSwapLoop logN (2 ^ logN) i a hsz).property]; exact hk) =
      orig[bitRev logN k]'(by rw [horig]; exact bitRev_lt logN k) := by
  have h := bitRevSwapLoop_getD logN orig horig i a hsz (fun m hm => by
    rw [getD_eq_getElem a _ (by rw [hsz]; exact hm), hinv m hm]
    split
    · exact (getD_eq_getElem orig _ (by rw [horig]; exact bitRev_lt logN m)).symm
    · exact (getD_eq_getElem orig _ (by rw [horig]; exact hm)).symm) k hk
  rwa [getD_eq_getElem _ _ (by rw [(bitRevSwapLoop logN (2 ^ logN) i a hsz).property]; exact hk),
    getD_eq_getElem orig _ (by rw [horig]; exact bitRev_lt logN k)] at h

theorem bitRevPermute_size (logN : Nat) (a : Array Goldilocks) :
    (bitRevPermute logN a).size = a.size := by
  unfold bitRevPermute
  split
  · rename_i h; rw [(bitRevSwapLoop logN (2 ^ logN) 0 a h).property, h]
  · rfl

theorem bitRevPermute_get (logN : Nat) (a : Array Goldilocks) (hsz : a.size = 2 ^ logN)
    (k : Nat) (hk : k < 2 ^ logN) :
    (bitRevPermute logN a)[k]'(by rw [bitRevPermute_size, hsz]; exact hk) =
      a[bitRev logN k]'(by rw [hsz]; exact bitRev_lt logN k) := by
  have h := bitRevSwapLoop_getD logN a hsz 0 a hsz (fun m hm => by
    rw [ite_eq_right (by omega)]) k hk
  have heq : bitRevPermute logN a = (bitRevSwapLoop logN (2 ^ logN) 0 a hsz).val := by
    unfold bitRevPermute; rw [dite_eq_left hsz]
  rw [← getD_eq_getElem _ _ (by rw [bitRevPermute_size, hsz]; exact hk),
    ← getD_eq_getElem a _ (by rw [hsz]; exact bitRev_lt logN k), heq, h]

theorem bitRevPermute_bitRevPermute (logN : Nat) (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    bitRevPermute logN (bitRevPermute logN a) = a := by
  apply Array.ext
  · rw [bitRevPermute_size, bitRevPermute_size]
  · intro k hk1 hk2
    have hk : k < 2 ^ logN := by rwa [hsz] at hk2
    rw [bitRevPermute_get logN _ (by rw [bitRevPermute_size, hsz]) k hk,
      bitRevPermute_get logN a hsz (bitRev logN k) (bitRev_lt logN k)]
    simp only [bitRev_bitRev logN k hk]

/-! ## 4. `fieldSum`, Array Loop Specs & Orthogonality -/

theorem canonical_fieldSum : ∀ (n : Nat) (f : Nat → Goldilocks), (fieldSum n f).Canonical
  | 0, _ => canonical_zero
  | _ + 1, _ => canonical_add _ _

theorem fieldSum_congr {n : Nat} {f g : Nat → Goldilocks} (h : ∀ i, i < n → f i = g i) :
    fieldSum n f = fieldSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold fieldSum
    rw [ih (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]

theorem fieldSum_zero : ∀ n : Nat, fieldSum n (fun _ => zero) = zero
  | 0 => rfl
  | n + 1 => by
    unfold fieldSum
    rw [fieldSum_zero n, zero_add, canonicalize_of_canonical_gl canonical_zero]

theorem fieldSum_add : ∀ (n : Nat) (f g : Nat → Goldilocks),
    fieldSum n (fun i => add (f i) (g i)) = add (fieldSum n f) (fieldSum n g)
  | 0, _, _ => by unfold fieldSum; rw [zero_add, canonicalize_of_canonical_gl canonical_zero]
  | n + 1, f, g => by
    unfold fieldSum
    rw [fieldSum_add n f g, add_shuffle4]

theorem fieldSum_sub : ∀ (n : Nat) (f g : Nat → Goldilocks),
    fieldSum n (fun i => sub (f i) (g i)) = sub (fieldSum n f) (fieldSum n g)
  | 0, _, _ => by rw [fieldSum, fieldSum, fieldSum, sub_self]
  | n + 1, f, g => by
    rw [fieldSum, fieldSum, fieldSum, fieldSum_sub n f g,
      sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      show neg (add (fieldSum n g) (g n)) = add (neg (fieldSum n g)) (neg (g n)) from
        eq_of_toNat_eq (canonical_neg _) (canonical_add _ _) (by
          rw [toNat_neg, toNat_add, toNat_add, toNat_neg, toNat_neg]
          have h1 := toNat_lt (fieldSum n g); have h2 := toNat_lt (g n)
          dsimp only [modulus, goldilocksMod] at h1 h2 ⊢; omega),
      add_shuffle4]

theorem fieldSum_mul_left : ∀ (n : Nat) (c : Goldilocks) (f : Nat → Goldilocks),
    fieldSum n (fun i => mul c (f i)) = mul c (fieldSum n f)
  | 0, c, _ => by unfold fieldSum; rw [mul_zero]
  | n + 1, c, f => by
    unfold fieldSum
    rw [fieldSum_mul_left n c f, mul_add]

theorem fieldSum_mul_right (n : Nat) (c : Goldilocks) (f : Nat → Goldilocks) :
    fieldSum n (fun i => mul (f i) c) = mul (fieldSum n f) c := by
  rw [fieldSum_congr (fun i _ => mul_comm (f i) c), fieldSum_mul_left, mul_comm]

theorem fieldSum_swap (m n : Nat) (f : Nat → Nat → Goldilocks) :
    fieldSum m (fun i => fieldSum n (fun j => f i j)) =
      fieldSum n (fun j => fieldSum m (fun i => f i j)) := by
  induction n with
  | zero => simp only [fieldSum]; exact fieldSum_zero m
  | succ n ih =>
    simp only [fieldSum]
    rw [fieldSum_add, ih]

theorem fieldSum_split_even_odd : ∀ (m : Nat) (f : Nat → Goldilocks),
    fieldSum (2 * m) f =
      add (fieldSum m fun i => f (2 * i)) (fieldSum m fun i => f (2 * i + 1))
  | 0, _ => by rw [show 2 * 0 = 0 from rfl, fieldSum, fieldSum, fieldSum, zero_add,
      canonicalize_of_canonical_gl canonical_zero]
  | m + 1, f => by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, fieldSum, fieldSum,
      fieldSum, fieldSum, fieldSum_split_even_odd m f, add_assoc]
    exact (add_shuffle4 _ _ _ _).symm

theorem fieldSum_add_split (m n : Nat) (f : Nat → Goldilocks) :
    fieldSum (m + n) f = add (fieldSum m f) (fieldSum n fun i => f (m + i)) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, fieldSum, add_zero, canonicalize_of_canonical_gl (canonical_fieldSum _ _)]
  | succ n ih =>
    rw [Nat.add_succ, fieldSum, fieldSum, ih, add_assoc]

theorem fieldSum_ite_eq (n j : Nat) (hj : j < n) (f : Nat → Goldilocks) :
    fieldSum n (fun i => if i = j then f i else zero) = (f j).canonicalize := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fieldSum]
    by_cases hjn : j = n
    · subst hjn
      have h0 : fieldSum j (fun i => if i = j then f i else zero) = zero := by
        rw [fieldSum_congr (fun i hi => ite_eq_right (by omega : i ≠ j)), fieldSum_zero]
      rw [h0, ite_eq_left rfl, zero_add]
    · rw [ite_eq_right (by omega : n ≠ j), add_zero,
        canonicalize_of_canonical_gl (canonical_fieldSum _ _), ih (by omega)]

theorem fieldSum_ones : ∀ n : Nat, fieldSum n (fun _ => one) = ofNat n
  | 0 => rfl
  | n + 1 => by
    unfold fieldSum
    rw [fieldSum_ones n]
    apply eq_of_toNat_eq (canonical_add _ _) (canonical_ofNat _)
    rw [toNat_add, toNat_ofNat, toNat_one, toNat_ofNat, Nat.add_mod, Nat.mod_mod,
      ← Nat.add_mod]

theorem fieldSum_geom (n : Nat) (r : Goldilocks) (hr : pow r n = one) :
    fieldSum n (fun k => pow r k) = if r.canonicalize = one then ofNat n else zero := by
  by_cases h1 : r.canonicalize = one
  · rw [ite_eq_left h1]
    rw [fieldSum_congr (fun k _ => by
      have : pow r k = pow r.canonicalize k :=
        eq_of_toNat_eq (canonical_pow _ _) (canonical_pow _ _)
          (by rw [toNat_pow, toNat_pow, toNat_canonicalize])
      rw [this, h1, one_pow])]
    exact fieldSum_ones n
  · rw [ite_eq_right h1]
    have htelescope : ∀ m : Nat,
        mul (sub r one) (fieldSum m fun k => pow r k) = sub (pow r m) one := by
      intro m
      induction m with
      | zero => unfold fieldSum; rw [mul_zero, pow_zero, sub_self]
      | succ m ih =>
        unfold fieldSum
        rw [mul_add, ih, sub_mul, one_mul, canonicalize_of_canonical_gl (canonical_pow r m),
          mul_comm r (pow r m), ← pow_succ, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          add_comm (pow r (m + 1)) (neg (pow r m)), add_shuffle4, add_neg_cancel, zero_add,
          canonicalize_of_canonical_gl (canonical_add _ _), add_comm (neg one)]
    have ht := htelescope n
    rw [hr, sub_self] at ht
    have hne : (sub r one).toNat ≠ 0 := by
      intro hz
      have hsub0 : sub r one = zero := eq_of_toNat_eq (canonical_sub _ _) canonical_zero hz
      apply h1
      calc r.canonicalize
        _ = add (sub r one) one := (add_sub_cancel r one).symm
        _ = add zero one := by rw [hsub0]
        _ = one := by rw [zero_add, canonicalize_of_canonical_gl canonical_one]
    have hz : (fieldSum n fun k => pow r k).toNat = 0 :=
      (mul_eq_zero_iff (sub r one) _).mp (by rw [ht]; rfl) |>.resolve_left hne
    exact eq_of_toNat_eq (canonical_fieldSum _ _) canonical_zero hz

theorem fieldSum_orthogonality {logN : Nat} {ω : Goldilocks} (hω : IsPrimTwoAdicRoot logN ω)
    (i j : Nat) (hi : i < 2 ^ logN) (hj : j < 2 ^ logN) :
    fieldSum (2 ^ logN) (fun k => mul (pow ω (i * k)) (pow (inv ω) (j * k))) =
      if i = j then ofNat (2 ^ logN) else zero := by
  let r := mul (pow ω i) (pow (inv ω) j)
  have hrew : fieldSum (2 ^ logN) (fun k => mul (pow ω (i * k)) (pow (inv ω) (j * k))) =
      fieldSum (2 ^ logN) (fun k => pow r k) :=
    fieldSum_congr (fun k _ => by dsimp only [r]; rw [mul_pow, ← pow_mul, ← pow_mul])
  rw [hrew]
  have hrn : pow r (2 ^ logN) = one := by
    dsimp only [r]
    rw [mul_pow, ← pow_mul, Nat.mul_comm i, pow_mul, hω.2.1, one_pow,
      ← pow_mul, Nat.mul_comm j, pow_mul, (isPrimTwoAdicRoot_inv hω).2.1, one_pow,
      one_mul, canonicalize_of_canonical_gl canonical_one]
  rw [fieldSum_geom (2 ^ logN) r hrn]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left]
    rw [show r = one from pow_inv_mul ω hω.ne_zero i,
      canonicalize_of_canonical_gl canonical_one]
  · rw [ite_eq_right hij, ite_eq_right]
    intro hr1
    have hr1' : r = one := by
      rwa [canonicalize_of_canonical_gl (canonical_mul _ _)] at hr1
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : pow (inv ω) (j - i) = one := by
        have h1 : mul (pow ω i) (pow (inv ω) (i + (j - i))) = one := by
          rw [show i + (j - i) = j by omega]; exact hr1'
        rw [pow_add, ← mul_assoc, pow_inv_mul ω hω.ne_zero i, one_mul,
          canonicalize_of_canonical_gl (canonical_pow _ _)] at h1
        exact h1
      exact (isPrimTwoAdicRoot_inv hω).2.2 (j - i) (by omega) (by omega) hpow
    · have hpow : pow ω (i - j) = one := by
        have h1 : mul (pow ω (j + (i - j))) (pow (inv ω) j) = one := by
          rw [show j + (i - j) = i by omega]; exact hr1'
        rw [pow_add, mul_comm (pow ω j), mul_assoc, pow_inv_mul ω hω.ne_zero j, mul_one,
          canonicalize_of_canonical_gl (canonical_pow _ _)] at h1
        exact h1
      exact hω.2.2 (i - j) (by omega) (by omega) hpow

private theorem mapArrLoop_getD (f : Goldilocks → Goldilocks) (n : Nat) (orig : Array Goldilocks)
    (_ho : orig.size = n) :
    ∀ (i : Nat) (cur : Array Goldilocks) (hc : cur.size = n),
      (∀ k, k < n →
        cur.getD k zero = if k < i then f (orig.getD k zero) else orig.getD k zero) →
      ∀ k, k < n →
        (mapArrLoop f n i cur hc).val.getD k zero = f (orig.getD k zero) := by
  intro i
  induction hrem : n - i generalizing i with
  | zero =>
    intro cur hc hinv k hk
    rw [mapArrLoop, dite_eq_right (by omega), hinv k hk, ite_eq_left (by omega)]
  | succ rem ih =>
    intro cur hc hinv k hk
    have hi : i < n := by omega
    rw [mapArrLoop, dite_eq_left hi]
    apply ih (i + 1) (by omega) _ _ _ k hk
    intro m hm
    have hgi : cur[i]'(by omega) = orig.getD i zero := by
      rw [← getD_eq_getElem cur _ (by omega), hinv i hi, ite_eq_right (by omega)]
    by_cases hmi : m = i
    · subst hmi
      rw [getD_set_self, ite_eq_left (by omega), hgi]
    · rw [getD_set_ne _ i m _ (by omega) (by omega) (by omega), hinv m hm]
      simp only [show (m < i + 1) ↔ (m < i) by omega]

private theorem mapArrLoop_get (f : Goldilocks → Goldilocks) (n : Nat) (orig : Array Goldilocks)
    (ho : orig.size = n) (i : Nat) (cur : Array Goldilocks) (hc : cur.size = n)
    (hinv : ∀ k (hk : k < n),
      cur[k]'(by rw [hc]; exact hk) =
        if k < i then f (orig[k]'(by rw [ho]; exact hk))
        else orig[k]'(by rw [ho]; exact hk))
    (k : Nat) (hk : k < n) :
    (mapArrLoop f n i cur hc).val[k]'(by rw [(mapArrLoop f n i cur hc).property]; exact hk) =
      f (orig[k]'(by rw [ho]; exact hk)) := by
  have h := mapArrLoop_getD f n orig ho i cur hc (fun m hm => by
    rw [getD_eq_getElem cur _ (by rw [hc]; exact hm), hinv m hm]
    split <;> exact (getD_eq_getElem orig _ (by rw [ho]; exact hm)).symm ▸ rfl) k hk
  rwa [getD_eq_getElem _ _ (by rw [(mapArrLoop f n i cur hc).property]; exact hk),
    getD_eq_getElem orig _ (by rw [ho]; exact hk)] at h

theorem scaleArr_size (s : Goldilocks) (a : Array Goldilocks) : (scaleArr s a).size = a.size :=
  (mapArrLoop (mul s) a.size 0 a rfl).property

theorem scaleArr_get (s : Goldilocks) (a : Array Goldilocks) (k : Nat) (hk : k < a.size) :
    (scaleArr s a)[k]'(by rw [scaleArr_size]; exact hk) = mul s (a[k]'hk) :=
  mapArrLoop_get (mul s) a.size a rfl 0 a rfl (fun _ _ => by rw [ite_eq_right (by omega)]) k hk

theorem canonicalizeArr_size (a : Array Goldilocks) : (canonicalizeArr a).size = a.size :=
  (mapArrLoop Goldilocks.canonicalize a.size 0 a rfl).property

theorem canonicalizeArr_get (a : Array Goldilocks) (k : Nat) (hk : k < a.size) :
    (canonicalizeArr a)[k]'(by rw [canonicalizeArr_size]; exact hk) = (a[k]'hk).canonicalize :=
  mapArrLoop_get Goldilocks.canonicalize a.size a rfl 0 a rfl
    (fun _ _ => by rw [ite_eq_right (by omega)]) k hk

private theorem cosetScaleLoop_getD (shift : Goldilocks) (n : Nat) (orig : Array Goldilocks)
    (_ho : orig.size = n) :
    ∀ (i : Nat) (curPow : Goldilocks) (cur : Array Goldilocks) (hc : cur.size = n),
      curPow = pow shift i →
      (∀ k, k < n →
        cur.getD k zero =
          if k < i then mul (orig.getD k zero) (pow shift k) else orig.getD k zero) →
      ∀ k, k < n →
        (cosetScaleLoop shift n i curPow cur hc).val.getD k zero =
          mul (orig.getD k zero) (pow shift k) := by
  intro i
  induction hrem : n - i generalizing i with
  | zero =>
    intro curPow cur hc _ hinv k hk
    rw [cosetScaleLoop, dite_eq_right (by omega), hinv k hk, ite_eq_left (by omega)]
  | succ rem ih =>
    intro curPow cur hc hp hinv k hk
    have hi : i < n := by omega
    rw [cosetScaleLoop, dite_eq_left hi]
    apply ih (i + 1) (by omega) (mul curPow shift) _ _ (by rw [hp, pow_succ]) _ k hk
    intro m hm
    have hgi : cur[i]'(by omega) = orig.getD i zero := by
      rw [← getD_eq_getElem cur _ (by omega), hinv i hi, ite_eq_right (by omega)]
    by_cases hmi : m = i
    · subst hmi
      rw [getD_set_self, ite_eq_left (by omega), hgi, hp]
    · rw [getD_set_ne _ i m _ (by omega) (by omega) (by omega), hinv m hm]
      simp only [show (m < i + 1) ↔ (m < i) by omega]

theorem cosetScale_size (shift : Goldilocks) (a : Array Goldilocks) :
    (cosetScale shift a).size = a.size :=
  (cosetScaleLoop shift a.size 0 one a rfl).property

theorem cosetScale_get (shift : Goldilocks) (a : Array Goldilocks) (k : Nat) (hk : k < a.size) :
    (cosetScale shift a)[k]'(by rw [cosetScale_size]; exact hk) = mul (a[k]'hk) (pow shift k) := by
  have h := cosetScaleLoop_getD shift a.size a rfl 0 one a rfl (pow_zero shift).symm
    (fun _ _ => by rw [ite_eq_right (by omega)]) k hk
  rwa [getD_eq_getElem _ _ (by rw [(cosetScaleLoop shift a.size 0 one a rfl).property]; exact hk),
    getD_eq_getElem a _ hk] at h

/-- Core DFT inversion theorem: `n⁻¹ · DFT_{ω⁻¹}(DFT_ω(a)) = canonicalizeArr a`. -/
theorem dftEval_inv_dftEval {logN : Nat} {ω : Goldilocks} (hω : IsPrimTwoAdicRoot logN ω)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    scaleArr (invTwoPow logN) (dftEval (inv ω) (dftEval ω a)) = canonicalizeArr a := by
  apply Array.ext
  · rw [scaleArr_size, canonicalizeArr_size]; simp only [dftEval, Array.size_ofFn]
  · intro j hj1 hj2
    have hj : j < 2 ^ logN := by rw [canonicalizeArr_size, hsz] at hj2; exact hj2
    rw [scaleArr_get _ _ j (by simp only [dftEval, Array.size_ofFn, hsz]; exact hj),
      canonicalizeArr_get _ j (by rw [hsz]; exact hj)]
    simp only [dftEval, polyEval, Array.size_ofFn, hsz, Array.getElem_ofFn]
    have hget : ∀ k (hk : k < 2 ^ logN),
        (Array.ofFn fun (k : Fin a.size) =>
          fieldSum (2 ^ logN) fun i => mul (a.getD i zero) (pow (pow ω k.val) i)).getD k zero =
        fieldSum (2 ^ logN) fun i => mul (a.getD i zero) (pow ω (k * i)) := by
      intro k hk
      rw [getD_eq_getElem _ _ (by simp only [Array.size_ofFn, hsz]; exact hk),
        Array.getElem_ofFn]
      exact fieldSum_congr fun i _ => by rw [← pow_mul]
    have hstep1 : fieldSum (2 ^ logN) (fun k =>
        mul ((Array.ofFn fun (k : Fin a.size) =>
          fieldSum (2 ^ logN) fun i => mul (a.getD i zero) (pow (pow ω k.val) i)).getD k zero)
          (pow (pow (inv ω) j) k)) =
        fieldSum (2 ^ logN) (fun k =>
          fieldSum (2 ^ logN) fun i =>
            mul (a.getD i zero) (mul (pow ω (i * k)) (pow (inv ω) (j * k)))) := by
      apply fieldSum_congr; intro k hk
      rw [hget k hk, ← pow_mul, ← fieldSum_mul_right]
      apply fieldSum_congr; intro i _
      rw [mul_assoc, Nat.mul_comm k i]
    conv => lhs; arg 2; rw [hstep1]
    rw [fieldSum_swap]
    have hstep2 : fieldSum (2 ^ logN) (fun i =>
        fieldSum (2 ^ logN) fun k =>
          mul (a.getD i zero) (mul (pow ω (i * k)) (pow (inv ω) (j * k)))) =
        fieldSum (2 ^ logN) (fun i =>
          if i = j then mul (a.getD i zero) (ofNat (2 ^ logN)) else zero) := by
      apply fieldSum_congr; intro i hi
      rw [fieldSum_mul_left, fieldSum_orthogonality hω i j hi hj]
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left hij]
      · rw [ite_eq_right hij, ite_eq_right hij, mul_zero]
    rw [hstep2,
      fieldSum_ite_eq (2 ^ logN) j hj (fun i => mul (a.getD i zero) (ofNat (2 ^ logN))),
      canonicalize_of_canonical_gl (canonical_mul _ _),
      mul_comm (invTwoPow logN), mul_assoc, twoPow_mul_invTwoPow, mul_one,
      getD_eq_getElem a _ (by rw [hsz]; exact hj)]

/-! ## 5. Radix-2 DIT Correctness (`nttDit_eq_dft`, `nttDitNoBitRev_eq_dft_bitRev`) -/

private theorem ditInner_getD (n start half : Nat) (wLen : Goldilocks)
    (orig : Array Goldilocks) (_ho : orig.size = n) (hb : start + 2 * half ≤ n) :
    ∀ (j : Nat) (w : Goldilocks) (cur : Array Goldilocks) (hc : cur.size = n),
      j ≤ half →
      w = pow wLen j →
      (∀ k, k < n →
        cur.getD k zero =
          if start ≤ k ∧ k < start + j then
            let jj := k - start
            add (orig.getD (start + jj) zero)
                (mul (orig.getD (start + jj + half) zero) (pow wLen jj))
          else if start + half ≤ k ∧ k < start + half + j then
            let jj := k - (start + half)
            sub (orig.getD (start + jj) zero)
                (mul (orig.getD (start + jj + half) zero) (pow wLen jj))
          else orig.getD k zero) →
      ∀ k, k < n →
        (ditInner n start half j w wLen cur hc hb).val.getD k zero =
          if start ≤ k ∧ k < start + half then
            let jj := k - start
            add (orig.getD (start + jj) zero)
                (mul (orig.getD (start + jj + half) zero) (pow wLen jj))
          else if start + half ≤ k ∧ k < start + 2 * half then
            let jj := k - (start + half)
            sub (orig.getD (start + jj) zero)
                (mul (orig.getD (start + jj + half) zero) (pow wLen jj))
          else orig.getD k zero := by
  intro j
  induction hrem : half - j generalizing j with
  | zero =>
    intro w cur hc hjle _ hinv k hk
    have hj : j = half := by omega
    rw [ditInner, dite_eq_right (by omega), hinv k hk, hj,
      show start + half + half = start + 2 * half by omega]
  | succ rem ih =>
    intro w cur hc _ hw hinv k hk
    have hj : j < half := by omega
    rw [ditInner, dite_eq_left hj]
    apply ih (j + 1) (by omega) (mul w wLen) _ _ (by omega) (by rw [hw, pow_succ]) _ k hk
    intro m hm
    have hi0 : cur[start + j]'(by omega) = orig.getD (start + j) zero := by
      rw [← getD_eq_getElem cur _ (by omega), hinv (start + j) (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    have hi1 : cur[start + j + half]'(by omega) = orig.getD (start + j + half) zero := by
      rw [← getD_eq_getElem cur _ (by omega), hinv (start + j + half) (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases hm0 : m = start + j
    · subst hm0
      rw [getD_set_ne _ (start + j + half) _ _ (by rw [Array.size_set]; omega) (by rw [Array.size_set]; omega) (by omega),
        getD_set_self, ite_eq_left (by omega), hi0, hi1, hw]
      simp only [show start + j - start = j by omega]
    · by_cases hm1 : m = start + j + half
      · subst hm1
        rw [getD_set_self, ite_eq_right (by omega), ite_eq_left (by omega), hi0, hi1, hw]
        simp only [show start + j + half - (start + half) = j by omega]
      · rw [getD_set_ne _ (start + j + half) m _ (by rw [Array.size_set]; omega) (by rw [Array.size_set]; omega) (by omega),
          getD_set_ne _ (start + j) m _ (by omega) (by omega) (by omega), hinv m hm]
        simp only [show (start ≤ m ∧ m < start + (j + 1)) ↔ (start ≤ m ∧ m < start + j) by omega,
          show (start + half ≤ m ∧ m < start + half + (j + 1)) ↔
            (start + half ≤ m ∧ m < start + half + j) by omega]

private theorem ditBlockLoop_getD (n half : Nat) (wLen : Goldilocks)
    (orig : Array Goldilocks) (_ho : orig.size = n) (hhalf : 0 < half) (hdvd : 2 * half ∣ n) :
    ∀ (start : Nat) (cur : Array Goldilocks) (hc : cur.size = n),
      2 * half ∣ start →
      (∀ k, k < n →
        cur.getD k zero =
          if k < start then
            let blk := k / (2 * half) * (2 * half)
            let off := k % (2 * half)
            if off < half then
              add (orig.getD (blk + off) zero)
                  (mul (orig.getD (blk + off + half) zero) (pow wLen off))
            else
              let j := off - half
              sub (orig.getD (blk + j) zero)
                  (mul (orig.getD (blk + j + half) zero) (pow wLen j))
          else orig.getD k zero) →
      ∀ k, k < n →
        (ditBlockLoop n start half wLen cur hc hhalf).val.getD k zero =
          let blk := k / (2 * half) * (2 * half)
          let off := k % (2 * half)
          if off < half then
            add (orig.getD (blk + off) zero)
                (mul (orig.getD (blk + off + half) zero) (pow wLen off))
          else
            let j := off - half
            sub (orig.getD (blk + j) zero)
                (mul (orig.getD (blk + j + half) zero) (pow wLen j)) := by
  intro start
  induction hrem : n - start using Nat.strongRecOn generalizing start with
  | ind rem ih =>
    intro cur hc hsdvd hinv k hk
    by_cases hb : start + 2 * half ≤ n
    · rw [ditBlockLoop, dite_eq_left hb]
      have hdin := ditInner_getD n start half wLen cur hc hb 0 one cur hc (Nat.zero_le _)
        (pow_zero wLen).symm (fun _ _ => by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      apply ih (n - (start + 2 * half)) (by omega) (start + 2 * half) rfl _ _
        (Nat.dvd_add hsdvd (Nat.dvd_refl _)) _ k hk
      intro m hm
      rw [hdin m hm]
      by_cases hm1 : start ≤ m ∧ m < start + half
      · rw [ite_eq_left hm1, ite_eq_left (by omega : m < start + 2 * half)]
        rcases hsdvd with ⟨q, hq⟩
        have hblk : m / (2 * half) * (2 * half) = start := by
          rw [show m = 2 * half * q + (m - start) by omega,
            Nat.mul_add_div (by omega : 0 < 2 * half),
            Nat.div_eq_of_lt (by omega : m - start < 2 * half), Nat.add_zero, Nat.mul_comm, ← hq]
        have hoff : m % (2 * half) = m - start := by
          rw [show m = 2 * half * q + (m - start) by omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        dsimp only
        rw [hblk, hoff, ite_eq_left (by omega),
          hinv (start + (m - start)) (by omega), hinv (start + (m - start) + half) (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
      · by_cases hm2 : start + half ≤ m ∧ m < start + 2 * half
        · rw [ite_eq_right hm1, ite_eq_left hm2, ite_eq_left (by omega : m < start + 2 * half)]
          rcases hsdvd with ⟨q, hq⟩
          have hblk : m / (2 * half) * (2 * half) = start := by
            rw [show m = 2 * half * q + (m - start) by omega,
              Nat.mul_add_div (by omega : 0 < 2 * half),
              Nat.div_eq_of_lt (by omega : m - start < 2 * half), Nat.add_zero, Nat.mul_comm, ← hq]
          have hoff : m % (2 * half) = m - start := by
            rw [show m = 2 * half * q + (m - start) by omega,
              Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
          dsimp only
          rw [hblk, hoff, ite_eq_right (by omega),
            show m - start - half = m - (start + half) by omega,
            hinv (start + (m - (start + half))) (by omega),
            hinv (start + (m - (start + half)) + half) (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]
        · rw [ite_eq_right hm1, ite_eq_right hm2, hinv m hm]
          by_cases hlt : m < start
          · rw [ite_eq_left hlt, ite_eq_left (by omega : m < start + 2 * half)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ m < start + 2 * half)]
    · by_cases hge : n ≤ start
      · rw [ditBlockLoop, dite_eq_right hb, hinv k hk, ite_eq_left (by omega)]
      · exfalso
        rcases hdvd with ⟨qn, hqn⟩
        rcases hsdvd with ⟨qs, hqs⟩
        have hlt : qs < qn := Nat.lt_of_not_ge fun hge' =>
          by have := Nat.mul_le_mul_left (2 * half) hge'; omega
        have hle := Nat.mul_le_mul_left (2 * half) (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hle; omega

private theorem blk_bound {n half k : Nat} (_hhalf : 0 < half) (hdvd : 2 * half ∣ n) (hk : k < n) :
    k / (2 * half) * (2 * half) + 2 * half ≤ n := by
  rcases hdvd with ⟨q, hq⟩
  have hlt : k / (2 * half) < q := by
    have hdm := Nat.div_add_mod k (2 * half)
    exact Nat.lt_of_not_ge fun hge => by
      have h1 : 2 * half * q ≤ k / (2 * half) * (2 * half) := by
        rw [Nat.mul_comm (k / (2 * half))]; exact Nat.mul_le_mul_left _ hge
      have h2 : 2 * half * (k / (2 * half)) = k / (2 * half) * (2 * half) := Nat.mul_comm _ _
      omega
  rw [hq, Nat.mul_comm (k / (2 * half)), ← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)

private theorem neg_fieldSum (m : Nat) (f : Nat → Goldilocks) :
    neg (fieldSum m f) = fieldSum m (fun t => neg (f t)) := by
  induction m with
  | zero =>
    unfold fieldSum
    exact eq_of_toNat_eq (canonical_neg _) canonical_zero
      (by rw [toNat_neg, toNat_zero, Nat.sub_zero, Nat.mod_self])
  | succ m ihm =>
    unfold fieldSum
    rw [← ihm]
    exact eq_of_toNat_eq (canonical_neg _) (canonical_add _ _) (by
      rw [toNat_neg, toNat_add, toNat_add, toNat_neg, toNat_neg]
      have h1 := toNat_lt (fieldSum m f)
      have h2 := toNat_lt (f m)
      have hp : 0 < modulus := by dsimp only [modulus, goldilocksMod]; decide
      generalize (fieldSum m f).toNat = x at h1 ⊢
      generalize (f m).toNat = y at h2 ⊢
      generalize modulus = p at hp h1 h2 ⊢
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · subst hx hy; simp only [Nat.add_zero, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
      · subst hx
        rw [Nat.zero_add, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt h2,
          Nat.mod_eq_of_lt (by omega : p - y < p), Nat.mod_eq_of_lt (by omega : p - y < p)]
      · subst hy
        rw [Nat.add_zero, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt h1,
          Nat.mod_eq_of_lt (by omega : p - x < p), Nat.mod_eq_of_lt (by omega : p - x < p)]
      · rw [Nat.mod_eq_of_lt (by omega : p - x < p), Nat.mod_eq_of_lt (by omega : p - y < p)]
        by_cases hsum : x + y < p
        · rw [Nat.mod_eq_of_lt hsum,
            show (p - x) + (p - y) = p + (p - (x + y)) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : p - (x + y) < p)]
        · have hge : p ≤ x + y := Nat.le_of_not_lt hsum
          rw [Nat.mod_eq_sub_mod hge,
            Nat.mod_eq_of_lt (by omega : x + y - p < p),
            show (p - x) + (p - y) = p - (x + y - p) by omega])

private theorem ditStageLoop_spec (logN : Nat) (hlog : logN ≤ 32) (inverse : Bool)
    (orig : Array Goldilocks) (_horig : orig.size = 2 ^ logN) :
    ∀ (s : Nat) (cur : Array Goldilocks) (hc : cur.size = 2 ^ logN),
      s ≤ logN →
      (∀ (b off : Nat), b < 2 ^ (logN - s) → off < 2 ^ s →
        (cur.getD (b * 2 ^ s + off) zero).canonicalize =
          fieldSum (2 ^ s) fun t =>
            mul (orig.getD (b * 2 ^ s + bitRev s t) zero)
                (pow (stageRoot inverse s) (t * off))) →
      ∀ k, k < 2 ^ logN →
        ((ditStageLoop logN s inverse cur hc).val.getD k zero).canonicalize =
          fieldSum (2 ^ logN) fun t =>
            mul (orig.getD (bitRev logN t) zero)
                (pow (stageRoot inverse logN) (t * k)) := by
  intro s
  induction hrem : logN - s generalizing s with
  | zero =>
    intro cur hc hs hinv k hk
    rw [ditStageLoop, dite_eq_right (by omega)]
    have heq : s = logN := by omega
    subst heq
    have h := hinv 0 k (by decide) hk
    simpa only [Nat.zero_mul, Nat.zero_add] using h
  | succ rem ih =>
    intro cur hc hs hinv k hk
    have hslt : s < logN := by omega
    rw [ditStageLoop, dite_eq_left hslt]
    have hdvd : 2 * 2 ^ s ∣ 2 ^ logN :=
      ⟨2 ^ (logN - s - 1), by rw [← Nat.pow_succ', ← Nat.pow_add, show s + 1 + (logN - s - 1) = logN by omega]⟩
    have hblkSpec := ditBlockLoop_getD (2 ^ logN) (2 ^ s) (stageRoot inverse (s + 1))
      cur hc (Nat.two_pow_pos s) hdvd 0 cur hc (Nat.dvd_zero _)
      (fun _ _ => by rw [ite_eq_right (by omega)])
    apply ih (s + 1) (by omega) _ _ (by omega) _ k hk
    intro b' off' hb' hoff'
    have hlen : 2 * 2 ^ s = 2 ^ (s + 1) := Nat.pow_succ'.symm
    have hidx_lt : b' * 2 ^ (s + 1) + off' < 2 ^ logN := by
      have h1 : b' * 2 ^ (s + 1) + off' < (b' + 1) * 2 ^ (s + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (b' + 1) * 2 ^ (s + 1) ≤ 2 ^ (logN - (s + 1)) * 2 ^ (s + 1) :=
        Nat.mul_le_mul_right _ (by rw [show logN - (s + 1) = rem by omega]; exact hb')
      rw [← Nat.pow_add, show logN - (s + 1) + (s + 1) = logN by omega] at h2
      omega
    rw [show (ditBlockLoop (2 ^ logN) 0 (2 ^ s)
        (if inverse then Goldilocks.inv (twoAdicGenerator (s + 1)) else twoAdicGenerator (s + 1))
        cur hc (Nat.two_pow_pos s)) =
      ditBlockLoop (2 ^ logN) 0 (2 ^ s) (stageRoot inverse (s + 1)) cur hc (Nat.two_pow_pos s)
      from rfl, hblkSpec (b' * 2 ^ (s + 1) + off') hidx_lt]
    dsimp only
    have hblk_eq : (b' * 2 ^ (s + 1) + off') / (2 * 2 ^ s) * (2 * 2 ^ s) = b' * 2 ^ (s + 1) := by
      rw [hlen, Nat.mul_comm b', Nat.mul_add_div (Nat.two_pow_pos (s + 1)),
        Nat.div_eq_of_lt hoff', Nat.add_zero, Nat.mul_comm]
    have hoff_eq : (b' * 2 ^ (s + 1) + off') % (2 * 2 ^ s) = off' := by
      rw [hlen, Nat.mul_comm b', Nat.mul_add_mod, Nat.mod_eq_of_lt hoff']
    rw [hblk_eq, hoff_eq]
    let wLen := stageRoot inverse (s + 1)
    have hw_prim : IsPrimTwoAdicRoot (s + 1) wLen := stageRoot_isPrim inverse (s + 1) (by omega)
    have hw_sq : sqr wLen = stageRoot inverse s := stageRoot_sq inverse s (by omega)
    have hw_half : pow wLen (2 ^ s) = neg one := by
      simpa only [Nat.add_sub_cancel] using hw_prim.pow_half (by omega)
    have hpow2 : ∀ e : Nat, pow (stageRoot inverse s) e = pow wLen (2 * e) := fun e => by
      rw [← hw_sq, show sqr wLen = pow wLen 2 by
        rw [show (2 : Nat) = 1 + 1 from rfl, pow_succ, pow_one, mul_canonicalize_left, sqr],
        ← pow_mul]
    have hstep_pow : 2 ^ (rem + 1) = 2 * 2 ^ rem := Nat.pow_succ'
    have hb2_lt : 2 * b' < 2 ^ (rem + 1) := by omega
    have hb21_lt : 2 * b' + 1 < 2 ^ (rem + 1) := by omega
    have hbase : 2 * b' * 2 ^ s = b' * 2 ^ (s + 1) := by rw [Nat.pow_succ']; ac_rfl
    have heven (j : Nat) (hj : j < 2 ^ s) :
        (cur.getD (b' * 2 ^ (s + 1) + j) zero).canonicalize =
          fieldSum (2 ^ s) fun t =>
            mul (orig.getD (b' * 2 ^ (s + 1) + bitRev (s + 1) (2 * t)) zero)
                (pow wLen (2 * t * j)) := by
      have h := hinv (2 * b') j hb2_lt hj
      rw [show b' * 2 ^ (s + 1) + j = 2 * b' * 2 ^ s + j by rw [hbase], h]
      apply fieldSum_congr; intro t _
      rw [hpow2 (t * j), show 2 * (t * j) = 2 * t * j by rw [Nat.mul_assoc], hbase, bitRev_even]
    have hodd (j : Nat) (hj : j < 2 ^ s) :
        mul (cur.getD (b' * 2 ^ (s + 1) + j + 2 ^ s) zero) (pow wLen j) =
          fieldSum (2 ^ s) fun t =>
            mul (orig.getD (b' * 2 ^ (s + 1) + bitRev (s + 1) (2 * t + 1)) zero)
                (pow wLen ((2 * t + 1) * j)) := by
      have h := hinv (2 * b' + 1) j hb21_lt hj
      have hidx1 : b' * 2 ^ (s + 1) + j + 2 ^ s = (2 * b' + 1) * 2 ^ s + j := by
        rw [Nat.add_mul, Nat.one_mul, hbase]; omega
      rw [← mul_canonicalize_left, hidx1, h, ← fieldSum_mul_right]
      apply fieldSum_congr; intro t _
      rw [mul_assoc, hpow2 (t * j), ← pow_add,
        show 2 * (t * j) + j = (2 * t + 1) * j by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]]
      have harg : (2 * b' + 1) * 2 ^ s + bitRev s t = b' * 2 ^ (s + 1) + bitRev (s + 1) (2 * t + 1) := by
        rw [Nat.add_mul, Nat.one_mul, hbase, bitRev_odd]; omega
      rw [harg]
    by_cases hj : off' < 2 ^ s
    · rw [ite_eq_left hj, canonicalize_of_canonical_gl (canonical_add _ _),
        ← add_canonicalize_left, heven off' hj, hodd off' hj,
        show 2 ^ (s + 1) = 2 * 2 ^ s from Nat.pow_succ', fieldSum_split_even_odd]
    · rw [ite_eq_right hj, canonicalize_of_canonical_gl (canonical_sub _ _),
        ← sub_canonicalize_left]
      let j := off' - 2 ^ s
      have hjlt : j < 2 ^ s := by rw [← hlen] at hoff'; omega
      have hoffEq : off' = j + 2 ^ s := by omega
      rw [heven j hjlt, hodd j hjlt, hoffEq,
        show 2 ^ (s + 1) = 2 * 2 ^ s from Nat.pow_succ', fieldSum_split_even_odd]
      have hev_eq : ∀ t : Nat, pow wLen (2 * t * (j + 2 ^ s)) = pow wLen (2 * t * j) := fun t => by
        rw [Nat.mul_add, pow_add, show 2 * t * 2 ^ s = 2 ^ (s + 1) * t by
          rw [Nat.pow_succ']; ac_rfl, pow_mul wLen (2 ^ (s + 1)) t, hw_prim.2.1, one_pow, mul_one,
          canonicalize_of_canonical_gl (canonical_pow _ _)]
      have hod_eq : ∀ t : Nat, pow wLen ((2 * t + 1) * (j + 2 ^ s)) =
          neg (pow wLen ((2 * t + 1) * j)) := fun t => by
        rw [Nat.mul_add, pow_add,
          show (2 * t + 1) * 2 ^ s = 2 ^ (s + 1) * t + 2 ^ s by
            rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ']; ac_rfl,
          pow_add, pow_mul wLen (2 ^ (s + 1)) t, hw_prim.2.1, one_pow, one_mul,
          canonicalize_of_canonical_gl (canonical_pow _ _), hw_half, mul_neg, mul_one,
          canonicalize_of_canonical_gl (canonical_pow _ _)]
      rw [sub_eq_add_neg]
      congr 1
      · apply fieldSum_congr; intro t _; rw [hev_eq t]
      · rw [neg_fieldSum]
        apply fieldSum_congr; intro t _; rw [hod_eq t, mul_neg]

private theorem ditStageLoop_canonical (logN s : Nat) (inverse : Bool)
    (cur : Array Goldilocks) (hc : cur.size = 2 ^ logN) (hslt : s < logN) :
    ∀ k, k < 2 ^ logN →
      ((ditStageLoop logN s inverse cur hc).val.getD k zero).Canonical := by
  induction hrem : logN - s generalizing s cur with
  | zero => omega
  | succ rem ih =>
    rw [ditStageLoop, dite_eq_left hslt]
    have hdvd : 2 * 2 ^ s ∣ 2 ^ logN :=
      ⟨2 ^ (logN - s - 1), by rw [← Nat.pow_succ', ← Nat.pow_add, show s + 1 + (logN - s - 1) = logN by omega]⟩
    by_cases hlast : s + 1 < logN
    · exact ih (s + 1) _ _ hlast (by omega)
    · rw [ditStageLoop, dite_eq_right (by omega)]
      intro k hk
      have hblk := ditBlockLoop_getD (2 ^ logN) (2 ^ s) (stageRoot inverse (s + 1))
        cur hc (Nat.two_pow_pos s) hdvd 0 cur hc (Nat.dvd_zero _)
        (fun _ _ => by rw [ite_eq_right (by omega)]) k hk
      change ((ditBlockLoop (2 ^ logN) 0 (2 ^ s) (stageRoot inverse (s + 1)) cur hc (Nat.two_pow_pos s)).val.getD k zero).Canonical
      rw [hblk]
      dsimp only
      split
      · exact canonical_add _ _
      · exact canonical_sub _ _

private theorem ditStageLoop_eq_dft (logN : Nat) (hlog : logN ≤ 32) (hpos : 0 < logN)
    (inverse : Bool) (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    (ditStageLoop logN 0 inverse a hsz).val =
      dftEval (stageRoot inverse logN) (bitRevPermute logN a) := by
  apply Array.ext
  · rw [(ditStageLoop logN 0 inverse a hsz).property]
    simp only [dftEval, Array.size_ofFn, bitRevPermute_size, hsz]
  · intro k hk1 hk2
    have hk : k < 2 ^ logN := by
      simp only [dftEval, Array.size_ofFn, bitRevPermute_size, hsz] at hk2; exact hk2
    rw [← getD_eq_getElem _ _ hk1]
    have hcan := ditStageLoop_canonical logN 0 inverse a hsz hpos k hk
    rw [← canonicalize_of_canonical_gl hcan,
      ditStageLoop_spec logN hlog inverse a hsz 0 a hsz (Nat.zero_le logN)
        (fun b off _ hoff => by
          have hoff0 : off = 0 := by simp only [Nat.pow_zero] at hoff; omega
          subst hoff0
          simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero, fieldSum, zero_add,
            bitRev, bitRevLoop, Nat.mul_zero, pow_zero, mul_one,
            canonicalize_of_canonical_gl (canonical_canonicalize _)])
        k hk]
    simp only [dftEval, polyEval, bitRevPermute_size, hsz, Array.getElem_ofFn]
    apply fieldSum_congr
    intro t ht
    rw [getD_eq_getElem _ _ (by rw [hsz]; exact bitRev_lt logN t),
      getD_eq_getElem _ _ (by rw [bitRevPermute_size, hsz]; exact ht),
      bitRevPermute_get logN a hsz t ht, ← pow_mul, Nat.mul_comm t k]

/-- **DIT without bit-reversal**: `nttDitNoBitRev` computes DFT of the bit-reversed input. -/
theorem nttDitNoBitRev_eq_dft_bitRev (logN : Nat) (hlog : logN ≤ 32) (inverse : Bool)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    nttDitNoBitRev logN inverse a =
      dftEval (if inverse then invTwoAdicGenerator logN else twoAdicGenerator logN)
        (bitRevPermute logN a) := by
  unfold nttDitNoBitRev
  rw [dite_eq_left hsz]
  by_cases h0 : logN = 0
  · subst h0
    rw [ite_eq_left rfl]
    apply Array.ext
    · rw [(canonicalizeOne (2 ^ 0) a hsz).property]
      simp only [dftEval, Array.size_ofFn, bitRevPermute_size, hsz]
    · intro k hk1 hk2
      have hk0 : k = 0 := by
        simp only [dftEval, Array.size_ofFn, bitRevPermute_size, hsz] at hk2; omega
      subst hk0
      rw [← getD_eq_getElem _ _ hk1]
      unfold canonicalizeOne
      rw [dite_eq_left (by decide : 0 < 2 ^ 0), getD_set_self]
      simp only [dftEval, polyEval, bitRevPermute_size, hsz, Array.getElem_ofFn,
        show (2 ^ 0 : Nat) = 1 from rfl, fieldSum, zero_add, pow_zero, mul_one]
      rw [getD_eq_getElem _ _ (by rw [bitRevPermute_size, hsz]; decide),
        bitRevPermute_get 0 a hsz 0 (by decide)]
      simp only [bitRev, bitRevLoop, canonicalize_of_canonical_gl (canonical_canonicalize _)]
  · rw [ite_eq_right h0]
    exact ditStageLoop_eq_dft logN hlog (by omega) inverse a hsz

/-- **Cooley-Tukey DIT correctness**: `nttDit logN a = dftEval (twoAdicGenerator logN) a`. -/
theorem nttDit_eq_dft (logN : Nat) (hlog : logN ≤ 32)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    nttDit logN a = dftEval (twoAdicGenerator logN) a := by
  have h1 := nttDitNoBitRev_eq_dft_bitRev logN hlog false (bitRevPermute logN a)
    (by rw [bitRevPermute_size, hsz])
  rw [bitRevPermute_bitRevPermute logN a hsz] at h1
  unfold nttDit
  rw [dite_eq_left hsz]
  by_cases h0 : logN = 0
  · subst h0
    rw [ite_eq_left rfl]
    unfold nttDitNoBitRev at h1
    rw [dite_eq_left (by rw [bitRevPermute_size, hsz]), ite_eq_left rfl] at h1
    have hbr : bitRevPermute 0 a = a := by
      apply Array.ext
      · exact bitRevPermute_size 0 a
      · intro k hk1 hk2
        have hk0 : k = 0 := by rw [hsz] at hk2; omega
        subst hk0
        rw [bitRevPermute_get 0 a hsz 0 (by decide)]; rfl
    simp only [hbr] at h1
    exact h1
  · rw [ite_eq_right h0]
    unfold nttDitNoBitRev at h1
    rw [dite_eq_left (by rw [bitRevPermute_size, hsz]), ite_eq_right h0] at h1
    have hbrEq : bitRevPermute logN a = (bitRevSwapLoop logN (2 ^ logN) 0 a hsz).val := by
      unfold bitRevPermute; rw [dite_eq_left hsz]
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    rw [← h1]
    simp only [hbrEq]

/-! ## 6. Radix-2 DIF Correctness (`nttDifBitRev_eq_bitRev_dft`, `nttDif_eq_dft`) -/

private theorem difInner_getD (n start half : Nat) (wLen : Goldilocks)
    (orig : Array Goldilocks) (_ho : orig.size = n) (hb : start + 2 * half ≤ n) :
    ∀ (j : Nat) (w : Goldilocks) (cur : Array Goldilocks) (hc : cur.size = n),
      j ≤ half →
      w = pow wLen j →
      (∀ k, k < n →
        cur.getD k zero =
          if start ≤ k ∧ k < start + j then
            let jj := k - start
            add (orig.getD (start + jj) zero) (orig.getD (start + jj + half) zero)
          else if start + half ≤ k ∧ k < start + half + j then
            let jj := k - (start + half)
            mul (sub (orig.getD (start + jj) zero) (orig.getD (start + jj + half) zero))
                (pow wLen jj)
          else orig.getD k zero) →
      ∀ k, k < n →
        (difInner n start half j w wLen cur hc hb).val.getD k zero =
          if start ≤ k ∧ k < start + half then
            let jj := k - start
            add (orig.getD (start + jj) zero) (orig.getD (start + jj + half) zero)
          else if start + half ≤ k ∧ k < start + 2 * half then
            let jj := k - (start + half)
            mul (sub (orig.getD (start + jj) zero) (orig.getD (start + jj + half) zero))
                (pow wLen jj)
          else orig.getD k zero := by
  intro j
  induction hrem : half - j generalizing j with
  | zero =>
    intro w cur hc hjle _ hinv k hk
    have hj : j = half := by omega
    rw [difInner, dite_eq_right (by omega), hinv k hk, hj,
      show start + half + half = start + 2 * half by omega]
  | succ rem ih =>
    intro w cur hc _ hw hinv k hk
    have hj : j < half := by omega
    rw [difInner, dite_eq_left hj]
    apply ih (j + 1) (by omega) (mul w wLen) _ _ (by omega) (by rw [hw, pow_succ]) _ k hk
    intro m hm
    have hi0 : cur[start + j]'(by omega) = orig.getD (start + j) zero := by
      rw [← getD_eq_getElem cur _ (by omega), hinv (start + j) (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    have hi1 : cur[start + j + half]'(by omega) = orig.getD (start + j + half) zero := by
      rw [← getD_eq_getElem cur _ (by omega), hinv (start + j + half) (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases hm0 : m = start + j
    · subst hm0
      rw [getD_set_ne _ (start + j + half) _ _ (by rw [Array.size_set]; omega) (by rw [Array.size_set]; omega) (by omega),
        getD_set_self, ite_eq_left (by omega), hi0, hi1]
      simp only [show start + j - start = j by omega]
    · by_cases hm1 : m = start + j + half
      · subst hm1
        rw [getD_set_self, ite_eq_right (by omega), ite_eq_left (by omega), hi0, hi1, hw]
        simp only [show start + j + half - (start + half) = j by omega]
      · rw [getD_set_ne _ (start + j + half) m _ (by rw [Array.size_set]; omega) (by rw [Array.size_set]; omega) (by omega),
          getD_set_ne _ (start + j) m _ (by omega) (by omega) (by omega), hinv m hm]
        simp only [show (start ≤ m ∧ m < start + (j + 1)) ↔ (start ≤ m ∧ m < start + j) by omega,
          show (start + half ≤ m ∧ m < start + half + (j + 1)) ↔
            (start + half ≤ m ∧ m < start + half + j) by omega]

private theorem difBlockLoop_getD (n half : Nat) (wLen : Goldilocks)
    (orig : Array Goldilocks) (_ho : orig.size = n) (hhalf : 0 < half) (hdvd : 2 * half ∣ n) :
    ∀ (start : Nat) (cur : Array Goldilocks) (hc : cur.size = n),
      2 * half ∣ start →
      (∀ k, k < n →
        cur.getD k zero =
          if k < start then
            let blk := k / (2 * half) * (2 * half)
            let off := k % (2 * half)
            if off < half then
              add (orig.getD (blk + off) zero) (orig.getD (blk + off + half) zero)
            else
              let j := off - half
              mul (sub (orig.getD (blk + j) zero) (orig.getD (blk + j + half) zero))
                  (pow wLen j)
          else orig.getD k zero) →
      ∀ k, k < n →
        (difBlockLoop n start half wLen cur hc hhalf).val.getD k zero =
          let blk := k / (2 * half) * (2 * half)
          let off := k % (2 * half)
          if off < half then
            add (orig.getD (blk + off) zero) (orig.getD (blk + off + half) zero)
          else
            let j := off - half
            mul (sub (orig.getD (blk + j) zero) (orig.getD (blk + j + half) zero))
                (pow wLen j) := by
  intro start
  induction hrem : n - start using Nat.strongRecOn generalizing start with
  | ind rem ih =>
    intro cur hc hsdvd hinv k hk
    by_cases hb : start + 2 * half ≤ n
    · rw [difBlockLoop, dite_eq_left hb]
      have hdin := difInner_getD n start half wLen cur hc hb 0 one cur hc (Nat.zero_le _)
        (pow_zero wLen).symm (fun _ _ => by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      apply ih (n - (start + 2 * half)) (by omega) (start + 2 * half) rfl _ _
        (Nat.dvd_add hsdvd (Nat.dvd_refl _)) _ k hk
      intro m hm
      rw [hdin m hm]
      by_cases hm1 : start ≤ m ∧ m < start + half
      · rw [ite_eq_left hm1, ite_eq_left (by omega : m < start + 2 * half)]
        rcases hsdvd with ⟨q, hq⟩
        have hblk : m / (2 * half) * (2 * half) = start := by
          rw [show m = 2 * half * q + (m - start) by omega,
            Nat.mul_add_div (by omega : 0 < 2 * half),
            Nat.div_eq_of_lt (by omega : m - start < 2 * half), Nat.add_zero, Nat.mul_comm, ← hq]
        have hoff : m % (2 * half) = m - start := by
          rw [show m = 2 * half * q + (m - start) by omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        dsimp only
        rw [hblk, hoff, ite_eq_left (by omega),
          hinv (start + (m - start)) (by omega), hinv (start + (m - start) + half) (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
      · by_cases hm2 : start + half ≤ m ∧ m < start + 2 * half
        · rw [ite_eq_right hm1, ite_eq_left hm2, ite_eq_left (by omega : m < start + 2 * half)]
          rcases hsdvd with ⟨q, hq⟩
          have hblk : m / (2 * half) * (2 * half) = start := by
            rw [show m = 2 * half * q + (m - start) by omega,
              Nat.mul_add_div (by omega : 0 < 2 * half),
              Nat.div_eq_of_lt (by omega : m - start < 2 * half), Nat.add_zero, Nat.mul_comm, ← hq]
          have hoff : m % (2 * half) = m - start := by
            rw [show m = 2 * half * q + (m - start) by omega,
              Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
          dsimp only
          rw [hblk, hoff, ite_eq_right (by omega),
            show m - start - half = m - (start + half) by omega,
            hinv (start + (m - (start + half))) (by omega),
            hinv (start + (m - (start + half)) + half) (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]
        · rw [ite_eq_right hm1, ite_eq_right hm2, hinv m hm]
          by_cases hlt : m < start
          · rw [ite_eq_left hlt, ite_eq_left (by omega : m < start + 2 * half)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ m < start + 2 * half)]
    · by_cases hge : n ≤ start
      · rw [difBlockLoop, dite_eq_right hb, hinv k hk, ite_eq_left (by omega)]
      · exfalso
        rcases hdvd with ⟨qn, hqn⟩
        rcases hsdvd with ⟨qs, hqs⟩
        have hlt : qs < qn := Nat.lt_of_not_ge fun hge' =>
          by have := Nat.mul_le_mul_left (2 * half) hge'; omega
        have hle := Nat.mul_le_mul_left (2 * half) (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hle; omega

private theorem difStageLoop_spec (logN : Nat) (hlog : logN ≤ 32) (inverse : Bool)
    (orig : Array Goldilocks) (_horig : orig.size = 2 ^ logN) :
    ∀ (rem : Nat) (cur : Array Goldilocks) (hc : cur.size = 2 ^ logN),
      rem ≤ logN →
      (let d := logN - rem
       ∀ (b t : Nat), b < 2 ^ d → t < 2 ^ rem →
         (cur.getD (b * 2 ^ rem + t) zero).canonicalize =
           fieldSum (2 ^ d) fun q =>
             mul (orig.getD (q * 2 ^ rem + t) zero)
                 (pow (stageRoot inverse logN) ((q * 2 ^ rem + t) * bitRev d b))) →
      ∀ k, k < 2 ^ logN →
        ((difStageLoop logN rem inverse cur hc).val.getD k zero).canonicalize =
          fieldSum (2 ^ logN) fun i =>
            mul (orig.getD i zero)
                (pow (stageRoot inverse logN) (i * bitRev logN k)) := by
  intro rem
  induction rem with
  | zero =>
    intro cur hc _ hinv k hk
    unfold difStageLoop
    have h := hinv k 0 (by rw [Nat.sub_zero]; exact hk) (by decide)
    simpa only [Nat.sub_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero] using h
  | succ m ih =>
    intro cur hc hmlt hinv k hk
    unfold difStageLoop
    have hdvd : 2 * 2 ^ m ∣ 2 ^ logN :=
      ⟨2 ^ (logN - (m + 1)), by rw [← Nat.pow_succ', ← Nat.pow_add, show m + 1 + (logN - (m + 1)) = logN by omega]⟩
    have hblkSpec := difBlockLoop_getD (2 ^ logN) (2 ^ m) (stageRoot inverse (m + 1))
      cur hc (Nat.two_pow_pos m) hdvd 0 cur hc (Nat.dvd_zero _)
      (fun _ _ => by rw [ite_eq_right (by omega)])
    apply ih _ _ (by omega) _ k hk
    dsimp only
    intro b' t' hb' ht'
    let d := logN - (m + 1)
    have hd1 : logN - m = d + 1 := by omega
    rw [hd1] at hb' ⊢
    let ω := stageRoot inverse logN
    have hω_prim : IsPrimTwoAdicRoot logN ω := stageRoot_isPrim inverse logN hlog
    have hwLen_eq : stageRoot inverse (m + 1) = pow ω (2 ^ d) := by
      have := stageRoot_pow_step inverse logN (m + 1) (by omega) hlog
      simpa only [show logN - (m + 1) = d from rfl] using this.symm
    have hhalf_eq : pow ω (2 ^ (logN - 1)) = neg one := hω_prim.pow_half (by omega)
    let b := b' / 2
    have hb_lt : b < 2 ^ d := by
      rw [Nat.pow_succ'] at hb'; omega
    have hidx_lt : b' * 2 ^ m + t' < 2 ^ logN := by
      have h1 : b' * 2 ^ m + t' < (b' + 1) * 2 ^ m := by rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (b' + 1) * 2 ^ m ≤ 2 ^ (d + 1) * 2 ^ m := Nat.mul_le_mul_right _ hb'
      rw [← Nat.pow_add, show d + 1 + m = logN by omega] at h2
      omega
    rw [show (difBlockLoop (2 ^ logN) 0 (2 ^ m)
        (if inverse then Goldilocks.inv (twoAdicGenerator (m + 1)) else twoAdicGenerator (m + 1))
        cur hc (Nat.two_pow_pos m)) =
      difBlockLoop (2 ^ logN) 0 (2 ^ m) (stageRoot inverse (m + 1)) cur hc (Nat.two_pow_pos m)
      from rfl, hblkSpec (b' * 2 ^ m + t') hidx_lt]
    dsimp only
    have hb_split : b' = 2 * b + b' % 2 := by omega
    have hbmod : b' % 2 = 0 ∨ b' % 2 = 1 := by omega
    have hlen : 2 * 2 ^ m = 2 ^ (m + 1) := Nat.pow_succ'.symm
    have hsplit_idx : b' * 2 ^ m + t' = 2 ^ (m + 1) * b + ((b' % 2) * 2 ^ m + t') := by
      calc b' * 2 ^ m + t'
        _ = (2 * b + b' % 2) * 2 ^ m + t' := by rw [← hb_split]
        _ = 2 * 2 ^ m * b + ((b' % 2) * 2 ^ m + t') := by rw [Nat.add_mul]; ac_rfl
        _ = 2 ^ (m + 1) * b + ((b' % 2) * 2 ^ m + t') := by rw [hlen]
    have hblk_eq : (b' * 2 ^ m + t') / (2 * 2 ^ m) * (2 * 2 ^ m) = b * 2 ^ (m + 1) := by
      rw [hlen, hsplit_idx]
      have hrem_lt : (b' % 2) * 2 ^ m + t' < 2 ^ (m + 1) := by
        rw [Nat.pow_succ']; rcases hbmod with h | h <;> rw [h] <;> omega
      rw [Nat.mul_add_div (Nat.two_pow_pos (m + 1)), Nat.div_eq_of_lt hrem_lt, Nat.add_zero,
        Nat.mul_comm]
    have hoff_eq : (b' * 2 ^ m + t') % (2 * 2 ^ m) = (b' % 2) * 2 ^ m + t' := by
      rw [hlen, hsplit_idx]
      have hrem_lt : (b' % 2) * 2 ^ m + t' < 2 ^ (m + 1) := by
        rw [Nat.pow_succ']; rcases hbmod with h | h <;> rw [h] <;> omega
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    rw [hblk_eq, hoff_eq]
    have hu := hinv b t' hb_lt (by rw [Nat.pow_succ']; omega)
    have hv := hinv b (t' + 2 ^ m) hb_lt (by rw [Nat.pow_succ']; omega)
    rcases hbmod with hpar | hpar
    · -- Even sub-block: `b' = 2*b`, `bitRev (d+1) b' = bitRev d b`, output is `u + v`
      have hb'eq : b' = 2 * b := by omega
      rw [hpar, Nat.zero_mul, Nat.zero_add, ite_eq_left ht',
        canonicalize_of_canonical_gl (canonical_add _ _),
        ← add_canonicalize_left, ← add_canonicalize_right,
        show b * 2 ^ (m + 1) + t' + 2 ^ m = b * 2 ^ (m + 1) + (t' + 2 ^ m) by omega,
        hu, hv, hb'eq, bitRev_even,
        show 2 ^ (d + 1) = 2 * 2 ^ d from Nat.pow_succ', fieldSum_split_even_odd]
      apply congr (congrArg add ?_) ?_
      · apply fieldSum_congr; intro q _
        have hidxq : 2 * q * 2 ^ m + t' = q * 2 ^ (m + 1) + t' := by rw [Nat.pow_succ']; ac_rfl
        have hd_eq : logN - (m + 1) = d := rfl
        simp only [hidxq, hd_eq]
      · apply fieldSum_congr; intro q _
        have hidxq : (2 * q + 1) * 2 ^ m + t' = q * 2 ^ (m + 1) + (t' + 2 ^ m) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ', show 2 * q * 2 ^ m = q * (2 * 2 ^ m) by ac_rfl]
          omega
        have hd_eq : logN - (m + 1) = d := rfl
        simp only [hidxq, hd_eq]
    · -- Odd sub-block: `b' = 2*b + 1`, `bitRev (d+1) b' = bitRev d b + 2^d`, output is `(u - v) * ω^(t' * 2^d)`
      have hb'eq : b' = 2 * b + 1 := by omega
      rw [hpar, Nat.one_mul, ite_eq_right (by omega : ¬ 2 ^ m + t' < 2 ^ m),
        show 2 ^ m + t' - 2 ^ m = t' by omega,
        canonicalize_of_canonical_gl (canonical_mul _ _),
        ← mul_canonicalize_left, ← sub_canonicalize_left, ← sub_canonicalize_right,
        show b * 2 ^ (m + 1) + t' + 2 ^ m = b * 2 ^ (m + 1) + (t' + 2 ^ m) by omega,
        hu, hv, hb'eq, bitRev_odd, hwLen_eq, ← pow_mul,
        sub_eq_add_neg, canonicalize_of_canonical_gl (canonical_add _ _), add_mul, neg_mul,
        show 2 ^ (d + 1) = 2 * 2 ^ d from Nat.pow_succ', fieldSum_split_even_odd]
      apply congr (congrArg add ?_) ?_
      · rw [← fieldSum_mul_right]
        apply fieldSum_congr; intro q _
        rw [mul_assoc, ← pow_add]
        have hidxq : 2 * q * 2 ^ m + t' = q * 2 ^ (m + 1) + t' := by rw [Nat.pow_succ']; ac_rfl
        have hd_eq : logN - (m + 1) = d := rfl
        have hexp : ((q * 2 ^ (m + 1) + t') * (bitRev d b + 2 ^ d)) % 2 ^ logN =
            ((q * 2 ^ (m + 1) + t') * bitRev d b + 2 ^ d * t') % 2 ^ logN := by
          have h1 : (q * 2 ^ (m + 1) + t') * (bitRev d b + 2 ^ d) =
              ((q * 2 ^ (m + 1) + t') * bitRev d b + 2 ^ d * t') + q * 2 ^ logN := by
            rw [Nat.mul_add (q * 2 ^ (m + 1) + t'), Nat.add_mul (q * 2 ^ (m + 1)) t' (2 ^ d),
              show q * 2 ^ (m + 1) * 2 ^ d = q * 2 ^ logN by
                rw [Nat.mul_assoc, ← Nat.pow_add, show m + 1 + d = logN by omega],
              Nat.mul_comm t' (2 ^ d)]
            omega
          rw [h1, Nat.add_mul_mod_self_right]
        simp only [hidxq, hd_eq]
        rw [pow_congr_mod hω_prim.2.1 hexp.symm]
      · rw [← fieldSum_mul_right, neg_fieldSum]
        apply fieldSum_congr; intro q _
        rw [mul_assoc, ← pow_add, ← mul_neg]
        have hidxq : (2 * q + 1) * 2 ^ m + t' = q * 2 ^ (m + 1) + (t' + 2 ^ m) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ', show 2 * q * 2 ^ m = q * (2 * 2 ^ m) by ac_rfl]
          omega
        have hd_eq : logN - (m + 1) = d := rfl
        simp only [hidxq, hd_eq]
        have hexp : ((q * 2 ^ (m + 1) + (t' + 2 ^ m)) * (bitRev d b + 2 ^ d)) % 2 ^ logN =
            ((q * 2 ^ (m + 1) + (t' + 2 ^ m)) * bitRev d b + 2 ^ d * t' + 2 ^ (logN - 1)) % 2 ^ logN := by
          have h1 : (q * 2 ^ (m + 1) + (t' + 2 ^ m)) * (bitRev d b + 2 ^ d) =
              ((q * 2 ^ (m + 1) + (t' + 2 ^ m)) * bitRev d b + 2 ^ d * t' + 2 ^ (logN - 1)) +
              q * 2 ^ logN := by
            rw [Nat.mul_add (q * 2 ^ (m + 1) + (t' + 2 ^ m)),
              Nat.add_mul (q * 2 ^ (m + 1)) (t' + 2 ^ m) (2 ^ d),
              show q * 2 ^ (m + 1) * 2 ^ d = q * 2 ^ logN by
                rw [Nat.mul_assoc, ← Nat.pow_add, show m + 1 + d = logN by omega],
              Nat.add_mul t' (2 ^ m) (2 ^ d),
              show 2 ^ m * 2 ^ d = 2 ^ (logN - 1) by
                rw [← Nat.pow_add, show m + d = logN - 1 by omega],
              Nat.mul_comm t' (2 ^ d)]
            omega
          rw [h1, Nat.add_mul_mod_self_right]
        rw [pow_congr_mod hω_prim.2.1 hexp,
          pow_add ω ((q * 2 ^ (m + 1) + (t' + 2 ^ m)) * bitRev d b + 2 ^ d * t') (2 ^ (logN - 1)),
          hhalf_eq,
          mul_neg (ω.pow ((q * 2 ^ (m + 1) + (t' + 2 ^ m)) * bitRev d b + 2 ^ d * t')) one,
          mul_one, canonicalize_of_canonical_gl (canonical_pow _ _), mul_neg]

private theorem difStageLoop_canonical (logN rem : Nat) (inverse : Bool)
    (cur : Array Goldilocks) (hc : cur.size = 2 ^ logN) (hpos : 0 < rem) (hrem : rem ≤ logN) :
    ∀ k, k < 2 ^ logN →
      ((difStageLoop logN rem inverse cur hc).val.getD k zero).Canonical := by
  induction rem generalizing cur with
  | zero => omega
  | succ m ih =>
    unfold difStageLoop
    by_cases hm0 : m = 0
    · subst hm0
      dsimp only [difStageLoop]
      intro k hk
      have hdvd : 2 * 2 ^ 0 ∣ 2 ^ logN :=
        ⟨2 ^ (logN - 1), by rw [show 2 * 2 ^ 0 = 2 ^ 1 from rfl, ← Nat.pow_add, show 1 + (logN - 1) = logN by omega]⟩
      have hblk := difBlockLoop_getD (2 ^ logN) (2 ^ 0) (stageRoot inverse 1)
        cur hc (by decide) hdvd 0 cur hc (Nat.dvd_zero _)
        (fun _ _ => by rw [ite_eq_right (by omega)]) k hk
      change ((difBlockLoop (2 ^ logN) 0 (2 ^ 0) (stageRoot inverse 1) cur hc (by decide)).val.getD k zero).Canonical
      rw [hblk]
      dsimp only
      split
      · exact canonical_add _ _
      · exact canonical_mul _ _
    · exact ih _ _ (by omega) (by omega)

/-- **Gentleman-Sande DIF correctness (bit-reversed output)**. -/
theorem nttDifBitRev_eq_bitRev_dft (logN : Nat) (hlog : logN ≤ 32)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    nttDifBitRev logN a = bitRevPermute logN (dftEval (twoAdicGenerator logN) a) := by
  unfold nttDifBitRev
  rw [dite_eq_left hsz]
  by_cases h0 : logN = 0
  · subst h0
    rw [ite_eq_left rfl]
    apply Array.ext
    · rw [(canonicalizeOne (2 ^ 0) a hsz).property, bitRevPermute_size]
      simp only [dftEval, Array.size_ofFn, hsz]
    · intro k hk1 hk2
      have hk0 : k = 0 := by
        rw [bitRevPermute_size] at hk2
        simp only [dftEval, Array.size_ofFn, hsz] at hk2; omega
      subst hk0
      rw [← getD_eq_getElem _ _ hk1]
      unfold canonicalizeOne
      rw [dite_eq_left (by decide : 0 < 2 ^ 0), getD_set_self,
        bitRevPermute_get 0 _ (by simp only [dftEval, Array.size_ofFn, hsz]) 0 (by decide)]
      simp only [bitRev, bitRevLoop, dftEval, polyEval, hsz, Array.getElem_ofFn,
        show (2 ^ 0 : Nat) = 1 from rfl, fieldSum, zero_add, pow_zero, mul_one]
      rw [getD_eq_getElem _ _ (by rw [hsz]; decide),
        canonicalize_of_canonical_gl (canonical_canonicalize _)]
  · rw [ite_eq_right h0]
    apply Array.ext
    · rw [(difStageLoop logN logN false a hsz).property, bitRevPermute_size]
      simp only [dftEval, Array.size_ofFn, hsz]
    · intro k hk1 hk2
      have hk : k < 2 ^ logN := by
        rw [bitRevPermute_size] at hk2
        simp only [dftEval, Array.size_ofFn, hsz] at hk2; exact hk2
      have hcan := difStageLoop_canonical logN logN false a hsz (by omega) (Nat.le_refl _) k hk
      rw [← getD_eq_getElem _ _ hk1, ← canonicalize_of_canonical_gl hcan,
        difStageLoop_spec logN hlog false a hsz logN a hsz (Nat.le_refl _)
          (fun b t hb ht => by
            have hb0 : b = 0 := by
              rw [Nat.sub_self, Nat.pow_zero] at hb; omega
            subst hb0
            simp only [Nat.sub_self, Nat.pow_zero, Nat.zero_mul, Nat.zero_add,
              fieldSum, zero_add, bitRev, bitRevLoop, Nat.mul_zero, pow_zero, mul_one,
              getD_eq_getElem _ _ (by rw [hsz]; omega),
              canonicalize_of_canonical_gl (canonical_canonicalize _)])
          k hk,
        bitRevPermute_get logN _ (by simp only [dftEval, Array.size_ofFn, hsz]) k hk]
      simp only [dftEval, polyEval, hsz, Array.getElem_ofFn]
      apply fieldSum_congr
      intro i hi
      rw [← pow_mul, Nat.mul_comm i, stageRoot]
      rfl

/-- **Gentleman-Sande DIF correctness (natural order output)**. -/
theorem nttDif_eq_dft (logN : Nat) (hlog : logN ≤ 32)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    nttDif logN a = dftEval (twoAdicGenerator logN) a := by
  have h1 := nttDifBitRev_eq_bitRev_dft logN hlog a hsz
  have h2 := congrArg (bitRevPermute logN) h1
  rw [bitRevPermute_bitRevPermute logN _ (by simp only [dftEval, Array.size_ofFn, hsz])] at h2
  rw [← h2]
  unfold nttDif nttDifBitRev
  rw [dite_eq_left hsz, dite_eq_left hsz]
  by_cases h0 : logN = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_left rfl]
    apply Array.ext
    · exact (bitRevPermute_size 0 _).symm
    · intro k hk1 hk2
      have hk0 : k = 0 := by rw [(canonicalizeOne (2 ^ 0) a hsz).property] at hk1; omega
      subst hk0
      rw [bitRevPermute_get 0 _ (canonicalizeOne (2 ^ 0) a hsz).property 0 (by decide)]; rfl
  · rw [ite_eq_right h0, ite_eq_right h0]
    unfold bitRevPermute
    rw [dite_eq_left (difStageLoop logN logN false a hsz).property]

/-- **DIT equals DIF** (natural order). -/
theorem nttDit_eq_nttDif (logN : Nat) (hlog : logN ≤ 32)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    nttDit logN a = nttDif logN a := by
  rw [nttDit_eq_dft logN hlog a hsz, nttDif_eq_dft logN hlog a hsz]

/-- **DIF (bit-reversed) equals bit-reversed DIT**. -/
theorem nttDifBitRev_eq_bitRev_nttDit (logN : Nat) (hlog : logN ≤ 32)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    nttDifBitRev logN a = bitRevPermute logN (nttDit logN a) := by
  rw [nttDifBitRev_eq_bitRev_dft logN hlog a hsz, nttDit_eq_dft logN hlog a hsz]

/-! ## 7. Inverse NTT & Round-Trip Theorems -/

theorem inttFromBitRev_eq_invDft_bitRev (logN : Nat) (hlog : logN ≤ 32)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    inttFromBitRev logN a =
      scaleArr (invTwoPow logN) (dftEval (invTwoAdicGenerator logN) (bitRevPermute logN a)) := by
  unfold inttFromBitRev
  rw [dite_eq_left hsz]
  by_cases h0 : logN = 0
  · subst h0
    apply Array.ext
    · rw [(mapArrLoop _ _ _ _ _).property, scaleArr_size]
      simp only [dftEval, Array.size_ofFn, bitRevPermute_size, hsz]
    · intro k hk1 hk2
      have hk0 : k = 0 := by
        rw [scaleArr_size] at hk2; simp only [dftEval, Array.size_ofFn, bitRevPermute_size, hsz] at hk2; omega
      subst hk0
      rw [mapArrLoop_get _ _ (ditStageLoop 0 0 true a hsz).val
          (ditStageLoop 0 0 true a hsz).property 0 _ _
          (fun _ _ => by rw [ite_eq_right (by omega)]) 0 (by decide),
        scaleArr_get _ _ 0 (by simp only [dftEval, Array.size_ofFn, bitRevPermute_size, hsz]; decide)]
      simp only [dftEval, polyEval, bitRevPermute_size, hsz, Array.getElem_ofFn,
        show (2 ^ 0 : Nat) = 1 from rfl, fieldSum, zero_add, pow_zero, mul_one]
      rw [getD_eq_getElem (bitRevPermute 0 a) 0 (by rw [bitRevPermute_size, hsz]; decide),
        bitRevPermute_get 0 a hsz 0 (by decide)]
      simp only [bitRev, bitRevLoop, mul_canonicalize_right]
      congr 1
      have hd0 : (ditStageLoop 0 0 true a hsz).val = a := by
        unfold ditStageLoop; rw [dite_eq_right (by decide)]
      simp only [hd0]
  · have hdit : (ditStageLoop logN 0 true a hsz).val =
        dftEval (invTwoAdicGenerator logN) (bitRevPermute logN a) :=
      ditStageLoop_eq_dft logN hlog (by omega) true a hsz
    apply Array.ext
    · rw [(mapArrLoop _ _ _ _ _).property, scaleArr_size]
      simp only [dftEval, Array.size_ofFn, bitRevPermute_size, hsz]
    · intro k hk1 hk2
      have hk : k < 2 ^ logN := by
        rw [scaleArr_size] at hk2; simp only [dftEval, Array.size_ofFn, bitRevPermute_size, hsz] at hk2; exact hk2
      rw [mapArrLoop_get _ _ (ditStageLoop logN 0 true a hsz).val
          (ditStageLoop logN 0 true a hsz).property 0 _ _
          (fun _ _ => by rw [ite_eq_right (by omega)]) k hk,
        scaleArr_get _ _ k (by simp only [dftEval, Array.size_ofFn, bitRevPermute_size, hsz]; exact hk)]
      congr 1
      simp only [hdit]

theorem inttDit_eq_invDft (logN : Nat) (hlog : logN ≤ 32)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    inttDit logN a = scaleArr (invTwoPow logN) (dftEval (invTwoAdicGenerator logN) a) := by
  have h1 := inttFromBitRev_eq_invDft_bitRev logN hlog (bitRevPermute logN a)
    (by rw [bitRevPermute_size, hsz])
  rw [bitRevPermute_bitRevPermute logN a hsz] at h1
  rw [← h1]
  unfold inttDit inttFromBitRev
  rw [dite_eq_left hsz, dite_eq_left (by rw [bitRevPermute_size, hsz])]
  have hbrEq : bitRevPermute logN a = (bitRevSwapLoop logN (2 ^ logN) 0 a hsz).val := by
    unfold bitRevPermute; rw [dite_eq_left hsz]
  simp only [hbrEq]

/-- **DIT round-trip**: `inttDit (nttDit a) = canonicalizeArr a`. -/
theorem intt_ntt_id (logN : Nat) (hlog : logN ≤ 32)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    inttDit logN (nttDit logN a) = canonicalizeArr a := by
  rw [nttDit_eq_dft logN hlog a hsz,
    inttDit_eq_invDft logN hlog _ (by simp only [dftEval, Array.size_ofFn, hsz])]
  exact dftEval_inv_dftEval (isPrimTwoAdicRoot_twoAdicGen logN hlog) a hsz

/-- **DIT reverse round-trip**: `nttDit (inttDit a) = canonicalizeArr a`. -/
theorem ntt_intt_id (logN : Nat) (hlog : logN ≤ 32)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    nttDit logN (inttDit logN a) = canonicalizeArr a := by
  rw [inttDit_eq_invDft logN hlog a hsz,
    nttDit_eq_dft logN hlog _ (by rw [scaleArr_size]; simp only [dftEval, Array.size_ofFn, hsz])]
  have hlin : ∀ (s : Goldilocks) (ω : Goldilocks) (x : Array Goldilocks),
      dftEval ω (scaleArr s x) = scaleArr s (dftEval ω x) := fun s ω x => by
    apply Array.ext
    · rw [scaleArr_size]; simp only [dftEval, Array.size_ofFn, scaleArr_size]
    · intro k hk1 hk2
      have hk : k < x.size := by simp only [dftEval, Array.size_ofFn, scaleArr_size] at hk1; exact hk1
      rw [scaleArr_get _ _ k (by simp only [dftEval, Array.size_ofFn]; exact hk)]
      simp only [dftEval, polyEval, scaleArr_size, Array.getElem_ofFn,
        ← fieldSum_mul_left]
      apply fieldSum_congr; intro i hi
      rw [getD_eq_getElem _ _ (by rw [scaleArr_size]; exact hi),
        getD_eq_getElem _ _ hi, scaleArr_get s x i hi, mul_assoc]
  rw [hlin]
  have hinv_inv : twoAdicGenerator logN = inv (invTwoAdicGenerator logN) := by
    unfold invTwoAdicGenerator
    rw [inv_inv, canonicalize_of_canonical_gl (twoAdicGen_canonical logN)]
  rw [hinv_inv]
  exact dftEval_inv_dftEval (isPrimTwoAdicRoot_invTwoAdicGen logN hlog) a hsz

/-- **Fast DIF→DIT round-trip (zero bit-reversal)**: `inttFromBitRev (nttDifBitRev a) = canonicalizeArr a`. -/
theorem inttFromBitRev_nttDifBitRev_id (logN : Nat) (hlog : logN ≤ 32)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    inttFromBitRev logN (nttDifBitRev logN a) = canonicalizeArr a := by
  rw [nttDifBitRev_eq_bitRev_dft logN hlog a hsz,
    inttFromBitRev_eq_invDft_bitRev logN hlog _
      (by rw [bitRevPermute_size]; simp only [dftEval, Array.size_ofFn, hsz]),
    bitRevPermute_bitRevPermute logN _ (by simp only [dftEval, Array.size_ofFn, hsz])]
  exact dftEval_inv_dftEval (isPrimTwoAdicRoot_twoAdicGen logN hlog) a hsz

theorem inttDif_eq_invDft (logN : Nat) (hlog : logN ≤ 32)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    inttDif logN a = scaleArr (invTwoPow logN) (dftEval (invTwoAdicGenerator logN) a) := by
  unfold inttDif
  rw [dite_eq_left hsz]
  by_cases h0 : logN = 0
  · subst h0
    apply Array.ext
    · rw [scaleArr_size, (mapArrLoop (mul (invTwoPow 0)) (2 ^ 0) 0 _ _).property]
      simp only [dftEval, Array.size_ofFn, hsz]
    · intro k hk1 hk2
      have hk0 : k = 0 := by rw [scaleArr_size] at hk2; simp only [dftEval, Array.size_ofFn, hsz] at hk2; omega
      subst hk0
      rw [scaleArr_get _ _ 0 (by simp only [dftEval, Array.size_ofFn, hsz]; decide)]
      simp only [dftEval, polyEval, hsz, Array.getElem_ofFn,
        show (2 ^ 0 : Nat) = 1 from rfl, fieldSum, zero_add, pow_zero, mul_one]
      rw [getD_eq_getElem _ _ (by rw [hsz]; decide)]
      let br := bitRevSwapLoop 0 (2 ^ 0) 0 (difStageLoop 0 0 true a hsz).val
        (difStageLoop 0 0 true a hsz).property
      have hm := mapArrLoop_get (mul (invTwoPow 0)) (2 ^ 0) br.val br.property 0 br.val br.property
        (fun _ _ => by rw [ite_eq_right (by omega)]) 0 (by decide)
      rw [hm]
      have hbr := bitRevSwapLoop_spec 0 (difStageLoop 0 0 true a hsz).val
        (difStageLoop 0 0 true a hsz).property 0 (difStageLoop 0 0 true a hsz).val
        (difStageLoop 0 0 true a hsz).property
        (fun _ _ => by rw [ite_eq_right (by omega)]) 0 (by decide)
      rw [mul_canonicalize_right, mul_canonicalize_right]
      have hbr' : br.val[0]'(by rw [br.property]; decide) = a[0]'(by rw [hsz]; decide) := by
        have hbr0 : br.val[0]'(by rw [br.property]; decide) =
            (difStageLoop 0 0 true a hsz).val[bitRev 0 0]'(by rw [(difStageLoop 0 0 true a hsz).property]; decide) := hbr
        rw [hbr0]
        simp only [show bitRev 0 0 = 0 from rfl]
        rfl
      exact congrArg (mul (invTwoPow 0)) hbr'
  · have hdif : (difStageLoop logN logN true a hsz).val =
        bitRevPermute logN (dftEval (invTwoAdicGenerator logN) a) := by
      apply Array.ext
      · rw [(difStageLoop logN logN true a hsz).property, bitRevPermute_size]
        simp only [dftEval, Array.size_ofFn, hsz]
      · intro k hk1 hk2
        have hk : k < 2 ^ logN := by
          rw [bitRevPermute_size] at hk2; simp only [dftEval, Array.size_ofFn, hsz] at hk2; exact hk2
        have hcan := difStageLoop_canonical logN logN true a hsz (by omega) (Nat.le_refl _) k hk
        rw [← getD_eq_getElem _ _ hk1, ← canonicalize_of_canonical_gl hcan,
          difStageLoop_spec logN hlog true a hsz logN a hsz (Nat.le_refl _)
            (fun b t hb ht => by
              have hb0 : b = 0 := by rw [Nat.sub_self, Nat.pow_zero] at hb; omega
              subst hb0
              simp only [Nat.sub_self, Nat.pow_zero, Nat.zero_mul, Nat.zero_add,
                fieldSum, zero_add, bitRev, bitRevLoop, Nat.mul_zero, pow_zero, mul_one,
                getD_eq_getElem _ _ (by rw [hsz]; omega),
                canonicalize_of_canonical_gl (canonical_canonicalize _)])
            k hk,
          bitRevPermute_get logN _ (by simp only [dftEval, Array.size_ofFn, hsz]) k hk]
        simp only [dftEval, polyEval, hsz, Array.getElem_ofFn]
        apply fieldSum_congr; intro i hi
        rw [← pow_mul, Nat.mul_comm i]; rfl
    have hbr : (bitRevSwapLoop logN (2 ^ logN) 0 (difStageLoop logN logN true a hsz).val
        (difStageLoop logN logN true a hsz).property).val =
        dftEval (invTwoAdicGenerator logN) a := by
      have : bitRevPermute logN (difStageLoop logN logN true a hsz).val =
          dftEval (invTwoAdicGenerator logN) a := by
        rw [hdif, bitRevPermute_bitRevPermute logN _ (by simp only [dftEval, Array.size_ofFn, hsz])]
      unfold bitRevPermute at this
      rwa [dite_eq_left (difStageLoop logN logN true a hsz).property] at this
    apply Array.ext
    · rw [(mapArrLoop _ _ _ _ _).property, scaleArr_size]
      simp only [dftEval, Array.size_ofFn, hsz]
    · intro k hk1 hk2
      have hk : k < 2 ^ logN := by
        rw [scaleArr_size] at hk2; simp only [dftEval, Array.size_ofFn, hsz] at hk2; exact hk2
      rw [mapArrLoop_get _ _ _ (bitRevSwapLoop logN (2 ^ logN) 0 _ _).property 0 _ _
          (fun _ _ => by rw [ite_eq_right (by omega)]) k hk,
        scaleArr_get _ _ k (by simp only [dftEval, Array.size_ofFn, hsz]; exact hk)]
      congr 1
      simp only [hbr]

theorem inttDif_nttDif_id (logN : Nat) (hlog : logN ≤ 32)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    inttDif logN (nttDif logN a) = canonicalizeArr a := by
  rw [nttDif_eq_dft logN hlog a hsz,
    inttDif_eq_invDft logN hlog _ (by simp only [dftEval, Array.size_ofFn, hsz])]
  exact dftEval_inv_dftEval (isPrimTwoAdicRoot_twoAdicGen logN hlog) a hsz

theorem nttDif_inttDif_id (logN : Nat) (hlog : logN ≤ 32)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    nttDif logN (inttDif logN a) = canonicalizeArr a := by
  rw [inttDif_eq_invDft logN hlog a hsz, ← inttDit_eq_invDft logN hlog a hsz,
    ← nttDit_eq_nttDif logN hlog _ (by
      rw [inttDit_eq_invDft logN hlog a hsz, scaleArr_size]
      simp only [dftEval, Array.size_ofFn, hsz])]
  exact ntt_intt_id logN hlog a hsz

/-! ## 8. Coset NTT & Coset LDE Evaluation Theorems -/

/-- **Coset NTT correctness**: `cosetNtt logN shift a = cosetDftEval shift ω_N a`. -/
theorem cosetNtt_eq_dft (logN : Nat) (hlog : logN ≤ 32) (shift : Goldilocks)
    (a : Array Goldilocks) (hsz : a.size = 2 ^ logN) :
    cosetNtt logN shift a = cosetDftEval shift (twoAdicGenerator logN) a := by
  have h1 : cosetNtt logN shift a = nttDit logN (cosetScale shift a) := by
    unfold cosetNtt nttDit cosetScale
    rw [dite_eq_left hsz]
    have hscsz : (cosetScaleLoop shift a.size 0 one a rfl).val.size = 2 ^ logN := by
      rw [(cosetScaleLoop shift a.size 0 one a rfl).property, hsz]
    rw [dite_eq_left hscsz]
    have hscEqGen : ∀ (m : Nat) (hm : a.size = m),
        (cosetScaleLoop shift m 0 one a hm).val =
        (cosetScaleLoop shift a.size 0 one a rfl).val := by
      intro m hm; subst hm; rfl
    have hscEq := hscEqGen (2 ^ logN) hsz
    by_cases h0 : logN = 0
    · subst h0
      rw [ite_eq_left rfl]
      apply Array.ext
      · rw [(ditStageLoop 0 0 false _ _).property, (canonicalizeOne (2 ^ 0) _ hscsz).property]
      · intro k hk1 hk2
        have hk0 : k = 0 := by rw [(canonicalizeOne (2 ^ 0) _ hscsz).property] at hk2; omega
        subst hk0
        have hd0 : (let sc := cosetScaleLoop shift (2 ^ 0) 0 one a hsz
            let br := bitRevSwapLoop 0 (2 ^ 0) 0 sc.val sc.property
            (ditStageLoop 0 0 false br.val br.property).val) =
          (bitRevSwapLoop 0 (2 ^ 0) 0 (cosetScaleLoop shift (2 ^ 0) 0 one a hsz).val
            (cosetScaleLoop shift (2 ^ 0) 0 one a hsz).property).val := by
          dsimp only; unfold ditStageLoop; rw [dite_eq_right (by decide)]
        simp only [hd0]
        let sc0 := cosetScaleLoop shift (2 ^ 0) 0 one a hsz
        have hbr := bitRevSwapLoop_spec 0 sc0.val sc0.property 0 sc0.val sc0.property
          (fun _ _ => by rw [ite_eq_right (by omega)]) 0 (by decide)
        rw [hbr]
        rw [← getD_eq_getElem _ _ hk2]
        unfold canonicalizeOne
        rw [dite_eq_left (by decide : 0 < 2 ^ 0), getD_set_self]
        dsimp only [sc0]
        simp only [show bitRev 0 0 = 0 from rfl, hscEq]
        rw [canonicalize_of_canonical_gl (by
          have h0eq : (cosetScaleLoop shift a.size 0 one a rfl).val[0]'(by rw [hscsz]; decide) =
              (cosetScale shift a)[0]'(by rw [cosetScale_size, hsz]; decide) := rfl
          rw [h0eq, cosetScale_get shift a 0 (by rw [hsz]; decide)]
          exact canonical_mul _ _)]
    · rw [ite_eq_right h0]
      simp only [hscEq]
  rw [h1, nttDit_eq_dft logN hlog _ (by rw [cosetScale_size, hsz])]
  apply Array.ext
  · simp only [dftEval, cosetDftEval, Array.size_ofFn, cosetScale_size]
  · intro k hk1 hk2
    have hk : k < 2 ^ logN := by simp only [cosetDftEval, Array.size_ofFn, hsz] at hk2; exact hk2
    simp only [dftEval, cosetDftEval, polyEval, cosetScale_size, hsz,
      Array.getElem_ofFn]
    apply fieldSum_congr; intro i hi
    rw [getD_eq_getElem _ _ (by rw [cosetScale_size, hsz]; exact hi),
      getD_eq_getElem _ _ (by rw [hsz]; exact hi),
      cosetScale_get shift a i (by rw [hsz]; exact hi),
      mul_pow, mul_assoc, mul_comm (pow shift i)]

theorem cosetLde_size (logN logBlowup : Nat) (coeffs : Array Goldilocks) :
    (cosetLde logN logBlowup coeffs).size = 2 ^ (logN + logBlowup) := by
  unfold cosetLde
  rw [show (nttDit (logN + logBlowup) (padZero (2 ^ (logN + logBlowup))
      (cosetScale cosetShift coeffs))).size = 2 ^ (logN + logBlowup) by
    unfold nttDit
    have hpsz : (padZero (2 ^ (logN + logBlowup)) (cosetScale cosetShift coeffs)).size =
        2 ^ (logN + logBlowup) := by unfold padZero; exact Array.size_ofFn
    rw [dite_eq_left hpsz]
    split
    · exact (canonicalizeOne _ _ hpsz).property
    · exact (ditStageLoop _ 0 false _ _).property]

/-- **Coset LDE evaluation theorem**: entry `k` of `cosetLde logN logBlowup coeffs` equals
`polyEval coeffs (cosetShift * ω_{logN + logBlowup}^k)`. -/
theorem cosetLde_eval (logN logBlowup : Nat) (hlog : logN + logBlowup ≤ 32)
    (coeffs : Array Goldilocks) (hsz : coeffs.size = 2 ^ logN)
    (k : Nat) (hk : k < 2 ^ (logN + logBlowup)) :
    (cosetLde logN logBlowup coeffs)[k]'(by rw [cosetLde_size]; exact hk) =
      polyEval coeffs (mul cosetShift (pow (twoAdicGenerator (logN + logBlowup)) k)) := by
  let extLog := logN + logBlowup
  let extN := 2 ^ extLog
  let sc := cosetScale cosetShift coeffs
  let padded := padZero extN sc
  have hpsz : padded.size = extN := by unfold padded padZero; exact Array.size_ofFn
  have hle : 2 ^ logN ≤ extN := Nat.pow_le_pow_right (by decide) (Nat.le_add_right logN logBlowup)
  have hntt := nttDit_eq_dft extLog hlog padded hpsz
  change (nttDit extLog padded)[k]'_ = _
  simp only [hntt, dftEval, polyEval, hpsz, Array.getElem_ofFn]
  have hsplit : extN = 2 ^ logN + (extN - 2 ^ logN) := by omega
  rw [hsplit, fieldSum_add_split]
  have hzero : fieldSum (extN - 2 ^ logN) (fun i =>
      mul (padded.getD (2 ^ logN + i) zero)
          (pow (pow (twoAdicGenerator extLog) k) (2 ^ logN + i))) = zero := by
    rw [fieldSum_congr (fun i hi => by
      rw [getD_eq_getElem _ _ (by rw [hpsz]; omega)]
      have hp0 : padded[2 ^ logN + i]'(by rw [hpsz]; omega) = zero := by
        unfold padded padZero; rw [Array.getElem_ofFn]
        split
        · rename_i hh; have hh' : 2 ^ logN + i < sc.size := hh; rw [cosetScale_size, hsz] at hh'; omega
        · rfl
      rw [hp0, zero_mul]), fieldSum_zero]
  rw [hzero, add_zero, canonicalize_of_canonical_gl (canonical_fieldSum _ _), hsz]
  apply fieldSum_congr; intro i hi
  rw [getD_eq_getElem _ _ (by rw [hpsz]; omega),
    getD_eq_getElem _ _ (by rw [hsz]; exact hi)]
  have hpi : padded[i]'(by rw [hpsz]; omega) = (mul (coeffs[i]'(by rw [hsz]; exact hi)) (pow cosetShift i)).canonicalize := by
    unfold padded padZero; rw [Array.getElem_ofFn]
    split
    · congr 1; exact cosetScale_get cosetShift coeffs i (by rw [hsz]; exact hi)
    · rename_i hh; exfalso; exact hh (show i < (cosetScale cosetShift coeffs).size by rw [cosetScale_size, hsz]; exact hi)
  rw [hpi, mul_canonicalize_left, mul_pow, mul_assoc, mul_comm (pow cosetShift i)]

/-- **Coset LDE from evaluations theorem**: `cosetLdeFromEvals` interpolates `evals` on
`⟨ω_{logN}⟩` via `coeffs = inttDit logN evals` and evaluates that unique degree `< 2^logN`
polynomial on the shifted coset `7 · ⟨ω_{logN + logBlowup}⟩`. -/
theorem cosetLdeFromEvals_eval (logN logBlowup : Nat) (hlog : logN + logBlowup ≤ 32)
    (evals : Array Goldilocks) (hsz : evals.size = 2 ^ logN) :
    let coeffs := inttDit logN evals
    (∀ j (hj : j < 2 ^ logN),
      polyEval coeffs (pow (twoAdicGenerator logN) j) = (evals[j]'(by rw [hsz]; exact hj)).canonicalize) ∧
    (∀ k (hk : k < 2 ^ (logN + logBlowup)),
      (cosetLdeFromEvals logN logBlowup evals)[k]'(by unfold cosetLdeFromEvals; rw [cosetLde_size]; exact hk) =
        polyEval coeffs (mul cosetShift (pow (twoAdicGenerator (logN + logBlowup)) k))) := by
  have hcsz : (inttDit logN evals).size = 2 ^ logN := by
    rw [inttDit_eq_invDft logN (by omega) evals hsz, scaleArr_size]
    simp only [dftEval, Array.size_ofFn, hsz]
  refine ⟨?_, ?_⟩
  · intro j hj
    have hrt := ntt_intt_id logN (by omega) evals hsz
    rw [nttDit_eq_dft logN (by omega) _ hcsz] at hrt
    have hget := congrArg (fun arr => arr.getD j zero) hrt
    rw [getD_eq_getElem _ _ (by simp only [dftEval, Array.size_ofFn, hcsz]; exact hj),
      getD_eq_getElem _ _ (by rw [canonicalizeArr_size, hsz]; exact hj),
      canonicalizeArr_get evals j (by rw [hsz]; exact hj)] at hget
    simp only [dftEval, Array.getElem_ofFn] at hget
    exact hget
  · intro k hk
    exact cosetLde_eval logN logBlowup hlog (inttDit logN evals) hcsz k hk

/-! ## 9. Axiom Fences -/

/--
info: 'IxMP.Ntt.Goldilocks.twoAdicGen_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.twoAdicGen_sq
/--
info: 'IxMP.Ntt.Goldilocks.twoAdicGen_pow_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.twoAdicGen_pow_order
/--
info: 'IxMP.Ntt.Goldilocks.twoAdicGen_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.twoAdicGen_order
/--
info: 'IxMP.Ntt.Goldilocks.invTwoPow_mul_twoPow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.invTwoPow_mul_twoPow
/--
info: 'IxMP.Ntt.Goldilocks.bitRev_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.bitRev_lt
/--
info: 'IxMP.Ntt.Goldilocks.bitRev_bitRev' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.bitRev_bitRev
/--
info: 'IxMP.Ntt.Goldilocks.bitRevPermute_get' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.bitRevPermute_get
/--
info: 'IxMP.Ntt.Goldilocks.nttDit_eq_dft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.nttDit_eq_dft
/--
info: 'IxMP.Ntt.Goldilocks.nttDifBitRev_eq_bitRev_dft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.nttDifBitRev_eq_bitRev_dft
/--
info: 'IxMP.Ntt.Goldilocks.nttDif_eq_dft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.nttDif_eq_dft
/--
info: 'IxMP.Ntt.Goldilocks.nttDit_eq_nttDif' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.nttDit_eq_nttDif
/--
info: 'IxMP.Ntt.Goldilocks.intt_ntt_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.intt_ntt_id
/--
info: 'IxMP.Ntt.Goldilocks.ntt_intt_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.ntt_intt_id
/--
info: 'IxMP.Ntt.Goldilocks.inttFromBitRev_nttDifBitRev_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.inttFromBitRev_nttDifBitRev_id
/--
info: 'IxMP.Ntt.Goldilocks.inttDif_nttDif_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.inttDif_nttDif_id
/--
info: 'IxMP.Ntt.Goldilocks.nttDif_inttDif_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.nttDif_inttDif_id
/--
info: 'IxMP.Ntt.Goldilocks.cosetNtt_eq_dft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.cosetNtt_eq_dft
/--
info: 'IxMP.Ntt.Goldilocks.cosetLde_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.cosetLde_eval
/--
info: 'IxMP.Ntt.Goldilocks.cosetLdeFromEvals_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Ntt.Goldilocks.cosetLdeFromEvals_eval

end IxMP.Ntt.Goldilocks

