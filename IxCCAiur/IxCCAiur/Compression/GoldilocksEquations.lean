import IxCCAiur.Compression.StarkWire

set_option autoImplicit false

open StarkWire
open scoped Ix.Circuit

namespace CompressionGoldilocksEquations

@[circuit_noinline] def glSq (x : Nat) : Nat := glMul x x
@[circuit_noinline] def glSq2 (x : Nat) : Nat := glSq (glSq x)
@[circuit_noinline] def glSq3 (x : Nat) : Nat := glSq (glSq2 x)
@[circuit_noinline] def glSq6 (x : Nat) : Nat := glSq3 (glSq3 x)
@[circuit_noinline] def glSq12 (x : Nat) : Nat := glSq6 (glSq6 x)
@[circuit_noinline] def glSq32 (x : Nat) : Nat :=
  glSq2 (glSq6 (glSq12 (glSq12 x)))

/-- Modular inverse `a^(p_GL - 2) mod p_GL` via an addition chain over `glMul`. -/
@[circuit_noinline] def glFermatInv (a : Nat) : Nat :=
  let x := glMul a 1
  let t2 := glMul (glSq x) x
  let t3 := glMul (glSq t2) x
  let t6 := glMul (glSq3 t3) t3
  let t12 := glMul (glSq6 t6) t6
  let t24 := glMul (glSq12 t12) t12
  let t30 := glMul (glSq6 t24) t6
  let t31 := glMul (glSq t30) x
  let t32 := glMul (glSq t31) x
  glMul (glSq32 (glSq t31)) t32

private theorem glPrime_pos : 0 < glPrime := by decide
private theorem glPrime_ge2 : 2 ≤ glPrime := by decide

private theorem mul_mod_right_p (p a b : Nat) : (a * (b % p)) % p = (a * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem neg_mul_mod_eq (r : Nat) (hr0 : 0 < r) (hr : r < glPrime) :
    18446744069414584320 * r = (glPrime - r) + (r - 1) * glPrime := by
  have hp : glPrime = 18446744069414584321 := rfl
  have h1 : 18446744069414584320 * r + r = glPrime * r := by
    rw [hp, show (18446744069414584321 : Nat) = 18446744069414584320 + 1 by decide,
      Nat.add_mul, Nat.one_mul]
  have h2 : (r - 1) * glPrime + glPrime = glPrime * r := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm glPrime r]
    have hle : glPrime ≤ r * glPrime := Nat.le_mul_of_pos_left glPrime hr0
    omega
  omega

theorem glSub_eq_add_mul (a b : Nat) :
    glSub a b = glAdd a (glMul 18446744069414584320 b) := by
  unfold glSub glAdd glMul
  have hr : b % glPrime < glPrime := Nat.mod_lt b glPrime_pos
  rw [Nat.add_mod, Nat.mod_mod, ← mul_mod_right_p glPrime 18446744069414584320 b, ← Nat.add_mod]
  by_cases h0 : b % glPrime = 0
  · simp [h0]
  · have hlin := neg_mul_mod_eq (b % glPrime) (by omega) hr
    have hre : a + 18446744069414584320 * (b % glPrime) =
        (a + glPrime - b % glPrime) + (b % glPrime - 1) * glPrime := by
      omega
    rw [hre, Nat.add_mul_mod_self_right]

theorem glNeg_eq_mul (a : Nat) :
    glNeg a = glMul 18446744069414584320 a := by
  unfold glNeg glMul
  have hr : a % glPrime < glPrime := Nat.mod_lt a glPrime_pos
  rw [← mul_mod_right_p glPrime 18446744069414584320 a]
  by_cases h0 : a % glPrime = 0
  · simp [h0]
  · have hbeq : (a % glPrime == 0) = false := beq_false_of_ne h0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [neg_mul_mod_eq (a % glPrime) (by omega) hr, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (show glPrime - a % glPrime < glPrime by omega)]

theorem glIsZero_eq_add (a : Nat) :
    glIsZero a = if glAdd a 0 == 0 then 1 else 0 := by
  simp only [glIsZero, glAdd, Nat.add_zero]
  rfl

theorem glEq_eq_add (a b : Nat) :
    glEq a b = if glAdd a 0 == glAdd b 0 then 1 else 0 := by
  simp only [glEq, glAdd, Nat.add_zero]
  rfl

/-! ### Addition Chain Powers -/

private theorem glMul_pow (a m n k u v : Nat) (hmn : m + n = k)
    (hu : u = a ^ m % glPrime) (hv : v = a ^ n % glPrime) :
    glMul u v = a ^ k % glPrime := by
  unfold glMul
  rw [hu, hv, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add, hmn]

private theorem glSq_pow (a m k u : Nat) (hm : m * 2 = k) (hu : u = a ^ m % glPrime) :
    glSq u = a ^ k % glPrime :=
  glMul_pow a m m k u u (by omega) hu hu

private theorem glSq2_pow (a m k u : Nat) (hm : m * 4 = k) (hu : u = a ^ m % glPrime) :
    glSq2 u = a ^ k % glPrime :=
  glSq_pow a (m * 2) k (glSq u) (by rw [Nat.mul_assoc]; exact hm)
    (glSq_pow a m (m * 2) u rfl hu)

private theorem glSq3_pow (a m k u : Nat) (hm : m * 8 = k) (hu : u = a ^ m % glPrime) :
    glSq3 u = a ^ k % glPrime :=
  glSq_pow a (m * 4) k (glSq2 u) (by rw [Nat.mul_assoc]; exact hm)
    (glSq2_pow a m (m * 4) u rfl hu)

private theorem glSq6_pow (a m k u : Nat) (hm : m * 64 = k) (hu : u = a ^ m % glPrime) :
    glSq6 u = a ^ k % glPrime :=
  glSq3_pow a (m * 8) k (glSq3 u) (by rw [Nat.mul_assoc]; exact hm)
    (glSq3_pow a m (m * 8) u rfl hu)

private theorem glSq12_pow (a m k u : Nat) (hm : m * 4096 = k) (hu : u = a ^ m % glPrime) :
    glSq12 u = a ^ k % glPrime :=
  glSq6_pow a (m * 64) k (glSq6 u) (by rw [Nat.mul_assoc]; exact hm)
    (glSq6_pow a m (m * 64) u rfl hu)

private theorem glSq32_pow (a m k u : Nat) (hm : m * 4294967296 = k) (hu : u = a ^ m % glPrime) :
    glSq32 u = a ^ k % glPrime := by
  have h1 := glSq12_pow a m (m * 4096) u rfl hu
  have h2 := glSq12_pow a (m * 4096) (m * 16777216) (glSq12 u) (by rw [Nat.mul_assoc]) h1
  have h3 := glSq6_pow a (m * 16777216) (m * 1073741824) (glSq12 (glSq12 u)) (by rw [Nat.mul_assoc]) h2
  exact glSq2_pow a (m * 1073741824) k (glSq6 (glSq12 (glSq12 u)))
    (by rw [Nat.mul_assoc]; exact hm) h3

/-! ### Primality of `glPrime` and Fermat's Little Theorem -/

private def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem IsPrime.coprime_of_lt {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    Nat.Coprime p k := by
  unfold Nat.Coprime
  rcases hp.2 (Nat.gcd p k) (Nat.gcd_dvd_left p k) with h1 | hp'
  · exact h1
  · have hdvd : p ∣ k := hp' ▸ Nat.gcd_dvd_right p k
    have hle : p ≤ k := Nat.le_of_dvd hk0 hdvd
    omega

private def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

private theorem choose_eq_zero_of_lt : ∀ a b, a < b → choose a b = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    simp [choose, choose_eq_zero_of_lt a b (by omega), choose_eq_zero_of_lt a (b + 1) (by omega)]

private theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp [choose, choose_self n, choose_eq_zero_of_lt n (n + 1) (by omega)]

private theorem succ_mul_choose_eq : ∀ n k, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [choose]
  | n + 1, k => by
    change (k + 1) * (choose (n + 1) k + choose (n + 1) (k + 1)) = (n + 2) * choose (n + 1) k
    rw [Nat.mul_add, succ_mul_choose_eq n k]
    cases k with
    | zero =>
      simp only [choose, Nat.mul_one]
      omega
    | succ k' =>
      have ih := succ_mul_choose_eq n k'
      have h1 : (k' + 2) * choose (n + 1) (k' + 1) =
          (k' + 1) * choose (n + 1) (k' + 1) + choose (n + 1) (k' + 1) := by
        rw [show k' + 2 = (k' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      rw [h1, ih]
      have h2 : (n + 2) * choose (n + 1) (k' + 1) =
          (n + 1) * (choose n k' + choose n (k' + 1)) + choose (n + 1) (k' + 1) := by
        rw [show n + 2 = (n + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        rfl
      rw [h2, Nat.mul_add]
      omega

private theorem IsPrime.dvd_choose {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ choose p k := by
  obtain ⟨p', rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.1; omega⟩
  obtain ⟨k', rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hmul : p' + 1 ∣ (k' + 1) * choose (p' + 1) (k' + 1) := by
    rw [succ_mul_choose_eq]
    exact Nat.dvd_mul_right (p' + 1) (choose p' k')
  exact (hp.coprime_of_lt hk0 hkp).dvd_of_dvd_mul_left hmul

private def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_add (f g : Nat → Nat) :
    ∀ n, sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n
  | 0 => rfl
  | n + 1 => by
    simp only [sumRange, sumRange_add f g n]
    omega

private theorem sumRange_mul_right (f : Nat → Nat) (c : Nat) :
    ∀ n, sumRange f n * c = sumRange (fun i => f i * c) n
  | 0 => by simp [sumRange]
  | n + 1 => by
    simp only [sumRange, Nat.add_mul, sumRange_mul_right f c n]

private theorem sumRange_shift (f : Nat → Nat) :
    ∀ n, sumRange f (n + 1) = f 0 + sumRange (fun i => f (i + 1)) n
  | 0 => by simp [sumRange]
  | n + 1 => by
    rw [sumRange, sumRange_shift f n, sumRange]
    omega

private theorem dvd_sumRange {p : Nat} {f : Nat → Nat} :
    ∀ n, (∀ i, i < n → p ∣ f i) → p ∣ sumRange f n
  | 0, _ => Nat.dvd_zero p
  | n + 1, hf =>
    Nat.dvd_add (dvd_sumRange n (fun i hi => hf i (by omega))) (hf n (by omega))

private theorem add_one_pow (x : Nat) :
    ∀ n, (x + 1) ^ n = sumRange (fun k => choose n k * x ^ k) (n + 1)
  | 0 => by simp [sumRange, choose]
  | n + 1 => by
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, add_one_pow x n]
    rw [sumRange_mul_right]
    have hmul : sumRange (fun k => choose n k * x ^ k * x) (n + 1) =
        sumRange (fun k => choose n k * x ^ (k + 1)) (n + 1) := by
      congr 1; funext k; rw [Nat.mul_assoc, ← Nat.pow_succ]
    rw [hmul, sumRange, sumRange_shift (fun k => choose n k * x ^ k) n]
    have hmid :
        sumRange (fun k => choose n k * x ^ (k + 1)) n +
          sumRange (fun i => choose n (i + 1) * x ^ (i + 1)) n =
        sumRange (fun k => choose (n + 1) (k + 1) * x ^ (k + 1)) n := by
      rw [← sumRange_add]
      congr 1; funext k
      rw [← Nat.add_mul]; rfl
    have hlast : choose n n * x ^ (n + 1) = choose (n + 1) (n + 1) * x ^ (n + 1) := by
      rw [choose_self n, choose_self (n + 1)]
    have hfirst : choose n 0 * x ^ 0 = choose (n + 1) 0 * x ^ 0 := by simp [choose]
    rw [show sumRange (fun k => choose (n + 1) k * x ^ k) (n + 2) =
        choose (n + 1) 0 * x ^ 0 +
          sumRange (fun i => choose (n + 1) (i + 1) * x ^ (i + 1)) n +
          choose (n + 1) (n + 1) * x ^ (n + 1) by
      rw [sumRange, sumRange_shift]]
    rw [← hmid, ← hlast, ← hfirst]
    omega

private theorem IsPrime.add_one_pow_mod {p : Nat} (hp : IsPrime p) (x : Nat) :
    (x + 1) ^ p % p = (x ^ p + 1) % p := by
  obtain ⟨p', rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.1; omega⟩
  rw [add_one_pow x (p' + 1)]
  rw [sumRange, sumRange_shift]
  have hmidDvd : p' + 1 ∣ sumRange (fun i => choose (p' + 1) (i + 1) * x ^ (i + 1)) p' := by
    apply dvd_sumRange
    intro i hi
    exact Nat.dvd_mul_right_of_dvd (hp.dvd_choose (by omega) (by omega)) _
  obtain ⟨q, hq⟩ := hmidDvd
  rw [hq, choose_self (p' + 1)]
  simp only [choose, Nat.pow_zero, Nat.one_mul]
  have hre : 1 + (p' + 1) * q + x ^ (p' + 1) = (x ^ (p' + 1) + 1) + (p' + 1) * q := by omega
  rw [hre, Nat.add_mul_mod_self_left]

private theorem IsPrime.fermat_pow {p : Nat} (hp : IsPrime p) :
    ∀ a, a ^ p % p = a % p
  | 0 => by
    have hp0 : 0 < p := by have := hp.1; omega
    rw [Nat.zero_pow hp0]
  | a + 1 => by
    rw [hp.add_one_pow_mod a, Nat.add_mod, hp.fermat_pow a, ← Nat.add_mod]

private theorem dvd_sub_of_mod_eq {p x y : Nat} (hle : y ≤ x) (h : x % p = y % p) :
    p ∣ x - y := by
  have hx := Nat.div_add_mod x p
  have hy := Nat.div_add_mod y p
  have hsub : x - y = p * (x / p - y / p) := by
    rw [Nat.mul_sub]
    omega
  exact ⟨x / p - y / p, hsub⟩

private theorem IsPrime.fermat {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    a ^ (p - 1) % p = 1 := by
  have hpPos : 0 < p := by have := hp.1; omega
  have hcopMod : Nat.Coprime p (a % p) := hp.coprime_of_lt (by omega) (Nat.mod_lt a hpPos)
  have hcop : Nat.Coprime p a := by
    unfold Nat.Coprime at hcopMod ⊢
    rw [Nat.gcd_comm p (a % p), ← Nat.gcd_rec p a] at hcopMod
    exact hcopMod
  have hrLt : a ^ (p - 1) % p < p := Nat.mod_lt _ hpPos
  have hmul : (a * (a ^ (p - 1) % p)) % p = a % p := by
    have h1 : (a * (a ^ (p - 1) % p)) % p = (a * a ^ (p - 1)) % p :=
      mul_mod_right_p p a (a ^ (p - 1))
    have h2 : a * a ^ (p - 1) = a ^ p := by
      rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel (by have := hp.1; omega)]
    rw [h1, h2, hp.fermat_pow a]
  generalize a ^ (p - 1) % p = r at hrLt hmul ⊢
  have hrPos : 0 < r := by
    by_cases hr0 : r = 0
    · rw [hr0, Nat.mul_zero, Nat.zero_mod] at hmul
      exact absurd hmul.symm ha
    · omega
  have hle : a ≤ a * r := Nat.le_mul_of_pos_right a hrPos
  have hdvd : p ∣ a * (r - 1) := by
    have : a * (r - 1) = a * r - a := by rw [Nat.mul_sub, Nat.mul_one]
    rw [this]
    exact dvd_sub_of_mod_eq hle hmul
  have hdvd' : p ∣ r - 1 := hcop.dvd_of_dvd_mul_left hdvd
  have hr1 : r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
  omega

private theorem exists_proper_dvd_of_not_prime {n : Nat} (hn : 2 ≤ n) (hnp : ¬ IsPrime n) :
    ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
  apply Classical.byContradiction
  intro hall
  apply hnp
  refine ⟨hn, fun d hd => ?_⟩
  apply Classical.byContradiction
  intro hne
  exact hall ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩

private theorem exists_prime_dvd (n : Nat) : 2 ≤ n → ∃ q, IsPrime q ∧ q ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · obtain ⟨d, hd, hd1, hdn⟩ := exists_proper_dvd_of_not_prime hn hp
      have hdPos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hdLe : d ≤ n := Nat.le_of_dvd (by omega) hd
      obtain ⟨q, hqP, hqD⟩ := ih d (by omega) (by omega)
      exact ⟨q, hqP, Nat.dvd_trans hqD hd⟩

private theorem exists_prime_dvd_le_sqrt (n : Nat) (hn : 2 ≤ n) (hnp : ¬ IsPrime n) :
    ∃ q, IsPrime q ∧ q ∣ n ∧ q * q ≤ n := by
  obtain ⟨d, ⟨k, hk⟩, hd1, hdn⟩ := exists_proper_dvd_of_not_prime hn hnp
  have hdPos : 0 < d := by
    by_cases h0 : d = 0
    · subst h0; simp at hk; omega
    · omega
  have hkPos : 0 < k := by
    by_cases h0 : k = 0
    · subst h0; simp at hk; omega
    · omega
  have hk1 : k ≠ 1 := by
    intro h1; subst h1; simp at hk; exact hdn hk.symm
  let m := min d k
  have hmGe2 : 2 ≤ m := by omega
  have hmDvd : m ∣ n := by
    by_cases hdk : d ≤ k
    · have : m = d := Nat.min_eq_left hdk
      rw [this]; exact ⟨k, hk⟩
    · have : m = k := Nat.min_eq_right (by omega)
      rw [this]; exact ⟨d, by rw [Nat.mul_comm]; exact hk⟩
  have hmSq : m * m ≤ n := by
    rw [hk]
    exact Nat.mul_le_mul (Nat.min_le_left d k) (Nat.min_le_right d k)
  obtain ⟨q, hqP, hqD⟩ := exists_prime_dvd m hmGe2
  have hqLe : q ≤ m := Nat.le_of_dvd (by omega) hqD
  exact ⟨q, hqP, Nat.dvd_trans hqD hmDvd, Nat.le_trans (Nat.mul_le_mul hqLe hqLe) hmSq⟩

private theorem pow_mod_base (a n m : Nat) : (a % m) ^ n % m = a ^ n % m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

private theorem pow_mod_gcd_eq_one (q b : Nat) (hq : 2 ≤ q) :
    ∀ y x, b ^ x % q = 1 → b ^ y % q = 1 → b ^ Nat.gcd x y % q = 1 := by
  intro y
  induction y using Nat.strongRecOn with
  | ind y ih =>
    intro x hx hy
    by_cases hy0 : y = 0
    · subst hy0; simpa using hx
    · have hdiv : y * (x / y) + x % y = x := Nat.div_add_mod x y
      have hpow : b ^ (y * (x / y)) % q = 1 := by
        rw [Nat.pow_mul, ← pow_mod_base, hy, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
      have hrem : b ^ (x % y) % q = 1 := by
        have hx' : (b ^ (y * (x / y)) * b ^ (x % y)) % q = 1 := by
          rw [← Nat.pow_add, hdiv]; exact hx
        rw [Nat.mul_mod, hpow, Nat.one_mul, Nat.mod_mod] at hx'
        exact hx'
      have hlt : x % y < y := Nat.mod_lt x (by omega)
      have hgcd : Nat.gcd x y = Nat.gcd y (x % y) := by
        rw [Nat.gcd_comm y (x % y), ← Nat.gcd_rec y x, Nat.gcd_comm]
      rw [hgcd]
      exact ih (x % y) hlt y hy hrem

private theorem dvd_pow_two_of_ne {n g : Nat} (hdvd : g ∣ 2 ^ (n + 1)) (hne : g ≠ 2 ^ (n + 1)) :
    g ∣ 2 ^ n := by
  obtain ⟨k, hk⟩ := hdvd
  have hkPos : 0 < k := by
    by_cases h0 : k = 0
    · rw [h0, Nat.mul_zero] at hk
      have hpowPos : 0 < 2 ^ (n + 1) := Nat.pow_pos (by omega)
      omega
    · omega
  have hkGe2 : 2 ≤ k := by
    by_cases h1 : k = 1
    · rw [h1, Nat.mul_one] at hk
      exact absurd hk.symm hne
    · omega
  have h2k : 2 ∣ k := by
    apply Classical.byContradiction
    intro hndvd
    have hcop2 : Nat.Coprime k 2 := by
      unfold Nat.Coprime
      have hle : Nat.gcd k 2 ≤ 2 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k 2)
      have hpos : 0 < Nat.gcd k 2 := Nat.gcd_pos_of_pos_right k (by omega)
      by_cases h2 : Nat.gcd k 2 = 2
      · exact absurd (h2 ▸ Nat.gcd_dvd_left k 2) hndvd
      · omega
    have hcopPow : Nat.Coprime k (2 ^ (n + 1)) := hcop2.pow_right (n + 1)
    have hkDvd : k ∣ 2 ^ (n + 1) := ⟨g, by rw [Nat.mul_comm]; exact hk⟩
    have hgcdEq : Nat.gcd k (2 ^ (n + 1)) = k := Nat.gcd_eq_left hkDvd
    rw [Nat.Coprime, hgcdEq] at hcopPow
    omega
  obtain ⟨k', rfl⟩ := h2k
  refine ⟨k', ?_⟩
  have h2n : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h2n, Nat.mul_left_comm] at hk
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hk

private theorem pow_2_31_of_chain (b v1 v2 : Nat)
    (h0 : b = b ^ 1 % glPrime)
    (hv1 : glSq12 b = v1)
    (hv2 : glSq12 v1 = v2)
    (hv3 : glSq (glSq6 v2) = glPrime - 1) :
    b ^ (2 ^ 31) % glPrime = glPrime - 1 := by
  have h1 := glSq12_pow b 1 4096 b rfl h0
  rw [hv1] at h1
  have h2 := glSq12_pow b 4096 16777216 v1 rfl h1
  rw [hv2] at h2
  have h3 := glSq6_pow b 16777216 1073741824 v2 rfl h2
  have h4 := glSq_pow b 1073741824 (2 ^ 31) (glSq6 v2) (by decide) h3
  rw [hv3] at h4
  exact h4.symm

private theorem glPrime_isPrime_of_witness (b e : Nat) (he : e = 2 ^ 31)
    (hbHalfP : b ^ e % glPrime = glPrime - 1) : IsPrime glPrime := by
  apply Classical.byContradiction
  intro hnp
  obtain ⟨q, hqPrime, hqDvd, hqSq⟩ := exists_prime_dvd_le_sqrt glPrime glPrime_ge2 hnp
  have hqMod0 : glPrime % q = 0 := Nat.mod_eq_zero_of_dvd hqDvd
  have hqGe3 : 3 ≤ q := by
    have hq2 := hqPrime.1
    by_cases h2 : q = 2
    · subst h2; exact absurd hqMod0 (by decide)
    · omega
  have hpSubModQ : (glPrime - 1) % q = q - 1 := by
    obtain ⟨k, hk⟩ := hqDvd
    have hkPos : 0 < k := by
      by_cases h0 : k = 0
      · rw [h0, Nat.mul_zero] at hk
        have := glPrime_pos; omega
      · omega
    have hmul : q * (k - 1) + q = q * k := by
      rw [Nat.mul_sub, Nat.mul_one]
      have hle : q ≤ q * k := Nat.le_mul_of_pos_right q hkPos
      omega
    have hre : glPrime - 1 = (q - 1) + q * (k - 1) := by rw [hk]; omega
    rw [hre, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hbHalfQ : b ^ e % q = q - 1 :=
    (Nat.mod_mod_of_dvd (b ^ e) hqDvd).symm.trans ((congrArg (· % q) hbHalfP).trans hpSubModQ)
  have hbHalfNe1 : b ^ e % q ≠ 1 := by omega
  have hbnz : b % q ≠ 0 := by
    intro h0
    have hpose : 0 < e := by rw [he]; exact Nat.pow_pos (by decide)
    have hpow0 : b ^ e % q = 0 := by
      rw [← pow_mod_base, h0, Nat.zero_pow hpose, Nat.zero_mod]
    omega
  have hbFullQ : b ^ (e + e) % q = 1 := by
    rw [Nat.pow_add, Nat.mul_mod, hbHalfQ]
    obtain ⟨q', hq'⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
    have hsq : (q - 1) * (q - 1) = 1 + q * (q - 2) := by
      rw [hq']
      simp only [show q' + 3 - 1 = q' + 2 by omega, show q' + 3 - 2 = q' + 1 by omega]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    rw [hsq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hbFermatQ : b ^ (q - 1) % q = 1 := hqPrime.fermat hbnz
  have hgcdPow := pow_mod_gcd_eq_one q b hqPrime.1 (e + e) (q - 1) hbFermatQ hbFullQ
  have hee : e + e = 2 ^ 32 := by rw [he]
  have hgEq : Nat.gcd (q - 1) (2 ^ 32) = 2 ^ 32 := by
    apply Classical.byContradiction
    intro hne
    have hgDvd31 : Nat.gcd (q - 1) (2 ^ 32) ∣ 2 ^ 31 :=
      dvd_pow_two_of_ne (Nat.gcd_dvd_right (q - 1) (2 ^ 32)) hne
    obtain ⟨t, ht⟩ := hgDvd31
    have ht' : e = Nat.gcd (q - 1) (e + e) * t := by rw [hee, he]; exact ht
    have hb31 : b ^ e % q = 1 := by
      rw [ht', Nat.pow_mul, ← pow_mod_base, hgcdPow, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
    exact hbHalfNe1 hb31
  have h232Dvd : 2 ^ 32 ∣ q - 1 := hgEq ▸ Nat.gcd_dvd_left (q - 1) (2 ^ 32)
  have hqGe : 2 ^ 32 + 1 ≤ q := by
    have hle : 2 ^ 32 ≤ q - 1 := Nat.le_of_dvd (by omega) h232Dvd
    omega
  have hsqGt : glPrime < (2 ^ 32 + 1) * (2 ^ 32 + 1) := by decide
  have hsqLe : (2 ^ 32 + 1) * (2 ^ 32 + 1) ≤ q * q := Nat.mul_le_mul hqGe hqGe
  omega

private theorem glPrime_isPrime : IsPrime glPrime :=
  glPrime_isPrime_of_witness 1753635133440165772 (2 ^ 31) rfl
    (pow_2_31_of_chain 1753635133440165772 3511170319078647661 13797081185216407910
      (by decide) rfl rfl rfl)

/-! ### Specification of `glEgcdStep` and `glInv` -/

private theorem two_mul_mod_lt_nat (r0 r1 : Nat) (hr1 : 0 < r1) (hle : r1 ≤ r0) :
    2 * (r0 % r1) < r0 := by
  have hdm : r1 * (r0 / r1) + r0 % r1 = r0 := Nat.div_add_mod r0 r1
  have hmod : r0 % r1 < r1 := Nat.mod_lt r0 hr1
  have hq : 1 ≤ r0 / r1 := Nat.div_pos hle hr1
  by_cases hq1 : r0 / r1 = 1
  · rw [hq1, Nat.mul_one] at hdm; omega
  · have hq2 : 2 ≤ r0 / r1 := by omega
    have hmul : r1 * 2 ≤ r1 * (r0 / r1) := Nat.mul_le_mul_left r1 hq2
    omega

private theorem add_mod_right_cancel_p (p x y z : Nat) (hp : 0 < p)
    (hx : x < p) (hy : y < p) (h : (x + z) % p = (y + z) % p) : x = y := by
  have hz : z % p < p := Nat.mod_lt z hp
  have hx' : (x + z) % p = (x + z % p) % p := by
    rw [Nat.add_mod x z p, Nat.mod_eq_of_lt hx]
  have hy' : (y + z) % p = (y + z % p) % p := by
    rw [Nat.add_mod y z p, Nat.mod_eq_of_lt hy]
  rw [hx', hy'] at h
  generalize z % p = z' at hz h
  by_cases h1 : x + z' < p
  · rw [Nat.mod_eq_of_lt h1] at h
    by_cases h2 : y + z' < p
    · rw [Nat.mod_eq_of_lt h2] at h; omega
    · have hsub : (y + z') % p = y + z' - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h; omega
  · have hsub1 : (x + z') % p = x + z' - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub1] at h
    by_cases h2 : y + z' < p
    · rw [Nat.mod_eq_of_lt h2] at h; omega
    · have hsub2 : (y + z') % p = y + z' - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub2] at h; omega

private theorem gl_bezout_step (p a r0 r1 t0 t1 : Nat) (hp : 0 < p)
    (ht0 : (a * t0) % p = r0 % p) (ht1 : (a * t1) % p = r1 % p) :
    let q := r0 / r1
    let r2 := r0 % r1
    let qt1 := (q * t1) % p
    let t2 := (t0 + p - qt1) % p
    t2 < p ∧ (a * t2) % p = r2 % p := by
  intro q r2 qt1 t2
  have hqt1Lt : qt1 < p := Nat.mod_lt (q * t1) hp
  have ht2Lt : t2 < p := Nat.mod_lt (t0 + p - qt1) hp
  refine ⟨ht2Lt, ?_⟩
  have hsumMod : (t2 + qt1) % p = t0 % p := by
    have h1 : (t2 + qt1) % p = ((t0 + p - qt1) + qt1) % p := by
      rw [Nat.add_mod, show t2 % p = (t0 + p - qt1) % p from Nat.mod_mod _ _, ← Nat.add_mod]
    have h2 : (t0 + p - qt1) + qt1 = t0 + p := by omega
    rw [h1, h2, Nat.add_mod_right]
  have hmulSum : (a * t2 + a * qt1) % p = r0 % p := by
    rw [← Nat.mul_add, Nat.mul_mod, hsumMod, ← Nat.mul_mod, ht0]
  have haqt1 : (a * qt1) % p = (q * r1) % p := by
    calc
      (a * qt1) % p = (a * ((q * t1) % p)) % p := rfl
      _ = (a * (q * t1)) % p := mul_mod_right_p p a (q * t1)
      _ = (q * (a * t1)) % p := by rw [Nat.mul_left_comm]
      _ = (q * ((a * t1) % p)) % p := (mul_mod_right_p p q (a * t1)).symm
      _ = (q * (r1 % p)) % p := by rw [ht1]
      _ = (q * r1) % p := mul_mod_right_p p q r1
  have hr0Eq : r2 + q * r1 = r0 := by
    have hdm : r1 * q + r2 = r0 := Nat.div_add_mod r0 r1
    rw [Nat.mul_comm r1 q, Nat.add_comm] at hdm; exact hdm
  have hEq : ((a * t2) % p + (q * r1) % p) % p = (r2 % p + (q * r1) % p) % p := by
    calc
      ((a * t2) % p + (q * r1) % p) % p
        = ((a * t2) % p + (a * qt1) % p) % p := by rw [haqt1]
      _ = (a * t2 + a * qt1) % p := by rw [← Nat.add_mod]
      _ = r0 % p := hmulSum
      _ = (r2 + q * r1) % p := by rw [hr0Eq]
      _ = (r2 % p + (q * r1) % p) % p := Nat.add_mod r2 (q * r1) p
  exact add_mod_right_cancel_p p ((a * t2) % p) (r2 % p) ((q * r1) % p) hp
    (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hEq

private theorem gcd_step_nat (r0 r1 : Nat) : Nat.gcd r1 (r0 % r1) = Nat.gcd r0 r1 := by
  rw [Nat.gcd_comm r1 (r0 % r1), ← Nat.gcd_rec r1 r0, Nat.gcd_comm]

private theorem glEgcdStep_spec (p a : Nat) (hp : 2 ≤ p) :
    ∀ (k fuel r0 r1 t0 t1 : Nat),
      2 * k + 1 ≤ fuel →
      r0 < pow2Nat k →
      r1 ≤ r0 →
      t0 < p →
      t1 < p →
      (a * t0) % p = r0 % p →
      (a * t1) % p = r1 % p →
      Nat.gcd r0 r1 = 1 →
      let out := glEgcdStep p fuel r0 r1 t0 t1
      out < p ∧ (a * out) % p = 1 := by
  intro k
  induction k with
  | zero =>
    intro fuel r0 r1 t0 t1 _ hr0 hle _ _ _ _ hgcd
    have hr0z : r0 = 0 := by have : pow2Nat 0 = 1 := rfl; omega
    have hr1z : r1 = 0 := by omega
    subst hr0z; subst hr1z; simp at hgcd
  | succ k ih =>
    intro fuel r0 r1 t0 t1 hfuel hr0 hle ht0Lt ht1Lt ht0 ht1 hgcd
    have hpPos : 0 < p := by omega
    obtain ⟨fuel1, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    cases r1 with
    | zero =>
      have hr0One : r0 = 1 := by simpa using hgcd
      subst hr0One
      change t0 < p ∧ (a * t0) % p = 1
      exact ⟨ht0Lt, by simpa [Nat.mod_eq_of_lt (show 1 < p by omega)] using ht0⟩
    | succ r1' =>
      let d := r1' + 1
      have hdPos : 0 < d := Nat.succ_pos r1'
      have hbz1 := gl_bezout_step p a r0 d t0 t1 hpPos ht0 ht1
      let q1 := r0 / d
      let r2 := r0 % d
      let t2 := (t0 + p - (q1 * t1) % p) % p
      have ht2Lt : t2 < p := hbz1.1
      have ht2Eq : (a * t2) % p = r2 % p := hbz1.2
      have hgcd1 : Nat.gcd d r2 = 1 := by rw [gcd_step_nat r0 d]; exact hgcd
      have h2r2 : 2 * r2 < r0 := two_mul_mod_lt_nat r0 d hdPos hle
      have hr2Pow : r2 < pow2Nat k := by have : pow2Nat (k + 1) = 2 * pow2Nat k := rfl; omega
      obtain ⟨fuel2, rfl⟩ : ∃ m, fuel1 = m + 1 := ⟨fuel1 - 1, by omega⟩
      have hstep1 : glEgcdStep p (fuel2 + 1 + 1) r0 d t0 t1 = glEgcdStep p (fuel2 + 1) d r2 t1 t2 := rfl
      show let out := glEgcdStep p (fuel2 + 1 + 1) r0 d t0 t1; out < p ∧ (a * out) % p = 1
      rw [hstep1]
      cases hr2Case : r2 with
      | zero =>
        rw [hr2Case] at hgcd1
        have hdOne : d = 1 := by simpa using hgcd1
        have ht1d : (a * t1) % p = d % p := ht1
        rw [hdOne] at ht1d ⊢
        change t1 < p ∧ (a * t1) % p = 1
        exact ⟨ht1Lt, by simpa [Nat.mod_eq_of_lt (show 1 < p by omega)] using ht1d⟩
      | succ r2' =>
        have hr2Pos : 0 < r2 := by omega
        have hbz2 := gl_bezout_step p a d r2 t1 t2 hpPos ht1 ht2Eq
        let q2 := d / r2
        let r3 := d % r2
        let t3 := (t1 + p - (q2 * t2) % p) % p
        have hstep2 : glEgcdStep p (fuel2 + 1) d (r2' + 1) t1 t2 = glEgcdStep p fuel2 r2 r3 t2 t3 := by
          change glEgcdStep p fuel2 (r2' + 1) (d % (r2' + 1)) t2
            ((t1 + p - (d / (r2' + 1) * t2) % p) % p) =
            glEgcdStep p fuel2 r2 (d % r2) t2 ((t1 + p - (d / r2 * t2) % p) % p)
          rw [hr2Case]
        rw [hstep2]
        have hgcd2 : Nat.gcd r2 r3 = 1 := by rw [gcd_step_nat d r2]; exact hgcd1
        have hr3Le : r3 ≤ r2 := Nat.le_of_lt (Nat.mod_lt d hr2Pos)
        exact ih fuel2 r2 r3 t2 t3 (by omega) hr2Pow hr3Le ht2Lt hbz2.1 ht2Eq hbz2.2 hgcd2

private theorem glInv_spec_of_nz (a : Nat) (ha : a % glPrime ≠ 0) :
    glInv a < glPrime ∧ (a * glInv a) % glPrime = 1 := by
  have hcop : Nat.gcd glPrime (a % glPrime) = 1 :=
    glPrime_isPrime.coprime_of_lt (by omega) (Nat.mod_lt a glPrime_pos)
  unfold glInv
  have ha0B : (a % glPrime == 0) = false := beq_false_of_ne ha
  simp only [ha0B, Bool.false_eq_true, ↓reduceIte]
  exact glEgcdStep_spec glPrime a glPrime_ge2 65 131 glPrime (a % glPrime) 0 1
    (by decide) (by decide) (Nat.le_of_lt (Nat.mod_lt a glPrime_pos))
    glPrime_pos (by decide) (by simp) (by simp [Nat.mul_one]) hcop

private theorem glFermatInv_eq_pow_mod (a : Nat) :
    glFermatInv a = a ^ (glPrime - 2) % glPrime := by
  unfold glFermatInv
  dsimp only
  have hx : glMul a 1 = a ^ 1 % glPrime := by simp [glMul]
  have ht2 := glMul_pow a 2 1 3 _ _ rfl (glSq_pow a 1 2 _ rfl hx) hx
  have ht3 := glMul_pow a 6 1 7 _ _ rfl (glSq_pow a 3 6 _ rfl ht2) hx
  have ht6 := glMul_pow a 56 7 63 _ _ rfl (glSq3_pow a 7 56 _ rfl ht3) ht3
  have ht12 := glMul_pow a 4032 63 4095 _ _ rfl (glSq6_pow a 63 4032 _ rfl ht6) ht6
  have ht24 := glMul_pow a 16773120 4095 16777215 _ _ rfl (glSq12_pow a 4095 16773120 _ rfl ht12) ht12
  have ht30 := glMul_pow a 1073741760 63 1073741823 _ _ rfl (glSq6_pow a 16777215 1073741760 _ rfl ht24) ht6
  have ht31 := glMul_pow a 2147483646 1 2147483647 _ _ rfl (glSq_pow a 1073741823 2147483646 _ rfl ht30) hx
  have ht32 := glMul_pow a 4294967294 1 4294967295 _ _ rfl (glSq_pow a 2147483647 4294967294 _ rfl ht31) hx
  have hhi := glSq32_pow a 4294967294 18446744065119617024 _ (by decide) (glSq_pow a 2147483647 4294967294 _ rfl ht31)
  exact glMul_pow a 18446744065119617024 4294967295 (glPrime - 2) _ _ (by decide) hhi ht32

theorem glInv_eq_fermat (a : Nat) : glInv a = glFermatInv a := by
  rw [glFermatInv_eq_pow_mod]
  by_cases ha : a % glPrime = 0
  · unfold glInv
    have hbeq : (a % glPrime == 0) = true := by simp [ha]
    simp only [hbeq, ↓reduceIte]
    rw [← pow_mod_base, ha, Nat.zero_pow (by decide), Nat.zero_mod]
  · have hinv := glInv_spec_of_nz a ha
    have hfermLt : a ^ (glPrime - 2) % glPrime < glPrime := Nat.mod_lt _ glPrime_pos
    have hfermMul : (a * (a ^ (glPrime - 2) % glPrime)) % glPrime = 1 := by
      rw [mul_mod_right_p, Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one,
        show glPrime - 2 + 1 = glPrime - 1 by decide]
      exact glPrime_isPrime.fermat ha
    calc
      glInv a = glInv a % glPrime := (Nat.mod_eq_of_lt hinv.1).symm
      _ = (glInv a * 1) % glPrime := by rw [Nat.mul_one]
      _ = (glInv a * ((a * (a ^ (glPrime - 2) % glPrime)) % glPrime)) % glPrime := by
        rw [hfermMul]
      _ = (glInv a * (a * (a ^ (glPrime - 2) % glPrime))) % glPrime :=
        mul_mod_right_p glPrime (glInv a) (a * (a ^ (glPrime - 2) % glPrime))
      _ = ((a * glInv a) * (a ^ (glPrime - 2) % glPrime)) % glPrime := by
        rw [Nat.mul_left_comm, ← Nat.mul_assoc]
      _ = (((a * glInv a) % glPrime) * (a ^ (glPrime - 2) % glPrime)) % glPrime := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (1 * (a ^ (glPrime - 2) % glPrime)) % glPrime := by rw [hinv.2]
      _ = (a ^ (glPrime - 2) % glPrime) % glPrime := by rw [Nat.one_mul]
      _ = a ^ (glPrime - 2) % glPrime := Nat.mod_eq_of_lt hfermLt

/-- info: 'CompressionGoldilocksEquations.glSub_eq_add_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms glSub_eq_add_mul

/-- info: 'CompressionGoldilocksEquations.glNeg_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms glNeg_eq_mul

/-- info: 'CompressionGoldilocksEquations.glIsZero_eq_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms glIsZero_eq_add

/-- info: 'CompressionGoldilocksEquations.glEq_eq_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms glEq_eq_add

/-- info: 'CompressionGoldilocksEquations.glInv_eq_fermat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms glInv_eq_fermat

@[circuit_noinline] def u32OfBytesFast (b0 b1 b2 b3 : Nat) : UInt32 :=
  let w0 := (UInt32.ofNat b0).toNat
  let w1 := (UInt32.ofNat b1).toNat
  let w2 := (UInt32.ofNat b2).toNat
  let w3 := (UInt8.ofNat b3).toNat
  UInt32.ofNat (w0 + 256 * w1 + 65536 * w2 + 16777216 * w3)

theorem u32OfBytes_eq_fast (b0 b1 b2 b3 : Nat) :
    u32OfBytes b0 b1 b2 b3 = u32OfBytesFast b0 b1 b2 b3 := by
  apply UInt32.toNat_inj.mp
  simp only [u32OfBytes, u32OfNatMod, u32OfBytesFast, UInt32.toNat_ofNat', UInt8.toNat_ofNat']
  change (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) % 4294967296 =
    (b0 % 4294967296 + 256 * (b1 % 4294967296) + 65536 * (b2 % 4294967296) +
      16777216 * (b3 % 256)) % 4294967296
  omega

/-- info: 'CompressionGoldilocksEquations.u32OfBytes_eq_fast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms u32OfBytes_eq_fast

end CompressionGoldilocksEquations
