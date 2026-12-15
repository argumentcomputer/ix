import IxMP.Field.Goldilocks

/-!
# Certified Proof-Indexed In-Place Radix-2 Goldilocks NTT (`IxMP.Field.Ntt`)

Formalized Number Theoretic Transform over the Goldilocks prime field
`𝔽_p` (`p = 2^64 - 2^32 + 1`, 2-adicity `2^32`, certified primitive root `g = 7`):

- `rootOfUnity k` (`k ≤ 32`): primitive `2^k`-th root `ω_{2^k} = 7^((p - 1) / 2^k) mod p`,
  certified by `primitive_rootOfUnity` via `Goldilocks.goldilocks_primRoot`.
- `dft`: pure reference Discrete Fourier Transform specification over `Goldilocks`.
- `bitRevPerm`, `nttInPlace`, `inttInPlace`, `polyMulNtt`: proof-indexed in-place iterative
  Cooley-Tukey radix-2 NTT, inverse NTT, and NTT polynomial multiplication (zero `Option`/`getD`,
  zero intermediate array allocations in butterfly stages).
- Formal soundness proofs (`nttInPlace_eq_dft`, `inttInPlace_nttInPlace`, `dft_pointwise_mul`,
  `cyclicConv_ntt`) live in `IxMP.Field.NttProof`.
-/

set_option autoImplicit false

namespace IxMP.Field.Ntt

open Goldilocks

/-! ## Section 1: Primitive `2^k`-th Roots of Unity (`k ≤ 32`) -/

/-- Odd cofactor `(p - 1) / 2^32 = 2^32 - 1 = 4294967295`. -/
def TWO_ADIC_COFACTOR : Nat := 4294967295

/-- Primitive `2^32`-th root of unity `7^((p - 1) / 2^32) mod p` in `Goldilocks`. -/
def TWO_ADIC_ROOT : Goldilocks := Goldilocks.pow ⟨7⟩ TWO_ADIC_COFACTOR

/-- Primitive `2^k`-th root of unity `ω_{2^k} = 7^((p - 1) / 2^k) mod p` for `k ≤ 32`,
computed by `32 - k` squarings from `TWO_ADIC_ROOT`. -/
def rootOfUnity (k : Nat) : Goldilocks :=
  Goldilocks.sqrN (32 - k) TWO_ADIC_ROOT

/-- Predicate that `ω` is a primitive `2^k`-th root of unity modulo `Goldilocks.modulus`:
`ω^(2^k) ≡ 1` and (when `1 ≤ k`) `ω^(2^(k - 1)) ≡ p - 1`. -/
def IsPrimPow2Root (k : Nat) (ω : Goldilocks) : Prop :=
  ω.toNat ^ (2 ^ k) % modulus = 1 ∧
  (1 ≤ k → ω.toNat ^ (2 ^ (k - 1)) % modulus = modulus - 1)

private theorem canonical_pow (a : Goldilocks) (e : Nat) : (Goldilocks.pow a e).Canonical := by
  unfold Goldilocks.pow
  have h : ∀ (e : Nat) (acc base : Goldilocks),
      acc.Canonical → (Goldilocks.powLoop acc base e).Canonical := by
    intro e
    induction e using Nat.strongRecOn with
    | ind e ih =>
      intro acc base hacc
      match e with
      | 0 => unfold Goldilocks.powLoop; exact hacc
      | e + 1 =>
        rw [Goldilocks.powLoop]
        apply ih ((e + 1) / 2) (Nat.div_lt_self (Nat.succ_pos e) (by decide))
        split
        · exact canonical_mul acc base
        · exact hacc
  exact h e Goldilocks.one a canonical_one

theorem canonical_twoAdicRoot : TWO_ADIC_ROOT.Canonical :=
  canonical_pow ⟨7⟩ TWO_ADIC_COFACTOR

private theorem canonical_sqrN (m : Nat) (a : Goldilocks)
    (ha : a.Canonical) : (Goldilocks.sqrN m a).Canonical := by
  induction m generalizing a with
  | zero => unfold Goldilocks.sqrN; exact ha
  | succ m ih => unfold Goldilocks.sqrN; exact ih (Goldilocks.sqr a) (canonical_sqr a)

theorem canonical_rootOfUnity (k : Nat) : (rootOfUnity k).Canonical := by
  unfold rootOfUnity
  exact canonical_sqrN (32 - k) TWO_ADIC_ROOT canonical_twoAdicRoot

theorem toNat_twoAdicRoot : TWO_ADIC_ROOT.toNat = 7 ^ TWO_ADIC_COFACTOR % modulus := by
  unfold TWO_ADIC_ROOT
  have h7 : (⟨7⟩ : Goldilocks).toNat = 7 := by decide
  rw [Goldilocks.toNat_pow, h7]

theorem toNat_rootOfUnity (k : Nat) :
    (rootOfUnity k).toNat = 7 ^ (TWO_ADIC_COFACTOR * 2 ^ (32 - k)) % modulus := by
  unfold rootOfUnity
  rw [Goldilocks.toNat_sqrN, toNat_twoAdicRoot, ← Nat.pow_mod, ← Nat.pow_mul]

private theorem sq_mod_one_iff {x : Nat} (hx : x < modulus) (hsq : x * x % modulus = 1) :
    x = 1 ∨ x = modulus - 1 := by
  by_cases h0 : x = 0
  · subst h0; simp [modulus, goldilocksMod] at hsq
  · have hprod : ((x + 1) * (x - 1)) % modulus = 0 := by
      have heq : (x + 1) * (x - 1) + 1 = x * x := by
        have h1 : x * (x - 1) + x = x * x := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hmod := congrArg (· % modulus) heq
      rw [hsq] at hmod
      have hlt := Nat.mod_lt ((x + 1) * (x - 1)) (by decide : 0 < modulus)
      rw [Nat.add_mod] at hmod
      dsimp only [modulus, goldilocksMod] at hlt hmod ⊢
      omega
    rcases mul_mod_eq_zero_of_primRoot goldilocks_primRoot hprod with h1 | h2
    · right
      dsimp only [modulus, goldilocksMod] at hx h1 ⊢
      omega
    · left
      dsimp only [modulus, goldilocksMod] at hx h2 ⊢
      omega

theorem rootOfUnity_isPrim (k : Nat) (hk : k ≤ 32) : IsPrimPow2Root k (rootOfUnity k) := by
  constructor
  · rw [toNat_rootOfUnity, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add,
      Nat.sub_add_cancel hk]
    have hexp : TWO_ADIC_COFACTOR * 2 ^ 32 = modulus - 1 := by decide
    rw [hexp]
    exact goldilocks_primRoot.2.1
  · intro hk1
    rw [toNat_rootOfUnity, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add,
      show 32 - k + (k - 1) = 31 by omega]
    have hexp : TWO_ADIC_COFACTOR * 2 ^ 31 = (modulus - 1) / 2 := by decide
    rw [hexp]
    let x := 7 ^ ((modulus - 1) / 2) % modulus
    have hxLt : x < modulus := Nat.mod_lt _ (by decide)
    have hsq : x * x % modulus = 1 := by
      dsimp only [x]
      rw [← Nat.mul_mod, ← Nat.pow_add,
        show (modulus - 1) / 2 + (modulus - 1) / 2 = modulus - 1 by decide]
      exact goldilocks_primRoot.2.1
    rcases sq_mod_one_iff hxLt hsq with h1 | hm
    · exfalso
      exact goldilocks_primRoot.2.2 ((modulus - 1) / 2) (by decide) (by decide) h1
    · exact hm

/-- **Primitive root certificate**: for `1 ≤ k ≤ 32`, `(rootOfUnity k)^(2^k) = 1` and
`(rootOfUnity k)^(2^(k - 1)) = p - 1`. -/
theorem primitive_rootOfUnity (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 32) :
    Goldilocks.pow (rootOfUnity k) (2 ^ k) = Goldilocks.one ∧
    (Goldilocks.pow (rootOfUnity k) (2 ^ (k - 1))).toNat = modulus - 1 := by
  obtain ⟨h1, h2⟩ := rootOfUnity_isPrim k hk
  refine ⟨?_, ?_⟩
  · apply eq_of_toNat_eq (canonical_pow _ _) canonical_one
    rw [Goldilocks.toNat_pow, h1, toNat_one]
  · rw [Goldilocks.toNat_pow]
    exact h2 hk1

theorem isPrimPow2Root_ne_zero {k : Nat} {ω : Goldilocks} (h : IsPrimPow2Root k ω) :
    ω.toNat ≠ 0 := by
  intro hz
  have h1 := h.1
  rw [hz, Nat.zero_pow (Nat.two_pow_pos k), Nat.zero_mod] at h1
  cases h1

theorem isPrimPow2Root_inv {k : Nat} {ω : Goldilocks} (h : IsPrimPow2Root k ω) :
    IsPrimPow2Root k (Goldilocks.inv ω) := by
  have hne := isPrimPow2Root_ne_zero h
  have hmul : (ω.toNat * (Goldilocks.inv ω).toNat) % modulus = 1 := by
    have hc := congrArg Goldilocks.toNat (Goldilocks.mul_inv_cancel hne)
    rwa [Goldilocks.toNat_mul, Goldilocks.toNat_one] at hc
  have hpowMul : ∀ n, (ω.toNat ^ n * (Goldilocks.inv ω).toNat ^ n) % modulus = 1 := fun n => by
    rw [← Nat.mul_pow, Nat.pow_mod, hmul, Nat.one_pow, Nat.mod_eq_of_lt (by decide : 1 < modulus)]
  constructor
  · have hm := hpowMul (2 ^ k)
    rw [Nat.mul_mod, h.1, Nat.one_mul, Nat.mod_mod] at hm
    exact hm
  · intro hk1
    have hm := hpowMul (2 ^ (k - 1))
    rw [Nat.mul_mod, h.2 hk1] at hm
    have hlt := Nat.mod_lt ((Goldilocks.inv ω).toNat ^ 2 ^ (k - 1)) (by decide : 0 < modulus)
    have hsq : ((Goldilocks.inv ω).toNat ^ 2 ^ (k - 1) % modulus) *
        ((Goldilocks.inv ω).toNat ^ 2 ^ (k - 1) % modulus) % modulus = 1 := by
      rw [← Nat.mul_mod, ← Nat.pow_add, ← Nat.two_mul, ← Nat.pow_succ',
        show (k - 1).succ = k by omega]
      have hm2 := hpowMul (2 ^ k)
      rw [Nat.mul_mod, h.1, Nat.one_mul, Nat.mod_mod] at hm2
      exact hm2
    rcases sq_mod_one_iff hlt hsq with h1 | hm1
    · rw [h1, Nat.mul_one, Nat.mod_eq_of_lt (by decide : modulus - 1 < modulus)] at hm
      dsimp only [modulus, goldilocksMod] at hm
      omega
    · exact hm1

theorem isPrimPow2Root_pow_ne_one {k : Nat} {ω : Goldilocks} (h : IsPrimPow2Root k ω)
    {r : Nat} (hr0 : 0 < r) (hrLt : r < 2 ^ k) :
    ω.toNat ^ r % modulus ≠ 1 := by
  intro heq
  have hk1 : 1 ≤ k := by
    cases k with
    | zero => simp at hrLt; omega
    | succ _ => omega
  -- Factor `r = 2^e * m` with `m` odd and `e < k`, so `2^(k - 1 - e) * r = m * 2^(k - 1)`.
  have hfactor : ∀ (n : Nat), 0 < n → ∃ e m, n = 2 ^ e * m ∧ m % 2 = 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hodd : n % 2 = 1
      · exact ⟨0, n, by simp, hodd⟩
      · have heven : n % 2 = 0 := by omega
        obtain ⟨e, m, hm, hmo⟩ := ih (n / 2) (Nat.div_lt_self hn (by decide)) (by omega)
        refine ⟨e + 1, m, ?_, hmo⟩
        rw [Nat.pow_succ', Nat.mul_assoc, ← hm]
        omega
  obtain ⟨e, m, hrEq, hmOdd⟩ := hfactor r hr0
  have heLt : e < k := by
    by_cases hge : k ≤ e
    · have hpow : 2 ^ k ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hge
      have hm1 : 1 ≤ m := by omega
      have hmul : 2 ^ e * 1 ≤ 2 ^ e * m := Nat.mul_le_mul_left (2 ^ e) hm1
      rw [Nat.mul_one] at hmul
      omega
    · omega
  have hpow1 : ω.toNat ^ (r * 2 ^ (k - 1 - e)) % modulus = 1 := by
    rw [Nat.pow_mul, Nat.pow_mod, heq, Nat.one_pow, Nat.mod_eq_of_lt (by decide : 1 < modulus)]
  have hexp : r * 2 ^ (k - 1 - e) = 2 ^ (k - 1) * m := by
    rw [hrEq, Nat.mul_right_comm, ← Nat.pow_add, show e + (k - 1 - e) = k - 1 by omega]
  rw [hexp, Nat.pow_mul, Nat.pow_mod, h.2 hk1] at hpow1
  have hnegPow : ∀ t, (modulus - 1) ^ (2 * t + 1) % modulus = modulus - 1 := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 from by omega, Nat.pow_add, Nat.mul_mod, ih]
      have hsq : (modulus - 1) ^ 2 % modulus = 1 := by decide
      rw [hsq, Nat.mul_one, Nat.mod_eq_of_lt (by decide : modulus - 1 < modulus)]
  have hmForm : m = 2 * (m / 2) + 1 := by omega
  rw [hmForm, hnegPow (m / 2)] at hpow1
  dsimp only [modulus, goldilocksMod] at hpow1
  omega

theorem isPrimPow2Root_pow_mod {k : Nat} {ω : Goldilocks} (h : IsPrimPow2Root k ω) (e : Nat) :
    ω.toNat ^ e % modulus = ω.toNat ^ (e % 2 ^ k) % modulus := by
  have hdiv : e = 2 ^ k * (e / 2 ^ k) + e % 2 ^ k := (Nat.div_add_mod e (2 ^ k)).symm
  conv => lhs; rw [hdiv]
  rw [Nat.pow_add, Nat.mul_mod, Nat.pow_mul, Nat.pow_mod, h.1, Nat.one_pow,
    Nat.mod_eq_of_lt (by decide : 1 < modulus), Nat.one_mul, Nat.mod_mod]

/-! ## Section 2: Finite Sums, Orthogonality, and Reference DFT -/

/-- Exact `Nat` sum `∑_{i=0}^{n-1} f i`. -/
def finSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_zero (f : Nat → Nat) : finSum 0 f = 0 := rfl

theorem finSum_succ (n : Nat) (f : Nat → Nat) : finSum (n + 1) f = finSum n f + f n := rfl

theorem finSum_const_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum_succ, ih]

theorem finSum_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i % modulus = g i % modulus) :
    finSum n f % modulus = finSum n g % modulus := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ, finSum_succ, Nat.add_mod,
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), ← Nat.add_mod]

theorem finSum_eq_of_eq {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ, finSum_succ,
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem finSum_add (n : Nat) (f g : Nat → Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    omega

theorem finSum_mul_left (n c : Nat) (f : Nat → Nat) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum_succ, finSum_succ, ih, Nat.mul_add]

theorem finSum_mul_right (n c : Nat) (f : Nat → Nat) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum_succ, finSum_succ, ih, Nat.add_mul]

theorem finSum_split_even_odd (n : Nat) (f : Nat → Nat) :
    finSum (2 * n) f = finSum n (fun i => f (2 * i)) + finSum n (fun i => f (2 * i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 from by omega,
      finSum_succ, finSum_succ, finSum_succ, finSum_succ, ih]
    omega

theorem finSum_add_split (a b : Nat) (f : Nat → Nat) :
    finSum (a + b) f = finSum a f + finSum b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [finSum]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 from by omega, finSum_succ, finSum_succ, ih, Nat.add_assoc]

theorem finSum_swap (n m : Nat) (f : Nat → Nat → Nat) :
    finSum n (fun i => finSum m (fun j => f i j)) =
      finSum m (fun j => finSum n (fun i => f i j)) := by
  induction n with
  | zero =>
    rw [finSum_zero]
    exact (finSum_const_zero m).symm
  | succ n ih =>
    rw [finSum_succ, ih, ← finSum_add]
    apply finSum_eq_of_eq
    intro j _
    rw [finSum_succ]

theorem finSum_single {n k : Nat} {f : Nat → Nat} (hk : k < n)
    (hz : ∀ i, i < n → i ≠ k → f i % modulus = 0) :
    finSum n f % modulus = f k % modulus := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [finSum_succ]
    by_cases hkn : k = n
    · subst hkn
      have h0 : finSum k f % modulus = 0 := by
        have hEq := finSum_congr (n := k) (f := f) (g := fun _ => 0) fun i hi => by
          rw [hz i (Nat.lt_succ_of_lt hi) (by omega), Nat.zero_mod]
        rw [hEq, finSum_const_zero, Nat.zero_mod]
      rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod]
    · have hk' : k < n := by omega
      rw [Nat.add_mod, ih hk' (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne),
        hz n (Nat.lt_succ_self n) (fun h => hkn h.symm), Nat.add_zero, Nat.mod_mod]

theorem finSum_shift_mod {n i : Nat} (hi : i < n) (f : Nat → Nat) :
    finSum n f = finSum n (fun m => f ((m + n - i) % n)) := by
  have hL : finSum n f = finSum (n - i) f + finSum i (fun t => f (n - i + t)) := by
    rw [← finSum_add_split, Nat.sub_add_cancel (Nat.le_of_lt hi)]
  have hR : finSum n (fun m => f ((m + n - i) % n)) =
      finSum i (fun t => f ((t + n - i) % n)) +
      finSum (n - i) (fun t => f (((i + t) + n - i) % n)) := by
    rw [← finSum_add_split, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
  have h1 : finSum i (fun t => f ((t + n - i) % n)) = finSum i (fun t => f (n - i + t)) := by
    apply finSum_eq_of_eq
    intro t ht
    congr 1
    rw [show t + n - i = n - i + t by omega, Nat.mod_eq_of_lt (by omega)]
  have h2 : finSum (n - i) (fun t => f (((i + t) + n - i) % n)) = finSum (n - i) f := by
    apply finSum_eq_of_eq
    intro t ht
    congr 1
    rw [show i + t + n - i = t + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hL, hR, h1, h2, Nat.add_comm]

theorem geom_sum_mod {k r : Nat} {ω : Goldilocks} (hω : IsPrimPow2Root k ω)
    (hr0 : 0 < r) (hrLt : r < 2 ^ k) :
    finSum (2 ^ k) (fun j => ω.toNat ^ (r * j)) % modulus = 0 := by
  let N := 2 ^ k
  let S := finSum N (fun j => ω.toNat ^ (r * j))
  let w := ω.toNat ^ r % modulus
  have hwNe : w ≠ 1 := isPrimPow2Root_pow_ne_one hω hr0 hrLt
  have hwLt : w < modulus := Nat.mod_lt _ (by decide)
  -- Show `w * S ≡ S (mod p)` via telescoping shift `j ↦ j + 1`.
  have hshift : (w * S) % modulus = S % modulus := by
    have hmul : (w * S) % modulus =
        finSum N (fun j => ω.toNat ^ (r * (j + 1))) % modulus := by
      dsimp only [w, S]
      rw [Nat.mod_mul_mod, ← finSum_mul_left]
      apply finSum_congr
      intro j _
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (ω.toNat ^ (r * j))]
    rw [hmul]
    have hNpos : 0 < N := Nat.two_pow_pos k
    have h1 : finSum N (fun j => ω.toNat ^ (r * (j + 1))) =
        finSum (N - 1) (fun j => ω.toNat ^ (r * (j + 1))) + ω.toNat ^ (r * N) := by
      conv => lhs; rw [show N = (N - 1) + 1 by omega]
      rw [finSum_succ, Nat.sub_add_cancel hNpos]
    have h2 : S = 1 + finSum (N - 1) (fun j => ω.toNat ^ (r * (j + 1))) := by
      dsimp only [S]
      have hsp := finSum_add_split 1 (N - 1) (fun j => ω.toNat ^ (r * j))
      rw [show 1 + (N - 1) = N by omega] at hsp
      rw [hsp, finSum_succ, finSum_zero]
      simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero]
      congr 1
      apply finSum_eq_of_eq
      intro j _
      rw [Nat.add_comm 1 j]
    have htop : ω.toNat ^ (r * N) % modulus = 1 := by
      rw [Nat.mul_comm r N, Nat.pow_mul, Nat.pow_mod, hω.1, Nat.one_pow,
        Nat.mod_eq_of_lt (by decide : 1 < modulus)]
    rw [h1, h2, Nat.add_mod, htop, Nat.add_comm _ 1, Nat.add_mod_mod]
  -- Hence `((w + p - 1) * S) % p = 0`, and `w + p - 1 ≢ 0 (mod p)`.
  have hprod : ((w + modulus - 1) * S) % modulus = 0 := by
    have heq : (w + modulus - 1) * S + S = w * S + modulus * S := by
      have h1 : (w + modulus - 1) + 1 = w + modulus := by
        dsimp only [modulus, goldilocksMod]; omega
      calc (w + modulus - 1) * S + S
        _ = ((w + modulus - 1) + 1) * S := by rw [Nat.add_mul, Nat.one_mul]
        _ = (w + modulus) * S := by rw [h1]
        _ = w * S + modulus * S := Nat.add_mul w modulus S
    have hm := congrArg (· % modulus) heq
    rw [Nat.add_mod (w * S), Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, hshift,
      Nat.add_mod ((w + modulus - 1) * S)] at hm
    have hA := Nat.mod_lt ((w + modulus - 1) * S) (by decide : 0 < modulus)
    have hB := Nat.mod_lt S (by decide : 0 < modulus)
    dsimp only [modulus, goldilocksMod] at hA hB hm ⊢
    omega
  rcases mul_mod_eq_zero_of_primRoot goldilocks_primRoot hprod with hw0 | hS0
  · exfalso
    dsimp only [modulus, goldilocksMod] at hwLt hwNe hw0
    omega
  · exact hS0

/-- `j`-th DFT residue `(∑_{i=0}^{a.size-1} a[i] · ω^(i·j)) mod p`. -/
def dftVal (ω : Goldilocks) (a : Array Goldilocks) (j : Nat) : Nat :=
  (finSum a.size fun i =>
    if h : i < a.size then a[i].toNat * (ω.toNat ^ (i * j) % modulus) else 0) % modulus

theorem dftVal_eq_of_size {ω : Goldilocks} {a : Array Goldilocks} {n : Nat}
    (hsz : a.size = n) (j : Nat) :
    dftVal ω a j =
      (finSum n fun i =>
        if h : i < n then (a[i]'(hsz ▸ h)).toNat * (ω.toNat ^ (i * j) % modulus) else 0) %
        modulus := by
  subst hsz; rfl

/-- Pure reference Discrete Fourier Transform over `Goldilocks`. -/
def dft (ω : Goldilocks) (a : Array Goldilocks) : Array Goldilocks :=
  Array.ofFn (n := a.size) fun j => Goldilocks.ofNat (dftVal ω a j.val)

theorem dft_size (ω : Goldilocks) (a : Array Goldilocks) : (dft ω a).size = a.size := by
  unfold dft; exact Array.size_ofFn

theorem dft_canonical (ω : Goldilocks) (a : Array Goldilocks) (j : Nat)
    (hj : j < (dft ω a).size) : ((dft ω a)[j]'hj).Canonical := by
  unfold dft at hj ⊢
  simp only [Array.getElem_ofFn]
  exact canonical_ofNat _

theorem dft_get_toNat (ω : Goldilocks) (a : Array Goldilocks) (j : Nat)
    (hj : j < (dft ω a).size) : ((dft ω a)[j]'hj).toNat = dftVal ω a j := by
  unfold dft at hj ⊢
  simp only [Array.getElem_ofFn]
  rw [toNat_ofNat]
  unfold dftVal
  exact Nat.mod_mod _ _

/-! ## Section 3: Bit-Reversal Permutation (Proof-Indexed In-Place) -/

theorem arr_get_set_self {α : Type} {a : Array α} {i : Nat} {v : α}
    {hi : i < a.size} {hi' : i < (a.set i v hi).size} :
    (a.set i v hi)[i]'hi' = v :=
  Array.getElem_set_self hi

theorem arr_get_set_ne {α : Type} {a : Array α} {i j : Nat} {v : α}
    {hi : i < a.size} {hj : j < (a.set i v hi).size} (hne : i ≠ j) :
    (a.set i v hi)[j]'hj = a[j]'(by rw [Array.size_set] at hj; exact hj) :=
  Array.getElem_set_ne hi (by rw [Array.size_set] at hj; exact hj) hne

theorem arr_get_congr_coll {α : Type} {a b : Array α} {i : Nat}
    (hab : a = b) (ha : i < a.size) :
    a[i]'ha = b[i]'(hab ▸ ha) := by
  subst hab; rfl

theorem arr_get_congr_idx {α : Type} {a : Array α} {i j : Nat}
    (hij : i = j) (hi : i < a.size) :
    a[i]'hi = a[j]'(hij ▸ hi) := by
  subst hij; rfl

/-- Reverse the lowest `k` bits of `x`. -/
def bitRev : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => bitRev k (x / 2) + (x % 2) * 2 ^ k

theorem bitRev_zero (x : Nat) : bitRev 0 x = 0 := rfl

theorem bitRev_succ (k x : Nat) : bitRev (k + 1) x = bitRev k (x / 2) + (x % 2) * 2 ^ k := rfl

theorem bitRev_lt : ∀ (k x : Nat), bitRev k x < 2 ^ k
  | 0, _ => by rw [bitRev_zero]; decide
  | k + 1, x => by
    rw [bitRev_succ]
    have ih := bitRev_lt k (x / 2)
    have hbit : x % 2 ≤ 1 := by omega
    rw [Nat.pow_succ]
    have hm : x % 2 * 2 ^ k ≤ 2 ^ k := by
      calc x % 2 * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hbit
        _ = 2 ^ k := Nat.one_mul _
    omega

theorem bitRev_even (k x : Nat) : bitRev (k + 1) (2 * x) = bitRev k x := by
  rw [bitRev_succ, Nat.mul_div_right x (by decide : 0 < 2), Nat.mul_mod_right, Nat.zero_mul,
    Nat.add_zero]

theorem bitRev_odd (k x : Nat) : bitRev (k + 1) (2 * x + 1) = bitRev k x + 2 ^ k := by
  rw [bitRev_succ]
  have hd : (2 * x + 1) / 2 = x := by omega
  have hm : (2 * x + 1) % 2 = 1 := by omega
  rw [hd, hm, Nat.one_mul]

theorem bitRev_bitRev : ∀ (k x : Nat), x < 2 ^ k → bitRev k (bitRev k x) = x
  | 0, x, hx => by rw [bitRev_zero]; simp at hx; omega
  | k + 1, x, hx => by
    have hdivLt : x / 2 < 2 ^ k := by rw [Nat.pow_succ] at hx; omega
    have hstep : ∀ (m y b : Nat), y < 2 ^ m → b < 2 →
        bitRev (m + 1) (y + b * 2 ^ m) = 2 * bitRev m y + b := by
      intro m
      induction m with
      | zero =>
        intro y b hy hb
        have hy0 : y = 0 := by simp at hy; omega
        subst hy0
        rw [bitRev_succ, bitRev_zero, bitRev_zero]
        simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.mul_zero]
        exact Nat.mod_eq_of_lt hb
      | succ m ihm =>
        intro y b hy hb
        conv => lhs; rw [bitRev_succ]
        conv => rhs; rw [bitRev_succ]
        have hdiv : (y + b * 2 ^ (m + 1)) / 2 = y / 2 + b * 2 ^ m := by
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
        have hmod : (y + b * 2 ^ (m + 1)) % 2 = y % 2 := by
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mod, Nat.mul_mod_left, Nat.add_zero,
            Nat.mod_mod]
        rw [hdiv, hmod, ihm (y / 2) b (by rw [Nat.pow_succ] at hy; omega) hb,
          Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm (y % 2) 2, Nat.mul_assoc]
        omega
    conv => lhs; arg 2; rw [bitRev_succ]
    rw [hstep k (bitRev k (x / 2)) (x % 2) (bitRev_lt k (x / 2)) (by omega),
      bitRev_bitRev k (x / 2) hdivLt]
    omega

theorem bitRev_split (s k b j : Nat) (hsk : s ≤ k) (hj : j < 2 ^ s) :
    bitRev k (b * 2 ^ s + j) = bitRev (k - s) b + bitRev s j * 2 ^ (k - s) := by
  induction s generalizing k j with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, Nat.sub_zero] at hj ⊢
    have hj0 : j = 0 := by omega
    subst hj0
    rw [bitRev_zero]
    simp
  | succ s ih =>
    have hkPos : 1 ≤ k := by omega
    have hkEq : k = (k - 1) + 1 := by omega
    conv => lhs; rw [hkEq]
    rw [bitRev_succ, bitRev_succ]
    have hdiv : (b * 2 ^ (s + 1) + j) / 2 = b * 2 ^ s + j / 2 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (b * 2 ^ s) 2,
        Nat.mul_add_div (by decide : 0 < 2)]
    have hmod : (b * 2 ^ (s + 1) + j) % 2 = j % 2 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (b * 2 ^ s) 2, Nat.mul_add_mod]
    have hj' : j / 2 < 2 ^ s := by rw [Nat.pow_succ] at hj; omega
    rw [hdiv, hmod, ih (k - 1) (j / 2) (by omega) hj']
    have hsub : k - 1 - s = k - (s + 1) := by omega
    rw [hsub]
    have hpow : 2 ^ (k - 1) = 2 ^ s * 2 ^ (k - (s + 1)) := by
      rw [← Nat.pow_add, show s + (k - (s + 1)) = k - 1 by omega]
    rw [hpow, Nat.add_mul, Nat.add_assoc, ← Nat.mul_assoc]

/-- Proof-indexed in-place bit-reversal swap loop. -/
def bitRevLoop (k : Nat) (a : Array Goldilocks) (hsz : a.size = 2 ^ k) :
    Nat → Nat → Array Goldilocks
  | 0, _ => a
  | rem + 1, i =>
    if hi : i < 2 ^ k then
      let j := bitRev k i
      let a' :=
        if i < j then
          have hi' : i < a.size := hsz ▸ hi
          have hj' : j < a.size := hsz ▸ bitRev_lt k i
          let xi := a[i]'hi'
          let xj := a[j]'hj'
          let a1 := a.set i xj hi'
          a1.set j xi (by rw [Array.size_set]; exact hj')
        else a
      have hsz' : a'.size = 2 ^ k := by
        dsimp only [a']
        split
        · rw [Array.size_set, Array.size_set, hsz]
        · exact hsz
      bitRevLoop k a' hsz' rem (i + 1)
    else a

/-- Proof-indexed in-place bit-reversal permutation on a power-of-2 array. -/
def bitRevPerm (k : Nat) (a : Array Goldilocks) (hsz : a.size = 2 ^ k) : Array Goldilocks :=
  bitRevLoop k a hsz (2 ^ k) 0

theorem bitRevLoop_size (k : Nat) : ∀ (rem i : Nat) (a : Array Goldilocks) (hsz : a.size = 2 ^ k),
    (bitRevLoop k a hsz rem i).size = 2 ^ k
  | 0, _, _, hsz => hsz
  | rem + 1, i, a, hsz => by
    unfold bitRevLoop
    split
    · exact bitRevLoop_size k rem (i + 1) _ _
    · exact hsz

theorem bitRevPerm_size (k : Nat) (a : Array Goldilocks) (hsz : a.size = 2 ^ k) :
    (bitRevPerm k a hsz).size = 2 ^ k :=
  bitRevLoop_size k (2 ^ k) 0 a hsz

private theorem bitRevLoop_get (k : Nat) (orig : Array Goldilocks) (horig : orig.size = 2 ^ k) :
    ∀ (rem i : Nat) (a : Array Goldilocks) (hsz : a.size = 2 ^ k),
      i + rem = 2 ^ k →
      (∀ (x : Nat) (hx : x < 2 ^ k),
        a[x]'(hsz ▸ hx) =
          if x < i ∨ bitRev k x < i then orig[bitRev k x]'(horig ▸ bitRev_lt k x)
          else orig[x]'(horig ▸ hx)) →
      ∀ (x : Nat) (hx : x < 2 ^ k),
        (bitRevLoop k a hsz rem i)[x]'(bitRevLoop_size k rem i a hsz ▸ hx) =
          orig[bitRev k x]'(horig ▸ bitRev_lt k x)
  | 0, i, a, hsz, hsum, hinv, x, hx => by
    unfold bitRevLoop
    have hxi : x < i := by omega
    have := hinv x hx
    simp only [hxi, true_or, ↓reduceIte] at this
    exact this
  | rem + 1, i, a, hsz, hsum, hinv, x, hx => by
    have hi : i < 2 ^ k := by omega
    unfold bitRevLoop
    simp only [hi, ↓reduceDIte]
    apply bitRevLoop_get k orig horig rem (i + 1) _ _ (by omega) _ x hx
    intro y hy
    by_cases hlt : i < bitRev k i
    · simp only [hlt, ↓reduceIte]
      have hbi : bitRev k (bitRev k i) = i := bitRev_bitRev k i hi
      by_cases hyj : y = bitRev k i
      · subst hyj
        rw [arr_get_set_self]
        have hcond : bitRev k i < i + 1 ∨ bitRev k (bitRev k i) < i + 1 := by omega
        rw [ite_eq_left hcond]
        have hprev := hinv i hi
        have hnot : ¬ (i < i ∨ bitRev k i < i) := by omega
        rw [ite_eq_right hnot] at hprev
        rw [hprev]
        congr 1
        exact hbi.symm
      · rw [arr_get_set_ne (by omega)]
        by_cases hyi : y = i
        · subst y
          rw [arr_get_set_self]
          have hcond : i < i + 1 ∨ bitRev k i < i + 1 := Or.inl (by omega)
          rw [ite_eq_left hcond]
          have hprev := hinv (bitRev k i) (bitRev_lt k i)
          have hnot : ¬ (bitRev k i < i ∨ bitRev k (bitRev k i) < i) := by omega
          rw [ite_eq_right hnot] at hprev
          exact hprev
        · rw [arr_get_set_ne (by omega)]
          rw [hinv y hy]
          have hneRev : bitRev k y ≠ i := fun h =>
            hyj (by rw [← bitRev_bitRev k y hy, h])
          have hiff : (y < i ∨ bitRev k y < i) ↔ (y < i + 1 ∨ bitRev k y < i + 1) := by omega
          by_cases hc : y < i ∨ bitRev k y < i
          · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
          · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]
    · simp only [hlt, ↓reduceIte]
      rw [hinv y hy]
      by_cases hyi : y = i
      · subst y
        have hcond : i < i + 1 ∨ bitRev k i < i + 1 := Or.inl (by omega)
        rw [ite_eq_left hcond]
        by_cases heq : bitRev k i = i
        · have hnot : ¬ (i < i ∨ bitRev k i < i) := by omega
          rw [ite_eq_right hnot]
          congr 1; exact heq.symm
        · have hlt' : bitRev k i < i := by omega
          rw [ite_eq_left (Or.inr hlt')]
      · by_cases hry : bitRev k y = i
        · have hyEq : y = bitRev k i := by rw [← bitRev_bitRev k y hy, hry]
          have hlt' : y < i := by omega
          rw [ite_eq_left (Or.inl hlt'), ite_eq_left (Or.inl (by omega))]
        · have hiff : (y < i ∨ bitRev k y < i) ↔ (y < i + 1 ∨ bitRev k y < i + 1) := by omega
          by_cases hc : y < i ∨ bitRev k y < i
          · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
          · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]

theorem bitRevPerm_get (k : Nat) (a : Array Goldilocks) (hsz : a.size = 2 ^ k)
    (x : Nat) (hx : x < 2 ^ k) :
    (bitRevPerm k a hsz)[x]'(bitRevPerm_size k a hsz ▸ hx) =
      a[bitRev k x]'(hsz ▸ bitRev_lt k x) := by
  apply bitRevLoop_get k a hsz (2 ^ k) 0 a hsz (Nat.zero_add _) _ x hx
  intro y hy
  have hnot : ¬ (y < 0 ∨ bitRev k y < 0) := by omega
  rw [ite_eq_right hnot]

/-! ## Section 4: Proof-Indexed In-Place Cooley-Tukey Radix-2 Butterfly & NTT -/

/-- Inner butterfly loop for one block `[base, base + 2 * half)`, updating pairs
`(base + j, base + j + half)` in place with running twiddle `w = wStep^j`. -/
def butterflyInner (a : Array Goldilocks) (n : Nat) (hsz : a.size = n)
    (base half : Nat) (hblk : base + 2 * half ≤ n) (wStep : Goldilocks) :
    Nat → Nat → Goldilocks → Array Goldilocks
  | 0, _, _ => a
  | rem + 1, j, w =>
    if hj : j < half then
      have hu : base + j < a.size := by omega
      have hv : base + j + half < a.size := by omega
      let x := a[base + j]'hu
      let y := Goldilocks.mul (a[base + j + half]'hv) w
      let a1 := a.set (base + j) (Goldilocks.add x y) hu
      have hv1 : base + j + half < a1.size := by rw [Array.size_set]; exact hv
      let a2 := a1.set (base + j + half) (Goldilocks.sub x y) hv1
      have hsz2 : a2.size = n := by rw [Array.size_set, Array.size_set, hsz]
      butterflyInner a2 n hsz2 base half hblk wStep rem (j + 1) (Goldilocks.mul w wStep)
    else a

theorem butterflyInner_size (n base half : Nat) (hblk : base + 2 * half ≤ n) (wStep : Goldilocks) :
    ∀ (rem j : Nat) (w : Goldilocks) (a : Array Goldilocks) (hsz : a.size = n),
      (butterflyInner a n hsz base half hblk wStep rem j w).size = n
  | 0, _, _, _, hsz => hsz
  | rem + 1, j, w, a, hsz => by
    unfold butterflyInner
    split
    · exact butterflyInner_size n base half hblk wStep rem (j + 1) _ _ _
    · exact hsz

/-- Outer block loop for one radix-2 butterfly stage of half-size `half`. -/
def butterflyBlocks (a : Array Goldilocks) (n : Nat) (hsz : a.size = n)
    (half : Nat) (wStep : Goldilocks) : Nat → Nat → Array Goldilocks
  | 0, _ => a
  | rem + 1, base =>
    if hblk : base + 2 * half ≤ n then
      let a' := butterflyInner a n hsz base half hblk wStep half 0 Goldilocks.one
      have hsz' : a'.size = n :=
        butterflyInner_size n base half hblk wStep half 0 Goldilocks.one a hsz
      butterflyBlocks a' n hsz' half wStep rem (base + 2 * half)
    else a

theorem butterflyBlocks_size (n half : Nat) (wStep : Goldilocks) :
    ∀ (rem base : Nat) (a : Array Goldilocks) (hsz : a.size = n),
      (butterflyBlocks a n hsz half wStep rem base).size = n
  | 0, _, _, hsz => hsz
  | rem + 1, base, a, hsz => by
    unfold butterflyBlocks
    split
    · exact butterflyBlocks_size n half wStep rem (base + 2 * half) _ _
    · exact hsz

/-- Iterative Cooley-Tukey butterfly stages `s = 0, 1, ..., k - 1`. -/
def nttStages (k : Nat) (ω : Goldilocks) (a : Array Goldilocks) (hsz : a.size = 2 ^ k) :
    Nat → Nat → Array Goldilocks
  | 0, _ => a
  | rem + 1, s =>
    let half := 2 ^ s
    let numBlocks := 2 ^ (k - 1 - s)
    let wStep := Goldilocks.sqrN (k - 1 - s) ω
    let a' := butterflyBlocks a (2 ^ k) hsz half wStep numBlocks 0
    have hsz' : a'.size = 2 ^ k := butterflyBlocks_size (2 ^ k) half wStep numBlocks 0 a hsz
    nttStages k ω a' hsz' rem (s + 1)

theorem nttStages_size (k : Nat) (ω : Goldilocks) :
    ∀ (rem s : Nat) (a : Array Goldilocks) (hsz : a.size = 2 ^ k),
      (nttStages k ω a hsz rem s).size = 2 ^ k
  | 0, _, _, hsz => hsz
  | rem + 1, s, a, hsz => by
    unfold nttStages
    exact nttStages_size k ω rem (s + 1) _ _

/-- Proof-indexed in-place radix-2 NTT core with arbitrary primitive `2^k`-th root `ω`. -/
def nttCore (k : Nat) (ω : Goldilocks) (a : Array Goldilocks) (hsz : a.size = 2 ^ k) :
    Array Goldilocks :=
  match k with
  | 0 =>
    have h0 : 0 < a.size := by rw [hsz]; decide
    a.set 0 (a[0]'h0).canonicalize h0
  | k' + 1 =>
    let rev := bitRevPerm (k' + 1) a hsz
    nttStages (k' + 1) ω rev (bitRevPerm_size (k' + 1) a hsz) (k' + 1) 0

theorem nttCore_size (k : Nat) (ω : Goldilocks) (a : Array Goldilocks) (hsz : a.size = 2 ^ k) :
    (nttCore k ω a hsz).size = 2 ^ k := by
  cases k with
  | zero => unfold nttCore; rw [Array.size_set, hsz]
  | succ k' => unfold nttCore; exact nttStages_size (k' + 1) ω (k' + 1) 0 _ _

/-- Proof-indexed in-place forward radix-2 NTT over `Goldilocks` (`a.size = 2^k`, `k ≤ 32`). -/
def nttInPlace (k : Nat) (a : Array Goldilocks) (hsz : a.size = 2 ^ k) : Array Goldilocks :=
  nttCore k (rootOfUnity k) a hsz

/-- Proof-indexed in-place scalar multiplication loop. -/
def scaleInPlaceLoop (s : Goldilocks) (a : Array Goldilocks) (n : Nat) (hsz : a.size = n) :
    Nat → Nat → Array Goldilocks
  | 0, _ => a
  | rem + 1, i =>
    if hi : i < n then
      have hi' : i < a.size := hsz ▸ hi
      let a' := a.set i (Goldilocks.mul (a[i]'hi') s) hi'
      have hsz' : a'.size = n := by rw [Array.size_set, hsz]
      scaleInPlaceLoop s a' n hsz' rem (i + 1)
    else a

theorem scaleInPlaceLoop_size (s : Goldilocks) (n : Nat) :
    ∀ (rem i : Nat) (a : Array Goldilocks) (hsz : a.size = n),
      (scaleInPlaceLoop s a n hsz rem i).size = n
  | 0, _, _, hsz => hsz
  | rem + 1, i, a, hsz => by
    unfold scaleInPlaceLoop
    split
    · exact scaleInPlaceLoop_size s n rem (i + 1) _ _
    · exact hsz

/-- Proof-indexed in-place scaling `a[i] ← a[i] * s`. -/
def scaleInPlace (s : Goldilocks) (a : Array Goldilocks) : Array Goldilocks :=
  scaleInPlaceLoop s a a.size rfl a.size 0

theorem scaleInPlace_size (s : Goldilocks) (a : Array Goldilocks) :
    (scaleInPlace s a).size = a.size :=
  scaleInPlaceLoop_size s a.size a.size 0 a rfl

/-- Proof-indexed in-place inverse radix-2 NTT over `Goldilocks` (`a.size = 2^k`, `k ≤ 32`). -/
def inttInPlace (k : Nat) (a : Array Goldilocks) (hsz : a.size = 2 ^ k) : Array Goldilocks :=
  let ωInv := Goldilocks.inv (rootOfUnity k)
  let invN := Goldilocks.inv (Goldilocks.ofNat (2 ^ k))
  scaleInPlace invN (nttCore k ωInv a hsz)

theorem inttInPlace_size (k : Nat) (a : Array Goldilocks) (hsz : a.size = 2 ^ k) :
    (inttInPlace k a hsz).size = 2 ^ k := by
  unfold inttInPlace
  rw [scaleInPlace_size, nttCore_size]

/-- Proof-indexed in-place pointwise multiplication loop `a[i] ← a[i] * b[i]`. -/
def pointMulLoop (a b : Array Goldilocks) (n : Nat) (ha : a.size = n) (hb : b.size = n) :
    Nat → Nat → Array Goldilocks
  | 0, _ => a
  | rem + 1, i =>
    if hi : i < n then
      have hia : i < a.size := ha ▸ hi
      have hib : i < b.size := hb ▸ hi
      let a' := a.set i (Goldilocks.mul (a[i]'hia) (b[i]'hib)) hia
      have ha' : a'.size = n := by rw [Array.size_set, ha]
      pointMulLoop a' b n ha' hb rem (i + 1)
    else a

theorem pointMulLoop_size (b : Array Goldilocks) (n : Nat) (hb : b.size = n) :
    ∀ (rem i : Nat) (a : Array Goldilocks) (ha : a.size = n),
      (pointMulLoop a b n ha hb rem i).size = n
  | 0, _, _, ha => ha
  | rem + 1, i, a, ha => by
    unfold pointMulLoop
    split
    · exact pointMulLoop_size b n hb rem (i + 1) _ _
    · exact ha

/-- Proof-indexed in-place pointwise product `c[i] = a[i] * b[i]`. -/
def pointwiseMul (a b : Array Goldilocks) (n : Nat) (ha : a.size = n) (hb : b.size = n) :
    Array Goldilocks :=
  pointMulLoop a b n ha hb n 0

theorem pointwiseMul_size (a b : Array Goldilocks) (n : Nat) (ha : a.size = n) (hb : b.size = n) :
    (pointwiseMul a b n ha hb).size = n :=
  pointMulLoop_size b n hb n 0 a ha

/-- Smallest `k` such that `n ≤ 2 ^ k`. -/
def nextLog2Aux (n : Nat) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k => if n ≤ 2 ^ k then k else nextLog2Aux n fuel (k + 1)

def nextLog2 (n : Nat) : Nat := nextLog2Aux n 32 0

private def zeroPadLoop (src : Array Goldilocks) (n : Nat) :
    Nat → Array Goldilocks → Array Goldilocks
  | 0, out => out
  | rem + 1, out =>
    let i := out.size
    let v := if h : i < src.size then src[i]'h else Goldilocks.zero
    zeroPadLoop src n rem (out.push v)

private theorem zeroPadLoop_size (src : Array Goldilocks) (n : Nat) :
    ∀ (rem : Nat) (out : Array Goldilocks),
      (zeroPadLoop src n rem out).size = out.size + rem
  | 0, out => by unfold zeroPadLoop; simp
  | rem + 1, out => by
    unfold zeroPadLoop
    rw [zeroPadLoop_size src n rem (out.push _), Array.size_push]
    omega

/-- Zero-pad `src` to exact length `n`. -/
def zeroPad (src : Array Goldilocks) (n : Nat) : Array Goldilocks :=
  zeroPadLoop src n n (Array.emptyWithCapacity n)

theorem zeroPad_size (src : Array Goldilocks) (n : Nat) : (zeroPad src n).size = n := by
  unfold zeroPad
  rw [zeroPadLoop_size]
  simp

/-- Polynomial multiplication over `Goldilocks` via in-place radix-2 NTT (`O(n log n)`). -/
def polyMulNtt (a b : Array Goldilocks) : Array Goldilocks :=
  if a.isEmpty || b.isEmpty then #[]
  else
    let outLen := a.size + b.size - 1
    let k := nextLog2 outLen
    let n := 2 ^ k
    let pa := zeroPad a n
    let pb := zeroPad b n
    let fa := nttInPlace k pa (zeroPad_size a n)
    let fb := nttInPlace k pb (zeroPad_size b n)
    let fc := pointwiseMul fa fb n (nttCore_size k _ pa _) (nttCore_size k _ pb _)
    let c := inttInPlace k fc (pointwiseMul_size fa fb n _ _)
    c.extract 0 outLen


theorem nttInPlace_size (k : Nat) (a : Array Goldilocks) (hsz : a.size = 2 ^ k) :
    (nttInPlace k a hsz).size = 2 ^ k := by
  unfold nttInPlace
  exact nttCore_size k (rootOfUnity k) a hsz

/-- Exact cyclic convolution `(a ★ b)[m] = ∑_{i=0}^{n-1} a[i] · b[(m + n - i) % n] mod p`. -/
def cyclicConv (a b : Array Goldilocks) (n : Nat) (ha : a.size = n) (hb : b.size = n) :
    Array Goldilocks :=
  Array.ofFn (n := n) fun m =>
    Goldilocks.ofNat
      ((finSum n fun i =>
        if hi : i < n then
          let r := (m.val + n - i) % n
          have hr : r < n := Nat.mod_lt _ (by omega)
          (a[i]'(ha ▸ hi)).toNat * (b[r]'(hb ▸ hr)).toNat
        else 0) % modulus)

theorem cyclicConv_size (a b : Array Goldilocks) (n : Nat) (ha : a.size = n) (hb : b.size = n) :
    (cyclicConv a b n ha hb).size = n := by
  unfold cyclicConv; exact Array.size_ofFn

theorem cyclicConv_canonical (a b : Array Goldilocks) (n : Nat) (ha : a.size = n) (hb : b.size = n)
    (i : Nat) (hi : i < (cyclicConv a b n ha hb).size) :
    ((cyclicConv a b n ha hb)[i]'hi).Canonical := by
  unfold cyclicConv at hi ⊢; simp only [Array.getElem_ofFn]; exact canonical_ofNat _

theorem cyclicConv_get_toNat (a b : Array Goldilocks) (n : Nat) (ha : a.size = n)
    (hb : b.size = n) (m : Nat) (hm : m < (cyclicConv a b n ha hb).size) :
    ((cyclicConv a b n ha hb)[m]'hm).toNat =
      (finSum n fun i =>
        if hi : i < n then
          let r := (m + n - i) % n
          have hr : r < n := Nat.mod_lt _ (by omega)
          (a[i]'(ha ▸ hi)).toNat * (b[r]'(hb ▸ hr)).toNat
        else 0) % modulus := by
  unfold cyclicConv at hm ⊢
  simp only [Array.getElem_ofFn, toNat_ofNat, Nat.mod_mod]

end IxMP.Field.Ntt
