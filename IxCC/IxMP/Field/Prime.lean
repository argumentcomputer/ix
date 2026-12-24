/-!
# Certified Primality & Fermat's Little Theorem (`IxMP.Field.Prime`)

Provides a self-contained, kernel-checked Pratt primality certificate engine using 4-bit
nibble modular exponentiation chains (`checkPow16`), proving:
- `IsPrime p` (`2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p`)
- `HasPrimRoot p g` (multiplicative order of `g` modulo `p` equals `p - 1`)
- `fermat_of_primRoot` (`a % p ≠ 0 → a ^ (p - 1) % p = 1`)
- `mul_inv_of_primRoot` (`a % p ≠ 0 → (a * (a ^ (p - 2) % p)) % p = 1`)
- `mul_mod_eq_zero_of_primRoot` (`a * b % p = 0 → a % p = 0 ∨ b % p = 0`)
- `isPrime_of_primRoot` (`IsPrime p`)

Every certificate reduces to concrete `Nat` arithmetic checked by `rfl`/`decide` in the Lean
kernel with zero `sorry` and strictly standard axioms.
-/

set_option autoImplicit false

namespace IxMP.Field

/-! ## Kernel-checked 4-bit modular exponentiation chains -/

/-- Compute `x ^ 4 % m` in two squarings. -/
def pow4Mod (m x : Nat) : Nat :=
  let x2 := (x * x) % m
  (x2 * x2) % m

/-- Compute `x ^ 16 % m` in four squarings. -/
def pow16Mod (m x : Nat) : Nat :=
  pow4Mod m (pow4Mod m x)

/-- Verify a flat list of `(nibble, nextRem)` steps establishing `base ^ targetE % m = targetR % m`
without deep thunk nesting in the kernel. -/
def checkPow16 (m base targetE targetR : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | curE, curR, [] => (curE == targetE) && (curR == targetR)
  | curE, curR, (nib, nextR) :: rest =>
    ((pow16Mod m curR * (base ^ nib % m)) % m == nextR) &&
    checkPow16 m base targetE targetR (curE * 16 + nib) nextR rest

private theorem pow4Mod_eq (m x : Nat) : pow4Mod m x = x ^ 4 % m := by
  unfold pow4Mod
  dsimp only
  rw [Nat.mul_mod (x * x % m), Nat.mod_mod, ← Nat.mul_mod]
  have h : (x * x) * (x * x) = x ^ 4 := by
    rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add, Nat.pow_two]
  rw [h]

private theorem pow16Mod_eq (m x : Nat) : pow16Mod m x = x ^ 16 % m := by
  unfold pow16Mod
  rw [pow4Mod_eq, pow4Mod_eq, ← Nat.pow_mod (x ^ 4) 4 m, ← Nat.pow_mul]

/-- Soundness of `checkPow16`: a verified chain proves `base ^ targetE % m = targetR % m`. -/
theorem checkPow16_sound (m base targetE targetR : Nat) :
    ∀ (curE curR : Nat) (cert : List (Nat × Nat)),
      base ^ curE % m = curR % m →
      checkPow16 m base targetE targetR curE curR cert = true →
      base ^ targetE % m = targetR % m
  | curE, curR, [], hinv, hchk => by
    unfold checkPow16 at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rw [← hchk.1, ← hchk.2]
    exact hinv
  | curE, curR, (nib, nextR) :: rest, hinv, hchk => by
    unfold checkPow16 at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    apply checkPow16_sound m base targetE targetR (curE * 16 + nib) nextR rest _ hchk.2
    rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (base ^ curE) 16 m, hinv,
      ← Nat.pow_mod curR 16 m, ← pow16Mod_eq, hchk.1]
    rw [← hchk.1, Nat.mod_mod]

/-- Entrypoint for a 0-started certificate (`base ^ 0 % m = 1 % m`). -/
theorem pow_mod_of_cert (m base targetE targetR : Nat) (cert : List (Nat × Nat))
    (h : checkPow16 m base targetE targetR 0 1 cert = true) :
    base ^ targetE % m = targetR % m :=
  checkPow16_sound m base targetE targetR 0 1 cert (by rw [Nat.pow_zero]) h

/-- Corollary when `targetR < m`. -/
theorem pow_mod_eq_of_cert (m base targetE targetR : Nat) (cert : List (Nat × Nat))
    (hlt : targetR < m) (h : checkPow16 m base targetE targetR 0 1 cert = true) :
    base ^ targetE % m = targetR := by
  rw [pow_mod_of_cert m base targetE targetR cert h, Nat.mod_eq_of_lt hlt]

/-! ## Primality & small-prime checker -/

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private def noDivFrom (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, d => if n % d == 0 then false else noDivFrom n k (d + 1)

/-- Trial-division primality check for small primes (`n ≤ 257`). -/
def checkSmallPrime (n : Nat) : Bool :=
  (2 ≤ n) && noDivFrom n (n - 2) 2

private theorem noDivFrom_sound (n : Nat) : ∀ (k d : Nat),
    noDivFrom n k d = true → ∀ x, d ≤ x → x < d + k → ¬ (x ∣ n)
  | 0, _, _, _, hx1, hx2 => by omega
  | k + 1, d, h, x, hx1, hx2 => by
    unfold noDivFrom at h
    by_cases hmod : n % d = 0
    · have hbeq : (n % d == 0) = true := beq_iff_eq.mpr hmod
      rw [hbeq] at h
      cases h
    · have hbeq : (n % d == 0) = false := beq_eq_false_iff_ne.mpr hmod
      rw [hbeq] at h
      by_cases hxd : x = d
      · subst hxd
        intro hdvd
        exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact noDivFrom_sound n k (d + 1) h x (by omega) (by omega)

theorem isPrime_of_checkSmallPrime {n : Nat} (h : checkSmallPrime n = true) : IsPrime n := by
  unfold checkSmallPrime at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun d hdvd => ?_⟩
  have hle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases hn : d = n
    · exact Or.inr hn
    · exact False.elim (noDivFrom_sound n (n - 2) 2 h.2 d (by omega) (by omega) hdvd)

/-! ## Primitive roots, finite pigeonhole, Fermat's Little Theorem, and Pratt certificates -/

/-- `g` has exact multiplicative order `p - 1` modulo `p` (`p ≥ 2`). -/
def HasPrimRoot (p g : Nat) : Prop :=
  2 ≤ p ∧ g ^ (p - 1) % p = 1 ∧ ∀ d, 0 < d → d < p - 1 → g ^ d % p ≠ 1

/-- Any injective function on `[0, n)` into `[0, n)` is surjective on `[0, n)`. -/
private theorem surj_of_inj_lt : ∀ (n : Nat) (f : Nat → Nat),
    (∀ i, i < n → f i < n) →
    (∀ i j, i < n → j < n → f i = f j → i = j) →
    ∀ y, y < n → ∃ x, x < n ∧ f x = y
  | 0, _, _, _, _, hy => by omega
  | n + 1, f, hlt, hinj, y, hy => by
    by_cases hfn : f n = n
    · by_cases hyn : y = n
      · exact ⟨n, Nat.lt_succ_self n, by rw [hfn, hyn]⟩
      · have hlt' : ∀ i, i < n → f i < n := fun i hi => by
          have h1 := hlt i (by omega)
          have hne : f i ≠ n := fun heq => by
            have := hinj i n (by omega) (Nat.lt_succ_self n) (heq.trans hfn.symm)
            omega
          omega
        obtain ⟨x, hx, hfx⟩ := surj_of_inj_lt n f hlt'
          (fun i j hi hj => hinj i j (by omega) (by omega)) y (by omega)
        exact ⟨x, by omega, hfx⟩
    · have hfnLt : f n < n := by have := hlt n (Nat.lt_succ_self n); omega
      let g (i : Nat) : Nat := if f i = n then f n else f i
      have hglt : ∀ i, i < n → g i < n := fun i hi => by
        dsimp only [g]
        split
        · exact hfnLt
        · have := hlt i (by omega); omega
      have hginj : ∀ i j, i < n → j < n → g i = g j → i = j := fun i j hi hj heq => by
        dsimp only [g] at heq
        by_cases hfi : f i = n <;> by_cases hfj : f j = n
        · exact hinj i j (by omega) (by omega) (hfi.trans hfj.symm)
        · rw [ite_eq_left hfi, ite_eq_right hfj] at heq
          have := hinj n j (Nat.lt_succ_self n) (by omega) heq
          omega
        · rw [ite_eq_right hfi, ite_eq_left hfj] at heq
          have := hinj i n (by omega) (Nat.lt_succ_self n) heq
          omega
        · rw [ite_eq_right hfi, ite_eq_right hfj] at heq
          exact hinj i j (by omega) (by omega) heq
      by_cases hyfn : y = f n
      · exact ⟨n, Nat.lt_succ_self n, hyfn.symm⟩
      · by_cases hyn : y = n
        · obtain ⟨x, hx, hgx⟩ := surj_of_inj_lt n g hglt hginj (f n) hfnLt
          dsimp only [g] at hgx
          by_cases hfx : f x = n
          · exact ⟨x, by omega, hfx.trans hyn.symm⟩
          · rw [ite_eq_right hfx] at hgx
            have := hinj x n (by omega) (Nat.lt_succ_self n) hgx
            omega
        · obtain ⟨x, hx, hgx⟩ := surj_of_inj_lt n g hglt hginj y (by omega)
          dsimp only [g] at hgx
          by_cases hfx : f x = n
          · rw [ite_eq_left hfx] at hgx
            exact False.elim (hyfn hgx.symm)
          · rw [ite_eq_right hfx] at hgx
            exact ⟨x, by omega, hgx⟩

private theorem pow_mul_mod_one {p g a b : Nat} (h : g ^ a % p = 1) :
    g ^ (a * b) % p = 1 % p := by
  rw [Nat.pow_mul, Nat.pow_mod, h, Nat.one_pow]

theorem primRoot_pow_ne_zero {p g : Nat} (hpr : HasPrimRoot p g) (k : Nat) :
    g ^ k % p ≠ 0 := by
  obtain ⟨hp, h1, _⟩ := hpr
  intro hz
  have hm : 0 < p - 1 := by omega
  have hrem := Nat.mod_lt k hm
  have hpow : g ^ (k + (p - 1 - k % (p - 1))) % p = 0 := by
    rw [Nat.pow_add, Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
  have hmul : k + (p - 1 - k % (p - 1)) = (p - 1) * (k / (p - 1) + 1) := by
    have hdm := Nat.div_add_mod k (p - 1)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [hmul, pow_mul_mod_one h1, Nat.mod_eq_of_lt (by omega : 1 < p)] at hpow
  omega

/-- Every nonzero residue `a ∈ [1, p)` is a power of a primitive root `g`. -/
theorem primRoot_surj {p g : Nat} (hpr : HasPrimRoot p g) (a : Nat) (ha0 : 0 < a) (hap : a < p) :
    ∃ k, k < p - 1 ∧ g ^ k % p = a := by
  obtain ⟨hp, h1, hmin⟩ := hpr
  let f (k : Nat) : Nat := g ^ k % p - 1
  have hflt : ∀ i, i < p - 1 → f i < p - 1 := fun i _ => by
    dsimp only [f]
    have hne := primRoot_pow_ne_zero ⟨hp, h1, hmin⟩ i
    have hlt := Nat.mod_lt (g ^ i) (by omega : 0 < p)
    omega
  have hfinj : ∀ i j, i < p - 1 → j < p - 1 → f i = f j → i = j := fun i j hi hj heq => by
    dsimp only [f] at heq
    have hnei := primRoot_pow_ne_zero ⟨hp, h1, hmin⟩ i
    have hnej := primRoot_pow_ne_zero ⟨hp, h1, hmin⟩ j
    have hmodEq : g ^ i % p = g ^ j % p := by omega
    by_cases hij : i = j
    · exact hij
    · exfalso
      have hcontra : ∀ u v, u < v → v < p - 1 → g ^ u % p = g ^ v % p → False := by
        intro u v huv hvp hEq
        have hstep : g ^ (v - u) % p = 1 := by
          have hsum : (p - 1 - u) + u = p - 1 := by omega
          have hsum2 : (p - 1 - u) + v = (p - 1) + (v - u) := by omega
          have hl : (g ^ (p - 1 - u) * g ^ u) % p = (g ^ (p - 1 - u) * g ^ v) % p := by
            rw [Nat.mul_mod, hEq, ← Nat.mul_mod]
          rw [← Nat.pow_add, ← Nat.pow_add, hsum, hsum2, Nat.pow_add, Nat.mul_mod, h1,
            Nat.one_mul, Nat.mod_mod] at hl
          exact hl.symm
        exact hmin (v - u) (by omega) (by omega) hstep
      rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
      · exact hcontra i j hlt hj hmodEq
      · exact hcontra j i hgt hi hmodEq.symm
  obtain ⟨k, hk, hfk⟩ := surj_of_inj_lt (p - 1) f hflt hfinj (a - 1) (by omega)
  dsimp only [f] at hfk
  have hnek := primRoot_pow_ne_zero ⟨hp, h1, hmin⟩ k
  exact ⟨k, hk, by omega⟩

/-- **Fermat's Little Theorem** from a primitive root certificate. -/
theorem fermat_of_primRoot {p g : Nat} (hpr : HasPrimRoot p g) {a : Nat} (ha : a % p ≠ 0) :
    a ^ (p - 1) % p = 1 := by
  have hp := hpr.1
  have hlt := Nat.mod_lt a (by omega : 0 < p)
  obtain ⟨k, _, hk⟩ := primRoot_surj hpr (a % p) (by omega) hlt
  rw [Nat.pow_mod, ← hk, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul,
    Nat.pow_mod, hpr.2.1, Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < p)]

/-- **Fermat modular inverse** `a * (a ^ (p - 2) % p) ≡ 1 (mod p)`. -/
theorem mul_inv_of_primRoot {p g : Nat} (hpr : HasPrimRoot p g) {a : Nat} (ha : a % p ≠ 0) :
    a * (a ^ (p - 2) % p) % p = 1 := by
  have hp := hpr.1
  by_cases hp2 : p = 2
  · subst hp2
    have ha1 : a % 2 = 1 := by omega
    rw [Nat.sub_self, Nat.pow_zero, Nat.mul_mod, ha1]
  · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ',
      show (p - 2).succ = p - 1 by omega]
    exact fermat_of_primRoot hpr ha

/-- Zero-product property (`p` is prime, so `ℤ/pℤ` is an integral domain). -/
theorem mul_mod_eq_zero_of_primRoot {p g : Nat} (hpr : HasPrimRoot p g) {a b : Nat}
    (h : a * b % p = 0) : a % p = 0 ∨ b % p = 0 := by
  have hp := hpr.1
  by_cases ha : a % p = 0
  · exact Or.inl ha
  · by_cases hb : b % p = 0
    · exact Or.inr hb
    · exfalso
      obtain ⟨i, _, hi⟩ := primRoot_surj hpr (a % p) (by omega) (Nat.mod_lt a (by omega))
      obtain ⟨j, _, hj⟩ := primRoot_surj hpr (b % p) (by omega) (Nat.mod_lt b (by omega))
      rw [Nat.mul_mod, ← hi, ← hj, ← Nat.mul_mod, ← Nat.pow_add] at h
      exact primRoot_pow_ne_zero hpr (i + j) h

/-- Every modulus with a primitive root of order `p - 1` is prime. -/
theorem isPrime_of_primRoot {p g : Nat} (hpr : HasPrimRoot p g) : IsPrime p := by
  refine ⟨hpr.1, fun d hdvd => ?_⟩
  rcases hdvd with ⟨q, hq⟩
  have hmul : d * q % p = 0 := by rw [← hq, Nat.mod_self]
  have hp := hpr.1
  have hleD : d ≤ p := Nat.le_of_dvd (by omega) ⟨q, hq⟩
  have hleQ : q ≤ p := Nat.le_of_dvd (by omega) ⟨d, Nat.mul_comm d q ▸ hq⟩
  have hposD : 0 < d := Nat.pos_of_dvd_of_pos ⟨q, hq⟩ (by omega)
  have hposQ : 0 < q := Nat.pos_of_dvd_of_pos ⟨d, Nat.mul_comm d q ▸ hq⟩ (by omega)
  rcases mul_mod_eq_zero_of_primRoot hpr hmul with hd0 | hq0
  · have : d = p := by
      by_cases hlt : d < p
      · rw [Nat.mod_eq_of_lt hlt] at hd0; omega
      · omega
    exact Or.inr this
  · have : q = p := by
      by_cases hlt : q < p
      · rw [Nat.mod_eq_of_lt hlt] at hq0; omega
      · omega
    have hd1 : d = 1 := by
      rw [this] at hq
      have h1 : d * p = 1 * p := by rw [Nat.one_mul]; exact hq.symm
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h1
    exact Or.inl hd1

/-! ## Lucas / Pratt certificate verification -/

/-- If `g ^ x ≡ 1` and `g ^ y ≡ 1 (mod p)` then `g ^ gcd x y ≡ 1 (mod p)`. -/
private theorem pow_gcd_eq_one {p g : Nat} (hp : 2 ≤ p) :
    ∀ x y, g ^ x % p = 1 → g ^ y % p = 1 → g ^ Nat.gcd x y % p = 1 := by
  intro x y hx hy
  induction x, y using Nat.gcd.induction with
  | H0 y =>
    rw [Nat.gcd_zero_left]
    exact hy
  | H1 x y hxPos ih =>
    rw [Nat.gcd_rec]
    apply ih _ hx
    have hdm := Nat.div_add_mod y x
    have h1 : g ^ (x * (y / x)) % p = 1 := by
      rw [pow_mul_mod_one hx, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have hy' : g ^ (x * (y / x) + y % x) % p = 1 := by rw [hdm]; exact hy
    rw [Nat.pow_add, Nat.mul_mod, h1, Nat.one_mul, Nat.mod_mod] at hy'
    exact hy'

/-- Product of a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

/-- If `m ≥ 2` divides `listProd fs` where every element of `fs` is prime, then some `r ∈ fs`
divides `m`. -/
private theorem exists_prime_mem_dvd :
    ∀ (fs : List Nat) (m : Nat),
      (∀ r ∈ fs, IsPrime r) → 2 ≤ m → m ∣ listProd fs → ∃ r ∈ fs, r ∣ m
  | [], m, _, hm, hdvd => by
    unfold listProd at hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  | r :: rs, m, hall, hm, hdvd => by
    have hrPrime : IsPrime r := hall r List.mem_cons_self
    have hgDvdR : Nat.gcd r m ∣ r := Nat.gcd_dvd_left r m
    have hgDvdM : Nat.gcd r m ∣ m := Nat.gcd_dvd_right r m
    rcases hrPrime.2 (Nat.gcd r m) hgDvdR with hg1 | hgr
    · -- `gcd r m = 1`, so `m ∣ listProd rs` by Euclid's lemma (via `Nat.Coprime.dvd_of_dvd_mul_left`).
      have hcop : Nat.Coprime m r := by rw [Nat.Coprime, Nat.gcd_comm]; exact hg1
      have hdvd' : m ∣ listProd rs := hcop.dvd_of_dvd_mul_left hdvd
      obtain ⟨q, hqMem, hqDvd⟩ := exists_prime_mem_dvd rs m
        (fun x hx => hall x (List.mem_cons_of_mem r hx)) hm hdvd'
      exact ⟨q, List.mem_cons_of_mem r hqMem, hqDvd⟩
    · rw [hgr] at hgDvdM
      exact ⟨r, List.mem_cons_self, hgDvdM⟩

/-- **Pratt / Lucas Primality Step**: given `p ≥ 2`, a witness `g` with `g ^ (p - 1) % p = 1`,
a prime factorization `fs` of `p - 1`, and checks `g ^ ((p - 1) / r) % p ≠ 1` for every `r ∈ fs`,
proves `HasPrimRoot p g` (and hence `IsPrime p` and Fermat's Little Theorem). -/
theorem hasPrimRoot_of_factors (p g : Nat) (fs : List Nat)
    (hp : 2 ≤ p)
    (hprod : listProd fs = p - 1)
    (hprimes : ∀ r ∈ fs, IsPrime r)
    (hfull : g ^ (p - 1) % p = 1)
    (hsub : ∀ r ∈ fs, g ^ ((p - 1) / r) % p ≠ 1) :
    HasPrimRoot p g := by
  refine ⟨hp, hfull, fun d hd0 hdp hd1 => ?_⟩
  let g' := Nat.gcd d (p - 1)
  have hg'1 : g ^ g' % p = 1 := pow_gcd_eq_one hp d (p - 1) hd1 hfull
  have hg'Dvd : g' ∣ p - 1 := Nat.gcd_dvd_right d (p - 1)
  have hg'Le : g' ≤ d := Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d (p - 1))
  have hg'Pos : 0 < g' := Nat.gcd_pos_of_pos_left (p - 1) hd0
  rcases hg'Dvd with ⟨m, hmEq⟩
  have hmGe2 : 2 ≤ m := by
    by_cases h0 : m = 0
    · rw [h0, Nat.mul_zero] at hmEq; omega
    · by_cases h1 : m = 1
      · rw [h1, Nat.mul_one] at hmEq; omega
      · omega
  have hmDvd : m ∣ listProd fs := by
    rw [hprod]
    exact ⟨g', by rw [Nat.mul_comm]; exact hmEq⟩
  obtain ⟨r, hrMem, hrDvdM⟩ := exists_prime_mem_dvd fs m hprimes hmGe2 hmDvd
  rcases hrDvdM with ⟨k, hkEq⟩
  have hdivEq : (p - 1) / r = g' * k := by
    have hrPos : 0 < r := by have := (hprimes r hrMem).1; omega
    have hmulEq : p - 1 = (g' * k) * r := by
      rw [hmEq, hkEq, Nat.mul_left_comm, Nat.mul_comm r (g' * k)]
    rw [hmulEq, Nat.mul_div_cancel _ hrPos]
  have hbad : g ^ ((p - 1) / r) % p = 1 := by
    rw [hdivEq, pow_mul_mod_one hg'1, Nat.mod_eq_of_lt (by omega : 1 < p)]
  exact hsub r hrMem hbad

end IxMP.Field
