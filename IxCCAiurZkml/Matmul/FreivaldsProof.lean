/-! # Formal Lean 4 Soundness Proofs for $O(n^2)$ Vandermonde Freivalds Matmul (`IxCCAiurZkml.Matmul.FreivaldsProof`)

Pure Lean 4 (`Init` only — **ZERO Mathlib imports**) machine-checked soundness proofs
for Goldilocks Vandermonde Freivalds matrix multiplication verification:

1. **Goldilocks Primality (`goldilocksP_prime`) & Integral Domain (`Fp.mul_eq_zero`):**
   Pure-`Init` Lucas primality proof for `p = 2^64 - 2^32 + 1 = 18446744069414584321`
   using primitive root `g = 7` and prime factors `{2, 3, 5, 17, 257, 65537}` of `p - 1`.
2. **Integer-to-Goldilocks Injectivity (`int_matmul_eq_of_mod_p_eq`):**
   For bounded `INT8` (`|a|, |b| ≤ 128`, `K ≤ 2^17`) or `FP8 E4M3FN` quire inputs
   (`|a|, |b| ≤ 229376`, `K ≤ 2^27`) and range-checked output `C` with
   `|C_{ij}| < (p - 1) / 2` and `K * M_max^2 < (p - 1) / 2`,
   `(A * B)_{ij} ≡ C_{ij} (mod p) → (A * B)_{ij} = C_{ij}` over `ℤ`.
3. **Vandermonde Freivalds Soundness (`vandermonde_freivalds_sound`):**
   Over `Fp = 𝔽_p`, if `A * B ≠ C` in `𝔽_p^{M × N}`, then for the Vandermonde vector
   `r(α) = (1, α, ..., α^{N-1})^T`, the number of challenges `α ∈ 𝔽_p` satisfying
   `A * (B * r(α)) = C * r(α)` is at most `N - 1` (univariate polynomial root bound).
4. **Multi-Challenge Amplification (`vandermonde_freivalds_k_sound`, `vandermonde_freivalds_k5_pq_sound`):**
   For `k` independent challenges `(α_0, ..., α_{k-1}) ∈ 𝔽_p^k`, at most `(N - 1)^k`
   out of `p^k` tuples accept a false `C`; for `k = 5` and `N ≤ 2^13 = 8192`,
   `((N - 1) / p)^5 ≤ 2^{-255}` (exceeding 128-bit PQ QROM soundness).

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Matmul.FreivaldsProof

/-! ## Section 1: Goldilocks Prime `p = 2^64 - 2^32 + 1` & Pure-`Init` Lucas Primality -/

/-- Goldilocks prime `p = 2^64 - 2^32 + 1 = 18446744069414584321`. -/
abbrev goldilocksP : Nat := 18446744069414584321

/-- Half-modulus `(p - 1) / 2 = 2^63 - 2^31 = 9223372034707292160`. -/
abbrev halfP : Nat := (goldilocksP - 1) / 2

theorem goldilocksP_pos : 0 < goldilocksP := by decide
theorem goldilocksP_gt_two : 2 < goldilocksP := by decide
theorem halfP_eq : halfP = 9223372034707292160 := rfl

/-- Structurally recursive binary modular exponentiation `(base ^ exp) % m` (kernel-reducible!). -/
def powModAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, base, exp, m =>
    if exp = 0 then 1 % m
    else
      let half := powModAux fuel base (exp / 2) m
      let sq := (half * half) % m
      if exp % 2 = 1 then (sq * (base % m)) % m else sq

/-- 65-bit binary modular exponentiation (exact for all `exp < 2^65`). -/
def powMod (base exp m : Nat) : Nat := powModAux 65 base exp m

theorem powModAux_eq : ∀ (fuel base exp m : Nat), exp < 2 ^ fuel →
    powModAux fuel base exp m = (base ^ exp) % m
  | 0, _, exp, m, h => by
    have : exp = 0 := by omega
    subst this; rfl
  | fuel + 1, base, exp, m, h => by
    unfold powModAux
    by_cases hn : exp = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hdiv : exp / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at h; omega
      rw [powModAux_eq fuel base (exp / 2) m hdiv]
      have hsq : ((base ^ (exp / 2) % m) * (base ^ (exp / 2) % m)) % m =
          (base ^ (2 * (exp / 2))) % m := by
        rw [← Nat.mul_mod, ← Nat.pow_add, show exp / 2 + exp / 2 = 2 * (exp / 2) by omega]
      rw [hsq]
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [← Nat.mul_mod, ← Nat.pow_succ, Nat.succ_eq_add_one, show 2 * (exp / 2) + 1 = exp by omega]
      · simp only [hodd, ↓reduceIte]
        rw [show 2 * (exp / 2) = exp by omega]

theorem powMod_eq (base exp m : Nat) (h : exp < 2 ^ 65) :
    powMod base exp m = (base ^ exp) % m :=
  powModAux_eq 65 base exp m h

private theorem lucas_full : powMod 7 (goldilocksP - 1) goldilocksP = 1 := by decide +kernel
private theorem lucas_q2 : powMod 7 ((goldilocksP - 1) / 2) goldilocksP ≠ 1 := by decide +kernel
private theorem lucas_q3 : powMod 7 ((goldilocksP - 1) / 3) goldilocksP ≠ 1 := by decide +kernel
private theorem lucas_q5 : powMod 7 ((goldilocksP - 1) / 5) goldilocksP ≠ 1 := by decide +kernel
private theorem lucas_q17 : powMod 7 ((goldilocksP - 1) / 17) goldilocksP ≠ 1 := by decide +kernel
private theorem lucas_q257 : powMod 7 ((goldilocksP - 1) / 257) goldilocksP ≠ 1 := by decide +kernel
private theorem lucas_q65537 : powMod 7 ((goldilocksP - 1) / 65537) goldilocksP ≠ 1 := by decide +kernel

private theorem seven_pow_pm1 : 7 ^ (goldilocksP - 1) % goldilocksP = 1 := by
  rw [← powMod_eq 7 (goldilocksP - 1) goldilocksP (by decide)]; exact lucas_full

/-- Fast structural trial-division check `∀ d ∈ [2, bound], q % d ≠ 0`. -/
def noDivUpTo (q : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | d + 2 => (q % (d + 2) != 0) && noDivUpTo q (d + 1)

private theorem noDivUpTo_spec (q : Nat) :
    ∀ bound, noDivUpTo q bound = true → ∀ d, 1 < d → d ≤ bound → q % d ≠ 0
  | 0, _, _, h1, hle => by omega
  | 1, _, _, h1, hle => by omega
  | b + 2, h, d, h1, hle => by
    unfold noDivUpTo at h
    rw [Bool.and_eq_true] at h
    by_cases heq : d = b + 2
    · subst heq
      intro hmod
      have hne := h.1
      simp [hmod] at hne
    · exact noDivUpTo_spec q (b + 1) h.2 d h1 (by omega)

private theorem prime_of_noDivUpTo {q bound : Nat} (hqB : q < (bound + 1) * (bound + 1))
    (hcheck : noDivUpTo q bound = true) :
    ∀ d, 1 < d → d < q → ¬ (d ∣ q) := by
  intro d hd1 hdq hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : 1 < k := by
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp at hk <;> omega
    · omega
  by_cases hdB : d ≤ bound
  · exact noDivUpTo_spec q bound hcheck d hd1 hdB (Nat.mod_eq_zero_of_dvd ⟨k, hk⟩)
  · have hkB : k ≤ bound := by
      apply Classical.byContradiction
      intro hkn
      have h1 : bound + 1 ≤ d := by omega
      have h2 : bound + 1 ≤ k := by omega
      have hmul : (bound + 1) * (bound + 1) ≤ d * k := Nat.mul_le_mul h1 h2
      omega
    exact noDivUpTo_spec q bound hcheck k hk1 hkB
      (Nat.mod_eq_zero_of_dvd ⟨d, by rw [Nat.mul_comm]; exact hk⟩)

private theorem q_prime_2 : ∀ d, 1 < d → d < 2 → ¬ (d ∣ 2) := fun _ h1 h2 => by omega
private theorem q_prime_3 : ∀ d, 1 < d → d < 3 → ¬ (d ∣ 3) :=
  prime_of_noDivUpTo (bound := 1) (by decide) (by decide)
private theorem q_prime_5 : ∀ d, 1 < d → d < 5 → ¬ (d ∣ 5) :=
  prime_of_noDivUpTo (bound := 2) (by decide) (by decide)
private theorem q_prime_17 : ∀ d, 1 < d → d < 17 → ¬ (d ∣ 17) :=
  prime_of_noDivUpTo (bound := 4) (by decide) (by decide)
private theorem q_prime_257 : ∀ d, 1 < d → d < 257 → ¬ (d ∣ 257) :=
  prime_of_noDivUpTo (bound := 16) (by decide) (by decide)
private theorem q_prime_65537 : ∀ d, 1 < d → d < 65537 → ¬ (d ∣ 65537) :=
  prime_of_noDivUpTo (bound := 256) (by decide) (by decide +kernel)

private theorem coprime_of_prime_not_dvd {q k : Nat} (hq : 2 ≤ q)
    (hp : ∀ d, 1 < d → d < q → ¬ (d ∣ q)) (hnd : ¬ (q ∣ k)) : Nat.Coprime q k := by
  unfold Nat.Coprime
  have hg_dvd_q : Nat.gcd q k ∣ q := Nat.gcd_dvd_left q k
  have hg_dvd_k : Nat.gcd q k ∣ k := Nat.gcd_dvd_right q k
  have hg_pos : 0 < Nat.gcd q k := Nat.gcd_pos_of_pos_left k (by omega)
  have hg_le : Nat.gcd q k ≤ q := Nat.le_of_dvd (by omega) hg_dvd_q
  by_cases hlt : Nat.gcd q k < q
  · by_cases h1 : 1 < Nat.gcd q k
    · exact absurd hg_dvd_q (hp _ h1 hlt)
    · omega
  · have heq : Nat.gcd q k = q := by omega
    rw [heq] at hg_dvd_k
    exact absurd hg_dvd_k hnd

private theorem pm1_factorization :
    goldilocksP - 1 = 2 ^ 32 * 3 * 5 * 17 * 257 * 65537 := by decide

private theorem dvd_pm1_has_prime_factor {c : Nat} (hc : 1 < c) (hdvd : c ∣ goldilocksP - 1) :
    2 ∣ c ∨ 3 ∣ c ∨ 5 ∣ c ∨ 17 ∣ c ∨ 257 ∣ c ∨ 65537 ∣ c := by
  apply Classical.byContradiction
  intro hnone
  have h2 : ¬ (2 ∣ c) := fun h => hnone (Or.inl h)
  have h3 : ¬ (3 ∣ c) := fun h => hnone (Or.inr (Or.inl h))
  have h5 : ¬ (5 ∣ c) := fun h => hnone (Or.inr (Or.inr (Or.inl h)))
  have h17 : ¬ (17 ∣ c) := fun h => hnone (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have h257 : ¬ (257 ∣ c) := fun h => hnone (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have h65537 : ¬ (65537 ∣ c) := fun h => hnone (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have c2 : Nat.Coprime c 2 := (coprime_of_prime_not_dvd (by decide) q_prime_2 h2).symm
  have c3 : Nat.Coprime c 3 := (coprime_of_prime_not_dvd (by decide) q_prime_3 h3).symm
  have c5 : Nat.Coprime c 5 := (coprime_of_prime_not_dvd (by decide) q_prime_5 h5).symm
  have c17 : Nat.Coprime c 17 := (coprime_of_prime_not_dvd (by decide) q_prime_17 h17).symm
  have c257 : Nat.Coprime c 257 := (coprime_of_prime_not_dvd (by decide) q_prime_257 h257).symm
  have c65537 : Nat.Coprime c 65537 := (coprime_of_prime_not_dvd (by decide) q_prime_65537 h65537).symm
  have c2pow : Nat.Coprime c (2 ^ 32) := c2.pow_right 32
  have cAll : Nat.Coprime c (goldilocksP - 1) := by
    rw [pm1_factorization]
    exact ((((c2pow.mul_right c3).mul_right c5).mul_right c17).mul_right c257).mul_right c65537
  have hgcd : Nat.gcd c (goldilocksP - 1) = c := Nat.gcd_eq_left hdvd
  unfold Nat.Coprime at cAll
  omega

private theorem pow_mul_mod_one {a m p : Nat} (hp : 1 < p) (hm : a ^ m % p = 1) (t : Nat) :
    a ^ (m * t) % p = 1 := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt hp]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hm]
    simpa [Nat.one_mul] using Nat.mod_eq_of_lt hp

private theorem minimal_witness {P : Nat → Prop} [DecidablePred P] :
    ∀ n, P n → ∃ m, m ≤ n ∧ P m ∧ ∀ j, j < m → ¬ P j := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hPn
    by_cases hlt : ∃ j, j < n ∧ P j
    · obtain ⟨j, hjn, hPj⟩ := hlt
      obtain ⟨m, hmj, hPm, hmin⟩ := ih j hjn hPj
      exact ⟨m, Nat.le_trans hmj (Nat.le_of_lt hjn), hPm, hmin⟩
    · exact ⟨n, Nat.le_refl n, hPn, fun j hjn hPj => hlt ⟨j, hjn, hPj⟩⟩

private theorem seven_order_full :
    ∀ k, 0 < k → k < goldilocksP - 1 → 7 ^ k % goldilocksP ≠ 1 := by
  intro k hk0 hklt hpow
  obtain ⟨m, hmk, ⟨hm0, hmpow⟩, hmin⟩ :=
    minimal_witness (P := fun x => 0 < x ∧ 7 ^ x % goldilocksP = 1) k ⟨hk0, hpow⟩
  have hmlt : m < goldilocksP - 1 := Nat.lt_of_le_of_lt hmk hklt
  have hmdvd : m ∣ goldilocksP - 1 := by
    have hrem_pow : 7 ^ ((goldilocksP - 1) % m) % goldilocksP = 1 := by
      have hdecomp : m * ((goldilocksP - 1) / m) + (goldilocksP - 1) % m = goldilocksP - 1 :=
        Nat.div_add_mod (goldilocksP - 1) m
      have h1 : 7 ^ (goldilocksP - 1) % goldilocksP =
          (7 ^ (m * ((goldilocksP - 1) / m)) % goldilocksP *
           (7 ^ ((goldilocksP - 1) % m) % goldilocksP)) % goldilocksP := by
        rw [← Nat.mul_mod, ← Nat.pow_add, hdecomp]
      rw [seven_pow_pm1, pow_mul_mod_one (by decide) hmpow, Nat.one_mul, Nat.mod_mod] at h1
      exact h1.symm
    by_cases hr0 : (goldilocksP - 1) % m = 0
    · exact Nat.dvd_of_mod_eq_zero hr0
    · exact absurd ⟨by omega, hrem_pow⟩ (hmin _ (Nat.mod_lt _ hm0))
  obtain ⟨c, hc⟩ := hmdvd
  have hc1 : 1 < c := by
    rcases Nat.lt_or_ge c 2 with hlt | hge
    · rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
      · rw [Nat.mul_zero] at hc
        have hgp : goldilocksP = 18446744069414584321 := rfl
        omega
      · rw [Nat.mul_one] at hc
        omega
    · omega
  have hcdvd : c ∣ goldilocksP - 1 := ⟨m, by rw [Nat.mul_comm]; exact hc⟩
  have hq := dvd_pm1_has_prime_factor hc1 hcdvd
  have check_q : ∀ q, 0 < q → (goldilocksP - 1) / q < 2 ^ 65 →
      q ∣ c → powMod 7 ((goldilocksP - 1) / q) goldilocksP ≠ 1 → False := by
    intro q hq0 hqlt hqc hne
    obtain ⟨t, ht⟩ := hqc
    have hdiv : (goldilocksP - 1) / q = m * t := by
      have heq : goldilocksP - 1 = (m * t) * q := by
        rw [hc, ht]; rw [Nat.mul_comm q t, ← Nat.mul_assoc]
      rw [heq, Nat.mul_div_cancel _ hq0]
    rw [powMod_eq 7 _ goldilocksP hqlt, hdiv] at hne
    exact hne (pow_mul_mod_one (by decide) hmpow t)
  rcases hq with h | h | h | h | h | h
  · exact check_q 2 (by decide) (by decide) h lucas_q2
  · exact check_q 3 (by decide) (by decide) h lucas_q3
  · exact check_q 5 (by decide) (by decide) h lucas_q5
  · exact check_q 17 (by decide) (by decide) h lucas_q17
  · exact check_q 257 (by decide) (by decide) h lucas_q257
  · exact check_q 65537 (by decide) (by decide) h lucas_q65537

/-- Pure-`Init` `Fin` pigeonhole principle: any injection `Fin n → Fin m` implies `n ≤ m`. -/
private theorem fin_pigeonhole :
    ∀ {n m : Nat} (f : Fin n → Fin m), (∀ x y, f x = f y → x = y) → n ≤ m
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ _⟩)
  | n + 1, m + 1, f, hinj => by
    let last := f ⟨n, Nat.lt_succ_self n⟩
    let g : Fin n → Fin m := fun i =>
      let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      if hlt : y.val < last.val then ⟨y.val, by omega⟩
      else ⟨y.val - 1, by
        have hne : y ≠ last := fun heq => by
          have hidx := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨n, Nat.lt_succ_self n⟩ heq
          have hval : i.val = n := congrArg Fin.val hidx
          omega
        have hvne : y.val ≠ last.val := fun hv => hne (Fin.ext hv)
        omega⟩
    have hginj : ∀ a b : Fin n, g a = g b → a = b := by
      intro a b hab
      have hneA : (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩).val ≠ last.val := fun hv => by
        have hidx := hinj ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨n, Nat.lt_succ_self n⟩ (Fin.ext hv)
        have hval : a.val = n := congrArg Fin.val hidx
        omega
      have hneB : (f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val ≠ last.val := fun hv => by
        have hidx := hinj ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ ⟨n, Nat.lt_succ_self n⟩ (Fin.ext hv)
        have hval : b.val = n := congrArg Fin.val hidx
        omega
      have hv : (g a).val = (g b).val := congrArg Fin.val hab
      dsimp only [g] at hv
      have hfeq : (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩).val =
          (f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val := by
        split at hv <;> split at hv <;> simp at hv <;> omega
      have hidx := hinj ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ (Fin.ext hfeq)
      exact Fin.ext (congrArg (Fin.val (n := n + 1)) hidx)
    exact Nat.succ_le_succ (fin_pigeonhole g hginj)

/-- **Pure-`Init` Goldilocks Primality Theorem:** `p = 2^64 - 2^32 + 1` has no nontrivial divisor. -/
theorem goldilocksP_prime : ∀ d, 1 < d → d < goldilocksP → ¬ (d ∣ goldilocksP) := by
  intro d hd1 hdp hdvd
  have hne0 : ∀ k : Fin (goldilocksP - 1), 7 ^ k.val % goldilocksP ≠ 0 := by
    intro k h0
    have hd : goldilocksP ∣ 7 ^ k.val := Nat.dvd_of_mod_eq_zero h0
    have hd_all : goldilocksP ∣ 7 ^ (goldilocksP - 1) := by
      have hsplit : 7 ^ (goldilocksP - 1) = 7 ^ k.val * 7 ^ (goldilocksP - 1 - k.val) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt k.isLt)]
      rw [hsplit]
      exact Nat.dvd_mul_right_of_dvd hd _
    have hmod0 : 7 ^ (goldilocksP - 1) % goldilocksP = 0 := Nat.mod_eq_zero_of_dvd hd_all
    rw [seven_pow_pm1] at hmod0
    exact Nat.one_ne_zero hmod0
  have hned : ∀ k : Fin (goldilocksP - 1), 7 ^ k.val % goldilocksP ≠ d := by
    intro k hEq
    have hddvd : d ∣ 7 ^ k.val := by
      have hdecomp : goldilocksP * (7 ^ k.val / goldilocksP) + 7 ^ k.val % goldilocksP = 7 ^ k.val :=
        Nat.div_add_mod _ _
      rw [← hdecomp, hEq]
      exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd hdvd _) (Nat.dvd_refl d)
    have hd_all : d ∣ 7 ^ (goldilocksP - 1) := by
      have hsplit : 7 ^ (goldilocksP - 1) = 7 ^ k.val * 7 ^ (goldilocksP - 1 - k.val) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt k.isLt)]
      rw [hsplit]
      exact Nat.dvd_mul_right_of_dvd hddvd _
    have hdecomp : goldilocksP * (7 ^ (goldilocksP - 1) / goldilocksP) + 1 = 7 ^ (goldilocksP - 1) := by
      have hdm := Nat.div_add_mod (7 ^ (goldilocksP - 1)) goldilocksP
      rwa [seven_pow_pm1] at hdm
    have hd1_dvd : d ∣ 1 := by
      have hmul : d ∣ goldilocksP * (7 ^ (goldilocksP - 1) / goldilocksP) :=
        Nat.dvd_mul_right_of_dvd hdvd _
      exact (Nat.dvd_add_right hmul).mp (by rw [hdecomp]; exact hd_all)
    have : d ≤ 1 := Nat.le_of_dvd (by decide) hd1_dvd
    omega
  let embed : Fin (goldilocksP - 1) → Fin (goldilocksP - 2) := fun k =>
    let r := 7 ^ k.val % goldilocksP
    if hlt : r < d then
      ⟨r - 1, by have := hne0 k; have := Nat.mod_lt (7 ^ k.val) goldilocksP_pos; omega⟩
    else
      ⟨r - 2, by have := hne0 k; have := hned k; have := Nat.mod_lt (7 ^ k.val) goldilocksP_pos; omega⟩
  have hinj : ∀ a b : Fin (goldilocksP - 1), embed a = embed b → a = b := by
    intro a b hab
    have hv : (embed a).val = (embed b).val := congrArg Fin.val hab
    dsimp only [embed] at hv
    have hr : 7 ^ a.val % goldilocksP = 7 ^ b.val % goldilocksP := by
      have ha0 := hne0 a; have had := hned a
      have hb0 := hne0 b; have hbd := hned b
      split at hv <;> split at hv <;> simp at hv <;> omega
    have hstep : ∀ x y : Fin (goldilocksP - 1),
        x.val < y.val → 7 ^ x.val % goldilocksP = 7 ^ y.val % goldilocksP → False := by
      intro x y hxy hmod
      have h1 : 7 ^ (y.val - x.val) % goldilocksP = 1 := by
        have hmul : (7 ^ y.val * 7 ^ (goldilocksP - 1 - x.val)) % goldilocksP =
            (7 ^ x.val * 7 ^ (goldilocksP - 1 - x.val)) % goldilocksP := by
          rw [Nat.mul_mod (7 ^ y.val), Nat.mul_mod (7 ^ x.val), hmod]
        have hlhs : 7 ^ y.val * 7 ^ (goldilocksP - 1 - x.val) =
            7 ^ (y.val - x.val) * 7 ^ (goldilocksP - 1) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
          congr 1; omega
        have hrhs : 7 ^ x.val * 7 ^ (goldilocksP - 1 - x.val) = 7 ^ (goldilocksP - 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hlhs, hrhs, Nat.mul_mod, seven_pow_pm1, Nat.mul_one, Nat.mod_mod] at hmul
        exact hmul
      exact seven_order_full (y.val - x.val) (by omega) (by omega) h1
    by_cases hlt : a.val < b.val
    · exact absurd hr (hstep a b hlt)
    · by_cases hgt : b.val < a.val
      · exact absurd hr.symm (hstep b a hgt)
      · exact Fin.ext (by omega)
  have hle := fin_pigeonhole embed hinj
  omega

/-- Euclid's lemma for `goldilocksP`. -/
theorem goldilocksP_dvd_mul {a b : Nat} (h : goldilocksP ∣ a * b) :
    goldilocksP ∣ a ∨ goldilocksP ∣ b := by
  by_cases ha : goldilocksP ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime goldilocksP a :=
      coprime_of_prime_not_dvd (by decide) goldilocksP_prime ha
    exact hcop.dvd_of_dvd_mul_left h

/-! ## Section 2: Pure-`Init` Goldilocks Prime Field `Fp` -/

/-- Goldilocks prime field `𝔽_p` (`p = 2^64 - 2^32 + 1`), represented canonically in `[0, p)`. -/
structure Fp where
  val : Nat
  isLt : val < goldilocksP
  deriving DecidableEq, Repr

namespace Fp

theorem ext {a b : Fp} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

def ofNat (n : Nat) : Fp := ⟨n % goldilocksP, Nat.mod_lt n goldilocksP_pos⟩

def zero : Fp := ⟨0, goldilocksP_pos⟩
def one : Fp := ⟨1, by decide⟩

def add (a b : Fp) : Fp := ofNat (a.val + b.val)
def mul (a b : Fp) : Fp := ofNat (a.val * b.val)
def neg (a : Fp) : Fp := ofNat (goldilocksP - a.val)
def sub (a b : Fp) : Fp := add a (neg b)

def pow (a : Fp) : Nat → Fp
  | 0 => one
  | n + 1 => mul (pow a n) a

/-- Canonical integer-to-`Fp` homomorphism `z ↦ z mod p`. -/
def ofInt (z : Int) : Fp :=
  match z with
  | Int.ofNat n => ofNat n
  | Int.negSucc n => neg (ofNat (n + 1))

instance (n : Nat) : OfNat Fp n := ⟨ofNat n⟩
instance : Add Fp := ⟨add⟩
instance : Mul Fp := ⟨mul⟩
instance : Neg Fp := ⟨neg⟩
instance : Sub Fp := ⟨sub⟩
instance : Inhabited Fp := ⟨zero⟩

@[simp] theorem zero_val : (0 : Fp).val = 0 := rfl
@[simp] theorem one_val : (1 : Fp).val = 1 := rfl
@[simp] theorem ofNat_val (n : Nat) : (ofNat n).val = n % goldilocksP := rfl
@[simp] theorem add_val (a b : Fp) : (a + b).val = (a.val + b.val) % goldilocksP := rfl
@[simp] theorem mul_val (a b : Fp) : (a * b).val = (a.val * b.val) % goldilocksP := rfl
@[simp] theorem neg_val (a : Fp) : (-a).val = (goldilocksP - a.val) % goldilocksP := rfl
@[simp] theorem sub_val (a b : Fp) : (a - b).val = (a.val + (goldilocksP - b.val) % goldilocksP) % goldilocksP := rfl

theorem ofNat_val_eq (a : Fp) : ofNat a.val = a := ext (Nat.mod_eq_of_lt a.isLt)

theorem add_comm (a b : Fp) : a + b = b + a := ext (by simp [Nat.add_comm])
theorem mul_comm (a b : Fp) : a * b = b * a := ext (by simp [Nat.mul_comm])

theorem add_assoc (a b c : Fp) : (a + b) + c = a + (b + c) := by
  apply ext; simp only [add_val, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem mul_assoc (a b c : Fp) : (a * b) * c = a * (b * c) := by
  apply ext; simp only [mul_val, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem zero_add (a : Fp) : 0 + a = a := ext (by simp [Nat.mod_eq_of_lt a.isLt])
theorem add_zero (a : Fp) : a + 0 = a := ext (by simp [Nat.mod_eq_of_lt a.isLt])
theorem one_mul (a : Fp) : 1 * a = a := ext (by simp [Nat.mod_eq_of_lt a.isLt])
theorem mul_one (a : Fp) : a * 1 = a := ext (by simp [Nat.mod_eq_of_lt a.isLt])
theorem zero_mul (a : Fp) : 0 * a = 0 := ext (by simp)
theorem mul_zero (a : Fp) : a * 0 = 0 := ext (by simp)

theorem left_distrib (a b c : Fp) : a * (b + c) = a * b + a * c := by
  apply ext
  simp only [mul_val, add_val, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

theorem right_distrib (a b c : Fp) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_neg_cancel (a : Fp) : a + (-a) = 0 := by
  apply ext
  simp only [add_val, neg_val, zero_val, Nat.add_mod_mod]
  rw [Nat.add_sub_of_le (Nat.le_of_lt a.isLt), Nat.mod_self]

theorem neg_add_cancel (a : Fp) : (-a) + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (a b : Fp) : a - b = a + (-b) := rfl

theorem sub_self (a : Fp) : a - a = 0 := add_neg_cancel a

theorem sub_eq_zero {a b : Fp} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + 0 := (add_zero a).symm
      _ = a + ((-b) + b) := by rw [neg_add_cancel]
      _ = (a + (-b)) + b := (add_assoc a (-b) b).symm
      _ = 0 + b := by rw [← sub_eq_add_neg, h]
      _ = b := zero_add b
  · rintro rfl; exact sub_self a

theorem mul_neg (a b : Fp) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = 0 := by rw [← left_distrib, add_neg_cancel, mul_zero]
  calc a * (-b) = 0 + a * (-b) := (zero_add _).symm
    _ = (-(a * b) + a * b) + a * (-b) := by rw [neg_add_cancel]
    _ = -(a * b) + (a * b + a * (-b)) := add_assoc _ _ _
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := add_zero _

theorem neg_mul (a b : Fp) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : Fp) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : Fp) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem neg_neg (a : Fp) : -(-a) = a := by
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + ((-a) + a) := by rw [neg_add_cancel]
    _ = (-(-a) + (-a)) + a := (add_assoc _ _ _).symm
    _ = 0 + a := by rw [neg_add_cancel]
    _ = a := zero_add a

theorem neg_add (a b : Fp) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0 := by
    calc (a + b) + ((-a) + (-b))
        = (a + (-a)) + (b + (-b)) := by
          rw [add_assoc, ← add_assoc b (-a), add_comm b (-a), add_assoc (-a) b, ← add_assoc]
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := add_zero 0
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + ((-a) + (-b))) := by rw [h]
    _ = (-(a + b) + (a + b)) + ((-a) + (-b)) := (add_assoc _ _ _).symm
    _ = 0 + ((-a) + (-b)) := by rw [neg_add_cancel]
    _ = (-a) + (-b) := zero_add _

theorem pow_zero (a : Fp) : a.pow 0 = 1 := rfl
theorem pow_succ (a : Fp) (n : Nat) : a.pow (n + 1) = a.pow n * a := rfl
theorem pow_succ' (a : Fp) (n : Nat) : a.pow (n + 1) = a * a.pow n := by
  rw [pow_succ, mul_comm]

/-- **Integral domain property of Goldilocks `Fp`**: no zero divisors! -/
theorem mul_eq_zero {a b : Fp} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hv : (a.val * b.val) % goldilocksP = 0 := congrArg Fp.val h
  have hdvd : goldilocksP ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero hv
  rcases goldilocksP_dvd_mul hdvd with ha | hb
  · left
    apply ext
    have hma : a.val % goldilocksP = 0 := Nat.mod_eq_zero_of_dvd ha
    rwa [Nat.mod_eq_of_lt a.isLt] at hma
  · right
    apply ext
    have hmb : b.val % goldilocksP = 0 := Nat.mod_eq_zero_of_dvd hb
    rwa [Nat.mod_eq_of_lt b.isLt] at hmb

/-! ### `ofNat` / `ofInt` Homomorphism Lemmas -/

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply ext; simp only [ofNat_val, add_val, Nat.mod_add_mod, Nat.add_mod_mod]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply ext; simp only [ofNat_val, mul_val, Nat.mod_mul_mod, Nat.mul_mod_mod]

theorem ofInt_ofNat (n : Nat) : ofInt (Int.ofNat n) = ofNat n := rfl

theorem ofInt_zero : ofInt 0 = 0 := rfl

theorem ofInt_neg (z : Int) : ofInt (-z) = -(ofInt z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => apply ext; decide
    | succ k => rfl
  | negSucc n =>
    show ofInt (Int.ofNat (n + 1)) = -(-(ofNat (n + 1)))
    exact (neg_neg _).symm

theorem ofInt_add (x y : Int) : ofInt (x + y) = ofInt x + ofInt y := by
  have sub_nat : ∀ a b : Nat, ofInt (Int.ofNat a - Int.ofNat b) = ofNat a - ofNat b := by
    intro a b
    by_cases h : b ≤ a
    · have hEq : Int.ofNat a - Int.ofNat b = Int.ofNat (a - b) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [hEq, ofInt_ofNat]
      have hadd : ofNat (a - b) + ofNat b = ofNat a := by
        rw [← ofNat_add, Nat.sub_add_cancel h]
      calc ofNat (a - b) = ofNat (a - b) + 0 := (add_zero _).symm
        _ = ofNat (a - b) + (ofNat b + (-ofNat b)) := by rw [add_neg_cancel]
        _ = (ofNat (a - b) + ofNat b) + (-ofNat b) := (add_assoc _ _ _).symm
        _ = ofNat a - ofNat b := by rw [hadd]; rfl
    · have hEq : Int.ofNat a - Int.ofNat b = -(Int.ofNat (b - a)) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [hEq, ofInt_neg, ofInt_ofNat]
      have hadd : ofNat a + ofNat (b - a) = ofNat b := by
        rw [← ofNat_add, Nat.add_sub_of_le (by omega)]
      have h0 : (ofNat a - ofNat b) + ofNat (b - a) = 0 := by
        calc (ofNat a + (-ofNat b)) + ofNat (b - a)
            = (ofNat a + ofNat (b - a)) + (-ofNat b) := by
              rw [add_assoc, add_comm (-ofNat b), ← add_assoc]
          _ = ofNat b + (-ofNat b) := by rw [hadd]
          _ = 0 := add_neg_cancel _
      calc -ofNat (b - a) = 0 + (-ofNat (b - a)) := (zero_add _).symm
        _ = ((ofNat a - ofNat b) + ofNat (b - a)) + (-ofNat (b - a)) := by rw [h0]
        _ = (ofNat a - ofNat b) + (ofNat (b - a) + (-ofNat (b - a))) := add_assoc _ _ _
        _ = (ofNat a - ofNat b) + 0 := by rw [add_neg_cancel]
        _ = ofNat a - ofNat b := add_zero _
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact ofNat_add a b
    | negSucc b =>
      have h : Int.ofNat a + Int.negSucc b = Int.ofNat a - Int.ofNat (b + 1) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h, sub_nat]; rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      have h : Int.negSucc a + Int.ofNat b = Int.ofNat b - Int.ofNat (a + 1) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h, sub_nat, sub_eq_add_neg, add_comm]; rfl
    | negSucc b =>
      have h : Int.negSucc a + Int.negSucc b = -(Int.ofNat ((a + 1) + (b + 1))) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h, ofInt_neg, ofInt_ofNat, ofNat_add, neg_add]; rfl

theorem ofInt_sub (x y : Int) : ofInt (x - y) = ofInt x - ofInt y := by
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg]; rfl

theorem ofInt_mul (x y : Int) : ofInt (x * y) = ofInt x * ofInt y := by
  have hnegSucc : ∀ k : Nat, Int.negSucc k = -(Int.ofNat (k + 1)) := fun _ => by
    simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact ofNat_mul a b
    | negSucc b =>
      rw [hnegSucc b, Int.mul_neg, ofInt_neg]
      show -ofInt (Int.ofNat (a * (b + 1))) = ofNat a * (-ofNat (b + 1))
      rw [ofInt_ofNat, ofNat_mul, mul_neg]
  | negSucc a =>
    cases y with
    | ofNat b =>
      rw [hnegSucc a, Int.neg_mul, ofInt_neg]
      show -ofInt (Int.ofNat ((a + 1) * b)) = (-ofNat (a + 1)) * ofNat b
      rw [ofInt_ofNat, ofNat_mul, neg_mul]
    | negSucc b =>
      rw [hnegSucc a, hnegSucc b, Int.neg_mul_neg]
      show ofInt (Int.ofNat ((a + 1) * (b + 1))) = (-ofNat (a + 1)) * (-ofNat (b + 1))
      rw [ofInt_ofNat, ofNat_mul, neg_mul, mul_neg, neg_neg]

/-- Injectivity of `ofInt : ℤ → Fp` on `[-halfP, +halfP]`. -/
theorem int_eq_of_fp_eq {x y : Int}
    (hx : Int.natAbs x ≤ halfP) (hy : Int.natAbs y ≤ halfP)
    (h : ofInt x = ofInt y) : x = y := by
  have hdiff0 : ofInt (x - y) = 0 := by
    rw [ofInt_sub, h, sub_self]
  have habs : Int.natAbs (x - y) < goldilocksP := by
    have hhp : halfP = 9223372034707292160 := rfl
    have hp : goldilocksP = 18446744069414584321 := rfl
    omega
  have hd0 : x - y = 0 := by
    generalize hdeq : x - y = d at hdiff0 habs ⊢
    cases d with
    | ofNat n =>
      have hlt : n < goldilocksP := by simpa using habs
      have hv : n % goldilocksP = 0 := congrArg Fp.val hdiff0
      rw [Nat.mod_eq_of_lt hlt] at hv
      simp [hv]
    | negSucc n =>
      have hlt : n + 1 < goldilocksP := by simpa using habs
      have hv : (goldilocksP - (n + 1) % goldilocksP) % goldilocksP = 0 :=
        congrArg Fp.val hdiff0
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at hv
      omega
  omega

end Fp

/-! ## Section 3: Integer-to-Goldilocks Matrix Multiplication Injectivity -/

/-- Sum over `Fin n` in `ℤ`. -/
def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
                f ⟨n, Nat.lt_succ_self n⟩

/-- Sum over `Fin n` in `Fp`. -/
def sumFinFp : (n : Nat) → (Fin n → Fp) → Fp
  | 0, _ => 0
  | n + 1, f => sumFinFp n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
                f ⟨n, Nat.lt_succ_self n⟩

/-- Exact matrix product over `ℤ`. -/
def intMatMul {M K N : Nat} (A : Fin M → Fin K → Int) (B : Fin K → Fin N → Int) :
    Fin M → Fin N → Int :=
  fun i j => sumFinInt K (fun k => A i k * B k j)

/-- Matrix product over Goldilocks `Fp`. -/
def fpMatMul {M K N : Nat} (A : Fin M → Fin K → Fp) (B : Fin K → Fin N → Fp) :
    Fin M → Fin N → Fp :=
  fun i j => sumFinFp K (fun k => A i k * B k j)

/-- Matrix-vector product over Goldilocks `Fp`. -/
def fpMatVec {M N : Nat} (X : Fin M → Fin N → Fp) (v : Fin N → Fp) : Fin M → Fp :=
  fun i => sumFinFp N (fun j => X i j * v j)

theorem sumFinInt_natAbs_le :
    ∀ (n : Nat) (f : Fin n → Int) (B : Nat),
      (∀ i, Int.natAbs (f i) ≤ B) → Int.natAbs (sumFinInt n f) ≤ n * B
  | 0, _, _, _ => by simp [sumFinInt]
  | n + 1, f, B, hB => by
    simp only [sumFinInt]
    have ih := sumFinInt_natAbs_le n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) B
      (fun i => hB _)
    have hlast := hB ⟨n, Nat.lt_succ_self n⟩
    have htri := Int.natAbs_add_le (sumFinInt n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)
    rw [Nat.succ_mul]
    omega

theorem fp_ofInt_sumFinInt :
    ∀ (n : Nat) (f : Fin n → Int),
      Fp.ofInt (sumFinInt n f) = sumFinFp n (fun i => Fp.ofInt (f i))
  | 0, _ => rfl
  | n + 1, f => by
    simp only [sumFinInt, sumFinFp, Fp.ofInt_add]
    rw [fp_ofInt_sumFinInt n]

theorem fpMatMul_ofInt {M K N : Nat}
    (A : Fin M → Fin K → Int) (B : Fin K → Fin N → Int) (i : Fin M) (j : Fin N) :
    fpMatMul (fun r k => Fp.ofInt (A r k)) (fun k c => Fp.ofInt (B k c)) i j =
      Fp.ofInt (intMatMul A B i j) := by
  unfold fpMatMul intMatMul
  rw [fp_ofInt_sumFinInt]
  congr 1
  funext k
  exact (Fp.ofInt_mul (A i k) (B k j)).symm

/-- Entrywise magnitude bound on integer matrix multiplication. -/
theorem intMatMul_natAbs_le {M K N mMax : Nat}
    (A : Fin M → Fin K → Int) (B : Fin K → Fin N → Int)
    (hA : ∀ i k, Int.natAbs (A i k) ≤ mMax)
    (hB : ∀ k j, Int.natAbs (B k j) ≤ mMax)
    (i : Fin M) (j : Fin N) :
    Int.natAbs (intMatMul A B i j) ≤ K * (mMax * mMax) := by
  unfold intMatMul
  apply sumFinInt_natAbs_le
  intro k
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (hA i k) (hB k j)

/-- **Deliverable 1a — Integer-to-Goldilocks Injectivity (`int_matmul_eq_of_mod_p_eq`):**
For any integer matrices `A ∈ ℤ^{M×K}`, `B ∈ ℤ^{K×N}`, `C ∈ ℤ^{M×N}` with bounded entries
`|A_{ik}| ≤ mMax`, `|B_{kj}| ≤ mMax`, `|C_{ij}| < (p - 1)/2`, and `K * mMax^2 < (p - 1)/2`,
exact equality modulo Goldilocks `p` implies exact equality `(A * B)_{ij} = C_{ij}` over `ℤ`. -/
theorem int_matmul_eq_of_mod_p_eq {M K N mMax : Nat}
    (A : Fin M → Fin K → Int) (B : Fin K → Fin N → Int) (C : Fin M → Fin N → Int)
    (hA : ∀ i k, Int.natAbs (A i k) ≤ mMax)
    (hB : ∀ k j, Int.natAbs (B k j) ≤ mMax)
    (hC : ∀ i j, Int.natAbs (C i j) < halfP)
    (hK : K * (mMax * mMax) < halfP)
    (hMod : ∀ i j,
      fpMatMul (fun r k => Fp.ofInt (A r k)) (fun k c => Fp.ofInt (B k c)) i j =
        Fp.ofInt (C i j)) :
    ∀ i j, intMatMul A B i j = C i j := by
  intro i j
  have hAB_bd : Int.natAbs (intMatMul A B i j) ≤ halfP :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (intMatMul_natAbs_le A B hA hB i j) hK)
  have hC_bd : Int.natAbs (C i j) ≤ halfP := Nat.le_of_lt (hC i j)
  have hfp : Fp.ofInt (intMatMul A B i j) = Fp.ofInt (C i j) := by
    rw [← fpMatMul_ofInt]; exact hMod i j
  exact Fp.int_eq_of_fp_eq hAB_bd hC_bd hfp

/-- Specialization of `int_matmul_eq_of_mod_p_eq` to checked `INT8` (`|a|, |b| ≤ 128`, `K ≤ 2^17`). -/
theorem int8_matmul_eq_of_mod_p_eq {M K N : Nat}
    (A : Fin M → Fin K → Int) (B : Fin K → Fin N → Int) (C : Fin M → Fin N → Int)
    (hA : ∀ i k, Int.natAbs (A i k) ≤ 128)
    (hB : ∀ k j, Int.natAbs (B k j) ≤ 128)
    (hC : ∀ i j, Int.natAbs (C i j) < halfP)
    (hK : K ≤ 131072)
    (hMod : ∀ i j,
      fpMatMul (fun r k => Fp.ofInt (A r k)) (fun k c => Fp.ofInt (B k c)) i j =
        Fp.ofInt (C i j)) :
    ∀ i j, intMatMul A B i j = C i j :=
  int_matmul_eq_of_mod_p_eq A B C hA hB hC (by have : halfP = 9223372034707292160 := rfl; omega) hMod

/-- Specialization of `int_matmul_eq_of_mod_p_eq` to `FP8 E4M3FN` quire (`|a|, |b| ≤ 229376`, `K ≤ 2^27`). -/
theorem fp8_quire_matmul_eq_of_mod_p_eq {M K N : Nat}
    (A : Fin M → Fin K → Int) (B : Fin K → Fin N → Int) (C : Fin M → Fin N → Int)
    (hA : ∀ i k, Int.natAbs (A i k) ≤ 229376)
    (hB : ∀ k j, Int.natAbs (B k j) ≤ 229376)
    (hC : ∀ i j, Int.natAbs (C i j) < halfP)
    (hK : K ≤ 134217728)
    (hMod : ∀ i j,
      fpMatMul (fun r k => Fp.ofInt (A r k)) (fun k c => Fp.ofInt (B k c)) i j =
        Fp.ofInt (C i j)) :
    ∀ i j, intMatMul A B i j = C i j :=
  int_matmul_eq_of_mod_p_eq A B C hA hB hC
    (by
      have h1 : K * (229376 * 229376) ≤ 134217728 * (229376 * 229376) :=
        Nat.mul_le_mul_right _ hK
      have h2 : 134217728 * (229376 * 229376) < halfP := by decide
      exact Nat.lt_of_le_of_lt h1 h2)
    hMod

/-! ## Section 4: Pure-`Init` Finite Counting & Univariate Polynomial Root Bound -/

/-- Exact count of elements `i : Fin n` satisfying boolean predicate `f i = true`. -/
def countFin : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => (if f ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) +
                countFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Exact sum of a `Nat`-valued function over `Fin n`. -/
def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ +
                sumFinNat n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Exact count of Goldilocks field elements `α : Fp` satisfying `P α = true`. -/
def countFp (P : Fp → Bool) : Nat :=
  countFin goldilocksP (fun i => P ⟨i.val, i.isLt⟩)

theorem countFin_le : ∀ (n : Nat) (f : Fin n → Bool), countFin n f ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, f => by
    simp only [countFin]
    have ih := countFin_le n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    cases f ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> omega

theorem countFin_true : ∀ (n : Nat), countFin n (fun _ => true) = n
  | 0 => rfl
  | n + 1 => by simp [countFin, countFin_true n]; omega

theorem countFin_false : ∀ (n : Nat), countFin n (fun _ => false) = 0
  | 0 => rfl
  | n + 1 => by simp [countFin, countFin_false n]

theorem countFin_mono : ∀ (n : Nat) (f g : Fin n → Bool),
    (∀ i, f i = true → g i = true) → countFin n f ≤ countFin n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, hfg => by
    simp only [countFin]
    have ih := countFin_mono n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i hi => hfg _ hi)
    cases hf : f ⟨n, Nat.lt_succ_self n⟩
    · cases g ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> omega
    · have hg := hfg ⟨n, Nat.lt_succ_self n⟩ hf
      rw [hg]; simp; omega

theorem countFin_or_le : ∀ (n : Nat) (f g : Fin n → Bool),
    countFin n (fun i => f i || g i) ≤ countFin n f + countFin n g
  | 0, _, _ => Nat.le_refl 0
  | n + 1, f, g => by
    simp only [countFin]
    have ih := countFin_or_le n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hhead : (if (f ⟨n, Nat.lt_succ_self n⟩ || g ⟨n, Nat.lt_succ_self n⟩) = true then 1 else 0) ≤
        (if f ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) +
        (if g ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) := by
      cases f ⟨n, Nat.lt_succ_self n⟩ <;> cases g ⟨n, Nat.lt_succ_self n⟩ <;> decide
    omega

theorem countFin_eq_point : ∀ (n : Nat) (a : Fin n),
    countFin n (fun i => decide (i = a)) = 1
  | 0, a => Fin.elim0 a
  | n + 1, a => by
    simp only [countFin]
    by_cases ha : a.val = n
    · have haEq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = a := Fin.ext ha.symm
      have hrest : (fun i : Fin n => decide ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = a)) =
          fun _ => false := by
        funext i; apply decide_eq_false; intro h
        have hval : i.val = a.val := congrArg Fin.val h
        omega
      simp only [haEq, decide_true, ↓reduceIte, hrest, countFin_false, Nat.add_zero]
    · have hne : ¬ ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = a) := fun h =>
        ha (congrArg Fin.val h).symm
      have hlt : a.val < n := by omega
      have hrest : (fun i : Fin n => decide ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = a)) =
          fun i : Fin n => decide (i = ⟨a.val, hlt⟩) := by
        funext i
        by_cases hi : i.val = a.val
        · have h2 : i = ⟨a.val, hlt⟩ := Fin.ext hi
          simp [h2]
        · have h1 : ¬ ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = a) := fun h =>
            hi (congrArg Fin.val h)
          have h2 : ¬ (i = ⟨a.val, hlt⟩) := fun h => hi (congrArg Fin.val h)
          simp [h1, h2]
      simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hrest]
      exact countFin_eq_point n ⟨a.val, hlt⟩

theorem countFp_mono {P Q : Fp → Bool} (h : ∀ x, P x = true → Q x = true) :
    countFp P ≤ countFp Q :=
  countFin_mono goldilocksP _ _ (fun i hi => h ⟨i.val, i.isLt⟩ hi)

theorem countFp_false : countFp (fun _ => false) = 0 := countFin_false goldilocksP

theorem countFp_or_le (P Q : Fp → Bool) :
    countFp (fun x => P x || Q x) ≤ countFp P + countFp Q :=
  countFin_or_le goldilocksP _ _

theorem countFp_eq_point (α : Fp) : countFp (fun x => decide (x = α)) = 1 := by
  unfold countFp
  have h : (fun i : Fin goldilocksP => decide ((⟨i.val, i.isLt⟩ : Fp) = α)) =
      fun i : Fin goldilocksP => decide (i = ⟨α.val, α.isLt⟩) := by
    funext i
    by_cases hv : i.val = α.val
    · have h2 : i = ⟨α.val, α.isLt⟩ := Fin.ext hv
      simp [h2]
    · have h1 : ¬ ((⟨i.val, i.isLt⟩ : Fp) = α) := fun h => hv (congrArg Fp.val h)
      have h2 : ¬ (i = ⟨α.val, α.isLt⟩) := fun h => hv (congrArg Fin.val h)
      simp [h1, h2]
  rw [h]
  exact countFin_eq_point goldilocksP ⟨α.val, α.isLt⟩

theorem sumFinNat_congr : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i = g i) → sumFinNat n f = sumFinNat n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    simp only [sumFinNat]
    rw [h ⟨n, Nat.lt_succ_self n⟩, sumFinNat_congr (fun i => h _)]

theorem sumFinNat_ite_const : ∀ (n : Nat) (P : Fin n → Bool) (c : Nat),
    sumFinNat n (fun i => if P i then c else 0) = countFin n P * c
  | 0, _, _ => by simp [sumFinNat, countFin]
  | n + 1, P, c => by
    simp only [sumFinNat, countFin]
    rw [sumFinNat_ite_const n]
    cases P ⟨n, Nat.lt_succ_self n⟩ <;> simp [Nat.add_mul]

/-! ### Horner Polynomials over `Fp` & Root Bound -/

/-- Horner evaluation of polynomial `c_0 + c_1 X + ... + c_d X^d` at `x : Fp`. -/
def evalPoly : List Fp → Fp → Fp
  | [], _ => 0
  | c :: rest, x => c + x * evalPoly rest x

/-- Coefficient-wise polynomial addition (preserving max length). -/
def polyAdd : List Fp → List Fp → List Fp
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

/-- Scalar multiplication of a polynomial. -/
def polyScale (s : Fp) : List Fp → List Fp
  | [] => []
  | c :: rest => (s * c) :: polyScale s rest

/-- Exact Ruffini quotient `Q(X)` satisfying `P(X) - P(α) = (X - α) * Q(X)` (division-free!). -/
def factorPoly (α : Fp) : List Fp → List Fp
  | [] => []
  | [_] => []
  | _ :: rest => polyAdd rest (polyScale α (factorPoly α rest))

theorem evalPoly_polyAdd : ∀ (p q : List Fp) (x : Fp),
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x
  | [], q, x => by simp [polyAdd, evalPoly, Fp.zero_add]
  | p, [], x => by cases p <;> simp [polyAdd, evalPoly, Fp.add_zero]
  | a :: p, b :: q, x => by
    simp only [polyAdd, evalPoly, evalPoly_polyAdd p q x, Fp.left_distrib]
    calc (a + b) + (x * evalPoly p x + x * evalPoly q x)
        = a + (b + (x * evalPoly p x + x * evalPoly q x)) := Fp.add_assoc _ _ _
      _ = a + ((b + x * evalPoly p x) + x * evalPoly q x) := by rw [Fp.add_assoc]
      _ = a + ((x * evalPoly p x + b) + x * evalPoly q x) := by rw [Fp.add_comm b]
      _ = a + (x * evalPoly p x + (b + x * evalPoly q x)) := by rw [Fp.add_assoc]
      _ = (a + x * evalPoly p x) + (b + x * evalPoly q x) := (Fp.add_assoc _ _ _).symm

theorem evalPoly_polyScale (s : Fp) : ∀ (p : List Fp) (x : Fp),
    evalPoly (polyScale s p) x = s * evalPoly p x
  | [], _ => by simp [polyScale, evalPoly, Fp.mul_zero]
  | c :: rest, x => by
    simp only [polyScale, evalPoly, evalPoly_polyScale s rest x, Fp.left_distrib]
    congr 1
    rw [← Fp.mul_assoc, Fp.mul_comm x s, Fp.mul_assoc]

theorem evalPoly_factorPoly (α : Fp) : ∀ (p : List Fp) (x : Fp),
    evalPoly p x - evalPoly p α = (x - α) * evalPoly (factorPoly α p) x
  | [], x => by simp [factorPoly, evalPoly, Fp.sub_self, Fp.mul_zero]
  | [c], x => by
    simp only [factorPoly, evalPoly, Fp.mul_zero, Fp.add_zero, Fp.sub_self]
  | c :: b :: rest, x => by
    have ih := evalPoly_factorPoly α (b :: rest) x
    simp only [factorPoly, evalPoly_polyAdd, evalPoly_polyScale]
    show (c + x * evalPoly (b :: rest) x) - (c + α * evalPoly (b :: rest) α) =
      (x - α) * (evalPoly (b :: rest) x + α * evalPoly (factorPoly α (b :: rest)) x)
    rw [Fp.left_distrib, ← Fp.mul_assoc, Fp.mul_comm (x - α) α, Fp.mul_assoc, ← ih]
    rw [Fp.sub_mul, Fp.mul_sub]
    let rx := evalPoly (b :: rest) x
    let ra := evalPoly (b :: rest) α
    have hlhs : (c + x * rx) - (c + α * ra) = x * rx - α * ra := by
      rw [Fp.sub_eq_add_neg, Fp.neg_add]
      calc (c + x * rx) + (-c + -(α * ra))
          = (c + -c) + (x * rx + -(α * ra)) := by
            rw [Fp.add_assoc, ← Fp.add_assoc (x * rx) (-c), Fp.add_comm (x * rx) (-c),
                Fp.add_assoc (-c) (x * rx), ← Fp.add_assoc]
        _ = 0 + (x * rx - α * ra) := by rw [Fp.add_neg_cancel]; rfl
        _ = x * rx - α * ra := Fp.zero_add _
    have hrhs : (x * rx - α * rx) + (α * rx - α * ra) = x * rx - α * ra := by
      rw [Fp.sub_eq_add_neg, Fp.sub_eq_add_neg, Fp.sub_eq_add_neg]
      calc (x * rx + -(α * rx)) + (α * rx + -(α * ra))
          = x * rx + ((-(α * rx) + α * rx) + -(α * ra)) := by
            rw [Fp.add_assoc, ← Fp.add_assoc (-(α * rx)) (α * rx)]
        _ = x * rx + (0 + -(α * ra)) := by rw [Fp.neg_add_cancel]
        _ = x * rx + -(α * ra) := by rw [Fp.zero_add]
    exact hlhs.trans hrhs.symm

private theorem polyScale_length (s : Fp) : ∀ p : List Fp, (polyScale s p).length = p.length
  | [] => rfl
  | _ :: rest => by simp [polyScale, polyScale_length s rest]

private theorem polyAdd_length : ∀ (p q : List Fp),
    (polyAdd p q).length = max p.length q.length
  | [], q => by simp [polyAdd]
  | p, [] => by cases p <;> simp [polyAdd]
  | _ :: p, _ :: q => by simp [polyAdd, polyAdd_length p q]

private theorem polyAdd_getLast_of_lt : ∀ (p q : List Fp) (hp : p ≠ []) (hlt : q.length < p.length),
    (polyAdd p q).getLast (by
      intro h; have hlen := congrArg List.length h
      rw [polyAdd_length] at hlen
      cases p with | nil => exact hp rfl | cons _ _ => simp at hlen) = p.getLast hp
  | [], _, hp, _ => absurd rfl hp
  | _ :: _, [], _, _ => by simp [polyAdd]
  | _ :: p, _ :: q, _, hlt => by
    cases p with
    | nil => simp at hlt
    | cons p1 ps =>
      have hp' : p1 :: ps ≠ [] := List.cons_ne_nil _ _
      have hlt' : q.length < (p1 :: ps).length := by simp at hlt ⊢; omega
      have hne : polyAdd (p1 :: ps) q ≠ [] := by
        intro h; have hlen := congrArg List.length h; rw [polyAdd_length] at hlen; simp at hlen
      simp only [polyAdd, List.getLast_cons hne, List.getLast_cons hp']
      exact polyAdd_getLast_of_lt (p1 :: ps) q hp' hlt'

private theorem factorPoly_length (α : Fp) : ∀ p : List Fp,
    (factorPoly α p).length = p.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    simp only [factorPoly, polyAdd_length, polyScale_length, factorPoly_length α (b :: rest)]
    simp

private theorem factorPoly_getLast (α : Fp) : ∀ (p : List Fp) (hlen : 2 ≤ p.length),
    (factorPoly α p).getLast (by
      intro h; have hl := congrArg List.length h
      rw [factorPoly_length] at hl; simp at hl; omega) =
      p.getLast (by intro h; subst h; simp at hlen)
  | [], hlen => by simp at hlen
  | [_], hlen => by simp at hlen
  | _ :: b :: rest, _ => by
    have hne : b :: rest ≠ [] := List.cons_ne_nil _ _
    have hlt : (polyScale α (factorPoly α (b :: rest))).length < (b :: rest).length := by
      rw [polyScale_length, factorPoly_length]; simp
    have hEq := polyAdd_getLast_of_lt (b :: rest) (polyScale α (factorPoly α (b :: rest))) hne hlt
    simpa [factorPoly, List.getLast_cons hne] using hEq

/-- Any polynomial of length `m + 1` with nonzero leading coefficient has at most `m` roots in `Fp`. -/
theorem poly_root_bound_monic :
    ∀ (m : Nat) (p : List Fp) (hlen : p.length = m + 1),
      p.getLast (by intro h; subst h; simp at hlen) ≠ 0 →
      countFp (fun x => decide (evalPoly p x = 0)) ≤ m
  | 0, p, hlen, hlast => by
    cases p with
    | nil => simp at hlen
    | cons c rest =>
      cases rest with
      | nil =>
        have hc : c ≠ 0 := by simpa using hlast
        have hfalse : (fun x : Fp => decide (evalPoly [c] x = 0)) = fun _ => false := by
          funext x
          apply decide_eq_false
          simpa [evalPoly, Fp.mul_zero, Fp.add_zero] using hc
        rw [hfalse, countFp_false]
        exact Nat.le_refl 0
      | cons _ _ => simp at hlen
  | m + 1, p, hlen, hlast => by
    by_cases hroot : ∃ α : Fp, evalPoly p α = 0
    · obtain ⟨α, hα⟩ := hroot
      let q := factorPoly α p
      have hqlen : q.length = m + 1 := by
        dsimp [q]; rw [factorPoly_length, hlen]; omega
      have hqlast : q.getLast (by intro h; rw [h] at hqlen; simp at hqlen) ≠ 0 := by
        dsimp [q]
        rw [factorPoly_getLast α p (by omega)]
        exact hlast
      have hsub : ∀ x : Fp,
          decide (evalPoly p x = 0) = true →
          (decide (x = α) || decide (evalPoly q x = 0)) = true := by
        intro x hx
        have hpx : evalPoly p x = 0 := of_decide_eq_true hx
        have hfac : (x - α) * evalPoly q x = 0 := by
          rw [← evalPoly_factorPoly α p x, hpx, hα, Fp.sub_self]
        rcases Fp.mul_eq_zero hfac with hxa | hqx
        · rw [Fp.sub_eq_zero.mp hxa]; simp
        · rw [hqx]; simp
      have h1 := countFp_mono hsub
      have h2 := countFp_or_le (fun x => decide (x = α)) (fun x => decide (evalPoly q x = 0))
      have h3 := countFp_eq_point α
      have h4 := poly_root_bound_monic m q hqlen hqlast
      omega
    · have hfalse : (fun x : Fp => decide (evalPoly p x = 0)) = fun _ => false := by
        funext x; apply decide_eq_false; intro hx; exact hroot ⟨x, hx⟩
      rw [hfalse, countFp_false]
      exact Nat.zero_le _

/-- Strip trailing zero coefficients while preserving polynomial evaluation. -/
def trimZeros : List Fp → List Fp
  | [] => []
  | c :: rest =>
    match trimZeros rest with
    | [] => if c = 0 then [] else [c]
    | t :: ts => c :: t :: ts

theorem evalPoly_trimZeros : ∀ (p : List Fp) (x : Fp), evalPoly (trimZeros p) x = evalPoly p x
  | [], _ => rfl
  | c :: rest, x => by
    have ih := evalPoly_trimZeros rest x
    simp only [trimZeros]
    cases heq : trimZeros rest with
    | nil =>
      have hrest0 : evalPoly rest x = 0 := by rw [← ih, heq]; rfl
      by_cases hc : c = 0 <;> simp [hc, evalPoly, hrest0, Fp.mul_zero, Fp.add_zero]
    | cons t ts =>
      simp only [evalPoly, ← ih, heq]

theorem trimZeros_length_le : ∀ p : List Fp, (trimZeros p).length ≤ p.length
  | [] => Nat.le_refl 0
  | c :: rest => by
    have ih := trimZeros_length_le rest
    simp only [trimZeros]
    cases heq : trimZeros rest with
    | nil => by_cases hc : c = 0 <;> simp [hc]
    | cons t ts => rw [heq] at ih; simp at ih ⊢; omega

private theorem trimZeros_cons_getLast_ne_zero (c : Fp) :
    ∀ (t : List Fp), (∀ h : t ≠ [], t.getLast h ≠ 0) →
      ∀ (hne : (match t with | [] => if c = 0 then [] else [c] | x :: xs => c :: x :: xs) ≠ []),
      (match t with | [] => if c = 0 then [] else [c] | x :: xs => c :: x :: xs).getLast hne ≠ 0
  | [], _, hne => by
    by_cases hc : c = 0
    · simp [hc] at hne
    · simp [hc]
  | x :: xs, ht, _ => by
    simpa using ht (List.cons_ne_nil x xs)

theorem trimZeros_getLast_ne_zero : ∀ (p : List Fp) (hne : trimZeros p ≠ []),
    (trimZeros p).getLast hne ≠ 0
  | [], hne => absurd rfl hne
  | c :: rest, hne =>
    trimZeros_cons_getLast_ne_zero c (trimZeros rest) (trimZeros_getLast_ne_zero rest) hne

theorem trimZeros_ne_nil_of_mem_ne_zero :
    ∀ (p : List Fp), (∃ c ∈ p, c ≠ 0) → trimZeros p ≠ []
  | [], ⟨_, hmem, _⟩ => by simp at hmem
  | c :: rest, ⟨d, hmem, hd⟩ => by
    simp only [List.mem_cons] at hmem
    simp only [trimZeros]
    cases heq : trimZeros rest with
    | nil =>
      rcases hmem with rfl | hrest
      · simp [hd]
      · exact absurd heq (trimZeros_ne_nil_of_mem_ne_zero rest ⟨d, hrest, hd⟩)
    | cons t ts => exact List.cons_ne_nil _ _

/-- **Univariate Polynomial Root Bound over Goldilocks `Fp`**:
any nonzero polynomial of length `N` (degree `< N`) has at most `N - 1` roots in `Fp`. -/
theorem poly_root_bound {p : List Fp} (hnz : ∃ c ∈ p, c ≠ 0) :
    countFp (fun x => decide (evalPoly p x = 0)) ≤ p.length - 1 := by
  have hne : trimZeros p ≠ [] := trimZeros_ne_nil_of_mem_ne_zero p hnz
  have hpos : 0 < (trimZeros p).length := by
    cases h : trimZeros p with
    | nil => exact absurd h hne
    | cons _ _ => simp
  have hlen : (trimZeros p).length = ((trimZeros p).length - 1) + 1 := by omega
  have hlast := trimZeros_getLast_ne_zero p hne
  have hbound := poly_root_bound_monic ((trimZeros p).length - 1) (trimZeros p) hlen hlast
  have heq : (fun x : Fp => decide (evalPoly p x = 0)) =
      fun x : Fp => decide (evalPoly (trimZeros p) x = 0) := by
    funext x; rw [evalPoly_trimZeros]
  rw [heq]
  have hle := trimZeros_length_le p
  omega

/-! ## Section 5: Vandermonde Freivalds Soundness (`vandermonde_freivalds_sound` & `k`-Amplification) -/

/-- Vandermonde challenge vector `r(α) = (1, α, α^2, ..., α^{N-1})^T ∈ Fp^N`. -/
def vandermonde (N : Nat) (α : Fp) : Fin N → Fp :=
  fun j => α.pow j.val

theorem sumFinFp_add : ∀ (n : Nat) (f g : Fin n → Fp),
    sumFinFp n (fun i => f i + g i) = sumFinFp n f + sumFinFp n g
  | 0, _, _ => by simp [sumFinFp, Fp.add_zero]
  | n + 1, f, g => by
    simp only [sumFinFp, sumFinFp_add n]
    let a := sumFinFp n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let b := sumFinFp n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let c := f ⟨n, Nat.lt_succ_self n⟩
    let d := g ⟨n, Nat.lt_succ_self n⟩
    show (a + b) + (c + d) = (a + c) + (b + d)
    calc (a + b) + (c + d) = a + (b + (c + d)) := Fp.add_assoc _ _ _
      _ = a + ((b + c) + d) := by rw [Fp.add_assoc]
      _ = a + ((c + b) + d) := by rw [Fp.add_comm b c]
      _ = a + (c + (b + d)) := by rw [Fp.add_assoc]
      _ = (a + c) + (b + d) := (Fp.add_assoc _ _ _).symm

theorem sumFinFp_sub : ∀ (n : Nat) (f g : Fin n → Fp),
    sumFinFp n (fun i => f i - g i) = sumFinFp n f - sumFinFp n g
  | 0, _, _ => by simp [sumFinFp, Fp.sub_self]
  | n + 1, f, g => by
    simp only [sumFinFp, sumFinFp_sub n]
    let a := sumFinFp n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let b := sumFinFp n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let c := f ⟨n, Nat.lt_succ_self n⟩
    let d := g ⟨n, Nat.lt_succ_self n⟩
    show (a - b) + (c - d) = (a + c) - (b + d)
    rw [Fp.sub_eq_add_neg, Fp.sub_eq_add_neg, Fp.sub_eq_add_neg, Fp.neg_add]
    calc (a + -b) + (c + -d) = a + (-b + (c + -d)) := Fp.add_assoc _ _ _
      _ = a + ((-b + c) + -d) := by rw [Fp.add_assoc]
      _ = a + ((c + -b) + -d) := by rw [Fp.add_comm (-b) c]
      _ = a + (c + (-b + -d)) := by rw [Fp.add_assoc]
      _ = (a + c) + (-b + -d) := (Fp.add_assoc _ _ _).symm

theorem sumFinFp_mul_left (s : Fp) : ∀ (n : Nat) (f : Fin n → Fp),
    s * sumFinFp n f = sumFinFp n (fun i => s * f i)
  | 0, _ => by simp [sumFinFp, Fp.mul_zero]
  | n + 1, f => by simp only [sumFinFp, Fp.left_distrib, sumFinFp_mul_left s n]

theorem sumFinFp_mul_right (s : Fp) : ∀ (n : Nat) (f : Fin n → Fp),
    sumFinFp n f * s = sumFinFp n (fun i => f i * s)
  | 0, _ => by simp [sumFinFp, Fp.zero_mul]
  | n + 1, f => by simp only [sumFinFp, Fp.right_distrib, sumFinFp_mul_right s n]

theorem sumFinFp_zero : ∀ n : Nat, sumFinFp n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp [sumFinFp, sumFinFp_zero n, Fp.add_zero]

theorem sumFinFp_swap : ∀ (m n : Nat) (f : Fin m → Fin n → Fp),
    sumFinFp m (fun i => sumFinFp n (fun j => f i j)) =
      sumFinFp n (fun j => sumFinFp m (fun i => f i j))
  | 0, n, _ => by simp [sumFinFp, sumFinFp_zero]
  | m + 1, n, f => by
    simp only [sumFinFp]
    rw [sumFinFp_swap m n, ← sumFinFp_add]

/-- Associativity of matrix-matrix-vector multiplication: `A (B v) = (A B) v`. -/
theorem fpMatVec_assoc {M K N : Nat}
    (A : Fin M → Fin K → Fp) (B : Fin K → Fin N → Fp) (v : Fin N → Fp) (i : Fin M) :
    fpMatVec A (fpMatVec B v) i = fpMatVec (fpMatMul A B) v i := by
  unfold fpMatVec fpMatMul
  have h1 : sumFinFp K (fun k => A i k * sumFinFp N (fun j => B k j * v j)) =
      sumFinFp K (fun k => sumFinFp N (fun j => A i k * (B k j * v j))) := by
    congr 1; funext k; exact sumFinFp_mul_left (A i k) N (fun j => B k j * v j)
  have h2 : sumFinFp N (fun j => sumFinFp K (fun k => A i k * B k j) * v j) =
      sumFinFp N (fun j => sumFinFp K (fun k => (A i k * B k j) * v j)) := by
    congr 1; funext j; exact sumFinFp_mul_right (v j) K (fun k => A i k * B k j)
  rw [h1, h2, sumFinFp_swap]
  congr 1; funext j; congr 1; funext k
  exact (Fp.mul_assoc _ _ _).symm

/-- Horner evaluation of `List.ofFn f` equals the Vandermonde inner product `∑_{j=0}^{N-1} f(j) α^j`. -/
theorem evalPoly_ofFn : ∀ (N : Nat) (f : Fin N → Fp) (α : Fp),
    evalPoly (List.ofFn f) α = sumFinFp N (fun j => f j * α.pow j.val)
  | 0, _, _ => rfl
  | N + 1, f, α => by
    rw [List.ofFn_succ, evalPoly, evalPoly_ofFn N (fun j => f j.succ) α]
    have hshift : ∀ (m : Nat) (g : Fin (m + 1) → Fp),
        g ⟨0, Nat.zero_lt_succ m⟩ + α * sumFinFp m (fun j => g j.succ * α.pow j.val) =
          sumFinFp (m + 1) (fun j => g j * α.pow j.val) := by
      intro m
      induction m with
      | zero =>
        intro g
        simp [sumFinFp, Fp.pow_zero, Fp.mul_one, Fp.mul_zero, Fp.add_zero, Fp.zero_add]
      | succ k ih =>
        intro g
        simp only [sumFinFp]
        rw [Fp.left_distrib, ← Fp.add_assoc]
        have hih := ih (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        simp only [Fin.succ] at hih ⊢
        rw [hih]
        congr 1
        rw [← Fp.mul_assoc, Fp.mul_comm α (g ⟨k + 1, Nat.lt_succ_self (k + 1)⟩),
            Fp.mul_assoc, ← Fp.pow_succ']
    exact hshift N f

/-- Single-challenge Vandermonde Freivalds predicate: `A (B r(α)) = C r(α)`. -/
def freivaldsAccepts {M K N : Nat}
    (A : Fin M → Fin K → Fp) (B : Fin K → Fin N → Fp) (C : Fin M → Fin N → Fp)
    (α : Fp) : Bool :=
  decide (∀ i : Fin M,
    fpMatVec A (fpMatVec B (vandermonde N α)) i = fpMatVec C (vandermonde N α) i)

/-- **Deliverable 1b — Vandermonde Freivalds Soundness (`vandermonde_freivalds_sound`):**
If `A * B ≠ C` in `𝔽_p^{M × N}`, then at most `N - 1` challenges `α ∈ 𝔽_p` satisfy
`A (B r(α)) = C r(α)` where `r(α) = (1, α, ..., α^{N-1})^T`. -/
theorem vandermonde_freivalds_sound {M K N : Nat}
    (A : Fin M → Fin K → Fp) (B : Fin K → Fin N → Fp) (C : Fin M → Fin N → Fp)
    (hne : ∃ i : Fin M, ∃ j : Fin N, fpMatMul A B i j ≠ C i j) :
    countFp (freivaldsAccepts A B C) ≤ N - 1 := by
  obtain ⟨i₀, j₀, hij⟩ := hne
  let dRow : Fin N → Fp := fun j => fpMatMul A B i₀ j - C i₀ j
  let poly : List Fp := List.ofFn dRow
  have hlen : poly.length = N := List.length_ofFn
  have hnz : ∃ c ∈ poly, c ≠ 0 := by
    refine ⟨dRow j₀, ?_, fun h0 => hij (Fp.sub_eq_zero.mp h0)⟩
    dsimp [poly]
    exact List.mem_ofFn.mpr ⟨j₀, rfl⟩
  have hsub : ∀ α : Fp, freivaldsAccepts A B C α = true →
      decide (evalPoly poly α = 0) = true := by
    intro α hacc
    have hall := of_decide_eq_true hacc
    have hrow := hall i₀
    rw [fpMatVec_assoc] at hrow
    apply decide_eq_true
    dsimp [poly, dRow]
    rw [evalPoly_ofFn]
    have hsubEq : sumFinFp N (fun j => (fpMatMul A B i₀ j - C i₀ j) * α.pow j.val) =
        fpMatVec (fpMatMul A B) (vandermonde N α) i₀ - fpMatVec C (vandermonde N α) i₀ := by
      unfold fpMatVec vandermonde
      rw [← sumFinFp_sub]
      congr 1; funext j; exact Fp.sub_mul _ _ _
    rw [hsubEq, hrow, Fp.sub_self]
  have hle := countFp_mono hsub
  have hrb := poly_root_bound hnz
  rw [hlen] at hrb
  exact Nat.le_trans hle hrb

/-! ### Multi-Challenge Amplification (`k` Independent Challenges) -/

/-- Exact count of `k`-tuples `(α_0, ..., α_{k-1}) ∈ Fp^k` satisfying predicate `P`. -/
def countFpTuples : (k : Nat) → ((Fin k → Fp) → Bool) → Nat
  | 0, P => if P (fun i => Fin.elim0 i) then 1 else 0
  | k + 1, P =>
    sumFinNat goldilocksP (fun i =>
      countFpTuples k (fun rest =>
        P (Fin.cases (⟨i.val, i.isLt⟩ : Fp) rest)))

/-- Predicate holding iff ALL `k` challenges `α_0, ..., α_{k-1}` accept `A (B r(α_t)) = C r(α_t)`. -/
def allK : (k : Nat) → (Fp → Bool) → (Fin k → Fp) → Bool
  | 0, _, _ => true
  | k + 1, Q, αs => Q (αs 0) && allK k Q (fun t => αs t.succ)

/-- Multi-challenge Freivalds acceptance predicate over `k` independent challenges. -/
def freivaldsAcceptsK (k : Nat) {M K N : Nat}
    (A : Fin M → Fin K → Fp) (B : Fin K → Fin N → Fp) (C : Fin M → Fin N → Fp) :
    (Fin k → Fp) → Bool :=
  allK k (freivaldsAccepts A B C)

private theorem countFpTuples_false : ∀ k : Nat, countFpTuples k (fun _ => false) = 0
  | 0 => rfl
  | k + 1 => by
    simp only [countFpTuples]
    have h0 : sumFinNat goldilocksP (fun _ => 0) = 0 := by
      have hite := sumFinNat_ite_const goldilocksP (fun _ => false) 0
      simpa [countFin_false] using hite
    rw [sumFinNat_congr (fun _ => countFpTuples_false k), h0]

private theorem allK_true : ∀ (k : Nat) (αs : Fin k → Fp), allK k (fun _ => true) αs = true
  | 0, _ => rfl
  | k + 1, αs => by simp [allK, allK_true k]

theorem countFpTuples_allK (Q : Fp → Bool) :
    ∀ k : Nat, countFpTuples k (allK k Q) = (countFp Q) ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [countFpTuples]
    have hstep : ∀ i : Fin goldilocksP,
        countFpTuples k (fun rest => allK (k + 1) Q (Fin.cases (⟨i.val, i.isLt⟩ : Fp) rest)) =
          if Q ⟨i.val, i.isLt⟩ then countFpTuples k (allK k Q) else 0 := by
      intro i
      have hfn : (fun rest : Fin k → Fp =>
          allK (k + 1) Q (Fin.cases (⟨i.val, i.isLt⟩ : Fp) rest)) =
          if Q ⟨i.val, i.isLt⟩ then allK k Q else fun _ => false := by
        funext rest
        simp only [allK, Fin.cases_zero, Fin.cases_succ]
        cases Q ⟨i.val, i.isLt⟩ <;> simp
      rw [hfn]
      cases Q ⟨i.val, i.isLt⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact countFpTuples_false k
      · simp
    rw [sumFinNat_congr hstep, sumFinNat_ite_const, countFpTuples_allK Q k]
    unfold countFp
    rw [Nat.pow_succ, Nat.mul_comm]

theorem countFpTuples_total (k : Nat) : countFpTuples k (fun _ => true) = goldilocksP ^ k := by
  have hall : (fun _ : Fin k → Fp => true) = allK k (fun _ => true) := by
    funext αs; exact (allK_true k αs).symm
  rw [hall, countFpTuples_allK]
  unfold countFp
  rw [countFin_true]

/-- **Deliverable 1c — Multi-Challenge Amplification (`vandermonde_freivalds_k_sound`):**
For `k` independent challenges `α_0, ..., α_{k-1} ∈ 𝔽_p`, at most `(N - 1)^k` out of `p^k`
challenge tuples accept any false `C ≠ A * B`. -/
theorem vandermonde_freivalds_k_sound (k : Nat) {M K N : Nat}
    (A : Fin M → Fin K → Fp) (B : Fin K → Fin N → Fp) (C : Fin M → Fin N → Fp)
    (hne : ∃ i : Fin M, ∃ j : Fin N, fpMatMul A B i j ≠ C i j) :
    countFpTuples k (freivaldsAcceptsK k A B C) ≤ (N - 1) ^ k ∧
      countFpTuples k (fun _ => true) = goldilocksP ^ k := by
  refine ⟨?_, countFpTuples_total k⟩
  unfold freivaldsAcceptsK
  rw [countFpTuples_allK]
  exact Nat.pow_le_pow_left (vandermonde_freivalds_sound A B C hne) k

/-- **128-Bit PQ QROM Numerical Soundness (`k = 5`, `N ≤ 2^13 = 8192`):**
`count / p^5 ≤ ((N - 1) / p)^5 ≤ 2^{-255}` (stated losslessly in exact `ℕ` arithmetic). -/
theorem vandermonde_freivalds_k5_pq_sound {M K N : Nat}
    (hN : N ≤ 8192)
    (A : Fin M → Fin K → Fp) (B : Fin K → Fin N → Fp) (C : Fin M → Fin N → Fp)
    (hne : ∃ i : Fin M, ∃ j : Fin N, fpMatMul A B i j ≠ C i j) :
    countFpTuples 5 (freivaldsAcceptsK 5 A B C) * 2 ^ 255 ≤ goldilocksP ^ 5 := by
  have h1 := (vandermonde_freivalds_k_sound 5 A B C hne).1
  have h2 : (N - 1) ^ 5 ≤ 8191 ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h3 : 8191 ^ 5 * 2 ^ 255 ≤ goldilocksP ^ 5 := by decide
  exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ 255) (Nat.le_trans h1 h2)) h3

/-- **Combined End-to-End Integer Freivalds Soundness (`int_vandermonde_freivalds_k_sound`):**
If integer matrices `A, B, C` satisfy the Goldilocks no-wraparound bounds and `A * B ≠ C`
over `ℤ`, then over `k` independent Goldilocks challenges at most `(N - 1)^k` out of `p^k`
challenge tuples pass the Vandermonde Freivalds check. -/
theorem int_vandermonde_freivalds_k_sound (k : Nat) {M K N mMax : Nat}
    (A : Fin M → Fin K → Int) (B : Fin K → Fin N → Int) (C : Fin M → Fin N → Int)
    (hA : ∀ i k, Int.natAbs (A i k) ≤ mMax)
    (hB : ∀ k j, Int.natAbs (B k j) ≤ mMax)
    (hC : ∀ i j, Int.natAbs (C i j) < halfP)
    (hK : K * (mMax * mMax) < halfP)
    (hneZ : ∃ i : Fin M, ∃ j : Fin N, intMatMul A B i j ≠ C i j) :
    countFpTuples k
      (freivaldsAcceptsK k
        (fun i r => Fp.ofInt (A i r))
        (fun r j => Fp.ofInt (B r j))
        (fun i j => Fp.ofInt (C i j))) ≤ (N - 1) ^ k := by
  have hneF : ∃ i : Fin M, ∃ j : Fin N,
      fpMatMul (fun i r => Fp.ofInt (A i r)) (fun r j => Fp.ofInt (B r j)) i j ≠
        Fp.ofInt (C i j) := by
    apply Classical.byContradiction
    intro hall
    have hMod : ∀ i j,
        fpMatMul (fun i r => Fp.ofInt (A i r)) (fun r j => Fp.ofInt (B r j)) i j =
          Fp.ofInt (C i j) := by
      intro i j
      apply Classical.byContradiction
      intro hneq
      exact hall ⟨i, j, hneq⟩
    obtain ⟨i, j, hneij⟩ := hneZ
    exact hneij (int_matmul_eq_of_mod_p_eq A B C hA hB hC hK hMod i j)
  exact (vandermonde_freivalds_k_sound k _ _ _ hneF).1

/-- **Horner-Order Vandermonde Vector:** `r_rev(α) = (α^{N-1}, α^{N-2}, ..., α, 1)^T`,
matching forward left-to-right Horner accumulation in streaming `FreivaldsCommitted` / `FreivaldsCore`. -/
def hornerVec (N : Nat) (α : Fp) : Fin N → Fp :=
  fun j => α.pow (N - 1 - j.val)

/-- Horner-order single-challenge Freivalds acceptance predicate. -/
def hornerFreivaldsAccepts {M K N : Nat}
    (A : Fin M → Fin K → Fp) (B : Fin K → Fin N → Fp) (C : Fin M → Fin N → Fp)
    (α : Fp) : Bool :=
  decide (∀ i : Fin M, fpMatVec A (fpMatVec B (hornerVec N α)) i = fpMatVec C (hornerVec N α) i)

/-- Horner-order `k`-challenge Freivalds acceptance predicate. -/
def hornerFreivaldsAcceptsK (k : Nat) {M K N : Nat}
    (A : Fin M → Fin K → Fp) (B : Fin K → Fin N → Fp) (C : Fin M → Fin N → Fp)
    (αs : Fin k → Fp) : Bool :=
  allK k (hornerFreivaldsAccepts A B C) αs

private theorem fpMatVec_rev_eq {R N : Nat} (M : Fin R → Fin N → Fp) (α : Fp) (i : Fin R) :
    fpMatVec M (hornerVec N α) i =
      fpMatVec (fun r (j : Fin N) => M r ⟨N - 1 - j.val, by omega⟩) (vandermonde N α) i := by
  unfold fpMatVec hornerVec vandermonde
  have hrev : ∀ (n : Nat) (f : Fin n → Fp),
      sumFinFp n (fun j => f ⟨n - 1 - j.val, by omega⟩) = sumFinFp n f := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro f
      have hsplit : ∀ (k : Nat) (g : Fin (k + 1) → Fp),
          sumFinFp (k + 1) g = g ⟨0, Nat.zero_lt_succ k⟩ + sumFinFp k (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
        intro k
        induction k with
        | zero => intro g; simp [sumFinFp, Fp.add_zero, Fp.zero_add]
        | succ k' ihk =>
          intro g
          rw [sumFinFp, ihk (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩), Fp.add_assoc]
          rfl
      simp only [Nat.add_sub_cancel]
      rw [hsplit m (fun j => f ⟨m - j.val, by omega⟩), sumFinFp]
      have h0 : (⟨m - 0, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
      rw [h0]
      have htail : (fun j : Fin m => f ⟨m - (j.val + 1), by omega⟩) =
          (fun j : Fin m => f ⟨(m - 1 - j.val), by omega⟩) := by
        funext j; congr 1; apply Fin.ext; dsimp only; omega
      rw [htail, ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩), Fp.add_comm]
  have hstep := hrev N (fun j => M i j * α.pow (N - 1 - j.val))
  rw [← hstep]
  congr 1; funext j
  have hsub : N - 1 - (N - 1 - j.val) = j.val := by omega
  rw [hsub]

/-- **Forward-Horner `k`-Challenge Soundness Corollary (`horner_freivalds_k_sound`):**
Forward left-to-right Horner evaluation `r_rev(α) = (α^{N-1}, ..., 1)` achieves the exact
same `(N - 1)^k / p^k` soundness bound as ascending Vandermonde `r(α) = (1, ..., α^{N-1})`. -/
theorem horner_freivalds_k_sound (k : Nat) {M K N : Nat}
    (A : Fin M → Fin K → Fp) (B : Fin K → Fin N → Fp) (C : Fin M → Fin N → Fp)
    (hne : ∃ i : Fin M, ∃ j : Fin N, fpMatMul A B i j ≠ C i j) :
    countFpTuples k (hornerFreivaldsAcceptsK k A B C) ≤ (N - 1) ^ k := by
  let B' : Fin K → Fin N → Fp := fun r j => B r ⟨N - 1 - j.val, by omega⟩
  let C' : Fin M → Fin N → Fp := fun i j => C i ⟨N - 1 - j.val, by omega⟩
  have hne' : ∃ i : Fin M, ∃ j : Fin N, fpMatMul A B' i j ≠ C' i j := by
    obtain ⟨i, j, hij⟩ := hne
    refine ⟨i, ⟨N - 1 - j.val, by omega⟩, ?_⟩
    have hidx : (⟨N - 1 - (N - 1 - j.val), by omega⟩ : Fin N) = j := Fin.ext (by dsimp only; omega)
    simpa [B', C', fpMatMul, hidx] using hij
  have heq : hornerFreivaldsAccepts A B C = freivaldsAccepts A B' C' := by
    funext α
    unfold hornerFreivaldsAccepts freivaldsAccepts
    have hB : fpMatVec B (hornerVec N α) = fpMatVec B' (vandermonde N α) := by
      funext r; exact fpMatVec_rev_eq B α r
    have hC : fpMatVec C (hornerVec N α) = fpMatVec C' (vandermonde N α) := by
      funext i; exact fpMatVec_rev_eq C α i
    rw [hB, hC]
  have heqK : hornerFreivaldsAcceptsK k A B C = freivaldsAcceptsK k A B' C' := by
    unfold hornerFreivaldsAcceptsK freivaldsAcceptsK; rw [heq]
  rw [heqK]
  exact (vandermonde_freivalds_k_sound k A B' C' hne').1

/-! ## Section 6: Explicit Axiom Fence (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCCAiurZkml.Matmul.FreivaldsProof.goldilocksP_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms goldilocksP_prime

/-- info: 'IxCCAiurZkml.Matmul.FreivaldsProof.int_matmul_eq_of_mod_p_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_matmul_eq_of_mod_p_eq

/-- info: 'IxCCAiurZkml.Matmul.FreivaldsProof.vandermonde_freivalds_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vandermonde_freivalds_sound

/-- info: 'IxCCAiurZkml.Matmul.FreivaldsProof.vandermonde_freivalds_k_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vandermonde_freivalds_k_sound

/-- info: 'IxCCAiurZkml.Matmul.FreivaldsProof.vandermonde_freivalds_k5_pq_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vandermonde_freivalds_k5_pq_sound

/-- info: 'IxCCAiurZkml.Matmul.FreivaldsProof.int_vandermonde_freivalds_k_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_vandermonde_freivalds_k_sound

/-- info: 'IxCCAiurZkml.Matmul.FreivaldsProof.horner_freivalds_k_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms horner_freivalds_k_sound

end IxCCAiurZkml.Matmul.FreivaldsProof
