import IxMP.Mpn.Proof.Window
import IxMP.Field.Prime

/-!
# Shared Abstract DFT, Linear Convolution & Radix-4 Step Specs (`IxMP.Mpn.Proof.NttDft`)

Provides the pure-`Nat` mathematical foundation shared by `IxMP.Mpn.Proof.NttMul` and
`IxMP.Mpn.Proof.NttFast`:
* `sumRange`, `linConv`, `evalMod`, `bitRev`, `difSpec`, `ditSpec`
* `difSpec_eq_evalMod`, `ditSpec_difSpec_cancel`, `linConv_evalMod`, `linConv_weighted_sum`
* Radix-4 two-stage identities `difSpec_step2` and `ditSpec_step2`
* Helper arithmetic lemmas `sqPowMod`, `coprime_of_isPrime_ne`, `dvd_sub_of_mod_eq`
-/

set_option autoImplicit false

namespace IxMP.Mpn.NttMul

open IxMP.Spec IxMP.Field

/-- Compute `x ^ (2 ^ k) mod p` recursively by squaring (for kernel root checks). -/
def sqPowMod (p x : Nat) : Nat → Nat
  | 0 => x % p
  | k + 1 => sqPowMod p ((x * x) % p) k

theorem sqPowMod_eq (p x : Nat) : ∀ k, sqPowMod p x k = x ^ (2 ^ k) % p
  | 0 => by simp only [sqPowMod, Nat.pow_zero, Nat.pow_one]
  | k + 1 => by
    unfold sqPowMod
    rw [sqPowMod_eq p ((x * x) % p) k, ← Nat.pow_mod (x * x) (2 ^ k), ← Nat.pow_two,
      ← Nat.pow_mul]
    have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]

theorem coprime_of_isPrime_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.Coprime p q := by
  unfold Nat.Coprime
  rcases hp.2 (Nat.gcd p q) (Nat.gcd_dvd_left p q) with h1 | hEq
  · exact h1
  · have hpdvd : p ∣ q := hEq ▸ Nat.gcd_dvd_right p q
    rcases hq.2 p hpdvd with hq1 | hqp
    · have := hp.1; omega
    · exact absurd hqp hne

theorem dvd_sub_of_mod_eq {a b m : Nat} (hle : b ≤ a) (hm : a % m = b % m) :
    m ∣ (a - b) := by
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  refine ⟨a / m - b / m, ?_⟩
  rw [Nat.mul_sub]
  omega

/-! ## Pure-`Nat` Sums, Polynomial Eval, Linear Convolution, and DIF/DIT Specs -/

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    unfold sumRange
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n' (Nat.lt_succ_self n')]

theorem sumRange_zero_fun (n : Nat) : sumRange (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n' ih => unfold sumRange; rw [ih, Nat.add_zero]

theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => rfl
  | succ n' ih => unfold sumRange; rw [ih]; omega

theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumRange (fun i => c * f i) n = c * sumRange f n := by
  induction n with
  | zero => simp only [sumRange, Nat.mul_zero]
  | succ n' ih => unfold sumRange; rw [ih, Nat.mul_add]

theorem sumRange_mul_right (f : Nat → Nat) (c n : Nat) :
    sumRange (fun i => f i * c) n = sumRange f n * c := by
  induction n with
  | zero => simp only [sumRange, Nat.zero_mul]
  | succ n' ih => unfold sumRange; rw [ih, Nat.add_mul]

theorem sumRange_split (f : Nat → Nat) (a b : Nat) :
    sumRange f (a + b) = sumRange f a + sumRange (fun i => f (a + i)) b := by
  induction b with
  | zero => simp only [Nat.add_zero, sumRange]
  | succ b' ih =>
    rw [Nat.add_succ, sumRange, ih, sumRange, Nat.add_assoc]

theorem sumRange_swap (f : Nat → Nat → Nat) (n m : Nat) :
    sumRange (fun i => sumRange (fun j => f i j) m) n =
      sumRange (fun j => sumRange (fun i => f i j) n) m := by
  induction n with
  | zero =>
    simp only [sumRange]
    exact (sumRange_zero_fun m).symm
  | succ n' ih =>
    have h1 : sumRange (fun i => sumRange (fun j => f i j) m) (n' + 1) =
        sumRange (fun i => sumRange (fun j => f i j) m) n' + sumRange (fun j => f n' j) m := rfl
    rw [h1, ih]
    exact (sumRange_add (fun j => sumRange (fun i => f i j) n') (fun j => f n' j) m).symm

theorem sumRange_mod (p : Nat) (f : Nat → Nat) (n : Nat) :
    sumRange (fun i => f i % p) n % p = sumRange f n % p := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    unfold sumRange
    rw [Nat.add_mod, ih, Nat.mod_mod, ← Nat.add_mod]

theorem sumRange_le_mul (f : Nat → Nat) (B n : Nat) (h : ∀ i, i < n → f i ≤ B) :
    sumRange f n ≤ n * B := by
  induction n with
  | zero => simp only [sumRange, Nat.zero_mul, Nat.le_refl]
  | succ n' ih =>
    unfold sumRange
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n' (Nat.lt_succ_self n')
    rw [Nat.succ_mul]
    omega

/-- Linear convolution coefficient `C_i = ∑_{j ≤ i} a[j] * b[i - j]`. -/
def linConv (a b : Array UInt64) (i : Nat) : Nat :=
  sumRange (fun j => (limbAt a j).toNat * (limbAt b (i - j)).toNat) (i + 1)

theorem linConv_eq_sumRange_a (a b : Array UInt64) (i : Nat) :
    linConv a b i = sumRange (fun j => if j ≤ i then (limbAt a j).toNat * (limbAt b (i - j)).toNat else 0) a.size := by
  unfold linConv
  by_cases hle : i + 1 ≤ a.size
  · have hsplit : a.size = (i + 1) + (a.size - (i + 1)) := by omega
    rw [hsplit, sumRange_split (f := fun j => if j ≤ i then (limbAt a j).toNat * (limbAt b (i - j)).toNat else 0)]
    have htail : sumRange (fun k =>
        if i + 1 + k ≤ i then (limbAt a (i + 1 + k)).toNat * (limbAt b (i - (i + 1 + k))).toNat else 0)
        (a.size - (i + 1)) = 0 := by
      rw [sumRange_congr (g := fun _ => 0)]
      · exact sumRange_zero_fun _
      · intro k _; rw [ite_eq_right (by omega)]
    rw [htail, Nat.add_zero]
    exact sumRange_congr (fun j hj => by rw [ite_eq_left (by omega)])
  · have hsplit : i + 1 = a.size + (i + 1 - a.size) := by omega
    rw [hsplit, sumRange_split]
    have htail : sumRange (fun k =>
        (limbAt a (a.size + k)).toNat * (limbAt b (i - (a.size + k))).toNat)
        (i + 1 - a.size) = 0 := by
      rw [sumRange_congr (g := fun _ => 0)]
      · exact sumRange_zero_fun _
      · intro k _
        rw [limbAt_of_le (by omega), UInt64.toNat_zero, Nat.zero_mul]
    rw [htail, Nat.add_zero]
    exact sumRange_congr (fun j hj => by rw [ite_eq_left (by omega)])

theorem linConv_zero_of_ge (a b : Array UInt64) (i : Nat) (hi : a.size + b.size ≤ i) :
    linConv a b i = 0 := by
  rw [linConv_eq_sumRange_a, sumRange_congr (g := fun _ => 0)]
  · exact sumRange_zero_fun _
  · intro j hj
    split
    · rw [limbAt_of_le (a := b) (by omega), UInt64.toNat_zero, Nat.mul_zero]
    · rfl

theorem linConv_lt_bound (a b : Array UInt64) (i : Nat) (h : a.size + b.size ≤ 2 ^ 28) :
    linConv a b i < 2 ^ 155 := by
  have hterm : ∀ j l, (limbAt a j).toNat * (limbAt b l).toNat ≤ (2 ^ 64 - 1) ^ 2 := by
    intro j l
    have h1 := UInt64.toNat_lt (limbAt a j)
    have h2 := UInt64.toNat_lt (limbAt b l)
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  by_cases hab : a.size ≤ b.size
  · have hmin : a.size ≤ 2 ^ 27 := by omega
    have hle : linConv a b i ≤ a.size * (2 ^ 64 - 1) ^ 2 := by
      rw [linConv_eq_sumRange_a]
      apply sumRange_le_mul
      intro j _
      split
      · exact hterm j (i - j)
      · exact Nat.zero_le _
    have hlt : a.size * (2 ^ 64 - 1) ^ 2 < 2 ^ 155 := by
      have hm := Nat.mul_le_mul_right ((2 ^ 64 - 1) ^ 2) hmin
      have hsq : (2 ^ 64 - 1) ^ 2 < (2 ^ 64) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]
        exact Nat.mul_lt_mul_of_lt_of_lt (by decide) (by decide)
      have hc : (2 : Nat) ^ 27 * (2 ^ 64 - 1) ^ 2 < 2 ^ 155 := by
        calc (2 : Nat) ^ 27 * (2 ^ 64 - 1) ^ 2
            < 2 ^ 27 * (2 ^ 64) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          _ = 2 ^ 155 := by rw [← Nat.pow_mul, ← Nat.pow_add]
      exact Nat.lt_of_le_of_lt hm hc
    exact Nat.lt_of_le_of_lt hle hlt
  · have hmin : b.size ≤ 2 ^ 27 := by omega
    have hswap : linConv a b i = linConv b a i := by
      unfold linConv
      have hrev : ∀ (n : Nat) (g : Nat → Nat),
          sumRange g n = sumRange (fun j => g (n - 1 - j)) n := by
        intro n
        induction n with
        | zero => intro g; rfl
        | succ n' ihn =>
          intro g
          rw [sumRange, ihn g]
          have hsp : n' + 1 = 1 + n' := by omega
          have hsplit' : sumRange (fun j => g (n' + 1 - 1 - j)) (n' + 1) =
              sumRange (fun j => g (n' + 1 - 1 - j)) 1 +
              sumRange (fun j => g (n' + 1 - 1 - (1 + j))) n' := by
            rw [show sumRange (fun j => g (n' + 1 - 1 - j)) (n' + 1) =
                  sumRange (fun j => g (n' + 1 - 1 - j)) (1 + n') by rw [hsp]]
            exact sumRange_split _ 1 n'
          rw [hsplit']
          simp only [sumRange, Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel]
          have heq : sumRange (fun j => g (n' - (1 + j))) n' =
              sumRange (fun j => g (n' - 1 - j)) n' :=
            sumRange_congr (fun j _ => by congr 1; omega)
          rw [heq, Nat.add_comm]
      have hrev_i := hrev (i + 1) (fun j => (limbAt a j).toNat * (limbAt b (i - j)).toNat)
      simp only [Nat.add_sub_cancel] at hrev_i
      rw [hrev_i]
      exact sumRange_congr (fun j hj => by
        rw [Nat.mul_comm]
        have he : i - (i - j) = j := by omega
        rw [he])
    rw [hswap]
    have hle : linConv b a i ≤ b.size * (2 ^ 64 - 1) ^ 2 := by
      rw [linConv_eq_sumRange_a]
      apply sumRange_le_mul
      intro j _
      split
      · exact hterm (i - j) j |> fun x => by rwa [Nat.mul_comm] at x
      · exact Nat.zero_le _
    have hsq : (2 ^ 64 - 1) ^ 2 < (2 ^ 64) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]
      exact Nat.mul_lt_mul_of_lt_of_lt (by decide) (by decide)
    have hc : (2 : Nat) ^ 27 * (2 ^ 64 - 1) ^ 2 < 2 ^ 155 := by
      calc (2 : Nat) ^ 27 * (2 ^ 64 - 1) ^ 2
          < 2 ^ 27 * (2 ^ 64) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 2 ^ 155 := by rw [← Nat.pow_mul, ← Nat.pow_add]
    have hm := Nat.mul_le_mul_right ((2 ^ 64 - 1) ^ 2) hmin
    omega

/-- Master polynomial convolution identity over `Nat` (specializes to both base `2^64` and
NTT evaluation points `x`). -/
theorem sum_linConv_mul_pow (a b : Array UInt64) (X : Nat) :
    sumRange (fun i => linConv a b i * X ^ i) (a.size + b.size) =
      sumRange (fun j => (limbAt a j).toNat * X ^ j) a.size *
      sumRange (fun l => (limbAt b l).toNat * X ^ l) b.size := by
  have h1 : sumRange (fun i => linConv a b i * X ^ i) (a.size + b.size) =
      sumRange (fun i => sumRange (fun j =>
        (if j ≤ i then (limbAt a j).toNat * (limbAt b (i - j)).toNat else 0) * X ^ i) a.size)
        (a.size + b.size) := by
    apply sumRange_congr
    intro i _
    rw [linConv_eq_sumRange_a, sumRange_mul_right]
  rw [h1, sumRange_swap]
  have h2 : sumRange (fun j => sumRange (fun i =>
      (if j ≤ i then (limbAt a j).toNat * (limbAt b (i - j)).toNat else 0) * X ^ i)
      (a.size + b.size)) a.size =
      sumRange (fun j => ((limbAt a j).toNat * X ^ j) *
        sumRange (fun l => (limbAt b l).toNat * X ^ l) b.size) a.size := by
    apply sumRange_congr
    intro j hj
    have hsplit1 : a.size + b.size = j + (b.size + (a.size - j)) := by omega
    rw [hsplit1, sumRange_split]
    have hzero1 : sumRange (fun i =>
        (if j ≤ i then (limbAt a j).toNat * (limbAt b (i - j)).toNat else 0) * X ^ i) j = 0 := by
      rw [sumRange_congr (g := fun _ => 0)]
      · exact sumRange_zero_fun _
      · intro i hi; rw [ite_eq_right (by omega), Nat.zero_mul]
    rw [hzero1, Nat.zero_add, sumRange_split]
    have hzero2 : sumRange (fun k =>
        (if j ≤ j + (b.size + k) then
          (limbAt a j).toNat * (limbAt b (j + (b.size + k) - j)).toNat else 0) *
          X ^ (j + (b.size + k))) (a.size - j) = 0 := by
      rw [sumRange_congr (g := fun _ => 0)]
      · exact sumRange_zero_fun _
      · intro k _
        rw [ite_eq_left (by omega)]
        have hsub : j + (b.size + k) - j = b.size + k := by omega
        rw [hsub, limbAt_of_le (a := b) (by omega), UInt64.toNat_zero, Nat.mul_zero, Nat.zero_mul]
    rw [hzero2, Nat.add_zero, ← sumRange_mul_left]
    apply sumRange_congr
    intro l _
    rw [ite_eq_left (by omega)]
    have hsub : j + l - j = l := by omega
    rw [hsub, Nat.pow_add]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [h2, sumRange_mul_right]

theorem sumRange_limbs_eq_natOfLimbs (a : Array UInt64) :
    sumRange (fun j => (limbAt a j).toNat * (2 ^ 64) ^ j) a.size = natOfLimbs a.toList := by
  rw [natOfLimbs_toList]
  suffices h : ∀ len, sumRange (fun j => (limbAt a j).toNat * (2 ^ 64) ^ j) len =
      natOfWindow a 0 len from h a.size
  intro len
  induction len with
  | zero => rfl
  | succ len' ih =>
    rw [sumRange, ih, natOfWindow_succ_high, Nat.zero_add, Nat.mul_comm]

theorem linConv_weighted_sum (a b : Array UInt64) :
    sumRange (fun i => linConv a b i * (2 ^ 64) ^ i) (a.size + b.size) =
      natOfLimbs a.toList * natOfLimbs b.toList := by
  rw [sum_linConv_mul_pow, sumRange_limbs_eq_natOfLimbs, sumRange_limbs_eq_natOfLimbs]

/-- Modular polynomial evaluation `∑_{i < n} f(i) * x^i mod p`. -/
def evalMod (p : Nat) (f : Nat → Nat) (n x : Nat) : Nat :=
  sumRange (fun i => f i * x ^ i) n % p

theorem evalMod_congr {p : Nat} {f g : Nat → Nat} {n x : Nat}
    (h : ∀ i, i < n → f i % p = g i % p) :
    evalMod p f n x = evalMod p g n x := by
  unfold evalMod
  rw [← sumRange_mod p (fun i => f i * x ^ i) n, ← sumRange_mod p (fun i => g i * x ^ i) n]
  congr 1
  apply sumRange_congr
  intro i hi
  rw [Nat.mul_mod, h i hi, ← Nat.mul_mod]

theorem linConv_evalMod (p : Nat) (a b : Array UInt64) (N x : Nat) (hN : a.size + b.size ≤ N) :
    evalMod p (linConv a b) N x =
      (evalMod p (fun j => (limbAt a j).toNat) N x *
       evalMod p (fun l => (limbAt b l).toNat) N x) % p := by
  unfold evalMod
  have hzero : ∀ (f : Nat → Nat) (m : Nat), m ≤ N → (∀ i, m ≤ i → f i = 0) →
      sumRange (fun i => f i * x ^ i) N = sumRange (fun i => f i * x ^ i) m := by
    intro f m hm hf
    have hsp : N = m + (N - m) := by omega
    rw [hsp, sumRange_split]
    have ht : sumRange (fun k => f (m + k) * x ^ (m + k)) (N - m) = 0 := by
      rw [sumRange_congr (g := fun _ => 0)]
      · exact sumRange_zero_fun _
      · intro k _; rw [hf (m + k) (by omega), Nat.zero_mul]
    rw [ht, Nat.add_zero]
  rw [hzero (linConv a b) (a.size + b.size) hN (linConv_zero_of_ge a b)]
  rw [hzero (fun j => (limbAt a j).toNat) a.size (by omega)
        (fun i hi => by rw [limbAt_of_le hi, UInt64.toNat_zero])]
  rw [hzero (fun l => (limbAt b l).toNat) b.size (by omega)
        (fun i hi => by rw [limbAt_of_le hi, UInt64.toNat_zero])]
  rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, sum_linConv_mul_pow]

/-- Bit reversal of the low `k` bits of `idx`. -/
def bitRev : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, idx =>
    if idx < 2 ^ k then 2 * bitRev k idx
    else 2 * bitRev k (idx - 2 ^ k) + 1

/-- Pure mathematical specification of `k`-stage Gentleman-Sande (DIF) forward NTT. -/
def difSpec (p : Nat) : Nat → Nat → (Nat → Nat) → (Nat → Nat)
  | 0, _, f => fun idx => f idx % p
  | k + 1, ω, f =>
    let h := 2 ^ k
    let ω2 := (ω * ω) % p
    fun idx =>
      if idx < h then
        difSpec p k ω2 (fun i => (f i + f (i + h)) % p) idx
      else
        difSpec p k ω2 (fun i => ((f i + p - f (i + h) % p) * (ω ^ i % p)) % p) (idx - h)

/-- Pure mathematical specification of `k`-stage Cooley-Tukey (DIT) inverse NTT. -/
def ditSpec (p : Nat) : Nat → Nat → (Nat → Nat) → (Nat → Nat)
  | 0, _, f => fun idx => f idx % p
  | k + 1, ω, f =>
    let h := 2 ^ k
    let ω2 := (ω * ω) % p
    let l := ditSpec p k ω2 f
    let r := ditSpec p k ω2 (fun i => f (i + h))
    fun idx =>
      if idx < h then
        (l idx + (ω ^ idx % p) * r idx) % p
      else
        (l (idx - h) + p - ((ω ^ (idx - h) % p) * r (idx - h)) % p) % p

theorem difSpec_congr {p k ω : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < 2 ^ k → f i % p = g i % p) :
    ∀ idx, idx < 2 ^ k → difSpec p k ω f idx = difSpec p k ω g idx := by
  induction k generalizing ω f g with
  | zero =>
    intro idx hidx
    unfold difSpec
    exact h idx hidx
  | succ k' ih =>
    intro idx hidx
    have hpow : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by rw [Nat.pow_succ]; omega
    unfold difSpec
    dsimp only
    by_cases hlt : idx < 2 ^ k'
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      apply ih _ idx hlt
      intro i hi
      rw [Nat.mod_mod, Nat.mod_mod, Nat.add_mod, h i (by omega), h (i + 2 ^ k') (by omega),
        ← Nat.add_mod]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      apply ih _ (idx - 2 ^ k') (by omega)
      intro i hi
      rw [Nat.mod_mod, Nat.mod_mod, Nat.mul_mod, Nat.mul_mod (g i + p - g (i + 2 ^ k') % p)]
      congr 2
      have hfi : f i % p = g i % p := h i (by omega)
      have hfih : f (i + 2 ^ k') % p = g (i + 2 ^ k') % p := h (i + 2 ^ k') (by omega)
      rw [hfih]
      have h1 : ∀ x y, (x + p - y % p) % p = (x % p + p - y % p) % p := by
        intro x y
        by_cases hp0 : p = 0
        · subst hp0; simp only [Nat.mod_zero]
        · have hy : y % p < p := Nat.mod_lt y (Nat.pos_of_ne_zero hp0)
          rw [Nat.add_sub_assoc (by omega : y % p ≤ p) x]
          rw [Nat.add_sub_assoc (by omega : y % p ≤ p) (x % p)]
          rw [Nat.add_mod x (p - y % p), Nat.add_mod (x % p) (p - y % p), Nat.mod_mod]
      rw [h1 (f i) (g (i + 2 ^ k')), h1 (g i) (g (i + 2 ^ k')), hfi]

theorem ditSpec_congr {p k ω : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < 2 ^ k → f i % p = g i % p) :
    ∀ idx, idx < 2 ^ k → ditSpec p k ω f idx = ditSpec p k ω g idx := by
  induction k generalizing ω f g with
  | zero =>
    intro idx hidx
    unfold ditSpec
    exact h idx hidx
  | succ k' ih =>
    intro idx hidx
    have hpow : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by rw [Nat.pow_succ]; omega
    unfold ditSpec
    dsimp only
    have hl : ∀ j, j < 2 ^ k' →
        ditSpec p k' (ω * ω % p) f j = ditSpec p k' (ω * ω % p) g j :=
      ih (fun i hi => h i (by omega))
    have hr : ∀ j, j < 2 ^ k' →
        ditSpec p k' (ω * ω % p) (fun i => f (i + 2 ^ k')) j =
        ditSpec p k' (ω * ω % p) (fun i => g (i + 2 ^ k')) j :=
      ih (fun i hi => h (i + 2 ^ k') (by omega))
    by_cases hlt : idx < 2 ^ k'
    · rw [ite_eq_left hlt, ite_eq_left hlt, hl idx hlt, hr idx hlt]
    · rw [ite_eq_right hlt, ite_eq_right hlt, hl (idx - 2 ^ k') (by omega), hr (idx - 2 ^ k') (by omega)]

theorem difSpec_lt {p k ω : Nat} (hp : 0 < p) (f : Nat → Nat) (idx : Nat) :
    difSpec p k ω f idx < p := by
  induction k generalizing ω f idx with
  | zero => unfold difSpec; exact Nat.mod_lt _ hp
  | succ k' ih =>
    unfold difSpec; dsimp only
    split <;> exact ih _ _

theorem ditSpec_lt {p k ω : Nat} (hp : 0 < p) (f : Nat → Nat) (idx : Nat) :
    ditSpec p k ω f idx < p := by
  induction k generalizing ω f idx with
  | zero => unfold ditSpec; exact Nat.mod_lt _ hp
  | succ k' _ =>
    unfold ditSpec; dsimp only
    split <;> exact Nat.mod_lt _ hp

theorem difSpec_omega_congr {p k ω₁ ω₂ : Nat} (hω : ω₁ % p = ω₂ % p) (f : Nat → Nat) :
    ∀ idx, idx < 2 ^ k → difSpec p k ω₁ f idx = difSpec p k ω₂ f idx := by
  induction k generalizing ω₁ ω₂ f with
  | zero => intro idx _; rfl
  | succ k' ih =>
    intro idx hidx
    have hpow : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by rw [Nat.pow_succ]; omega
    have hω2 : (ω₁ * ω₁ % p) % p = (ω₂ * ω₂ % p) % p := by
      rw [Nat.mod_mod, Nat.mod_mod, Nat.mul_mod, hω, ← Nat.mul_mod]
    unfold difSpec; dsimp only
    by_cases hlt : idx < 2 ^ k'
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      exact ih hω2 _ idx hlt
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      rw [ih hω2 _ (idx - 2 ^ k') (by omega)]
      apply difSpec_congr
      intro i _
      have hp : ω₁ ^ i % p = ω₂ ^ i % p := by rw [Nat.pow_mod, hω, ← Nat.pow_mod]
      rw [hp]
      exact by omega

theorem ditSpec_omega_congr {p k ω₁ ω₂ : Nat} (hω : ω₁ % p = ω₂ % p) (f : Nat → Nat) :
    ∀ idx, idx < 2 ^ k → ditSpec p k ω₁ f idx = ditSpec p k ω₂ f idx := by
  induction k generalizing ω₁ ω₂ f with
  | zero => intro idx _; rfl
  | succ k' ih =>
    intro idx hidx
    have hpow : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by rw [Nat.pow_succ]; omega
    have hω2 : (ω₁ * ω₁ % p) % p = (ω₂ * ω₂ % p) % p := by
      rw [Nat.mod_mod, Nat.mod_mod, Nat.mul_mod, hω, ← Nat.mul_mod]
    unfold ditSpec; dsimp only
    by_cases hlt : idx < 2 ^ k'
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      have hp : ω₁ ^ idx % p = ω₂ ^ idx % p := by rw [Nat.pow_mod, hω, ← Nat.pow_mod]
      rw [ih hω2 _ idx hlt, ih hω2 _ idx hlt, hp]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      have hp : ω₁ ^ (idx - 2 ^ k') % p = ω₂ ^ (idx - 2 ^ k') % p := by
        rw [Nat.pow_mod, hω, ← Nat.pow_mod]
      rw [ih hω2 _ (idx - 2 ^ k') (by omega), ih hω2 _ (idx - 2 ^ k') (by omega), hp]

/-- Forward DIF NTT equals polynomial evaluation at `ω ^ bitRev k idx` modulo `p`. -/
theorem difSpec_eq_evalMod (p k ω : Nat) (f : Nat → Nat)
    (hp : 2 ≤ p)
    (hhalf : 0 < k → ω ^ (2 ^ (k - 1)) % p = p - 1) :
    ∀ idx, idx < 2 ^ k → difSpec p k ω f idx = evalMod p f (2 ^ k) (ω ^ bitRev k idx) := by
  induction k generalizing ω f with
  | zero =>
    intro idx hidx
    unfold difSpec evalMod
    simp only [Nat.pow_zero, sumRange, Nat.zero_add, Nat.mul_one]
    have : idx = 0 := by omega
    subst this; rfl
  | succ k' ih =>
    intro idx hidx
    let h := 2 ^ k'
    have hpow : 2 ^ (k' + 1) = h + h := by dsimp only [h]; rw [Nat.pow_succ]; omega
    have hωh : ω ^ h % p = p - 1 := hhalf (Nat.succ_pos k')
    have hω2h : (ω ^ h) ^ 2 % p = 1 := by
      rw [Nat.pow_mod, hωh, Nat.pow_two]
      have : (p - 1) * (p - 1) = 1 + (p - 2) * p := by
        have hm : (p - 1) * (p - 1) = (p - 1) * p - (p - 1) := by
          rw [Nat.mul_sub, Nat.mul_one]
        have hm2 : (p - 2) * p = (p - 1) * p - p := by
          rw [show p - 2 = p - 1 - 1 by omega, Nat.sub_mul, Nat.one_mul]
        have hge : p ≤ (p - 1) * p := Nat.le_mul_of_pos_left p (by omega)
        omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hhalf' : 0 < k' → ((ω * ω) % p) ^ (2 ^ (k' - 1)) % p = p - 1 := by
      intro hk'
      rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
      have he : 2 * 2 ^ (k' - 1) = h := by
        dsimp only [h]
        have hk : 2 ^ k' = 2 ^ (k' - 1) * 2 := by
          have : k' = (k' - 1) + 1 := by omega
          exact (congrArg (2 ^ ·) this).trans (Nat.pow_succ 2 (k' - 1))
        rw [hk, Nat.mul_comm]
      rw [he]
      exact hωh
    unfold difSpec
    dsimp only
    by_cases hlt : idx < h
    · rw [ite_eq_left hlt]
      rw [ih ((ω * ω) % p) (fun i => (f i + f (i + h)) % p) hhalf' idx hlt]
      have hbr : bitRev (k' + 1) idx = 2 * bitRev k' idx := by
        change (if idx < 2 ^ k' then 2 * bitRev k' idx else 2 * bitRev k' (idx - 2 ^ k') + 1) =
          2 * bitRev k' idx
        exact ite_eq_left hlt
      rw [hbr]
      unfold evalMod
      rw [hpow, sumRange_split, ← sumRange_add]
      have hsr : ∀ (g1 g2 : Nat → Nat), (∀ i, i < h → g1 i % p = g2 i % p) →
          sumRange g1 h % p = sumRange g2 h % p := by
        intro g1 g2 hg
        rw [← sumRange_mod p g1 h]
        refine Eq.trans ?_ (sumRange_mod p g2 h)
        congr 1; exact sumRange_congr hg
      apply hsr
      intro i _
      dsimp only
      have hxpow : (ω ^ (2 * bitRev k' idx)) ^ h % p = 1 := by
        calc (ω ^ (2 * bitRev k' idx)) ^ h % p
            = ω ^ (2 * bitRev k' idx * h) % p := by rw [← Nat.pow_mul]
          _ = ω ^ (h * 2 * bitRev k' idx) % p := by
                congr 2; rw [Nat.mul_right_comm, Nat.mul_comm 2 h]
          _ = ((ω ^ h) ^ 2) ^ bitRev k' idx % p := by rw [Nat.pow_mul, Nat.pow_mul]
          _ = ((ω ^ h) ^ 2 % p) ^ bitRev k' idx % p := Nat.pow_mod ..
          _ = 1 ^ bitRev k' idx % p := by rw [hω2h]
          _ = 1 := by rw [Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
      have h2m : ((ω * ω) % p) ^ bitRev k' idx % p = ω ^ (2 * bitRev k' idx) % p := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
      have hpow_i : (((ω * ω) % p) ^ bitRev k' idx) ^ i % p = (ω ^ (2 * bitRev k' idx)) ^ i % p := by
        rw [Nat.pow_mod, h2m, ← Nat.pow_mod]
      have hstep_pos :
          (((f i + f (i + h)) % p) * (ω ^ (2 * bitRev k' idx)) ^ i) % p =
          (f i * (ω ^ (2 * bitRev k' idx)) ^ i +
           f (h + i) * (ω ^ (2 * bitRev k' idx)) ^ (h + i)) % p := by
        rw [Nat.mul_mod ((f i + f (i + h)) % p), Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul,
            Nat.add_mod (f i * _), Nat.add_mod (f i * _)]
        congr 2
        rw [Nat.add_comm h i]
        calc (f (i + h) * (ω ^ (2 * bitRev k' idx)) ^ i) % p
            = (f (i + h) * (ω ^ (2 * bitRev k' idx)) ^ i * 1) % p := by rw [Nat.mul_one]
          _ = (f (i + h) * (ω ^ (2 * bitRev k' idx)) ^ i * ((ω ^ (2 * bitRev k' idx)) ^ h % p)) % p := by
                rw [hxpow]
          _ = (f (i + h) * ((ω ^ (2 * bitRev k' idx)) ^ i * (ω ^ (2 * bitRev k' idx)) ^ h)) % p := by
                rw [Nat.mul_mod (f (i + h) * _), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
          _ = (f (i + h) * (ω ^ (2 * bitRev k' idx)) ^ (i + h)) % p := by rw [← Nat.pow_add]
      calc (((f i + f (i + h)) % p) * (((ω * ω) % p) ^ bitRev k' idx) ^ i) % p
          = (((f i + f (i + h)) % p) * (ω ^ (2 * bitRev k' idx)) ^ i) % p := by
              rw [Nat.mul_mod ((f i + f (i + h)) % p), hpow_i, ← Nat.mul_mod]
        _ = (f i * (ω ^ (2 * bitRev k' idx)) ^ i +
             f (h + i) * (ω ^ (2 * bitRev k' idx)) ^ (h + i)) % p := hstep_pos
    · rw [ite_eq_right hlt]
      let j := idx - h
      have hj : j < h := by omega
      rw [ih ((ω * ω) % p) (fun i => ((f i + p - f (i + h) % p) * (ω ^ i % p)) % p) hhalf' j hj]
      have hbr : bitRev (k' + 1) idx = 2 * bitRev k' j + 1 := by
        change (if idx < 2 ^ k' then 2 * bitRev k' idx else 2 * bitRev k' (idx - 2 ^ k') + 1) =
          2 * bitRev k' j + 1
        exact ite_eq_right hlt
      rw [hbr]
      unfold evalMod
      rw [hpow, sumRange_split, ← sumRange_add]
      have hsr : ∀ (g1 g2 : Nat → Nat), (∀ i, i < h → g1 i % p = g2 i % p) →
          sumRange g1 h % p = sumRange g2 h % p := by
        intro g1 g2 hg
        rw [← sumRange_mod p g1 h]
        refine Eq.trans ?_ (sumRange_mod p g2 h)
        congr 1; exact sumRange_congr hg
      apply hsr
      intro i _
      dsimp only
      let m := bitRev k' j
      have hxh : (ω ^ (2 * m + 1)) ^ h % p = p - 1 := by
        rw [Nat.pow_add, Nat.pow_one, Nat.mul_pow, Nat.mul_mod]
        have h1 : (ω ^ (2 * m)) ^ h % p = 1 := by
          calc (ω ^ (2 * m)) ^ h % p
              = ω ^ (2 * m * h) % p := by rw [← Nat.pow_mul]
            _ = ω ^ (h * 2 * m) % p := by
                  congr 2; rw [Nat.mul_right_comm, Nat.mul_comm 2 h]
            _ = ((ω ^ h) ^ 2) ^ m % p := by rw [Nat.pow_mul, Nat.pow_mul]
            _ = ((ω ^ h) ^ 2 % p) ^ m % p := Nat.pow_mod ..
            _ = 1 ^ m % p := by rw [hω2h]
            _ = 1 := by rw [Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
        rw [h1, hωh, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
      have h2m : (((ω * ω) % p) ^ m) ^ i % p = (ω ^ (2 * m)) ^ i % p := by
        rw [Nat.pow_mod, Nat.pow_mod ((ω * ω) % p), Nat.mod_mod, ← Nat.pow_mod,
          ← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_mod, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc]
      have hxi : ω ^ i * (ω ^ (2 * m)) ^ i = (ω ^ (2 * m + 1)) ^ i := by
        rw [← Nat.mul_pow, Nat.mul_comm ω (ω ^ (2 * m)), ← Nat.pow_succ]
      have hsub_mul : ∀ A B C : Nat, ((A + p - B % p) * C) % p = (A * C + B * ((p - 1) * C)) % p := by
        intro A B C
        have hB : B % p < p := Nat.mod_lt B (by omega)
        have h1 : (A + p - B % p) * C = A * C + (p - B % p) * C := by
          rw [Nat.add_sub_assoc (by omega : B % p ≤ p) A, Nat.add_mul]
        rw [h1, Nat.add_mod, Nat.add_mod (A * C)]
        congr 2
        rw [Nat.mul_mod (p - B % p) C, Nat.mul_mod B ((p - 1) * C)]
        by_cases hbz : B % p = 0
        · rw [hbz, Nat.sub_zero, Nat.mod_self, Nat.zero_mul, Nat.zero_mod,
            Nat.zero_mul, Nat.zero_mod]
        · have hbm : (p - B % p) % p = (B % p * (p - 1)) % p := by
            have hm : B % p * (p - 1) = B % p * p - B % p := by
              rw [Nat.mul_sub, Nat.mul_one]
            have hm2 : (B % p - 1) * p = B % p * p - p := by
              rw [Nat.sub_mul, Nat.one_mul]
            have hge : p ≤ B % p * p := Nat.le_mul_of_pos_left p (by omega)
            have : B % p * (p - 1) = (p - B % p) + (B % p - 1) * p := by omega
            rw [this, Nat.add_mul_mod_self_right]
          rw [hbm]
          calc ((B % p * (p - 1)) % p * (C % p)) % p
              = ((B % p * (p - 1)) * C) % p := (Nat.mul_mod ..).symm
            _ = (B % p * ((p - 1) * C)) % p := by rw [Nat.mul_assoc]
            _ = (B % p * (((p - 1) * C) % p)) % p := by
                  rw [Nat.mul_mod (B % p), Nat.mod_mod, ← Nat.mul_mod]
      have hcomm : h + i = i + h := Nat.add_comm h i
      rw [hcomm]
      have hstep_eq :
          (((f i + p - f (i + h) % p) * (ω ^ i % p)) % p * (((ω * ω) % p) ^ m) ^ i) % p =
          (f i * (ω ^ (2 * m + 1)) ^ i + f (i + h) * (ω ^ (2 * m + 1)) ^ (i + h)) % p := by
        calc (((f i + p - f (i + h) % p) * (ω ^ i % p)) % p * (((ω * ω) % p) ^ m) ^ i) % p
            = ((f i + p - f (i + h) % p) * ((ω ^ i % p) * (((ω * ω) % p) ^ m) ^ i)) % p := by
                rw [Nat.mul_mod _ ((((ω * ω) % p) ^ m) ^ i), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
          _ = ((f i + p - f (i + h) % p) * (ω ^ (2 * m + 1)) ^ i) % p := by
                have hprod : ((ω ^ i % p) * (((ω * ω) % p) ^ m) ^ i) % p =
                    (ω ^ (2 * m + 1)) ^ i % p := by
                  rw [Nat.mul_mod (ω ^ i % p), Nat.mod_mod, h2m, ← Nat.mul_mod, hxi]
                rw [Nat.mul_mod (f i + p - f (i + h) % p), hprod, ← Nat.mul_mod]
          _ = (f i * (ω ^ (2 * m + 1)) ^ i + f (i + h) * ((p - 1) * (ω ^ (2 * m + 1)) ^ i)) % p :=
                hsub_mul (f i) (f (i + h)) ((ω ^ (2 * m + 1)) ^ i)
          _ = (f i * (ω ^ (2 * m + 1)) ^ i + f (i + h) * (ω ^ (2 * m + 1)) ^ (i + h)) % p := by
                rw [Nat.add_mod (f i * _), Nat.add_mod (f i * _)]
                congr 2
                have htail : (f (i + h) * (ω ^ (2 * m + 1)) ^ (i + h)) % p =
                    (f (i + h) * ((p - 1) * (ω ^ (2 * m + 1)) ^ i)) % p := by
                  calc (f (i + h) * (ω ^ (2 * m + 1)) ^ (i + h)) % p
                      = (f (i + h) * (((ω ^ (2 * m + 1)) ^ h) * (ω ^ (2 * m + 1)) ^ i)) % p := by
                          rw [Nat.pow_add, Nat.mul_comm ((ω ^ (2 * m + 1)) ^ i)]
                    _ = (f (i + h) * ((((ω ^ (2 * m + 1)) ^ h) % p) * (ω ^ (2 * m + 1)) ^ i)) % p := by
                          have hinner : ((ω ^ (2 * m + 1)) ^ h * (ω ^ (2 * m + 1)) ^ i) % p =
                              (((ω ^ (2 * m + 1)) ^ h % p) * (ω ^ (2 * m + 1)) ^ i) % p := by
                            rw [Nat.mul_mod ((ω ^ (2 * m + 1)) ^ h % p), Nat.mod_mod, ← Nat.mul_mod]
                          rw [Nat.mul_mod (f (i + h)), hinner, ← Nat.mul_mod]
                    _ = (f (i + h) * ((p - 1) * (ω ^ (2 * m + 1)) ^ i)) % p := by rw [hxh]
                exact htail.symm
      exact hstep_eq

/-- Exact algebraic inverse: `ditSpec` inverts `difSpec` up to a factor of `2 ^ k` mod `p`. -/
theorem ditSpec_difSpec_cancel (p k ω ωInv : Nat) (f g : Nat → Nat)
    (hp : 2 ≤ p) (hinv : (ω * ωInv) % p = 1)
    (hg : ∀ idx, idx < 2 ^ k → g idx % p = difSpec p k ω f idx % p) :
    ∀ idx, idx < 2 ^ k → ditSpec p k ωInv g idx = (2 ^ k * f idx) % p := by
  induction k generalizing ω ωInv f g with
  | zero =>
    intro idx hidx
    unfold ditSpec
    rw [hg idx hidx]
    unfold difSpec
    rw [Nat.mod_mod, Nat.pow_zero, Nat.one_mul]
  | succ k' ih =>
    intro idx hidx
    let h := 2 ^ k'
    have hpow : 2 ^ (k' + 1) = h + h := by dsimp only [h]; rw [Nat.pow_succ]; omega
    have hinv2 : ((ω * ω % p) * (ωInv * ωInv % p)) % p = 1 := by
      rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hre : (ω * ω) * (ωInv * ωInv) = (ω * ωInv) * (ω * ωInv) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rw [hre, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
    let fe := fun i => (f i + f (i + h)) % p
    let fo := fun i => ((f i + p - f (i + h) % p) * (ω ^ i % p)) % p
    have hl : ∀ j, j < h →
        ditSpec p k' (ωInv * ωInv % p) g j = (h * fe j) % p :=
      ih (ω * ω % p) (ωInv * ωInv % p) fe g hinv2 (fun j hj => by
        have := hg j (by omega)
        unfold difSpec at this
        dsimp only at this
        rw [ite_eq_left hj] at this
        exact this)
    have hr : ∀ j, j < h →
        ditSpec p k' (ωInv * ωInv % p) (fun i => g (i + h)) j = (h * fo j) % p :=
      ih (ω * ω % p) (ωInv * ωInv % p) fo (fun i => g (i + h)) hinv2 (fun j hj => by
        have := hg (j + h) (by omega)
        unfold difSpec at this
        dsimp only at this
        rw [ite_eq_right (by omega : ¬ j + h < h)] at this
        have hsub : j + h - h = j := by omega
        rw [hsub] at this
        exact this)
    have htw : ∀ j, (ωInv ^ j % p) * fo j % p = (f j + p - f (j + h) % p) % p := by
      intro j
      dsimp only [fo]
      rw [Nat.mul_mod (ωInv ^ j % p), Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.mul_left_comm (ωInv ^ j), Nat.mul_mod _ (ωInv ^ j * (ω ^ j % p))]
      have h1 : (ωInv ^ j * (ω ^ j % p)) % p = 1 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_pow, Nat.mul_comm ωInv ω,
          Nat.pow_mod, hinv, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.mul_one, Nat.mod_mod]
    have hadd_sub : ∀ a b : Nat,
        ((a + b) % p + (a + p - b % p) % p) % p = (2 * a) % p := by
      intro a b
      have hb : b % p < p := Nat.mod_lt b (by omega)
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsub_le : b % p ≤ p := by omega
      have hsum : a + b + (a + p - b % p) = 2 * a + (b - b % p) + p := by
        rw [Nat.add_sub_assoc hsub_le a]
        have hdm : b % p ≤ b := Nat.mod_le b p
        omega
      have hdiv : b - b % p = (b / p) * p := by
        have hdm := Nat.div_add_mod b p
        have hcomm : p * (b / p) = (b / p) * p := Nat.mul_comm p (b / p)
        omega
      rw [hsum, hdiv, Nat.add_mod_right, Nat.add_mul_mod_self_right]
    have hsub_sub : ∀ a b : Nat,
        ((a + b) % p + p - ((a + p - b % p) % p) % p) % p = (2 * b) % p := by
      intro a b
      have hb : b % p < p := Nat.mod_lt b (by omega)
      have ha1 : (a + p - b % p) % p < p := Nat.mod_lt _ (by omega)
      rw [Nat.mod_eq_of_lt ha1]
      have hsum : (a + b) % p + (p - (a + p - b % p) % p) =
          (a + b) % p + p - (a + p - b % p) % p :=
        (Nat.add_sub_assoc (by omega : (a + p - b % p) % p ≤ p) ((a + b) % p)).symm
      have hneg : ((a + b) % p + (p - (a + p - b % p) % p)) % p =
          ((a + b) % p + ((b % p + p - a % p) % p)) % p := by
        have ha' : a % p < p := Nat.mod_lt a (by omega)
        let S := (a + p - b % p) % p + (b % p + p - a % p) % p
        have hmod0 : S % p = 0 := by
          dsimp only [S]
          rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
          have hdmA : a % p ≤ a := Nat.mod_le a p
          have heq : a + p - b % p + (b % p + p - a % p) = (a - a % p) + 2 * p := by
            rw [Nat.add_sub_assoc (by omega : b % p ≤ p) a,
                Nat.add_sub_assoc (by omega : a % p ≤ p) (b % p)]
            omega
          have hdiv : a - a % p = (a / p) * p := by
            have hdm := Nat.div_add_mod a p
            have hcomm : p * (a / p) = (a / p) * p := Nat.mul_comm p (a / p)
            omega
          rw [heq, hdiv, Nat.add_mul_mod_self_right, Nat.mul_mod_left]
        have hbm : (b % p + p - a % p) % p < p := Nat.mod_lt _ (by omega)
        have hpeqMod : (p - (a + p - b % p) % p) % p = (b % p + p - a % p) % p := by
          by_cases hz : (a + p - b % p) % p = 0
          · have hbm0 : (b % p + p - a % p) % p = 0 := by
              dsimp only [S] at hmod0
              rw [hz, Nat.zero_add, Nat.mod_eq_of_lt hbm] at hmod0; exact hmod0
            rw [hz, Nat.sub_zero, Nat.mod_self, hbm0]
          · have hlt2 : S < p * 2 := by dsimp only [S]; omega
            have hdm := Nat.div_add_mod S p
            rw [hmod0, Nat.add_zero] at hdm
            have hltq : S / p < 2 := Nat.div_lt_of_lt_mul hlt2
            have hq : S / p = 1 := by
              by_cases h0 : S / p = 0
              · rw [h0, Nat.mul_zero] at hdm; dsimp only [S] at hdm; omega
              · exact Nat.le_antisymm (Nat.le_of_lt_succ hltq) (Nat.pos_of_ne_zero h0)
            rw [hq, Nat.mul_one] at hdm
            have hpeq : p - (a + p - b % p) % p = (b % p + p - a % p) % p := by
              dsimp only [S] at hdm; omega
            rw [hpeq, Nat.mod_eq_of_lt hbm]
        rw [Nat.add_mod ((a + b) % p), hpeqMod, Nat.add_mod ((a + b) % p), Nat.mod_mod]
        rw [Nat.mod_mod (b % p + p - a % p) p]
      have hbmod : (b % p + p - a % p) % p = (b + p - a % p) % p := by
        have ha' : a % p < p := Nat.mod_lt a (by omega)
        rw [Nat.add_sub_assoc (Nat.le_of_lt ha') (b % p),
            Nat.add_sub_assoc (Nat.le_of_lt ha') b,
            Nat.add_mod (b % p), Nat.mod_mod, ← Nat.add_mod]
      rw [← hsum, hneg, Nat.add_comm a b, hbmod, hadd_sub b a]
    have hterm : ∀ j, ((ωInv ^ j % p) * ((h * fo j) % p)) % p =
        (h * ((f j + p - f (j + h) % p) % p)) % p := by
      intro j
      calc ((ωInv ^ j % p) * ((h * fo j) % p)) % p
          = (ωInv ^ j * (h * fo j)) % p := by
              rw [Nat.mul_mod (ωInv ^ j % p), Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = (h * (ωInv ^ j * fo j)) % p := by rw [Nat.mul_left_comm]
        _ = (h * ((ωInv ^ j % p) * fo j % p)) % p := by
              have hm : (ωInv ^ j * fo j) % p = ((ωInv ^ j % p) * fo j % p) % p := by
                rw [Nat.mod_mod, Nat.mul_mod (ωInv ^ j) (fo j),
                    Nat.mul_mod (ωInv ^ j % p) (fo j), Nat.mod_mod, Nat.mod_mod]
              rw [Nat.mul_mod h, hm, ← Nat.mul_mod]
        _ = (h * ((f j + p - f (j + h) % p) % p)) % p := by rw [htw j]
    unfold ditSpec
    dsimp only
    by_cases hlt : idx < h
    · rw [ite_eq_left hlt, hl idx hlt, hr idx hlt]
      rw [Nat.add_mod ((h * fe idx) % p), Nat.mod_mod, hterm idx, ← Nat.add_mod, ← Nat.mul_add,
          Nat.mul_mod h, hadd_sub (f idx) (f (idx + h)), ← Nat.mul_mod, ← Nat.mul_assoc]
      have h2 : h * 2 = 2 ^ (k' + 1) := (Nat.pow_succ 2 k').symm
      rw [h2]
    · let j := idx - h
      have hj : j < h := by omega
      rw [ite_eq_right hlt, hl j hj, hr j hj]
      have hsub_eq :
          ((h * fe j) % p + p - ((ωInv ^ j % p) * ((h * fo j) % p)) % p) % p =
          ((h * ((f j + f (j + h)) % p)) % p + p -
           ((h * ((f j + p - f (j + h) % p) % p)) % p) % p) % p := by
        rw [hterm j, Nat.mod_mod]
      rw [hsub_eq]
      have hfactor :
          ((h * ((f j + f (j + h)) % p)) % p + p -
           ((h * ((f j + p - f (j + h) % p) % p)) % p) % p) % p =
          (h * (((f j + f (j + h)) % p + p - ((f j + p - f (j + h) % p) % p) % p) % p)) % p := by
        let A := (f j + f (j + h)) % p
        let B := (f j + p - f (j + h) % p) % p
        have hA : A < p := Nat.mod_lt _ (by omega)
        have hB : B < p := Nat.mod_lt _ (by omega)
        rw [Nat.mod_eq_of_lt hB]
        have h1 : (h * B) % p < p := Nat.mod_lt _ (by omega)
        rw [Nat.mod_eq_of_lt h1]
        have hlhs : ((h * A) % p + p - (h * B) % p) % p = (h * (A + p - B)) % p := by
          have hsub : A + p - B = A + (p - B) := Nat.add_sub_assoc (by omega : B ≤ p) A
          rw [hsub, Nat.mul_add, Nat.add_mod (h * A) (h * (p - B))]
          have hzero : (h * B + h * (p - B)) % p = 0 := by
            rw [← Nat.mul_add, show B + (p - B) = p by omega, Nat.mul_mod_left]
          have hsum : (h * A) % p + p - (h * B) % p = (h * A) % p + (p - (h * B) % p) :=
            Nat.add_sub_assoc (by omega : (h * B) % p ≤ p) ((h * A) % p)
          rw [hsum, Nat.add_mod ((h * A) % p)]
          by_cases hbz : (h * B) % p = 0
          · have h2 : (h * (p - B)) % p = 0 := by
              rw [Nat.add_mod, hbz, Nat.zero_add, Nat.mod_mod] at hzero; exact hzero
            rw [hbz, h2, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.add_zero, Nat.mod_mod]
          · have h2 : (h * (p - B)) % p = p - (h * B) % p := by
              rw [Nat.add_mod] at hzero
              let T := (h * B) % p + (h * (p - B)) % p
              have hlt1 : (h * B) % p < p := Nat.mod_lt _ (by omega)
              have hlt2 : (h * (p - B)) % p < p := Nat.mod_lt _ (by omega)
              have hTlt : T < p * 2 := by dsimp only [T]; omega
              have hdm := Nat.div_add_mod T p
              change T % p = 0 at hzero
              rw [hzero, Nat.add_zero] at hdm
              have hltq : T / p < 2 := Nat.div_lt_of_lt_mul hTlt
              have hq : T / p = 1 := by
                by_cases h0 : T / p = 0
                · rw [h0, Nat.mul_zero] at hdm; dsimp only [T] at hdm; omega
                · exact Nat.le_antisymm (Nat.le_of_lt_succ hltq) (Nat.pos_of_ne_zero h0)
              rw [hq, Nat.mul_one] at hdm
              dsimp only [T] at hdm; omega
            rw [h2, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : p - (h * B) % p < p)]
        rw [hlhs, Nat.mul_mod h (A + p - B), Nat.mul_mod h ((A + p - B) % p), Nat.mod_mod]
      rw [hfactor, hsub_sub (f j) (f (j + h)), Nat.mul_mod h, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
      have h2 : h * 2 = 2 ^ (k' + 1) := (Nat.pow_succ 2 k').symm
      have hjh : j + h = idx := by omega
      rw [h2, hjh]

/-! ## Radix-4 Two-Stage Identities (`difSpec_step2`, `ditSpec_step2`) -/

theorem mod_sub_mod_distrib (p a b c : Nat) (hp : 0 < p) :
    ((a * c % p + p - (b * c % p) % p) % p) = (((a + p - b % p) * c) % p) := by
  have hb : b % p < p := Nat.mod_lt b hp
  have hbc : b * c % p < p := Nat.mod_lt (b * c) hp
  rw [Nat.mod_eq_of_lt hbc]
  have h1 : (a + p - b % p) * c = a * c + (p - b % p) * c := by
    rw [Nat.add_sub_assoc (Nat.le_of_lt hb) a, Nat.add_mul]
  rw [h1, Nat.add_mod (a * c), Nat.add_sub_assoc (Nat.le_of_lt hbc), Nat.add_mod (a * c % p),
    Nat.mod_mod]
  congr 1; congr 1
  have hzero : (b * c + (p - b % p) * c) % p = 0 := by
    have hbdm := Nat.div_add_mod b p
    have hsum : b + (p - b % p) = (b / p + 1) * p := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (b / p) p]; omega
    rw [← Nat.add_mul, hsum, Nat.mul_right_comm, Nat.mul_mod_left]
  by_cases hbz : b * c % p = 0
  · rw [hbz, Nat.sub_zero, Nat.mod_self]
    rw [Nat.add_mod, hbz, Nat.zero_add, Nat.mod_mod] at hzero
    exact hzero.symm
  · have hlt : (p - b * c % p) < p := by omega
    rw [Nat.mod_eq_of_lt hlt]
    rw [Nat.add_mod] at hzero
    have hlt2 : (p - b % p) * c % p < p := Nat.mod_lt _ hp
    let S := b * c % p + (p - b % p) * c % p
    have hSlt : S < p * 2 := by dsimp only [S]; omega
    have hdm := Nat.div_add_mod S p
    change S % p = 0 at hzero
    rw [hzero, Nat.add_zero] at hdm
    have hltq : S / p < 2 := Nat.div_lt_of_lt_mul hSlt
    have hq : S / p = 1 := by
      by_cases h0 : S / p = 0
      · rw [h0, Nat.mul_zero] at hdm; dsimp only [S] at hdm; omega
      · exact Nat.le_antisymm (Nat.le_of_lt_succ hltq) (Nat.pos_of_ne_zero h0)
    rw [hq, Nat.mul_one] at hdm
    dsimp only [S] at hdm; omega

/-- **Two-stage radix-4 DIF identity**: unfolding `difSpec p (s + 2) ω f` into four quarters of
size `m = 2^s` evaluated by `difSpec p s (ω^4 % p)`. -/
theorem difSpec_step2 (p s ω J : Nat) (f : Nat → Nat) (hp : 0 < p) (hJ : ω ^ (2 ^ s) % p = J % p) :
    let m := 2 ^ s
    let ω4 := ω ^ 4 % p
    let q0 : Nat → Nat := fun i => (f i + f (i + 2 * m) + (f (i + m) + f (i + 3 * m))) % p
    let q1 : Nat → Nat := fun i =>
      (((f i + f (i + 2 * m) + p - (f (i + m) + f (i + 3 * m)) % p) % p) * (ω ^ (2 * i) % p)) % p
    let q2 : Nat → Nat := fun i =>
      (((f i + p - f (i + 2 * m) % p) +
        ((f (i + m) + p - f (i + 3 * m) % p) * J) % p) * (ω ^ i % p)) % p
    let q3 : Nat → Nat := fun i =>
      ((((f i + p - f (i + 2 * m) % p) % p + p -
        (((f (i + m) + p - f (i + 3 * m) % p) * J) % p) % p) % p) * (ω ^ (3 * i) % p)) % p
    ∀ idx, idx < 4 * m →
      difSpec p (s + 2) ω f idx =
        if idx < m then difSpec p s ω4 q0 idx
        else if idx < 2 * m then difSpec p s ω4 q1 (idx - m)
        else if idx < 3 * m then difSpec p s ω4 q2 (idx - 2 * m)
        else difSpec p s ω4 q3 (idx - 3 * m) := by
  intro m ω4 q0 q1 q2 q3 idx hidx
  have hm2 : 2 ^ (s + 1) = 2 * m := by dsimp only [m]; rw [Nat.pow_succ]; omega
  have hω4 : ((ω * ω % p) * (ω * ω % p) % p) % p = ω4 % p := by
    dsimp only [ω4]
    rw [Nat.mod_mod, Nat.mod_mod, Nat.mul_mod (ω * ω % p), Nat.mod_mod, ← Nat.mul_mod]
    have h4 : ω * ω * (ω * ω) = ω ^ 4 := by
      rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add, Nat.pow_two]
    rw [h4]
  have hω2i : ∀ i, (ω * ω % p) ^ i % p = ω ^ (2 * i) % p := by
    intro i
    rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
  have hωim : ∀ i, ω ^ (i + m) % p = (J * (ω ^ i % p)) % p := by
    intro i
    rw [Nat.pow_add, Nat.mul_mod, hJ, Nat.mul_comm (ω ^ i % p), Nat.mul_mod J (ω ^ i % p),
      Nat.mod_mod]
  have hω3i : ∀ i, ((ω ^ i % p) * ((ω * ω % p) ^ i % p)) % p = ω ^ (3 * i) % p := by
    intro i
    rw [hω2i, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add]
    have : i + 2 * i = 3 * i := by omega
    rw [this]
  conv => lhs; unfold difSpec; dsimp only
  rw [hm2]
  by_cases hlt2 : idx < 2 * m
  · rw [ite_eq_left hlt2]
    conv => lhs; unfold difSpec; dsimp only
    change (if idx < m then _ else _) = _
    by_cases hlt1 : idx < m
    · rw [ite_eq_left hlt1, ite_eq_left hlt1]
      rw [difSpec_omega_congr hω4 _ idx hlt1]
      apply difSpec_congr _ idx hlt1
      intro i _
      dsimp only [q0]
      have h3m : i + m + 2 * m = i + 3 * m := by omega
      rw [h3m, Nat.mod_mod, Nat.mod_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    · rw [ite_eq_right hlt1, ite_eq_right hlt1, ite_eq_left hlt2]
      rw [difSpec_omega_congr hω4 _ (idx - m) (by omega)]
      apply difSpec_congr _ (idx - m) (by omega)
      intro i _
      dsimp only [q1]
      have h3m : i + m + 2 * m = i + 3 * m := by omega
      have hsubL : ∀ A B : Nat, (A % p + p - B % p) % p = (A + p - B % p) % p := by
        intro A B
        have hB : B % p < p := Nat.mod_lt B hp
        rw [Nat.add_sub_assoc (Nat.le_of_lt hB) (A % p),
          Nat.add_sub_assoc (Nat.le_of_lt hB) A, Nat.add_mod (A % p), Nat.mod_mod, ← Nat.add_mod]
      change (((f i + f (i + 2 * m)) % p + p - ((f (i + m) + f (i + m + 2 * m)) % p) % p) *
              ((ω * ω % p) ^ i % p)) % p % p =
        (((f i + f (i + 2 * m) + p - (f (i + m) + f (i + 3 * m)) % p) % p) * (ω ^ (2 * i) % p)) % p % p
      rw [h3m, hω2i i, Nat.mod_mod, Nat.mod_mod, Nat.mod_mod]
      rw [Nat.mul_mod _ (ω ^ (2 * i) % p), hsubL (f i + f (i + 2 * m)) (f (i + m) + f (i + 3 * m)),
        ← Nat.mul_mod]
      rw [Nat.mul_mod _ (ω ^ (2 * i) % p), Nat.mod_mod, ← Nat.mul_mod]
  · rw [ite_eq_right hlt2]
    conv => lhs; unfold difSpec; dsimp only
    change (if idx - 2 * m < m then _ else _) = _
    have hlt1 : ¬ idx < m := by omega
    rw [ite_eq_right hlt1, ite_eq_right hlt2]
    by_cases hlt3 : idx < 3 * m
    · have hsub1 : idx - 2 * m < m := by omega
      rw [ite_eq_left hsub1, ite_eq_left hlt3]
      rw [difSpec_omega_congr hω4 _ (idx - 2 * m) hsub1]
      apply difSpec_congr _ (idx - 2 * m) hsub1
      intro i _
      dsimp only [q2]
      have h3m : i + m + 2 * m = i + 3 * m := by omega
      rw [h3m, hωim i, Nat.mod_mod, Nat.mod_mod]
      let D0 := f i + p - f (i + 2 * m) % p
      let D1 := f (i + m) + p - f (i + 3 * m) % p
      change ((D0 * (ω ^ i % p)) % p + (D1 * ((J * (ω ^ i % p)) % p)) % p) % p =
        ((D0 + (D1 * J) % p) * (ω ^ i % p)) % p
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mul,
        Nat.add_mod (D0 * _), Nat.add_mod (D0 * _)]
      congr 2
      rw [Nat.mul_mod D1 (J * (ω ^ i % p) % p), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (D1 * J % p), Nat.mod_mod, ← Nat.mul_mod]
    · have hsub1 : ¬ idx - 2 * m < m := by omega
      have hsub3 : idx - 2 * m - m = idx - 3 * m := by omega
      rw [ite_eq_right hsub1, ite_eq_right hlt3, hsub3]
      rw [difSpec_omega_congr hω4 _ (idx - 3 * m) (by omega)]
      apply difSpec_congr _ (idx - 3 * m) (by omega)
      intro i _
      dsimp only [q3]
      have h3m : i + m + 2 * m = i + 3 * m := by omega
      let D0 := f i + p - f (i + 2 * m) % p
      let D1 := f (i + m) + p - f (i + 3 * m) % p
      have hD1w : (D1 * (ω ^ (i + m) % p)) % p = ((D1 * J % p) * (ω ^ i % p)) % p := by
        rw [hωim i, Nat.mul_mod D1, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_mod (D1 * J % p), Nat.mod_mod, ← Nat.mul_mod]
      change (((f i + p - f (i + 2 * m) % p) * (ω ^ i % p) % p + p -
              ((f (i + m) + p - f (i + m + 2 * m) % p) * (ω ^ (i + m) % p) % p) % p) *
              ((ω * ω % p) ^ i % p)) % p % p =
        ((((D0 % p + p - ((D1 * J) % p) % p) % p) * (ω ^ (3 * i) % p)) % p) % p
      rw [h3m, Nat.mod_mod]
      conv => rhs; rw [Nat.mod_mod]
      change (((D0 * (ω ^ i % p)) % p + p - ((D1 * (ω ^ (i + m) % p)) % p) % p) *
              ((ω * ω % p) ^ i % p)) % p =
        ((((D0 % p + p - ((D1 * J) % p) % p) % p) * (ω ^ (3 * i) % p)) % p)
      rw [hD1w, Nat.mul_mod _ ((ω * ω % p) ^ i % p), mod_sub_mod_distrib p D0 (D1 * J % p) (ω ^ i % p) hp,
        Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod (D0 + p - _),
        hω3i i, ← Nat.mul_mod]
      rw [Nat.mul_mod _ (ω ^ (3 * i) % p), Nat.mul_mod (D0 + p - _), Nat.mod_mod]
      congr 1; congr 1
      · have hB : D1 * J % p < p := Nat.mod_lt _ hp
        rw [Nat.add_sub_assoc (Nat.le_of_lt hB) D0, Nat.add_sub_assoc (Nat.le_of_lt hB) (D0 % p),
          Nat.add_mod D0, Nat.add_mod (D0 % p) (p - D1 * J % p), Nat.mod_mod]
      · exact (Nat.mod_mod _ _).symm

/-- **Two-stage radix-4 DIT identity**: unfolding `ditSpec p (s + 2) ωInv f` into four quarter
calls `ditSpec p s (ωInv^4 % p)` combined with one radix-4 butterfly. -/
theorem ditSpec_step2 (p s ωInv iJ : Nat) (f : Nat → Nat) (hp : 0 < p)
    (hiJ : ωInv ^ (2 ^ s) % p = iJ % p) :
    let m := 2 ^ s
    let ω4 := ωInv ^ 4 % p
    let c0 := ditSpec p s ω4 f
    let c1 := ditSpec p s ω4 (fun i => f (i + m))
    let c2 := ditSpec p s ω4 (fun i => f (i + 2 * m))
    let c3 := ditSpec p s ω4 (fun i => f (i + 3 * m))
    ∀ idx, idx < 4 * m →
      let i := idx % m
      let t1 := ((ωInv ^ (2 * i) % p) * c1 i) % p
      let t2 := ((ωInv ^ i % p) * c2 i) % p
      let t3 := ((ωInv ^ (3 * i) % p) * c3 i) % p
      let a0 := (c0 i + t1) % p
      let a1 := (c0 i + p - t1 % p) % p
      let b0 := (t2 + t3) % p
      let b1 := (((t2 + p - t3 % p) % p) * iJ) % p
      ditSpec p (s + 2) ωInv f idx =
        if idx < m then (a0 + b0) % p
        else if idx < 2 * m then (a1 + b1) % p
        else if idx < 3 * m then (a0 + p - b0 % p) % p
        else (a1 + p - b1 % p) % p := by
  intro m ω4 c0 c1 c2 c3 idx hidx
  have hmPos : 0 < m := Nat.two_pow_pos s
  have hm2 : 2 ^ (s + 1) = 2 * m := by dsimp only [m]; rw [Nat.pow_succ]; omega
  have hω4 : ((ωInv * ωInv % p) * (ωInv * ωInv % p) % p) % p = ω4 % p := by
    dsimp only [ω4]
    rw [Nat.mod_mod, Nat.mod_mod, Nat.mul_mod (ωInv * ωInv % p), Nat.mod_mod, ← Nat.mul_mod]
    have h4 : ωInv * ωInv * (ωInv * ωInv) = ωInv ^ 4 := by
      rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add, Nat.pow_two]
    rw [h4]
  have hω2i : ∀ i, (ωInv * ωInv % p) ^ i % p = ωInv ^ (2 * i) % p := by
    intro i
    rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
  have hωim : ∀ i, ωInv ^ (i + m) % p = (iJ * (ωInv ^ i % p)) % p := by
    intro i
    rw [Nat.pow_add, Nat.mul_mod, hiJ, Nat.mul_comm (ωInv ^ i % p), Nat.mul_mod iJ (ωInv ^ i % p),
      Nat.mod_mod]
  have hω3i : ∀ i, ((ωInv ^ i % p) * (ωInv ^ (2 * i) % p)) % p = ωInv ^ (3 * i) % p := by
    intro i
    rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add]
    have : i + 2 * i = 3 * i := by omega
    rw [this]
  have hc0 : ∀ i, i < m → ditSpec p s ((ωInv * ωInv % p) * (ωInv * ωInv % p) % p) f i = c0 i :=
    fun i hi => ditSpec_omega_congr hω4 f i hi
  have hc1 : ∀ i, i < m →
      ditSpec p s ((ωInv * ωInv % p) * (ωInv * ωInv % p) % p) (fun j => f (j + m)) i = c1 i :=
    fun i hi => ditSpec_omega_congr hω4 (fun j => f (j + m)) i hi
  have hc2 : ∀ i, i < m →
      ditSpec p s ((ωInv * ωInv % p) * (ωInv * ωInv % p) % p) (fun j => f (j + 2 * m)) i = c2 i :=
    fun i hi => ditSpec_omega_congr hω4 (fun j => f (j + 2 * m)) i hi
  have hc3 : ∀ i, i < m →
      ditSpec p s ((ωInv * ωInv % p) * (ωInv * ωInv % p) % p) (fun j => f (j + m + 2 * m)) i = c3 i := by
    intro i hi
    rw [ditSpec_omega_congr hω4 _ i hi]
    apply ditSpec_congr _ i hi
    intro j _; congr 1; congr 1; omega
  -- Key distributive identities for the right half R(i) and R(i + m)
  have hR0 : ∀ i, i < m →
      ((ωInv ^ i % p) * ((c2 i + (ωInv ^ (2 * i) % p) * c3 i) % p)) % p =
      (((ωInv ^ i % p) * c2 i) % p + ((ωInv ^ (3 * i) % p) * c3 i) % p) % p := by
    intro i _
    calc ((ωInv ^ i % p) * ((c2 i + (ωInv ^ (2 * i) % p) * c3 i) % p)) % p
        = ((ωInv ^ i % p) * (c2 i + (ωInv ^ (2 * i) % p) * c3 i)) % p := by
            rw [Nat.mul_mod (ωInv ^ i % p), Nat.mod_mod (c2 i + _), ← Nat.mul_mod (ωInv ^ i % p)]
      _ = ((ωInv ^ i % p) * c2 i + (ωInv ^ i % p) * ((ωInv ^ (2 * i) % p) * c3 i)) % p := by
            rw [Nat.mul_add]
      _ = (((ωInv ^ i % p) * c2 i) % p +
            ((ωInv ^ i % p) * (ωInv ^ (2 * i) % p) * c3 i) % p) % p := by
            rw [Nat.add_mod, ← Nat.mul_assoc]
      _ = (((ωInv ^ i % p) * c2 i) % p + ((ωInv ^ (3 * i) % p) * c3 i) % p) % p := by
            congr 2
            rw [Nat.mul_mod ((ωInv ^ i % p) * (ωInv ^ (2 * i) % p)), hω3i i,
              Nat.mul_mod (ωInv ^ (3 * i) % p) (c3 i), Nat.mod_mod]
  have hR1 : ∀ i, i < m →
      ((ωInv ^ (i + m) % p) * ((c2 i + p - ((ωInv ^ (2 * i) % p) * c3 i) % p) % p)) % p =
      (((((ωInv ^ i % p) * c2 i) % p + p - (((ωInv ^ (3 * i) % p) * c3 i) % p) % p) % p) * iJ) % p := by
    intro i _
    rw [hωim i]
    have hmul : (((iJ * (ωInv ^ i % p)) % p) * ((c2 i + p - ((ωInv ^ (2 * i) % p) * c3 i) % p) % p)) % p =
        ((((c2 i + p - ((ωInv ^ (2 * i) % p) * c3 i) % p) * (ωInv ^ i % p)) % p) * iJ) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod,
        Nat.mul_mod _ iJ, Nat.mod_mod, ← Nat.mul_mod]
      congr 1; ac_rfl
    rw [hmul]
    have hdist := mod_sub_mod_distrib p (c2 i) ((ωInv ^ (2 * i) % p) * c3 i) (ωInv ^ i % p) hp
    rw [← hdist]
    have ht2c : c2 i * (ωInv ^ i % p) % p = (ωInv ^ i % p) * c2 i % p := by rw [Nat.mul_comm]
    have ht3c : ((ωInv ^ (2 * i) % p) * c3 i) * (ωInv ^ i % p) % p = (ωInv ^ (3 * i) % p) * c3 i % p := by
      have : ((ωInv ^ (2 * i) % p) * c3 i) * (ωInv ^ i % p) =
          ((ωInv ^ i % p) * (ωInv ^ (2 * i) % p)) * c3 i := by ac_rfl
      rw [this, Nat.mul_mod ((ωInv ^ i % p) * _), hω3i i,
        Nat.mul_mod (ωInv ^ (3 * i) % p) (c3 i), Nat.mod_mod]
    rw [ht2c, ht3c]
  dsimp only
  conv => lhs; unfold ditSpec; dsimp only
  rw [hm2]
  by_cases hlt2 : idx < 2 * m
  · rw [ite_eq_left hlt2]
    conv => lhs; unfold ditSpec; dsimp only
    by_cases hlt1 : idx < m
    · have hmod : idx % m = idx := Nat.mod_eq_of_lt hlt1
      rw [ite_eq_left hlt1, ite_eq_left hlt1, ite_eq_left hlt1, hmod]
      rw [hc0 idx hlt1, hc1 idx hlt1, hc2 idx hlt1, hc3 idx hlt1, hω2i idx]
      rw [Nat.add_mod, hR0 idx hlt1, Nat.mod_mod]
      have hl : (c0 idx + (ωInv ^ (2 * idx) % p) * c1 idx) % p =
          (c0 idx + ((ωInv ^ (2 * idx) % p) * c1 idx) % p) % p := by
        rw [Nat.add_mod (c0 idx), Nat.add_mod (c0 idx) (_ % p), Nat.mod_mod]
      rw [hl]
    · have hlt1' : ¬ idx < m := hlt1
      have hsub : idx - m < m := by omega
      have hmod : idx % m = idx - m := by
        have hx : idx = (idx - m) + 1 * m := by omega
        conv => lhs; rw [hx]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub]
      rw [ite_eq_right hlt1', ite_eq_right hlt1', ite_eq_right hlt1', ite_eq_left hlt2, hmod]
      rw [hc0 (idx - m) hsub, hc1 (idx - m) hsub, hc2 (idx - m) hsub, hc3 (idx - m) hsub, hω2i (idx - m)]
      have hidxEq : ωInv ^ idx % p = ωInv ^ ((idx - m) + m) % p := by
        congr 2; omega
      rw [hidxEq, Nat.add_mod, hR1 (idx - m) hsub, Nat.mod_mod, Nat.mod_mod]
      rw [Nat.mod_mod ((ωInv ^ (2 * (idx - m)) % p) * c1 (idx - m)) p]
  · rw [ite_eq_right hlt2]
    conv => lhs; unfold ditSpec; dsimp only
    have hlt1 : ¬ idx < m := by omega
    rw [ite_eq_right hlt1, ite_eq_right hlt2]
    by_cases hlt3 : idx < 3 * m
    · have hsub : idx - 2 * m < m := by omega
      have hmod : idx % m = idx - 2 * m := by
        have hx : idx = (idx - 2 * m) + 2 * m := by omega
        conv => lhs; rw [hx]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub]
      rw [ite_eq_left hsub, ite_eq_left hsub, ite_eq_left hlt3, hmod]
      rw [hc0 (idx - 2 * m) hsub, hc1 (idx - 2 * m) hsub, hc2 (idx - 2 * m) hsub,
        hc3 (idx - 2 * m) hsub, hω2i (idx - 2 * m)]
      rw [hR0 (idx - 2 * m) hsub]
      congr 1; congr 1
      · congr 1
        rw [Nat.add_mod (c0 _), Nat.add_mod (c0 _) ((ωInv ^ (2 * (idx - 2 * m)) % p) * c1 (idx - 2 * m) % p), Nat.mod_mod]
      · exact (Nat.mod_mod _ _).symm
    · have hsub1 : ¬ idx - 2 * m < m := by omega
      have hsub3 : idx - 2 * m - m = idx - 3 * m := by omega
      have hlt4 : idx - 3 * m < m := by omega
      have hmod : idx % m = idx - 3 * m := by
        have hx : idx = (idx - 3 * m) + 3 * m := by omega
        conv => lhs; rw [hx]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt4]
      rw [ite_eq_right hsub1, ite_eq_right hsub1, ite_eq_right hlt3, hsub3, hmod]
      rw [hc0 (idx - 3 * m) hlt4, hc1 (idx - 3 * m) hlt4, hc2 (idx - 3 * m) hlt4,
        hc3 (idx - 3 * m) hlt4, hω2i (idx - 3 * m)]
      have hidxEq : ωInv ^ (idx - 2 * m) % p = ωInv ^ ((idx - 3 * m) + m) % p := by
        congr 2; omega
      rw [hidxEq, hR1 (idx - 3 * m) hlt4]
      congr 1; congr 1
      · congr 1; congr 1; congr 1; exact (Nat.mod_mod _ _).symm
      · exact (Nat.mod_mod _ _).symm

end IxMP.Mpn.NttMul
