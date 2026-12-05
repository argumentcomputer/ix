import IxMP.Nat.Decimal
import IxMP.Nat.Gcd
import IxMP.Nat.Proof.Div
import IxMP.Nat.Proof.MulFast

/-!
# Decimal printing is `Nat.repr` (`IxMP.Nat.Proof.Decimal`)

* `toDecimalChars_eq`: `toDecimalChars x = Nat.toDigits 10 x.toNat`;
* `toDecimal_eq_repr`: `toDecimal x = Nat.repr x.toNat`.

The digits of `q * 10^19 + r` with `q > 0` and `r < 10^19` are those of `q` followed by the 19 digits of
`r` with leading zeros (`toDigits_mul_pow_add`, from Lean's `Nat.toDigits_append_toDigits`); each step
of `decLoop` divides by `10^19` (`IxMP.Mpn.divRem1N_spec`) and prepends one such block.
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

theorem toNat_ten : (10 : UInt64).toNat = 10 := rfl

/-- `wordDigits` prints `Nat.toDigits 10`. -/
theorem wordDigits_eq (w : UInt64) (acc : List Char) :
    wordDigits w acc = Nat.toDigits 10 w.toNat ++ acc := by
  rw [wordDigits]
  by_cases h : w < 10
  · rw [dite_eq_left h]
    have h' : w.toNat < 10 := UInt64.lt_iff_toNat_lt.mp h
    rw [Nat.toDigits_of_lt_base h']
    rfl
  · rw [dite_eq_right h, wordDigits_eq (w / 10)]
    have h' : 10 ≤ w.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.mpr h
      rw [toNat_ten] at this
      omega
    rw [Nat.toDigits_of_base_le (by decide) h', UInt64.toNat_div, UInt64.toNat_mod, toNat_ten,
      List.append_assoc]
    rfl
termination_by w.toNat
decreasing_by
  have h' : ¬ w.toNat < 10 := fun h2 => h (UInt64.lt_iff_toNat_lt.mpr h2)
  rw [UInt64.toNat_div]
  show w.toNat / 10 < w.toNat
  omega

/-- The `k` low decimal digits of `n` with leading zeros, most significant first. -/
def padDigitsNat : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, n => padDigitsNat k (n / 10) ++ [Nat.digitChar (n % 10)]

theorem padDigits_eq : ∀ (k : Nat) (x : UInt64) (acc : List Char),
    padDigits k x acc = padDigitsNat k x.toNat ++ acc
  | 0, _, _ => rfl
  | k + 1, x, acc => by
    rw [padDigits, padDigits_eq k, padDigitsNat, UInt64.toNat_div, UInt64.toNat_mod, toNat_ten,
      List.append_assoc]
    rfl

/-- **The digits of `q * 10^k + n`**, for `q > 0` and `n < 10^k`: those of `q`, then the `k` digits
of `n`. -/
theorem toDigits_mul_pow_add (q : Nat) (hq : 0 < q) : ∀ (k n : Nat), n < 10 ^ k →
    Nat.toDigits 10 (q * 10 ^ k + n) = Nat.toDigits 10 q ++ padDigitsNat k n
  | 0, n, hn => by
    have h0 : n = 0 := by rw [Nat.pow_zero] at hn; omega
    subst h0
    rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero, padDigitsNat, List.append_nil]
  | k + 1, n, hn => by
    have hp : 0 < 10 ^ k := Nat.pow_pos (by decide)
    have hn' : n / 10 < 10 ^ k := by
      rw [Nat.pow_succ] at hn
      omega
    have hpos : 0 < q * 10 ^ k + n / 10 := by
      have := Nat.mul_pos hq hp
      omega
    have e : q * 10 ^ (k + 1) + n = 10 * (q * 10 ^ k + n / 10) + n % 10 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      omega
    rw [e, ← Nat.toDigits_append_toDigits (by decide) hpos (Nat.mod_lt n (by decide)),
      toDigits_mul_pow_add q hq k (n / 10) hn', Nat.toDigits_of_lt_base (Nat.mod_lt n (by decide)),
      padDigitsNat, List.append_assoc]

/-- **`decLoopF` prints the window** when its bound is enough: the decimal digits of `buf[0, len)` before
`acc`, for `len < buf.size` and a value below `(10^19)^fuel`. -/
theorem decLoopF_eq (fuel : Nat) : ∀ (buf : Array UInt64) (len : Nat) (acc : List Char),
    len < buf.size → natOfWindow buf 0 len < (10 ^ 19) ^ fuel →
    decLoopF fuel buf len acc = Nat.toDigits 10 (natOfWindow buf 0 len) ++ acc := by
  induction fuel with
  | zero =>
    intro buf len acc _ hv
    rw [Nat.pow_zero] at hv
    rw [show natOfWindow buf 0 len = 0 by omega, decLoopF,
      dite_eq_left (rfl : (0 : Nat) = 0), wordDigits_eq, UInt64.toNat_zero]
  | succ fuel ih =>
    intro buf len acc hs hv
    obtain ⟨ht1, ht2, ht3⟩ := trimLen_spec buf len
    rw [decLoopF, dite_eq_right (show ¬ (fuel + 1 = 0) by omega)]
    dsimp only
    simp only [Nat.add_sub_cancel]
    by_cases h1 : trimLen buf len ≤ 1
    · rw [dite_eq_left h1, wordDigits_eq, ← ht2]
      rcases (show trimLen buf len = 0 ∨ trimLen buf len = 1 by omega) with h0 | h0
      · rw [dite_eq_right (show ¬ (0 < trimLen buf len) by omega), h0,
          natOfWindow_zero]
        rfl
      · have hb : 0 < buf.size := by omega
        rw [dite_eq_left (show 0 < trimLen buf len by omega), dite_eq_left hb,
          show natOfWindow buf 0 (trimLen buf len) = natOfWindow buf 0 (0 + 1) by rw [h0],
          natOfWindow_succ, natOfWindow_zero, Nat.mul_zero, Nat.add_zero, limbAt_of_lt hb]
    · have hs' : trimLen buf len < buf.size := by omega
      rw [dite_eq_right h1, dite_eq_left hs']
      have htop : limbAt buf (trimLen buf len - 1) ≠ 0 := by
        rcases ht3 with h | h
        · omega
        · exact h
      have hV := base_le_natOfWindow buf (trimLen buf len) (by omega) htop
      obtain ⟨hsz, -, hq, hlt⟩ := Mpn.divRem1N_spec buf (trimLen buf len) chunk
        (by rw [chunk_toNat]; decide) hs'
      have hr : (if h : 0 < (Mpn.divRem1N buf (trimLen buf len) chunk).size then
            (Mpn.divRem1N buf (trimLen buf len) chunk)[(Mpn.divRem1N buf (trimLen buf len) chunk).size - 1]
          else 0) = limbAt (Mpn.divRem1N buf (trimLen buf len) chunk) (buf.size - 1) := by
        rw [dite_eq_left (by omega), limbAt_of_lt (by omega)]
        simp only [hsz]
      have hbound : natOfWindow (Mpn.divRem1N buf (trimLen buf len) chunk) 0 (trimLen buf len) <
          (10 ^ 19) ^ fuel := by
        have hq' := hq
        rw [chunk_toNat] at hq'
        have hv' : natOfWindow buf 0 len < (10 ^ 19) ^ fuel * 10 ^ 19 := by
          rw [← Nat.pow_succ]
          exact hv
        omega
      rw [hr, ih (Mpn.divRem1N buf (trimLen buf len) chunk) (trimLen buf len) _ (by omega) hbound,
        padDigits_eq, ← List.append_assoc]
      rw [chunk_toNat] at hq hlt
      generalize natOfWindow (Mpn.divRem1N buf (trimLen buf len) chunk) 0 (trimLen buf len) = Q
        at hq ⊢
      generalize (limbAt (Mpn.divRem1N buf (trimLen buf len) chunk) (buf.size - 1)).toNat = R
        at hq hlt ⊢
      have hQ : 0 < Q := by
        apply Nat.pos_of_ne_zero
        intro hQ0
        rw [hQ0, Nat.zero_mul, Nat.zero_add] at hq
        omega
      rw [← toDigits_mul_pow_add Q hQ 19 R hlt, ← ht2, ← hq]

/-- **`decLoop` prints the window**: the decimal digits of `buf[0, len)` before `acc`, for
`len < buf.size` (its bound `2 len + 2` is enough: `(2^64)^len ≤ (10^19)^(2 len)`). -/
theorem decLoop_eq (buf : Array UInt64) (len : Nat) (acc : List Char) (hs : len < buf.size) :
    decLoop buf len acc = Nat.toDigits 10 (natOfWindow buf 0 len) ++ acc := by
  unfold decLoop
  apply decLoopF_eq _ _ _ _ hs
  have h1 := natOfWindow_lt buf 0 len
  have h2 : (2 ^ 64) ^ len ≤ (10 ^ 19) ^ (2 * len + 2) :=
    calc (2 ^ 64) ^ len ≤ ((10 ^ 19) ^ 2) ^ len := Nat.pow_le_pow_left (by decide) len
      _ = (10 ^ 19) ^ (2 * len) := by rw [← Nat.pow_mul]
      _ ≤ (10 ^ 19) ^ (2 * len + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The limbs of `x` with a scratch limb pushed hold `x` below the scratch limb. -/
theorem window_push_zero (x : Natural) : natOfWindow (x.limbs.push 0) 0 x.limbs.size = x.toNat := by
  rw [toNat, natOfLimbs_toList]
  apply natOfWindow_congr
  intro j hj
  rw [limbAt_push, ite_eq_right (show ¬ (0 + j = x.limbs.size) by omega)]

/-! ## Divide and conquer -/

theorem padDigitsNat_succ (k n : Nat) :
    padDigitsNat (k + 1) n = padDigitsNat k (n / 10) ++ [Nat.digitChar (n % 10)] := rfl

/-- **Splitting the padded digits**: the `a + b` digits of `n` are the `a` digits of `n / 10^b`, then
the `b` digits of `n % 10^b`. -/
theorem padDigitsNat_add (a : Nat) : ∀ (b n : Nat),
    padDigitsNat (a + b) n = padDigitsNat a (n / 10 ^ b) ++ padDigitsNat b (n % 10 ^ b)
  | 0, n => by
    rw [Nat.add_zero, Nat.pow_zero, Nat.div_one, show padDigitsNat 0 (n % 1) = [] from rfl,
      List.append_nil]
  | b + 1, n => by
    have e1 : n / 10 / 10 ^ b = n / 10 ^ (b + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
    have e2 : n / 10 % 10 ^ b = n % 10 ^ (b + 1) / 10 := by
      rw [Nat.pow_succ', Nat.mod_mul_right_div_self]
    have e3 : n % 10 ^ (b + 1) % 10 = n % 10 := Nat.mod_mod_of_dvd n ⟨10 ^ b, Nat.pow_succ'⟩
    rw [show a + (b + 1) = a + b + 1 from rfl, padDigitsNat_succ (a + b) n,
      padDigitsNat_add a b (n / 10), padDigitsNat_succ b (n % 10 ^ (b + 1)), e1, e2, e3,
      List.append_assoc]

/-- **`padLoop` prints `c` chunks**: the `19 c` digits of `buf[0, len)`, for `len < buf.size`. -/
theorem padLoop_eq (c : Nat) : ∀ (buf : Array UInt64) (len : Nat) (acc : List Char),
    len < buf.size → padLoop buf len c acc = padDigitsNat (19 * c) (natOfWindow buf 0 len) ++ acc := by
  induction c with
  | zero => intro buf len acc _; rw [padLoop, dite_eq_left (rfl : (0 : Nat) = 0)]; rfl
  | succ c ih =>
    intro buf len acc hs
    rw [padLoop, dite_eq_right (show ¬ (c + 1 = 0) by omega), dite_eq_left hs]
    dsimp only
    simp only [Nat.add_sub_cancel]
    obtain ⟨hsz, -, hq, hlt⟩ := Mpn.divRem1N_spec buf len chunk (by rw [chunk_toNat]; decide) hs
    have hr : (if h : 0 < (Mpn.divRem1N buf len chunk).size then
          (Mpn.divRem1N buf len chunk)[(Mpn.divRem1N buf len chunk).size - 1]
        else 0) = limbAt (Mpn.divRem1N buf len chunk) (buf.size - 1) := by
      rw [dite_eq_left (by omega), limbAt_of_lt (by omega)]
      simp only [hsz]
    rw [hr, ih (Mpn.divRem1N buf len chunk) len
      (padDigits 19 (limbAt (Mpn.divRem1N buf len chunk) (buf.size - 1)) acc) (by omega),
      padDigits_eq, ← List.append_assoc]
    rw [chunk_toNat] at hq hlt
    generalize natOfWindow (Mpn.divRem1N buf len chunk) 0 len = Q at hq ⊢
    generalize (limbAt (Mpn.divRem1N buf len chunk) (buf.size - 1)).toNat = R at hq hlt ⊢
    have e1 : (Q * 10 ^ 19 + R) / 10 ^ 19 = Q := by omega
    have e2 : (Q * 10 ^ 19 + R) % 10 ^ 19 = R := by omega
    rw [show 19 * (c + 1) = 19 * c + 19 by omega, padDigitsNat_add, ← hq, e1, e2]

theorem chunkCount_eq (k : Nat) : chunkCount k = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [chunkCount, ih, Nat.pow_succ, Nat.mul_comm]

/-- **`chunkPow k` is `10^(19·2^k)`.** -/
theorem toNat_chunkPow (k : Nat) : (chunkPow k).toNat = 10 ^ (19 * 2 ^ k) := by
  induction k with
  | zero => rw [chunkPow, toNat_push1, chunk_toNat, Nat.pow_zero, Nat.mul_one]
  | succ k ih =>
    rw [chunkPow, toNat_sqrFast, ih, ← Nat.pow_add]
    congr 1
    rw [Nat.pow_succ]
    omega

/-- **`decPad` prints `19·2^k` digits**: those of `x` modulo `10^(19·2^k)`, with leading zeros. -/
theorem decPad_eq (k : Nat) : ∀ (x : Natural) (acc : List Char),
    decPad k x acc = padDigitsNat (19 * 2 ^ k) x.toNat ++ acc := by
  induction k with
  | zero =>
    intro x acc
    show decPad 0 x acc = padDigitsNat (19 * 1) x.toNat ++ acc
    rw [decPad, dite_eq_left (rfl : (0 : Nat) = 0),
      padLoop_eq 1 _ _ _ (by rw [Array.size_push]; omega), window_push_zero]
  | succ k ih =>
    intro x acc
    rw [decPad, dite_eq_right (show ¬ (k + 1 = 0) by omega)]
    by_cases hb : k + 1 ≤ decPadBase
    · rw [ite_eq_left hb, padLoop_eq _ _ _ _ (by rw [Array.size_push]; omega), window_push_zero,
        chunkCount_eq]
    · rw [ite_eq_right hb]
      dsimp only
      simp only [Nat.add_sub_cancel]
      rw [ih, ih, ← List.append_assoc, toNat_divMod_fst, toNat_divMod_snd, toNat_chunkPow]
      congr 1
      rw [show 19 * 2 ^ (k + 1) = 19 * 2 ^ k + 19 * 2 ^ k by rw [Nat.pow_succ]; omega,
        padDigitsNat_add]

/-- **`decTop` prints the digits of `x`** (no leading zeros) before `acc`, at every level `k`. -/
theorem decTop_eq (k : Nat) : ∀ (x : Natural) (acc : List Char),
    decTop k x acc = Nat.toDigits 10 x.toNat ++ acc := by
  induction k with
  | zero =>
    intro x acc
    rw [decTop, dite_eq_left (rfl : (0 : Nat) = 0),
      decLoop_eq _ _ _ (by rw [Array.size_push]; omega), window_push_zero]
  | succ k ih =>
    intro x acc
    rw [decTop, dite_eq_right (show ¬ (k + 1 = 0) by omega)]
    by_cases hb : x.limbs.size ≤ decTopBase
    · rw [ite_eq_left hb, decLoop_eq _ _ _ (by rw [Array.size_push]; omega), window_push_zero]
    · rw [ite_eq_right hb]
      dsimp only
      simp only [Nat.add_sub_cancel]
      have hq := toNat_divMod_fst x (chunkPow k)
      have hr := toNat_divMod_snd x (chunkPow k)
      rw [toNat_chunkPow] at hq hr
      have hdm := Nat.div_add_mod' x.toNat (10 ^ (19 * 2 ^ k))
      have hlt : x.toNat % 10 ^ (19 * 2 ^ k) < 10 ^ (19 * 2 ^ k) :=
        Nat.mod_lt _ (Nat.pow_pos (by decide))
      by_cases h0 : (divMod x (chunkPow k)).1.limbs.size = 0
      · rw [ite_eq_left h0, ih, hr]
        have hz : (divMod x (chunkPow k)).1.toNat = 0 := by
          unfold toNat
          rw [natOfLimbs_toList, h0, natOfWindow_zero]
        rw [hq] at hz
        rw [hz, Nat.zero_mul, Nat.zero_add] at hdm
        rw [hdm]
      · rw [ite_eq_right h0, ih, decPad_eq, hq, hr, ← List.append_assoc]
        have hpos : 0 < x.toNat / 10 ^ (19 * 2 ^ k) := by
          rw [← hq]
          exact toNat_pos_of_size _ h0
        rw [← toDigits_mul_pow_add _ hpos _ _ hlt, hdm]

/-- **The decimal digits of `x`** are `Nat.toDigits 10 x.toNat`. -/
theorem toDecimalChars_eq (x : Natural) : toDecimalChars x = Nat.toDigits 10 x.toNat := by
  unfold toDecimalChars
  rw [decTop_eq, List.append_nil]

/-- **Decimal printing is `Nat.repr`.** -/
theorem toDecimal_eq_repr (x : Natural) : toDecimal x = Nat.repr x.toNat := by
  unfold toDecimal
  rw [toDecimalChars_eq]
  rfl

end IxMP.Natural
