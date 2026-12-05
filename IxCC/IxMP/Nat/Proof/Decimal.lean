import IxMP.Nat.Decimal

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

/-- **`decLoop` prints the window**: the decimal digits of `buf[0, len)` before `acc`, for
`len < buf.size`. -/
theorem decLoop_eq (buf : Array UInt64) (len : Nat) (acc : List Char) (hs : len < buf.size) :
    decLoop buf len acc = Nat.toDigits 10 (natOfWindow buf 0 len) ++ acc := by
  obtain ⟨ht1, ht2, ht3⟩ := trimLen_spec buf len
  rw [decLoop]
  dsimp only
  by_cases h1 : trimLen buf len ≤ 1
  · rw [dite_eq_left h1, wordDigits_eq, ← ht2]
    rcases (show trimLen buf len = 0 ∨ trimLen buf len = 1 by omega) with h0 | h0
    · rw [dite_eq_right (show ¬ (0 < trimLen buf len ∧ 0 < buf.size) by omega), h0,
        natOfWindow_zero]
      rfl
    · have hb : 0 < buf.size := by omega
      rw [dite_eq_left (show 0 < trimLen buf len ∧ 0 < buf.size by omega),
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
    rw [hr, decLoop_eq (Mpn.divRem1N buf (trimLen buf len) chunk) (trimLen buf len) _ (by omega),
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
termination_by natOfWindow buf 0 len
decreasing_by exact decLoop_decreasing buf len h1 hs'

/-- **The decimal digits of `x`** are `Nat.toDigits 10 x.toNat`. -/
theorem toDecimalChars_eq (x : Natural) : toDecimalChars x = Nat.toDigits 10 x.toNat := by
  unfold toDecimalChars
  rw [decLoop_eq _ _ _ (by rw [Array.size_push]; omega), List.append_nil]
  congr 1
  rw [toNat, natOfLimbs_toList]
  apply natOfWindow_congr
  intro j hj
  rw [limbAt_push, ite_eq_right (show ¬ (0 + j = x.limbs.size) by omega)]

/-- **Decimal printing is `Nat.repr`.** -/
theorem toDecimal_eq_repr (x : Natural) : toDecimal x = Nat.repr x.toNat := by
  unfold toDecimal
  rw [toDecimalChars_eq]
  rfl

end IxMP.Natural
