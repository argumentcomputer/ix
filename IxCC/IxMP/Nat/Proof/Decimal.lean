import IxMP.Nat.Decimal
import IxMP.Nat.Gcd
import IxMP.Nat.Proof.Add
import IxMP.Nat.Proof.Div
import IxMP.Nat.Proof.MulFast

/-!
# Decimal printing is `Nat.repr` (`IxMP.Nat.Proof.Decimal`)

* `toDecimalChars_eq`: `toDecimalChars x = Nat.toDigits 10 x.toNat`;
* `toDecimal_eq_repr`: `toDecimal x = Nat.repr x.toNat`.

The digits of `q * 10^19 + r` with `q > 0` and `r < 10^19` are those of `q` followed by the 19 digits of
`r` with leading zeros (`toDigits_mul_pow_add`, from Lean's `Nat.toDigits_append_toDigits`); each step
of `decLoopV` divides by `10^19` (`IxMP.Mpn.divRem1NLoop_post`) with the precomputed reciprocal and
prepends one such block.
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

private theorem div10_toNat (x : UInt64) : (div10 x).toNat = x.toNat / 10 := by
  unfold div10
  have hW := IxMP.Word.mulWide_spec x div10Magic
  have hlo := UInt64.toNat_lt (IxMP.Word.mulWideLo x div10Magic)
  have hhi := UInt64.toNat_lt (IxMP.Word.mulWideHi x div10Magic)
  have hx := UInt64.toNat_lt x
  have hM : div10Magic.toNat = 14757395258967641293 := rfl
  rw [hM] at hW
  rw [UInt64.toNat_shiftRight]
  have h3 : (3 : UInt64).toNat % 64 = 3 := rfl
  rw [h3]
  omega

private theorem rem10_toNat (x : UInt64) : (x - div10 x * 10).toNat = x.toNat % 10 := by
  have hx := UInt64.toNat_lt x
  have hq := div10_toNat x
  rw [UInt64.toNat_sub, UInt64.toNat_mul, hq, toNat_ten]
  have hle : x.toNat / 10 * 10 ≤ x.toNat := Nat.div_mul_le_self x.toNat 10
  have hlt : x.toNat / 10 * 10 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

private theorem decChar_eq_digitChar (d : UInt64) (hd : d.toNat < 10) :
    decChar d = Nat.digitChar d.toNat := by
  have h : (d.toUInt32 &&& 15).toNat = d.toNat := by
    rw [UInt32.toNat_and, UInt64.toNat_toUInt32]
    have h15 : (15 : UInt32).toNat = 15 := rfl
    rw [h15, Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 32)]
    match hdn : d.toNat with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
    | n + 10 => omega
  apply Char.ext; apply UInt32.toNat_inj.mp
  change (48 + (d.toUInt32 &&& 15)).toNat = (Nat.digitChar d.toNat).val.toNat
  rw [UInt32.toNat_add, h]
  have h48 : (48 : UInt32).toNat = 48 := rfl
  rw [h48]
  match hdn : d.toNat with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | n + 10 => omega

theorem padDigitsFast_eq : ∀ (k : Nat) (x : UInt64) (acc : List Char),
    padDigitsFast k x acc = padDigitsNat k x.toNat ++ acc
  | 0, _, _ => rfl
  | k + 1, x, acc => by
    rw [padDigitsFast]
    rw [padDigitsFast_eq k, div10_toNat,
      decChar_eq_digitChar _ (by rw [rem10_toNat]; exact Nat.mod_lt _ (by decide)),
      rem10_toNat, padDigitsNat, List.append_assoc]
    rfl

private theorem wordDigitsFast_eq_of_lt : ∀ (k : Nat) (w : UInt64) (acc : List Char),
    w.toNat < 10 ^ (k + 1) → wordDigitsFast k w acc = Nat.toDigits 10 w.toNat ++ acc
  | 0, w, acc, hlt => by
    rw [Nat.pow_one] at hlt
    rw [wordDigitsFast, decChar_eq_digitChar w hlt, Nat.toDigits_of_lt_base hlt]
    rfl
  | k + 1, w, acc, hlt => by
    rw [wordDigitsFast]
    by_cases h : w < 10
    · rw [ite_eq_left h]
      have h' : w.toNat < 10 := UInt64.lt_iff_toNat_lt.mp h
      rw [decChar_eq_digitChar w h', Nat.toDigits_of_lt_base h']
      rfl
    · rw [ite_eq_right h]
      dsimp only
      have h' : 10 ≤ w.toNat := by
        have := mt UInt64.lt_iff_toNat_lt.mpr h
        rw [toNat_ten] at this
        omega
      have hqlt : (div10 w).toNat < 10 ^ (k + 1) := by
        rw [div10_toNat]
        rw [Nat.pow_succ] at hlt
        omega
      rw [wordDigitsFast_eq_of_lt k _ _ hqlt, div10_toNat,
        decChar_eq_digitChar _ (by rw [rem10_toNat]; exact Nat.mod_lt _ (by decide)),
        rem10_toNat, Nat.toDigits_of_base_le (by decide) h', List.append_assoc]
      rfl

theorem wordDigitsFast_20_eq (w : UInt64) (acc : List Char) :
    wordDigitsFast 20 w acc = Nat.toDigits 10 w.toNat ++ acc :=
  wordDigitsFast_eq_of_lt 20 w acc (by have := UInt64.toNat_lt w; omega)

theorem padZeros_eq : ∀ (k : Nat) (acc : List Char),
    padZeros k acc = padDigitsNat k 0 ++ acc
  | 0, _ => rfl
  | k + 1, acc => by
    rw [padZeros, padZeros_eq k, padDigitsNat, Nat.zero_div, Nat.zero_mod, List.append_assoc]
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

/-- `divRem1NLoop` at `chunk` with `v = Mpn.recip chunk` equals `divRem1N`. -/
private theorem divRem1NLoop_chunk_spec (buf : Array UInt64) (n : Nat) (hn : n < buf.size) :
    (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) n 0).size = buf.size ∧
    (∀ j, n ≤ j → j < buf.size - 1 →
      limbAt (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) n 0) j = limbAt buf j) ∧
    natOfWindow (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) n 0) 0 n * chunk.toNat +
      (limbAt (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) n 0) (buf.size - 1)).toNat =
      natOfWindow buf 0 n ∧
    (limbAt (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) n 0) (buf.size - 1)).toNat <
      chunk.toNat := by
  have h := Mpn.divRem1N_spec buf n chunk (by rw [chunk_toNat]; decide) hn
  rwa [Mpn.divRem1N_eq_loop] at h

/-- **`decLoopV` prints the window** when `v = Mpn.recip chunk` and `fuel` is enough. -/
theorem decLoopV_eq (fuel : Nat) : ∀ (buf : Array UInt64) (len : Nat) (acc : List Char),
    len < buf.size → natOfWindow buf 0 len < (10 ^ 19) ^ fuel →
    decLoopV fuel buf len (Mpn.recip chunk) acc = Nat.toDigits 10 (natOfWindow buf 0 len) ++ acc := by
  induction fuel with
  | zero =>
    intro buf len acc _ hv
    rw [Nat.pow_zero] at hv
    rw [show natOfWindow buf 0 len = 0 by omega, decLoopV,
      dite_eq_left (rfl : (0 : Nat) = 0), wordDigitsFast_20_eq, UInt64.toNat_zero]
  | succ fuel ih =>
    intro buf len acc hs hv
    obtain ⟨ht1, ht2, ht3⟩ := trimLen_spec buf len
    rw [decLoopV, dite_eq_right (show ¬ (fuel + 1 = 0) by omega)]
    dsimp only
    simp only [Nat.add_sub_cancel]
    by_cases h1 : trimLen buf len ≤ 1
    · rw [dite_eq_left h1]
      rcases (show trimLen buf len = 0 ∨ trimLen buf len = 1 by omega) with h0 | h0
      · rw [dite_eq_right (show ¬ (0 < trimLen buf len) by omega), wordDigitsFast_20_eq,
          ← ht2, h0, natOfWindow_zero]
        rfl
      · have hb : 0 < buf.size := by omega
        rw [dite_eq_left (show 0 < trimLen buf len by omega), dite_eq_left hb,
          wordDigitsFast_20_eq, ← ht2,
          show natOfWindow buf 0 (trimLen buf len) = natOfWindow buf 0 (0 + 1) by rw [h0],
          natOfWindow_succ, natOfWindow_zero, Nat.mul_zero, Nat.add_zero, limbAt_of_lt hb]
    · have hs' : trimLen buf len < buf.size := by omega
      rw [dite_eq_right h1, dite_eq_left hs']
      have htop : limbAt buf (trimLen buf len - 1) ≠ 0 := by
        rcases ht3 with h | h
        · omega
        · exact h
      have hV := base_le_natOfWindow buf (trimLen buf len) (by omega) htop
      obtain ⟨hsz, -, hq, hlt⟩ := divRem1NLoop_chunk_spec buf (trimLen buf len) hs'
      have hqpos : 0 < (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0).size := by
        omega
      rw [dite_eq_left hqpos]
      have hr : (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0)[
            (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0).size - 1] =
          limbAt (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0) (buf.size - 1) := by
        rw [limbAt_of_lt (by omega)]
        simp only [hsz]
      have hbound : natOfWindow (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0)
          0 (trimLen buf len) < (10 ^ 19) ^ fuel := by
        have hq' := hq
        rw [chunk_toNat] at hq'
        have hv' : natOfWindow buf 0 len < (10 ^ 19) ^ fuel * 10 ^ 19 := by
          rw [← Nat.pow_succ]
          exact hv
        omega
      rw [hr, ih (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0)
        (trimLen buf len) _ (by omega) hbound, padDigitsFast_eq, ← List.append_assoc]
      rw [chunk_toNat] at hq hlt
      generalize natOfWindow (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0)
        0 (trimLen buf len) = Q at hq ⊢
      generalize (limbAt (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0)
        (buf.size - 1)).toNat = R at hq hlt ⊢
      have hQ : 0 < Q := by
        apply Nat.pos_of_ne_zero
        intro hQ0
        rw [hQ0, Nat.zero_mul, Nat.zero_add] at hq
        omega
      rw [← toDigits_mul_pow_add Q hQ 19 R hlt, ← ht2, ← hq]

/-- **`decLoopF` prints the window** when its bound is enough: the decimal digits of `buf[0, len)` before
`acc`, for `len < buf.size` and a value below `(10^19)^fuel`. -/
theorem decLoopF_eq (fuel : Nat) (buf : Array UInt64) (len : Nat) (acc : List Char)
    (hs : len < buf.size) (hv : natOfWindow buf 0 len < (10 ^ 19) ^ fuel) :
    decLoopF fuel buf len acc = Nat.toDigits 10 (natOfWindow buf 0 len) ++ acc :=
  decLoopV_eq fuel buf len acc hs hv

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

/-- **`padLoopV` prints `c` chunks** when `v = Mpn.recip chunk`: the `19 c` digits of `buf[0, len)`. -/
theorem padLoopV_eq (c : Nat) : ∀ (buf : Array UInt64) (len : Nat) (acc : List Char),
    len < buf.size →
    padLoopV buf len c (Mpn.recip chunk) acc = padDigitsNat (19 * c) (natOfWindow buf 0 len) ++ acc := by
  induction c with
  | zero => intro buf len acc _; rw [padLoopV, dite_eq_left (rfl : (0 : Nat) = 0)]; rfl
  | succ c ih =>
    intro buf len acc hs
    obtain ⟨ht1, ht2, _⟩ := trimLen_spec buf len
    rw [padLoopV, dite_eq_right (show ¬ (c + 1 = 0) by omega)]
    dsimp only
    simp only [Nat.add_sub_cancel]
    by_cases h0 : trimLen buf len = 0
    · rw [dite_eq_left h0, padZeros_eq, ← ht2, h0, natOfWindow_zero]
    · have hs' : trimLen buf len < buf.size := by omega
      rw [dite_eq_right h0, dite_eq_left hs']
      obtain ⟨hsz, -, hq, hlt⟩ := divRem1NLoop_chunk_spec buf (trimLen buf len) hs'
      have hqpos : 0 < (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0).size := by
        omega
      rw [dite_eq_left hqpos]
      have hr : (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0)[
            (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0).size - 1] =
          limbAt (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0) (buf.size - 1) := by
        rw [limbAt_of_lt (by omega)]
        simp only [hsz]
      rw [hr, ih (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0)
        (trimLen buf len) _ (by omega), padDigitsFast_eq, ← List.append_assoc]
      rw [chunk_toNat] at hq hlt
      generalize natOfWindow (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0)
        0 (trimLen buf len) = Q at hq ⊢
      generalize (limbAt (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0)
        (buf.size - 1)).toNat = R at hq hlt ⊢
      have e1 : (Q * 10 ^ 19 + R) / 10 ^ 19 = Q := by omega
      have e2 : (Q * 10 ^ 19 + R) % 10 ^ 19 = R := by omega
      rw [show 19 * (c + 1) = 19 * c + 19 by omega, padDigitsNat_add, ← ht2, ← hq, e1, e2]

/-- **`padLoop` prints `c` chunks**: the `19 c` digits of `buf[0, len)`, for `len < buf.size`. -/
theorem padLoop_eq (c : Nat) (buf : Array UInt64) (len : Nat) (acc : List Char)
    (hs : len < buf.size) :
    padLoop buf len c acc = padDigitsNat (19 * c) (natOfWindow buf 0 len) ++ acc :=
  padLoopV_eq c buf len acc hs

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

/-! ## Flat power table (`buildPowTable`, `getPow`) -/

/-- Invariant of the flat `Array UInt64` power table holding `P_0, …, P_{k - 1}`. -/
def PowTableOk (k : Nat) (tab : Array UInt64) : Prop :=
  2 ^ k - 1 ≤ tab.size ∧
  ∀ j, j < k → natOfWindow tab (2 ^ j - 1) (2 ^ j) = 10 ^ (19 * 2 ^ j)

private theorem size_le_of_toNat_lt (x : Natural) (w : Nat) (hlt : x.toNat < (2 ^ 64) ^ w) :
    x.limbs.size ≤ w := by
  by_cases hs : x.limbs.size ≤ w
  · exact hs
  · have hpos : 0 < x.limbs.size := by omega
    have hge := le_natOfLimbs_of_canonical x.limbs x.canonical hpos
    have hpow : (2 ^ 64) ^ w ≤ (2 ^ 64) ^ (x.limbs.size - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hx : x.toNat = natOfLimbs x.limbs.toList := rfl
    omega

private theorem pow10_19_lt_base (j : Nat) : 10 ^ (19 * 2 ^ j) < (2 ^ 64) ^ (2 ^ j) := by
  rw [Nat.pow_mul]
  exact Nat.pow_lt_pow_left (by decide : 10 ^ 19 < 2 ^ 64) (Nat.ne_of_gt (Nat.two_pow_pos j))

private theorem size_zeroPush_dec (acc : Array UInt64) (z : UInt64) : ∀ n,
    (zeroPush acc z n).size = acc.size + n
  | 0 => by rw [zeroPush, Nat.add_zero]
  | n + 1 => by rw [zeroPush_succ, size_zeroPush_dec _ z n, Array.size_push]; omega

private theorem limbAt_zeroPush_dec (acc : Array UInt64) (z : UInt64) : ∀ n k,
    limbAt (zeroPush acc z n) k =
      if k < acc.size then limbAt acc k
      else if k < acc.size + n then z else 0
  | 0, k => by
    rw [zeroPush, Nat.add_zero]
    by_cases hk : k < acc.size
    · rw [ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_right hk, limbAt_of_le (by omega)]
  | n + 1, k => by
    rw [zeroPush_succ, limbAt_zeroPush_dec (acc.push z) z n k, Array.size_push]
    by_cases hk1 : k < acc.size
    · rw [ite_eq_left (by omega : k < acc.size + 1), ite_eq_left hk1, limbAt_push,
        ite_eq_right (by omega : ¬ k = acc.size)]
    · by_cases hkeq : k = acc.size
      · rw [ite_eq_left (by omega : k < acc.size + 1), ite_eq_right hk1,
          ite_eq_left (by omega : k < acc.size + (n + 1)), hkeq, limbAt_push, ite_eq_left rfl]
      · rw [ite_eq_right (by omega : ¬ k < acc.size + 1), ite_eq_right hk1]
        by_cases hk2 : k < acc.size + 1 + n
        · rw [ite_eq_left hk2, ite_eq_left (by omega : k < acc.size + (n + 1))]
        · rw [ite_eq_right hk2, ite_eq_right (by omega : ¬ k < acc.size + (n + 1))]

private theorem natOfWindow_split_dec (a : Array UInt64) (off l1 : Nat) : ∀ l2,
    natOfWindow a off (l1 + l2) = natOfWindow a off l1 + (2 ^ 64) ^ l1 * natOfWindow a (off + l1) l2
  | 0 => by rw [Nat.add_zero, natOfWindow_zero, Nat.mul_zero, Nat.add_zero]
  | l2 + 1 => by
    rw [show l1 + (l2 + 1) = (l1 + l2) + 1 by omega, natOfWindow_succ_high, natOfWindow_succ_high,
      natOfWindow_split_dec a off l1 l2, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add,
      Nat.add_assoc off l1 l2, Nat.add_assoc]

private theorem natOfWindow_zeros_dec (a : Array UInt64) (off : Nat) : ∀ len,
    (∀ i, i < len → limbAt a (off + i) = 0) → natOfWindow a off len = 0
  | 0, _ => natOfWindow_zero a off
  | len + 1, hz => by
    rw [natOfWindow_succ_high, hz len (by omega), UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]
    exact natOfWindow_zeros_dec a off len (fun i hi => hz i (by omega))

private theorem natOfWindow_zeroPush_low (acc : Array UInt64) (z : UInt64) (n off len : Nat)
    (h : off + len ≤ acc.size) :
    natOfWindow (zeroPush acc z n) off len = natOfWindow acc off len :=
  natOfWindow_congr (fun i hi => by
    rw [limbAt_zeroPush_dec, ite_eq_left (by omega)])

private theorem natOfWindow_takeLimbsLoop (src : Array UInt64) (off w : Nat)
    (h : off + w ≤ src.size) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat),
      i ≤ off + w → (off + w) - i = k →
      natOfLimbs (takeLimbsLoop dst src i (off + w)).toList =
        natOfLimbs dst.toList + (2 ^ 64) ^ dst.size * natOfWindow src i k := by
  intro k
  induction k with
  | zero =>
    intro dst i hi hk
    rw [takeLimbsLoop, dite_eq_right (show ¬ i < off + w by omega), natOfWindow_zero,
      Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    intro dst i hi hk
    have hilt : i < off + w := by omega
    have hs : i < src.size := by omega
    rw [takeLimbsLoop, dite_eq_left hilt, dite_eq_left hs,
      ih (dst.push src[i]) (i + 1) (by omega) (by omega), Array.size_push, Array.toList_push,
      natOfLimbs_append, natOfLimbs_cons, natOfLimbs_nil, Nat.mul_zero, Nat.add_zero,
      Array.length_toList, natOfWindow_succ, limbAt_of_lt hs, Nat.pow_succ (2 ^ 64) dst.size,
      Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

private theorem toNat_getPow (tab : Array UInt64) (k : Nat) (hsz : 2 ^ (k + 1) - 1 ≤ tab.size) :
    (getPow tab k).toNat = natOfWindow tab (2 ^ k - 1) (2 ^ k) := by
  unfold getPow
  dsimp only
  rw [chunkCount_eq, toNat_ofLimbs]
  have hpos := Nat.two_pow_pos k
  have hle : (2 ^ k - 1) + 2 ^ k ≤ tab.size := by rw [Nat.pow_succ] at hsz; omega
  have h := natOfWindow_takeLimbsLoop tab (2 ^ k - 1) (2 ^ k) hle (2 ^ k)
    (Array.emptyWithCapacity (2 ^ k)) (2 ^ k - 1) (by omega) (by omega)
  have hE0 : (Array.emptyWithCapacity (2 ^ k) : Array UInt64).size = 0 := rfl
  have hEl : (Array.emptyWithCapacity (2 ^ k) : Array UInt64).toList = [] := rfl
  rw [hE0, hEl, natOfLimbs_nil, Nat.pow_zero, Nat.one_mul, Nat.zero_add] at h
  exact h

private theorem u64_sub_self_dec (x : UInt64) : x - x = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub, UInt64.toNat_zero]
  have := UInt64.toNat_lt x
  omega

theorem buildPowTableLoop_ok : ∀ (m j : Nat) (cur : Natural) (acc : Array UInt64),
    cur.toNat = 10 ^ (19 * 2 ^ j) →
    acc.size = 2 ^ j - 1 →
    PowTableOk j acc →
    PowTableOk (j + m) (buildPowTableLoop m (2 ^ j) cur acc)
  | 0, j, _, acc, _, _, hacc => by rw [buildPowTableLoop, Nat.add_zero]; exact hacc
  | m + 1, j, cur, acc, hcur, hsz, ⟨_, hprev⟩ => by
    rw [buildPowTableLoop]
    rw [u64_sub_self_dec]
    have hpos := Nat.two_pow_pos j
    have hcurLe : cur.limbs.size ≤ 2 ^ j :=
      size_le_of_toNat_lt cur (2 ^ j) (by rw [hcur]; exact pow10_19_lt_base j)
    generalize hA1 : appendFrom acc cur.limbs 0 = a1
    generalize hA2 : zeroPush a1 0 (2 ^ j - cur.limbs.size) = a2
    have hsa1 : a1.size = acc.size + cur.limbs.size := by rw [← hA1, size_appendFrom0]
    have hsa2 : a2.size = 2 ^ (j + 1) - 1 := by
      rw [← hA2, size_zeroPush_dec, hsa1, hsz, Nat.pow_succ]
      omega
    have hok1 : PowTableOk (j + 1) a2 := by
      refine ⟨by omega, fun i hi => ?_⟩
      by_cases hij : i < j
      · have hpi := Nat.two_pow_pos i
        have hle : (2 ^ i - 1) + 2 ^ i ≤ acc.size := by
          have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.pow_succ] at this; omega
        rw [← hA2, natOfWindow_zeroPush_low a1 0 _ _ _ (by omega), ← hA1,
          natOfWindow_appendFrom_low acc cur.limbs _ _ hle, hprev i hij]
      · have hieq : i = j := by omega
        subst hieq
        have hsplit := natOfWindow_split_dec a2 (2 ^ i - 1) cur.limbs.size (2 ^ i - cur.limbs.size)
        rw [Nat.add_sub_cancel' hcurLe] at hsplit
        rw [hsplit]
        have h1 : natOfWindow a2 (2 ^ i - 1) cur.limbs.size = cur.toNat := by
          rw [← hA2, natOfWindow_zeroPush_low a1 0 _ _ _ (by omega), ← hA1, ← hsz,
            natOfWindow_appendFrom_high acc cur.limbs]
          rfl
        have h2 : natOfWindow a2 ((2 ^ i - 1) + cur.limbs.size) (2 ^ i - cur.limbs.size) = 0 := by
          apply natOfWindow_zeros_dec
          intro r hr
          rw [← hA2, limbAt_zeroPush_dec, ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [h1, h2, Nat.mul_zero, Nat.add_zero, hcur]
    by_cases hm : m = 0
    · rw [ite_eq_left hm, hm, hA2]; exact hok1
    · rw [ite_eq_right hm]
      have hsq : (sqrFast cur).toNat = 10 ^ (19 * 2 ^ (j + 1)) := by
        rw [toNat_sqrFast, hcur, ← Nat.pow_add]
        congr 1
        rw [Nat.pow_succ]
        omega
      have h2j : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2j]
      have h := buildPowTableLoop_ok m (j + 1) (sqrFast cur) a2 hsq hsa2 hok1
      rw [show j + 1 + m = j + (m + 1) by omega, ← hA2] at h
      exact h

theorem buildPowTable_ok (lv : Nat) : PowTableOk lv (buildPowTable lv) := by
  unfold buildPowTable
  dsimp only
  have hp0 : (ofLimbs ((Array.emptyWithCapacity 1).push chunk)).toNat = 10 ^ (19 * 2 ^ 0) := by
    rw [toNat_push1, chunk_toNat, Nat.pow_zero, Nat.mul_one]
  have hE0 : (Array.emptyWithCapacity (chunkCount lv - 1) : Array UInt64).size = 2 ^ 0 - 1 := rfl
  have hok0 : PowTableOk 0 (Array.emptyWithCapacity (chunkCount lv - 1)) :=
    ⟨Nat.zero_le _, fun _ hj => by omega⟩
  have h := buildPowTableLoop_ok lv 0 _ _ hp0 hE0 hok0
  rw [Nat.zero_add] at h
  exact h

private theorem powTableOk_mono {k1 k2 : Nat} {tab : Array UInt64} (hle : k1 ≤ k2)
    (hok : PowTableOk k2 tab) : PowTableOk k1 tab :=
  ⟨Nat.le_trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hle) 1) hok.1,
   fun j hj => hok.2 j (by omega)⟩

/-- **`decPadT` prints `19·2^k` digits** given a valid flat power table `tab`. -/
theorem decPadT_eq (k : Nat) : ∀ (tab : Array UInt64) (x : Natural) (acc : List Char),
    PowTableOk k tab →
    decPadT k tab (Mpn.recip chunk) x acc = padDigitsNat (19 * 2 ^ k) x.toNat ++ acc := by
  induction k with
  | zero =>
    intro tab x acc _
    show decPadT 0 tab (Mpn.recip chunk) x acc = padDigitsNat (19 * 1) x.toNat ++ acc
    rw [decPadT, dite_eq_left (rfl : (0 : Nat) = 0),
      padLoopV_eq 1 _ _ _ (by rw [Array.size_push]; omega), window_push_zero]
  | succ k ih =>
    intro tab x acc hok
    rw [decPadT, dite_eq_right (show ¬ (k + 1 = 0) by omega)]
    by_cases hb : k + 1 ≤ decPadBase
    · rw [ite_eq_left hb, padLoopV_eq _ _ _ _ (by rw [Array.size_push]; omega), window_push_zero,
        chunkCount_eq]
    · rw [ite_eq_right hb]
      dsimp only
      simp only [Nat.add_sub_cancel]
      have hp : (getPow tab k).toNat = 10 ^ (19 * 2 ^ k) := by
        rw [toNat_getPow tab k hok.1, hok.2 k (by omega)]
      have hok' : PowTableOk k tab := powTableOk_mono (by omega) hok
      have hq := (divModOk_iff.mp (divModFast_ok x (getPow tab k))).1
      have hr := (divModOk_iff.mp (divModFast_ok x (getPow tab k))).2
      rw [ih tab _ _ hok', ih tab _ _ hok', ← List.append_assoc, hq, hr, hp]
      congr 1
      rw [show 19 * 2 ^ (k + 1) = 19 * 2 ^ k + 19 * 2 ^ k by rw [Nat.pow_succ]; omega,
        padDigitsNat_add]

/-- **`decTopT` prints the digits of `x`** given a valid flat power table `tab`. -/
theorem decTopT_eq (k : Nat) : ∀ (tab : Array UInt64) (x : Natural) (acc : List Char),
    PowTableOk k tab →
    decTopT k tab (Mpn.recip chunk) x acc = Nat.toDigits 10 x.toNat ++ acc := by
  induction k with
  | zero =>
    intro tab x acc _
    rw [decTopT, dite_eq_left (rfl : (0 : Nat) = 0)]
    have h := decLoop_eq (x.limbs.push 0) x.limbs.size acc (by rw [Array.size_push]; omega)
    rw [decLoop, decLoopF, window_push_zero] at h
    exact h
  | succ k ih =>
    intro tab x acc hok
    rw [decTopT, dite_eq_right (show ¬ (k + 1 = 0) by omega)]
    by_cases hb : x.limbs.size ≤ decTopBase
    · rw [ite_eq_left hb]
      have h := decLoop_eq (x.limbs.push 0) x.limbs.size acc (by rw [Array.size_push]; omega)
      rw [decLoop, decLoopF, window_push_zero] at h
      exact h
    · rw [ite_eq_right hb]
      dsimp only
      simp only [Nat.add_sub_cancel]
      have hp : (getPow tab k).toNat = 10 ^ (19 * 2 ^ k) := by
        rw [toNat_getPow tab k hok.1, hok.2 k (by omega)]
      have hok' : PowTableOk k tab := powTableOk_mono (by omega) hok
      have hq := (divModOk_iff.mp (divModFast_ok x (getPow tab k))).1
      have hr := (divModOk_iff.mp (divModFast_ok x (getPow tab k))).2
      rw [hp] at hq hr
      have hdm := Nat.div_add_mod' x.toNat (10 ^ (19 * 2 ^ k))
      have hlt : x.toNat % 10 ^ (19 * 2 ^ k) < 10 ^ (19 * 2 ^ k) :=
        Nat.mod_lt _ (Nat.pow_pos (by decide))
      by_cases h0 : (divModFast x (getPow tab k)).q.limbs.size = 0
      · rw [ite_eq_left h0, ih tab _ _ hok', hr]
        have hz : (divModFast x (getPow tab k)).q.toNat = 0 := by
          unfold toNat
          rw [natOfLimbs_toList, h0, natOfWindow_zero]
        rw [hq] at hz
        rw [hz, Nat.zero_mul, Nat.zero_add] at hdm
        rw [hdm]
      · rw [ite_eq_right h0, ih tab _ _ hok', decPadT_eq k tab _ _ hok', hq, hr,
          ← List.append_assoc]
        have hpos : 0 < x.toNat / 10 ^ (19 * 2 ^ k) := by
          rw [← hq]
          exact toNat_pos_of_size _ h0
        rw [← toDigits_mul_pow_add _ hpos _ _ hlt, hdm]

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
  by_cases h1 : x.limbs.size ≤ 1
  · rw [dite_eq_left h1]
    rcases (show x.limbs.size = 0 ∨ x.limbs.size = 1 by omega) with h0 | h0
    · rw [dite_eq_right (show ¬ 0 < x.limbs.size by omega), wordDigitsFast_20_eq,
        List.append_nil, UInt64.toNat_zero, toNat, natOfLimbs_toList, h0, natOfWindow_zero]
    · have hp : 0 < x.limbs.size := by omega
      rw [dite_eq_left hp, wordDigitsFast_20_eq, List.append_nil, toNat, natOfLimbs_toList,
        show x.limbs.size = 0 + 1 by omega, natOfWindow_succ, natOfWindow_zero, Nat.mul_zero,
        Nat.add_zero, limbAt_of_lt hp]
  · rw [dite_eq_right h1]
    dsimp only
    by_cases hb : x.limbs.size ≤ decTopBase
    · rw [ite_eq_left hb]
      have h := decLoop_eq (x.limbs.push 0) x.limbs.size [] (by rw [Array.size_push]; omega)
      rw [decLoop, decLoopF, window_push_zero, List.append_nil] at h
      exact h
    · rw [ite_eq_right hb]
      rw [decTopT_eq _ _ _ _ (buildPowTable_ok _), List.append_nil]

/-! ## Direct-`ByteArray` decimal printing (`toDecimalBytes`, `toDecimal`) -/

private theorem div1e9_toNat (x : UInt64) : (div1e9 x).toNat = x.toNat / 10 ^ 9 := by
  unfold div1e9
  have hsh : (x >>> 9).toNat = x.toNat / 512 := by
    rw [UInt64.toNat_shiftRight]
    have h9 : (9 : UInt64).toNat % 64 = 9 := rfl
    rw [h9, Nat.shiftRight_eq_div_pow]
  have hW := IxMP.Word.mulWide_spec (x >>> 9) div1e9Magic
  have hlo := UInt64.toNat_lt (IxMP.Word.mulWideLo (x >>> 9) div1e9Magic)
  have hhi := UInt64.toNat_lt (IxMP.Word.mulWideHi (x >>> 9) div1e9Magic)
  have hx := UInt64.toNat_lt x
  have hM : div1e9Magic.toNat = 9903520314283042200 := rfl
  rw [hM, hsh] at hW
  rw [UInt64.toNat_shiftRight]
  have h20 : (20 : UInt64).toNat % 64 = 20 := rfl
  rw [h20, Nat.shiftRight_eq_div_pow]
  omega

private theorem div100Small_toNat (x : UInt64) (hx : x.toNat < 10 ^ 9) :
    (div100Small x).toNat = x.toNat / 100 := by
  unfold div100Small
  rw [UInt64.toNat_shiftRight, UInt64.toNat_mul]
  have h37 : (37 : UInt64).toNat % 64 = 37 := rfl
  have hM : (1374389535 : UInt64).toNat = 1374389535 := rfl
  rw [h37, hM, Nat.mod_eq_of_lt (by omega : x.toNat * 1374389535 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow]
  omega

private theorem rem100Small_toNat (x : UInt64) (hx : x.toNat < 10 ^ 9) :
    (x - div100Small x * 100).toNat = x.toNat % 100 := by
  have hq := div100Small_toNat x hx
  rw [UInt64.toNat_sub, UInt64.toNat_mul, hq]
  have h100 : (100 : UInt64).toNat = 100 := rfl
  rw [h100, Nat.mod_eq_of_lt (by omega : x.toNat / 100 * 100 < 2 ^ 64)]
  omega

private theorem div10Small_toNat (x : UInt64) (hx : x.toNat < 100) :
    (div10Small x).toNat = x.toNat / 10 := by
  unfold div10Small
  rw [UInt64.toNat_shiftRight, UInt64.toNat_mul]
  have h11 : (11 : UInt64).toNat % 64 = 11 := rfl
  have hM : (205 : UInt64).toNat = 205 := rfl
  rw [h11, hM, Nat.mod_eq_of_lt (by omega : x.toNat * 205 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow]
  omega

private theorem rem10Small_toNat (x : UInt64) (hx : x.toNat < 100) :
    (x - div10Small x * 10).toNat = x.toNat % 10 := by
  have hq := div10Small_toNat x hx
  rw [UInt64.toNat_sub, UInt64.toNat_mul, hq, toNat_ten,
    Nat.mod_eq_of_lt (by omega : x.toNat / 10 * 10 < 2 ^ 64)]
  omega

private theorem decByte_eq (d : UInt64) (hd : d.toNat < 10) :
    decByte d = UInt8.ofNat (48 + d.toNat) := by
  unfold decByte
  have hand : (d &&& 15).toNat = d.toNat := by
    rw [UInt64.toNat_and]
    have h15 : (15 : UInt64).toNat = 2 ^ 4 - 1 := rfl
    rw [h15, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_add, hand, UInt8.toNat_ofNat']
  have h48 : (48 : UInt64).toNat = 48 := rfl
  rw [h48]
  omega

private theorem ba_get_set_self (b : ByteArray) (i : Nat) (v : UInt8) (h : i < b.size) :
    (b.set i v h)[i]'(by rw [ba_size_set]; exact h) = v := by
  cases b; exact Array.getElem_set_self ..

private theorem ba_get_set_ne (b : ByteArray) (i j : Nat) (v : UInt8) (h : i < b.size)
    (hj : j < b.size) (hne : i ≠ j) :
    (b.set i v h)[j]'(by rw [ba_size_set]; exact hj) = b[j]'hj := by
  cases b; exact Array.getElem_set_ne h hj hne

/-- The slice `out[lo ..< lo + k)` holds the `k` zero-padded decimal ASCII bytes of `n`. -/
private def HoldsPad (out : ByteArray) (lo k n : Nat) : Prop :=
  ∀ j (_hj : j < k) (h : lo + j < out.size),
    out[lo + j]'h = UInt8.ofNat (48 + (n / 10 ^ (k - 1 - j)) % 10)

private theorem holdsPad_of_zeros {out : ByteArray} {lo k : Nat}
    (hz : ∀ j (_hj : j < k) (h : lo + j < out.size), out[lo + j]'h = 48) :
    HoldsPad out lo k 0 := by
  intro j hj h
  rw [hz j hj h, Nat.zero_div, Nat.zero_mod, Nat.add_zero]
  rfl

private theorem holdsPad_split {out : ByteArray} {lo a b n : Nat}
    (h1 : HoldsPad out lo a (n / 10 ^ b))
    (h2 : HoldsPad out (lo + a) b (n % 10 ^ b)) :
    HoldsPad out lo (a + b) n := by
  intro j hj h
  by_cases hja : j < a
  · rw [h1 j hja h, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have hexp : b + (a - 1 - j) = a + b - 1 - j := by omega
    rw [hexp]
  · have hjb : j - a < b := by omega
    have hidx : lo + j = lo + a + (j - a) := by omega
    have h' : lo + a + (j - a) < out.size := by omega
    have hget : out[lo + j]'h = out[lo + a + (j - a)]'h' := by simp only [hidx]
    rw [hget, h2 (j - a) hjb h']
    congr 2
    have hsub : a + b - 1 - j = b - 1 - (j - a) := by omega
    rw [hsub]
    have hsplit : 10 ^ b = 10 ^ (b - 1 - (j - a)) * 10 ^ (j - a + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hsplit, Nat.mod_mul_right_div_self]
    have hpow : 10 ^ (j - a + 1) = 10 * 10 ^ (j - a) := by rw [Nat.pow_succ']
    rw [hpow, Nat.mod_mul_right_mod]

private theorem holdsPad_zero_prefix {out : ByteArray} {lo a b n : Nat}
    (hn : n < 10 ^ b)
    (hz : ∀ j (_hj : j < a) (h : lo + j < out.size), out[lo + j]'h = 48)
    (hb : HoldsPad out (lo + a) b n) :
    HoldsPad out lo (a + b) n := by
  apply holdsPad_split
  · rw [Nat.div_eq_of_lt hn]; exact holdsPad_of_zeros hz
  · rw [Nat.mod_eq_of_lt hn]; exact hb

private theorem holdsPad_congr {o1 o2 : ByteArray} {lo k n : Nat}
    (hsz : o1.size = o2.size)
    (hag : ∀ j (_hj : j < k) (h1 : lo + j < o1.size), o1[lo + j]'h1 = o2[lo + j]'(hsz ▸ h1))
    (hp : HoldsPad o2 lo k n) :
    HoldsPad o1 lo k n := by
  intro j hj h1
  rw [hag j hj h1, hp j hj (hsz ▸ h1)]

private theorem writePairB_ne {out : ByteArray} {i j : Nat} (h : i + 1 < out.size)
    (hj : j < out.size) (p : UInt64) (h1 : j ≠ i) (h2 : j ≠ i + 1) :
    (writePairB out i h p)[j]'(by rw [size_writePairB]; exact hj) = out[j]'hj := by
  unfold writePairB
  rw [ba_get_set_ne _ (i + 1) j _ _ (by rw [ba_size_set]; exact hj) (by omega),
    ba_get_set_ne _ i j _ _ hj (by omega)]

private theorem writePairB_get_eq {out : ByteArray} {i : Nat} (h : i + 1 < out.size)
    {p : UInt64} (hp : p.toNat < 100) :
    (writePairB out i h p).size = out.size ∧
    (writePairB out i h p)[i]'(by rw [size_writePairB]; omega) =
      UInt8.ofNat (48 + p.toNat / 10) ∧
    (writePairB out i h p)[i + 1]'(by rw [size_writePairB]; exact h) =
      UInt8.ofNat (48 + p.toNat % 10) ∧
    ∀ j (hj : j < out.size), j ≠ i → j ≠ i + 1 →
      (writePairB out i h p)[j]'(by rw [size_writePairB]; exact hj) = out[j]'hj := by
  refine ⟨size_writePairB out i h p, ?_, ?_, ?_⟩
  · unfold writePairB
    rw [ba_get_set_ne _ (i + 1) i _ _ (by rw [ba_size_set]; omega) (by omega),
      ba_get_set_self, decByte_eq _ (by rw [div10Small_toNat p hp]; omega),
      div10Small_toNat p hp]
  · unfold writePairB
    rw [ba_get_set_self, decByte_eq _ (by rw [rem10Small_toNat p hp]; omega),
      rem10Small_toNat p hp]
  · intro j hj hne0 hne1
    unfold writePairB
    rw [ba_get_set_ne _ (i + 1) j _ _ (by rw [ba_size_set]; exact hj) (by omega),
      ba_get_set_ne _ i j _ _ hj (by omega)]

private theorem ba_get_congr {b : ByteArray} {i j : Nat} {hi : i < b.size} {hj : j < b.size}
    (h : i = j) : b[i]'hi = b[j]'hj := by
  subst h; rfl

private theorem holdsPad_width_eq {b : ByteArray} {lo w1 w2 v : Nat} (h : w1 = w2) :
    HoldsPad b lo w1 v → HoldsPad b lo w2 v := by
  subst h; exact id

private theorem holdsPad_writeDigit {b : ByteArray} {lo w v : Nat}
    (hp : HoldsPad b lo w v) (idx : Nat) (hidx : idx < b.size) (hEq : idx = lo + w)
    (d : UInt64) (hd : d.toNat < 10) :
    HoldsPad (b.set idx (decByte d) hidx) lo (w + 1) (v * 10 + d.toNat) := by
  subst hEq
  have h1 : HoldsPad (b.set (lo + w) (decByte d) hidx) lo w ((v * 10 + d.toNat) / 10 ^ 1) := by
    rw [Nat.pow_one, show (v * 10 + d.toNat) / 10 = v by omega]
    exact holdsPad_congr (ba_size_set _ _ _ _)
      (fun j hj h => ba_get_set_ne _ (lo + w) (lo + j) _ _ (by rw [ba_size_set] at h; exact h) (by omega)) hp
  have h2 : HoldsPad (b.set (lo + w) (decByte d) hidx) (lo + w) 1 ((v * 10 + d.toNat) % 10 ^ 1) := by
    intro j hj h
    have hj0 : j = 0 := by omega
    subst hj0
    rw [ba_get_congr (hi := h) (hj := by rw [ba_size_set]; exact hidx) (Nat.add_zero (lo + w)),
      ba_get_set_self, decByte_eq d hd]
    congr 1; simp only [Nat.pow_one, Nat.sub_self, Nat.pow_zero, Nat.div_one]; omega
  exact holdsPad_split h1 h2

private theorem holdsPad_writePair {b : ByteArray} {lo w v : Nat}
    (hp : HoldsPad b lo w v) (idx : Nat) (hidx : idx + 1 < b.size) (hEq : idx = lo + w)
    (p : UInt64) (hpLt : p.toNat < 100) :
    HoldsPad (writePairB b idx hidx p) lo (w + 2) (v * 100 + p.toNat) := by
  subst hEq
  have hwp := writePairB_get_eq hidx hpLt
  have h1 : HoldsPad (writePairB b (lo + w) hidx p) lo w ((v * 100 + p.toNat) / 10 ^ 2) := by
    rw [show (v * 100 + p.toNat) / 10 ^ 2 = v by omega]
    exact holdsPad_congr (size_writePairB _ _ _ _)
      (fun j hj h => hwp.2.2.2 (lo + j) (by rw [size_writePairB] at h; exact h) (by omega) (by omega)) hp
  have h2 : HoldsPad (writePairB b (lo + w) hidx p) (lo + w) 2 ((v * 100 + p.toNat) % 10 ^ 2) := by
    intro j hj h
    have hmod : (v * 100 + p.toNat) % 10 ^ 2 = p.toNat := by omega
    rw [hmod]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [ba_get_congr (hi := h) (hj := by rw [size_writePairB]; omega) (Nat.add_zero (lo + w)), hwp.2.1]
      congr 1; omega
    · rw [hwp.2.2.1]; congr 1; omega
  exact holdsPad_split h1 h2

private theorem div_step (n a b c : Nat) (h : c = a * b) :
    n / c * b + (n / a) % b = n / a := by
  rw [h, ← Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.div_add_mod]

private theorem writeChunk19B_body_holds (out : ByteArray) (pos : Nat)
    (hlo : 19 ≤ pos) (hhi : pos ≤ out.size) (rv : Nat) (hrv : rv < 10 ^ 19)
    (d18 mid4 pMid3 pMid2 pMid1 pMid0 lo4 pLo3 pLo2 pLo1 pLo0 : UInt64)
    (hd18 : d18.toNat = (rv / 10 ^ 18) % 10)
    (hmid4 : mid4.toNat = (rv / 10 ^ 17) % 10)
    (hpm3 : pMid3.toNat = (rv / 10 ^ 15) % 100)
    (hpm2 : pMid2.toNat = (rv / 10 ^ 13) % 100)
    (hpm1 : pMid1.toNat = (rv / 10 ^ 11) % 100)
    (hpm0 : pMid0.toNat = (rv / 10 ^ 9) % 100)
    (hlo4 : lo4.toNat = (rv / 10 ^ 8) % 10)
    (hpl3 : pLo3.toNat = (rv / 10 ^ 6) % 100)
    (hpl2 : pLo2.toNat = (rv / 10 ^ 4) % 100)
    (hpl1 : pLo1.toNat = (rv / 10 ^ 2) % 100)
    (hpl0 : pLo0.toNat = rv % 100) :
    let out := out.set (pos - 19) (decByte d18) (by omega)
    let out := out.set (pos - 18) (decByte mid4) (by rw [ba_size_set]; omega)
    let out := writePairB out (pos - 17) (by rw [ba_size_set, ba_size_set]; omega) pMid3
    let out := writePairB out (pos - 15) (by rw [size_writePairB, ba_size_set, ba_size_set]; omega) pMid2
    let out := writePairB out (pos - 13) (by rw [size_writePairB, size_writePairB, ba_size_set, ba_size_set]; omega) pMid1
    let out := writePairB out (pos - 11) (by rw [size_writePairB, size_writePairB, size_writePairB, ba_size_set, ba_size_set]; omega) pMid0
    let out := out.set (pos - 9) (decByte lo4) (by rw [size_writePairB, size_writePairB, size_writePairB, size_writePairB, ba_size_set, ba_size_set]; omega)
    let out := writePairB out (pos - 8) (by rw [ba_size_set, size_writePairB, size_writePairB, size_writePairB, size_writePairB, ba_size_set, ba_size_set]; omega) pLo3
    let out := writePairB out (pos - 6) (by rw [size_writePairB, ba_size_set, size_writePairB, size_writePairB, size_writePairB, size_writePairB, ba_size_set, ba_size_set]; omega) pLo2
    let out := writePairB out (pos - 4) (by rw [size_writePairB, size_writePairB, ba_size_set, size_writePairB, size_writePairB, size_writePairB, size_writePairB, ba_size_set, ba_size_set]; omega) pLo1
    let out := writePairB out (pos - 2) (by rw [size_writePairB, size_writePairB, size_writePairB, ba_size_set, size_writePairB, size_writePairB, size_writePairB, size_writePairB, ba_size_set, ba_size_set]; omega) pLo0
    HoldsPad out (pos - 19) 19 rv := by
  have hval : ((((((((((0 * 10 + d18.toNat) * 10 + mid4.toNat) * 100 + pMid3.toNat) * 100 +
      pMid2.toNat) * 100 + pMid1.toNat) * 100 + pMid0.toNat) * 10 + lo4.toNat) * 100 +
      pLo3.toNat) * 100 + pLo2.toNat) * 100 + pLo1.toNat) * 100 + pLo0.toNat = rv := by
    rw [hd18, hmid4, hpm3, hpm2, hpm1, hpm0, hlo4, hpl3, hpl2, hpl1, hpl0,
      Nat.zero_mul, Nat.zero_add,
      Nat.mod_eq_of_lt (show rv / 10 ^ 18 < 10 from Nat.div_lt_of_lt_mul hrv),
      div_step rv (10 ^ 17) 10 (10 ^ 18) rfl,
      div_step rv (10 ^ 15) 100 (10 ^ 17) rfl,
      div_step rv (10 ^ 13) 100 (10 ^ 15) rfl,
      div_step rv (10 ^ 11) 100 (10 ^ 13) rfl,
      div_step rv (10 ^ 9) 100 (10 ^ 11) rfl,
      div_step rv (10 ^ 8) 10 (10 ^ 9) rfl,
      div_step rv (10 ^ 6) 100 (10 ^ 8) rfl,
      div_step rv (10 ^ 4) 100 (10 ^ 6) rfl,
      div_step rv (10 ^ 2) 100 (10 ^ 4) rfl,
      Nat.mul_comm (rv / 10 ^ 2) 100, Nat.div_add_mod]
  have hd18Lt : d18.toNat < 10 := by rw [hd18]; exact Nat.mod_lt _ (by decide)
  have hmid4Lt : mid4.toNat < 10 := by rw [hmid4]; exact Nat.mod_lt _ (by decide)
  have hpm3Lt : pMid3.toNat < 100 := by rw [hpm3]; exact Nat.mod_lt _ (by decide)
  have hpm2Lt : pMid2.toNat < 100 := by rw [hpm2]; exact Nat.mod_lt _ (by decide)
  have hpm1Lt : pMid1.toNat < 100 := by rw [hpm1]; exact Nat.mod_lt _ (by decide)
  have hpm0Lt : pMid0.toNat < 100 := by rw [hpm0]; exact Nat.mod_lt _ (by decide)
  have hlo4Lt : lo4.toNat < 10 := by rw [hlo4]; exact Nat.mod_lt _ (by decide)
  have hpl3Lt : pLo3.toNat < 100 := by rw [hpl3]; exact Nat.mod_lt _ (by decide)
  have hpl2Lt : pLo2.toNat < 100 := by rw [hpl2]; exact Nat.mod_lt _ (by decide)
  have hpl1Lt : pLo1.toNat < 100 := by rw [hpl1]; exact Nat.mod_lt _ (by decide)
  have hpl0Lt : pLo0.toNat < 100 := by rw [hpl0]; exact Nat.mod_lt _ (by decide)
  dsimp only
  rw [← hval]
  refine holdsPad_writePair ?_ _ _ (by omega) pLo0 hpl0Lt
  refine holdsPad_writePair ?_ _ _ (by omega) pLo1 hpl1Lt
  refine holdsPad_writePair ?_ _ _ (by omega) pLo2 hpl2Lt
  refine holdsPad_writePair ?_ _ _ (by omega) pLo3 hpl3Lt
  refine holdsPad_writeDigit ?_ _ _ (by omega) lo4 hlo4Lt
  refine holdsPad_writePair ?_ _ _ (by omega) pMid0 hpm0Lt
  refine holdsPad_writePair ?_ _ _ (by omega) pMid1 hpm1Lt
  refine holdsPad_writePair ?_ _ _ (by omega) pMid2 hpm2Lt
  refine holdsPad_writePair ?_ _ _ (by omega) pMid3 hpm3Lt
  refine holdsPad_writeDigit ?_ _ _ (by omega) mid4 hmid4Lt
  refine holdsPad_writeDigit ?_ _ _ (by omega) d18 hd18Lt
  exact fun _ hj _ => by omega

private theorem writeChunk19B_spec (out : ByteArray) (pos : Nat) (r : UInt64)
    (hlo : 19 ≤ pos) (hhi : pos ≤ out.size) (hr : r.toNat < 10 ^ 19) :
    (writeChunk19B out pos r hlo hhi).size = out.size ∧
    (∀ i (hi : i < out.size), i < pos - 19 ∨ pos ≤ i →
      (writeChunk19B out pos r hlo hhi)[i]'(by rw [size_writeChunk19B]; exact hi) = out[i]'hi) ∧
    HoldsPad (writeChunk19B out pos r hlo hhi) (pos - 19) 19 r.toNat := by
  have hhiN : (div1e9 r).toNat = r.toNat / 10 ^ 9 := div1e9_toNat r
  have hlo0N : (r - div1e9 r * 1000000000).toNat = r.toNat % 10 ^ 9 := by
    rw [UInt64.toNat_sub, UInt64.toNat_mul, hhiN]
    have h1e9 : (1000000000 : UInt64).toNat = 10 ^ 9 := rfl
    rw [h1e9, Nat.mod_eq_of_lt (by omega : r.toNat / 10 ^ 9 * 10 ^ 9 < 2 ^ 64)]
    omega
  have hd18N : (div1e9 (div1e9 r)).toNat = r.toNat / 10 ^ 18 := by
    rw [div1e9_toNat, hhiN, Nat.div_div_eq_div_mul]
  have hmid0N : (div1e9 r - div1e9 (div1e9 r) * 1000000000).toNat = (r.toNat / 10 ^ 9) % 10 ^ 9 := by
    rw [UInt64.toNat_sub, UInt64.toNat_mul, hhiN, div1e9_toNat, hhiN]
    have h1e9 : (1000000000 : UInt64).toNat = 10 ^ 9 := rfl
    rw [h1e9, Nat.mod_eq_of_lt (by omega : r.toNat / 10 ^ 9 / 10 ^ 9 * 10 ^ 9 < 2 ^ 64)]
    omega
  refine ⟨size_writeChunk19B out pos r hlo hhi, ?_, ?_⟩
  · intro i hi hout
    unfold writeChunk19B
    dsimp only
    rw [writePairB_ne _ (by simp only [size_writePairB, ba_size_set]; exact hi) _ (by omega) (by omega)]
    rw [writePairB_ne _ (by simp only [size_writePairB, ba_size_set]; exact hi) _ (by omega) (by omega)]
    rw [writePairB_ne _ (by simp only [size_writePairB, ba_size_set]; exact hi) _ (by omega) (by omega)]
    rw [writePairB_ne _ (by simp only [size_writePairB, ba_size_set]; exact hi) _ (by omega) (by omega)]
    rw [ba_get_set_ne _ _ i _ _ (by simp only [size_writePairB, ba_size_set]; exact hi) (by omega)]
    rw [writePairB_ne _ (by simp only [size_writePairB, ba_size_set]; exact hi) _ (by omega) (by omega)]
    rw [writePairB_ne _ (by simp only [size_writePairB, ba_size_set]; exact hi) _ (by omega) (by omega)]
    rw [writePairB_ne _ (by simp only [size_writePairB, ba_size_set]; exact hi) _ (by omega) (by omega)]
    rw [writePairB_ne _ (by simp only [ba_size_set]; exact hi) _ (by omega) (by omega)]
    rw [ba_get_set_ne _ _ i _ _ (by simp only [ba_size_set]; exact hi) (by omega)]
    rw [ba_get_set_ne _ _ i _ _ hi (by omega)]
  · unfold writeChunk19B
    let hi := div1e9 r
    let lo0 := r - hi * 1000000000
    let d18 := div1e9 hi
    let mid0 := hi - d18 * 1000000000
    let lo1 := div100Small lo0
    let mid1 := div100Small mid0
    let pLo0 := lo0 - lo1 * 100
    let pMid0 := mid0 - mid1 * 100
    let lo2 := div100Small lo1
    let mid2 := div100Small mid1
    let pLo1 := lo1 - lo2 * 100
    let pMid1 := mid1 - mid2 * 100
    let lo3 := div100Small lo2
    let mid3 := div100Small mid2
    let pLo2 := lo2 - lo3 * 100
    let pMid2 := mid2 - mid3 * 100
    let lo4 := div100Small lo3
    let mid4 := div100Small mid3
    let pLo3 := lo3 - lo4 * 100
    let pMid3 := mid3 - mid4 * 100
    have hlo0Lt : lo0.toNat < 10 ^ 9 := by change (r - div1e9 r * 1000000000).toNat < 10 ^ 9; omega
    have hmid0Lt : mid0.toNat < 10 ^ 9 := by
      change (div1e9 r - div1e9 (div1e9 r) * 1000000000).toNat < 10 ^ 9; omega
    have hlo1N : lo1.toNat = lo0.toNat / 100 := div100Small_toNat lo0 hlo0Lt
    have hpLo0N : pLo0.toNat = lo0.toNat % 100 := rem100Small_toNat lo0 hlo0Lt
    have hmid1N : mid1.toNat = mid0.toNat / 100 := div100Small_toNat mid0 hmid0Lt
    have hpMid0N : pMid0.toNat = mid0.toNat % 100 := rem100Small_toNat mid0 hmid0Lt
    have hlo1Lt : lo1.toNat < 10 ^ 9 := by omega
    have hmid1Lt : mid1.toNat < 10 ^ 9 := by omega
    have hlo2N : lo2.toNat = lo1.toNat / 100 := div100Small_toNat lo1 hlo1Lt
    have hpLo1N : pLo1.toNat = lo1.toNat % 100 := rem100Small_toNat lo1 hlo1Lt
    have hmid2N : mid2.toNat = mid1.toNat / 100 := div100Small_toNat mid1 hmid1Lt
    have hpMid1N : pMid1.toNat = mid1.toNat % 100 := rem100Small_toNat mid1 hmid1Lt
    have hlo2Lt : lo2.toNat < 10 ^ 9 := by omega
    have hmid2Lt : mid2.toNat < 10 ^ 9 := by omega
    have hlo3N : lo3.toNat = lo2.toNat / 100 := div100Small_toNat lo2 hlo2Lt
    have hpLo2N : pLo2.toNat = lo2.toNat % 100 := rem100Small_toNat lo2 hlo2Lt
    have hmid3N : mid3.toNat = mid2.toNat / 100 := div100Small_toNat mid2 hmid2Lt
    have hpMid2N : pMid2.toNat = mid2.toNat % 100 := rem100Small_toNat mid2 hmid2Lt
    have hlo3Lt : lo3.toNat < 10 ^ 9 := by omega
    have hmid3Lt : mid3.toNat < 10 ^ 9 := by omega
    have hlo4N : lo4.toNat = lo3.toNat / 100 := div100Small_toNat lo3 hlo3Lt
    have hpLo3N : pLo3.toNat = lo3.toNat % 100 := rem100Small_toNat lo3 hlo3Lt
    have hmid4N : mid4.toNat = mid3.toNat / 100 := div100Small_toNat mid3 hmid3Lt
    have hpMid3N : pMid3.toNat = mid3.toNat % 100 := rem100Small_toNat mid3 hmid3Lt
    have hlo0Eq : lo0.toNat = r.toNat % 10 ^ 9 := hlo0N
    have hmid0Eq : mid0.toNat = (r.toNat / 10 ^ 9) % 10 ^ 9 := hmid0N
    have hd18Eq : d18.toNat = r.toNat / 10 ^ 18 := hd18N
    exact writeChunk19B_body_holds out pos hlo hhi r.toNat hr
      d18 mid4 pMid3 pMid2 pMid1 pMid0 lo4 pLo3 pLo2 pLo1 pLo0
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem writeWordB_spec (out : ByteArray) (pos : Nat) (w : UInt64)
    (hlo : 20 ≤ pos) (hhi : pos ≤ out.size) :
    (writeWordB out pos w hlo hhi).size = out.size ∧
    (∀ i (hi : i < out.size), i < pos - 20 ∨ pos ≤ i →
      (writeWordB out pos w hlo hhi)[i]'(by rw [size_writeWordB]; exact hi) = out[i]'hi) ∧
    HoldsPad (writeWordB out pos w hlo hhi) (pos - 20) 20 w.toNat := by
  have hwLt := UInt64.toNat_lt w
  refine ⟨size_writeWordB out pos w hlo hhi, ?_, ?_⟩
  · intro i hi hout
    have hgoal : ∀ (b : ByteArray) (hsz : b.size = out.size),
        b = writeWordB out pos w hlo hhi → b[i]'(hsz ▸ hi) = out[i]'hi := by
      intro b hsz hb; subst hb
      unfold writeWordB
      by_cases hge : chunk ≤ w
      · simp only [ite_eq_left hge]
        have hge' : 10 ^ 19 ≤ w.toNat := by
          rw [← chunk_toNat]; exact UInt64.le_iff_toNat_le.mp hge
        have hwsub : (w - chunk).toNat < 10 ^ 19 := by
          rw [UInt64.toNat_sub, chunk_toNat]; omega
        have h19 := (writeChunk19B_spec (out.set (pos - 20) (decByte 1) (by omega))
          pos (w - chunk) (by omega) (by rw [ba_size_set]; exact hhi) hwsub).2.1
          i (by rw [ba_size_set]; exact hi) (by omega)
        exact h19.trans (ba_get_set_ne _ (pos - 20) i _ _ hi (by omega))
      · simp only [ite_eq_right hge]
        have hlt' : w.toNat < 10 ^ 19 := by
          have := mt UInt64.le_iff_toNat_le.mpr hge; rw [chunk_toNat] at this; omega
        have h19 := (writeChunk19B_spec (out.set (pos - 20) (decByte 0) (by omega))
          pos w (by omega) (by rw [ba_size_set]; exact hhi) hlt').2.1
          i (by rw [ba_size_set]; exact hi) (by omega)
        exact h19.trans (ba_get_set_ne _ (pos - 20) i _ _ hi (by omega))
    exact hgoal _ (size_writeWordB out pos w hlo hhi) rfl
  · unfold writeWordB
    by_cases hge : chunk ≤ w
    · rw [ite_eq_left hge]
      have hge' : 10 ^ 19 ≤ w.toNat := by
        rw [← chunk_toNat]; exact UInt64.le_iff_toNat_le.mp hge
      have hwsubN : (w - chunk).toNat = w.toNat - 10 ^ 19 := by
        rw [UInt64.toNat_sub, chunk_toNat]; omega
      have htopDig : 48 + (1 : UInt64).toNat = 48 + w.toNat / 10 ^ 19 / 10 ^ (1 - 1 - 0) % 10 := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have h2 : 10 ^ (1 - 1 - 0) = 1 := rfl
        rw [h1, h2, Nat.div_one]; omega
      have hposLt : pos - 20 < out.size := by omega
      have hposNe : pos - 20 < pos - 19 := by omega
      have h19 := writeChunk19B_spec (out.set (pos - 20) (decByte 1) hposLt)
        pos (w - chunk) (by omega) (by rw [ba_size_set]; exact hhi) (by omega)
      apply holdsPad_width_eq (show 1 + 19 = 20 from rfl)
      apply holdsPad_split
      · intro j hj h
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        have heq1 := h19.2.1 (pos - 20) (by rw [ba_size_set]; exact hposLt) (Or.inl hposNe)
        have heq2 := ba_get_set_self out (pos - 20) (decByte 1) hposLt
        have hget := (ba_get_congr (hi := h) (hj := by rw [size_writeChunk19B, ba_size_set]; exact hposLt)
          (Nat.add_zero (pos - 20))).trans (heq1.trans heq2)
        rw [hget, decByte_eq 1 (by decide), htopDig]
      · have heq1 : pos - 20 + 1 = pos - 19 := by omega
        have heq2 : w.toNat % 10 ^ 19 = (w - chunk).toNat := by omega
        rw [heq1, heq2]; exact h19.2.2
    · rw [ite_eq_right hge]
      have hlt' : w.toNat < 10 ^ 19 := by
        have := mt UInt64.le_iff_toNat_le.mpr hge; rw [chunk_toNat] at this; omega
      have htopDig : 48 + (0 : UInt64).toNat = 48 + w.toNat / 10 ^ 19 / 10 ^ (1 - 1 - 0) % 10 := by
        have h0 : (0 : UInt64).toNat = 0 := rfl
        have h2 : 10 ^ (1 - 1 - 0) = 1 := rfl
        rw [h0, h2, Nat.div_one, Nat.div_eq_of_lt hlt']
      have hposLt : pos - 20 < out.size := by omega
      have hposNe : pos - 20 < pos - 19 := by omega
      have h19 := writeChunk19B_spec (out.set (pos - 20) (decByte 0) hposLt)
        pos w (by omega) (by rw [ba_size_set]; exact hhi) hlt'
      apply holdsPad_width_eq (show 1 + 19 = 20 from rfl)
      apply holdsPad_split
      · intro j hj h
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        have heq1 := h19.2.1 (pos - 20) (by rw [ba_size_set]; exact hposLt) (Or.inl hposNe)
        have heq2 := ba_get_set_self out (pos - 20) (decByte 0) hposLt
        have hget := (ba_get_congr (hi := h) (hj := by rw [size_writeChunk19B, ba_size_set]; exact hposLt)
          (Nat.add_zero (pos - 20))).trans (heq1.trans heq2)
        rw [hget, decByte_eq 0 (by decide), htopDig]
      · have heq1 : pos - 20 + 1 = pos - 19 := by omega
        have heq2 : w.toNat % 10 ^ 19 = w.toNat := Nat.mod_eq_of_lt hlt'
        rw [heq1, heq2]; exact h19.2.2

private theorem fillAsciiZero_get : ∀ (n : Nat) (out : ByteArray),
    (∀ i (hi : i < out.size), out[i]'hi = 48) →
    ∀ i (hi : i < (fillAsciiZero n out).size), (fillAsciiZero n out)[i]'hi = 48
  | 0, out, ho, i, hi => ho i hi
  | n + 1, out, ho, i, hi => by
    unfold fillAsciiZero
    apply fillAsciiZero_get n (out.push 48)
    intro j hj
    cases out with | mk data =>
    have hj' : j < (data.push 48).size := hj
    show (data.push 48)[j]'hj' = 48
    rw [Array.getElem_push]
    split
    · exact ho j ‹_›
    · rfl

private structure PadBPost (out res : ByteArray) (pos width n : Nat) : Prop where
  size : res.size = out.size
  frame : ∀ i (hi : i < res.size), i < pos - width ∨ pos ≤ i → res[i]'hi = out[i]'(size ▸ hi)
  holds : HoldsPad res (pos - width) width n

private structure TopBPost (out res : ByteArray) (pos n : Nat) : Prop where
  size : res.size = out.size
  frame : ∀ i (hi : i < res.size), pos ≤ i → res[i]'hi = out[i]'(size ▸ hi)
  holds : HoldsPad res 0 pos n

private theorem padLoopB_spec (c : Nat) : ∀ (buf : Array UInt64) (len : Nat) (out : ByteArray)
    (pos : Nat), len < buf.size → 19 * c ≤ pos → pos ≤ out.size →
    (∀ i (hi : i < out.size), i < pos → out[i]'hi = 48) →
    PadBPost out (padLoopB buf len c (Mpn.recip chunk) out pos) pos (19 * c) (natOfWindow buf 0 len) := by
  induction c with
  | zero =>
    intro buf len out pos _ _ _ _
    rw [padLoopB, dite_eq_left rfl]
    refine ⟨rfl, fun _ _ _ => rfl, fun j hj _ => by omega⟩
  | succ c ih =>
    intro buf len out pos hs hpos hle hzero
    obtain ⟨ht1, ht2, _⟩ := trimLen_spec buf len
    rw [padLoopB, dite_eq_right (Nat.succ_ne_zero c)]
    dsimp only
    simp only [Nat.add_sub_cancel]
    by_cases h0 : trimLen buf len = 0
    · rw [dite_eq_left h0]
      refine ⟨rfl, fun _ _ _ => rfl, ?_⟩
      rw [← ht2, h0, natOfWindow_zero]
      exact holdsPad_of_zeros (fun j hj h => hzero _ h (by omega))
    · have hs' : trimLen buf len < buf.size := by omega
      rw [dite_eq_right h0, dite_eq_left hs']
      have hfast : Mpn.divRem1NFast buf chunk (Mpn.recip chunk) (trimLen buf len) hs' 0 =
          Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0 :=
        Mpn.divRem1NFast_eq_loop chunk (Mpn.recip chunk) (trimLen buf len) buf hs' 0
      obtain ⟨hsz, -, hq, hlt⟩ := divRem1NLoop_chunk_spec buf (trimLen buf len) hs'
      rw [← hfast] at hsz hq hlt
      let q := Mpn.divRem1NFast buf chunk (Mpn.recip chunk) (trimLen buf len) hs' 0
      change q.size = buf.size at hsz
      change natOfWindow q 0 (trimLen buf len) * chunk.toNat + (limbAt q (buf.size - 1)).toNat =
        natOfWindow buf 0 (trimLen buf len) at hq
      change (limbAt q (buf.size - 1)).toNat < chunk.toNat at hlt
      clear hfast
      have hqpos : 0 < (Mpn.divRem1NFast buf chunk (Mpn.recip chunk) (trimLen buf len) hs' 0).size := by
        change 0 < q.size; omega
      rw [dite_eq_left hqpos, dite_eq_left (by omega : 19 ≤ pos), dite_eq_left hle]
      have hr : q[q.size - 1]'(by omega) = limbAt q (buf.size - 1) := by
        rw [limbAt_of_lt (by omega)]; simp only [hsz]
      have hbody : ∀ (r : UInt64), r = limbAt q (buf.size - 1) →
          PadBPost out (padLoopB q (trimLen buf len) c (Mpn.recip chunk)
            (writeChunk19B out pos r (by omega) hle) (pos - 19))
            pos (19 * (c + 1)) (natOfWindow buf 0 len) := by
        intro r hrEq; subst hrEq
        have hrLt : (limbAt q (buf.size - 1)).toNat < 10 ^ 19 := by
          rw [chunk_toNat] at hlt; exact hlt
        obtain ⟨hsz1, hfr1, hhd1⟩ :=
          writeChunk19B_spec out pos (limbAt q (buf.size - 1)) (by omega) hle hrLt
        have hstep : ∀ (out1 : ByteArray) (hsz1 : out1.size = out.size)
            (hfr1 : ∀ i (hi : i < out.size), i < pos - 19 ∨ pos ≤ i →
              out1[i]'(hsz1 ▸ hi) = out[i]'hi)
            (hhd1 : HoldsPad out1 (pos - 19) 19 (limbAt q (buf.size - 1)).toNat),
            PadBPost out (padLoopB q (trimLen buf len) c (Mpn.recip chunk) out1 (pos - 19))
              pos (19 * (c + 1)) (natOfWindow buf 0 len) := by
          intro out1 hsz1 hfr1 hhd1
          have hzero1 : ∀ i (hi : i < out1.size), i < pos - 19 → out1[i]'hi = 48 := by
            intro i hi hilt
            exact (hfr1 i (hsz1 ▸ hi) (Or.inl hilt)).trans (hzero i (hsz1 ▸ hi) (by omega))
          obtain ⟨hsz2, hfr2, hhd2⟩ :=
            ih q (trimLen buf len) out1 (pos - 19) (by omega) (by omega) (by rw [hsz1]; omega) hzero1
          refine ⟨hsz2.trans hsz1, ?_, ?_⟩
          · intro i hi hout
            exact (hfr2 i hi (by omega)).trans
              (hfr1 i (by rw [← hsz1, ← hsz2]; exact hi) (by omega))
          · have hsplit : 19 * (c + 1) = 19 * c + 19 := by omega
            have hloEq : pos - (19 * c + 19) = pos - 19 - 19 * c := by omega
            have hlo2 : pos - (19 * c + 19) + 19 * c = pos - 19 := by omega
            rw [chunk_toNat] at hq
            have hdiv : natOfWindow buf 0 len / 10 ^ 19 = natOfWindow q 0 (trimLen buf len) := by
              rw [← ht2, ← hq]; omega
            have hmod : natOfWindow buf 0 len % 10 ^ 19 = (limbAt q (buf.size - 1)).toNat := by
              rw [← ht2, ← hq]; omega
            rw [hsplit]
            apply holdsPad_split
            · rw [hdiv, hloEq]; exact hhd2
            · rw [hmod, hlo2]
              exact holdsPad_congr hsz2 (fun j hj h => hfr2 _ h (Or.inr (by omega))) hhd1
        exact hstep _ hsz1 hfr1 hhd1
      exact hbody (q[q.size - 1]'(by omega)) hr

private theorem decLoopB_spec (fuel : Nat) : ∀ (buf : Array UInt64) (len : Nat) (out : ByteArray)
    (pos : Nat), len < buf.size → 20 ≤ pos → pos ≤ out.size →
    natOfWindow buf 0 len < 10 ^ (pos - 20) →
    natOfWindow buf 0 len < (10 ^ 19) ^ fuel →
    (∀ i (hi : i < out.size), i < pos → out[i]'hi = 48) →
    TopBPost out (decLoopB fuel buf len (Mpn.recip chunk) out pos) pos (natOfWindow buf 0 len) := by
  induction fuel with
  | zero =>
    intro buf len out pos _ _ _ _ hv hzero
    rw [Nat.pow_zero] at hv
    rw [decLoopB, dite_eq_left rfl, show natOfWindow buf 0 len = 0 by omega]
    exact ⟨rfl, fun _ _ _ => rfl, holdsPad_of_zeros (fun j hj h => hzero (0 + j) h (by omega))⟩
  | succ fuel ih =>
    intro buf len out pos hs hpos20 hle hbound hv hzero
    obtain ⟨ht1, ht2, ht3⟩ := trimLen_spec buf len
    rw [decLoopB, dite_eq_right (Nat.succ_ne_zero fuel)]
    dsimp only
    simp only [Nat.add_sub_cancel]
    by_cases h1 : trimLen buf len ≤ 1
    · rw [dite_eq_left h1]
      rcases (show trimLen buf len = 0 ∨ trimLen buf len = 1 by omega) with h0 | h0
      · rw [dite_eq_right (by omega : ¬ 0 < trimLen buf len)]
        rw [← ht2, h0, natOfWindow_zero]
        exact ⟨rfl, fun _ _ _ => rfl, holdsPad_of_zeros (fun j hj h => hzero (0 + j) h (by omega))⟩
      · have hb : 0 < buf.size := by omega
        rw [dite_eq_left (by omega : 0 < trimLen buf len), dite_eq_left hb,
          dite_eq_left hpos20, dite_eq_left hle]
        obtain ⟨hsz, hfr, hhd⟩ := writeWordB_spec out pos buf[0] hpos20 hle
        have hvEq : natOfWindow buf 0 len = buf[0].toNat := by
          rw [← ht2, show trimLen buf len = 0 + 1 by omega, natOfWindow_succ, natOfWindow_zero,
            Nat.mul_zero, Nat.add_zero, limbAt_of_lt hb]
        rw [hvEq]
        refine ⟨hsz, fun i hi hge => hfr i (hsz ▸ hi) (Or.inr hge), ?_⟩
        have hposSplit : (pos - 20) + 20 = pos := by omega
        have hlt20 : buf[0].toNat < 10 ^ 20 := by have := UInt64.toNat_lt buf[0]; omega
        apply holdsPad_width_eq hposSplit
        apply holdsPad_zero_prefix hlt20
        · intro j hj h
          have h' : j < (writeWordB out pos buf[0] hpos20 hle).size := by
            rw [Nat.zero_add] at h; exact h
          exact (ba_get_congr (hi := h) (hj := h') (Nat.zero_add j)).trans
            ((hfr j (hsz ▸ h') (Or.inl hj)).trans (hzero j (hsz ▸ h') (by omega)))
        · rw [Nat.zero_add]; exact hhd
    · have hs' : trimLen buf len < buf.size := by omega
      rw [dite_eq_right h1, dite_eq_left hs']
      have htop : limbAt buf (trimLen buf len - 1) ≠ 0 := by
        rcases ht3 with h | h
        · omega
        · exact h
      have hV := base_le_natOfWindow buf (trimLen buf len) (by omega) htop
      have hfast : Mpn.divRem1NFast buf chunk (Mpn.recip chunk) (trimLen buf len) hs' 0 =
          Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0 :=
        Mpn.divRem1NFast_eq_loop chunk (Mpn.recip chunk) (trimLen buf len) buf hs' 0
      obtain ⟨hsz, -, hq, hlt⟩ := divRem1NLoop_chunk_spec buf (trimLen buf len) hs'
      rw [← hfast] at hsz hq hlt
      let q := Mpn.divRem1NFast buf chunk (Mpn.recip chunk) (trimLen buf len) hs' 0
      change q.size = buf.size at hsz
      change natOfWindow q 0 (trimLen buf len) * chunk.toNat + (limbAt q (buf.size - 1)).toNat =
        natOfWindow buf 0 (trimLen buf len) at hq
      change (limbAt q (buf.size - 1)).toNat < chunk.toNat at hlt
      clear hfast
      have hqpos : 0 < (Mpn.divRem1NFast buf chunk (Mpn.recip chunk) (trimLen buf len) hs' 0).size := by
        change 0 < q.size; omega
      rw [dite_eq_left hqpos, dite_eq_left (by omega : 19 ≤ pos), dite_eq_left hle]
      have hr : q[q.size - 1]'(by omega) = limbAt q (buf.size - 1) := by
        rw [limbAt_of_lt (by omega)]; simp only [hsz]
      have hbody : ∀ (r : UInt64), r = limbAt q (buf.size - 1) →
          TopBPost out (decLoopB fuel q (trimLen buf len) (Mpn.recip chunk)
            (writeChunk19B out pos r (by omega) hle) (pos - 19))
            pos (natOfWindow buf 0 len) := by
        intro r hrEq; subst hrEq
        rw [chunk_toNat] at hq hlt
        have hQpos : 1 ≤ natOfWindow q 0 (trimLen buf len) := by omega
        have hpos39 : 39 ≤ pos := Nat.le_of_not_lt fun hlt39 => by
          have hle18 : pos - 20 ≤ 18 := by omega
          have hpow : 10 ^ (pos - 20) ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) hle18
          omega
        have hQbound : natOfWindow q 0 (trimLen buf len) < 10 ^ (pos - 19 - 20) := by
          have hpow : 10 ^ (pos - 20) = 10 ^ (pos - 19 - 20) * 10 ^ 19 := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [hpow, ← ht2, ← hq] at hbound
          omega
        have hQfuel : natOfWindow q 0 (trimLen buf len) < (10 ^ 19) ^ fuel := by
          have hv' : natOfWindow buf 0 len < (10 ^ 19) ^ fuel * 10 ^ 19 := by
            rw [← Nat.pow_succ]; exact hv
          rw [← ht2, ← hq] at hv'
          omega
        obtain ⟨hsz1, hfr1, hhd1⟩ :=
          writeChunk19B_spec out pos (limbAt q (buf.size - 1)) (by omega) hle hlt
        have hstep : ∀ (out1 : ByteArray) (hsz1 : out1.size = out.size)
            (hfr1 : ∀ i (hi : i < out.size), i < pos - 19 ∨ pos ≤ i →
              out1[i]'(hsz1 ▸ hi) = out[i]'hi)
            (hhd1 : HoldsPad out1 (pos - 19) 19 (limbAt q (buf.size - 1)).toNat),
            TopBPost out (decLoopB fuel q (trimLen buf len) (Mpn.recip chunk) out1 (pos - 19))
              pos (natOfWindow buf 0 len) := by
          intro out1 hsz1 hfr1 hhd1
          have hzero1 : ∀ i (hi : i < out1.size), i < pos - 19 → out1[i]'hi = 48 := by
            intro i hi hilt
            exact (hfr1 i (hsz1 ▸ hi) (Or.inl hilt)).trans (hzero i (hsz1 ▸ hi) (by omega))
          obtain ⟨hsz2, hfr2, hhd2⟩ :=
            ih q (trimLen buf len) out1 (pos - 19) (by omega) (by omega) (by rw [hsz1]; omega) hQbound hQfuel hzero1
          refine ⟨hsz2.trans hsz1, ?_, ?_⟩
          · intro i hi hge
            exact (hfr2 i hi (by omega)).trans
              (hfr1 i (by rw [← hsz1, ← hsz2]; exact hi) (Or.inr hge))
          · have hposSplit : (pos - 19) + 19 = pos := by omega
            have hdiv : natOfWindow buf 0 len / 10 ^ 19 = natOfWindow q 0 (trimLen buf len) := by
              rw [← ht2, ← hq]; omega
            have hmod : natOfWindow buf 0 len % 10 ^ 19 = (limbAt q (buf.size - 1)).toNat := by
              rw [← ht2, ← hq]; omega
            apply holdsPad_width_eq hposSplit
            apply holdsPad_split
            · rw [hdiv]; exact hhd2
            · rw [Nat.zero_add, hmod]
              exact holdsPad_congr hsz2 (fun j hj h => hfr2 _ h (by omega)) hhd1
        exact hstep _ hsz1 hfr1 hhd1
      exact hbody (q[q.size - 1]'(by omega)) hr

/-! ### Zero-copy windowed power division (`divModPow`) -/

private theorem trimWindowLen_spec (tab : Array UInt64) (off : Nat) : ∀ len : Nat,
    trimWindowLen tab off len ≤ len ∧
    natOfWindow tab off (trimWindowLen tab off len) = natOfWindow tab off len ∧
    (trimWindowLen tab off len = 0 ∨ limbAt tab (off + (trimWindowLen tab off len - 1)) ≠ 0)
  | 0 => ⟨Nat.le_refl 0, rfl, Or.inl rfl⟩
  | len + 1 => by
    obtain ⟨ih1, ih2, ih3⟩ := trimWindowLen_spec tab off len
    have hv := natOfWindow_succ_high tab off len
    by_cases h : off + len < tab.size
    · by_cases h0 : tab[off + len] = 0
      · have hz : limbAt tab (off + len) = 0 := by rw [limbAt_of_lt h]; exact h0
        rw [trimWindowLen, dite_eq_left h, ite_eq_left h0]
        refine ⟨by omega, ?_, ih3⟩
        rw [ih2, hv, hz, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]
      · rw [trimWindowLen, dite_eq_left h, ite_eq_right h0]
        refine ⟨Nat.le_refl _, rfl, Or.inr ?_⟩
        rw [Nat.add_sub_cancel, limbAt_of_lt h]
        exact h0
    · have hz : limbAt tab (off + len) = 0 := limbAt_of_le (by omega)
      rw [trimWindowLen, dite_eq_right h]
      refine ⟨by omega, ?_, ih3⟩
      rw [ih2, hv, hz, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]

private theorem takeLimbsLoop_size (src : Array UInt64) (off w : Nat) (h : off + w ≤ src.size) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat), i ≤ off + w → (off + w) - i = k →
      (takeLimbsLoop dst src i (off + w)).size = dst.size + k := by
  intro k
  induction k with
  | zero =>
    intro dst i hi hk
    rw [takeLimbsLoop, dite_eq_right (by omega), Nat.add_zero]
  | succ k ih =>
    intro dst i hi hk
    rw [takeLimbsLoop, dite_eq_left (by omega), dite_eq_left (by omega),
      ih (dst.push _) (i + 1) (by omega) (by omega), Array.size_push]
    omega

private theorem takeLimbsLoop_get (src : Array UInt64) (off w : Nat) (h : off + w ≤ src.size) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (hi : i ≤ off + w) (hk : (off + w) - i = k)
      (j : Nat) (hj : j < (takeLimbsLoop dst src i (off + w)).size),
      (takeLimbsLoop dst src i (off + w))[j]'hj =
        if hj0 : j < dst.size then dst[j]'hj0
        else src[i + (j - dst.size)]'(by
          have hs := takeLimbsLoop_size src off w h k dst i hi hk; omega) := by
  intro k
  induction k with
  | zero =>
    intro dst i hi hk j hj
    have hsz : (takeLimbsLoop dst src i (off + w)).size = dst.size := by
      have := takeLimbsLoop_size src off w h 0 dst i hi hk; omega
    have hlt : j < dst.size := by omega
    rw [dite_eq_left hlt]
    have heq : takeLimbsLoop dst src i (off + w) = dst := by
      rw [takeLimbsLoop, dite_eq_right (by omega)]
    simp only [heq]
  | succ k ih =>
    intro dst i hi hk j hj
    have hilt : i < off + w := by omega
    have his : i < src.size := by omega
    have hstep : takeLimbsLoop dst src i (off + w) =
        takeLimbsLoop (dst.push (src[i]'his)) src (i + 1) (off + w) := by
      rw [takeLimbsLoop, dite_eq_left hilt, dite_eq_left his]
    have hsz := takeLimbsLoop_size src off w h (k + 1) dst i hi hk
    have hj' : j < (takeLimbsLoop (dst.push (src[i]'his)) src (i + 1) (off + w)).size := by
      rw [← hstep]; exact hj
    have hrec := ih (dst.push (src[i]'his)) (i + 1) (by omega) (by omega) j hj'
    have hEqGet : (takeLimbsLoop dst src i (off + w))[j]'hj =
        (takeLimbsLoop (dst.push (src[i]'his)) src (i + 1) (off + w))[j]'hj' := by
      simp only [hstep]
    rw [hEqGet, hrec]
    by_cases hj0 : j < dst.size
    · rw [dite_eq_left hj0, dite_eq_left (by rw [Array.size_push]; omega), Array.getElem_push,
        dite_eq_left hj0]
    · by_cases hjeq : j = dst.size
      · rw [dite_eq_right hj0, dite_eq_left (by rw [Array.size_push]; omega), Array.getElem_push,
          dite_eq_right hj0]
        congr 1; omega
      · rw [dite_eq_right hj0, dite_eq_right (by rw [Array.size_push]; omega)]
        congr 1; rw [Array.size_push]; omega

private structure NormTrimPost (tab : Array UInt64) (off len : Nat) (a : Array UInt64)
    (hle : off + len ≤ tab.size) : Prop where
  size : a.size = trimWindowLen tab off len
  get : ∀ i (hi : i < a.size),
    a[i]'hi = tab[off + i]'(by
      have := (trimWindowLen_spec tab off len).1
      rw [size] at hi; omega)

private theorem normalize_eq_trimWindowLen (tab : Array UInt64) (off : Nat) :
    ∀ (len : Nat) (a : Array UInt64) (hle : off + len ≤ tab.size) (hsz : a.size = len),
      (∀ i (hi : i < len), a[i]'(by omega) = tab[off + i]'(by omega)) →
      NormTrimPost tab off len (normalize a) hle
  | 0, a, hle, hsz, _ => by
    have ha0 : ¬ 0 < a.size := by omega
    rw [normalize_unfold, dite_eq_right ha0]
    refine ⟨by unfold trimWindowLen; exact hsz, fun i hi => by omega⟩
  | len + 1, a, hle, hsz, hag => by
    have haPos : 0 < a.size := by omega
    have htop : a[a.size - 1]'(by omega) = tab[off + len]'(by omega) := by
      have h1 := hag len (by omega)
      have hidx : a.size - 1 = len := by omega
      simpa only [hidx] using h1
    rw [normalize_unfold, dite_eq_left haPos, htop]
    by_cases hz : tab[off + len]'(by omega) = 0
    · rw [ite_eq_left hz]
      have hrec := normalize_eq_trimWindowLen tab off len a.pop (by omega)
        (by rw [Array.size_pop]; omega) (fun i hi => by rw [Array.getElem_pop]; exact hag i (by omega))
      have htw : trimWindowLen tab off (len + 1) = trimWindowLen tab off len := by
        rw [trimWindowLen, dite_eq_left (by omega : off + len < tab.size), ite_eq_left hz]
      exact ⟨hrec.size.trans htw.symm, fun i hi => hrec.get i hi⟩
    · rw [ite_eq_right hz]
      have htw : trimWindowLen tab off (len + 1) = len + 1 := by
        rw [trimWindowLen, dite_eq_left (by omega : off + len < tab.size), ite_eq_right hz]
      exact ⟨hsz.trans htw.symm, fun i hi => hag i (by omega)⟩

private theorem getPow_limbs_eq (tab : Array UInt64) (k : Nat) (hsz : 2 ^ (k + 1) - 1 ≤ tab.size) :
    NormTrimPost tab (chunkCount k - 1) (chunkCount k) (getPow tab k).limbs (by
      have hpos := Nat.two_pow_pos k
      have hw : chunkCount k = 2 ^ k := chunkCount_eq k
      rw [hw]; rw [Nat.pow_succ] at hsz; omega) := by
  unfold getPow ofLimbs
  dsimp only
  have hpos := Nat.two_pow_pos k
  have hw : chunkCount k = 2 ^ k := chunkCount_eq k
  have hle : (chunkCount k - 1) + chunkCount k ≤ tab.size := by
    rw [hw]; rw [Nat.pow_succ] at hsz; omega
  have hE0 : (Array.emptyWithCapacity (chunkCount k) : Array UInt64).size = 0 := rfl
  have hts := takeLimbsLoop_size tab (chunkCount k - 1) (chunkCount k) hle (chunkCount k)
    (Array.emptyWithCapacity (chunkCount k)) (chunkCount k - 1) (by omega) (by omega)
  rw [hE0, Nat.zero_add] at hts
  apply normalize_eq_trimWindowLen tab (chunkCount k - 1) (chunkCount k) _ hle hts
  intro i hi
  have hg := takeLimbsLoop_get tab (chunkCount k - 1) (chunkCount k) hle (chunkCount k)
    (Array.emptyWithCapacity (chunkCount k)) (chunkCount k - 1) (by omega) (by omega) i (by omega)
  rw [dite_eq_right (by rw [hE0]; omega)] at hg
  have hsub0 : i - (Array.emptyWithCapacity (chunkCount k) : Array UInt64).size = i := by
    rw [hE0, Nat.sub_zero]
  simpa only [hsub0] using hg

private theorem lshiftWindowLoop_eq (tab b : Array UInt64) (off len : Nat) (s : UInt64)
    (h : off + len ≤ tab.size) (hbsz : b.size = len)
    (hbag : ∀ i (hi : i < len), b[i]'(by omega) = tab[off + i]'(by omega)) :
    ∀ (k : Nat) (dst : Array UInt64) (i : Nat) (c : UInt64), i ≤ len → len - i = k →
      lshiftWindowLoop dst tab off len s (63 - s) h i c =
        Mpn.lshiftLoop dst b s i c
  | 0, dst, i, c, hi, hk => by
    rw [lshiftWindowLoop, dite_eq_right (by omega), Mpn.lshiftLoop, dite_eq_right (by omega)]
  | k + 1, dst, i, c, hi, hk => by
    have hilt : i < len := by omega
    have hbi : i < b.size := by omega
    rw [lshiftWindowLoop, dite_eq_left hilt, Mpn.lshiftLoop, dite_eq_left hbi, hbag i hilt]
    exact lshiftWindowLoop_eq tab b off len s h hbsz hbag k _ (i + 1) _ (by omega) (by omega)

private theorem divModCoreWindow_eq (a tab b : Array UInt64) (off len : Nat)
    (hlen : 2 ≤ len) (h : off + len ≤ tab.size) (hbsz : b.size = len)
    (hbag : ∀ i (hi : i < len), b[i]'(by omega) = tab[off + i]'(by omega)) :
    divModCoreWindow a tab off len hlen h = divModCore a b := by
  unfold divModCoreWindow
  rw [divModCore_eq_shifted a b (by omega)]
  dsimp only
  have h1 : b[b.size - 1]'(by omega) = tab[off + len - 1]'(by omega) := by
    have := hbag (len - 1) (by omega)
    have heq1 : b.size - 1 = len - 1 := by omega
    have heq2 : off + (len - 1) = off + len - 1 := by omega
    simpa only [heq1, heq2] using this
  have h2 : b[b.size - 2]'(by omega) = tab[off + len - 2]'(by omega) := by
    have := hbag (len - 2) (by omega)
    have heq1 : b.size - 2 = len - 2 := by omega
    have heq2 : off + (len - 2) = off + len - 2 := by omega
    simpa only [heq1, heq2] using this
  rw [h1, h2, hbsz]
  have hsh : lshiftWindowLoop (Array.emptyWithCapacity (len + 1)) tab off len
      (IxMP.Word.clz (tab[off + len - 1]'(by omega)))
      (63 - IxMP.Word.clz (tab[off + len - 1]'(by omega))) h 0 0 =
      Mpn.lshiftPush b (IxMP.Word.clz (tab[off + len - 1]'(by omega))) := by
    rw [Mpn.lshiftPush_eq_loop, hbsz]
    exact lshiftWindowLoop_eq tab b off len _ h hbsz hbag len _ 0 0 (Nat.zero_le _) (Nat.sub_zero _)
  rw [hsh]

private theorem divModPow_ok (x : Natural) (tab : Array UInt64) (k : Nat)
    (hok : PowTableOk (k + 1) tab) :
    (divModPow x tab k).q.toNat = x.toNat / 10 ^ (19 * 2 ^ k) ∧
    (divModPow x tab k).r.toNat = x.toNat % 10 ^ (19 * 2 ^ k) := by
  have hyNat : (getPow tab k).toNat = 10 ^ (19 * 2 ^ k) := by
    rw [toNat_getPow tab k hok.1, hok.2 k (by omega)]
  have hfastOk := divModOk_iff.mp (divModFast_ok x (getPow tab k))
  rw [hyNat] at hfastOk
  obtain ⟨hsz, hbag⟩ := getPow_limbs_eq tab k hok.1
  have hpos := Nat.two_pow_pos k
  have hw : chunkCount k = 2 ^ k := chunkCount_eq k
  have hlenLe : trimWindowLen tab (chunkCount k - 1) (chunkCount k) ≤ chunkCount k :=
    (trimWindowLen_spec tab (chunkCount k - 1) (chunkCount k)).1
  have htabLe : chunkCount k - 1 + trimWindowLen tab (chunkCount k - 1) (chunkCount k) ≤ tab.size := by
    have := hok.1; rw [Nat.pow_succ] at this; omega
  unfold divModPow
  dsimp only
  by_cases hlt : x.limbs.size < trimWindowLen tab (chunkCount k - 1) (chunkCount k)
  · rw [ite_eq_left hlt]
    have hxlt : x.toNat < (getPow tab k).toNat := by
      have h1 := x.toNat_lt
      have h2 := le_natOfLimbs_of_canonical (getPow tab k).limbs (getPow tab k).canonical (by omega)
      have hpow : (2 ^ 64) ^ x.limbs.size ≤ (2 ^ 64) ^ ((getPow tab k).limbs.size - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hyt : (getPow tab k).toNat = natOfLimbs (getPow tab k).limbs.toList := rfl
      omega
    rw [hyNat] at hxlt
    have hq0 : (ofLimbs (appendFrom (Array.emptyWithCapacity 0) x.limbs x.limbs.size)).toNat = 0 := by
      rw [toNat_ofLimbs, appendFrom_unfold, dite_eq_right (Nat.lt_irrefl _)]
      rfl
    exact ⟨by rw [hq0, Nat.div_eq_of_lt hxlt], (Nat.mod_eq_of_lt hxlt).symm⟩
  · rw [ite_eq_right hlt]
    by_cases hbz : trimWindowLen tab (chunkCount k - 1) (chunkCount k) < bzThreshold
    · rw [ite_eq_left hbz]
      by_cases h2 : 2 ≤ trimWindowLen tab (chunkCount k - 1) (chunkCount k)
      · rw [dite_eq_left h2, dite_eq_left htabLe]
        by_cases hx2 : x.limbs.size = 2
        · rw [ite_eq_left hx2]
          have hsch : divModFast x (getPow tab k) = ⟨div22 x (getPow tab k), mod22 x (getPow tab k)⟩ := by
            unfold divModFast
            have hc : ((getPow tab k).limbs.size < bzThreshold ||
                x.limbs.size < (getPow tab k).limbs.size + bzMinQ || (getPow tab k).limbs.size < 4) = true := by
              rw [hsz]; simp [hbz]
            rw [ite_eq_left hc]
            unfold divModSchool
            rw [dite_eq_right (by omega), dite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left hx2]
          rw [← hsch]; exact hfastOk
        · rw [ite_eq_right hx2]
          have hsch : divModFast x (getPow tab k) =
              ⟨ofLimbs (appendFrom (Array.emptyWithCapacity
                  (x.limbs.size + 1 - trimWindowLen tab (chunkCount k - 1) (chunkCount k)))
                (divModCoreWindow x.limbs tab (chunkCount k - 1)
                  (trimWindowLen tab (chunkCount k - 1) (chunkCount k)) h2 htabLe)
                (trimWindowLen tab (chunkCount k - 1) (chunkCount k))),
               ofLimbs (Mpn.rshiftPush (popTo
                  (divModCoreWindow x.limbs tab (chunkCount k - 1)
                    (trimWindowLen tab (chunkCount k - 1) (chunkCount k)) h2 htabLe)
                  (trimWindowLen tab (chunkCount k - 1) (chunkCount k)))
                (IxMP.Word.clz (tab[chunkCount k - 1 +
                  trimWindowLen tab (chunkCount k - 1) (chunkCount k) - 1]'(by omega))))⟩ := by
            unfold divModFast
            have hc : ((getPow tab k).limbs.size < bzThreshold ||
                x.limbs.size < (getPow tab k).limbs.size + bzMinQ || (getPow tab k).limbs.size < 4) = true := by
              rw [hsz]; simp [hbz]
            rw [ite_eq_left hc]
            unfold divModSchool
            rw [dite_eq_right (by omega), dite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right hx2]
            dsimp only
            have hcore := divModCoreWindow_eq x.limbs tab (getPow tab k).limbs (chunkCount k - 1)
              (trimWindowLen tab (chunkCount k - 1) (chunkCount k)) h2 htabLe hsz
              (fun i hi => hbag i (by omega))
            have htop : (getPow tab k).limbs[(getPow tab k).limbs.size - 1]'(by omega) =
                tab[chunkCount k - 1 + trimWindowLen tab (chunkCount k - 1) (chunkCount k) - 1]'(by omega) := by
              have h1 := hbag ((getPow tab k).limbs.size - 1) (by omega)
              have hidx : chunkCount k - 1 + ((getPow tab k).limbs.size - 1) =
                  chunkCount k - 1 + trimWindowLen tab (chunkCount k - 1) (chunkCount k) - 1 := by omega
              simpa only [hidx] using h1
            rw [hcore, htop, hsz]
            congr 2
            apply Array.ext'
            rw [Array.toList_extract, List.extract_eq_take_drop,
              List.take_of_length_le (by rw [List.length_drop, Array.length_toList]; omega),
              toList_appendFrom _ _ _ _ rfl]
            rfl
          rw [← hsch]; exact hfastOk
      · rw [dite_eq_right h2]; exact hfastOk
    · rw [ite_eq_right hbz]; exact hfastOk

private theorem decPadB_spec (k : Nat) : ∀ (tab : Array UInt64) (x : Natural) (out : ByteArray)
    (pos : Nat), PowTableOk k tab → 19 * 2 ^ k ≤ pos → pos ≤ out.size →
    (∀ i (hi : i < out.size), i < pos → out[i]'hi = 48) →
    PadBPost out (decPadB k tab (Mpn.recip chunk) x out pos) pos (19 * 2 ^ k) x.toNat := by
  induction k with
  | zero =>
    intro tab x out pos _ hpos hle hzero
    rw [decPadB, ite_eq_left rfl, Nat.pow_zero, Nat.mul_one]
    have h := padLoopB_spec 1 (x.limbs.push 0) x.limbs.size out pos
      (by rw [Array.size_push]; omega) (by omega) hle hzero
    rw [Nat.mul_one, window_push_zero] at h
    exact h
  | succ k ih =>
    intro tab x out pos hok hpos hle hzero
    rw [decPadB, ite_eq_right (Nat.succ_ne_zero k)]
    by_cases hb : k + 1 ≤ decPadBase
    · rw [ite_eq_left hb]
      have h := padLoopB_spec (chunkCount (k + 1)) (x.limbs.push 0) x.limbs.size out pos
        (by rw [Array.size_push]; omega) (by rw [chunkCount_eq]; exact hpos) hle hzero
      rw [window_push_zero] at h
      have hcc := chunkCount_eq (k + 1)
      exact hcc ▸ h
    · rw [ite_eq_right hb]
      dsimp only
      simp only [Nat.add_sub_cancel]
      have hok' : PowTableOk k tab := powTableOk_mono (by omega) hok
      obtain ⟨hq, hr⟩ := divModPow_ok x tab k hok
      have hsplit : 19 * 2 ^ (k + 1) = 19 * 2 ^ k + 19 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have hhalf : 19 * chunkCount k = 19 * 2 ^ k := by rw [chunkCount_eq]
      obtain ⟨hsz1, hfr1, hhd1⟩ :=
        ih tab (divModPow x tab k).r out pos hok' (by omega) hle hzero
      generalize hout1 : decPadB k tab (Mpn.recip chunk) (divModPow x tab k).r out pos = out1
        at hsz1 hfr1 hhd1 ⊢
      by_cases hq0 : (divModPow x tab k).q.limbs.size = 0
      · rw [ite_eq_left hq0]
        have hqNat0 : x.toNat / 10 ^ (19 * 2 ^ k) = 0 := by
          rw [← hq]; unfold toNat; rw [natOfLimbs_toList, hq0, natOfWindow_zero]
        refine ⟨hsz1, fun i hi hout => hfr1 i hi (by omega), ?_⟩
        rw [hsplit]
        apply holdsPad_split
        · rw [hqNat0]
          apply holdsPad_of_zeros
          intro j hj h
          rw [hfr1 _ h (Or.inl (by omega)), hzero _ (hsz1 ▸ h) (by omega)]
        · have hlo : pos - (19 * 2 ^ k + 19 * 2 ^ k) + 19 * 2 ^ k = pos - 19 * 2 ^ k := by omega
          rw [hlo, ← hr]; exact hhd1
      · rw [ite_eq_right hq0]
        have hzero1 : ∀ i (hi : i < out1.size), i < pos - 19 * chunkCount k → out1[i]'hi = 48 := by
          intro i hi hilt
          rw [hfr1 i hi (Or.inl (by omega)), hzero i (hsz1 ▸ hi) (by omega)]
        obtain ⟨hsz2, hfr2, hhd2⟩ :=
          ih tab (divModPow x tab k).q out1 (pos - 19 * chunkCount k) hok' (by omega) (by omega) hzero1
        refine ⟨hsz2.trans hsz1, ?_, ?_⟩
        · intro i hi hout
          rw [hfr2 i hi (by omega), hfr1 i (hsz2 ▸ hi) (by omega)]
        · rw [hsplit]
          apply holdsPad_split
          · have hlo : pos - (19 * 2 ^ k + 19 * 2 ^ k) = pos - 19 * chunkCount k - 19 * 2 ^ k := by omega
            rw [hlo, ← hq]; exact hhd2
          · have hlo : pos - (19 * 2 ^ k + 19 * 2 ^ k) + 19 * 2 ^ k = pos - 19 * 2 ^ k := by omega
            rw [hlo, ← hr]
            exact holdsPad_congr hsz2 (fun j hj h => hfr2 _ h (Or.inr (by omega))) hhd1

private theorem decLoopB_fuel_bound (x : Natural) :
    x.toNat < (10 ^ 19) ^ (2 * x.limbs.size + 2) := by
  have h1 := x.toNat_lt
  have h2 : (2 ^ 64) ^ x.limbs.size ≤ (10 ^ 19) ^ (2 * x.limbs.size + 2) :=
    calc (2 ^ 64) ^ x.limbs.size
      _ ≤ ((10 ^ 19) ^ 2) ^ x.limbs.size := Nat.pow_le_pow_left (by decide) x.limbs.size
      _ = (10 ^ 19) ^ (2 * x.limbs.size) := by rw [← Nat.pow_mul]
      _ ≤ (10 ^ 19) ^ (2 * x.limbs.size + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem decTopB_spec (k : Nat) : ∀ (tab : Array UInt64) (x : Natural) (out : ByteArray)
    (pos : Nat), PowTableOk k tab → 20 ≤ pos → pos ≤ out.size → x.toNat < 10 ^ (pos - 20) →
    (∀ i (hi : i < out.size), i < pos → out[i]'hi = 48) →
    TopBPost out (decTopB k tab (Mpn.recip chunk) x out pos) pos x.toNat := by
  induction k with
  | zero =>
    intro tab x out pos _ hpos20 hle hbound hzero
    rw [decTopB, ite_eq_left rfl]
    have h := decLoopB_spec (2 * x.limbs.size + 2) (x.limbs.push 0) x.limbs.size out pos
      (by rw [Array.size_push]; omega) hpos20 hle
      (by rw [window_push_zero]; exact hbound)
      (by rw [window_push_zero]; exact decLoopB_fuel_bound x) hzero
    rw [window_push_zero] at h
    exact h
  | succ k ih =>
    intro tab x out pos hok hpos20 hle hbound hzero
    rw [decTopB, ite_eq_right (Nat.succ_ne_zero k)]
    by_cases hb : x.limbs.size ≤ decTopBase
    · rw [ite_eq_left hb]
      have h := decLoopB_spec (2 * x.limbs.size + 2) (x.limbs.push 0) x.limbs.size out pos
        (by rw [Array.size_push]; omega) hpos20 hle
        (by rw [window_push_zero]; exact hbound)
        (by rw [window_push_zero]; exact decLoopB_fuel_bound x) hzero
      rw [window_push_zero] at h
      exact h
    · rw [ite_eq_right hb]
      dsimp only
      simp only [Nat.add_sub_cancel]
      have hok' : PowTableOk k tab := powTableOk_mono (by omega) hok
      obtain ⟨hq, hr⟩ := divModPow_ok x tab k hok
      have hdm := Nat.div_add_mod' x.toNat (10 ^ (19 * 2 ^ k))
      by_cases hq0 : (divModPow x tab k).q.limbs.size = 0
      · rw [ite_eq_left hq0]
        have hqNat0 : x.toNat / 10 ^ (19 * 2 ^ k) = 0 := by
          rw [← hq]; unfold toNat; rw [natOfLimbs_toList, hq0, natOfWindow_zero]
        have hrx : (divModPow x tab k).r.toNat = x.toNat := by
          rw [hr]; rw [hqNat0, Nat.zero_mul, Nat.zero_add] at hdm; exact hdm
        have h := ih tab (divModPow x tab k).r out pos hok' hpos20 hle (by rw [hrx]; exact hbound) hzero
        rw [hrx] at h
        exact h
      · rw [ite_eq_right hq0]
        have hqPos : 0 < x.toNat / 10 ^ (19 * 2 ^ k) := by
          rw [← hq]; exact toNat_pos_of_size _ hq0
        have hhalf : 19 * chunkCount k = 19 * 2 ^ k := by rw [chunkCount_eq]
        have hposGe : 19 * 2 ^ k + 20 ≤ pos := Nat.le_of_not_lt fun hlt => by
          have hle1 : pos - 20 ≤ 19 * 2 ^ k := by omega
          have hpow : 10 ^ (pos - 20) ≤ 10 ^ (19 * 2 ^ k) := Nat.pow_le_pow_right (by decide) hle1
          have hge : 10 ^ (19 * 2 ^ k) ≤ x.toNat := by
            have := Nat.mul_le_mul_right (10 ^ (19 * 2 ^ k)) hqPos
            rw [Nat.one_mul] at this; omega
          omega
        have hqBound : (divModPow x tab k).q.toNat < 10 ^ (pos - 19 * chunkCount k - 20) := by
          rw [hq, hhalf]
          have hpow : 10 ^ (pos - 20) = 10 ^ (pos - 19 * 2 ^ k - 20) * 10 ^ (19 * 2 ^ k) := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [hpow] at hbound
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hbound)
        obtain ⟨hsz1, hfr1, hhd1⟩ :=
          decPadB_spec k tab (divModPow x tab k).r out pos hok' (by omega) hle hzero
        let out1 := decPadB k tab (Mpn.recip chunk) (divModPow x tab k).r out pos
        have hout1Sz : out1.size = out.size := hsz1
        have hzero1 : ∀ i (hi : i < out1.size), i < pos - 19 * chunkCount k → out1[i]'hi = 48 := by
          intro i hi hilt
          exact (hfr1 i hi (Or.inl (by omega))).trans (hzero i (hsz1 ▸ hi) (by omega))
        obtain ⟨hsz2, hfr2, hhd2⟩ :=
          ih tab (divModPow x tab k).q out1 (pos - 19 * chunkCount k) hok' (by omega)
            (by rw [hout1Sz]; omega) hqBound hzero1
        refine ⟨hsz2.trans hsz1, ?_, ?_⟩
        · intro i hi hge
          exact (hfr2 i hi (by omega)).trans (hfr1 i (hsz2 ▸ hi) (Or.inr hge))
        · have hposSplit : (pos - 19 * chunkCount k) + 19 * 2 ^ k = pos := by omega
          apply holdsPad_width_eq hposSplit
          apply holdsPad_split
          · rw [← hq]; exact hhd2
          · have hloEq : 0 + (pos - 19 * chunkCount k) = pos - 19 * 2 ^ k := by omega
            rw [hloEq, ← hr]
            exact holdsPad_congr hsz2 (fun j hj h => hfr2 _ h (by omega)) hhd1

/-! ### Bridging `HoldsPad` + `skipZeros` to `Nat.toDigits 10` and `String.ofByteArray` -/

private theorem ba_size_of_toList_lt {b : ByteArray} {i : Nat} (h : i < b.data.toList.length) :
    i < b.size := by
  cases b; exact h

private theorem ba_toList_get (b : ByteArray) (i : Nat) (h1 : i < b.data.toList.length)
    (h2 : i < b.size) : b.data.toList[i]'h1 = b[i]'h2 := by
  cases b; rfl

private theorem digitChar_toUInt8 (d : Nat) (hd : d < 10) :
    (Nat.digitChar d).val.toUInt8 = UInt8.ofNat (48 + d) := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | n + 10 => omega

private theorem digitChar_val_lt_128 (d : Nat) (hd : d < 10) : (Nat.digitChar d).val.toNat < 128 := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | n + 10 => omega

private theorem padDigitsNat_length : ∀ (k n : Nat), (padDigitsNat k n).length = k
  | 0, _ => rfl
  | k + 1, n => by rw [padDigitsNat, List.length_append, padDigitsNat_length k, List.length_singleton]

private theorem padDigitsNat_getElem : ∀ (k n j : Nat) (hj : j < (padDigitsNat k n).length),
    (padDigitsNat k n)[j]'hj = Nat.digitChar ((n / 10 ^ (k - 1 - j)) % 10)
  | 0, _, j, hj => by rw [padDigitsNat_length] at hj; omega
  | k + 1, n, j, hj => by
    rw [padDigitsNat_length] at hj
    simp only [padDigitsNat]
    by_cases hjk : j < k
    · rw [List.getElem_append_left (by rw [padDigitsNat_length]; exact hjk),
        padDigitsNat_getElem k (n / 10) j (by rw [padDigitsNat_length]; exact hjk),
        Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      have hexp : (k - 1 - j).succ = k + 1 - 1 - j := by omega
      rw [hexp]
    · have hjeq : j = k := by omega
      subst hjeq
      rw [List.getElem_append_right (by rw [padDigitsNat_length]; omega)]
      simp [padDigitsNat_length]

private theorem padDigitsNat_zero_eq_replicate : ∀ k, padDigitsNat k 0 = List.replicate k '0'
  | 0 => rfl
  | k + 1 => by
    rw [padDigitsNat, Nat.zero_div, Nat.zero_mod, padDigitsNat_zero_eq_replicate k,
      show Nat.digitChar 0 = '0' from rfl, List.replicate_succ']

private theorem toDigits_all_ascii (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, c.val.toNat < 128 := by
  by_cases h : n < 10
  · rw [Nat.toDigits_of_lt_base h]
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact digitChar_val_lt_128 n h
  · rw [Nat.toDigits_of_base_le (by decide) (by omega)]
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact toDigits_all_ascii (n / 10) c h1
    · simp only [List.mem_singleton] at h2
      subst h2
      exact digitChar_val_lt_128 (n % 10) (Nat.mod_lt n (by decide))
termination_by n

private theorem padDigitsNat_eq_replicate_append_toDigits (n : Nat) :
    ∀ k, 0 < n → n < 10 ^ k →
      (Nat.toDigits 10 n).length ≤ k ∧
      padDigitsNat k n = List.replicate (k - (Nat.toDigits 10 n).length) '0' ++ Nat.toDigits 10 n ∧
      ∃ c cs, Nat.toDigits 10 n = c :: cs ∧ c ≠ '0' := by
  by_cases hlt : n < 10
  · intro k hpos hltPow
    have hk1 : 1 ≤ k := Nat.le_of_not_lt fun h0 => by
      have hk0 : k = 0 := by omega
      subst hk0; rw [Nat.pow_zero] at hltPow; omega
    rw [Nat.toDigits_of_lt_base hlt]
    refine ⟨by simpa using hk1, ?_, Nat.digitChar n, [], rfl, ?_⟩
    · rw [show k = (k - 1) + 1 by omega, padDigitsNat, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt,
        padDigitsNat_zero_eq_replicate]
      simp
    · match n with
      | 0 => omega
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
      | m + 10 => omega
  · intro k hpos hltPow
    have hk1 : 1 ≤ k := Nat.le_of_not_lt fun h0 => by
      have hk0 : k = 0 := by omega
      subst hk0; rw [Nat.pow_zero] at hltPow; omega
    have hdivPos : 0 < n / 10 := by omega
    have hdivLt : n / 10 < 10 ^ (k - 1) := by
      have : 10 ^ k = 10 ^ (k - 1) * 10 :=
        calc 10 ^ k = 10 ^ ((k - 1) + 1) := by congr 1; omega
          _ = 10 ^ (k - 1) * 10 := Nat.pow_succ _ _
      omega
    obtain ⟨ihLen, ihEq, c, cs, hcons, hcne⟩ :=
      padDigitsNat_eq_replicate_append_toDigits (n / 10) (k - 1) hdivPos hdivLt
    rw [Nat.toDigits_of_base_le (by decide) (by omega)]
    refine ⟨by rw [List.length_append, List.length_singleton]; omega, ?_, c, cs ++ [Nat.digitChar (n % 10)],
      by rw [hcons]; rfl, hcne⟩
    rw [show k = (k - 1) + 1 by omega, padDigitsNat, ihEq, List.append_assoc,
      List.length_append, List.length_singleton]
    congr 2; omega
termination_by n

private theorem holdsPad_toList {out : ByteArray} {cap n : Nat} (hsz : out.size = cap)
    (hp : HoldsPad out 0 cap n) :
    out.data.toList = (padDigitsNat cap n).map (fun c => c.val.toUInt8) := by
  apply List.ext_getElem
  · rw [Array.length_toList, List.length_map, padDigitsNat_length]; exact hsz
  · intro i hi1 hi2
    have hi : i < out.size := ba_size_of_toList_lt hi1
    rw [ba_toList_get out i hi1 hi, List.getElem_map]
    have h0i : 0 + i = i := Nat.zero_add i
    have h1 := hp i (by omega) (by rw [h0i]; exact hi)
    have hget2 : out[i]'hi = out[0 + i]'(by rw [h0i]; exact hi) := by simp only [h0i]
    rw [hget2, h1, padDigitsNat_getElem cap n i _, digitChar_toUInt8 _ (Nat.mod_lt _ (by decide))]

private theorem skipZeros_eq_of_zeros {b : ByteArray} (z : Nat) (hz : z < b.size)
    (hall : ∀ i (hi : i < b.size), i < z → b[i]'hi = 48)
    (hstop : z + 1 = b.size ∨ b[z]'hz ≠ 48) :
    ∀ k i, i ≤ z → z - i = k → skipZeros b i = z
  | 0, i, hi, hk => by
    have heq : i = z := by omega
    subst heq
    rw [skipZeros]
    rcases hstop with hlast | hne
    · rw [dite_eq_right (by omega)]
    · by_cases hlt : i + 1 < b.size
      · rw [dite_eq_left hlt, ite_eq_right hne]
      · rw [dite_eq_right hlt]
  | k + 1, i, hi, hk => by
    have hlt : i + 1 < b.size := by omega
    rw [skipZeros, dite_eq_left hlt, ite_eq_left (hall i (by omega) (by omega))]
    exact skipZeros_eq_of_zeros z hz hall hstop k (i + 1) (by omega) (by omega)

private theorem extract_skipZeros_eq_toDigits {out : ByteArray} {cap n : Nat}
    (hsz : out.size = cap) (hpos : 0 < cap) (hn : n < 10 ^ cap) (hp : HoldsPad out 0 cap n) :
    (out.extract (skipZeros out 0) out.size).data.toList =
      (Nat.toDigits 10 n).map (fun c => c.val.toUInt8) := by
  have htl := holdsPad_toList hsz hp
  by_cases hn0 : n = 0
  · subst hn0
    have hskip : skipZeros out 0 = cap - 1 := by
      apply skipZeros_eq_of_zeros (cap - 1) (by omega) _ (Or.inl (by omega)) (cap - 1) 0 (by omega) (by omega)
      intro i hi _
      have h0i : 0 + i = i := Nat.zero_add i
      have h1 := hp i (by omega) (by rw [h0i]; exact hi)
      have hget2 : out[i]'hi = out[0 + i]'(by rw [h0i]; exact hi) := by simp only [h0i]
      rw [hget2, h1, Nat.zero_div, Nat.zero_mod, Nat.add_zero]
      rfl
    rw [hskip, hsz]
    apply List.ext_getElem
    · rw [Array.length_toList, show (out.extract (cap - 1) cap).data.size = (out.extract (cap - 1) cap).size from rfl,
        ByteArray.size_extract, hsz, Nat.toDigits_of_lt_base (by decide)]
      simp; omega
    · intro i hi1 hi2
      have hi0 : i = 0 := by
        rw [Nat.toDigits_of_lt_base (by decide)] at hi2; simp at hi2; omega
      subst hi0
      have hlt : 0 < (out.extract (cap - 1) cap).size := ba_size_of_toList_lt hi1
      rw [ba_toList_get _ 0 hi1 hlt, ByteArray.getElem_extract]
      have h0c : 0 + (cap - 1) = cap - 1 + 0 := by omega
      have h1 := hp (cap - 1) (by omega) (by rw [Nat.zero_add, hsz]; omega)
      have hget2 : out[cap - 1 + 0]'(by omega) = out[0 + (cap - 1)]'(by omega) := by simp only [h0c]
      rw [hget2, h1, Nat.zero_div, Nat.zero_mod, Nat.add_zero]
      simp only [Nat.toDigits_of_lt_base (by decide : 0 < 10)]
      rfl
  · obtain ⟨hlen, hpad, c, cs, hcons, hcne⟩ :=
      padDigitsNat_eq_replicate_append_toDigits n cap (by omega) hn
    let z := cap - (Nat.toDigits 10 n).length
    have hzLt : z < out.size := by
      have hlenPos : 0 < (Nat.toDigits 10 n).length := by rw [hcons]; simp
      omega
    have hbyteAt : ∀ i (hi : i < out.size),
        out[i]'hi = ((List.replicate z '0' ++ Nat.toDigits 10 n).map (fun c => c.val.toUInt8))[i]'(by
          rw [List.length_map, List.length_append, List.length_replicate]; omega) := by
      intro i hi
      have hi' : i < out.data.toList.length := by cases out; exact hi
      rw [← ba_toList_get out i hi' hi]
      simp only [htl, hpad, z]
    have hskip : skipZeros out 0 = z := by
      apply skipZeros_eq_of_zeros z hzLt _ (Or.inr _) z 0 (Nat.zero_le _) (Nat.sub_zero _)
      · intro i hi hilt
        rw [hbyteAt i hi, List.getElem_map, List.getElem_append_left (by rw [List.length_replicate]; exact hilt),
          List.getElem_replicate]
        rfl
      · rw [hbyteAt z hzLt, List.getElem_map,
          List.getElem_append_right (by rw [List.length_replicate]; omega)]
        have hz0 : z - (List.replicate z '0').length = 0 := by rw [List.length_replicate]; omega
        simp only [hz0, hcons, List.getElem_cons_zero]
        intro heq
        apply hcne
        have hcAscii : c.val.toNat < 128 := toDigits_all_ascii n c (by rw [hcons]; exact List.mem_cons_self)
        apply Char.ext; apply UInt32.toNat_inj.mp
        have h48 : (48 : UInt8).toNat = 48 := rfl
        have hEqNat := congrArg UInt8.toNat heq
        rw [UInt32.toNat_toUInt8, Nat.mod_eq_of_lt (by omega), h48] at hEqNat
        exact hEqNat
    rw [hskip, hsz]
    apply List.ext_getElem
    · rw [Array.length_toList, show (out.extract z cap).data.size = (out.extract z cap).size from rfl,
        ByteArray.size_extract, hsz, List.length_map]
      omega
    · intro i hi1 hi2
      rw [List.length_map] at hi2
      have hlt : i < (out.extract z cap).size := ba_size_of_toList_lt hi1
      rw [ba_toList_get _ i hi1 hlt, ByteArray.getElem_extract, hbyteAt (z + i) (by rw [hsz]; omega),
        List.getElem_map, List.getElem_map,
        List.getElem_append_right (by rw [List.length_replicate]; omega)]
      congr 2
      simp only [List.length_replicate, Nat.add_sub_cancel_left]

private theorem utf8EncodeChar_ascii (c : Char) (hc : c.val.toNat < 128) :
    String.utf8EncodeChar c = [c.val.toUInt8] := by
  unfold String.utf8EncodeChar
  dsimp only
  rw [ite_eq_left (by omega : c.val.toNat ≤ 127)]
  congr 1

private theorem flatMap_utf8EncodeChar_ascii : ∀ (l : List Char), (∀ c ∈ l, c.val.toNat < 128) →
    l.flatMap String.utf8EncodeChar = l.map (fun c => c.val.toUInt8)
  | [], _ => rfl
  | c :: cs, hall => by
    rw [List.flatMap_cons, utf8EncodeChar_ascii c (hall c List.mem_cons_self),
      flatMap_utf8EncodeChar_ascii cs (fun d hd => hall d (List.mem_cons_of_mem c hd))]
    rfl

private theorem list_toByteArray_eq : ∀ (ls : List UInt8), ls.toByteArray = ByteArray.mk ls.toArray := by
  intro ls
  have hloop : ∀ (l : List UInt8) (acc : ByteArray),
      List.toByteArray.loop l acc = ByteArray.mk (acc.data.toList ++ l).toArray := by
    intro l
    induction l with
    | nil => intro acc; cases acc; simp [List.toByteArray.loop]
    | cons u us ih =>
      intro acc
      rw [List.toByteArray.loop, ih (acc.push u)]
      cases acc with | mk data =>
      simp [ByteArray.push, List.append_assoc]
  unfold List.toByteArray
  rw [hloop ls ByteArray.empty]
  congr 1

private theorem utf8Encode_ascii (l : List Char) (hall : ∀ c ∈ l, c.val.toNat < 128) :
    l.utf8Encode = ByteArray.mk (l.map fun c => c.val.toUInt8).toArray := by
  rw [List.utf8Encode, flatMap_utf8EncodeChar_ascii l hall]

/-- **`toDecimalBytes x` equals `(Nat.toDigits 10 x.toNat).utf8Encode`.** -/
theorem toDecimalBytes_eq_utf8Encode (x : Natural) :
    toDecimalBytes x = (Nat.toDigits 10 x.toNat).utf8Encode := by
  rw [utf8Encode_ascii _ (toDigits_all_ascii x.toNat)]
  have hList : (toDecimalBytes x).data.toList =
      (Nat.toDigits 10 x.toNat).map (fun c => c.val.toUInt8) := by
    unfold toDecimalBytes
    by_cases h1 : x.limbs.size ≤ 1
    · rw [dite_eq_left h1]
      rcases (show x.limbs.size = 0 ∨ x.limbs.size = 1 by omega) with h0 | h0
      · rw [dite_eq_right (by omega : ¬ 0 < x.limbs.size)]
        have hx0 : x.toNat = 0 := by
          unfold toNat; rw [natOfLimbs_toList, h0, natOfWindow_zero]
        rw [hx0, Nat.toDigits_of_lt_base (by decide)]
        rfl
      · have hp : 0 < x.limbs.size := by omega
        rw [dite_eq_left hp]
        dsimp only
        have hsz0 : (fillAsciiZero 20 (ByteArray.emptyWithCapacity 20)).size = 20 := by
          rw [size_fillAsciiZero]; rfl
        obtain ⟨hszW, _, hhdW⟩ :=
          writeWordB_spec (fillAsciiZero 20 (ByteArray.emptyWithCapacity 20)) 20
            x.limbs[0] (by decide) (by rw [hsz0]; exact Nat.le_refl _)
        have hxEq : x.toNat = x.limbs[0].toNat := by
          unfold toNat
          rw [natOfLimbs_toList, show x.limbs.size = 0 + 1 by omega, natOfWindow_succ,
            natOfWindow_zero, Nat.mul_zero, Nat.add_zero, limbAt_of_lt hp]
        rw [hxEq]
        exact extract_skipZeros_eq_toDigits (hszW.trans hsz0) (by decide)
          (by have := UInt64.toNat_lt x.limbs[0]; omega) (by simpa using hhdW)
    · rw [dite_eq_right h1]
      dsimp only
      let cap := 20 * x.limbs.size + 20
      have hEmptyZ : ∀ i (hi : i < (ByteArray.emptyWithCapacity cap).size),
          (ByteArray.emptyWithCapacity cap)[i]'hi = 48 := fun i hi => by
        have : (ByteArray.emptyWithCapacity cap).size = 0 := rfl; omega
      have hsz0 : (fillAsciiZero cap (ByteArray.emptyWithCapacity cap)).size = cap := by
        rw [size_fillAsciiZero]; change 0 + cap = cap; exact Nat.zero_add cap
      have hzero0 : ∀ i (hi : i < (fillAsciiZero cap (ByteArray.emptyWithCapacity cap)).size),
          i < cap → (fillAsciiZero cap (ByteArray.emptyWithCapacity cap))[i]'hi = 48 :=
        fun i hi _ => fillAsciiZero_get cap _ hEmptyZ i hi
      have hxBound : x.toNat < 10 ^ (cap - 20) := by
        have hlt := x.toNat_lt
        have hpow : (2 ^ 64) ^ x.limbs.size ≤ 10 ^ (20 * x.limbs.size) := by
          rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) x.limbs.size
        have hcap : cap - 20 = 20 * x.limbs.size := by omega
        rw [hcap]
        omega
      have hxLtCap : x.toNat < 10 ^ cap :=
        Nat.lt_of_lt_of_le hxBound (Nat.pow_le_pow_right (by decide) (by omega))
      by_cases hb : x.limbs.size ≤ decTopBase
      · rw [ite_eq_left hb]
        have hloop := decLoopB_spec (2 * x.limbs.size + 2) (x.limbs.push 0) x.limbs.size
          (fillAsciiZero cap (ByteArray.emptyWithCapacity cap)) cap
          (by rw [Array.size_push]; omega) (by omega) (by rw [hsz0]; exact Nat.le_refl _)
          (by rw [window_push_zero]; exact hxBound)
          (by rw [window_push_zero]; exact decLoopB_fuel_bound x) hzero0
        rw [window_push_zero] at hloop
        exact extract_skipZeros_eq_toDigits (hloop.size.trans hsz0) (by omega) hxLtCap hloop.holds
      · rw [ite_eq_right hb]
        have htop := decTopB_spec (decLevel x.limbs.size 64 1 + 1)
          (buildPowTable (decLevel x.limbs.size 64 1 + 1)) x
          (fillAsciiZero cap (ByteArray.emptyWithCapacity cap)) cap
          (buildPowTable_ok _) (by omega) (by rw [hsz0]; exact Nat.le_refl _) hxBound hzero0
        exact extract_skipZeros_eq_toDigits (htop.size.trans hsz0) (by omega) hxLtCap htop.holds
  cases hb : toDecimalBytes x with
  | mk data =>
    rw [hb] at hList
    congr 1
    rw [← Array.toArray_toList (xs := data), hList]

/-- **Decimal printing is `Nat.repr`.** -/
theorem toDecimal_eq_repr (x : Natural) : toDecimal x = Nat.repr x.toNat := by
  unfold toDecimal
  change String.ofByteArray (toDecimalBytes x) (toDecimalBytes_valid x) =
    String.ofByteArray (Nat.toDigits 10 x.toNat).utf8Encode (.intro (Nat.toDigits 10 x.toNat) rfl)
  simp only [toDecimalBytes_eq_utf8Encode]

private theorem toNat_ofLimbs_single (w : UInt64) :
    (ofLimbs ((Array.emptyWithCapacity 1).push w)).toNat = w.toNat := by
  rw [toNat_ofLimbs]
  show IxMP.Spec.natOfLimbs [w] = w.toNat
  simp [IxMP.Spec.natOfLimbs_cons, IxMP.Spec.natOfLimbs_nil]

private theorem isDigit_iff_ascii (c : Char) :
    c.isDigit = (decide (48 ≤ c.toNat) && decide (c.toNat ≤ 57)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Char.isDigit_iff_toNat, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rfl

private theorem ofDecimalLoop_spec (cs : List Char) :
    ∀ (cv cp : UInt64) (cnt : Nat) (acc : Natural),
      cnt < 19 → cp.toNat = 10 ^ cnt → cv.toNat < 10 ^ cnt →
      (ofDecimalLoop cs cv cp cnt acc).map Natural.toNat =
        if cs.all Char.isDigit then
          some (Nat.ofDigitChars 10 cs (acc.toNat * 10 ^ cnt + cv.toNat))
        else none := by
  induction cs with
  | nil =>
    intro cv cp cnt acc hcnt hcp hcv
    simp only [ofDecimalLoop, List.all_nil, ↓reduceIte]
    by_cases h0 : cnt = 0
    · subst h0
      simp only [Nat.pow_zero, Nat.mul_one] at hcv ⊢
      have hv0 : cv.toNat = 0 := by omega
      simp [hv0, Nat.ofDigitChars_nil]
    · simp only [h0, ↓reduceIte, Option.map_some, toNat_add, toNat_mul, toNat_ofLimbs_single,
        hcp, Nat.ofDigitChars_nil]
  | cons c rest ih =>
    intro cv cp cnt acc hcnt hcp hcv
    simp only [ofDecimalLoop, List.all_cons]
    have h19 : 10 ^ (cnt + 1) ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 10 ^ 19 < 2 ^ 64 := by decide
    have hstepPow : 10 ^ cnt * 10 = 10 ^ (cnt + 1) := (Nat.pow_succ 10 cnt).symm
    simp only [isDigit_iff_ascii c]
    cases hd : decide (48 ≤ c.toNat) && decide (c.toNat ≤ 57)
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      have hbd : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
        simpa [Bool.and_eq_true, decide_eq_true_eq] using hd
      have hu : (UInt64.ofNat (c.toNat - 48)).toNat = c.toNat - 48 := by
        rw [UInt64.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)
      have hvN : (cv * 10 + UInt64.ofNat (c.toNat - 48)).toNat = cv.toNat * 10 + (c.toNat - 48) := by
        rw [UInt64.toNat_add, UInt64.toNat_mul, hu]
        have h10 : (10 : UInt64).toNat = 10 := rfl
        have hm1 : cv.toNat * 10 < 2 ^ 64 := by omega
        rw [h10, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt (by omega)]
      have hpN : (cp * 10).toNat = 10 ^ (cnt + 1) := by
        rw [UInt64.toNat_mul, hcp]
        have h10 : (10 : UInt64).toNat = 10 := rfl
        rw [h10, hstepPow, Nat.mod_eq_of_lt (by omega)]
      have hzero : '0'.toNat = 48 := rfl
      have haccEq : (acc.toNat * 10 ^ (cnt + 1) + (cv.toNat * 10 + (c.toNat - 48))) =
          10 * (acc.toNat * 10 ^ cnt + cv.toNat) + (c.toNat - '0'.toNat) := by
        rw [hzero, Nat.mul_add, Nat.mul_comm 10 (acc.toNat * 10 ^ cnt), Nat.mul_assoc, hstepPow,
          Nat.mul_comm 10 cv.toNat, Nat.add_assoc]
      by_cases h19eq : cnt + 1 = 19
      · simp only [h19eq, ↓reduceIte]
        rw [ih 0 1 0 _ (by decide) (by decide) (by decide)]
        simp only [toNat_add, toNat_mul, toNat_ofLimbs_single, hpN, hvN, Nat.pow_zero, Nat.mul_one,
          UInt64.toNat_zero, Nat.add_zero, Nat.ofDigitChars_cons, ← haccEq]
      · simp only [h19eq, ↓reduceIte]
        rw [ih _ _ (cnt + 1) acc (by omega) hpN (by omega), hvN, Nat.ofDigitChars_cons, ← haccEq]

/-- **`ofDecimal` is `Nat.ofDigitChars` on a non-empty string of ASCII digits**, and `none`
otherwise. -/
theorem toNat_ofDecimal (s : String) :
    (ofDecimal s).map Natural.toNat =
      if (s.toList.all Char.isDigit && !s.toList.isEmpty) then
        some (Nat.ofDigitChars 10 s.toList 0)
      else none := by
  unfold ofDecimal
  cases hs : s.toList with
  | nil => rfl
  | cons c cs =>
    simp only [List.isEmpty_cons, Bool.not_false, Bool.and_true]
    have h := ofDecimalLoop_spec (c :: cs) 0 1 0 zero (by decide) (by decide) (by decide)
    simpa [toNat_zero] using h

private theorem toDigits_all_isDigit (n : Nat) : (Nat.toDigits 10 n).all Char.isDigit = true := by
  rw [List.all_eq_true]
  by_cases h : n < 10
  · rw [Nat.toDigits_of_lt_base h]
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  · rw [Nat.toDigits_of_base_le (by decide) (by omega)]
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact List.all_eq_true.mp (toDigits_all_isDigit (n / 10)) c h1
    · simp only [List.mem_singleton] at h2
      subst h2
      have hm : n % 10 < 10 := Nat.mod_lt n (by decide)
      generalize n % 10 = d at hm
      match d with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
termination_by n

private theorem toDigits_ne_nil (n : Nat) : (!(Nat.toDigits 10 n).isEmpty) = true := by
  by_cases h : n < 10
  · rw [Nat.toDigits_of_lt_base h]; rfl
  · rw [Nat.toDigits_of_base_le (by decide) (by omega)]
    cases Nat.toDigits 10 (n / 10) <;> rfl

private theorem ofDigitChars_toDigits (n : Nat) :
    ∀ acc, Nat.ofDigitChars 10 (Nat.toDigits 10 n) acc =
      acc * 10 ^ (Nat.toDigits 10 n).length + n := by
  intro acc
  by_cases h : n < 10
  · rw [Nat.toDigits_of_lt_base h]
    simp only [Nat.ofDigitChars_cons, Nat.ofDigitChars_nil, List.length_singleton, Nat.pow_one]
    have hd : (Nat.digitChar n).toNat - '0'.toNat = n := by
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
    rw [hd, Nat.mul_comm]
  · rw [Nat.toDigits_of_base_le (by decide) (by omega), Nat.ofDigitChars_append,
      ofDigitChars_toDigits (n / 10) acc, List.length_append, List.length_singleton, Nat.pow_succ]
    simp only [Nat.ofDigitChars_cons, Nat.ofDigitChars_nil]
    have hd : (Nat.digitChar (n % 10)).toNat - '0'.toNat = n % 10 := by
      have hm : n % 10 < 10 := Nat.mod_lt n (by decide)
      generalize n % 10 = d at hm
      match d with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
    rw [hd, Nat.mul_add, Nat.mul_comm 10 (acc * _), Nat.mul_assoc]
    have hdm := Nat.div_add_mod n 10
    omega
termination_by n

/-- Parsing `toDecimal x` recovers `x`. -/
theorem ofDecimal_toDecimal (x : Natural) : ofDecimal (toDecimal x) = some x := by
  have hm := toNat_ofDecimal (toDecimal x)
  rw [toDecimal_eq_repr, Nat.repr, String.toList_ofList, toDigits_all_isDigit, toDigits_ne_nil] at hm
  simp only [Bool.and_self, ↓reduceIte, ofDigitChars_toDigits, Nat.zero_mul, Nat.zero_add] at hm
  rw [toDecimal_eq_repr, Nat.repr]
  cases hr : ofDecimal (String.ofList (Nat.toDigits 10 x.toNat)) with
  | none => rw [hr] at hm; simp at hm
  | some y =>
    rw [hr, Option.map_some, Option.some.injEq] at hm
    cases y with | mk yl yc =>
    cases x with | mk xl xc =>
    have hl : yl = xl := by
      cases yl; cases xl
      exact congrArg Array.mk (natOfLimbs_inj yc xc hm)
    subst hl
    rfl

end IxMP.Natural
