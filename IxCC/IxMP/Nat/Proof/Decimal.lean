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
  have hW := IxMP.Word.mulWide_spec x 14757395258967641293
  have hlo := UInt64.toNat_lt (IxMP.Word.mulWideLo x 14757395258967641293)
  have hhi := UInt64.toNat_lt (IxMP.Word.mulWideHi x 14757395258967641293)
  have hx := UInt64.toNat_lt x
  have hM : (14757395258967641293 : UInt64).toNat = 14757395258967641293 := rfl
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
      chunk.toNat :=
  Mpn.divRem1N_spec buf n chunk (by rw [chunk_toNat]; decide) hn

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
    · rw [dite_eq_left h1, wordDigitsFast_20_eq, ← ht2]
      rcases (show trimLen buf len = 0 ∨ trimLen buf len = 1 by omega) with h0 | h0
      · rw [dite_eq_right (show ¬ (0 < trimLen buf len) by omega), h0, natOfWindow_zero]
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
      obtain ⟨hsz, -, hq, hlt⟩ := divRem1NLoop_chunk_spec buf (trimLen buf len) hs'
      have hr : (if h : 0 < (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0).size then
            (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0)[
              (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0).size - 1]
          else 0) =
          limbAt (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0) (buf.size - 1) := by
        rw [dite_eq_left (by omega), limbAt_of_lt (by omega)]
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
      have hr : (if h : 0 < (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0).size then
            (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0)[
              (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0).size - 1]
          else 0) =
          limbAt (Mpn.divRem1NLoop buf chunk (Mpn.recip chunk) (trimLen buf len) 0) (buf.size - 1) := by
        rw [dite_eq_left (by omega), limbAt_of_lt (by omega)]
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

/-- Invariant of the descending power list `[P_{k-1}, …, P_0]`. -/
def PowListOk : Nat → PowList → Prop
  | 0, .nil => True
  | k + 1, .cons p rest => p.toNat = 10 ^ (19 * 2 ^ k) ∧ PowListOk k rest
  | _, _ => False

theorem buildPowList_ok : ∀ (m j : Nat) (cur : Natural) (acc : PowList),
    cur.toNat = 10 ^ (19 * 2 ^ j) → PowListOk j acc →
    PowListOk (j + m) (buildPowList m cur acc)
  | 0, _, _, _, _, hacc => hacc
  | m + 1, j, cur, acc, hcur, hacc => by
    rw [buildPowList]
    have hacc' : PowListOk (j + 1) (.cons cur acc) := ⟨hcur, hacc⟩
    by_cases hm : m = 0
    · rw [ite_eq_left hm, hm]
      exact hacc'
    · rw [ite_eq_right hm]
      have hsq : (sqrFast cur).toNat = 10 ^ (19 * 2 ^ (j + 1)) := by
        rw [toNat_sqrFast, hcur, ← Nat.pow_add]
        congr 1
        rw [Nat.pow_succ]
        omega
      have h := buildPowList_ok m (j + 1) (sqrFast cur) (.cons cur acc) hsq hacc'
      rw [show j + 1 + m = j + (m + 1) by omega] at h
      exact h

/-- **`decPadT` prints `19·2^k` digits** given a valid descending power list `ps`. -/
theorem decPadT_eq : ∀ (ps : PowList) (k : Nat) (x : Natural) (acc : List Char),
    PowListOk k ps →
    decPadT k ps (Mpn.recip chunk) x acc = padDigitsNat (19 * 2 ^ k) x.toNat ++ acc
  | .nil, 0, x, acc, _ => by
    rw [decPadT, padLoopV_eq _ _ _ _ (by rw [Array.size_push]; omega), window_push_zero,
      chunkCount_eq]
  | .nil, _ + 1, _, _, h => False.elim h
  | .cons _ _, 0, _, _, h => False.elim h
  | .cons p rest, k + 1, x, acc, ⟨hp, hrest⟩ => by
    rw [decPadT]
    by_cases hb : k + 1 ≤ decPadBase
    · rw [ite_eq_left hb, padLoopV_eq _ _ _ _ (by rw [Array.size_push]; omega), window_push_zero,
        chunkCount_eq]
    · rw [ite_eq_right hb]
      dsimp only
      simp only [Nat.add_sub_cancel]
      have hq := (divModOk_iff.mp (divModFast_ok x p)).1
      have hr := (divModOk_iff.mp (divModFast_ok x p)).2
      rw [decPadT_eq rest k _ _ hrest, decPadT_eq rest k _ _ hrest, ← List.append_assoc,
        hq, hr, hp]
      congr 1
      rw [show 19 * 2 ^ (k + 1) = 19 * 2 ^ k + 19 * 2 ^ k by rw [Nat.pow_succ]; omega,
        padDigitsNat_add]

/-- **`decTopT` prints the digits of `x`** given a valid descending power list `ps`. -/
theorem decTopT_eq : ∀ (ps : PowList) (k : Nat) (x : Natural) (acc : List Char),
    PowListOk k ps →
    decTopT k ps (Mpn.recip chunk) x acc = Nat.toDigits 10 x.toNat ++ acc
  | .nil, 0, x, acc, _ => by
    rw [decTopT]
    have h := decLoop_eq (x.limbs.push 0) x.limbs.size acc (by rw [Array.size_push]; omega)
    rw [decLoop, decLoopF, window_push_zero] at h
    exact h
  | .nil, _ + 1, _, _, h => False.elim h
  | .cons _ _, 0, _, _, h => False.elim h
  | .cons p rest, k + 1, x, acc, ⟨hp, hrest⟩ => by
    rw [decTopT]
    by_cases hb : x.limbs.size ≤ decTopBase
    · rw [ite_eq_left hb]
      have h := decLoop_eq (x.limbs.push 0) x.limbs.size acc (by rw [Array.size_push]; omega)
      rw [decLoop, decLoopF, window_push_zero] at h
      exact h
    · rw [ite_eq_right hb]
      dsimp only
      simp only [Nat.add_sub_cancel]
      have hq := (divModOk_iff.mp (divModFast_ok x p)).1
      have hr := (divModOk_iff.mp (divModFast_ok x p)).2
      rw [hp] at hq hr
      have hdm := Nat.div_add_mod' x.toNat (10 ^ (19 * 2 ^ k))
      have hlt : x.toNat % 10 ^ (19 * 2 ^ k) < 10 ^ (19 * 2 ^ k) :=
        Nat.mod_lt _ (Nat.pow_pos (by decide))
      by_cases h0 : (divModFast x p).q.limbs.size = 0
      · rw [ite_eq_left h0, decTopT_eq rest k _ _ hrest, hr]
        have hz : (divModFast x p).q.toNat = 0 := by
          unfold toNat
          rw [natOfLimbs_toList, h0, natOfWindow_zero]
        rw [hq] at hz
        rw [hz, Nat.zero_mul, Nat.zero_add] at hdm
        rw [hdm]
      · rw [ite_eq_right h0, decTopT_eq rest k _ _ hrest, decPadT_eq rest k _ _ hrest, hq, hr,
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
  · rw [dite_eq_left h1, wordDigitsFast_20_eq, List.append_nil]
    rcases (show x.limbs.size = 0 ∨ x.limbs.size = 1 by omega) with h0 | h0
    · rw [dite_eq_right (show ¬ 0 < x.limbs.size by omega), UInt64.toNat_zero, toNat,
        natOfLimbs_toList, h0, natOfWindow_zero]
    · have hp : 0 < x.limbs.size := by omega
      rw [dite_eq_left hp, toNat, natOfLimbs_toList,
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
      have hp0 : (ofLimbs ((Array.emptyWithCapacity 1).push chunk)).toNat = 10 ^ (19 * 2 ^ 0) := by
        rw [toNat_push1, chunk_toNat, Nat.pow_zero, Nat.mul_one]
      have hok := buildPowList_ok (decLevel x.limbs.size 64 1 + 1) 0 _ .nil hp0 trivial
      rw [Nat.zero_add] at hok
      rw [decTopT_eq _ _ _ _ hok, List.append_nil]

/-- **Decimal printing is `Nat.repr`.** -/
theorem toDecimal_eq_repr (x : Natural) : toDecimal x = Nat.repr x.toNat := by
  unfold toDecimal
  rw [toDecimalChars_eq]
  rfl

end IxMP.Natural
