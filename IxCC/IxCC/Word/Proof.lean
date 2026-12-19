import IxCC.Word.Ops

/-!
# Mathematical Specifications & Soundness Lemmas for `IxCC.Word`

Proves complete algebraic and bit-level meaning lemmas for every operation in
`IxCC.Word.Ops` with zero `sorry` and standard axioms only.
-/

namespace IxCC.Word

private theorem uint64_toNat_ofNat (n : Nat) : (UInt64.ofNat n).toNat = n % 2 ^ 64 := rfl
private theorem uint32_toNat_ofNat (n : Nat) : (UInt32.ofNat n).toNat = n % 2 ^ 32 := rfl
private theorem bv_getLsbD_eq_testBit {w : Nat} (x : BitVec w) (i : Nat) :
    x.getLsbD i = x.toNat.testBit i := rfl
private theorem bv_getLsbD_ge {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [bv_getLsbD_eq_testBit, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi)
  rw [Nat.div_eq_of_lt hlt]
  rfl

/-! ## Widening Multiplication -/

theorem mulHi64_spec (a b : UInt64) :
    (mulHi64 a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold mulHi64
  rw [uint64_toNat_ofNat]
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt
  have hprod : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha hb
  have hdiv : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 := by
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mpr hprod
  exact Nat.mod_eq_of_lt hdiv

theorem mul128_spec (a b : UInt64) :
    (mul128 a b).1.toNat + 2 ^ 64 * (mul128 a b).2.toNat = a.toNat * b.toNat := by
  unfold mul128
  dsimp only
  rw [UInt64.toNat_mul, mulHi64_spec]
  exact Nat.mod_add_div (a.toNat * b.toNat) (2 ^ 64)

theorem mulHi32_spec (a b : UInt32) :
    (mulHi32 a b).toNat = (a.toNat * b.toNat) / 2 ^ 32 := by
  unfold mulHi32
  rw [uint32_toNat_ofNat]
  have ha : a.toNat < 2 ^ 32 := a.toNat_lt
  have hb : b.toNat < 2 ^ 32 := b.toNat_lt
  have hprod : a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt ha hb
  have hdiv : (a.toNat * b.toNat) / 2 ^ 32 < 2 ^ 32 := by
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)).mpr hprod
  exact Nat.mod_eq_of_lt hdiv

theorem mul64_spec (a b : UInt32) :
    (mul64 a b).1.toNat + 2 ^ 32 * (mul64 a b).2.toNat = a.toNat * b.toNat := by
  unfold mul64
  dsimp only
  rw [UInt32.toNat_mul, mulHi32_spec]
  exact Nat.mod_add_div (a.toNat * b.toNat) (2 ^ 32)

/-! ## Add-with-Carry & Sub-with-Borrow -/

theorem addCarry64_spec (a b : UInt64) (carryIn : Bool) :
    (addCarry64 a b carryIn).1.toNat + (if (addCarry64 a b carryIn).2 then 2 ^ 64 else 0) =
    a.toNat + b.toNat + (if carryIn then 1 else 0) := by
  unfold addCarry64
  dsimp only
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt
  rw [uint64_toNat_ofNat]
  cases carryIn
  · by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat + 0 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, h, decide_true, decide_false] <;> omega
  · by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat + 1 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, h, decide_true, decide_false] <;> omega

theorem addCarry64_fst_eq (a b : UInt64) (carryIn : Bool) :
    (addCarry64 a b carryIn).1 = a + b + (if carryIn then 1 else 0) := by
  apply UInt64.toNat_inj.mp
  unfold addCarry64
  dsimp only
  rw [uint64_toNat_ofNat]
  cases carryIn <;> simp [UInt64.toNat_add, Nat.add_mod]

theorem subBorrow64_spec (a b : UInt64) (borrowIn : Bool) :
    (subBorrow64 a b borrowIn).1.toNat + b.toNat + (if borrowIn then 1 else 0) =
    a.toNat + (if (subBorrow64 a b borrowIn).2 then 2 ^ 64 else 0) := by
  unfold subBorrow64
  dsimp only
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt
  rw [uint64_toNat_ofNat]
  cases borrowIn
  · by_cases h : a.toNat < b.toNat + 0 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, h, decide_true, decide_false] <;> omega
  · by_cases h : a.toNat < b.toNat + 1 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, h, decide_true, decide_false] <;> omega

theorem subBorrow64_fst_eq (a b : UInt64) (borrowIn : Bool) :
    (subBorrow64 a b borrowIn).1 = a - b - (if borrowIn then 1 else 0) := by
  apply UInt64.toNat_inj.mp
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  unfold subBorrow64
  dsimp only
  rw [uint64_toNat_ofNat]
  cases borrowIn <;> simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_sub, h0, h1] <;> omega

theorem addCarry32_spec (a b : UInt32) (carryIn : Bool) :
    (addCarry32 a b carryIn).1.toNat + (if (addCarry32 a b carryIn).2 then 2 ^ 32 else 0) =
    a.toNat + b.toNat + (if carryIn then 1 else 0) := by
  unfold addCarry32
  dsimp only
  have ha : a.toNat < 2 ^ 32 := a.toNat_lt
  have hb : b.toNat < 2 ^ 32 := b.toNat_lt
  rw [uint32_toNat_ofNat]
  cases carryIn
  · by_cases h : 2 ^ 32 ≤ a.toNat + b.toNat + 0 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, h, decide_true, decide_false] <;> omega
  · by_cases h : 2 ^ 32 ≤ a.toNat + b.toNat + 1 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, h, decide_true, decide_false] <;> omega

theorem subBorrow32_spec (a b : UInt32) (borrowIn : Bool) :
    (subBorrow32 a b borrowIn).1.toNat + b.toNat + (if borrowIn then 1 else 0) =
    a.toNat + (if (subBorrow32 a b borrowIn).2 then 2 ^ 32 else 0) := by
  unfold subBorrow32
  dsimp only
  have ha : a.toNat < 2 ^ 32 := a.toNat_lt
  have hb : b.toNat < 2 ^ 32 := b.toNat_lt
  rw [uint32_toNat_ofNat]
  cases borrowIn
  · by_cases h : a.toNat < b.toNat + 0 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, h, decide_true, decide_false] <;> omega
  · by_cases h : a.toNat < b.toNat + 1 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, h, decide_true, decide_false] <;> omega

/-! ## Bit Rotations -/

private theorem bv_rotateRight_rotateLeft {w : Nat} (x : BitVec w) (r : Nat) :
    (x.rotateLeft r).rotateRight r = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateRight]
  split
  · next hlt =>
      rw [BitVec.getLsbD_rotateLeft]
      split
      · omega
      · simp [show r % w + i < w by omega, show r % w + i - r % w = i by omega]
  · next hge =>
      simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_rotateLeft]
      split
      · congr 1; omega
      · omega

private theorem bv_rotateLeft_rotateRight {w : Nat} (x : BitVec w) (r : Nat) :
    (x.rotateRight r).rotateLeft r = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateLeft]
  split
  · next hlt =>
      rw [BitVec.getLsbD_rotateRight]
      split
      · omega
      · simp [show w - r % w + i < w by omega, show w - r % w + i - (w - r % w) = i by omega]
  · next hge =>
      simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_rotateRight]
      split
      · congr 1; omega
      · omega

theorem rotl64_rotr64_inv (x k : UInt64) : rotr64 (rotl64 x k) k = x := by
  apply UInt64.toBitVec_inj.mp
  simp only [rotr64, rotl64, UInt64.toBitVec_ofBitVec]
  exact bv_rotateRight_rotateLeft x.toBitVec k.toNat

theorem rotr64_rotl64_inv (x k : UInt64) : rotl64 (rotr64 x k) k = x := by
  apply UInt64.toBitVec_inj.mp
  simp only [rotr64, rotl64, UInt64.toBitVec_ofBitVec]
  exact bv_rotateLeft_rotateRight x.toBitVec k.toNat

theorem rotl64_zero (x : UInt64) : rotl64 x 0 = x := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [rotl64, hi]

theorem rotr64_zero (x : UInt64) : rotr64 x 0 = x := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [rotr64, hi]

theorem rotl64_mod64 (x k : UInt64) : rotl64 x k = rotl64 x (k &&& 63) := by
  apply UInt64.toBitVec_inj.mp
  simp only [rotl64, UInt64.toBitVec_ofBitVec]
  have hmod : (k &&& 63).toNat = k.toNat % 64 := by
    rw [UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod k.toNat 6
  rw [hmod, BitVec.rotateLeft_mod_eq_rotateLeft]

theorem rotr64_mod64 (x k : UInt64) : rotr64 x k = rotr64 x (k &&& 63) := by
  apply UInt64.toBitVec_inj.mp
  simp only [rotr64, UInt64.toBitVec_ofBitVec]
  have hmod : (k &&& 63).toNat = k.toNat % 64 := by
    rw [UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod k.toNat 6
  rw [hmod, BitVec.rotateRight_mod_eq_rotateRight]

theorem rotl32_rotr32_inv (x k : UInt32) : rotr32 (rotl32 x k) k = x := by
  apply UInt32.toBitVec_inj.mp
  simp only [rotr32, rotl32, UInt32.toBitVec_ofBitVec]
  exact bv_rotateRight_rotateLeft x.toBitVec k.toNat

theorem rotr32_rotl32_inv (x k : UInt32) : rotl32 (rotr32 x k) k = x := by
  apply UInt32.toBitVec_inj.mp
  simp only [rotr32, rotl32, UInt32.toBitVec_ofBitVec]
  exact bv_rotateLeft_rotateRight x.toBitVec k.toNat

theorem rotl32_zero (x : UInt32) : rotl32 x 0 = x := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [rotl32, hi]

theorem rotr32_zero (x : UInt32) : rotr32 x 0 = x := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [rotr32, hi]

theorem rotl32_mod32 (x k : UInt32) : rotl32 x k = rotl32 x (k &&& 31) := by
  apply UInt32.toBitVec_inj.mp
  simp only [rotl32, UInt32.toBitVec_ofBitVec]
  have hmod : (k &&& 31).toNat = k.toNat % 32 := by
    rw [UInt32.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod k.toNat 5
  rw [hmod, BitVec.rotateLeft_mod_eq_rotateLeft]

/-! ## Byte Swaps -/

private theorem testBit_ff (j : Nat) : (0xff : Nat).testBit j = decide (j < 8) := by
  have h : (0xff : Nat) = 2 ^ 8 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]

private theorem testBit_ff_mul_pow2 (k j : Nat) :
    (0xff * 2 ^ k).testBit j = decide (k ≤ j ∧ j < k + 8) := by
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
  by_cases hle : k ≤ j
  · simp only [hle, decide_true, Bool.true_and, testBit_ff]
    by_cases hlt : j - k < 8
    · have hlt' : j < k + 8 := by omega
      simp [hlt, hlt']
    · have hlt' : ¬(j < k + 8) := by omega
      simp [hlt, hlt']
  · simp only [hle, decide_false, Bool.false_and]
    simp

private theorem mask64_getLsbD (v : UInt64) (k j : Nat) (hv : v.toNat = 0xff * 2 ^ k) :
    v.toBitVec.getLsbD j = decide (k ≤ j ∧ j < k + 8) := by
  rw [bv_getLsbD_eq_testBit, UInt64.toNat_toBitVec, hv]
  exact testBit_ff_mul_pow2 k j

private theorem mask32_getLsbD (v : UInt32) (k j : Nat) (hv : v.toNat = 0xff * 2 ^ k) :
    v.toBitVec.getLsbD j = decide (k ≤ j ∧ j < k + 8) := by
  rw [bv_getLsbD_eq_testBit, UInt32.toNat_toBitVec, hv]
  exact testBit_ff_mul_pow2 k j

private theorem lane_shl_getLsbD {w : Nat} (x m : BitVec w) (k s i : Nat)
    (hi : i < w)
    (hm : ∀ j, m.getLsbD j = decide (k ≤ j ∧ j < k + 8)) :
    ((x &&& m) <<< s).getLsbD i =
      if k + s ≤ i ∧ i < k + s + 8 then x.getLsbD (i - s) else false := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, hm]
  by_cases h : k + s ≤ i ∧ i < k + s + 8
  · have h1 : ¬(i < s) := by omega
    have h2 : k ≤ i - s ∧ i - s < k + 8 := by omega
    simp [hi, h, h1, h2]
  · simp only [h, ↓reduceIte]
    by_cases hlt : i < s
    · simp [hlt]
    · have h2 : ¬(k ≤ i - s ∧ i - s < k + 8) := by omega
      simp [hi, hlt, h2]

private theorem lane_shr_getLsbD {w : Nat} (x m : BitVec w) (k s i : Nat)
    (hs : s ≤ k)
    (hm : ∀ j, m.getLsbD j = decide (k ≤ j ∧ j < k + 8)) :
    ((x &&& m) >>> s).getLsbD i =
      if k - s ≤ i ∧ i < k - s + 8 then x.getLsbD (s + i) else false := by
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, hm]
  by_cases h : k - s ≤ i ∧ i < k - s + 8
  · have h2 : k ≤ s + i ∧ s + i < k + 8 := by omega
    simp only [h, h2, and_self, ↓reduceIte, decide_true, Bool.and_true]
  · have h2 : ¬(k ≤ s + i ∧ s + i < k + 8) := by omega
    simp only [h, ↓reduceIte, h2, decide_false, Bool.and_false]

theorem bswap16_getLsbD (x : UInt16) {i : Nat} (hi : i < 16) :
    (bswap16 x).toBitVec.getLsbD i = x.toBitVec.getLsbD ((1 - i / 8) * 8 + i % 8) := by
  unfold bswap16
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_shiftRight,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  have h8 : ((8 : UInt16).toBitVec % 16).toNat = 8 := by decide
  rw [h8]
  by_cases hlt : i < 8
  · have h3 : (1 - i / 8) * 8 + i % 8 = 8 + i := by omega
    simp [hlt, h3]
  · have h3 : (1 - i / 8) * 8 + i % 8 = i - 8 := by omega
    have hge : 16 ≤ 8 + i := by omega
    rw [bv_getLsbD_ge x.toBitVec hge, h3]
    simp [hi, hlt]

theorem bswap16_involutive (x : UInt16) : bswap16 (bswap16 x) = x := by
  apply UInt16.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : (1 - i / 8) * 8 + i % 8 < 16 := by omega
  rw [bswap16_getLsbD _ hi, bswap16_getLsbD _ h1]
  congr 1
  omega

theorem bswap32_getLsbD (x : UInt32) {i : Nat} (hi : i < 32) :
    (bswap32 x).toBitVec.getLsbD i = x.toBitVec.getLsbD ((3 - i / 8) * 8 + i % 8) := by
  unfold bswap32
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_shiftLeft,
    UInt32.toBitVec_shiftRight, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_or]
  have h8 : ((8 : UInt32).toBitVec % 32).toNat = 8 := by decide
  have h24 : ((24 : UInt32).toBitVec % 32).toNat = 24 := by decide
  rw [h8, h24]
  rw [lane_shl_getLsbD _ _ 0 24 i hi (fun j => mask32_getLsbD _ 0 j (by decide)),
      lane_shl_getLsbD _ _ 8 8 i hi (fun j => mask32_getLsbD _ 8 j (by decide)),
      lane_shr_getLsbD _ _ 16 8 i (by decide) (fun j => mask32_getLsbD _ 16 j (by decide)),
      lane_shr_getLsbD _ _ 24 24 i (by decide) (fun j => mask32_getLsbD _ 24 j (by decide))]
  have hlane : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hlane with h | h | h | h
  · rw [show (3 - i / 8) * 8 + i % 8 = 24 + i by omega]
    simp only [show ¬(0 + 24 ≤ i ∧ i < 0 + 24 + 8) by omega,
               show ¬(8 + 8 ≤ i ∧ i < 8 + 8 + 8) by omega,
               show ¬(16 - 8 ≤ i ∧ i < 16 - 8 + 8) by omega,
               show 24 - 24 ≤ i ∧ i < 24 - 24 + 8 by omega,
               and_self, ↓reduceIte, Bool.false_or]
  · rw [show (3 - i / 8) * 8 + i % 8 = 8 + i by omega]
    simp only [show ¬(0 + 24 ≤ i ∧ i < 0 + 24 + 8) by omega,
               show ¬(8 + 8 ≤ i ∧ i < 8 + 8 + 8) by omega,
               show 16 - 8 ≤ i ∧ i < 16 - 8 + 8 by omega,
               show ¬(24 - 24 ≤ i ∧ i < 24 - 24 + 8) by omega,
               and_self, ↓reduceIte, Bool.or_false, Bool.false_or]
  · rw [show (3 - i / 8) * 8 + i % 8 = i - 8 by omega]
    simp only [show ¬(0 + 24 ≤ i ∧ i < 0 + 24 + 8) by omega,
               show 8 + 8 ≤ i ∧ i < 8 + 8 + 8 by omega,
               show ¬(16 - 8 ≤ i ∧ i < 16 - 8 + 8) by omega,
               show ¬(24 - 24 ≤ i ∧ i < 24 - 24 + 8) by omega,
               and_self, ↓reduceIte, Bool.or_false, Bool.false_or]
  · rw [show (3 - i / 8) * 8 + i % 8 = i - 24 by omega]
    simp only [show 0 + 24 ≤ i ∧ i < 0 + 24 + 8 by omega,
               show ¬(8 + 8 ≤ i ∧ i < 8 + 8 + 8) by omega,
               show ¬(16 - 8 ≤ i ∧ i < 16 - 8 + 8) by omega,
               show ¬(24 - 24 ≤ i ∧ i < 24 - 24 + 8) by omega,
               and_self, ↓reduceIte, Bool.or_false]

theorem bswap32_involutive (x : UInt32) : bswap32 (bswap32 x) = x := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : (3 - i / 8) * 8 + i % 8 < 32 := by omega
  rw [bswap32_getLsbD _ hi, bswap32_getLsbD _ h1]
  congr 1
  omega

theorem bswap64_getLsbD (x : UInt64) {i : Nat} (hi : i < 64) :
    (bswap64 x).toBitVec.getLsbD i = x.toBitVec.getLsbD ((7 - i / 8) * 8 + i % 8) := by
  unfold bswap64
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_or]
  have h8  : ((8  : UInt64).toBitVec % 64).toNat = 8  := by decide
  have h24 : ((24 : UInt64).toBitVec % 64).toNat = 24 := by decide
  have h40 : ((40 : UInt64).toBitVec % 64).toNat = 40 := by decide
  have h56 : ((56 : UInt64).toBitVec % 64).toNat = 56 := by decide
  rw [h8, h24, h40, h56]
  rw [lane_shl_getLsbD _ _ 0 56 i hi (fun j => mask64_getLsbD _ 0 j (by decide)),
      lane_shl_getLsbD _ _ 8 40 i hi (fun j => mask64_getLsbD _ 8 j (by decide)),
      lane_shl_getLsbD _ _ 16 24 i hi (fun j => mask64_getLsbD _ 16 j (by decide)),
      lane_shl_getLsbD _ _ 24 8 i hi (fun j => mask64_getLsbD _ 24 j (by decide)),
      lane_shr_getLsbD _ _ 32 8 i (by decide) (fun j => mask64_getLsbD _ 32 j (by decide)),
      lane_shr_getLsbD _ _ 40 24 i (by decide) (fun j => mask64_getLsbD _ 40 j (by decide)),
      lane_shr_getLsbD _ _ 48 40 i (by decide) (fun j => mask64_getLsbD _ 48 j (by decide)),
      lane_shr_getLsbD _ _ 56 56 i (by decide) (fun j => mask64_getLsbD _ 56 j (by decide))]
  have hlane :
      i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by
    omega
  rcases hlane with h | h | h | h | h | h | h | h
  · rw [show (7 - i / 8) * 8 + i % 8 = 56 + i by omega]
    simp only [show ¬(0 + 56 ≤ i ∧ i < 0 + 56 + 8) by omega,
               show ¬(8 + 40 ≤ i ∧ i < 8 + 40 + 8) by omega,
               show ¬(16 + 24 ≤ i ∧ i < 16 + 24 + 8) by omega,
               show ¬(24 + 8 ≤ i ∧ i < 24 + 8 + 8) by omega,
               show ¬(32 - 8 ≤ i ∧ i < 32 - 8 + 8) by omega,
               show ¬(40 - 24 ≤ i ∧ i < 40 - 24 + 8) by omega,
               show ¬(48 - 40 ≤ i ∧ i < 48 - 40 + 8) by omega,
               show 56 - 56 ≤ i ∧ i < 56 - 56 + 8 by omega,
               and_self, ↓reduceIte, Bool.false_or]
  · rw [show (7 - i / 8) * 8 + i % 8 = 40 + i by omega]
    simp only [show ¬(0 + 56 ≤ i ∧ i < 0 + 56 + 8) by omega,
               show ¬(8 + 40 ≤ i ∧ i < 8 + 40 + 8) by omega,
               show ¬(16 + 24 ≤ i ∧ i < 16 + 24 + 8) by omega,
               show ¬(24 + 8 ≤ i ∧ i < 24 + 8 + 8) by omega,
               show ¬(32 - 8 ≤ i ∧ i < 32 - 8 + 8) by omega,
               show ¬(40 - 24 ≤ i ∧ i < 40 - 24 + 8) by omega,
               show 48 - 40 ≤ i ∧ i < 48 - 40 + 8 by omega,
               show ¬(56 - 56 ≤ i ∧ i < 56 - 56 + 8) by omega,
               and_self, ↓reduceIte, Bool.or_false, Bool.false_or]
  · rw [show (7 - i / 8) * 8 + i % 8 = 24 + i by omega]
    simp only [show ¬(0 + 56 ≤ i ∧ i < 0 + 56 + 8) by omega,
               show ¬(8 + 40 ≤ i ∧ i < 8 + 40 + 8) by omega,
               show ¬(16 + 24 ≤ i ∧ i < 16 + 24 + 8) by omega,
               show ¬(24 + 8 ≤ i ∧ i < 24 + 8 + 8) by omega,
               show ¬(32 - 8 ≤ i ∧ i < 32 - 8 + 8) by omega,
               show 40 - 24 ≤ i ∧ i < 40 - 24 + 8 by omega,
               show ¬(48 - 40 ≤ i ∧ i < 48 - 40 + 8) by omega,
               show ¬(56 - 56 ≤ i ∧ i < 56 - 56 + 8) by omega,
               and_self, ↓reduceIte, Bool.or_false, Bool.false_or]
  · rw [show (7 - i / 8) * 8 + i % 8 = 8 + i by omega]
    simp only [show ¬(0 + 56 ≤ i ∧ i < 0 + 56 + 8) by omega,
               show ¬(8 + 40 ≤ i ∧ i < 8 + 40 + 8) by omega,
               show ¬(16 + 24 ≤ i ∧ i < 16 + 24 + 8) by omega,
               show ¬(24 + 8 ≤ i ∧ i < 24 + 8 + 8) by omega,
               show 32 - 8 ≤ i ∧ i < 32 - 8 + 8 by omega,
               show ¬(40 - 24 ≤ i ∧ i < 40 - 24 + 8) by omega,
               show ¬(48 - 40 ≤ i ∧ i < 48 - 40 + 8) by omega,
               show ¬(56 - 56 ≤ i ∧ i < 56 - 56 + 8) by omega,
               and_self, ↓reduceIte, Bool.or_false, Bool.false_or]
  · rw [show (7 - i / 8) * 8 + i % 8 = i - 8 by omega]
    simp only [show ¬(0 + 56 ≤ i ∧ i < 0 + 56 + 8) by omega,
               show ¬(8 + 40 ≤ i ∧ i < 8 + 40 + 8) by omega,
               show ¬(16 + 24 ≤ i ∧ i < 16 + 24 + 8) by omega,
               show 24 + 8 ≤ i ∧ i < 24 + 8 + 8 by omega,
               show ¬(32 - 8 ≤ i ∧ i < 32 - 8 + 8) by omega,
               show ¬(40 - 24 ≤ i ∧ i < 40 - 24 + 8) by omega,
               show ¬(48 - 40 ≤ i ∧ i < 48 - 40 + 8) by omega,
               show ¬(56 - 56 ≤ i ∧ i < 56 - 56 + 8) by omega,
               and_self, ↓reduceIte, Bool.or_false, Bool.false_or]
  · rw [show (7 - i / 8) * 8 + i % 8 = i - 24 by omega]
    simp only [show ¬(0 + 56 ≤ i ∧ i < 0 + 56 + 8) by omega,
               show ¬(8 + 40 ≤ i ∧ i < 8 + 40 + 8) by omega,
               show 16 + 24 ≤ i ∧ i < 16 + 24 + 8 by omega,
               show ¬(24 + 8 ≤ i ∧ i < 24 + 8 + 8) by omega,
               show ¬(32 - 8 ≤ i ∧ i < 32 - 8 + 8) by omega,
               show ¬(40 - 24 ≤ i ∧ i < 40 - 24 + 8) by omega,
               show ¬(48 - 40 ≤ i ∧ i < 48 - 40 + 8) by omega,
               show ¬(56 - 56 ≤ i ∧ i < 56 - 56 + 8) by omega,
               and_self, ↓reduceIte, Bool.or_false, Bool.false_or]
  · rw [show (7 - i / 8) * 8 + i % 8 = i - 40 by omega]
    simp only [show ¬(0 + 56 ≤ i ∧ i < 0 + 56 + 8) by omega,
               show 8 + 40 ≤ i ∧ i < 8 + 40 + 8 by omega,
               show ¬(16 + 24 ≤ i ∧ i < 16 + 24 + 8) by omega,
               show ¬(24 + 8 ≤ i ∧ i < 24 + 8 + 8) by omega,
               show ¬(32 - 8 ≤ i ∧ i < 32 - 8 + 8) by omega,
               show ¬(40 - 24 ≤ i ∧ i < 40 - 24 + 8) by omega,
               show ¬(48 - 40 ≤ i ∧ i < 48 - 40 + 8) by omega,
               show ¬(56 - 56 ≤ i ∧ i < 56 - 56 + 8) by omega,
               and_self, ↓reduceIte, Bool.or_false, Bool.false_or]
  · rw [show (7 - i / 8) * 8 + i % 8 = i - 56 by omega]
    simp only [show 0 + 56 ≤ i ∧ i < 0 + 56 + 8 by omega,
               show ¬(8 + 40 ≤ i ∧ i < 8 + 40 + 8) by omega,
               show ¬(16 + 24 ≤ i ∧ i < 16 + 24 + 8) by omega,
               show ¬(24 + 8 ≤ i ∧ i < 24 + 8 + 8) by omega,
               show ¬(32 - 8 ≤ i ∧ i < 32 - 8 + 8) by omega,
               show ¬(40 - 24 ≤ i ∧ i < 40 - 24 + 8) by omega,
               show ¬(48 - 40 ≤ i ∧ i < 48 - 40 + 8) by omega,
               show ¬(56 - 56 ≤ i ∧ i < 56 - 56 + 8) by omega,
               and_self, ↓reduceIte, Bool.or_false]

theorem bswap64_involutive (x : UInt64) : bswap64 (bswap64 x) = x := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : (7 - i / 8) * 8 + i % 8 < 64 := by omega
  rw [bswap64_getLsbD _ hi, bswap64_getLsbD _ h1]
  congr 1
  omega

/-! ## Population Count -/

private theorem popcntBits_le (k x : Nat) : popcntBits k x ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      unfold popcntBits
      cases x.testBit k <;> simp <;> omega

private theorem popcntBits_zero_iff (k x : Nat) :
    popcntBits k x = 0 ↔ ∀ i < k, x.testBit i = false := by
  induction k with
  | zero => simp [popcntBits]
  | succ k ih =>
      unfold popcntBits
      constructor
      · intro h i hi
        cases htb : x.testBit k with
        | true => simp [htb] at h
        | false =>
            simp only [htb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
            by_cases hik : i = k
            · subst hik; exact htb
            · exact ih.mp h i (by omega)
      · intro hall
        have hk : x.testBit k = false := hall k (Nat.lt_succ_self k)
        simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih.mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))

private theorem popcntBits_compl_aux {k x y : Nat}
    (h : ∀ i < k, y.testBit i = !(x.testBit i)) :
    popcntBits k y + popcntBits k x = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      unfold popcntBits
      have hk := h k (Nat.lt_succ_self k)
      have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      rw [hk]
      cases x.testBit k <;> simp <;> omega

private theorem popcntBits_or_disjoint_aux {k x y : Nat}
    (hdisj : ∀ i < k, (x.testBit i && y.testBit i) = false) :
    popcntBits k (x ||| y) = popcntBits k x + popcntBits k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
      unfold popcntBits
      rw [Nat.testBit_or]
      have hk := hdisj k (Nat.lt_succ_self k)
      have ih' := ih (fun i hi => hdisj i (Nat.lt_succ_of_lt hi))
      cases hx : x.testBit k <;> cases hy : y.testBit k <;> simp_all <;> omega

private theorem nat_add_eq_or_of_and_eq_zero :
    ∀ (a b : Nat), (a &&& b) = 0 → a + b = a ||| b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
      intro b hand
      by_cases ha : a = 0
      · subst ha; simp
      · have hdiv : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
        have hbit0 : (a.testBit 0 && b.testBit 0) = false := by
          have := congrArg (fun n => n.testBit 0) hand
          simpa [Nat.testBit_and] using this
        have handDiv : (a / 2) &&& (b / 2) = 0 := by
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two, Nat.zero_testBit]
          have := congrArg (fun n => n.testBit (i + 1)) hand
          simpa [Nat.testBit_and] using this
        have hrec := ih (a / 2) hdiv (b / 2) handDiv
        have horEq : a ||| b = 2 * ((a / 2) ||| (b / 2)) + ((a % 2) ||| (b % 2)) := by
          apply Nat.eq_of_testBit_eq
          intro i
          cases i with
          | zero =>
              have hmod : (a % 2) ||| (b % 2) < 2 := by
                have ha2 : a % 2 < 2 := Nat.mod_lt a (by decide)
                have hb2 : b % 2 < 2 := Nat.mod_lt b (by decide)
                rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with h1 | h1 <;>
                  rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with h2 | h2 <;> simp [h1, h2]
              simp only [Nat.testBit_zero]
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
              have ha2 : a % 2 < 2 := Nat.mod_lt a (by decide)
              have hb2 : b % 2 < 2 := Nat.mod_lt b (by decide)
              rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with h1 | h1 <;>
                rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with h2 | h2 <;> simp [h1, h2]
          | succ i =>
              have hmod : (a % 2) ||| (b % 2) < 2 := by
                have ha2 : a % 2 < 2 := Nat.mod_lt a (by decide)
                have hb2 : b % 2 < 2 := Nat.mod_lt b (by decide)
                rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with h1 | h1 <;>
                  rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with h2 | h2 <;> simp [h1, h2]
              rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
                Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt hmod, Nat.add_zero,
                Nat.testBit_or]
        rw [horEq, ← hrec]
        have ha2 : a % 2 < 2 := Nat.mod_lt a (by decide)
        have hb2 : b % 2 < 2 := Nat.mod_lt b (by decide)
        have hnotBoth : ¬(a % 2 = 1 ∧ b % 2 = 1) := by
          intro ⟨h1, h2⟩
          simp [Nat.testBit_zero, h1, h2] at hbit0
        rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with h1 | h1 <;>
          rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with h2 | h2
        · simp [h1, h2]; omega
        · simp [h1, h2]; omega
        · simp [h1, h2]; omega
        · exact absurd ⟨h1, h2⟩ hnotBoth

theorem uint64_add_eq_or_of_and_eq_zero {x y : UInt64} (h : x &&& y = 0) :
    x + y = x ||| y := by
  apply UInt64.toNat_inj.mp
  have hand : x.toNat &&& y.toNat = 0 := by
    have := congrArg UInt64.toNat h
    simpa [UInt64.toNat_and] using this
  have hor := nat_add_eq_or_of_and_eq_zero x.toNat y.toNat hand
  have hlt : (x.toNat ||| y.toNat) < 2 ^ 64 := by
    have := (x ||| y).toNat_lt
    rwa [UInt64.toNat_or] at this
  rw [UInt64.toNat_add, UInt64.toNat_or, hor, Nat.mod_eq_of_lt hlt]

theorem uint32_add_eq_or_of_and_eq_zero {x y : UInt32} (h : x &&& y = 0) :
    x + y = x ||| y := by
  apply UInt32.toNat_inj.mp
  have hand : x.toNat &&& y.toNat = 0 := by
    have := congrArg UInt32.toNat h
    simpa [UInt32.toNat_and] using this
  have hor := nat_add_eq_or_of_and_eq_zero x.toNat y.toNat hand
  have hlt : (x.toNat ||| y.toNat) < 2 ^ 32 := by
    have := (x ||| y).toNat_lt
    rwa [UInt32.toNat_or] at this
  rw [UInt32.toNat_add, UInt32.toNat_or, hor, Nat.mod_eq_of_lt hlt]

theorem popcnt64_toNat (x : UInt64) : (popcnt64 x).toNat = popcntBits 64 x.toNat := by
  unfold popcnt64
  rw [uint64_toNat_ofNat]
  have hle := popcntBits_le 64 x.toNat
  exact Nat.mod_eq_of_lt (by omega)

theorem popcnt64_le_64 (x : UInt64) : (popcnt64 x).toNat ≤ 64 := by
  rw [popcnt64_toNat]; exact popcntBits_le 64 x.toNat

theorem popcnt64_zero_iff (x : UInt64) : popcnt64 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : popcntBits 64 x.toNat = 0 := by
      have := congrArg UInt64.toNat h
      simpa [popcnt64_toNat] using this
    have hall := (popcntBits_zero_iff 64 x.toNat).mp h0
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bv_getLsbD_eq_testBit, UInt64.toNat_toBitVec, hall i hi]
    simp
  · intro h; subst h; decide

theorem popcnt64_compl (x : UInt64) :
    (popcnt64 (~~~x)).toNat + (popcnt64 x).toNat = 64 := by
  rw [popcnt64_toNat, popcnt64_toNat]
  apply popcntBits_compl_aux
  intro i hi
  rw [← UInt64.toNat_toBitVec, ← bv_getLsbD_eq_testBit,
      ← UInt64.toNat_toBitVec, ← bv_getLsbD_eq_testBit,
      UInt64.toBitVec_not, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]

theorem popcnt64_or_disjoint {x y : UInt64} (h : x &&& y = 0) :
    popcnt64 (x ||| y) = popcnt64 x + popcnt64 y := by
  apply UInt64.toNat_inj.mp
  rw [popcnt64_toNat, UInt64.toNat_or, UInt64.toNat_add, popcnt64_toNat, popcnt64_toNat]
  have hdisj : ∀ i < 64, (x.toNat.testBit i && y.toNat.testBit i) = false := by
    intro i _
    have := congrArg (fun v => v.toNat.testBit i) h
    simpa [UInt64.toNat_and, Nat.testBit_and] using this
  rw [popcntBits_or_disjoint_aux hdisj]
  have h1 := popcntBits_le 64 x.toNat
  have h2 := popcntBits_le 64 y.toNat
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem popcnt64_add_disjoint {x y : UInt64} (h : x &&& y = 0) :
    popcnt64 (x + y) = popcnt64 x + popcnt64 y := by
  rw [uint64_add_eq_or_of_and_eq_zero h]
  exact popcnt64_or_disjoint h

theorem popcnt32_toNat (x : UInt32) : (popcnt32 x).toNat = popcntBits 32 x.toNat := by
  unfold popcnt32
  rw [uint32_toNat_ofNat]
  have hle := popcntBits_le 32 x.toNat
  exact Nat.mod_eq_of_lt (by omega)

theorem popcnt32_le_32 (x : UInt32) : (popcnt32 x).toNat ≤ 32 := by
  rw [popcnt32_toNat]; exact popcntBits_le 32 x.toNat

theorem popcnt32_zero_iff (x : UInt32) : popcnt32 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : popcntBits 32 x.toNat = 0 := by
      have := congrArg UInt32.toNat h
      simpa [popcnt32_toNat] using this
    have hall := (popcntBits_zero_iff 32 x.toNat).mp h0
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bv_getLsbD_eq_testBit, UInt32.toNat_toBitVec, hall i hi]
    simp
  · intro h; subst h; decide

theorem popcnt32_compl (x : UInt32) :
    (popcnt32 (~~~x)).toNat + (popcnt32 x).toNat = 32 := by
  rw [popcnt32_toNat, popcnt32_toNat]
  apply popcntBits_compl_aux
  intro i hi
  rw [← UInt32.toNat_toBitVec, ← bv_getLsbD_eq_testBit,
      ← UInt32.toNat_toBitVec, ← bv_getLsbD_eq_testBit,
      UInt32.toBitVec_not, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]

theorem popcnt32_add_disjoint {x y : UInt32} (h : x &&& y = 0) :
    popcnt32 (x + y) = popcnt32 x + popcnt32 y := by
  rw [uint32_add_eq_or_of_and_eq_zero h]
  apply UInt32.toNat_inj.mp
  rw [popcnt32_toNat, UInt32.toNat_or, UInt32.toNat_add, popcnt32_toNat, popcnt32_toNat]
  have hdisj : ∀ i < 32, (x.toNat.testBit i && y.toNat.testBit i) = false := by
    intro i _
    have := congrArg (fun v => v.toNat.testBit i) h
    simpa [UInt32.toNat_and, Nat.testBit_and] using this
  rw [popcntBits_or_disjoint_aux hdisj]
  have h1 := popcntBits_le 32 x.toNat
  have h2 := popcntBits_le 32 y.toNat
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-! ## Leading & Trailing Zero Counts (`clz` / `ctz`) -/

private theorem clzBits_le (k x : Nat) : clzBits k x ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      unfold clzBits
      cases x.testBit k <;> simp <;> omega

private theorem clzBits_eq_iff_zero (k x : Nat) :
    clzBits k x = k ↔ ∀ i < k, x.testBit i = false := by
  induction k with
  | zero => simp [clzBits]
  | succ k ih =>
      unfold clzBits
      constructor
      · intro h i hi
        cases htb : x.testBit k with
        | true => simp [htb] at h
        | false =>
            simp only [htb, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hik : i = k
            · subst hik; exact htb
            · exact ih.mp (by omega) i (by omega)
      · intro hall
        have hk := hall k (Nat.lt_succ_self k)
        simp only [hk, Bool.false_eq_true, ↓reduceIte]
        have := ih.mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))
        omega

private theorem clzBits_msb_true (k x : Nat) (hlt : clzBits k x < k) :
    x.testBit (k - 1 - clzBits k x) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
      unfold clzBits at hlt ⊢
      cases htb : x.testBit k with
      | true => simp [htb]
      | false =>
          simp only [htb, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
          have hsub : k + 1 - 1 - (1 + clzBits k x) = k - 1 - clzBits k x := by omega
          rw [hsub]
          exact ih (by omega)

private theorem clzBits_above_false (k x : Nat) :
    ∀ i, k - clzBits k x ≤ i → i < k → x.testBit i = false := by
  induction k with
  | zero => intro i _ hi; omega
  | succ k ih =>
      intro i hlo hhi
      unfold clzBits at hlo
      cases htb : x.testBit k with
      | true => simp [htb] at hlo; omega
      | false =>
          simp only [htb, Bool.false_eq_true, ↓reduceIte] at hlo
          by_cases hik : i = k
          · subst hik; exact htb
          · exact ih i (by omega) (by omega)

private theorem ctzBits_le (rem i x : Nat) : ctzBits rem i x ≤ rem := by
  induction rem generalizing i with
  | zero => exact Nat.le_refl 0
  | succ rem ih =>
      unfold ctzBits
      cases x.testBit i <;> simp
      have := ih (i + 1)
      omega

private theorem ctzBits_eq_rem_iff (rem i x : Nat) :
    ctzBits rem i x = rem ↔ ∀ j < rem, x.testBit (i + j) = false := by
  induction rem generalizing i with
  | zero => simp [ctzBits]
  | succ rem ih =>
      unfold ctzBits
      constructor
      · intro h j hj
        cases htb : x.testBit i with
        | true => simp [htb] at h
        | false =>
            simp only [htb, Bool.false_eq_true, ↓reduceIte] at h
            cases j with
            | zero => simpa using htb
            | succ j =>
                have := (ih (i + 1)).mp (by omega) j (by omega)
                rwa [show i + 1 + j = i + (j + 1) by omega] at this
      · intro hall
        have h0 : x.testBit i = false := by simpa using hall 0 (Nat.zero_lt_succ rem)
        simp only [h0, Bool.false_eq_true, ↓reduceIte]
        have := (ih (i + 1)).mpr (fun j hj => by
          have := hall (j + 1) (by omega)
          rwa [show i + (j + 1) = i + 1 + j by omega] at this)
        omega

private theorem ctzBits_lsb_true (rem i x : Nat) (hlt : ctzBits rem i x < rem) :
    x.testBit (i + ctzBits rem i x) = true := by
  induction rem generalizing i with
  | zero => omega
  | succ rem ih =>
      unfold ctzBits at hlt ⊢
      cases htb : x.testBit i with
      | true => simp [htb]
      | false =>
          simp only [htb, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
          have := ih (i + 1) (by omega)
          rwa [show i + 1 + ctzBits rem (i + 1) x = i + (1 + ctzBits rem (i + 1) x) by omega] at this

private theorem ctzBits_below_false (rem i x : Nat) :
    ∀ j < ctzBits rem i x, x.testBit (i + j) = false := by
  induction rem generalizing i with
  | zero => intro j hj; simp [ctzBits] at hj
  | succ rem ih =>
      intro j hj
      unfold ctzBits at hj
      cases htb : x.testBit i with
      | true => simp [htb] at hj
      | false =>
          simp only [htb, Bool.false_eq_true, ↓reduceIte] at hj
          cases j with
          | zero => simpa using htb
          | succ j =>
              have := ih (i + 1) j (by omega)
              rwa [show i + 1 + j = i + (j + 1) by omega] at this

theorem clz64_toNat (x : UInt64) : (clz64 x).toNat = clzBits 64 x.toNat := by
  unfold clz64
  rw [uint64_toNat_ofNat]
  have hle := clzBits_le 64 x.toNat
  exact Nat.mod_eq_of_lt (by omega)

theorem clz64_zero : clz64 0 = 64 := by decide

theorem clz64_le_64 (x : UInt64) : (clz64 x).toNat ≤ 64 := by
  rw [clz64_toNat]; exact clzBits_le 64 x.toNat

theorem clz64_eq_64_iff (x : UInt64) : clz64 x = 64 ↔ x = 0 := by
  constructor
  · intro h
    have h64 : clzBits 64 x.toNat = 64 := by
      have := congrArg UInt64.toNat h
      simpa [clz64_toNat] using this
    have hall := (clzBits_eq_iff_zero 64 x.toNat).mp h64
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bv_getLsbD_eq_testBit, UInt64.toNat_toBitVec, hall i hi]; simp
  · intro h; subst h; exact clz64_zero

theorem clz64_spec (x : UInt64) :
    (x = 0 → clz64 x = 64) ∧
    (x ≠ 0 →
      (clz64 x).toNat < 64 ∧
      x.toBitVec.getLsbD (63 - (clz64 x).toNat) = true ∧
      ∀ i, 63 - (clz64 x).toNat < i → i < 64 → x.toBitVec.getLsbD i = false) := by
  constructor
  · intro h; subst h; exact clz64_zero
  · intro hne
    have hle := clz64_le_64 x
    have hne64 : (clz64 x).toNat ≠ 64 := by
      intro heq
      have h64 : clz64 x = 64 := UInt64.toNat_inj.mp heq
      exact hne ((clz64_eq_64_iff x).mp h64)
    have hlt : clzBits 64 x.toNat < 64 := by rw [← clz64_toNat]; omega
    refine ⟨by rw [clz64_toNat]; exact hlt, ?_, ?_⟩
    · rw [clz64_toNat, bv_getLsbD_eq_testBit, UInt64.toNat_toBitVec]
      exact clzBits_msb_true 64 x.toNat hlt
    · intro i hlo hhi
      rw [clz64_toNat] at hlo
      rw [bv_getLsbD_eq_testBit, UInt64.toNat_toBitVec]
      exact clzBits_above_false 64 x.toNat i (by omega) hhi

theorem ctz64_toNat (x : UInt64) : (ctz64 x).toNat = ctzBits 64 0 x.toNat := by
  unfold ctz64
  rw [uint64_toNat_ofNat]
  have hle := ctzBits_le 64 0 x.toNat
  exact Nat.mod_eq_of_lt (by omega)

theorem ctz64_zero : ctz64 0 = 64 := by decide

theorem ctz64_le_64 (x : UInt64) : (ctz64 x).toNat ≤ 64 := by
  rw [ctz64_toNat]; exact ctzBits_le 64 0 x.toNat

theorem ctz64_eq_64_iff (x : UInt64) : ctz64 x = 64 ↔ x = 0 := by
  constructor
  · intro h
    have h64 : ctzBits 64 0 x.toNat = 64 := by
      have := congrArg UInt64.toNat h
      simpa [ctz64_toNat] using this
    have hall := (ctzBits_eq_rem_iff 64 0 x.toNat).mp h64
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bv_getLsbD_eq_testBit, UInt64.toNat_toBitVec]
    have := hall i hi
    simpa using this
  · intro h; subst h; exact ctz64_zero

theorem ctz64_spec (x : UInt64) :
    (x = 0 → ctz64 x = 64) ∧
    (x ≠ 0 →
      (ctz64 x).toNat < 64 ∧
      x.toBitVec.getLsbD (ctz64 x).toNat = true ∧
      ∀ j < (ctz64 x).toNat, x.toBitVec.getLsbD j = false) := by
  constructor
  · intro h; subst h; exact ctz64_zero
  · intro hne
    have hle := ctz64_le_64 x
    have hne64 : (ctz64 x).toNat ≠ 64 := by
      intro heq
      have h64 : ctz64 x = 64 := UInt64.toNat_inj.mp heq
      exact hne ((ctz64_eq_64_iff x).mp h64)
    have hlt : ctzBits 64 0 x.toNat < 64 := by rw [← ctz64_toNat]; omega
    refine ⟨by rw [ctz64_toNat]; exact hlt, ?_, ?_⟩
    · rw [ctz64_toNat, bv_getLsbD_eq_testBit, UInt64.toNat_toBitVec]
      simpa using ctzBits_lsb_true 64 0 x.toNat hlt
    · intro j hj
      rw [ctz64_toNat] at hj
      rw [bv_getLsbD_eq_testBit, UInt64.toNat_toBitVec]
      simpa using ctzBits_below_false 64 0 x.toNat j hj

private theorem pow2_64_getLsbD {k i : Nat} (hk : k < 64) (hi : i < 64) :
    (((1 : UInt64) <<< UInt64.ofNat k).toBitVec).getLsbD i = decide (i = k) := by
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft]
  have hsh : ((UInt64.ofNat k).toBitVec % 64).toNat = k := by
    rw [BitVec.toNat_umod, UInt64.toNat_toBitVec, uint64_toNat_ofNat]
    have h64 : (64 : BitVec 64).toNat = 64 := by decide
    rw [h64, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]
  rw [hsh]
  by_cases heq : i = k
  · subst heq; simp [hi]
  · by_cases hle : k ≤ i
    · have hne0 : i - k ≠ 0 := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne0
      simp only [hi, decide_true, Bool.true_and, show ¬(i < k) by omega, decide_false,
        Bool.not_false, bv_getLsbD_eq_testBit, heq, UInt64.toNat_toBitVec]
      rw [show (1 : UInt64).toNat = 1 from rfl, hm, Nat.testBit_succ]
      simp
    · simp [hle, heq]

theorem clz64_pow2 {k : Nat} (hk : k < 64) :
    (clz64 ((1 : UInt64) <<< UInt64.ofNat k)).toNat = 63 - k := by
  let x : UInt64 := (1 : UInt64) <<< UInt64.ofNat k
  have hbit : ∀ i < 64, x.toBitVec.getLsbD i = decide (i = k) := fun _ hi => pow2_64_getLsbD hk hi
  have hne : x ≠ 0 := by
    intro hz
    have := hbit k hk
    rw [hz] at this
    simp at this
  obtain ⟨hlt, hmsb, _⟩ := (clz64_spec x).2 hne
  have hm := hbit (63 - (clz64 x).toNat) (by omega)
  rw [hmsb] at hm
  have heq : 63 - (clz64 x).toNat = k := by simpa using hm.symm
  show (clz64 x).toNat = 63 - k
  omega

theorem ctz64_pow2 {k : Nat} (hk : k < 64) :
    (ctz64 ((1 : UInt64) <<< UInt64.ofNat k)).toNat = k := by
  let x : UInt64 := (1 : UInt64) <<< UInt64.ofNat k
  have hbit : ∀ i < 64, x.toBitVec.getLsbD i = decide (i = k) := fun _ hi => pow2_64_getLsbD hk hi
  have hne : x ≠ 0 := by
    intro hz
    have := hbit k hk
    rw [hz] at this
    simp at this
  obtain ⟨hlt, hlsb, _⟩ := (ctz64_spec x).2 hne
  have hm := hbit (ctz64 x).toNat hlt
  rw [hlsb] at hm
  simpa using hm.symm

theorem clz64_add_ctz64_pow2 {k : Nat} (hk : k < 64) :
    (clz64 ((1 : UInt64) <<< UInt64.ofNat k)).toNat +
    (ctz64 ((1 : UInt64) <<< UInt64.ofNat k)).toNat = 63 := by
  rw [clz64_pow2 hk, ctz64_pow2 hk]
  omega

theorem clz32_toNat (x : UInt32) : (clz32 x).toNat = clzBits 32 x.toNat := by
  unfold clz32
  rw [uint32_toNat_ofNat]
  have hle := clzBits_le 32 x.toNat
  exact Nat.mod_eq_of_lt (by omega)

theorem clz32_zero : clz32 0 = 32 := by decide

theorem clz32_spec (x : UInt32) :
    (x = 0 → clz32 x = 32) ∧
    (x ≠ 0 →
      (clz32 x).toNat < 32 ∧
      x.toBitVec.getLsbD (31 - (clz32 x).toNat) = true ∧
      ∀ i, 31 - (clz32 x).toNat < i → i < 32 → x.toBitVec.getLsbD i = false) := by
  constructor
  · intro h; subst h; exact clz32_zero
  · intro hne
    have hle : clzBits 32 x.toNat ≤ 32 := clzBits_le 32 x.toNat
    have hne32 : clzBits 32 x.toNat ≠ 32 := by
      intro h32
      have hall := (clzBits_eq_iff_zero 32 x.toNat).mp h32
      apply hne
      apply UInt32.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [bv_getLsbD_eq_testBit, UInt32.toNat_toBitVec, hall i hi]; simp
    have hlt : clzBits 32 x.toNat < 32 := by omega
    refine ⟨by rw [clz32_toNat]; exact hlt, ?_, ?_⟩
    · rw [clz32_toNat, bv_getLsbD_eq_testBit, UInt32.toNat_toBitVec]
      exact clzBits_msb_true 32 x.toNat hlt
    · intro i hlo hhi
      rw [clz32_toNat] at hlo
      rw [bv_getLsbD_eq_testBit, UInt32.toNat_toBitVec]
      exact clzBits_above_false 32 x.toNat i (by omega) hhi

theorem ctz32_toNat (x : UInt32) : (ctz32 x).toNat = ctzBits 32 0 x.toNat := by
  unfold ctz32
  rw [uint32_toNat_ofNat]
  have hle := ctzBits_le 32 0 x.toNat
  exact Nat.mod_eq_of_lt (by omega)

theorem ctz32_zero : ctz32 0 = 32 := by decide

theorem ctz32_spec (x : UInt32) :
    (x = 0 → ctz32 x = 32) ∧
    (x ≠ 0 →
      (ctz32 x).toNat < 32 ∧
      x.toBitVec.getLsbD (ctz32 x).toNat = true ∧
      ∀ j < (ctz32 x).toNat, x.toBitVec.getLsbD j = false) := by
  constructor
  · intro h; subst h; exact ctz32_zero
  · intro hne
    have hle : ctzBits 32 0 x.toNat ≤ 32 := ctzBits_le 32 0 x.toNat
    have hne32 : ctzBits 32 0 x.toNat ≠ 32 := by
      intro h32
      have hall := (ctzBits_eq_rem_iff 32 0 x.toNat).mp h32
      apply hne
      apply UInt32.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [bv_getLsbD_eq_testBit, UInt32.toNat_toBitVec]
      simpa using hall i hi
    have hlt : ctzBits 32 0 x.toNat < 32 := by omega
    refine ⟨by rw [ctz32_toNat]; exact hlt, ?_, ?_⟩
    · rw [ctz32_toNat, bv_getLsbD_eq_testBit, UInt32.toNat_toBitVec]
      simpa using ctzBits_lsb_true 32 0 x.toNat hlt
    · intro j hj
      rw [ctz32_toNat] at hj
      rw [bv_getLsbD_eq_testBit, UInt32.toNat_toBitVec]
      simpa using ctzBits_below_false 32 0 x.toNat j hj

private theorem pow2_32_getLsbD {k i : Nat} (hk : k < 32) (hi : i < 32) :
    (((1 : UInt32) <<< UInt32.ofNat k).toBitVec).getLsbD i = decide (i = k) := by
  rw [UInt32.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft]
  have hsh : ((UInt32.ofNat k).toBitVec % 32).toNat = k := by
    rw [BitVec.toNat_umod, UInt32.toNat_toBitVec, uint32_toNat_ofNat]
    have h32 : (32 : BitVec 32).toNat = 32 := by decide
    rw [h32, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt hk]
  rw [hsh]
  by_cases heq : i = k
  · subst heq; simp [hi]
  · by_cases hle : k ≤ i
    · have hne0 : i - k ≠ 0 := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne0
      simp only [hi, decide_true, Bool.true_and, show ¬(i < k) by omega, decide_false,
        Bool.not_false, bv_getLsbD_eq_testBit, heq, UInt32.toNat_toBitVec]
      rw [show (1 : UInt32).toNat = 1 from rfl, hm, Nat.testBit_succ]
      simp
    · simp [hle, heq]

theorem clz32_add_ctz32_pow2 {k : Nat} (hk : k < 32) :
    (clz32 ((1 : UInt32) <<< UInt32.ofNat k)).toNat +
    (ctz32 ((1 : UInt32) <<< UInt32.ofNat k)).toNat = 31 := by
  let x : UInt32 := (1 : UInt32) <<< UInt32.ofNat k
  have hbit : ∀ i < 32, x.toBitVec.getLsbD i = decide (i = k) := fun _ hi => pow2_32_getLsbD hk hi
  have hne : x ≠ 0 := by
    intro hz
    have := hbit k hk; rw [hz] at this; simp at this
  obtain ⟨hlt1, hmsb, _⟩ := (clz32_spec x).2 hne
  obtain ⟨hlt2, hlsb, _⟩ := (ctz32_spec x).2 hne
  have hm1 := hbit (31 - (clz32 x).toNat) (by omega); rw [hmsb] at hm1
  have hm2 := hbit (ctz32 x).toNat hlt2; rw [hlsb] at hm2
  have e1 : 31 - (clz32 x).toNat = k := by simpa using hm1.symm
  have e2 : (ctz32 x).toNat = k := by simpa using hm2.symm
  show (clz32 x).toNat + (ctz32 x).toNat = 31
  omega

/-! ## Signed Two's-Complement Division & Remainder (T-Rounding) -/

private theorem bv_mul_udiv_add_umod {w : Nat} (x y : BitVec w) :
    y * x.udiv y + x % y = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (x.udiv y).toNat = (x / y).toNat from rfl,
      BitVec.toNat_udiv, BitVec.toNat_umod,
      Nat.mod_add_mod, Nat.div_add_mod, Nat.mod_eq_of_lt x.isLt]

private theorem bv_neg_add_neg {w : Nat} (a b : BitVec w) :
    -(a + b) = -a + -b := by
  rw [BitVec.neg_add, BitVec.sub_eq_add_neg]

private theorem bv_mul_sdiv_add_srem {w : Nat} (x y : BitVec w) :
    y * x.sdiv y + x.srem y = x := by
  rw [BitVec.sdiv_eq, BitVec.srem_eq]
  cases x.msb <;> cases y.msb <;> dsimp only
  · exact bv_mul_udiv_add_umod x y
  · have h := bv_mul_udiv_add_umod x (-y)
    rw [BitVec.mul_neg, ← BitVec.neg_mul]
    exact h
  · have h := bv_mul_udiv_add_umod (-x) y
    rw [BitVec.mul_neg, ← bv_neg_add_neg, h, BitVec.neg_neg]
  · have h := bv_mul_udiv_add_umod (-x) (-y)
    rw [show y * ((-x).udiv (-y)) = -((-y) * ((-x).udiv (-y))) by
          rw [BitVec.neg_mul, BitVec.neg_neg],
        ← bv_neg_add_neg, h, BitVec.neg_neg]

theorem sdiv64_zero (a : UInt64) : sdiv64 a 0 = 0 := by
  apply UInt64.toBitVec_inj.mp
  simp [sdiv64]

theorem srem64_zero (a : UInt64) : srem64 a 0 = a := by
  apply UInt64.toBitVec_inj.mp
  simp [srem64]

theorem sdiv64_min_negOne :
    sdiv64 (0x8000000000000000 : UInt64) (0xffffffffffffffff : UInt64) =
    0x8000000000000000 := by decide

theorem srem64_min_negOne :
    srem64 (0x8000000000000000 : UInt64) (0xffffffffffffffff : UInt64) = 0 := by decide

theorem sdiv64_eq_int64_div (a b : UInt64) :
    (sdiv64 a b).toInt64 = a.toInt64 / b.toInt64 := by
  apply Int64.toBitVec_inj.mp
  simp [sdiv64, Int64.toBitVec_div]

theorem srem64_eq_int64_mod (a b : UInt64) :
    (srem64 a b).toInt64 = a.toInt64 % b.toInt64 := by
  apply Int64.toBitVec_inj.mp
  simp [srem64, Int64.toBitVec_mod]

theorem sdiv64_srem64_spec (a b : UInt64) :
    a = b * sdiv64 a b + srem64 a b ∧
    sdiv64 a 0 = 0 ∧
    sdiv64 0x8000000000000000 0xffffffffffffffff = 0x8000000000000000 := by
  refine ⟨?_, sdiv64_zero a, sdiv64_min_negOne⟩
  apply UInt64.toBitVec_inj.mp
  simp only [sdiv64, srem64, UInt64.toBitVec_add, UInt64.toBitVec_mul]
  exact (bv_mul_sdiv_add_srem a.toBitVec b.toBitVec).symm

theorem sdiv32_zero (a : UInt32) : sdiv32 a 0 = 0 := by
  apply UInt32.toBitVec_inj.mp
  simp [sdiv32]

theorem srem32_zero (a : UInt32) : srem32 a 0 = a := by
  apply UInt32.toBitVec_inj.mp
  simp [srem32]

theorem sdiv32_min_negOne :
    sdiv32 (0x80000000 : UInt32) (0xffffffff : UInt32) = 0x80000000 := by decide

theorem srem32_min_negOne :
    srem32 (0x80000000 : UInt32) (0xffffffff : UInt32) = 0 := by decide

theorem sdiv32_eq_int32_div (a b : UInt32) :
    (sdiv32 a b).toInt32 = a.toInt32 / b.toInt32 := by
  apply Int32.toBitVec_inj.mp
  simp [sdiv32, Int32.toBitVec_div]

theorem srem32_eq_int32_mod (a b : UInt32) :
    (srem32 a b).toInt32 = a.toInt32 % b.toInt32 := by
  apply Int32.toBitVec_inj.mp
  simp [srem32, Int32.toBitVec_mod]

theorem sdiv32_srem32_spec (a b : UInt32) :
    a = b * sdiv32 a b + srem32 a b ∧
    sdiv32 a 0 = 0 ∧
    sdiv32 0x80000000 0xffffffff = 0x80000000 := by
  refine ⟨?_, sdiv32_zero a, sdiv32_min_negOne⟩
  apply UInt32.toBitVec_inj.mp
  simp only [sdiv32, srem32, UInt32.toBitVec_add, UInt32.toBitVec_mul]
  exact (bv_mul_sdiv_add_srem a.toBitVec b.toBitVec).symm

/-! ## Wrapping & Saturating Arithmetic -/

theorem saturatingAdd64_spec (a b : UInt64) :
    (saturatingAdd64 a b).toNat = min (a.toNat + b.toNat) (2 ^ 64 - 1) := by
  unfold saturatingAdd64
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt
  by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat
  · simp only [h, ↓reduceIte, uint64_toNat_ofNat]
    omega
  · simp only [h, ↓reduceIte, UInt64.toNat_add]
    omega

theorem saturatingSub64_spec (a b : UInt64) :
    (saturatingSub64 a b).toNat = a.toNat - b.toNat := by
  unfold saturatingSub64
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt
  by_cases h : a < b
  · have hlt : a.toNat < b.toNat := UInt64.lt_iff_toNat_lt.mp h
    simp only [h, ↓reduceIte, UInt64.toNat_zero]
    omega
  · have hge : b.toNat ≤ a.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.mpr h
      omega
    simp only [h, ↓reduceIte, UInt64.toNat_sub]
    omega

theorem saturatingAdd32_spec (a b : UInt32) :
    (saturatingAdd32 a b).toNat = min (a.toNat + b.toNat) (2 ^ 32 - 1) := by
  unfold saturatingAdd32
  have ha : a.toNat < 2 ^ 32 := a.toNat_lt
  have hb : b.toNat < 2 ^ 32 := b.toNat_lt
  by_cases h : 2 ^ 32 ≤ a.toNat + b.toNat
  · simp only [h, ↓reduceIte, uint32_toNat_ofNat]
    omega
  · simp only [h, ↓reduceIte, UInt32.toNat_add]
    omega

theorem saturatingSub32_spec (a b : UInt32) :
    (saturatingSub32 a b).toNat = a.toNat - b.toNat := by
  unfold saturatingSub32
  have ha : a.toNat < 2 ^ 32 := a.toNat_lt
  have hb : b.toNat < 2 ^ 32 := b.toNat_lt
  by_cases h : a < b
  · have hlt : a.toNat < b.toNat := UInt32.lt_iff_toNat_lt.mp h
    simp only [h, ↓reduceIte, UInt32.toNat_zero]
    omega
  · have hge : b.toNat ≤ a.toNat := by
      have := mt UInt32.lt_iff_toNat_lt.mpr h
      omega
    simp only [h, ↓reduceIte, UInt32.toNat_sub]
    omega

end IxCC.Word
