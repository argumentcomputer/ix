module

public import IxCK.ConIx.Table
public import IxCK.Kernel.Rules.Transport

@[expose] public section

/-!
# Soundness of Epoch-Stamped Tables & Positive-Cache Weakening (`IxCK.ConIx.Verify.EpochTable`)

Machine-checked soundness proofs for Module 1 of `ConIx-KHM` (`Ix 0.6.0` "Bourbaki"):
1. Exact primitive / array / key-packing (`< 2^63`, injective `packPair30` / `packTagPair30` /
   `packPair31`) and power-of-two helper lemmas (strictly standard axioms only — zero `bv_decide`).
2. Reflexivity, transitivity, and per-capability monotonicity of `capsCompatible`.
3. Full `WellFormed`, `StampsBounded`, and semantic `Inv` proofs for `EpochMap32` and
   `EpochMap64` across `empty`, `getHit`, `getRaw`, `getSessionRaw`, `insert`, `O(1)` epoch
   bump (`nextEpoch`), and `maxEpoch32` linear wraparound (`clearStamps`).
4. Positive-cache weakening monotonicity (`reqLim ≤ taskLimit ∧ capsCompatible entryCaps taskCaps`)
   composed directly with `IxCK.Kernel.Rules.Transport.weaken` (`Red.weaken`, `Infer.weaken`,
   `DefEq.weaken`), formally ruling out all `AnTT` / Gratzer stale-cache bugs across
   out-of-order namespace-scheduled chunks.
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (Env Expr EnvExt)
open Ix.Kernel.Rules (Red Infer DefEq Grade)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## Primitive comparison & bitwise helpers -/

@[simp] theorem nat_beq_eq_true (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

@[simp] theorem nat_blt_eq_true (a b : Nat) : Nat.blt a b = true ↔ a < b := by
  simp [Nat.blt_eq]

@[simp] theorem nat_ble_eq_true (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := by
  simp [Nat.ble_eq]

theorem bv_eq_of_getLsbD_eq {w : Nat} {a b : BitVec w}
    (h : ∀ i < w, a.getLsbD i = b.getLsbD i) : a = b := by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · simpa [BitVec.getLsbD] using h i hi
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem nat_mul_two_pow_or_eq_add {x y k : Nat} (hy : y < 2 ^ k) :
    (x * 2 ^ k) ||| y = x * 2 ^ k + y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hmul : (x * 2 ^ k).testBit i = (x <<< k).testBit i := by rw [Nat.shiftLeft_eq]
  by_cases hki : i < k
  · have hx0 : (x * 2 ^ k).testBit i = false := by
      rw [hmul, Nat.testBit_shiftLeft]; simp [Nat.not_le_of_gt hki]
    have hsum : (x * 2 ^ k + y).testBit i = y.testBit i := by
      have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      have hdiv : (x * 2 ^ k + y) / 2 ^ i = x * (2 * 2 ^ (k - i - 1)) + y / 2 ^ i := by
        rw [hpow, show x * (2 ^ i * (2 * 2 ^ (k - i - 1))) = 2 ^ i * (x * (2 * 2 ^ (k - i - 1))) by
              rw [← Nat.mul_assoc, Nat.mul_comm x (2 ^ i), Nat.mul_assoc],
            Nat.mul_add_div (Nat.two_pow_pos i)]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]
      have hmod : (x * (2 * 2 ^ (k - i - 1)) + y / 2 ^ i) % 2 = (y / 2 ^ i) % 2 := by
        rw [show x * (2 * 2 ^ (k - i - 1)) = 2 * (x * 2 ^ (k - i - 1)) by
              rw [← Nat.mul_assoc, Nat.mul_comm x 2, Nat.mul_assoc],
            Nat.mul_add_mod]
      simp [hmod]
    rw [hx0, Bool.false_or, hsum]
  · have hy0 : y.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))
    have hsum : (x * 2 ^ k + y).testBit i = x.testBit (i - k) := by
      have hdiv : (x * 2 ^ k + y) / 2 ^ k = x := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
            Nat.div_eq_of_lt hy, Nat.zero_add]
      have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          hpow, ← Nat.div_div_eq_div_mul, hdiv]
    rw [hy0, Bool.or_false, hmul, Nat.testBit_shiftLeft, decide_eq_true (by omega),
        Bool.true_and, hsum]

@[simp] theorem beqU8_eq_true (a b : UInt8) : beqU8 a b = true ↔ a = b := by
  unfold beqU8
  rw [nat_beq_eq_true]
  exact ⟨UInt8.eq_of_toBitVec_eq ∘ BitVec.eq_of_toNat_eq, fun h => h ▸ rfl⟩

@[simp] theorem beqU32_eq_true (a b : UInt32) : beqU32 a b = true ↔ a = b := by
  unfold beqU32
  rw [nat_beq_eq_true]
  exact ⟨UInt32.eq_of_toBitVec_eq ∘ BitVec.eq_of_toNat_eq, fun h => h ▸ rfl⟩

@[simp] theorem beqU64_eq_true (a b : UInt64) : beqU64 a b = true ↔ a = b := by
  unfold beqU64
  rw [nat_beq_eq_true]
  exact ⟨UInt64.eq_of_toBitVec_eq ∘ BitVec.eq_of_toNat_eq, fun h => h ▸ rfl⟩

@[simp] theorem beqU32_eq_false (a b : UInt32) : beqU32 a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, beqU32_eq_true]

@[simp] theorem beqU64_eq_false (a b : UInt64) : beqU64 a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, beqU64_eq_true]

@[simp] theorem bneU32_eq_true (a b : UInt32) :
    (@bne UInt32 ⟨beqU32⟩ a b) = true ↔ a ≠ b := by
  simp [bne, BEq.beq]

@[simp] theorem bneU32_eq_false (a b : UInt32) :
    (@bne UInt32 ⟨beqU32⟩ a b) = false ↔ a = b := by
  simp [bne, BEq.beq]

@[simp] theorem bneU64_eq_true (a b : UInt64) :
    (@bne UInt64 ⟨beqU64⟩ a b) = true ↔ a ≠ b := by
  simp [bne, BEq.beq]

@[simp] theorem bneU64_eq_false (a b : UInt64) :
    (@bne UInt64 ⟨beqU64⟩ a b) = false ↔ a = b := by
  simp [bne, BEq.beq]

@[simp] theorem u32Lt_eq_true (a b : UInt32) : u32Lt a b = true ↔ a.toNat < b.toNat :=
  nat_blt_eq_true a.toNat b.toNat

@[simp] theorem u32Le_eq_true (a b : UInt32) : u32Le a b = true ↔ a.toNat ≤ b.toNat :=
  nat_ble_eq_true a.toNat b.toNat

@[simp] theorem u64Lt_eq_true (a b : UInt64) : u64Lt a b = true ↔ a.toNat < b.toNat :=
  nat_blt_eq_true a.toNat b.toNat

@[simp] theorem u64Le_eq_true (a b : UInt64) : u64Le a b = true ↔ a.toNat ≤ b.toNat :=
  nat_ble_eq_true a.toNat b.toNat

@[simp] theorem u32_or_zero (x : UInt32) : x ||| (0 : UInt32) = x := by
  apply UInt32.eq_of_toBitVec_eq; simp

@[simp] theorem u64_or_zero (x : UInt64) : x ||| (0 : UInt64) = x := by
  apply UInt64.eq_of_toBitVec_eq; simp

@[simp] theorem u8_or_zero (x : UInt8) : x ||| (0 : UInt8) = x := by
  apply UInt8.eq_of_toBitVec_eq; simp

theorem u32_and_mask_lt {x mask : UInt32} {n : Nat} (h : mask.toNat + 1 = n) :
    (x &&& mask).toNat < n := by
  have hle : (x &&& mask).toNat ≤ mask.toNat := Nat.and_le_right
  omega

@[simp] theorem epochHit32_miss_isHit : EpochHit32.miss.isHit = false := by decide

theorem array_getD_eq_getElem! {α : Type} [Inhabited α] (a : Array α) (i : Nat) (d : α)
    (hi : i < a.size) : a.getD i d = a[i]! := by
  simp [Array.getD, hi, getElem!_pos]

theorem array_setIfInBounds_getElem! {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hj : j < a.size) :
    (a.setIfInBounds i v)[j]! = if j = i then v else a[j]! := by
  by_cases hi : i < a.size
  · have hj' : j < (a.setIfInBounds i v).size := by simpa [Array.size_setIfInBounds] using hj
    rw [getElem!_pos (c := a.setIfInBounds i v) j hj']
    by_cases hji : j = i
    · subst hji; simp [Array.setIfInBounds, hi]
    · simp [Array.setIfInBounds, hi, Array.getElem_set, Ne.symm hji, hji, getElem!_pos a j hj]
  · have hne : j ≠ i := fun heq => hi (heq ▸ hj)
    simp [Array.setIfInBounds, hi, hne]

/-! ## `< 2^63` Key-Packing Bounds & Injectivity (`--nat-cells` safety, axiom-free) -/

private theorem u32_and_handleMag_lt (x : UInt32) :
    (x &&& handleMagMask32).toNat < 2 ^ 30 := by
  have hle : (x &&& handleMagMask32).toNat ≤ handleMagMask32.toNat := Nat.and_le_right
  have hm : handleMagMask32.toNat = 2 ^ 30 - 1 := by decide
  omega

private theorem u32_and_handleMag_eq {x : UInt32} (hx : x.toNat < 2 ^ 30) :
    x &&& handleMagMask32 = x := by
  apply UInt32.eq_of_toBitVec_eq
  apply bv_eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and]
  by_cases h30 : i < 30
  · have hmask : handleMagMask32.toBitVec.getLsbD i = true := by
      have hm : handleMagMask32.toNat = 2 ^ 30 - 1 := by decide
      rw [BitVec.getLsbD, UInt32.toNat_toBitVec, hm, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true h30
    simp [hmask]
  · have hzero : x.toBitVec.getLsbD i = false := by
      rw [BitVec.getLsbD, UInt32.toNat_toBitVec]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hzero]

theorem packPair30_toNat (a b : UInt32) :
    (packPair30 a b).toNat =
      (a &&& handleMagMask32).toNat * 2 ^ 30 + (b &&& handleMagMask32).toNat := by
  have ha : (a &&& handleMagMask32).toNat < 2 ^ 30 := u32_and_handleMag_lt a
  have hb : (b &&& handleMagMask32).toNat < 2 ^ 30 := u32_and_handleMag_lt b
  unfold packPair30
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
  have h30 : ((30 : UInt64).toNat % 64) = 30 := by decide
  rw [h30, Nat.shiftLeft_eq]
  have hlt64 : (a &&& handleMagMask32).toNat * 2 ^ 30 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt64]
  exact nat_mul_two_pow_or_eq_add hb

theorem packPair30_lt_2_60 (a b : UInt32) : (packPair30 a b).toNat < 2 ^ 60 := by
  rw [packPair30_toNat]
  have ha := u32_and_handleMag_lt a
  have hb := u32_and_handleMag_lt b
  omega

theorem packPair30_lt_2_63 (a b : UInt32) : (packPair30 a b).toNat < 2 ^ 63 := by
  have := packPair30_lt_2_60 a b; omega

theorem u64_and_keyMask63_eq {k : UInt64} (hk : k.toNat < 2 ^ 63) :
    k &&& keyMask63 = k := by
  apply UInt64.eq_of_toBitVec_eq
  apply bv_eq_of_getLsbD_eq; intro i hi
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
  by_cases h63 : i < 63
  · have hmask : keyMask63.toBitVec.getLsbD i = true := by
      have hm : keyMask63.toNat = 2 ^ 63 - 1 := by decide
      rw [BitVec.getLsbD, UInt64.toNat_toBitVec, hm, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true h63
    simp [hmask]
  · have hzero : k.toBitVec.getLsbD i = false := by
      rw [BitVec.getLsbD, UInt64.toNat_toBitVec]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hzero]

theorem packPair30_and_keyMask63 (a b : UInt32) :
    packPair30 a b &&& keyMask63 = packPair30 a b :=
  u64_and_keyMask63_eq (packPair30_lt_2_63 a b)

theorem packPair30_inj {a₁ b₁ a₂ b₂ : UInt32}
    (ha₁ : a₁.toNat < 2 ^ 30) (hb₁ : b₁.toNat < 2 ^ 30)
    (ha₂ : a₂.toNat < 2 ^ 30) (hb₂ : b₂.toNat < 2 ^ 30)
    (heq : packPair30 a₁ b₁ = packPair30 a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hnat := congrArg UInt64.toNat heq
  rw [packPair30_toNat, packPair30_toNat,
      u32_and_handleMag_eq ha₁, u32_and_handleMag_eq hb₁,
      u32_and_handleMag_eq ha₂, u32_and_handleMag_eq hb₂] at hnat
  have haEq : a₁.toNat = a₂.toNat := by omega
  have hbEq : b₁.toNat = b₂.toNat := by omega
  exact ⟨UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq haEq),
         UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hbEq)⟩

theorem packTagPair30_toNat (tag : UInt8) (a b : UInt32) :
    (packTagPair30 tag a b).toNat =
      (tag.toNat &&& 7) * 2 ^ 60 + (packPair30 a b).toNat := by
  have ht : (tag.toNat &&& 7) < 8 := by
    have : (tag.toNat &&& 7) ≤ 7 := Nat.and_le_right
    omega
  have hp := packPair30_lt_2_60 a b
  unfold packTagPair30
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and, UInt8.toNat_toUInt64]
  have h7 : (0x07 : UInt64).toNat = 7 := rfl
  have h60 : ((60 : UInt64).toNat % 64) = 60 := by decide
  rw [h7, h60, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : (tag.toNat &&& 7) * 2 ^ 60 < 2 ^ 64)]
  exact nat_mul_two_pow_or_eq_add hp

theorem packTagPair30_lt_2_63 (tag : UInt8) (a b : UInt32) :
    (packTagPair30 tag a b).toNat < 2 ^ 63 := by
  rw [packTagPair30_toNat]
  have ht : (tag.toNat &&& 7) ≤ 7 := Nat.and_le_right
  have hp := packPair30_lt_2_60 a b
  omega

theorem packTagPair30_and_keyMask63 (tag : UInt8) (a b : UInt32) :
    packTagPair30 tag a b &&& keyMask63 = packTagPair30 tag a b :=
  u64_and_keyMask63_eq (packTagPair30_lt_2_63 tag a b)

theorem packTagPair30_inj {t₁ t₂ : UInt8} {a₁ b₁ a₂ b₂ : UInt32}
    (ht₁ : t₁.toNat < 8) (ht₂ : t₂.toNat < 8)
    (ha₁ : a₁.toNat < 2 ^ 30) (hb₁ : b₁.toNat < 2 ^ 30)
    (ha₂ : a₂.toNat < 2 ^ 30) (hb₂ : b₂.toNat < 2 ^ 30)
    (heq : packTagPair30 t₁ a₁ b₁ = packTagPair30 t₂ a₂ b₂) :
    t₁ = t₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hnat := congrArg UInt64.toNat heq
  rw [packTagPair30_toNat, packTagPair30_toNat] at hnat
  have h7 : ∀ n < 8, n &&& 7 = n := by
    intro n hn
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases h3 : i < 3
    · have : (7 : Nat).testBit i = true := by
        have : (7 : Nat) = 2 ^ 3 - 1 := rfl
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h3
      simp [this]
    · have : n.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show n < 2 ^ 3 by omega)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  rw [h7 _ ht₁, h7 _ ht₂] at hnat
  have hp1 := packPair30_lt_2_60 a₁ b₁
  have hp2 := packPair30_lt_2_60 a₂ b₂
  have htEq : t₁.toNat = t₂.toNat := by omega
  have hpEq : (packPair30 a₁ b₁).toNat = (packPair30 a₂ b₂).toNat := by omega
  have ⟨haEq, hbEq⟩ := packPair30_inj ha₁ hb₁ ha₂ hb₂
    (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hpEq))
  exact ⟨UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq htEq), haEq, hbEq⟩

theorem packPair31_toNat (a b : UInt32) :
    (packPair31 a b).toNat = (a &&& (0x7FFFFFFF : UInt32)).toNat * 2 ^ 32 + b.toNat := by
  have ha : (a &&& (0x7FFFFFFF : UInt32)).toNat < 2 ^ 31 := by
    have hle : (a &&& (0x7FFFFFFF : UInt32)).toNat ≤ (0x7FFFFFFF : UInt32).toNat := Nat.and_le_right
    have hm : (0x7FFFFFFF : UInt32).toNat = 2 ^ 31 - 1 := by decide
    omega
  have hb : b.toNat < 2 ^ 32 := b.toBitVec.isLt
  unfold packPair31
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
  have h32 : ((32 : UInt64).toNat % 64) = 32 := by decide
  rw [h32, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : (a &&& (0x7FFFFFFF : UInt32)).toNat * 2 ^ 32 < 2 ^ 64)]
  exact nat_mul_two_pow_or_eq_add hb

theorem packPair31_lt_2_63 (a b : UInt32) : (packPair31 a b).toNat < 2 ^ 63 := by
  rw [packPair31_toNat]
  have ha : (a &&& (0x7FFFFFFF : UInt32)).toNat < 2 ^ 31 := by
    have hle : (a &&& (0x7FFFFFFF : UInt32)).toNat ≤ (0x7FFFFFFF : UInt32).toNat := Nat.and_le_right
    have hm : (0x7FFFFFFF : UInt32).toNat = 2 ^ 31 - 1 := by decide
    omega
  have hb : b.toNat < 2 ^ 32 := b.toBitVec.isLt
  omega

theorem packPair31_inj {a₁ b₁ a₂ b₂ : UInt32}
    (ha₁ : a₁.toNat < 2 ^ 31) (ha₂ : a₂.toNat < 2 ^ 31)
    (heq : packPair31 a₁ b₁ = packPair31 a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hmask : ∀ x : UInt32, x.toNat < 2 ^ 31 → x &&& (0x7FFFFFFF : UInt32) = x := by
    intro x hx
    apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and]
    by_cases h31 : i < 31
    · have hm : (0x7FFFFFFF : UInt32).toBitVec.getLsbD i = true := by
        have hv : (0x7FFFFFFF : UInt32).toNat = 2 ^ 31 - 1 := by decide
        rw [BitVec.getLsbD, UInt32.toNat_toBitVec, hv, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true h31
      rw [hm, Bool.and_true]
    · have hz : x.toBitVec.getLsbD i = false := by
        rw [BitVec.getLsbD, UInt32.toNat_toBitVec]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hz]
  have hnat := congrArg UInt64.toNat heq
  rw [packPair31_toNat, packPair31_toNat, hmask _ ha₁, hmask _ ha₂] at hnat
  have hb1 : b₁.toNat < 2 ^ 32 := b₁.toBitVec.isLt
  have hb2 : b₂.toNat < 2 ^ 32 := b₂.toBitVec.isLt
  have haEq : a₁.toNat = a₂.toNat := by omega
  have hbEq : b₁.toNat = b₂.toNat := by omega
  exact ⟨UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq haEq),
         UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hbEq)⟩

/-! ## `capsCompatible` Preorder & Capability Monotonicity (axiom-free) -/

private theorem bv32_and_self_left (e m : BitVec 32) : (e &&& m) &&& e = e &&& m := by
  apply bv_eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  cases e.getLsbD i <;> cases m.getLsbD i <;> rfl

theorem capsCompatible_iff (e t : UInt32) :
    capsCompatible e t = true ↔
      ((e &&& capFlagsMask) &&& t = e &&& capFlagsMask) ∧
      (capsNatOpCount e).toNat ≤ (capsNatOpCount t).toNat := by
  unfold capsCompatible
  by_cases heq : e = t
  · subst heq
    have hbeq : beqU32 e e = true := (beqU32_eq_true e e).mpr rfl
    simp only [BEq.beq, hbeq, ↓reduceIte, true_iff]
    exact ⟨UInt32.eq_of_toBitVec_eq (bv32_and_self_left _ _), Nat.le_refl _⟩
  · have hbeq : beqU32 e t = false := (beqU32_eq_false e t).mpr heq
    simp [BEq.beq, hbeq]

theorem capsCompatible_refl (c : UInt32) : capsCompatible c c = true :=
  (capsCompatible_iff c c).mpr
    ⟨UInt32.eq_of_toBitVec_eq (bv32_and_self_left _ _), Nat.le_refl _⟩

theorem capsCompatible_trans {a b c : UInt32}
    (hab : capsCompatible a b = true) (hbc : capsCompatible b c = true) :
    capsCompatible a c = true := by
  rw [capsCompatible_iff] at hab hbc ⊢
  refine ⟨?_, Nat.le_trans hab.2 hbc.2⟩
  apply UInt32.eq_of_toBitVec_eq
  apply bv_eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun x : UInt32 => x.toBitVec.getLsbD i) hab.1
  have h2 := congrArg (fun x : UInt32 => x.toBitVec.getLsbD i) hbc.1
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and] at h1 h2 ⊢
  revert h1 h2
  generalize a.toBitVec.getLsbD i = ba
  generalize capFlagsMask.toBitVec.getLsbD i = bm
  generalize b.toBitVec.getLsbD i = bb
  generalize c.toBitVec.getLsbD i = bc
  cases ba <;> cases bm <;> cases bb <;> cases bc <;> simp

theorem capsCompatible_zero_left (c : UInt32) : capsCompatible (0 : UInt32) c = true := by
  rw [capsCompatible_iff]
  refine ⟨?_, Nat.zero_le _⟩
  apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi; simp

theorem capsCompatible_all_right (c : UInt32) : capsCompatible c (0xFFFFFFFF : UInt32) = true := by
  rw [capsCompatible_iff]
  refine ⟨?_, ?_⟩
  · apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and]
    have hall : (0xFFFFFFFF : UInt32).toBitVec.getLsbD i = true := by
      have hv : (0xFFFFFFFF : UInt32).toBitVec = BitVec.allOnes 32 := by decide
      rw [hv, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
    rw [hall, Bool.and_true]
  · unfold capsNatOpCount
    have hle : ((c >>> (8 : UInt32)) &&& (0xFF : UInt32)).toNat ≤ (0xFF : UInt32).toNat :=
      Nat.and_le_right
    have hall : (((0xFFFFFFFF : UInt32) >>> (8 : UInt32)) &&& (0xFF : UInt32)).toNat =
        (0xFF : UInt32).toNat := by decide
    omega

private theorem capsCompatible_flag_mono {e t bit : UInt32}
    (hsub : bit &&& capFlagsMask = bit)
    (hcompat : capsCompatible e t = true)
    (he : (e &&& bit) != (0 : UInt32)) :
    (t &&& bit) != (0 : UInt32) := by
  rw [capsCompatible_iff] at hcompat
  rw [bneU32_eq_true] at he ⊢
  intro ht
  apply he
  apply UInt32.eq_of_toBitVec_eq
  apply bv_eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun x : UInt32 => x.toBitVec.getLsbD i) hcompat.1
  have h2 := congrArg (fun x : UInt32 => x.toBitVec.getLsbD i) hsub
  have h3 := congrArg (fun x : UInt32 => x.toBitVec.getLsbD i) ht
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, UInt32.toBitVec_zero,
    BitVec.getLsbD_zero] at h1 h2 h3 ⊢
  revert h1 h2 h3
  generalize e.toBitVec.getLsbD i = be
  generalize bit.toBitVec.getLsbD i = bbit
  generalize capFlagsMask.toBitVec.getLsbD i = bm
  generalize t.toBitVec.getLsbD i = bt
  cases be <;> cases bbit <;> cases bm <;> cases bt <;> simp

theorem capsCompatible_hasNat {e t : UInt32} (h : capsCompatible e t = true)
    (he : capsHasNat e = true) : capsHasNat t = true :=
  capsCompatible_flag_mono (by decide) h he

theorem capsCompatible_hasStr {e t : UInt32} (h : capsCompatible e t = true)
    (he : capsHasStr e = true) : capsHasStr t = true :=
  capsCompatible_flag_mono (by decide) h he

theorem capsCompatible_hasPUnit {e t : UInt32} (h : capsCompatible e t = true)
    (he : capsHasPUnit e = true) : capsHasPUnit t = true :=
  capsCompatible_flag_mono (by decide) h he

theorem capsCompatible_hasEq {e t : UInt32} (h : capsCompatible e t = true)
    (he : capsHasEq e = true) : capsHasEq t = true :=
  capsCompatible_flag_mono (by decide) h he

theorem capsCompatible_hasQuot {e t : UInt32} (h : capsCompatible e t = true)
    (he : capsHasQuot e = true) : capsHasQuot t = true :=
  capsCompatible_flag_mono (by decide) h he

theorem capsCompatible_hasAnd {e t : UInt32} (h : capsCompatible e t = true)
    (he : capsHasAnd e = true) : capsHasAnd t = true :=
  capsCompatible_flag_mono (by decide) h he

private theorem capBitNatOp_sub_mask (opIdx : UInt32) :
    capBitNatOp opIdx &&& capFlagsMask = capBitNatOp opIdx := by
  unfold capBitNatOp
  split
  · rename_i hlt
    have hltN : opIdx.toNat < 15 := (u32Lt_eq_true _ _).mp hlt
    have hval : opIdx = UInt32.ofNat opIdx.toNat := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
    rw [hval]
    generalize opIdx.toNat = n at hltN
    match n, hltN with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ => decide
  · decide

theorem capsCompatible_hasNatOp {e t opIdx : UInt32} (h : capsCompatible e t = true)
    (he : capsHasNatOp e opIdx = true) : capsHasNatOp t opIdx = true :=
  capsCompatible_flag_mono (capBitNatOp_sub_mask opIdx) h he

theorem capsCompatible_natOpCount_le {e t : UInt32} (h : capsCompatible e t = true) :
    (capsNatOpCount e).toNat ≤ (capsNatOpCount t).toNat :=
  ((capsCompatible_iff e t).mp h).2

/-! ## Array fill, clear, and `roundUpPow2` structural lemmas -/

theorem emptyU32_size (cap : Nat) : (emptyU32 cap).size = 0 := by
  simp [emptyU32]

theorem emptyU64_size (cap : Nat) : (emptyU64 cap).size = 0 := by
  simp [emptyU64]

theorem mkFill32Loop_size (v : UInt32) : ∀ (n : Nat) (acc : Array UInt32),
    (mkFill32Loop v n acc).size = acc.size + n
  | 0, acc => by simp [mkFill32Loop]
  | 1, acc => by simp [mkFill32Loop]
  | n + 2, acc => by
    simp only [mkFill32Loop, u32_or_zero, mkFill32Loop_size v n, Array.size_push]
    omega

theorem mkFill32Loop_getElem! (v : UInt32) : ∀ (n : Nat) (acc : Array UInt32),
    (∀ i < acc.size, acc[i]! = v) →
    ∀ i < (mkFill32Loop v n acc).size, (mkFill32Loop v n acc)[i]! = v
  | 0, acc, hacc, i, hi => hacc i hi
  | 1, acc, hacc, i, hi => by
    simp only [mkFill32Loop, u32_or_zero] at hi ⊢
    by_cases hlt : i < acc.size
    · rw [getElem!_pos (c := acc.push v) i hi, Array.getElem_push_lt hlt]
      simpa [getElem!_pos acc i hlt] using hacc i hlt
    · have heq : i = acc.size := by simp at hi; omega
      subst heq
      rw [getElem!_pos (c := acc.push v) acc.size hi, Array.getElem_push_eq]
  | n + 2, acc, hacc, i, hi => by
    simp only [mkFill32Loop, u32_or_zero] at hi ⊢
    refine mkFill32Loop_getElem! v n ((acc.push v).push v) ?_ i hi
    intro j hj
    by_cases hlt1 : j < acc.size
    · rw [getElem!_pos _ j hj, Array.getElem_push_lt (by simp; omega), Array.getElem_push_lt hlt1]
      simpa [getElem!_pos acc j hlt1] using hacc j hlt1
    · by_cases hlt2 : j < acc.size + 1
      · have heq : j = acc.size := by omega
        subst heq
        rw [getElem!_pos _ acc.size hj, Array.getElem_push_lt (by simp), Array.getElem_push_eq]
      · have heq : j = acc.size + 1 := by simp at hj; omega
        subst heq
        rw [getElem!_pos _ (acc.size + 1) hj]
        have hsz : (acc.push v).size = acc.size + 1 := Array.size_push ..
        simpa [hsz] using Array.getElem_push_eq (xs := acc.push v) (x := v)

theorem mkFill32_size (n : Nat) (v : UInt32) : (mkFill32 n v).size = n := by
  simp [mkFill32, mkFill32Loop_size, emptyU32_size]

theorem mkFill32_getElem! {n i : Nat} (v : UInt32) (hi : i < n) :
    (mkFill32 n v)[i]! = v := by
  unfold mkFill32
  rw [u32_or_zero]
  exact mkFill32Loop_getElem! v n (emptyU32 n)
    (fun j hj => by simp [emptyU32_size] at hj) i (by rw [mkFill32Loop_size, emptyU32_size]; omega)

theorem mkFill64Loop_size : ∀ (n : Nat) (acc : Array UInt64) (v : UInt64),
    (mkFill64Loop n acc v).size = acc.size + n
  | 0, acc, _ => by simp [mkFill64Loop]
  | 1, acc, _ => by simp [mkFill64Loop]
  | n + 2, acc, v => by
    simp only [mkFill64Loop, mkFill64Loop_size n, Array.size_push]
    omega

theorem mkFill64_size (n : Nat) (v : UInt64) : (mkFill64 n v).size = n := by
  simp [mkFill64, mkFill64Loop_size, emptyU64_size]

theorem clearArray32Loop_size : ∀ (rem i : Nat) (arr : Array UInt32),
    (clearArray32Loop rem i arr).size = arr.size
  | 0, _, arr => rfl
  | rem + 1, i, arr => by
    simp [clearArray32Loop, clearArray32Loop_size rem, Array.size_setIfInBounds]

theorem clearArray32Loop_getElem! : ∀ (rem i : Nat) (arr : Array UInt32),
    (∀ j < i, j < arr.size → arr[j]! = (0 : UInt32)) →
    ∀ j < i + rem, j < arr.size → (clearArray32Loop rem i arr)[j]! = (0 : UInt32)
  | 0, i, arr, hprev, j, hj, hjSz => hprev j hj hjSz
  | rem + 1, i, arr, hprev, j, hj, hjSz => by
    simp only [clearArray32Loop]
    refine clearArray32Loop_getElem! rem (i + 1) (arr.setIfInBounds i (0 : UInt32)) ?_ j (by omega)
      (by simpa [Array.size_setIfInBounds] using hjSz)
    intro k hk hkSz
    rw [Array.size_setIfInBounds] at hkSz
    rw [array_setIfInBounds_getElem! arr i k (0 : UInt32) hkSz]
    by_cases hki : k = i
    · simp [hki]
    · simp [hki, hprev k (by omega) hkSz]

theorem clearArray32_size (arr : Array UInt32) : (clearArray32 arr).size = arr.size :=
  clearArray32Loop_size arr.size 0 arr

theorem clearArray32_getElem! (arr : Array UInt32) {j : Nat} (hj : j < arr.size) :
    (clearArray32 arr)[j]! = (0 : UInt32) :=
  clearArray32Loop_getElem! arr.size 0 arr (fun _ h _ => by omega) j (by omega) hj

private theorem roundUpPow2Loop_bounds : ∀ (fuel k target : Nat),
    2 ^ k ≤ 4194304 → target ≤ 4194304 →
    2 ^ k ≤ roundUpPow2Loop fuel (2 ^ k) target ∧ roundUpPow2Loop fuel (2 ^ k) target ≤ 4194304
  | 0, k, target, hk, _ => ⟨Nat.le_refl _, hk⟩
  | fuel + 1, k, target, hk, ht => by
    unfold roundUpPow2Loop
    by_cases hle : target ≤ 2 ^ k
    · have hble : Nat.ble target (2 ^ k) = true := (nat_ble_eq_true _ _).mpr hle
      simp [hble, hk]
    · have hble : Nat.ble target (2 ^ k) = false := by
        cases hb : Nat.ble target (2 ^ k) with
        | false => rfl
        | true => exact absurd ((nat_ble_eq_true _ _).mp hb) hle
      simp only [hble, Bool.false_eq_true, ↓reduceIte]
      have hk1 : 2 ^ (k + 1) ≤ 4194304 := by
        have hlt : 2 ^ k < 4194304 := by omega
        have hklt : k < 22 := by
          by_cases hge : 22 ≤ k
          · have h22 : 2 ^ 22 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
            have hval : 2 ^ 22 = 4194304 := by decide
            omega
          · omega
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : k + 1 ≤ 22))
          (by decide : 2 ^ 22 ≤ 4194304)
      have heq : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [Nat.pow_succ]
      rw [heq]
      have ⟨h1, h2⟩ := roundUpPow2Loop_bounds fuel (k + 1) target hk1 ht
      exact ⟨Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h1, h2⟩

theorem roundUpPow2_bounds (cap : Nat) :
    8 ≤ roundUpPow2 cap 8 4194304 ∧ roundUpPow2 cap 8 4194304 ≤ 4194304 := by
  unfold roundUpPow2
  have hlo : (if Nat.blt 8 8 then 8 else 8) = 8 := by decide
  rw [hlo]
  have ht : (if Nat.blt 4194304 cap then 4194304 else cap) ≤ 4194304 := by
    by_cases h : 4194304 < cap
    · simp [(nat_blt_eq_true _ _).mpr h]
    · have hb : Nat.blt 4194304 cap = false := by
        cases hb0 : Nat.blt 4194304 cap with
        | false => rfl
        | true => exact absurd ((nat_blt_eq_true _ _).mp hb0) h
      simp [hb]; omega
  exact roundUpPow2Loop_bounds 32 3 _ (by decide) ht

/-! ## `nextEpoch` wraparound specification -/

theorem nextEpoch_spec (curEpoch : UInt32) :
    let (ep', wrapped) := nextEpoch curEpoch
    ep' ≠ (0 : UInt32) ∧
    (wrapped = false → curEpoch ≠ maxEpoch32 ∧ ep' = curEpoch + (1 : UInt32) ∧
      curEpoch.toNat < ep'.toNat) ∧
    (wrapped = true → curEpoch = maxEpoch32 ∧ ep' = initEpoch32) := by
  unfold nextEpoch
  dsimp only
  by_cases hmax : (curEpoch == maxEpoch32) = true
  · simp only [hmax, ↓reduceIte]
    have heq : curEpoch = maxEpoch32 := (beqU32_eq_true _ _).mp hmax
    exact ⟨by decide, fun h => Bool.noConfusion h, fun _ => ⟨heq, trivial⟩⟩
  · simp only [hmax, Bool.false_eq_true, ↓reduceIte]
    have hne : curEpoch ≠ maxEpoch32 := fun heq => hmax ((beqU32_eq_true _ _).mpr heq)
    have hlt : curEpoch.toNat < 0xFFFFFFFF := by
      have hle : curEpoch.toNat ≤ 0xFFFFFFFF := Nat.le_pred_of_lt curEpoch.toBitVec.isLt
      have hneN : curEpoch.toNat ≠ 0xFFFFFFFF := fun heq =>
        hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))
      omega
    have hadd : (curEpoch + (1 : UInt32)).toNat = curEpoch.toNat + 1 := by
      rw [UInt32.toNat_add]
      have : (1 : UInt32).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, fun _ => ⟨hne, trivial, by omega⟩, fun h => False.elim h⟩
    intro hz
    have := congrArg UInt32.toNat hz
    rw [hadd] at this
    simp at this

/-! ## `EpochMap32`: `empty`, `getHit`, `insert`, O(1) bump, wraparound `clearStamps` -/

namespace EpochMap32

open Ix.ConIx.EpochMap32 (probeGetLoop probeFindSlotLoop)

theorem empty_wellFormed (cap maxProbe : Nat) : (Ix.ConIx.EpochMap32.empty cap maxProbe).WellFormed := by
  unfold Ix.ConIx.EpochMap32.empty Ix.ConIx.EpochMap32.WellFormed
  have ⟨hlo, hhi⟩ := roundUpPow2_bounds cap
  generalize roundUpPow2 cap 8 4194304 = c at hlo hhi ⊢
  simp only [mkFill32_size, true_and]
  refine ⟨by omega, ?_⟩
  have hc32 : (UInt32.ofNat c).toNat = c := Nat.mod_eq_of_lt (by omega)
  have hsub : (UInt32.ofNat c - (1 : UInt32)).toNat = c - 1 := by
    rw [UInt32.toNat_sub_of_le (UInt32.ofNat c) (1 : UInt32)
      (UInt32.le_iff_toNat_le.mpr (by rw [hc32]; change 1 ≤ c; omega))]
    rw [hc32]; rfl
  omega

theorem empty_stampsBounded (cap maxProbe : Nat) (epoch : UInt32) :
    (EpochMap32.empty cap maxProbe).StampsBounded epoch := by
  intro i hi
  unfold EpochMap32.empty at hi ⊢
  simp only [mkFill32_size] at hi
  rw [mkFill32_getElem! (0 : UInt32) hi]
  exact Nat.zero_le _

theorem empty_inv (P : UInt32 → UInt32 → UInt32 → UInt32 → Prop)
    (cap maxProbe : Nat) {epoch : UInt32} (hep : epoch ≠ (0 : UInt32)) :
    (EpochMap32.empty cap maxProbe).Inv P epoch := by
  refine ⟨empty_wellFormed cap maxProbe, empty_stampsBounded cap maxProbe epoch, ?_⟩
  intro i hi hst
  unfold EpochMap32.empty at hi hst
  simp only [mkFill32_size] at hi
  rw [mkFill32_getElem! (0 : UInt32) hi] at hst
  exact absurd hst.symm hep

private theorem probeGetLoop_sound {m : EpochMap32}
    {P : UInt32 → UInt32 → UInt32 → UInt32 → Prop} {epoch : UInt32}
    (hinv : m.Inv P epoch) (taskLimit taskCaps k : UInt32) :
    ∀ (fuel : Nat) (idx : UInt32), idx.toNat < m.keys.size →
      let hit := probeGetLoop m.keys m.vals m.reqLim m.caps m.stamps m.mask epoch taskLimit taskCaps k fuel idx
      hit.isHit = true →
      hit.reqLim.toNat ≤ taskLimit.toNat ∧
      ∃ cp : UInt32, capsCompatible cp taskCaps = true ∧ P k hit.val hit.reqLim cp
  | 0, _, _, hhit => by
    simp [probeGetLoop] at hhit
  | fuel + 1, idx, hidx, hhit => by
    have ⟨⟨_, hvSz, hrSz, hcSz, hsSz, hmask⟩, _, hP⟩ := hinv
    have hidxS : idx.toNat < m.stamps.size := hsSz ▸ hidx
    have hidxV : idx.toNat < m.vals.size := hvSz ▸ hidx
    have hidxR : idx.toNat < m.reqLim.size := hrSz ▸ hidx
    have hidxC : idx.toNat < m.caps.size := hcSz ▸ hidx
    unfold probeGetLoop at hhit ⊢
    dsimp only at hhit ⊢
    rw [array_getD_eq_getElem! _ _ _ hidxS, array_getD_eq_getElem! _ _ _ hidx,
        array_getD_eq_getElem! _ _ _ hidxR, array_getD_eq_getElem! _ _ _ hidxC,
        array_getD_eq_getElem! _ _ _ hidxV, u32_or_zero, u32_or_zero, u32_or_zero,
        u32_or_zero, u32_or_zero] at hhit ⊢
    by_cases hstNe : (m.stamps[idx.toNat]! != epoch) = true
    · simp only [hstNe, ↓reduceIte, epochHit32_miss_isHit] at hhit
      exact Bool.noConfusion hhit
    · simp only [hstNe, Bool.false_eq_true, ↓reduceIte] at hhit ⊢
      have hst : m.stamps[idx.toNat]! = epoch := by
        cases hb : (m.stamps[idx.toNat]! != epoch) with
        | true => exact absurd hb hstNe
        | false => exact (bneU32_eq_false _ _).mp hb
      by_cases hkEq : (m.keys[idx.toNat]! == k) = true
      · simp only [hkEq, ↓reduceIte] at hhit ⊢
        have hk : m.keys[idx.toNat]! = k := (beqU32_eq_true _ _).mp hkEq
        by_cases hgate : (u32Le m.reqLim[idx.toNat]! taskLimit &&
            capsCompatible m.caps[idx.toNat]! taskCaps) = true
        · simp only [hgate, ↓reduceIte] at hhit ⊢
          rw [Bool.and_eq_true, u32Le_eq_true] at hgate
          refine ⟨hgate.1, m.caps[idx.toNat]!, hgate.2, ?_⟩
          have hp := hP idx.toNat hidx hst
          rwa [hk] at hp
        · simp only [hgate, Bool.false_eq_true, ↓reduceIte, epochHit32_miss_isHit] at hhit
      · simp only [hkEq, Bool.false_eq_true, ↓reduceIte] at hhit ⊢
        exact probeGetLoop_sound hinv taskLimit taskCaps k fuel
          ((idx + (1 : UInt32)) &&& m.mask) (u32_and_mask_lt hmask) hhit

/-- Soundness of `EpochMap32.getHit`: any hit returns a value proved valid at `(hit.reqLim, cp)`
with `hit.reqLim ≤ taskLimit` and `capsCompatible cp taskCaps`. -/
theorem getHit_sound {m : EpochMap32}
    {P : UInt32 → UInt32 → UInt32 → UInt32 → Prop} {epoch : UInt32}
    (hinv : m.Inv P epoch) (k taskLimit taskCaps : UInt32)
    (hhit : (m.getHit k epoch taskLimit taskCaps).isHit = true) :
    (m.getHit k epoch taskLimit taskCaps).reqLim.toNat ≤ taskLimit.toNat ∧
    ∃ cp : UInt32, capsCompatible cp taskCaps = true ∧
      P k (m.getHit k epoch taskLimit taskCaps).val (m.getHit k epoch taskLimit taskCaps).reqLim cp := by
  unfold Ix.ConIx.EpochMap32.getHit at hhit ⊢
  dsimp only at hhit ⊢
  by_cases hskip : ((epoch == (0 : UInt32)) || Nat.beq m.keys.size 0) = true
  · simp only [hskip, ↓reduceIte, epochHit32_miss_isHit] at hhit
    exact Bool.noConfusion hhit
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hhit ⊢
    exact probeGetLoop_sound hinv taskLimit taskCaps k m.maxProbe.toNat
      (hash32 k &&& m.mask) (u32_and_mask_lt hinv.1.2.2.2.2.2) hhit

theorem getRaw_sound {m : EpochMap32}
    {P : UInt32 → UInt32 → UInt32 → UInt32 → Prop} {epoch : UInt32}
    (hinv : m.Inv P epoch) (k taskLimit taskCaps : UInt32)
    (hfound : m.getRaw k epoch taskLimit taskCaps ≠ notFound32) :
    ∃ rLim cp : UInt32, rLim.toNat ≤ taskLimit.toNat ∧ capsCompatible cp taskCaps = true ∧
      P k (m.getRaw k epoch taskLimit taskCaps) rLim cp := by
  have hhit : (m.getHit k epoch taskLimit taskCaps).isHit = true := by
    unfold Ix.ConIx.EpochMap32.getRaw at hfound
    unfold EpochHit32.isHit
    exact (bneU32_eq_true _ _).mpr hfound
  obtain ⟨hle, cp, hcp, hP⟩ := getHit_sound hinv k taskLimit taskCaps hhit
  exact ⟨_, cp, hle, hcp, hP⟩

theorem insert_wellFormed {m : EpochMap32} (hwf : m.WellFormed) (k v rLim cSnap epoch : UInt32) :
    (m.insert k v rLim cSnap epoch).WellFormed := by
  rcases m with ⟨keys, vals, reqLim, caps, stamps, mask, maxProbe⟩
  unfold Ix.ConIx.EpochMap32.insert
  split
  · exact hwf
  · obtain ⟨hpos, hv, hr, hc, hs, hm⟩ := hwf
    refine ⟨by simpa [Array.size_setIfInBounds] using hpos,
      by simp [Array.size_setIfInBounds, hv],
      by simp [Array.size_setIfInBounds, hr],
      by simp [Array.size_setIfInBounds, hc],
      by simp [Array.size_setIfInBounds, hs],
      by simp [Array.size_setIfInBounds, hm]⟩

theorem insert_stampsBounded {m : EpochMap32} {epoch : UInt32}
    (hb : m.StampsBounded epoch) (k v rLim cSnap : UInt32) :
    (m.insert k v rLim cSnap epoch).StampsBounded epoch := by
  rcases m with ⟨keys, vals, reqLim, caps, stamps, mask, maxProbe⟩
  unfold Ix.ConIx.EpochMap32.insert
  split
  · exact hb
  · intro i hi
    simp only [Array.size_setIfInBounds, u32_or_zero] at hi ⊢
    rw [array_setIfInBounds_getElem! _ _ i _ hi]
    split
    · simp
    · exact hb i hi

theorem insert_inv {m : EpochMap32}
    {P : UInt32 → UInt32 → UInt32 → UInt32 → Prop} {epoch : UInt32}
    (hinv : m.Inv P epoch) {k v rLim cSnap : UInt32} (hPnew : P k v rLim cSnap) :
    (m.insert k v rLim cSnap epoch).Inv P epoch := by
  refine ⟨insert_wellFormed hinv.1 k v rLim cSnap epoch,
    insert_stampsBounded hinv.2.1 k v rLim cSnap, ?_⟩
  rcases m with ⟨keys, vals, reqLim, caps, stamps, mask, maxProbe⟩
  unfold Ix.ConIx.EpochMap32.insert
  split
  · exact hinv.2.2
  · obtain ⟨⟨hpos, hv, hr, hc, hs, hmask⟩, _, hPold⟩ := hinv
    intro i hi hst
    simp only [Array.size_setIfInBounds, u32_or_zero] at hi hst ⊢
    let s := (probeFindSlotLoop keys stamps mask epoch k (hash32 k &&& mask)
      maxProbe.toNat (hash32 k &&& mask)).toNat
    rw [array_setIfInBounds_getElem! keys s i k hi,
        array_setIfInBounds_getElem! vals s i v (hv ▸ hi),
        array_setIfInBounds_getElem! reqLim s i rLim (hr ▸ hi),
        array_setIfInBounds_getElem! caps s i cSnap (hc ▸ hi)]
    rw [array_setIfInBounds_getElem! stamps s i epoch (hs ▸ hi)] at hst
    by_cases his : i = s
    · simp only [his, ↓reduceIte]; exact hPnew
    · simp only [his, ↓reduceIte] at hst ⊢
      exact hPold i hi hst

/-- `O(1)` session reset soundness: advancing `epoch → epoch + 1` (without wraparound)
preserves `WellFormed` and `StampsBounded`, and vacuously establishes `Inv P' (epoch + 1)`
for ANY new semantic predicate `P'` with zero array writes! -/
theorem inv_bump_epoch {m : EpochMap32} {epoch : UInt32}
    (hwf : m.WellFormed) (hb : m.StampsBounded epoch) (hnoWrap : epoch ≠ maxEpoch32)
    (P' : UInt32 → UInt32 → UInt32 → UInt32 → Prop) :
    m.Inv P' (epoch + (1 : UInt32)) := by
  have hspec := nextEpoch_spec epoch
  have hnot : (nextEpoch epoch).2 = false := by
    unfold nextEpoch
    have hne : beqU32 epoch maxEpoch32 = false := (beqU32_eq_false _ _).mpr hnoWrap
    simp [BEq.beq, hne]
  have ⟨_, hepEq, hlt⟩ := hspec.2.1 hnot
  have hlt' : epoch.toNat < (epoch + (1 : UInt32)).toNat := hepEq ▸ hlt
  refine ⟨hwf, fun i hi => Nat.le_trans (hb i hi) (Nat.le_of_lt hlt'), ?_⟩
  intro i hi hst
  have hle := hb i (hwf.2.2.2.2.1 ▸ hi)
  rw [hst] at hle
  omega

theorem clearStamps_wellFormed {m : EpochMap32} (hwf : m.WellFormed) :
    m.clearStamps.WellFormed := by
  rcases m with ⟨keys, vals, reqLim, caps, stamps, mask, maxProbe⟩
  obtain ⟨hpos, hv, hr, hc, hs, hm⟩ := hwf
  exact ⟨hpos, hv, hr, hc, by simpa [Ix.ConIx.EpochMap32.clearStamps, clearArray32_size] using hs, hm⟩

theorem clearStamps_stampsBounded (m : EpochMap32) (epoch : UInt32) :
    m.clearStamps.StampsBounded epoch := by
  rcases m with ⟨keys, vals, reqLim, caps, stamps, mask, maxProbe⟩
  intro i hi
  simp only [Ix.ConIx.EpochMap32.clearStamps, clearArray32_size] at hi ⊢
  rw [clearArray32_getElem! stamps hi]
  exact Nat.zero_le _

/-- Wraparound soundness (`maxEpoch32 → initEpoch32`): `clearStamps` zeroes all stamps in
place and vacuously establishes `Inv P' ep'` for any `ep' ≠ 0` and any `P'`. -/
theorem clearStamps_inv {m : EpochMap32} (hwf : m.WellFormed)
    {epoch' : UInt32} (hep : epoch' ≠ (0 : UInt32))
    (P' : UInt32 → UInt32 → UInt32 → UInt32 → Prop) :
    m.clearStamps.Inv P' epoch' := by
  refine ⟨clearStamps_wellFormed hwf, clearStamps_stampsBounded m epoch', ?_⟩
  rcases m with ⟨keys, vals, reqLim, caps, stamps, mask, maxProbe⟩
  intro i hi hst
  simp only [Ix.ConIx.EpochMap32.clearStamps] at hst
  rw [clearArray32_getElem! stamps (hwf.2.2.2.2.1 ▸ hi)] at hst
  exact absurd hst.symm hep

theorem getHit_after_bump_miss {m : EpochMap32} {epoch : UInt32}
    (hwf : m.WellFormed) (hb : m.StampsBounded epoch) (hnoWrap : epoch ≠ maxEpoch32)
    (k taskLimit taskCaps : UInt32) :
    (m.getHit k (epoch + (1 : UInt32)) taskLimit taskCaps).isHit = false := by
  cases h : (m.getHit k (epoch + (1 : UInt32)) taskLimit taskCaps).isHit with
  | false => rfl
  | true =>
    have hinv := inv_bump_epoch hwf hb hnoWrap (fun _ _ _ _ => False)
    obtain ⟨_, _, _, hF⟩ := getHit_sound hinv k taskLimit taskCaps h
    exact False.elim hF

theorem getHit_after_clearStamps_miss {m : EpochMap32} (hwf : m.WellFormed)
    {epoch' : UInt32} (hep : epoch' ≠ (0 : UInt32)) (k taskLimit taskCaps : UInt32) :
    (m.clearStamps.getHit k epoch' taskLimit taskCaps).isHit = false := by
  cases h : (m.clearStamps.getHit k epoch' taskLimit taskCaps).isHit with
  | false => rfl
  | true =>
    have hinv := clearStamps_inv hwf hep (fun _ _ _ _ => False)
    obtain ⟨_, _, _, hF⟩ := getHit_sound hinv k taskLimit taskCaps h
    exact False.elim hF

/-- Positive-cache weakening monotonicity for `EpochMap32`: any hit against a monotone
semantic property `ValidAt` immediately yields `ValidAt taskLimit taskCaps`. -/
theorem getHit_weaken_sound {m : EpochMap32} {epoch : UInt32}
    {ValidAt : UInt32 → UInt32 → UInt32 → UInt32 → Prop}
    (hmono : ∀ {l₁ l₂ c₁ c₂ k v}, l₁.toNat ≤ l₂.toNat → capsCompatible c₁ c₂ = true →
      ValidAt l₁ c₁ k v → ValidAt l₂ c₂ k v)
    (hinv : m.Inv (fun k v rLim cp => ValidAt rLim cp k v) epoch)
    (k taskLimit taskCaps : UInt32)
    (hhit : (m.getHit k epoch taskLimit taskCaps).isHit = true) :
    (m.getHit k epoch taskLimit taskCaps).reqLim.toNat ≤ taskLimit.toNat ∧
    ValidAt taskLimit taskCaps k (m.getHit k epoch taskLimit taskCaps).val := by
  obtain ⟨hle, cp, hcp, hvalid⟩ := getHit_sound hinv k taskLimit taskCaps hhit
  exact ⟨hle, hmono hle hcp hvalid⟩

end EpochMap32

/-! ## `EpochMap64`: `empty`, `getHit`, `insert`, O(1) bump, wraparound `clearStamps` -/

namespace EpochMap64

open Ix.ConIx.EpochMap64 (probeGetLoop probeSessionGetLoop probeFindSlotLoop)

private theorem key64Join_lo_hi (k : UInt64) :
    key64Join (key64Lo k) (key64Hi k) = k := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  show (key64Join (key64Lo k) (key64Hi k)).toNat = k.toNat
  unfold key64Join key64Lo key64Hi
  have hlt : k.toNat < 2 ^ 64 := k.toBitVec.isLt
  apply Nat.eq_of_testBit_eq
  intro i
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
      UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [h32, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi64 : i < 64
  · by_cases hi32 : i < 32
    · have hge : ¬(32 ≤ i) := by omega
      simp [hi64, hi32, hge]
    · have hge : 32 ≤ i := by omega
      have hsub : i - 32 < 32 := by omega
      have hadd : 32 + (i - 32) = i := by omega
      simp [hi64, hi32, hge, hsub, hadd]
  · have h32f : ¬(i < 32) := by omega
    have hgt : k.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi64, h32f, hgt]

private theorem key64_lo_hi_eq {lo hi : UInt32} {k : UInt64}
    (hlo : lo = key64Lo k) (hhi : hi = key64Hi k) :
    key64Join lo hi = k := by
  rw [hlo, hhi, key64Join_lo_hi]

theorem empty_wellFormed (cap maxProbe : Nat) : (Ix.ConIx.EpochMap64.empty cap maxProbe).WellFormed := by
  unfold Ix.ConIx.EpochMap64.empty Ix.ConIx.EpochMap64.WellFormed
  have ⟨hlo, hhi⟩ := roundUpPow2_bounds cap
  generalize roundUpPow2 cap 8 4194304 = c at hlo hhi ⊢
  simp only [mkFill32_size, true_and]
  refine ⟨by omega, ?_⟩
  have hc32 : (UInt32.ofNat c).toNat = c := Nat.mod_eq_of_lt (by omega)
  have hsub : (UInt32.ofNat c - (1 : UInt32)).toNat = c - 1 := by
    rw [UInt32.toNat_sub_of_le (UInt32.ofNat c) (1 : UInt32)
      (UInt32.le_iff_toNat_le.mpr (by rw [hc32]; change 1 ≤ c; omega))]
    rw [hc32]; rfl
  omega

theorem empty_stampsBounded (cap maxProbe : Nat) (epoch : UInt32) :
    (EpochMap64.empty cap maxProbe).StampsBounded epoch := by
  intro i hi
  unfold EpochMap64.empty at hi ⊢
  simp only [mkFill32_size] at hi
  rw [mkFill32_getElem! (0 : UInt32) hi]
  exact Nat.zero_le _

theorem empty_inv (P : UInt64 → UInt32 → UInt32 → UInt32 → Prop)
    (cap maxProbe : Nat) {epoch : UInt32} (hep : epoch ≠ (0 : UInt32)) :
    (EpochMap64.empty cap maxProbe).Inv P epoch := by
  refine ⟨empty_wellFormed cap maxProbe, empty_stampsBounded cap maxProbe epoch, ?_⟩
  intro i hi hst
  unfold EpochMap64.empty at hi hst
  simp only [mkFill32_size] at hi
  rw [mkFill32_getElem! (0 : UInt32) hi] at hst
  exact absurd hst.symm hep

private theorem probeGetLoop_sound {m : EpochMap64}
    {P : UInt64 → UInt32 → UInt32 → UInt32 → Prop} {epoch : UInt32}
    (hinv : m.Inv P epoch) (taskLimit taskCaps : UInt32) (k : UInt64) :
    ∀ (fuel : Nat) (idx : UInt32), idx.toNat < m.keysLo.size →
      let hit := probeGetLoop m.keysLo m.keysHi m.vals m.reqLim m.caps m.stamps m.mask
        epoch taskLimit taskCaps (key64Lo k) (key64Hi k) fuel idx
      hit.isHit = true →
      hit.reqLim.toNat ≤ taskLimit.toNat ∧
      ∃ cp : UInt32, capsCompatible cp taskCaps = true ∧ P k hit.val hit.reqLim cp
  | 0, _, _, hhit => by
    simp [probeGetLoop] at hhit
  | fuel + 1, idx, hidx, hhit => by
    have ⟨⟨_, hhiSz, hvSz, hrSz, hcSz, hsSz, hmask⟩, _, hP⟩ := hinv
    have hidxHi : idx.toNat < m.keysHi.size := hhiSz ▸ hidx
    have hidxS : idx.toNat < m.stamps.size := hsSz ▸ hidx
    have hidxV : idx.toNat < m.vals.size := hvSz ▸ hidx
    have hidxR : idx.toNat < m.reqLim.size := hrSz ▸ hidx
    have hidxC : idx.toNat < m.caps.size := hcSz ▸ hidx
    unfold probeGetLoop at hhit ⊢
    dsimp only at hhit ⊢
    rw [array_getD_eq_getElem! _ _ _ hidxS, array_getD_eq_getElem! _ _ _ hidx,
        array_getD_eq_getElem! _ _ _ hidxHi,
        array_getD_eq_getElem! _ _ _ hidxR, array_getD_eq_getElem! _ _ _ hidxC,
        array_getD_eq_getElem! _ _ _ hidxV, u32_or_zero, u32_or_zero, u32_or_zero,
        u32_or_zero, u32_or_zero, u32_or_zero] at hhit ⊢
    by_cases hstNe : (m.stamps[idx.toNat]! != epoch) = true
    · simp only [hstNe, ↓reduceIte, epochHit32_miss_isHit] at hhit
      exact Bool.noConfusion hhit
    · simp only [hstNe, Bool.false_eq_true, ↓reduceIte] at hhit ⊢
      have hst : m.stamps[idx.toNat]! = epoch := by
        cases hb : (m.stamps[idx.toNat]! != epoch) with
        | true => exact absurd hb hstNe
        | false => exact (bneU32_eq_false _ _).mp hb
      by_cases hkEq : ((m.keysLo[idx.toNat]! == key64Lo k) && (m.keysHi[idx.toNat]! == key64Hi k)) = true
      · simp only [hkEq, ↓reduceIte] at hhit ⊢
        rw [Bool.and_eq_true] at hkEq
        have hk : key64Join m.keysLo[idx.toNat]! m.keysHi[idx.toNat]! = k :=
          key64_lo_hi_eq ((beqU32_eq_true _ _).mp hkEq.1) ((beqU32_eq_true _ _).mp hkEq.2)
        by_cases hgate : (u32Le m.reqLim[idx.toNat]! taskLimit &&
            capsCompatible m.caps[idx.toNat]! taskCaps) = true
        · simp only [hgate, ↓reduceIte] at hhit ⊢
          rw [Bool.and_eq_true, u32Le_eq_true] at hgate
          refine ⟨hgate.1, m.caps[idx.toNat]!, hgate.2, ?_⟩
          have hp := hP idx.toNat hidx hst
          rwa [hk] at hp
        · simp only [hgate, Bool.false_eq_true, ↓reduceIte, epochHit32_miss_isHit] at hhit
      · simp only [hkEq, Bool.false_eq_true, ↓reduceIte] at hhit ⊢
        exact probeGetLoop_sound hinv taskLimit taskCaps k fuel
          ((idx + (1 : UInt32)) &&& m.mask) (u32_and_mask_lt hmask) hhit

theorem getHit_sound {m : EpochMap64}
    {P : UInt64 → UInt32 → UInt32 → UInt32 → Prop} {epoch : UInt32}
    (hinv : m.Inv P epoch) (k : UInt64) (taskLimit taskCaps : UInt32)
    (hhit : (m.getHit k epoch taskLimit taskCaps).isHit = true) :
    (m.getHit k epoch taskLimit taskCaps).reqLim.toNat ≤ taskLimit.toNat ∧
    ∃ cp : UInt32, capsCompatible cp taskCaps = true ∧
      P (k &&& keyMask63) (m.getHit k epoch taskLimit taskCaps).val
        (m.getHit k epoch taskLimit taskCaps).reqLim cp := by
  unfold Ix.ConIx.EpochMap64.getHit at hhit ⊢
  dsimp only at hhit ⊢
  by_cases hskip : ((epoch == (0 : UInt32)) || Nat.beq m.keysLo.size 0) = true
  · simp only [hskip, ↓reduceIte, epochHit32_miss_isHit] at hhit
    exact Bool.noConfusion hhit
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hhit ⊢
    exact probeGetLoop_sound hinv taskLimit taskCaps (k &&& keyMask63) m.maxProbe.toNat
      (hash64 (k &&& keyMask63) &&& m.mask) (u32_and_mask_lt hinv.1.2.2.2.2.2.2) hhit

theorem getRaw_sound {m : EpochMap64}
    {P : UInt64 → UInt32 → UInt32 → UInt32 → Prop} {epoch : UInt32}
    (hinv : m.Inv P epoch) (k : UInt64) (taskLimit taskCaps : UInt32)
    (hfound : m.getRaw k epoch taskLimit taskCaps ≠ notFound32) :
    ∃ rLim cp : UInt32, rLim.toNat ≤ taskLimit.toNat ∧ capsCompatible cp taskCaps = true ∧
      P (k &&& keyMask63) (m.getRaw k epoch taskLimit taskCaps) rLim cp := by
  have hhit : (m.getHit k epoch taskLimit taskCaps).isHit = true := by
    unfold Ix.ConIx.EpochMap64.getRaw at hfound
    unfold EpochHit32.isHit
    exact (bneU32_eq_true _ _).mpr hfound
  obtain ⟨hle, cp, hcp, hP⟩ := getHit_sound hinv k taskLimit taskCaps hhit
  exact ⟨_, cp, hle, hcp, hP⟩

theorem probeSessionGetLoop_sound {m : EpochMap64}
    {P : UInt64 → UInt32 → UInt32 → UInt32 → Prop} {epoch : UInt32}
    (hinv : m.Inv P epoch) (k : UInt64) :
    ∀ (fuel : Nat) (idx : UInt32), idx.toNat < m.keysLo.size →
      let v := probeSessionGetLoop m.keysLo m.keysHi m.vals m.stamps m.mask epoch (key64Lo k) (key64Hi k) fuel idx
      v ≠ notFound32 → ∃ rLim cp : UInt32, P k v rLim cp
  | 0, _, _, hne => by
    simp [probeSessionGetLoop] at hne
  | fuel + 1, idx, hidx, hne => by
    have ⟨⟨_, hhiSz, hvSz, _, _, hsSz, hmask⟩, _, hP⟩ := hinv
    have hidxHi : idx.toNat < m.keysHi.size := hhiSz ▸ hidx
    have hidxS : idx.toNat < m.stamps.size := hsSz ▸ hidx
    have hidxV : idx.toNat < m.vals.size := hvSz ▸ hidx
    unfold probeSessionGetLoop at hne ⊢
    dsimp only at hne ⊢
    rw [array_getD_eq_getElem! _ _ _ hidxS, array_getD_eq_getElem! _ _ _ hidx,
        array_getD_eq_getElem! _ _ _ hidxHi,
        array_getD_eq_getElem! _ _ _ hidxV, u32_or_zero, u32_or_zero, u32_or_zero, u32_or_zero] at hne ⊢
    by_cases hstNe : (m.stamps[idx.toNat]! != epoch) = true
    · simp only [hstNe, ↓reduceIte] at hne
      exact absurd rfl hne
    · simp only [hstNe, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      have hst : m.stamps[idx.toNat]! = epoch := by
        cases hb : (m.stamps[idx.toNat]! != epoch) with
        | true => exact absurd hb hstNe
        | false => exact (bneU32_eq_false _ _).mp hb
      by_cases hkEq : ((m.keysLo[idx.toNat]! == key64Lo k) && (m.keysHi[idx.toNat]! == key64Hi k)) = true
      · simp only [hkEq, ↓reduceIte] at hne ⊢
        rw [Bool.and_eq_true] at hkEq
        have hk : key64Join m.keysLo[idx.toNat]! m.keysHi[idx.toNat]! = k :=
          key64_lo_hi_eq ((beqU32_eq_true _ _).mp hkEq.1) ((beqU32_eq_true _ _).mp hkEq.2)
        refine ⟨m.reqLim[idx.toNat]!, m.caps[idx.toNat]!, ?_⟩
        have hp := hP idx.toNat hidx hst
        rwa [hk] at hp
      · simp only [hkEq, Bool.false_eq_true, ↓reduceIte] at hne ⊢
        exact probeSessionGetLoop_sound hinv k fuel
          ((idx + (1 : UInt32)) &&& m.mask) (u32_and_mask_lt hmask) hne

theorem getSessionRaw_sound {m : EpochMap64}
    {P : UInt64 → UInt32 → UInt32 → UInt32 → Prop} {epoch : UInt32}
    (hinv : m.Inv P epoch) (k : UInt64)
    (hfound : m.getSessionRaw k epoch ≠ notFound32) :
    ∃ rLim cp : UInt32, P (k &&& keyMask63) (m.getSessionRaw k epoch) rLim cp := by
  unfold Ix.ConIx.EpochMap64.getSessionRaw at hfound ⊢
  dsimp only at hfound ⊢
  by_cases hskip : ((epoch == (0 : UInt32)) || Nat.beq m.keysLo.size 0) = true
  · simp only [hskip, ↓reduceIte] at hfound
    exact absurd rfl hfound
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hfound ⊢
    exact probeSessionGetLoop_sound hinv (k &&& keyMask63) m.maxProbe.toNat
      (hash64 (k &&& keyMask63) &&& m.mask) (u32_and_mask_lt hinv.1.2.2.2.2.2.2) hfound

theorem insert_wellFormed {m : EpochMap64} (hwf : m.WellFormed) (k : UInt64)
    (v rLim cSnap epoch : UInt32) :
    (m.insert k v rLim cSnap epoch).WellFormed := by
  rcases m with ⟨keysLo, keysHi, vals, reqLim, caps, stamps, mask, maxProbe⟩
  unfold Ix.ConIx.EpochMap64.insert
  split
  · exact hwf
  · obtain ⟨hpos, hhi, hv, hr, hc, hs, hm⟩ := hwf
    refine ⟨by simpa [Array.size_setIfInBounds] using hpos,
      by simp [Array.size_setIfInBounds, hhi],
      by simp [Array.size_setIfInBounds, hv],
      by simp [Array.size_setIfInBounds, hr],
      by simp [Array.size_setIfInBounds, hc],
      by simp [Array.size_setIfInBounds, hs],
      by simp [Array.size_setIfInBounds, hm]⟩

theorem insert_stampsBounded {m : EpochMap64} {epoch : UInt32}
    (hb : m.StampsBounded epoch) (k : UInt64) (v rLim cSnap : UInt32) :
    (m.insert k v rLim cSnap epoch).StampsBounded epoch := by
  rcases m with ⟨keysLo, keysHi, vals, reqLim, caps, stamps, mask, maxProbe⟩
  unfold Ix.ConIx.EpochMap64.insert
  split
  · exact hb
  · intro i hi
    simp only [Array.size_setIfInBounds, u32_or_zero] at hi ⊢
    rw [array_setIfInBounds_getElem! _ _ i _ hi]
    split
    · simp
    · exact hb i hi

theorem insert_inv {m : EpochMap64}
    {P : UInt64 → UInt32 → UInt32 → UInt32 → Prop} {epoch : UInt32}
    (hinv : m.Inv P epoch) {k : UInt64} {v rLim cSnap : UInt32}
    (hPnew : P (k &&& keyMask63) v rLim cSnap) :
    (m.insert k v rLim cSnap epoch).Inv P epoch := by
  refine ⟨insert_wellFormed hinv.1 k v rLim cSnap epoch,
    insert_stampsBounded hinv.2.1 k v rLim cSnap, ?_⟩
  rcases m with ⟨keysLo, keysHi, vals, reqLim, caps, stamps, mask, maxProbe⟩
  unfold Ix.ConIx.EpochMap64.insert
  split
  · exact hinv.2.2
  · obtain ⟨⟨hpos, hhi, hv, hr, hc, hs, hmask⟩, _, hPold⟩ := hinv
    intro i hi hst
    simp only [Array.size_setIfInBounds, u32_or_zero] at hi hst ⊢
    let k' := k &&& keyMask63
    let s := (probeFindSlotLoop keysLo keysHi stamps mask epoch (key64Lo k') (key64Hi k')
      (hash64 k' &&& mask) maxProbe.toNat (hash64 k' &&& mask)).toNat
    rw [array_setIfInBounds_getElem! keysLo s i (key64Lo k') hi,
        array_setIfInBounds_getElem! keysHi s i (key64Hi k') (hhi ▸ hi),
        array_setIfInBounds_getElem! vals s i v (hv ▸ hi),
        array_setIfInBounds_getElem! reqLim s i rLim (hr ▸ hi),
        array_setIfInBounds_getElem! caps s i cSnap (hc ▸ hi)]
    rw [array_setIfInBounds_getElem! stamps s i epoch (hs ▸ hi)] at hst
    by_cases his : i = s
    · simp only [his, ↓reduceIte, key64Join_lo_hi]; exact hPnew
    · simp only [his, ↓reduceIte] at hst ⊢
      exact hPold i hi hst

theorem insertSession_wellFormed {m : EpochMap64} (hwf : m.WellFormed) (k : UInt64)
    (v epoch : UInt32) :
    (m.insertSession k v epoch).WellFormed := by
  rcases m with ⟨keysLo, keysHi, vals, reqLim, caps, stamps, mask, maxProbe⟩
  unfold Ix.ConIx.EpochMap64.insertSession
  split
  · exact hwf
  · obtain ⟨hpos, hhi, hv, hr, hc, hs, hm⟩ := hwf
    refine ⟨by simpa [Array.size_setIfInBounds] using hpos,
      by simp [Array.size_setIfInBounds, hhi],
      by simp [Array.size_setIfInBounds, hv],
      by simp [Array.size_setIfInBounds, hr],
      by simp [Array.size_setIfInBounds, hc],
      by simp [Array.size_setIfInBounds, hs],
      by simp [Array.size_setIfInBounds, hm]⟩

theorem insertSession_stampsBounded {m : EpochMap64} {epoch : UInt32}
    (hb : m.StampsBounded epoch) (k : UInt64) (v : UInt32) :
    (m.insertSession k v epoch).StampsBounded epoch := by
  rcases m with ⟨keysLo, keysHi, vals, reqLim, caps, stamps, mask, maxProbe⟩
  unfold Ix.ConIx.EpochMap64.insertSession
  split
  · exact hb
  · intro i hi
    simp only [Array.size_setIfInBounds, u32_or_zero] at hi ⊢
    rw [array_setIfInBounds_getElem! _ _ i _ hi]
    split
    · simp
    · exact hb i hi

theorem insertSession_inv {m : EpochMap64}
    {P : UInt64 → UInt32 → UInt32 → UInt32 → Prop} {epoch : UInt32}
    (hinv : m.Inv P epoch) {k : UInt64} {v : UInt32}
    (hPnew : ∀ rLim cSnap : UInt32, P (k &&& keyMask63) v rLim cSnap) :
    (m.insertSession k v epoch).Inv P epoch := by
  refine ⟨insertSession_wellFormed hinv.1 k v epoch,
    insertSession_stampsBounded hinv.2.1 k v, ?_⟩
  rcases m with ⟨keysLo, keysHi, vals, reqLim, caps, stamps, mask, maxProbe⟩
  unfold Ix.ConIx.EpochMap64.insertSession
  split
  · exact hinv.2.2
  · obtain ⟨⟨hpos, hhi, hv, hr, hc, hs, hmask⟩, _, hPold⟩ := hinv
    intro i hi hst
    simp only [Array.size_setIfInBounds, u32_or_zero] at hi hst ⊢
    let k' := k &&& keyMask63
    let s := (probeFindSlotLoop keysLo keysHi stamps mask epoch (key64Lo k') (key64Hi k')
      (hash64 k' &&& mask) maxProbe.toNat (hash64 k' &&& mask)).toNat
    rw [array_setIfInBounds_getElem! keysLo s i (key64Lo k') hi,
        array_setIfInBounds_getElem! keysHi s i (key64Hi k') (hhi ▸ hi),
        array_setIfInBounds_getElem! vals s i v (hv ▸ hi)]
    rw [array_setIfInBounds_getElem! stamps s i epoch (hs ▸ hi)] at hst
    by_cases his : i = s
    · simp only [his, ↓reduceIte, key64Join_lo_hi]; exact hPnew _ _
    · simp only [his, ↓reduceIte] at hst ⊢
      exact hPold i hi hst

theorem inv_bump_epoch {m : EpochMap64} {epoch : UInt32}
    (hwf : m.WellFormed) (hb : m.StampsBounded epoch) (hnoWrap : epoch ≠ maxEpoch32)
    (P' : UInt64 → UInt32 → UInt32 → UInt32 → Prop) :
    m.Inv P' (epoch + (1 : UInt32)) := by
  have hspec := nextEpoch_spec epoch
  have hnot : (nextEpoch epoch).2 = false := by
    unfold nextEpoch
    have hne : beqU32 epoch maxEpoch32 = false := (beqU32_eq_false _ _).mpr hnoWrap
    simp [BEq.beq, hne]
  have ⟨_, hepEq, hlt⟩ := hspec.2.1 hnot
  have hlt' : epoch.toNat < (epoch + (1 : UInt32)).toNat := hepEq ▸ hlt
  refine ⟨hwf, fun i hi => Nat.le_trans (hb i hi) (Nat.le_of_lt hlt'), ?_⟩
  intro i hi hst
  have hle := hb i (hwf.2.2.2.2.2.1 ▸ hi)
  rw [hst] at hle
  omega

theorem clearStamps_wellFormed {m : EpochMap64} (hwf : m.WellFormed) :
    m.clearStamps.WellFormed := by
  rcases m with ⟨keysLo, keysHi, vals, reqLim, caps, stamps, mask, maxProbe⟩
  obtain ⟨hpos, hhi, hv, hr, hc, hs, hm⟩ := hwf
  exact ⟨hpos, hhi, hv, hr, hc, by simpa [Ix.ConIx.EpochMap64.clearStamps, clearArray32_size] using hs, hm⟩

theorem clearStamps_stampsBounded (m : EpochMap64) (epoch : UInt32) :
    m.clearStamps.StampsBounded epoch := by
  rcases m with ⟨keysLo, keysHi, vals, reqLim, caps, stamps, mask, maxProbe⟩
  intro i hi
  simp only [Ix.ConIx.EpochMap64.clearStamps, clearArray32_size] at hi ⊢
  rw [clearArray32_getElem! stamps hi]
  exact Nat.zero_le _

theorem clearStamps_inv {m : EpochMap64} (hwf : m.WellFormed)
    {epoch' : UInt32} (hep : epoch' ≠ (0 : UInt32))
    (P' : UInt64 → UInt32 → UInt32 → UInt32 → Prop) :
    m.clearStamps.Inv P' epoch' := by
  refine ⟨clearStamps_wellFormed hwf, clearStamps_stampsBounded m epoch', ?_⟩
  rcases m with ⟨keysLo, keysHi, vals, reqLim, caps, stamps, mask, maxProbe⟩
  intro i hi hst
  simp only [Ix.ConIx.EpochMap64.clearStamps] at hst
  rw [clearArray32_getElem! stamps (hwf.2.2.2.2.2.1 ▸ hi)] at hst
  exact absurd hst.symm hep

theorem getHit_after_bump_miss {m : EpochMap64} {epoch : UInt32}
    (hwf : m.WellFormed) (hb : m.StampsBounded epoch) (hnoWrap : epoch ≠ maxEpoch32)
    (k : UInt64) (taskLimit taskCaps : UInt32) :
    (m.getHit k (epoch + (1 : UInt32)) taskLimit taskCaps).isHit = false := by
  cases h : (m.getHit k (epoch + (1 : UInt32)) taskLimit taskCaps).isHit with
  | false => rfl
  | true =>
    have hinv := inv_bump_epoch hwf hb hnoWrap (fun _ _ _ _ => False)
    obtain ⟨_, _, _, hF⟩ := getHit_sound hinv k taskLimit taskCaps h
    exact False.elim hF

theorem getHit_after_clearStamps_miss {m : EpochMap64} (hwf : m.WellFormed)
    {epoch' : UInt32} (hep : epoch' ≠ (0 : UInt32)) (k : UInt64) (taskLimit taskCaps : UInt32) :
    (m.clearStamps.getHit k epoch' taskLimit taskCaps).isHit = false := by
  cases h : (m.clearStamps.getHit k epoch' taskLimit taskCaps).isHit with
  | false => rfl
  | true =>
    have hinv := clearStamps_inv hwf hep (fun _ _ _ _ => False)
    obtain ⟨_, _, _, hF⟩ := getHit_sound hinv k taskLimit taskCaps h
    exact False.elim hF

theorem getHit_weaken_sound {m : EpochMap64} {epoch : UInt32}
    {ValidAt : UInt32 → UInt32 → UInt64 → UInt32 → Prop}
    (hmono : ∀ {l₁ l₂ c₁ c₂ k v}, l₁.toNat ≤ l₂.toNat → capsCompatible c₁ c₂ = true →
      ValidAt l₁ c₁ k v → ValidAt l₂ c₂ k v)
    (hinv : m.Inv (fun k v rLim cp => ValidAt rLim cp k v) epoch)
    (k : UInt64) (taskLimit taskCaps : UInt32)
    (hhit : (m.getHit k epoch taskLimit taskCaps).isHit = true) :
    (m.getHit k epoch taskLimit taskCaps).reqLim.toNat ≤ taskLimit.toNat ∧
    ValidAt taskLimit taskCaps (k &&& keyMask63) (m.getHit k epoch taskLimit taskCaps).val := by
  obtain ⟨hle, cp, hcp, hvalid⟩ := getHit_sound hinv k taskLimit taskCaps hhit
  exact ⟨hle, hmono hle hcp hvalid⟩

end EpochMap64

/-! ## Direct Positive-Cache Weakening into `IxCK.Kernel.Rules` (`AnTT` / Gratzer Anti-Bug Bridge) -/

/-- A prefix-monotone family of `IxCK` environments indexed by `declLimit : Nat`. -/
def PrefixEnvFamily (envAt : Nat → Env .anon) : Prop :=
  ∀ {l₁ l₂ : Nat}, l₁ ≤ l₂ → EnvExt (envAt l₁) (envAt l₂)

theorem epochMap32_red_weaken {envAt : Nat → Env .anon} (hfam : PrefixEnvFamily envAt)
    {decode : UInt32 → Expr .anon} {m : EpochMap32} {epoch : UInt32} {d : Nat}
    (hinv : m.Inv (fun k v rLim _ => Red (envAt rLim.toNat) d (decode k) (decode v)) epoch)
    {k taskLimit taskCaps : UInt32}
    (hhit : (m.getHit k epoch taskLimit taskCaps).isHit = true) :
    (m.getHit k epoch taskLimit taskCaps).reqLim.toNat ≤ taskLimit.toNat ∧
    Red (envAt taskLimit.toNat) d (decode k)
      (decode (m.getHit k epoch taskLimit taskCaps).val) := by
  obtain ⟨hle, _, _, hred⟩ := EpochMap32.getHit_sound hinv k taskLimit taskCaps hhit
  exact ⟨hle, hred.weaken (hfam hle)⟩

theorem epochMap32_infer_weaken {envAt : Nat → Env .anon} (hfam : PrefixEnvFamily envAt)
    {decode : UInt32 → Expr .anon} {m : EpochMap32} {epoch : UInt32} {g : Grade} {d : Nat}
    (hinv : m.Inv (fun k v rLim _ => Infer (envAt rLim.toNat) g d (decode k) (decode v)) epoch)
    {k taskLimit taskCaps : UInt32}
    (hhit : (m.getHit k epoch taskLimit taskCaps).isHit = true) :
    (m.getHit k epoch taskLimit taskCaps).reqLim.toNat ≤ taskLimit.toNat ∧
    Infer (envAt taskLimit.toNat) g d (decode k)
      (decode (m.getHit k epoch taskLimit taskCaps).val) := by
  obtain ⟨hle, _, _, hinf⟩ := EpochMap32.getHit_sound hinv k taskLimit taskCaps hhit
  exact ⟨hle, hinf.weaken (hfam hle)⟩

theorem epochMap64_defEq_weaken {envAt : Nat → Env .anon} (hfam : PrefixEnvFamily envAt)
    {decode : UInt32 → Expr .anon} {m : EpochMap64} {epoch : UInt32} {d : Nat}
    (hinv : m.Inv (fun key v rLim _ =>
      v = acceptVerdict32 →
      ∀ a b : UInt32, a.toNat < 2 ^ 30 → b.toNat < 2 ^ 30 →
        key = packPair30 a b →
        DefEq (envAt rLim.toNat) d (decode a) (decode b)) epoch)
    {a b taskLimit taskCaps : UInt32}
    (ha : a.toNat < 2 ^ 30) (hb : b.toNat < 2 ^ 30)
    (hhit : (m.getHit (packPair30 a b) epoch taskLimit taskCaps).isHit = true)
    (hacc : (m.getHit (packPair30 a b) epoch taskLimit taskCaps).val = acceptVerdict32) :
    (m.getHit (packPair30 a b) epoch taskLimit taskCaps).reqLim.toNat ≤ taskLimit.toNat ∧
    DefEq (envAt taskLimit.toNat) d (decode a) (decode b) := by
  obtain ⟨hle, _, _, hP⟩ := EpochMap64.getHit_sound hinv (packPair30 a b) taskLimit taskCaps hhit
  have hde := hP hacc a b ha hb (packPair30_and_keyMask63 a b)
  exact ⟨hle, hde.weaken (hfam hle)⟩

end Ix.ConIx.Verify
