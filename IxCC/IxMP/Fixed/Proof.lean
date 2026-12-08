import IxMP.Fixed.Ops

/-!
# Functional refinement proofs for constant-time fixed-width limbs (`IxMP.Fixed.Proof`)

Exact refinement theorems against `Nat` arithmetic (modulo `2^k` and modulus `m`) for all
operations in `IxMP.Fixed.Ops`:

* Constant-time word primitives (`ctSelect_true`, `ctSelect_false`, `ctSwap_spec`, `ctEq_iff`,
  `ctLt_iff`, `adcU64_spec`, `sbbU64_spec`, `macU64_spec`).
* `U128`, `U256`, `U384`, `U512` limb arithmetic (`toNat_addWithCarry`, `toNat_subWithBorrow`,
  `toNat_addMod`, `toNat_subMod`, `ctSelect`, `ctSwap`, `ctEq`, `ctLt`) and widening products
  (`U128.toNat_mul`, `U256.toNat_mul`).
* Constant-time 256-bit Montgomery arithmetic (`montN0_spec`, `montReduce256_spec`,
  `montMul256_spec`, `montRoundTrip_spec`).
* Constant-time 256-bit Barrett reduction (`barrettMu256_toNat`, `barrettReduce256_spec`).
-/

set_option autoImplicit false

namespace IxMP.Fixed

/-! ## Word-level bitwise and constant-time primitive proofs -/

theorem ctMask_true : ctMask true = ctAllOnes := rfl

theorem ctMask_false : ctMask false = 0 := rfl

theorem ctMaskBit_zero : ctMaskBit 0 = 0 := rfl

theorem ctMaskBit_one : ctMaskBit 1 = ctAllOnes := rfl

private theorem zero_ne_ctAllOnes : (0 : UInt64) ≠ ctAllOnes := by decide

private theorem u64_and_allOnes (x : UInt64) : x &&& ctAllOnes = x := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_and]
  have h : ctAllOnes.toBitVec = BitVec.allOnes 64 := by decide
  rw [h, BitVec.and_allOnes]

private theorem u64_and_zero (x : UInt64) : x &&& 0 = 0 := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_and]
  exact BitVec.and_zero

private theorem u64_xor_zero (x : UInt64) : x ^^^ 0 = x := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_xor]
  exact BitVec.xor_zero

private theorem u64_xor_cancel_left (a b : UInt64) : b ^^^ (a ^^^ b) = a := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_xor]
  rw [BitVec.xor_comm a.toBitVec b.toBitVec, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem u64_xor_cancel_right (a b : UInt64) : a ^^^ (a ^^^ b) = b := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_xor]
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem u64_xor_eq_zero_iff (a b : UInt64) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have hb : a.toBitVec ^^^ b.toBitVec = 0#64 := by
      simpa [UInt64.toBitVec_xor] using congrArg UInt64.toBitVec h
    exact UInt64.toBitVec_inj.mp (BitVec.xor_eq_zero_iff.mp hb)
  · intro h
    subst h
    apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_xor]
    exact BitVec.xor_self

private theorem u64_or_eq_zero_iff (a b : UInt64) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hv : a.toBitVec ||| b.toBitVec = 0#64 := by
      simpa [UInt64.toBitVec_or] using congrArg UInt64.toBitVec h
    have hz : (0 : UInt64).toBitVec = 0#64 := rfl
    constructor
    · apply UInt64.toBitVec_inj.mp
      rw [hz]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbi := congrArg (fun v => v.getLsbD i) hv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hbi
      rw [BitVec.getLsbD_zero]
      exact hbi.1
    · apply UInt64.toBitVec_inj.mp
      rw [hz]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbi := congrArg (fun v => v.getLsbD i) hv
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hbi
      rw [BitVec.getLsbD_zero]
      exact hbi.2
  · rintro ⟨ha, hb⟩
    subst ha hb
    rfl

private theorem u64_shr63_toNat (x : UInt64) : (x >>> 63).toNat = x.toNat / 2 ^ 63 := by
  have h := IxMP.Word.toNat_shr x 63 (by decide)
  simpa using h

private theorem u64_shr63_le_one (x : UInt64) : (x >>> 63).toNat ≤ 1 := by
  rw [u64_shr63_toNat]
  have hx := UInt64.toNat_lt x
  omega

private theorem u64_eq_zero_or_one {x : UInt64} (h : x.toNat ≤ 1) : x = 0 ∨ x = 1 := by
  by_cases h0 : x.toNat = 0
  · left; exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; exact h0)
  · right; exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_one]; omega)

private theorem u64_shr63_cases (x : UInt64) : x >>> 63 = 0 ∨ x >>> 63 = 1 :=
  u64_eq_zero_or_one (u64_shr63_le_one x)

private theorem u64_or_shr63 (x y : UInt64) : (x ||| y) >>> 63 = (x >>> 63) ||| (y >>> 63) := by
  apply UInt64.toNat_inj.mp
  rw [u64_shr63_toNat, UInt64.toNat_or, UInt64.toNat_or, u64_shr63_toNat, u64_shr63_toNat]
  simp only [← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight, Nat.testBit_or]

private theorem u64_xor_shr63 (x y : UInt64) : (x ^^^ y) >>> 63 = (x >>> 63) ^^^ (y >>> 63) := by
  apply UInt64.toNat_inj.mp
  rw [u64_shr63_toNat, UInt64.toNat_xor, UInt64.toNat_xor, u64_shr63_toNat, u64_shr63_toNat]
  simp only [← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight, Nat.testBit_xor]

private theorem u64_and_one_toNat (x : UInt64) : (x &&& 1).toNat = x.toNat % 2 := by
  rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod]

private theorem u64_and_one_of_le_one {x : UInt64} (h : x.toNat ≤ 1) :
    (x &&& 1).toNat = x.toNat := by
  rw [u64_and_one_toNat]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

theorem ctSelectU64_true (a b : UInt64) : ctSelectU64 (ctMask true) a b = a := by
  unfold ctSelectU64
  rw [ctMask_true, u64_and_allOnes, u64_xor_cancel_left]

theorem ctSelectU64_false (a b : UInt64) : ctSelectU64 (ctMask false) a b = b := by
  unfold ctSelectU64
  rw [ctMask_false, u64_and_zero, u64_xor_zero]

theorem ctSelect_true (a b : UInt64) : ctSelectU64 (ctMask true) a b = a :=
  ctSelectU64_true a b

theorem ctSelect_false (a b : UInt64) : ctSelectU64 (ctMask false) a b = b :=
  ctSelectU64_false a b

theorem ctSwapU64_true (a b : UInt64) : ctSwapU64 (ctMask true) a b = (b, a) := by
  unfold ctSwapU64
  simp only [ctMask_true, u64_and_allOnes, u64_xor_cancel_right, u64_xor_cancel_left]

theorem ctSwapU64_false (a b : UInt64) : ctSwapU64 (ctMask false) a b = (a, b) := by
  unfold ctSwapU64
  simp only [ctMask_false, u64_and_zero, u64_xor_zero]

theorem ctSwapU64_spec (c : Bool) (a b : UInt64) :
    ctSwapU64 (ctMask c) a b = if c then (b, a) else (a, b) := by
  cases c
  · exact ctSwapU64_false a b
  · exact ctSwapU64_true a b

theorem ctSwap_spec (c : Bool) (a b : UInt64) :
    ctSwapU64 (ctMask c) a b = if c then (b, a) else (a, b) :=
  ctSwapU64_spec c a b

theorem ctIsNonZeroBit_eq (x : UInt64) :
    ctIsNonZeroBit x = if x = 0 then 0 else 1 := by
  unfold ctIsNonZeroBit
  rw [u64_or_shr63]
  by_cases hx : x = 0
  · subst hx; rfl
  · rw [ite_eq_right hx]
    have hxPos : 0 < x.toNat := by
      cases hxn : x.toNat with
      | zero =>
        exfalso
        exact hx (UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; exact hxn))
      | succ k => omega
    have hxLt := UInt64.toNat_lt x
    have hneg : (0 - x).toNat = 2 ^ 64 - x.toNat := by
      rw [UInt64.toNat_sub, UInt64.toNat_zero]
      omega
    rcases u64_shr63_cases x with h1 | h1 <;> rcases u64_shr63_cases (0 - x) with h2 | h2
    · have h1n : x.toNat / 2 ^ 63 = 0 := by
        have := congrArg UInt64.toNat h1
        rw [u64_shr63_toNat, UInt64.toNat_zero] at this
        exact this
      have h2n : (0 - x).toNat / 2 ^ 63 = 0 := by
        have := congrArg UInt64.toNat h2
        rw [u64_shr63_toNat, UInt64.toNat_zero] at this
        exact this
      omega
    · rw [h1, h2]; rfl
    · rw [h1, h2]; rfl
    · rw [h1, h2]; rfl

theorem ctIsZeroMask_eq (x : UInt64) :
    ctIsZeroMask x = ctMask (decide (x = 0)) := by
  unfold ctIsZeroMask
  rw [ctIsNonZeroBit_eq]
  by_cases hx : x = 0
  · rw [ite_eq_left hx, decide_eq_true hx]; rfl
  · rw [ite_eq_right hx, decide_eq_false hx]; rfl

theorem ctIsNonZeroMask_eq (x : UInt64) :
    ctIsNonZeroMask x = ctMask (decide (x ≠ 0)) := by
  unfold ctIsNonZeroMask
  rw [ctIsNonZeroBit_eq]
  by_cases hx : x = 0
  · rw [ite_eq_left hx, decide_eq_false (by intro h; exact h hx)]; rfl
  · rw [ite_eq_right hx, decide_eq_true hx]; rfl

theorem ctEqU64_eq (a b : UInt64) : ctEqU64 a b = ctMask (decide (a = b)) := by
  unfold ctEqU64
  rw [ctIsZeroMask_eq]
  by_cases h : a = b
  · have h0 : a ^^^ b = 0 := (u64_xor_eq_zero_iff a b).mpr h
    rw [decide_eq_true h, decide_eq_true h0]
  · have h0 : a ^^^ b ≠ 0 := fun he => h ((u64_xor_eq_zero_iff a b).mp he)
    rw [decide_eq_false h, decide_eq_false h0]

theorem ctEqU64_iff (a b : UInt64) : ctEqU64 a b = ctMask true ↔ a = b := by
  rw [ctEqU64_eq]
  by_cases h : a = b
  · simp [h]
  · rw [decide_eq_false h, ctMask_false, ctMask_true]
    exact ⟨fun he => absurd he zero_ne_ctAllOnes, fun he => absurd he h⟩

theorem ctEq_iff (a b : UInt64) : ctEqU64 a b = ctMask true ↔ a = b :=
  ctEqU64_iff a b

theorem ctLtBitU64_eq (a b : UInt64) :
    ctLtBitU64 a b = if a.toNat < b.toNat then 1 else 0 := by
  unfold ctLtBitU64
  rw [u64_xor_shr63, u64_or_shr63, u64_xor_shr63, u64_xor_shr63]
  have haLt := UInt64.toNat_lt a
  have hbLt := UInt64.toNat_lt b
  have hsub : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := UInt64.toNat_sub a b
  rcases u64_shr63_cases a with ha | ha <;>
  rcases u64_shr63_cases b with hb | hb <;>
  rcases u64_shr63_cases (a - b) with hs | hs
  all_goals
    have han := congrArg UInt64.toNat ha
    have hbn := congrArg UInt64.toNat hb
    have hsn := congrArg UInt64.toNat hs
    rw [u64_shr63_toNat] at han hbn hsn
    simp only [UInt64.toNat_zero, UInt64.toNat_one] at han hbn hsn
    rw [ha, hb, hs]
    by_cases hlt : a.toNat < b.toNat
    · rw [ite_eq_left hlt]
      first | rfl | omega
    · rw [ite_eq_right hlt]
      first | rfl | omega

theorem ctLtBitU64_toNat (a b : UInt64) :
    (ctLtBitU64 a b).toNat = if a.toNat < b.toNat then 1 else 0 := by
  rw [ctLtBitU64_eq]
  split <;> rfl

theorem ctLtU64_eq (a b : UInt64) :
    ctLtU64 a b = ctMask (decide (a.toNat < b.toNat)) := by
  unfold ctLtU64
  rw [ctLtBitU64_eq]
  by_cases h : a.toNat < b.toNat
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

theorem ctLtU64_iff (a b : UInt64) :
    ctLtU64 a b = ctMask true ↔ a.toNat < b.toNat := by
  rw [ctLtU64_eq]
  by_cases h : a.toNat < b.toNat
  · simp [h]
  · rw [decide_eq_false h, ctMask_false, ctMask_true]
    exact ⟨fun he => absurd he zero_ne_ctAllOnes, fun he => absurd he h⟩

theorem ctLt_iff (a b : UInt64) :
    ctLtU64 a b = ctMask true ↔ a.toNat < b.toNat :=
  ctLtU64_iff a b

theorem adcU64_spec (a b cin : UInt64) :
    (adcU64 a b cin).1.toNat + (adcU64 a b cin).2.toNat * 2 ^ 64 =
      a.toNat + b.toNat + (cin &&& 1).toNat ∧
    (adcU64 a b cin).2.toNat ≤ 1 := by
  unfold adcU64
  dsimp only
  have ha := UInt64.toNat_lt a
  have hb := UInt64.toNat_lt b
  have hc : (cin &&& 1).toNat ≤ 1 := by rw [u64_and_one_toNat]; omega
  have hs1 : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := UInt64.toNat_add a b
  have hs2 : (a + b + (cin &&& 1)).toNat = ((a + b).toNat + (cin &&& 1).toNat) % 2 ^ 64 :=
    UInt64.toNat_add _ _
  rw [ctLtBitU64_eq, ctLtBitU64_eq]
  by_cases h1 : (a + b).toNat < a.toNat <;>
  by_cases h2 : (a + b + (cin &&& 1)).toNat < (a + b).toNat
  all_goals
    simp only [h1, h2, ↓reduceIte]
    have h00 : ((0 : UInt64) ||| 0).toNat = 0 := rfl
    have h01 : ((0 : UInt64) ||| 1).toNat = 1 := rfl
    have h10 : ((1 : UInt64) ||| 0).toNat = 1 := rfl
    have h11 : ((1 : UInt64) ||| 1).toNat = 1 := rfl
    omega

theorem sbbU64_spec (a b bin : UInt64) :
    (sbbU64 a b bin).1.toNat + b.toNat + (bin &&& 1).toNat =
      a.toNat + (sbbU64 a b bin).2.toNat * 2 ^ 64 ∧
    (sbbU64 a b bin).2.toNat ≤ 1 := by
  unfold sbbU64
  dsimp only
  have ha := UInt64.toNat_lt a
  have hb := UInt64.toNat_lt b
  have hbi : (bin &&& 1).toNat ≤ 1 := by rw [u64_and_one_toNat]; omega
  have hd1 : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := UInt64.toNat_sub a b
  have hd2 : (a - b - (bin &&& 1)).toNat = (2 ^ 64 - (bin &&& 1).toNat + (a - b).toNat) % 2 ^ 64 :=
    UInt64.toNat_sub _ _
  rw [ctLtBitU64_eq, ctLtBitU64_eq]
  by_cases h1 : a.toNat < b.toNat <;>
  by_cases h2 : (a - b).toNat < (bin &&& 1).toNat
  all_goals
    simp only [h1, h2, ↓reduceIte]
    have h00 : ((0 : UInt64) ||| 0).toNat = 0 := rfl
    have h01 : ((0 : UInt64) ||| 1).toNat = 1 := rfl
    have h10 : ((1 : UInt64) ||| 0).toNat = 1 := rfl
    have h11 : ((1 : UInt64) ||| 1).toNat = 1 := rfl
    omega

theorem macU64_spec (acc a b cin : UInt64) :
    (macU64 acc a b cin).1.toNat + (macU64 acc a b cin).2.toNat * 2 ^ 64 =
      acc.toNat + a.toNat * b.toNat + cin.toNat := by
  unfold macU64
  dsimp only
  have ha := UInt64.toNat_lt a
  have hb := UInt64.toNat_lt b
  have hacc := UInt64.toNat_lt acc
  have hcin := UInt64.toNat_lt cin
  have hloP := IxMP.Word.mulWideLo_toNat a b
  have hhiP := IxMP.Word.mulWideHi_toNat a b
  have hprod : (IxMP.Word.mulWideLo a b).toNat + (IxMP.Word.mulWideHi a b).toNat * 2 ^ 64 =
      a.toNat * b.toNat := by
    rw [hloP, hhiP]; exact Nat.mod_add_div' _ _
  have hab : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hs1 : (IxMP.Word.mulWideLo a b + acc).toNat =
      ((IxMP.Word.mulWideLo a b).toNat + acc.toNat) % 2 ^ 64 := UInt64.toNat_add _ _
  have hlo : (IxMP.Word.mulWideLo a b + acc + cin).toNat =
      ((IxMP.Word.mulWideLo a b + acc).toNat + cin.toNat) % 2 ^ 64 := UInt64.toNat_add _ _
  have hc1 := ctLtBitU64_toNat (IxMP.Word.mulWideLo a b + acc) (IxMP.Word.mulWideLo a b)
  have hc2 := ctLtBitU64_toNat (IxMP.Word.mulWideLo a b + acc + cin) (IxMP.Word.mulWideLo a b + acc)
  have hhi1 : (IxMP.Word.mulWideHi a b +
      ctLtBitU64 (IxMP.Word.mulWideLo a b + acc) (IxMP.Word.mulWideLo a b)).toNat =
      ((IxMP.Word.mulWideHi a b).toNat +
       (ctLtBitU64 (IxMP.Word.mulWideLo a b + acc) (IxMP.Word.mulWideLo a b)).toNat) % 2 ^ 64 :=
    UInt64.toNat_add _ _
  have hhi2 : (IxMP.Word.mulWideHi a b +
      ctLtBitU64 (IxMP.Word.mulWideLo a b + acc) (IxMP.Word.mulWideLo a b) +
      ctLtBitU64 (IxMP.Word.mulWideLo a b + acc + cin) (IxMP.Word.mulWideLo a b + acc)).toNat =
      ((IxMP.Word.mulWideHi a b +
        ctLtBitU64 (IxMP.Word.mulWideLo a b + acc) (IxMP.Word.mulWideLo a b)).toNat +
       (ctLtBitU64 (IxMP.Word.mulWideLo a b + acc + cin) (IxMP.Word.mulWideLo a b + acc)).toNat) % 2 ^ 64 :=
    UInt64.toNat_add _ _
  have hloLt := UInt64.toNat_lt (IxMP.Word.mulWideLo a b)
  split at hc1 <;> split at hc2 <;> omega

/-! ## Pure symbolic multi-limb arithmetic helpers (zero big-constant `omega`) -/

private theorem condSubMask_eq (carry borrow : UInt64)
    (hc : carry.toNat ≤ 1) (hb : borrow.toNat ≤ 1) :
    (0 - borrow) &&& (carry - 1) = ctMask (decide (carry.toNat = 0 ∧ borrow.toNat = 1)) := by
  rcases u64_eq_zero_or_one hc with rfl | rfl <;>
  rcases u64_eq_zero_or_one hb with rfl | rfl <;> decide

private theorem negBitMask_eq (b : UInt64) (hb : b.toNat ≤ 1) :
    0 - b = ctMask (decide (b.toNat = 1)) := by
  rcases u64_eq_zero_or_one hb with rfl | rfl <;> decide

private theorem limb_inj {a b c d K : Nat} (ha : a < K) (hc : c < K)
    (h : a + b * K = c + d * K) : a = c ∧ b = d := by
  have hm : a % K = c % K := by
    have h1 := congrArg (· % K) h
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h1
    exact h1
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at hm
  refine ⟨hm, ?_⟩
  rw [hm] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel h)

private theorem telescope2 {a b c d e f : Nat}
    (h1 : a + b = c) (h2 : d + e = b + f) :
    a + d + e = c + f := by omega

private theorem telescope_right {a b c d e : Nat}
    (h1 : a + b = c) (h2 : d = b + e) :
    a + d = c + e := by omega

private theorem mod_pow_split (n k m km : Nat) (hkm : k + m = km) :
    n % 2 ^ k + (n / 2 ^ k) % 2 ^ m * 2 ^ k = n % 2 ^ km := by
  subst hkm
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hm : 0 < 2 ^ m := Nat.two_pow_pos m
  have hr : n % 2 ^ k < 2 ^ k := Nat.mod_lt n hk
  have hr2 : (n / 2 ^ k) % 2 ^ m < 2 ^ m := Nat.mod_lt (n / 2 ^ k) hm
  have hlt : n % 2 ^ k + (n / 2 ^ k) % 2 ^ m * 2 ^ k < 2 ^ (k + m) := by
    rw [Nat.pow_add]
    have h1 : ((n / 2 ^ k) % 2 ^ m + 1) * 2 ^ k ≤ 2 ^ m * 2 ^ k :=
      Nat.mul_le_mul_right (2 ^ k) hr2
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [Nat.mul_comm (2 ^ k) (2 ^ m)]
    omega
  have hdecomp : n = (n % 2 ^ k + (n / 2 ^ k) % 2 ^ m * 2 ^ k) +
      ((n / 2 ^ k) / 2 ^ m) * 2 ^ (k + m) := by
    have h1 : n = n % 2 ^ k + (n / 2 ^ k) * 2 ^ k := by
      have := Nat.div_add_mod n (2 ^ k); rw [Nat.mul_comm] at this; omega
    have h2 : n / 2 ^ k = (n / 2 ^ k) % 2 ^ m + ((n / 2 ^ k) / 2 ^ m) * 2 ^ m := by
      have := Nat.div_add_mod (n / 2 ^ k) (2 ^ m); rw [Nat.mul_comm] at this; omega
    have h3 : (n / 2 ^ k) * 2 ^ k =
        (n / 2 ^ k) % 2 ^ m * 2 ^ k + ((n / 2 ^ k) / 2 ^ m) * 2 ^ (k + m) := by
      calc (n / 2 ^ k) * 2 ^ k
          = ((n / 2 ^ k) % 2 ^ m + ((n / 2 ^ k) / 2 ^ m) * 2 ^ m) * 2 ^ k :=
            congrArg (· * 2 ^ k) h2
        _ = (n / 2 ^ k) % 2 ^ m * 2 ^ k + ((n / 2 ^ k) / 2 ^ m) * (2 ^ m * 2 ^ k) := by
            rw [Nat.add_mul, Nat.mul_assoc]
        _ = (n / 2 ^ k) % 2 ^ m * 2 ^ k + ((n / 2 ^ k) / 2 ^ m) * 2 ^ (k + m) := by
            rw [Nat.mul_comm (2 ^ m) (2 ^ k), ← Nat.pow_add]
    omega
  have hmod : n % 2 ^ (k + m) = n % 2 ^ k + (n / 2 ^ k) % 2 ^ m * 2 ^ k := by
    calc n % 2 ^ (k + m)
        = ((n % 2 ^ k + (n / 2 ^ k) % 2 ^ m * 2 ^ k) +
            ((n / 2 ^ k) / 2 ^ m) * 2 ^ (k + m)) % 2 ^ (k + m) := congrArg (· % 2 ^ (k + m)) hdecomp
      _ = (n % 2 ^ k + (n / 2 ^ k) % 2 ^ m * 2 ^ k) % 2 ^ (k + m) := Nat.add_mul_mod_self_right _ _ _
      _ = n % 2 ^ k + (n / 2 ^ k) % 2 ^ m * 2 ^ k := Nat.mod_eq_of_lt hlt
  exact hmod.symm

private theorem expand4_mul (x0 x1 x2 x3 y : Nat) :
    (x0 + x1 * 2 ^ 64 + x2 * 2 ^ 128 + x3 * 2 ^ 192) * y =
      x0 * y + x1 * y * 2 ^ 64 + x2 * y * 2 ^ 128 + x3 * y * 2 ^ 192 := by
  simp only [Nat.add_mul]
  rw [Nat.mul_right_comm x1 (2 ^ 64) y, Nat.mul_right_comm x2 (2 ^ 128) y,
    Nat.mul_right_comm x3 (2 ^ 192) y]

private theorem expand5_mul (x0 x1 x2 x3 x4 y : Nat) :
    (x0 + x1 * 2 ^ 64 + x2 * 2 ^ 128 + x3 * 2 ^ 192 + x4 * 2 ^ 256) * y =
      x0 * y + x1 * y * 2 ^ 64 + x2 * y * 2 ^ 128 + x3 * y * 2 ^ 192 + x4 * y * 2 ^ 256 := by
  simp only [Nat.add_mul]
  rw [Nat.mul_right_comm x1 (2 ^ 64) y, Nat.mul_right_comm x2 (2 ^ 128) y,
    Nat.mul_right_comm x3 (2 ^ 192) y, Nat.mul_right_comm x4 (2 ^ 256) y]

private theorem mul_expand4 (x y0 y1 y2 y3 : Nat) :
    x * (y0 + y1 * 2 ^ 64 + y2 * 2 ^ 128 + y3 * 2 ^ 192) =
      x * y0 + x * y1 * 2 ^ 64 + x * y2 * 2 ^ 128 + x * y3 * 2 ^ 192 := by
  simp only [Nat.mul_add, Nat.mul_assoc]

private theorem mul_expand6 (x y0 y1 y2 y3 y4 y5 : Nat) :
    x * (y0 + y1 * 2 ^ 64 + y2 * 2 ^ 128 + y3 * 2 ^ 192 + y4 * 2 ^ 256 + y5 * 2 ^ 320) =
      x * y0 + x * y1 * 2 ^ 64 + x * y2 * 2 ^ 128 + x * y3 * 2 ^ 192 +
      x * y4 * 2 ^ 256 + x * y5 * 2 ^ 320 := by
  simp only [Nat.mul_add, Nat.mul_assoc]

private theorem add_chain_step (k k' : Nat) {S X Y cin c c' s x y : Nat} (hk : k + 64 = k')
    (hacc : S + c * 2 ^ k = X + Y + cin)
    (hstep : s + c' * 2 ^ 64 = x + y + c) :
    (S + s * 2 ^ k) + c' * 2 ^ k' = (X + x * 2 ^ k) + (Y + y * 2 ^ k) + cin := by
  subst hk
  have h1 : s * 2 ^ k + c' * 2 ^ (k + 64) = x * 2 ^ k + y * 2 ^ k + c * 2 ^ k := by
    have h := congrArg (· * 2 ^ k) hstep
    simp only [Nat.add_mul] at h
    rw [Nat.mul_assoc c' (2 ^ 64) (2 ^ k), Nat.mul_comm (2 ^ 64) (2 ^ k), ← Nat.pow_add] at h
    exact h
  have h2 := telescope2 hacc (by rw [h1]; ac_rfl :
      s * 2 ^ k + c' * 2 ^ (k + 64) = c * 2 ^ k + (x * 2 ^ k + y * 2 ^ k))
  rw [h2]; ac_rfl

private theorem sub_chain_step (k k' : Nat) {S X Y bin b b' s x y : Nat} (hk : k + 64 = k')
    (hacc : S + Y + bin = X + b * 2 ^ k)
    (hstep : s + y + b = x + b' * 2 ^ 64) :
    (S + s * 2 ^ k) + (Y + y * 2 ^ k) + bin = (X + x * 2 ^ k) + b' * 2 ^ k' := by
  subst hk
  have h1 : s * 2 ^ k + y * 2 ^ k + b * 2 ^ k = x * 2 ^ k + b' * 2 ^ (k + 64) := by
    have h := congrArg (· * 2 ^ k) hstep
    simp only [Nat.add_mul] at h
    rw [Nat.mul_assoc b' (2 ^ 64) (2 ^ k), Nat.mul_comm (2 ^ 64) (2 ^ k), ← Nat.pow_add] at h
    exact h
  have h2 : X + b * 2 ^ k = S + Y + bin := hacc.symm
  have h3 := telescope2 h2 (by rw [← h1]; ac_rfl :
      x * 2 ^ k + b' * 2 ^ (k + 64) = b * 2 ^ k + (s * 2 ^ k + y * 2 ^ k))
  have h4 : (X + x * 2 ^ k) + b' * 2 ^ (k + 64) = (S + s * 2 ^ k) + (Y + y * 2 ^ k) + bin := by
    rw [h3]; ac_rfl
  exact h4.symm

private theorem limb_lt_step (k k' : Nat) {lo hi : Nat} (hk : k + 64 = k')
    (hlo : lo < 2 ^ k) (hhi : hi < 2 ^ 64) :
    lo + hi * 2 ^ k < 2 ^ k' := by
  subst hk
  rw [Nat.pow_add, Nat.mul_comm (2 ^ k) (2 ^ 64)]
  have h1 : (hi + 1) * 2 ^ k ≤ 2 ^ 64 * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hhi
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem pow2_mul_pow2 (a b c : Nat) (h : a + b = c) :
    (2 ^ a : Nat) * 2 ^ b = 2 ^ c := by
  subst h; exact (Nat.pow_add 2 a b).symm

private theorem mul_shift_eq (a b c : Nat) {x : Nat} (h : a + b = c) :
    x * 2 ^ a * 2 ^ b = x * 2 ^ c := by
  rw [Nat.mul_assoc, pow2_mul_pow2 a b c h]

private theorem add_zero_u64_limb (a k : Nat) : a + (0 : UInt64).toNat * 2 ^ k = a := by
  rw [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero]

private theorem add_eq_of_zero_hi {a b c k p : Nat} (h : a + b = c + k * p) (hk : k = 0) :
    a + b = c := by
  rw [hk, Nat.zero_mul, Nat.add_zero] at h; exact h

private theorem eq_of_add_zero_mul {x y k p : Nat} (h : x + k * p = y) (hk : k = 0) : x = y := by
  rw [hk, Nat.zero_mul, Nat.add_zero] at h; exact h

private theorem mod_lt_of_eq {r n m : Nat} (h : r = n % m) (hm : 0 < m) : r < m :=
  h ▸ Nat.mod_lt n hm

private theorem eq_zero_of_add_mul_lt {a c p B : Nat} (h : a + c * p = B) (hB : B < p) :
    c = 0 := by
  cases c with
  | zero => rfl
  | succ k =>
    have hge : p ≤ (k + 1) * p := by rw [Nat.succ_mul]; exact Nat.le_add_left _ _
    have hge' : p ≤ B := Nat.le_trans hge (h ▸ Nat.le_add_left _ _)
    exact absurd (Nat.lt_of_le_of_lt hge' hB) (Nat.lt_irrefl _)

private theorem div_le_of_mul_eq {A B m p : Nat} (hmPos : 0 < m)
    (hp : p * B = A) (hm : B ≤ m) : A / m ≤ p := by
  have hmul : A ≤ m * p := by
    calc A = p * B := hp.symm
      _ ≤ p * m := Nat.mul_le_mul_left p hm
      _ = m * p := Nat.mul_comm p m
  exact (Nat.div_le_iff_le_mul_add_pred hmPos).mpr (Nat.le_trans hmul (Nat.le_add_right _ _))

private theorem div_pow2_le (a b c m : Nat) (h : a + b = c) (hm : 2 ^ b ≤ m) :
    2 ^ c / m ≤ 2 ^ a :=
  div_le_of_mul_eq (Nat.lt_of_lt_of_le (Nat.two_pow_pos b) hm) (pow2_mul_pow2 a b c h) hm

private theorem combine_low_high {P L b h p S : Nat}
    (h1 : P = S + h * p) (h2 : L + b * p = S) : P = L + (b + h) * p := by
  rw [h1, ← h2, Nat.add_mul, Nat.add_assoc]

private theorem pow2_lt_pow2 (a b : Nat) (h : a < b) : (2 ^ a : Nat) < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

private theorem mul_mod_pow2_split {a r2 m p q : Nat}
    (hr2 : r2 = q % m) (hp : p * p = q) :
    a * r2 % m = a * p * p % m := by
  rw [hr2, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← hp, Nat.mul_assoc]

private theorem shift_t2 {x b4 b5 a7 j1 p256 p320 p384 p448 : Nat}
    (h1 : p256 * 2 ^ 64 = p320) (h2 : p320 * 2 ^ 64 = p384) (h3 : p384 * 2 ^ 64 = p448) :
    (x + b4 * p256 + b5 * p320 + (a7 + j1) * p384) * 2 ^ 64 =
    (x * 2 ^ 64 + b4 * p320 + b5 * p384 + j1 * p448) + a7 * p448 := by
  rw [Nat.add_mul a7 j1 p384, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
      Nat.mul_assoc b4 p256, h1, Nat.mul_assoc b5 p320, h2,
      Nat.mul_assoc a7 p384, h3, Nat.mul_assoc j1 p384, h3]
  ac_rfl

private theorem shift_t3 {x d4 a7j1 h0 p256 p320 p384 : Nat}
    (h1 : p256 * 2 ^ 64 = p320) (h2 : p320 * 2 ^ 64 = p384) :
    (x + d4 * p256 + (a7j1 + h0) * p320) * 2 ^ 64 =
    (x * 2 ^ 64 + d4 * p320 + h0 * p384) + a7j1 * p384 := by
  rw [Nat.add_mul a7j1 h0 p320, Nat.add_mul, Nat.add_mul, Nat.add_mul,
      Nat.mul_assoc d4 p256, h1, Nat.mul_assoc a7j1 p320, h2, Nat.mul_assoc h0 p320, h2]
  ac_rfl

private theorem mod_add_step {a b m : Nat} (ha : a < m) (hb : b < m) (hge : ¬ a + b < m) :
    (a + b) % m = a + b - m := by
  have h1 : a + b = (a + b - m) + m := by omega
  calc (a + b) % m
      = ((a + b - m) + m) % m := congrArg (· % m) h1
    _ = (a + b - m) % m := Nat.add_mod_right _ _
    _ = a + b - m := Nat.mod_eq_of_lt (by omega)

private theorem u384_ofNat_div_pow2 (a b c d m : Nat) (h1 : a + b = c) (h2 : a < d)
    (hm : 2 ^ b ≤ m) :
    (2 ^ c / m) % 2 ^ d = 2 ^ c / m :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (div_pow2_le a b c m h1 hm) (pow2_lt_pow2 a d h2))

private theorem barrett_core {x m q1 mu q3 r1 r2 r0 br P192 P320 P512 : Nat}
    (hmPos : 0 < m) (hP192 : 0 < P192) (hP320 : 0 < P320) (hp512 : P192 * P320 = P512)
    (h3mLt : 3 * m < P320)
    (hq1 : q1 = x / P192) (hq1Lt : q1 < P320)
    (hmu : mu = P512 / m) (hmuLe : mu ≤ P320)
    (hq3 : q3 = (q1 * mu) / P320)
    (hr1 : r1 = x % P320) (hr1Lt : r1 < P320)
    (hr2 : r2 = (q3 * m) % P320) (hr2Lt : r2 < P320)
    (hr0Lt : r0 < P320) (hsub : r0 + r2 = r1 + br * P320) :
    q3 * m ≤ x ∧ r0 = x - q3 * m ∧ r0 < 3 * m := by
  have hq3_le : q3 * m ≤ x := by
    have h1 : q3 * P320 ≤ q1 * mu := by rw [hq3]; exact Nat.div_mul_le_self _ _
    have h2 : mu * m ≤ P512 := by rw [hmu]; exact Nat.div_mul_le_self _ _
    have h3 : q1 * P192 ≤ x := by rw [hq1]; exact Nat.div_mul_le_self _ _
    have h4 : q3 * m * P320 ≤ x * P320 := by
      calc q3 * m * P320
          = (q3 * P320) * m := Nat.mul_right_comm _ _ _
        _ ≤ (q1 * mu) * m := Nat.mul_le_mul_right _ h1
        _ = q1 * (mu * m) := Nat.mul_assoc _ _ _
        _ ≤ q1 * P512 := Nat.mul_le_mul_left _ h2
        _ = (q1 * P192) * P320 := by rw [← hp512, Nat.mul_assoc]
        _ ≤ x * P320 := Nat.mul_le_mul_right _ h3
    exact Nat.le_of_mul_le_mul_right h4 hP320
  have hq3_gt : x < (q3 + 3) * m := by
    have h1 : x < (q1 + 1) * P192 := by
      have hd := Nat.div_add_mod x P192
      have hm1 := Nat.mod_lt x hP192
      rw [← hq1, Nat.mul_comm P192 q1] at hd
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : P512 < (mu + 1) * m := by
      have hd := Nat.div_add_mod P512 m
      have hm2 := Nat.mod_lt P512 hmPos
      rw [← hmu, Nat.mul_comm m mu] at hd
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h3 : q1 * mu < (q3 + 1) * P320 := by
      have hd := Nat.div_add_mod (q1 * mu) P320
      have hm3 := Nat.mod_lt (q1 * mu) hP320
      rw [← hq3, Nat.mul_comm P320 q3] at hd
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hsum : q1 * mu + q1 + mu + 1 ≤ (q3 + 3) * P320 := by
      have h3' : q1 * mu + 1 ≤ (q3 + 1) * P320 := h3
      have hq1_add : q1 + mu ≤ P320 + P320 := Nat.add_le_add (Nat.le_of_lt hq1Lt) hmuLe
      have hcomb_sum : (q1 * mu + 1) + (q1 + mu) ≤ (q3 + 1) * P320 + (P320 + P320) :=
        Nat.add_le_add h3' hq1_add
      have hrhs : (q3 + 1) * P320 + (P320 + P320) = (q3 + 3) * P320 := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        have h3mul : 3 * P320 = P320 + P320 + P320 := by
          rw [show (3 : Nat) = 1 + 1 + 1 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        rw [h3mul]; ac_rfl
      have hlhs : q1 * mu + q1 + mu + 1 = (q1 * mu + 1) + (q1 + mu) := by ac_rfl
      rw [hlhs, ← hrhs]; exact hcomb_sum
    have h4 : x * P320 < (q3 + 3) * m * P320 := by
      have hmulExp : (q1 + 1) * (mu + 1) = q1 * mu + q1 + mu + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; ac_rfl
      calc x * P320
          < (q1 + 1) * P192 * P320 := Nat.mul_lt_mul_of_pos_right h1 hP320
        _ = (q1 + 1) * P512 := by rw [Nat.mul_assoc, hp512]
        _ < (q1 + 1) * ((mu + 1) * m) := Nat.mul_lt_mul_of_pos_left h2 (Nat.succ_pos _)
        _ = ((q1 + 1) * (mu + 1)) * m := (Nat.mul_assoc _ _ _).symm
        _ = (q1 * mu + q1 + mu + 1) * m := by rw [hmulExp]
        _ ≤ ((q3 + 3) * P320) * m := Nat.mul_le_mul_right _ hsum
        _ = (q3 + 3) * m * P320 := Nat.mul_right_comm _ _ _
    exact Nat.lt_of_mul_lt_mul_right h4
  have h3m : (q3 + 3) * m = q3 * m + 3 * m := Nat.add_mul _ _ _
  have hremLt3m : x - q3 * m < 3 * m := by omega
  have hr0_eq : r0 = x - q3 * m := by
    have hremLt : x - q3 * m < P320 := Nat.lt_trans hremLt3m h3mLt
    have hxEq : x = q3 * m + (x - q3 * m) := by omega
    have hmod1 : (r2 + (x - q3 * m)) % P320 = r1 := by
      rw [hr2, hr1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hxEq]
    have hmod2 : (r2 + r0) % P320 = r1 := by
      have : r2 + r0 = r1 + br * P320 := by rw [Nat.add_comm]; exact hsub
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1Lt]
    have hcong : (r2 + r0) % P320 = (r2 + (x - q3 * m)) % P320 := by rw [hmod2, hmod1]
    by_cases c1 : r2 + r0 < P320 <;> by_cases c2 : r2 + (x - q3 * m) < P320
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hcong; omega
    · rw [Nat.mod_eq_of_lt c1, mod_add_step hr2Lt hremLt c2] at hcong; omega
    · rw [mod_add_step hr2Lt hr0Lt c1, Nat.mod_eq_of_lt c2] at hcong; omega
    · rw [mod_add_step hr2Lt hr0Lt c1, mod_add_step hr2Lt hremLt c2] at hcong; omega
  exact ⟨hq3_le, hr0_eq, hr0_eq ▸ hremLt3m⟩

private theorem zero6_u64_add (x : Nat) :
    (0 : UInt64).toNat + (0 : UInt64).toNat * 2 ^ 64 + (0 : UInt64).toNat * 2 ^ 128 +
      (0 : UInt64).toNat * 2 ^ 192 + (0 : UInt64).toNat * 2 ^ 256 +
      (0 : UInt64).toNat * 2 ^ 320 + x = x := by
  have h5 : (0 : UInt64).toNat + (0 : UInt64).toNat * 2 ^ 64 + (0 : UInt64).toNat * 2 ^ 128 +
      (0 : UInt64).toNat * 2 ^ 192 + (0 : UInt64).toNat * 2 ^ 256 +
      (0 : UInt64).toNat * 2 ^ 320 = 0 :=
    calc _ = (0 : UInt64).toNat + (0 : UInt64).toNat * 2 ^ 64 + (0 : UInt64).toNat * 2 ^ 128 +
              (0 : UInt64).toNat * 2 ^ 192 + (0 : UInt64).toNat * 2 ^ 256 := add_zero_u64_limb _ 320
         _ = (0 : UInt64).toNat + (0 : UInt64).toNat * 2 ^ 64 + (0 : UInt64).toNat * 2 ^ 128 +
              (0 : UInt64).toNat * 2 ^ 192 := add_zero_u64_limb _ 256
         _ = (0 : UInt64).toNat + (0 : UInt64).toNat * 2 ^ 64 +
              (0 : UInt64).toNat * 2 ^ 128 := add_zero_u64_limb _ 192
         _ = (0 : UInt64).toNat + (0 : UInt64).toNat * 2 ^ 64 := add_zero_u64_limb _ 128
         _ = (0 : UInt64).toNat := add_zero_u64_limb _ 64
         _ = 0 := rfl
  exact (congrArg (· + x) h5).trans (Nat.zero_add x)

private theorem ofNat_u64_toNat (n : Nat) : (UInt64.ofNat n).toNat = n % 2 ^ 64 :=
  UInt64.toNat_ofNat

/-- Symbolic borrow bit characterization for any modulus `K`. -/
private theorem borrow_eq_lt {a b d br K : Nat}
    (hd : d < K) (_ha : a < K) (hbr : br ≤ 1) (hsub : d + b = a + br * K) :
    br = if a < b then 1 else 0 := by
  cases br with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero] at hsub
    rw [ite_eq_right (by omega)]
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    rw [Nat.one_mul] at hsub
    rw [ite_eq_left (by omega)]

/-- Symbolic modular addition helper for any bit-width `K`. -/
private theorem addMod_nat {a b m s d c br K : Nat}
    (ha : a < m) (hb : b < m) (hm : m < K) (hs : s < K) (hd : d < K)
    (hc : c ≤ 1) (hbr : br ≤ 1)
    (hadd : s + c * K = a + b) (hsub : d + m = s + br * K) :
    ((c = 0 ∧ br = 1) ↔ a + b < m) ∧
    (a + b < m → s = (a + b) % m) ∧
    (¬ a + b < m → d = (a + b) % m) := by
  have hlt_iff : (c = 0 ∧ br = 1) ↔ a + b < m := by
    cases c with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero] at hadd
      have hbr_eq := borrow_eq_lt hd hs hbr hsub
      by_cases h : s < m
      · rw [ite_eq_left h] at hbr_eq; exact ⟨fun _ => by omega, fun _ => ⟨rfl, hbr_eq⟩⟩
      · rw [ite_eq_right h] at hbr_eq; exact ⟨fun h1 => by omega, fun h1 => by omega⟩
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; rw [Nat.one_mul] at hadd
      exact ⟨fun h1 => by omega, fun h1 => by omega⟩
  refine ⟨hlt_iff, ?_, ?_⟩
  · intro hlt
    have ⟨hc0, _⟩ := hlt_iff.mpr hlt
    rw [hc0, Nat.zero_mul, Nat.add_zero] at hadd
    rw [Nat.mod_eq_of_lt hlt, hadd]
  · intro hge
    rw [mod_add_step ha hb hge]
    cases c with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero] at hadd
      have hbr_eq := borrow_eq_lt hd hs hbr hsub
      rw [ite_eq_right (by omega)] at hbr_eq
      rw [hbr_eq, Nat.zero_mul, Nat.add_zero] at hsub
      omega
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; rw [Nat.one_mul] at hadd
      have hbr_eq := borrow_eq_lt hd hs hbr hsub
      rw [ite_eq_left (by omega)] at hbr_eq
      rw [hbr_eq, Nat.one_mul] at hsub
      omega

/-- Symbolic modular subtraction helper for any bit-width `K`. -/
private theorem subMod_nat {a b m d dp br c K : Nat}
    (ha : a < m) (hb : b < m) (hm : m < K) (hd : d < K) (hdp : dp < K)
    (hbr : br ≤ 1) (hc : c ≤ 1)
    (hsub : d + b = a + br * K) (hadd : dp + c * K = d + m) :
    (br = 1 ↔ ¬ b ≤ a) ∧
    (b ≤ a → d = a - b) ∧
    (¬ b ≤ a → dp = a + m - b) := by
  have hbr_eq := borrow_eq_lt hd (Nat.lt_trans ha hm) hbr hsub
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : b ≤ a
    · rw [ite_eq_right (by omega)] at hbr_eq; exact ⟨fun h1 => by omega, fun h1 => absurd h h1⟩
    · rw [ite_eq_left (by omega)] at hbr_eq; exact ⟨fun _ => h, fun _ => hbr_eq⟩
  · intro hle
    rw [ite_eq_right (by omega)] at hbr_eq
    rw [hbr_eq, Nat.zero_mul, Nat.add_zero] at hsub
    omega
  · intro hgt
    rw [ite_eq_left (by omega)] at hbr_eq
    rw [hbr_eq, Nat.one_mul] at hsub
    cases c with
    | zero => rw [Nat.zero_mul, Nat.add_zero] at hadd; omega
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; rw [Nat.one_mul] at hadd; omega

/-- Symbolic conditional subtraction helper for `u + hi * K < 2 * m`. -/
private theorem condSub_nat {u m d hi br K : Nat}
    (hu : u < K) (hd : d < K) (hm : m < K) (hhi : hi ≤ 1) (hbr : br ≤ 1)
    (hbound : u + hi * K < 2 * m) (hsub : d + m = u + br * K) :
    ((hi = 0 ∧ br = 1) ↔ u + hi * K < m) ∧
    (u + hi * K < m → u = (u + hi * K) % m ∧ u < m) ∧
    (¬ u + hi * K < m → d = (u + hi * K) % m ∧ d < m) := by
  have hlt_iff : (hi = 0 ∧ br = 1) ↔ u + hi * K < m := by
    cases hi with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
      have hbr_eq := borrow_eq_lt hd hu hbr hsub
      by_cases h : u < m
      · rw [ite_eq_left h] at hbr_eq; exact ⟨fun _ => h, fun _ => ⟨rfl, hbr_eq⟩⟩
      · rw [ite_eq_right h] at hbr_eq; exact ⟨fun h1 => by omega, fun h1 => absurd h1 h⟩
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; rw [Nat.one_mul]
      exact ⟨fun h1 => by omega, fun h1 => by omega⟩
  refine ⟨hlt_iff, ?_, ?_⟩
  · intro hlt
    have ⟨h0, _⟩ := hlt_iff.mpr hlt
    rw [h0, Nat.zero_mul, Nat.add_zero] at hlt ⊢
    exact ⟨(Nat.mod_eq_of_lt hlt).symm, hlt⟩
  · intro hge
    have hmod : (u + hi * K) % m = u + hi * K - m := by
      have h1 : u + hi * K = (u + hi * K - m) + m := by omega
      calc (u + hi * K) % m
          = ((u + hi * K - m) + m) % m := congrArg (· % m) h1
        _ = (u + hi * K - m) % m := Nat.add_mod_right _ _
        _ = u + hi * K - m := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    cases hi with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero] at hge hbound ⊢
      have hbr_eq := borrow_eq_lt hd hu hbr hsub
      rw [ite_eq_right (by omega)] at hbr_eq
      rw [hbr_eq, Nat.zero_mul, Nat.add_zero] at hsub
      omega
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; rw [Nat.one_mul] at hge hbound ⊢
      have hbr_eq := borrow_eq_lt hd hu hbr hsub
      rw [ite_eq_left (by omega)] at hbr_eq
      rw [hbr_eq, Nat.one_mul] at hsub
      omega

/-- Lift a 5-limb row equation by `2^k` without evaluating large powers of 2. -/
private theorem lift_row4 (k k1 k2 k3 k4 : Nat) {r0 r1 r2 r3 r4 a0 a1 a2 a3 p : Nat}
    (h1 : k + 64 = k1) (h2 : k + 128 = k2) (h3 : k + 192 = k3) (h4 : k + 256 = k4)
    (hrow : r0 + r1 * 2 ^ 64 + r2 * 2 ^ 128 + r3 * 2 ^ 192 + r4 * 2 ^ 256 =
      a0 + a1 * 2 ^ 64 + a2 * 2 ^ 128 + a3 * 2 ^ 192 + p) :
    r0 * 2 ^ k + r1 * 2 ^ k1 + r2 * 2 ^ k2 + r3 * 2 ^ k3 + r4 * 2 ^ k4 =
      a0 * 2 ^ k + a1 * 2 ^ k1 + a2 * 2 ^ k2 + a3 * 2 ^ k3 + p * 2 ^ k := by
  have h := congrArg (· * 2 ^ k) hrow
  have e1 : ∀ x, x * 2 ^ 64 * 2 ^ k = x * 2 ^ k1 := fun _ => mul_shift_eq 64 k k1 (Nat.add_comm 64 k ▸ h1)
  have e2 : ∀ x, x * 2 ^ 128 * 2 ^ k = x * 2 ^ k2 := fun _ => mul_shift_eq 128 k k2 (Nat.add_comm 128 k ▸ h2)
  have e3 : ∀ x, x * 2 ^ 192 * 2 ^ k = x * 2 ^ k3 := fun _ => mul_shift_eq 192 k k3 (Nat.add_comm 192 k ▸ h3)
  have e4 : ∀ x, x * 2 ^ 256 * 2 ^ k = x * 2 ^ k4 := fun _ => mul_shift_eq 256 k k4 (Nat.add_comm 256 k ▸ h4)
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
      Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
      e1, e1, e2, e2, e3, e3, e4] at h
  exact h

/-- Lift a 7-limb row equation by `2^k` without evaluating large powers of 2. -/
private theorem lift_row6 (k k1 k2 k3 k4 k5 k6 : Nat)
    {r0 r1 r2 r3 r4 r5 r6 a0 a1 a2 a3 a4 a5 p : Nat}
    (h1 : k + 64 = k1) (h2 : k + 128 = k2) (h3 : k + 192 = k3)
    (h4 : k + 256 = k4) (h5 : k + 320 = k5) (h6 : k + 384 = k6)
    (hrow : r0 + r1 * 2 ^ 64 + r2 * 2 ^ 128 + r3 * 2 ^ 192 + r4 * 2 ^ 256 +
      r5 * 2 ^ 320 + r6 * 2 ^ 384 =
      a0 + a1 * 2 ^ 64 + a2 * 2 ^ 128 + a3 * 2 ^ 192 + a4 * 2 ^ 256 + a5 * 2 ^ 320 + p) :
    r0 * 2 ^ k + r1 * 2 ^ k1 + r2 * 2 ^ k2 + r3 * 2 ^ k3 + r4 * 2 ^ k4 +
      r5 * 2 ^ k5 + r6 * 2 ^ k6 =
      a0 * 2 ^ k + a1 * 2 ^ k1 + a2 * 2 ^ k2 + a3 * 2 ^ k3 + a4 * 2 ^ k4 +
      a5 * 2 ^ k5 + p * 2 ^ k := by
  have h := congrArg (· * 2 ^ k) hrow
  have e1 : ∀ x, x * 2 ^ 64 * 2 ^ k = x * 2 ^ k1 := fun _ => mul_shift_eq 64 k k1 (Nat.add_comm 64 k ▸ h1)
  have e2 : ∀ x, x * 2 ^ 128 * 2 ^ k = x * 2 ^ k2 := fun _ => mul_shift_eq 128 k k2 (Nat.add_comm 128 k ▸ h2)
  have e3 : ∀ x, x * 2 ^ 192 * 2 ^ k = x * 2 ^ k3 := fun _ => mul_shift_eq 192 k k3 (Nat.add_comm 192 k ▸ h3)
  have e4 : ∀ x, x * 2 ^ 256 * 2 ^ k = x * 2 ^ k4 := fun _ => mul_shift_eq 256 k k4 (Nat.add_comm 256 k ▸ h4)
  have e5 : ∀ x, x * 2 ^ 320 * 2 ^ k = x * 2 ^ k5 := fun _ => mul_shift_eq 320 k k5 (Nat.add_comm 320 k ▸ h5)
  have e6 : ∀ x, x * 2 ^ 384 * 2 ^ k = x * 2 ^ k6 := fun _ => mul_shift_eq 384 k k6 (Nat.add_comm 384 k ▸ h6)
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
      Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
      e1, e1, e2, e2, e3, e3, e4, e4, e5, e5, e6] at h
  exact h

/-- Combine a 4-step Montgomery reduction/CIOS chain `T_{i+1} * 2^64 = T_i + P_i` purely symbolically. -/
private theorem combine4_steps {T0 T1 T2 T3 T4 P0 P1 P2 P3 : Nat}
    (h0 : T1 * 2 ^ 64 = T0 + P0)
    (h1 : T2 * 2 ^ 64 = T1 + P1)
    (h2 : T3 * 2 ^ 64 = T2 + P2)
    (h3 : T4 * 2 ^ 64 = T3 + P3) :
    T4 * 2 ^ 256 = T0 + P0 + P1 * 2 ^ 64 + P2 * 2 ^ 128 + P3 * 2 ^ 192 := by
  have e1 : T2 * 2 ^ 128 = T1 * 2 ^ 64 + P1 * 2 ^ 64 := by
    have := congrArg (· * 2 ^ 64) h1
    rw [Nat.add_mul, mul_shift_eq 64 64 128 rfl] at this; exact this
  have e2 : T3 * 2 ^ 192 = T2 * 2 ^ 128 + P2 * 2 ^ 128 := by
    have := congrArg (· * 2 ^ 128) h2
    rw [Nat.add_mul, mul_shift_eq 64 128 192 rfl] at this; exact this
  have e3 : T4 * 2 ^ 256 = T3 * 2 ^ 192 + P3 * 2 ^ 192 := by
    have := congrArg (· * 2 ^ 192) h3
    rw [Nat.add_mul, mul_shift_eq 64 192 256 rfl] at this; exact this
  rw [e3, e2, e1, h0]

/-! ## `U128` proofs -/

namespace U128

theorem toNat_lt (x : U128) : x.toNat < 2 ^ 128 :=
  limb_lt_step 64 128 rfl (UInt64.toNat_lt x.l0) (UInt64.toNat_lt x.l1)

theorem toNat_inj {a b : U128} (h : a.toNat = b.toNat) : a = b := by
  cases a with | mk a0 a1 =>
  cases b with | mk b0 b1 =>
  unfold toNat at h; dsimp only at h
  have ⟨h0, h1⟩ := limb_inj (UInt64.toNat_lt a0) (UInt64.toNat_lt b0) h
  rw [UInt64.toNat_inj.mp h0, UInt64.toNat_inj.mp h1]

theorem toNat_ofNat (n : Nat) : (ofNat n).toNat = n % 2 ^ 128 := by
  unfold ofNat toNat
  simp only [ofNat_u64_toNat]
  exact mod_pow_split n 64 64 128 rfl

theorem ctSelect_true (a b : U128) : ctSelect (ctMask true) a b = a := by
  cases a; cases b; unfold ctSelect; simp only [ctSelectU64_true]

theorem ctSelect_false (a b : U128) : ctSelect (ctMask false) a b = b := by
  cases a; cases b; unfold ctSelect; simp only [ctSelectU64_false]

theorem ctSwap_spec (c : Bool) (a b : U128) :
    ctSwap (ctMask c) a b = if c then (b, a) else (a, b) := by
  cases c <;> cases a <;> cases b <;> unfold ctSwap <;>
    simp only [ctSwapU64_true, ctSwapU64_false, ↓reduceIte, Bool.false_eq_true]

theorem ctEq_iff (a b : U128) : ctEq a b = ctMask true ↔ a = b := by
  cases a with | mk a0 a1 =>
  cases b with | mk b0 b1 =>
  unfold ctEq
  rw [ctIsZeroMask_eq]
  constructor
  · intro h
    by_cases h0 : (a0 ^^^ b0) ||| (a1 ^^^ b1) = 0
    · rcases (u64_or_eq_zero_iff _ _).mp h0 with ⟨e0, e1⟩
      rw [(u64_xor_eq_zero_iff _ _).mp e0, (u64_xor_eq_zero_iff _ _).mp e1]
    · rw [decide_eq_false h0, ctMask_false, ctMask_true] at h
      exact absurd h zero_ne_ctAllOnes
  · intro h; cases h
    have h0 : (a0 ^^^ a0) ||| (a1 ^^^ a1) = 0 := by
      rw [(u64_xor_eq_zero_iff a0 a0).mpr rfl, (u64_xor_eq_zero_iff a1 a1).mpr rfl]; rfl
    rw [decide_eq_true h0]

theorem toNat_addWithCarry (a b : U128) (cin : UInt64) :
    (addWithCarry a b cin).1.toNat + (addWithCarry a b cin).2.toNat * 2 ^ 128 =
      a.toNat + b.toNat + (cin &&& 1).toNat ∧
    (addWithCarry a b cin).2.toNat ≤ 1 := by
  unfold addWithCarry toNat
  have ⟨h0, hc0⟩ := adcU64_spec a.l0 b.l0 cin
  have ⟨h1, hc1⟩ := adcU64_spec a.l1 b.l1 (adcU64 a.l0 b.l0 cin).2
  rw [u64_and_one_of_le_one hc0] at h1
  exact ⟨add_chain_step 64 128 rfl h0 h1, hc1⟩

theorem toNat_subWithBorrow (a b : U128) (bin : UInt64) :
    (subWithBorrow a b bin).1.toNat + b.toNat + (bin &&& 1).toNat =
      a.toNat + (subWithBorrow a b bin).2.toNat * 2 ^ 128 ∧
    (subWithBorrow a b bin).2.toNat ≤ 1 := by
  unfold subWithBorrow toNat
  have ⟨h0, hb0⟩ := sbbU64_spec a.l0 b.l0 bin
  have ⟨h1, hb1⟩ := sbbU64_spec a.l1 b.l1 (sbbU64 a.l0 b.l0 bin).2
  rw [u64_and_one_of_le_one hb0] at h1
  exact ⟨sub_chain_step 64 128 rfl h0 h1, hb1⟩

theorem ctLt_iff (a b : U128) : ctLt a b = ctMask true ↔ a.toNat < b.toNat := by
  unfold ctLt
  have ⟨hsub, hb⟩ := toNat_subWithBorrow a b 0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hsub
  have hbr := borrow_eq_lt (toNat_lt _) (toNat_lt a) hb hsub
  rw [negBitMask_eq _ hb, hbr]
  by_cases hlt : a.toNat < b.toNat
  · rw [ite_eq_left hlt]; exact ⟨fun _ => hlt, fun _ => rfl⟩
  · rw [ite_eq_right hlt]; exact ⟨fun h => absurd h zero_ne_ctAllOnes, fun h => absurd h hlt⟩

theorem toNat_addMod (a b m : U128) (ha : a.toNat < m.toNat) (hb : b.toNat < m.toNat) :
    (addMod a b m).toNat = (a.toNat + b.toNat) % m.toNat := by
  unfold addMod; dsimp only
  have ⟨hadd, hc⟩ := toNat_addWithCarry a b 0
  have ⟨hsub, hbr⟩ := toNat_subWithBorrow (addWithCarry a b 0).1 m 0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hadd hsub
  have ⟨hiff, hlt_eq, hge_eq⟩ := addMod_nat ha hb (toNat_lt m) (toNat_lt _) (toNat_lt _) hc hbr hadd hsub
  rw [condSubMask_eq _ _ hc hbr]
  by_cases h : a.toNat + b.toNat < m.toNat
  · rw [decide_eq_true (hiff.mpr h), ctSelect_true]; exact hlt_eq h
  · rw [decide_eq_false (fun h1 => h (hiff.mp h1)), ctSelect_false]; exact hge_eq h

theorem toNat_subMod (a b m : U128) (ha : a.toNat < m.toNat) (hb : b.toNat < m.toNat) :
    (subMod a b m).toNat =
      if b.toNat ≤ a.toNat then a.toNat - b.toNat else a.toNat + m.toNat - b.toNat := by
  unfold subMod; dsimp only
  have ⟨hsub, hbr⟩ := toNat_subWithBorrow a b 0
  have ⟨hadd, hc⟩ := toNat_addWithCarry (subWithBorrow a b 0).1 m 0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hsub hadd
  have ⟨hiff, hle_eq, hgt_eq⟩ := subMod_nat ha hb (toNat_lt m) (toNat_lt _) (toNat_lt _) hbr hc hsub hadd
  rw [negBitMask_eq _ hbr]
  by_cases h : b.toNat ≤ a.toNat
  · rw [ite_eq_left h, decide_eq_false (fun h1 => hiff.mp h1 h), ctSelect_false]; exact hle_eq h
  · rw [ite_eq_right h, decide_eq_true (hiff.mpr h), ctSelect_true]; exact hgt_eq h

theorem toNat_mul (a b : U128) : (mul a b).toNat = a.toNat * b.toNat := by
  unfold mul U256.toNat toNat; dsimp only
  let p0 := macU64 0 a.l0 b.l0 0
  have m0 := macU64_spec 0 a.l0 b.l0 0
  let p1 := macU64 0 a.l0 b.l1 p0.2
  have m1 := macU64_spec 0 a.l0 b.l1 p0.2
  let p2 := macU64 p1.1 a.l1 b.l0 0
  have m2 := macU64_spec p1.1 a.l1 b.l0 0
  have m3 := macU64_spec p1.2 a.l1 b.l1 p2.2
  simp only [UInt64.toNat_zero, Nat.zero_add, Nat.add_zero] at m0 m1 m2
  have hrow0 : p0.1.toNat + p1.1.toNat * 2 ^ 64 + p1.2.toNat * 2 ^ 128 =
      a.l0.toNat * b.l0.toNat + a.l0.toNat * b.l1.toNat * 2 ^ 64 := by
    have m1' : p1.1.toNat * 2 ^ 64 + p1.2.toNat * 2 ^ 128 =
        a.l0.toNat * b.l1.toNat * 2 ^ 64 + p0.2.toNat * 2 ^ 64 := by
      have h := congrArg (· * 2 ^ 64) m1
      simp only [Nat.add_mul] at h; rw [mul_shift_eq 64 64 128 rfl] at h; exact h
    have h := telescope2 m0 (by rw [m1']; ac_rfl :
        p1.1.toNat * 2 ^ 64 + p1.2.toNat * 2 ^ 128 = p0.2.toNat * 2 ^ 64 + a.l0.toNat * b.l1.toNat * 2 ^ 64)
    rw [h]
  have hrow1 : p2.1.toNat * 2 ^ 64 + (macU64 p1.2 a.l1 b.l1 p2.2).1.toNat * 2 ^ 128 +
      (macU64 p1.2 a.l1 b.l1 p2.2).2.toNat * 2 ^ 192 =
      p1.1.toNat * 2 ^ 64 + p1.2.toNat * 2 ^ 128 +
      a.l1.toNat * b.l0.toNat * 2 ^ 64 + a.l1.toNat * b.l1.toNat * 2 ^ 128 := by
    have m2' : p2.1.toNat * 2 ^ 64 + p2.2.toNat * 2 ^ 128 =
        p1.1.toNat * 2 ^ 64 + a.l1.toNat * b.l0.toNat * 2 ^ 64 := by
      have h := congrArg (· * 2 ^ 64) m2
      simp only [Nat.add_mul] at h; rw [mul_shift_eq 64 64 128 rfl] at h; exact h
    have m3' : (macU64 p1.2 a.l1 b.l1 p2.2).1.toNat * 2 ^ 128 +
        (macU64 p1.2 a.l1 b.l1 p2.2).2.toNat * 2 ^ 192 =
        p1.2.toNat * 2 ^ 128 + a.l1.toNat * b.l1.toNat * 2 ^ 128 + p2.2.toNat * 2 ^ 128 := by
      have h := congrArg (· * 2 ^ 128) m3
      simp only [Nat.add_mul] at h; rw [mul_shift_eq 64 128 192 rfl] at h; exact h
    have h := telescope2 m2' (by rw [m3']; ac_rfl :
        (macU64 p1.2 a.l1 b.l1 p2.2).1.toNat * 2 ^ 128 +
          (macU64 p1.2 a.l1 b.l1 p2.2).2.toNat * 2 ^ 192 =
        p2.2.toNat * 2 ^ 128 + (p1.2.toNat * 2 ^ 128 + a.l1.toNat * b.l1.toNat * 2 ^ 128))
    rw [h]; ac_rfl
  have hcomb := telescope_right
    (by rw [← hrow0]; ac_rfl : p0.1.toNat + (p1.1.toNat * 2 ^ 64 + p1.2.toNat * 2 ^ 128) =
      a.l0.toNat * b.l0.toNat + a.l0.toNat * b.l1.toNat * 2 ^ 64)
    (by rw [hrow1]; ac_rfl :
      (p2.1.toNat * 2 ^ 64 + (macU64 p1.2 a.l1 b.l1 p2.2).1.toNat * 2 ^ 128 +
        (macU64 p1.2 a.l1 b.l1 p2.2).2.toNat * 2 ^ 192) =
      (p1.1.toNat * 2 ^ 64 + p1.2.toNat * 2 ^ 128) +
      (a.l1.toNat * b.l0.toNat * 2 ^ 64 + a.l1.toNat * b.l1.toNat * 2 ^ 128))
  have hexp : (a.l0.toNat + a.l1.toNat * 2 ^ 64) * (b.l0.toNat + b.l1.toNat * 2 ^ 64) =
      (a.l0.toNat * b.l0.toNat + a.l0.toNat * b.l1.toNat * 2 ^ 64) +
      (a.l1.toNat * b.l0.toNat * 2 ^ 64 + a.l1.toNat * b.l1.toNat * 2 ^ 128) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    rw [← Nat.mul_assoc a.l0.toNat b.l1.toNat (2 ^ 64),
        Nat.mul_right_comm a.l1.toNat (2 ^ 64) b.l0.toNat]
    have h11 : a.l1.toNat * 2 ^ 64 * (b.l1.toNat * 2 ^ 64) = a.l1.toNat * b.l1.toNat * 2 ^ 128 := by
      rw [← Nat.mul_assoc (a.l1.toNat * 2 ^ 64) b.l1.toNat (2 ^ 64),
          Nat.mul_right_comm a.l1.toNat (2 ^ 64) b.l1.toNat, mul_shift_eq 64 64 128 rfl]
    rw [h11]
  rw [hexp, ← hcomb]; ac_rfl

end U128

/-! ## `U256` proofs -/

namespace U256

theorem toNat_lt (x : U256) : x.toNat < 2 ^ 256 := by
  unfold toNat
  have h1 := limb_lt_step 64 128 rfl (UInt64.toNat_lt x.l0) (UInt64.toNat_lt x.l1)
  have h2 := limb_lt_step 128 192 rfl h1 (UInt64.toNat_lt x.l2)
  exact limb_lt_step 192 256 rfl h2 (UInt64.toNat_lt x.l3)

theorem toNat_inj {a b : U256} (h : a.toNat = b.toNat) : a = b := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  unfold toNat at h; dsimp only at h
  have ha012 : a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * 2 ^ 128 < 2 ^ 192 :=
    limb_lt_step 128 192 rfl (limb_lt_step 64 128 rfl (UInt64.toNat_lt a0) (UInt64.toNat_lt a1)) (UInt64.toNat_lt a2)
  have hb012 : b0.toNat + b1.toNat * 2 ^ 64 + b2.toNat * 2 ^ 128 < 2 ^ 192 :=
    limb_lt_step 128 192 rfl (limb_lt_step 64 128 rfl (UInt64.toNat_lt b0) (UInt64.toNat_lt b1)) (UInt64.toNat_lt b2)
  have ⟨h012, h3⟩ := limb_inj ha012 hb012 h
  have ha01 : a0.toNat + a1.toNat * 2 ^ 64 < 2 ^ 128 :=
    limb_lt_step 64 128 rfl (UInt64.toNat_lt a0) (UInt64.toNat_lt a1)
  have hb01 : b0.toNat + b1.toNat * 2 ^ 64 < 2 ^ 128 :=
    limb_lt_step 64 128 rfl (UInt64.toNat_lt b0) (UInt64.toNat_lt b1)
  have ⟨h01, h2⟩ := limb_inj ha01 hb01 h012
  have ⟨h0, h1⟩ := limb_inj (UInt64.toNat_lt a0) (UInt64.toNat_lt b0) h01
  rw [UInt64.toNat_inj.mp h0, UInt64.toNat_inj.mp h1,
      UInt64.toNat_inj.mp h2, UInt64.toNat_inj.mp h3]

theorem toNat_ofNat (n : Nat) : (ofNat n).toNat = n % 2 ^ 256 := by
  unfold ofNat toNat
  simp only [ofNat_u64_toNat]
  rw [mod_pow_split n 64 64 128 rfl, mod_pow_split n 128 64 192 rfl,
      mod_pow_split n 192 64 256 rfl]

theorem ctSelect_true (a b : U256) : ctSelect (ctMask true) a b = a := by
  cases a; cases b; unfold ctSelect; simp only [ctSelectU64_true]

theorem ctSelect_false (a b : U256) : ctSelect (ctMask false) a b = b := by
  cases a; cases b; unfold ctSelect; simp only [ctSelectU64_false]

theorem ctSwap_spec (c : Bool) (a b : U256) :
    ctSwap (ctMask c) a b = if c then (b, a) else (a, b) := by
  cases c <;> cases a <;> cases b <;> unfold ctSwap <;>
    simp only [ctSwapU64_true, ctSwapU64_false, ↓reduceIte, Bool.false_eq_true]

theorem ctEq_iff (a b : U256) : ctEq a b = ctMask true ↔ a = b := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  unfold ctEq
  rw [ctIsZeroMask_eq]
  constructor
  · intro h
    by_cases h0 : (a0 ^^^ b0) ||| (a1 ^^^ b1) ||| (a2 ^^^ b2) ||| (a3 ^^^ b3) = 0
    · rcases (u64_or_eq_zero_iff _ _).mp h0 with ⟨h012, e3⟩
      rcases (u64_or_eq_zero_iff _ _).mp h012 with ⟨h01, e2⟩
      rcases (u64_or_eq_zero_iff _ _).mp h01 with ⟨e0, e1⟩
      rw [(u64_xor_eq_zero_iff _ _).mp e0, (u64_xor_eq_zero_iff _ _).mp e1,
          (u64_xor_eq_zero_iff _ _).mp e2, (u64_xor_eq_zero_iff _ _).mp e3]
    · rw [decide_eq_false h0, ctMask_false, ctMask_true] at h
      exact absurd h zero_ne_ctAllOnes
  · intro h; cases h
    have h0 : (a0 ^^^ a0) ||| (a1 ^^^ a1) ||| (a2 ^^^ a2) ||| (a3 ^^^ a3) = 0 := by
      rw [(u64_xor_eq_zero_iff a0 a0).mpr rfl, (u64_xor_eq_zero_iff a1 a1).mpr rfl,
          (u64_xor_eq_zero_iff a2 a2).mpr rfl, (u64_xor_eq_zero_iff a3 a3).mpr rfl]; rfl
    rw [decide_eq_true h0]

theorem toNat_addWithCarry (a b : U256) (cin : UInt64) :
    (addWithCarry a b cin).1.toNat + (addWithCarry a b cin).2.toNat * 2 ^ 256 =
      a.toNat + b.toNat + (cin &&& 1).toNat ∧
    (addWithCarry a b cin).2.toNat ≤ 1 := by
  unfold addWithCarry toNat
  let p0 := adcU64 a.l0 b.l0 cin
  have ⟨h0, hc0⟩ := adcU64_spec a.l0 b.l0 cin
  let p1 := adcU64 a.l1 b.l1 p0.2
  have ⟨h1, hc1⟩ := adcU64_spec a.l1 b.l1 p0.2
  let p2 := adcU64 a.l2 b.l2 p1.2
  have ⟨h2, hc2⟩ := adcU64_spec a.l2 b.l2 p1.2
  have ⟨h3, hc3⟩ := adcU64_spec a.l3 b.l3 p2.2
  rw [u64_and_one_of_le_one hc0] at h1
  rw [u64_and_one_of_le_one hc1] at h2
  rw [u64_and_one_of_le_one hc2] at h3
  have s1 := add_chain_step 64 128 rfl h0 h1
  have s2 := add_chain_step 128 192 rfl s1 h2
  have s3 := add_chain_step 192 256 rfl s2 h3
  exact ⟨s3, hc3⟩

theorem toNat_subWithBorrow (a b : U256) (bin : UInt64) :
    (subWithBorrow a b bin).1.toNat + b.toNat + (bin &&& 1).toNat =
      a.toNat + (subWithBorrow a b bin).2.toNat * 2 ^ 256 ∧
    (subWithBorrow a b bin).2.toNat ≤ 1 := by
  unfold subWithBorrow toNat
  let p0 := sbbU64 a.l0 b.l0 bin
  have ⟨h0, hb0⟩ := sbbU64_spec a.l0 b.l0 bin
  let p1 := sbbU64 a.l1 b.l1 p0.2
  have ⟨h1, hb1⟩ := sbbU64_spec a.l1 b.l1 p0.2
  let p2 := sbbU64 a.l2 b.l2 p1.2
  have ⟨h2, hb2⟩ := sbbU64_spec a.l2 b.l2 p1.2
  have ⟨h3, hb3⟩ := sbbU64_spec a.l3 b.l3 p2.2
  rw [u64_and_one_of_le_one hb0] at h1
  rw [u64_and_one_of_le_one hb1] at h2
  rw [u64_and_one_of_le_one hb2] at h3
  have s1 := sub_chain_step 64 128 rfl h0 h1
  have s2 := sub_chain_step 128 192 rfl s1 h2
  have s3 := sub_chain_step 192 256 rfl s2 h3
  exact ⟨s3, hb3⟩

theorem ctLt_iff (a b : U256) : ctLt a b = ctMask true ↔ a.toNat < b.toNat := by
  unfold ctLt
  have ⟨hsub, hb⟩ := toNat_subWithBorrow a b 0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hsub
  have hbr := borrow_eq_lt (toNat_lt _) (toNat_lt a) hb hsub
  rw [negBitMask_eq _ hb, hbr]
  by_cases hlt : a.toNat < b.toNat
  · rw [ite_eq_left hlt]; exact ⟨fun _ => hlt, fun _ => rfl⟩
  · rw [ite_eq_right hlt]; exact ⟨fun h => absurd h zero_ne_ctAllOnes, fun h => absurd h hlt⟩

theorem toNat_addMod (a b m : U256) (ha : a.toNat < m.toNat) (hb : b.toNat < m.toNat) :
    (addMod a b m).toNat = (a.toNat + b.toNat) % m.toNat := by
  unfold addMod; dsimp only
  have ⟨hadd, hc⟩ := toNat_addWithCarry a b 0
  have ⟨hsub, hbr⟩ := toNat_subWithBorrow (addWithCarry a b 0).1 m 0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hadd hsub
  have ⟨hiff, hlt_eq, hge_eq⟩ := addMod_nat ha hb (toNat_lt m) (toNat_lt _) (toNat_lt _) hc hbr hadd hsub
  rw [condSubMask_eq _ _ hc hbr]
  by_cases h : a.toNat + b.toNat < m.toNat
  · rw [decide_eq_true (hiff.mpr h), ctSelect_true]; exact hlt_eq h
  · rw [decide_eq_false (fun h1 => h (hiff.mp h1)), ctSelect_false]; exact hge_eq h

theorem toNat_subMod (a b m : U256) (ha : a.toNat < m.toNat) (hb : b.toNat < m.toNat) :
    (subMod a b m).toNat =
      if b.toNat ≤ a.toNat then a.toNat - b.toNat else a.toNat + m.toNat - b.toNat := by
  unfold subMod; dsimp only
  have ⟨hsub, hbr⟩ := toNat_subWithBorrow a b 0
  have ⟨hadd, hc⟩ := toNat_addWithCarry (subWithBorrow a b 0).1 m 0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hsub hadd
  have ⟨hiff, hle_eq, hgt_eq⟩ := subMod_nat ha hb (toNat_lt m) (toNat_lt _) (toNat_lt _) hbr hc hsub hadd
  rw [negBitMask_eq _ hbr]
  by_cases h : b.toNat ≤ a.toNat
  · rw [ite_eq_left h, decide_eq_false (fun h1 => hiff.mp h1 h), ctSelect_false]; exact hle_eq h
  · rw [ite_eq_right h, decide_eq_true (hiff.mpr h), ctSelect_true]; exact hgt_eq h

theorem mulRow4_spec (acc0 acc1 acc2 acc3 ai : UInt64) (b : U256) :
    let (r0, r1, r2, r3, r4) := mulRow4 acc0 acc1 acc2 acc3 ai b
    r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192 + r4.toNat * 2 ^ 256 =
      acc0.toNat + acc1.toNat * 2 ^ 64 + acc2.toNat * 2 ^ 128 + acc3.toNat * 2 ^ 192 +
      ai.toNat * b.toNat := by
  unfold mulRow4 toNat; dsimp only
  let p0 := macU64 acc0 ai b.l0 0
  have m0 := macU64_spec acc0 ai b.l0 0
  let p1 := macU64 acc1 ai b.l1 p0.2
  have m1 := macU64_spec acc1 ai b.l1 p0.2
  let p2 := macU64 acc2 ai b.l2 p1.2
  have m2 := macU64_spec acc2 ai b.l2 p1.2
  have m3 := macU64_spec acc3 ai b.l3 p2.2
  simp only [UInt64.toNat_zero] at m0
  have s1 := add_chain_step 64 128 rfl m0 m1
  have s2 := add_chain_step 128 192 rfl s1 m2
  have s3 := add_chain_step 192 256 rfl s2 m3
  rw [mul_expand4 ai.toNat b.l0.toNat b.l1.toNat b.l2.toNat b.l3.toNat]
  rw [Nat.add_zero] at s3
  exact s3

theorem toNat_mul (a b : U256) : (mul a b).toNat = a.toNat * b.toNat := by
  unfold mul
  have h0 := mulRow4_spec 0 0 0 0 a.l0 b
  rcases hq0 : mulRow4 0 0 0 0 a.l0 b with ⟨r0, t1, t2, t3, t4⟩
  rw [hq0] at h0; dsimp only at h0 ⊢
  have h1 := mulRow4_spec t1 t2 t3 t4 a.l1 b
  rcases hq1 : mulRow4 t1 t2 t3 t4 a.l1 b with ⟨r1, u2, u3, u4, u5⟩
  rw [hq1] at h1; dsimp only at h1 ⊢
  have h2 := mulRow4_spec u2 u3 u4 u5 a.l2 b
  rcases hq2 : mulRow4 u2 u3 u4 u5 a.l2 b with ⟨r2, v3, v4, v5, v6⟩
  rw [hq2] at h2; dsimp only at h2 ⊢
  have h3 := mulRow4_spec v3 v4 v5 v6 a.l3 b
  rcases hq3 : mulRow4 v3 v4 v5 v6 a.l3 b with ⟨r3, r4, r5, r6, r7⟩
  rw [hq3] at h3; dsimp only at h3 ⊢
  simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at h0
  have h1' := lift_row4 64 128 192 256 320 rfl rfl rfl rfl h1
  have h2' := lift_row4 128 192 256 320 384 rfl rfl rfl rfl h2
  have h3' := lift_row4 192 256 320 384 448 rfl rfl rfl rfl h3
  have c1 := telescope2
    (by rw [← h0]; ac_rfl : r0.toNat +
      (t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128 + t3.toNat * 2 ^ 192 + t4.toNat * 2 ^ 256) =
      a.l0.toNat * b.toNat)
    (by rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]; exact h1' : r1.toNat * 2 ^ 64 +
      (u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192 + u4.toNat * 2 ^ 256 + u5.toNat * 2 ^ 320) =
      (t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128 + t3.toNat * 2 ^ 192 + t4.toNat * 2 ^ 256) +
      a.l1.toNat * b.toNat * 2 ^ 64)
  have c2 := telescope2 c1
    (by rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]; exact h2' : r2.toNat * 2 ^ 128 +
      (v3.toNat * 2 ^ 192 + v4.toNat * 2 ^ 256 + v5.toNat * 2 ^ 320 + v6.toNat * 2 ^ 384) =
      (u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192 + u4.toNat * 2 ^ 256 + u5.toNat * 2 ^ 320) +
      a.l2.toNat * b.toNat * 2 ^ 128)
  have c3 := telescope_right c2 h3'
  have ha : a.toNat * b.toNat =
      a.l0.toNat * b.toNat + a.l1.toNat * b.toNat * 2 ^ 64 +
      a.l2.toNat * b.toNat * 2 ^ 128 + a.l3.toNat * b.toNat * 2 ^ 192 :=
    expand4_mul a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat b.toNat
  unfold U512.toNat; dsimp only
  rw [ha, ← c3]; ac_rfl

end U256

/-! ## `U384` proofs -/

namespace U384

theorem toNat_lt (x : U384) : x.toNat < 2 ^ 384 := by
  unfold toNat
  have h1 := limb_lt_step 64 128 rfl (UInt64.toNat_lt x.l0) (UInt64.toNat_lt x.l1)
  have h2 := limb_lt_step 128 192 rfl h1 (UInt64.toNat_lt x.l2)
  have h3 := limb_lt_step 192 256 rfl h2 (UInt64.toNat_lt x.l3)
  have h4 := limb_lt_step 256 320 rfl h3 (UInt64.toNat_lt x.l4)
  exact limb_lt_step 320 384 rfl h4 (UInt64.toNat_lt x.l5)

theorem toNat_ofNat (n : Nat) : (ofNat n).toNat = n % 2 ^ 384 := by
  unfold ofNat toNat
  simp only [ofNat_u64_toNat]
  rw [mod_pow_split n 64 64 128 rfl, mod_pow_split n 128 64 192 rfl,
      mod_pow_split n 192 64 256 rfl, mod_pow_split n 256 64 320 rfl,
      mod_pow_split n 320 64 384 rfl]

theorem ctSelect_true (a b : U384) : ctSelect (ctMask true) a b = a := by
  cases a; cases b; unfold ctSelect; simp only [ctSelectU64_true]

theorem ctSelect_false (a b : U384) : ctSelect (ctMask false) a b = b := by
  cases a; cases b; unfold ctSelect; simp only [ctSelectU64_false]

theorem ctSwap_spec (c : Bool) (a b : U384) :
    ctSwap (ctMask c) a b = if c then (b, a) else (a, b) := by
  cases c <;> cases a <;> cases b <;> unfold ctSwap <;>
    simp only [ctSwapU64_true, ctSwapU64_false, ↓reduceIte, Bool.false_eq_true]

theorem ctEq_iff (a b : U384) : ctEq a b = ctMask true ↔ a = b := by
  cases a with | mk a0 a1 a2 a3 a4 a5 =>
  cases b with | mk b0 b1 b2 b3 b4 b5 =>
  unfold ctEq
  rw [ctIsZeroMask_eq]
  constructor
  · intro h
    by_cases h0 :
        (a0 ^^^ b0) ||| (a1 ^^^ b1) ||| (a2 ^^^ b2) |||
        (a3 ^^^ b3) ||| (a4 ^^^ b4) ||| (a5 ^^^ b5) = 0
    · rcases (u64_or_eq_zero_iff _ _).mp h0 with ⟨h04, e5⟩
      rcases (u64_or_eq_zero_iff _ _).mp h04 with ⟨h03, e4⟩
      rcases (u64_or_eq_zero_iff _ _).mp h03 with ⟨h02, e3⟩
      rcases (u64_or_eq_zero_iff _ _).mp h02 with ⟨h01, e2⟩
      rcases (u64_or_eq_zero_iff _ _).mp h01 with ⟨e0, e1⟩
      rw [(u64_xor_eq_zero_iff _ _).mp e0, (u64_xor_eq_zero_iff _ _).mp e1,
          (u64_xor_eq_zero_iff _ _).mp e2, (u64_xor_eq_zero_iff _ _).mp e3,
          (u64_xor_eq_zero_iff _ _).mp e4, (u64_xor_eq_zero_iff _ _).mp e5]
    · rw [decide_eq_false h0, ctMask_false, ctMask_true] at h
      exact absurd h zero_ne_ctAllOnes
  · intro h; cases h
    have h0 :
        (a0 ^^^ a0) ||| (a1 ^^^ a1) ||| (a2 ^^^ a2) |||
        (a3 ^^^ a3) ||| (a4 ^^^ a4) ||| (a5 ^^^ a5) = 0 := by
      rw [(u64_xor_eq_zero_iff a0 a0).mpr rfl, (u64_xor_eq_zero_iff a1 a1).mpr rfl,
          (u64_xor_eq_zero_iff a2 a2).mpr rfl, (u64_xor_eq_zero_iff a3 a3).mpr rfl,
          (u64_xor_eq_zero_iff a4 a4).mpr rfl, (u64_xor_eq_zero_iff a5 a5).mpr rfl]; rfl
    rw [decide_eq_true h0]

theorem toNat_addWithCarry (a b : U384) (cin : UInt64) :
    (addWithCarry a b cin).1.toNat + (addWithCarry a b cin).2.toNat * 2 ^ 384 =
      a.toNat + b.toNat + (cin &&& 1).toNat ∧
    (addWithCarry a b cin).2.toNat ≤ 1 := by
  unfold addWithCarry toNat
  let p0 := adcU64 a.l0 b.l0 cin
  have ⟨h0, hc0⟩ := adcU64_spec a.l0 b.l0 cin
  let p1 := adcU64 a.l1 b.l1 p0.2
  have ⟨h1, hc1⟩ := adcU64_spec a.l1 b.l1 p0.2
  let p2 := adcU64 a.l2 b.l2 p1.2
  have ⟨h2, hc2⟩ := adcU64_spec a.l2 b.l2 p1.2
  let p3 := adcU64 a.l3 b.l3 p2.2
  have ⟨h3, hc3⟩ := adcU64_spec a.l3 b.l3 p2.2
  let p4 := adcU64 a.l4 b.l4 p3.2
  have ⟨h4, hc4⟩ := adcU64_spec a.l4 b.l4 p3.2
  have ⟨h5, hc5⟩ := adcU64_spec a.l5 b.l5 p4.2
  rw [u64_and_one_of_le_one hc0] at h1
  rw [u64_and_one_of_le_one hc1] at h2
  rw [u64_and_one_of_le_one hc2] at h3
  rw [u64_and_one_of_le_one hc3] at h4
  rw [u64_and_one_of_le_one hc4] at h5
  have s1 := add_chain_step 64 128 rfl h0 h1
  have s2 := add_chain_step 128 192 rfl s1 h2
  have s3 := add_chain_step 192 256 rfl s2 h3
  have s4 := add_chain_step 256 320 rfl s3 h4
  have s5 := add_chain_step 320 384 rfl s4 h5
  exact ⟨s5, hc5⟩

theorem toNat_subWithBorrow (a b : U384) (bin : UInt64) :
    (subWithBorrow a b bin).1.toNat + b.toNat + (bin &&& 1).toNat =
      a.toNat + (subWithBorrow a b bin).2.toNat * 2 ^ 384 ∧
    (subWithBorrow a b bin).2.toNat ≤ 1 := by
  unfold subWithBorrow toNat
  let p0 := sbbU64 a.l0 b.l0 bin
  have ⟨h0, hb0⟩ := sbbU64_spec a.l0 b.l0 bin
  let p1 := sbbU64 a.l1 b.l1 p0.2
  have ⟨h1, hb1⟩ := sbbU64_spec a.l1 b.l1 p0.2
  let p2 := sbbU64 a.l2 b.l2 p1.2
  have ⟨h2, hb2⟩ := sbbU64_spec a.l2 b.l2 p1.2
  let p3 := sbbU64 a.l3 b.l3 p2.2
  have ⟨h3, hb3⟩ := sbbU64_spec a.l3 b.l3 p2.2
  let p4 := sbbU64 a.l4 b.l4 p3.2
  have ⟨h4, hb4⟩ := sbbU64_spec a.l4 b.l4 p3.2
  have ⟨h5, hb5⟩ := sbbU64_spec a.l5 b.l5 p4.2
  rw [u64_and_one_of_le_one hb0] at h1
  rw [u64_and_one_of_le_one hb1] at h2
  rw [u64_and_one_of_le_one hb2] at h3
  rw [u64_and_one_of_le_one hb3] at h4
  rw [u64_and_one_of_le_one hb4] at h5
  have s1 := sub_chain_step 64 128 rfl h0 h1
  have s2 := sub_chain_step 128 192 rfl s1 h2
  have s3 := sub_chain_step 192 256 rfl s2 h3
  have s4 := sub_chain_step 256 320 rfl s3 h4
  have s5 := sub_chain_step 320 384 rfl s4 h5
  exact ⟨s5, hb5⟩

theorem ctLt_iff (a b : U384) : ctLt a b = ctMask true ↔ a.toNat < b.toNat := by
  unfold ctLt
  have ⟨hsub, hb⟩ := toNat_subWithBorrow a b 0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hsub
  have hbr := borrow_eq_lt (toNat_lt _) (toNat_lt a) hb hsub
  rw [negBitMask_eq _ hb, hbr]
  by_cases hlt : a.toNat < b.toNat
  · rw [ite_eq_left hlt]; exact ⟨fun _ => hlt, fun _ => rfl⟩
  · rw [ite_eq_right hlt]; exact ⟨fun h => absurd h zero_ne_ctAllOnes, fun h => absurd h hlt⟩

theorem toNat_addMod (a b m : U384) (ha : a.toNat < m.toNat) (hb : b.toNat < m.toNat) :
    (addMod a b m).toNat = (a.toNat + b.toNat) % m.toNat := by
  unfold addMod; dsimp only
  have ⟨hadd, hc⟩ := toNat_addWithCarry a b 0
  have ⟨hsub, hbr⟩ := toNat_subWithBorrow (addWithCarry a b 0).1 m 0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hadd hsub
  have ⟨hiff, hlt_eq, hge_eq⟩ := addMod_nat ha hb (toNat_lt m) (toNat_lt _) (toNat_lt _) hc hbr hadd hsub
  rw [condSubMask_eq _ _ hc hbr]
  by_cases h : a.toNat + b.toNat < m.toNat
  · rw [decide_eq_true (hiff.mpr h), ctSelect_true]; exact hlt_eq h
  · rw [decide_eq_false (fun h1 => h (hiff.mp h1)), ctSelect_false]; exact hge_eq h

theorem toNat_subMod (a b m : U384) (ha : a.toNat < m.toNat) (hb : b.toNat < m.toNat) :
    (subMod a b m).toNat =
      if b.toNat ≤ a.toNat then a.toNat - b.toNat else a.toNat + m.toNat - b.toNat := by
  unfold subMod; dsimp only
  have ⟨hsub, hbr⟩ := toNat_subWithBorrow a b 0
  have ⟨hadd, hc⟩ := toNat_addWithCarry (subWithBorrow a b 0).1 m 0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hsub hadd
  have ⟨hiff, hle_eq, hgt_eq⟩ := subMod_nat ha hb (toNat_lt m) (toNat_lt _) (toNat_lt _) hbr hc hsub hadd
  rw [negBitMask_eq _ hbr]
  by_cases h : b.toNat ≤ a.toNat
  · rw [ite_eq_left h, decide_eq_false (fun h1 => hiff.mp h1 h), ctSelect_false]; exact hle_eq h
  · rw [ite_eq_right h, decide_eq_true (hiff.mpr h), ctSelect_true]; exact hgt_eq h

end U384

/-! ## `U512` proofs -/

namespace U512

theorem toNat_lt (x : U512) : x.toNat < 2 ^ 512 := by
  unfold toNat
  have h1 := limb_lt_step 64 128 rfl (UInt64.toNat_lt x.l0) (UInt64.toNat_lt x.l1)
  have h2 := limb_lt_step 128 192 rfl h1 (UInt64.toNat_lt x.l2)
  have h3 := limb_lt_step 192 256 rfl h2 (UInt64.toNat_lt x.l3)
  have h4 := limb_lt_step 256 320 rfl h3 (UInt64.toNat_lt x.l4)
  have h5 := limb_lt_step 320 384 rfl h4 (UInt64.toNat_lt x.l5)
  have h6 := limb_lt_step 384 448 rfl h5 (UInt64.toNat_lt x.l6)
  exact limb_lt_step 448 512 rfl h6 (UInt64.toNat_lt x.l7)

theorem toNat_ofNat (n : Nat) : (ofNat n).toNat = n % 2 ^ 512 := by
  unfold ofNat toNat
  simp only [ofNat_u64_toNat]
  rw [mod_pow_split n 64 64 128 rfl, mod_pow_split n 128 64 192 rfl,
      mod_pow_split n 192 64 256 rfl, mod_pow_split n 256 64 320 rfl,
      mod_pow_split n 320 64 384 rfl, mod_pow_split n 384 64 448 rfl,
      mod_pow_split n 448 64 512 rfl]

theorem toNat_ofU256 (x : U256) : (ofU256 x).toNat = x.toNat := by
  unfold ofU256 toNat U256.toNat; dsimp only
  calc _ = x.l0.toNat + x.l1.toNat * 2 ^ 64 + x.l2.toNat * 2 ^ 128 + x.l3.toNat * 2 ^ 192 +
            (0 : UInt64).toNat * 2 ^ 256 + (0 : UInt64).toNat * 2 ^ 320 +
            (0 : UInt64).toNat * 2 ^ 384 := add_zero_u64_limb _ 448
       _ = x.l0.toNat + x.l1.toNat * 2 ^ 64 + x.l2.toNat * 2 ^ 128 + x.l3.toNat * 2 ^ 192 +
            (0 : UInt64).toNat * 2 ^ 256 + (0 : UInt64).toNat * 2 ^ 320 := add_zero_u64_limb _ 384
       _ = x.l0.toNat + x.l1.toNat * 2 ^ 64 + x.l2.toNat * 2 ^ 128 + x.l3.toNat * 2 ^ 192 +
            (0 : UInt64).toNat * 2 ^ 256 := add_zero_u64_limb _ 320
       _ = x.l0.toNat + x.l1.toNat * 2 ^ 64 + x.l2.toNat * 2 ^ 128 +
            x.l3.toNat * 2 ^ 192 := add_zero_u64_limb _ 256

theorem ctSelect_true (a b : U512) : ctSelect (ctMask true) a b = a := by
  cases a; cases b; unfold ctSelect; simp only [ctSelectU64_true]

theorem ctSelect_false (a b : U512) : ctSelect (ctMask false) a b = b := by
  cases a; cases b; unfold ctSelect; simp only [ctSelectU64_false]

theorem ctSwap_spec (c : Bool) (a b : U512) :
    ctSwap (ctMask c) a b = if c then (b, a) else (a, b) := by
  cases c <;> cases a <;> cases b <;> unfold ctSwap <;>
    simp only [ctSwapU64_true, ctSwapU64_false, ↓reduceIte, Bool.false_eq_true]

theorem ctEq_iff (a b : U512) : ctEq a b = ctMask true ↔ a = b := by
  cases a with | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  cases b with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
  unfold ctEq
  rw [ctIsZeroMask_eq]
  constructor
  · intro h
    by_cases h0 :
        (a0 ^^^ b0) ||| (a1 ^^^ b1) ||| (a2 ^^^ b2) ||| (a3 ^^^ b3) |||
        (a4 ^^^ b4) ||| (a5 ^^^ b5) ||| (a6 ^^^ b6) ||| (a7 ^^^ b7) = 0
    · rcases (u64_or_eq_zero_iff _ _).mp h0 with ⟨h06, e7⟩
      rcases (u64_or_eq_zero_iff _ _).mp h06 with ⟨h05, e6⟩
      rcases (u64_or_eq_zero_iff _ _).mp h05 with ⟨h04, e5⟩
      rcases (u64_or_eq_zero_iff _ _).mp h04 with ⟨h03, e4⟩
      rcases (u64_or_eq_zero_iff _ _).mp h03 with ⟨h02, e3⟩
      rcases (u64_or_eq_zero_iff _ _).mp h02 with ⟨h01, e2⟩
      rcases (u64_or_eq_zero_iff _ _).mp h01 with ⟨e0, e1⟩
      rw [(u64_xor_eq_zero_iff _ _).mp e0, (u64_xor_eq_zero_iff _ _).mp e1,
          (u64_xor_eq_zero_iff _ _).mp e2, (u64_xor_eq_zero_iff _ _).mp e3,
          (u64_xor_eq_zero_iff _ _).mp e4, (u64_xor_eq_zero_iff _ _).mp e5,
          (u64_xor_eq_zero_iff _ _).mp e6, (u64_xor_eq_zero_iff _ _).mp e7]
    · rw [decide_eq_false h0, ctMask_false, ctMask_true] at h
      exact absurd h zero_ne_ctAllOnes
  · intro h; cases h
    have h0 :
        (a0 ^^^ a0) ||| (a1 ^^^ a1) ||| (a2 ^^^ a2) ||| (a3 ^^^ a3) |||
        (a4 ^^^ a4) ||| (a5 ^^^ a5) ||| (a6 ^^^ a6) ||| (a7 ^^^ a7) = 0 := by
      rw [(u64_xor_eq_zero_iff a0 a0).mpr rfl, (u64_xor_eq_zero_iff a1 a1).mpr rfl,
          (u64_xor_eq_zero_iff a2 a2).mpr rfl, (u64_xor_eq_zero_iff a3 a3).mpr rfl,
          (u64_xor_eq_zero_iff a4 a4).mpr rfl, (u64_xor_eq_zero_iff a5 a5).mpr rfl,
          (u64_xor_eq_zero_iff a6 a6).mpr rfl, (u64_xor_eq_zero_iff a7 a7).mpr rfl]; rfl
    rw [decide_eq_true h0]

theorem toNat_addWithCarry (a b : U512) (cin : UInt64) :
    (addWithCarry a b cin).1.toNat + (addWithCarry a b cin).2.toNat * 2 ^ 512 =
      a.toNat + b.toNat + (cin &&& 1).toNat ∧
    (addWithCarry a b cin).2.toNat ≤ 1 := by
  unfold addWithCarry toNat
  let p0 := adcU64 a.l0 b.l0 cin
  have ⟨h0, hc0⟩ := adcU64_spec a.l0 b.l0 cin
  let p1 := adcU64 a.l1 b.l1 p0.2
  have ⟨h1, hc1⟩ := adcU64_spec a.l1 b.l1 p0.2
  let p2 := adcU64 a.l2 b.l2 p1.2
  have ⟨h2, hc2⟩ := adcU64_spec a.l2 b.l2 p1.2
  let p3 := adcU64 a.l3 b.l3 p2.2
  have ⟨h3, hc3⟩ := adcU64_spec a.l3 b.l3 p2.2
  let p4 := adcU64 a.l4 b.l4 p3.2
  have ⟨h4, hc4⟩ := adcU64_spec a.l4 b.l4 p3.2
  let p5 := adcU64 a.l5 b.l5 p4.2
  have ⟨h5, hc5⟩ := adcU64_spec a.l5 b.l5 p4.2
  let p6 := adcU64 a.l6 b.l6 p5.2
  have ⟨h6, hc6⟩ := adcU64_spec a.l6 b.l6 p5.2
  have ⟨h7, hc7⟩ := adcU64_spec a.l7 b.l7 p6.2
  rw [u64_and_one_of_le_one hc0] at h1
  rw [u64_and_one_of_le_one hc1] at h2
  rw [u64_and_one_of_le_one hc2] at h3
  rw [u64_and_one_of_le_one hc3] at h4
  rw [u64_and_one_of_le_one hc4] at h5
  rw [u64_and_one_of_le_one hc5] at h6
  rw [u64_and_one_of_le_one hc6] at h7
  have s1 := add_chain_step 64 128 rfl h0 h1
  have s2 := add_chain_step 128 192 rfl s1 h2
  have s3 := add_chain_step 192 256 rfl s2 h3
  have s4 := add_chain_step 256 320 rfl s3 h4
  have s5 := add_chain_step 320 384 rfl s4 h5
  have s6 := add_chain_step 384 448 rfl s5 h6
  have s7 := add_chain_step 448 512 rfl s6 h7
  exact ⟨s7, hc7⟩

theorem toNat_subWithBorrow (a b : U512) (bin : UInt64) :
    (subWithBorrow a b bin).1.toNat + b.toNat + (bin &&& 1).toNat =
      a.toNat + (subWithBorrow a b bin).2.toNat * 2 ^ 512 ∧
    (subWithBorrow a b bin).2.toNat ≤ 1 := by
  unfold subWithBorrow toNat
  let p0 := sbbU64 a.l0 b.l0 bin
  have ⟨h0, hb0⟩ := sbbU64_spec a.l0 b.l0 bin
  let p1 := sbbU64 a.l1 b.l1 p0.2
  have ⟨h1, hb1⟩ := sbbU64_spec a.l1 b.l1 p0.2
  let p2 := sbbU64 a.l2 b.l2 p1.2
  have ⟨h2, hb2⟩ := sbbU64_spec a.l2 b.l2 p1.2
  let p3 := sbbU64 a.l3 b.l3 p2.2
  have ⟨h3, hb3⟩ := sbbU64_spec a.l3 b.l3 p2.2
  let p4 := sbbU64 a.l4 b.l4 p3.2
  have ⟨h4, hb4⟩ := sbbU64_spec a.l4 b.l4 p3.2
  let p5 := sbbU64 a.l5 b.l5 p4.2
  have ⟨h5, hb5⟩ := sbbU64_spec a.l5 b.l5 p4.2
  let p6 := sbbU64 a.l6 b.l6 p5.2
  have ⟨h6, hb6⟩ := sbbU64_spec a.l6 b.l6 p5.2
  have ⟨h7, hb7⟩ := sbbU64_spec a.l7 b.l7 p6.2
  rw [u64_and_one_of_le_one hb0] at h1
  rw [u64_and_one_of_le_one hb1] at h2
  rw [u64_and_one_of_le_one hb2] at h3
  rw [u64_and_one_of_le_one hb3] at h4
  rw [u64_and_one_of_le_one hb4] at h5
  rw [u64_and_one_of_le_one hb5] at h6
  rw [u64_and_one_of_le_one hb6] at h7
  have s1 := sub_chain_step 64 128 rfl h0 h1
  have s2 := sub_chain_step 128 192 rfl s1 h2
  have s3 := sub_chain_step 192 256 rfl s2 h3
  have s4 := sub_chain_step 256 320 rfl s3 h4
  have s5 := sub_chain_step 320 384 rfl s4 h5
  have s6 := sub_chain_step 384 448 rfl s5 h6
  have s7 := sub_chain_step 448 512 rfl s6 h7
  exact ⟨s7, hb7⟩

theorem ctLt_iff (a b : U512) : ctLt a b = ctMask true ↔ a.toNat < b.toNat := by
  unfold ctLt
  have ⟨hsub, hb⟩ := toNat_subWithBorrow a b 0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hsub
  have hbr := borrow_eq_lt (toNat_lt _) (toNat_lt a) hb hsub
  rw [negBitMask_eq _ hb, hbr]
  by_cases hlt : a.toNat < b.toNat
  · rw [ite_eq_left hlt]; exact ⟨fun _ => hlt, fun _ => rfl⟩
  · rw [ite_eq_right hlt]; exact ⟨fun h => absurd h zero_ne_ctAllOnes, fun h => absurd h hlt⟩

theorem toNat_addMod (a b m : U512) (ha : a.toNat < m.toNat) (hb : b.toNat < m.toNat) :
    (addMod a b m).toNat = (a.toNat + b.toNat) % m.toNat := by
  unfold addMod; dsimp only
  have ⟨hadd, hc⟩ := toNat_addWithCarry a b 0
  have ⟨hsub, hbr⟩ := toNat_subWithBorrow (addWithCarry a b 0).1 m 0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hadd hsub
  have ⟨hiff, hlt_eq, hge_eq⟩ := addMod_nat ha hb (toNat_lt m) (toNat_lt _) (toNat_lt _) hc hbr hadd hsub
  rw [condSubMask_eq _ _ hc hbr]
  by_cases h : a.toNat + b.toNat < m.toNat
  · rw [decide_eq_true (hiff.mpr h), ctSelect_true]; exact hlt_eq h
  · rw [decide_eq_false (fun h1 => h (hiff.mp h1)), ctSelect_false]; exact hge_eq h

theorem toNat_subMod (a b m : U512) (ha : a.toNat < m.toNat) (hb : b.toNat < m.toNat) :
    (subMod a b m).toNat =
      if b.toNat ≤ a.toNat then a.toNat - b.toNat else a.toNat + m.toNat - b.toNat := by
  unfold subMod; dsimp only
  have ⟨hsub, hbr⟩ := toNat_subWithBorrow a b 0
  have ⟨hadd, hc⟩ := toNat_addWithCarry (subWithBorrow a b 0).1 m 0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hsub hadd
  have ⟨hiff, hle_eq, hgt_eq⟩ := subMod_nat ha hb (toNat_lt m) (toNat_lt _) (toNat_lt _) hbr hc hsub hadd
  rw [negBitMask_eq _ hbr]
  by_cases h : b.toNat ≤ a.toNat
  · rw [ite_eq_left h, decide_eq_false (fun h1 => hiff.mp h1 h), ctSelect_false]; exact hle_eq h
  · rw [ite_eq_right h, decide_eq_true (hiff.mpr h), ctSelect_true]; exact hgt_eq h

end U512

/-! ## Constant-time 256-bit Montgomery proofs -/

private theorem hensel_lift_u64 (m0 y : UInt64) (k : Nat)
    (hk1 : 1 ≤ k) (hk32 : k ≤ 32) (h : (m0 * y).toNat % 2 ^ k = 1) :
    (m0 * (y * (2 - m0 * y))).toNat % 2 ^ (2 * k) = 1 := by
  let u := (m0 * y).toNat
  have huLt : u < 2 ^ 64 := UInt64.toNat_lt (m0 * y)
  have hpow : 2 ^ (2 * k) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  have huEq : (m0 * (y * (2 - m0 * y))).toNat % 2 ^ (2 * k) =
      (u * (2 ^ 64 + 2 - u)) % 2 ^ (2 * k) := by
    have h1 : (m0 * (y * (2 - m0 * y))).toNat =
        (m0.toNat * (y.toNat * ((2 ^ 64 - u + 2) % 2 ^ 64) % 2 ^ 64)) % 2 ^ 64 := by
      simp only [u, UInt64.toNat_mul, UInt64.toNat_sub]
      rfl
    rw [h1, Nat.mod_mod_of_dvd _ hpow]
    have hmul1 : m0.toNat * (y.toNat * ((2 ^ 64 - u + 2) % 2 ^ 64) % 2 ^ 64) % 2 ^ (2 * k) =
        (m0.toNat * (y.toNat * ((2 ^ 64 - u + 2) % 2 ^ 64))) % 2 ^ (2 * k) := by
      rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ hpow, ← Nat.mul_mod]
    rw [hmul1, ← Nat.mul_assoc, Nat.mul_mod]
    have hu2 : (m0.toNat * y.toNat) % 2 ^ (2 * k) = u % 2 ^ (2 * k) := by
      have : u = (m0.toNat * y.toNat) % 2 ^ 64 := UInt64.toNat_mul m0 y
      rw [this, Nat.mod_mod_of_dvd _ hpow]
    have hsub2 : (2 ^ 64 - u + 2) % 2 ^ 64 % 2 ^ (2 * k) = (2 ^ 64 + 2 - u) % 2 ^ (2 * k) := by
      rw [Nat.mod_mod_of_dvd _ hpow]
      congr 1; omega
    rw [hu2, hsub2, ← Nat.mul_mod]
  rw [huEq]
  have hq : u = 1 + (u / 2 ^ k) * 2 ^ k := by
    have := Nat.div_add_mod u (2 ^ k)
    rw [h, Nat.mul_comm (2 ^ k) (u / 2 ^ k)] at this
    omega
  let t := u / 2 ^ k
  have h2k : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by
    rw [← Nat.pow_add, Nat.two_mul]
  have hident : u * (2 ^ 64 + 2 - u) + (u - 1) * (u - 1) = 1 + u * 2 ^ 64 := by
    have ha : u * (2 ^ 64 + 2 - u) + u * u = u * (2 ^ 64 + 2) := by
      rw [← Nat.mul_add]; congr 1; omega
    have hb : (u - 1) * (u - 1) + 2 * u = u * u + 1 := by
      have hu1 : u = (u - 1) + 1 := by omega
      have hsq : u * u = ((u - 1) + 1) * ((u - 1) + 1) := by rw [← hu1]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at hsq
      omega
    have hc : u * (2 ^ 64 + 2) = u * 2 ^ 64 + 2 * u := by
      rw [Nat.mul_add, Nat.mul_comm u 2]
    omega
  have hdvd1 : 2 ^ (2 * k) ∣ (u - 1) * (u - 1) := by
    have hu1 : u - 1 = t * 2 ^ k := by change u - 1 = (u / 2 ^ k) * 2 ^ k; omega
    rw [hu1]
    refine ⟨t * t, ?_⟩
    rw [← h2k]
    ac_rfl
  have hdvd2 : 2 ^ (2 * k) ∣ u * 2 ^ 64 := Nat.dvd_trans hpow (Nat.dvd_mul_left _ _)
  rcases hdvd1 with ⟨c1, hc1⟩
  rcases hdvd2 with ⟨c2, hc2⟩
  have hlt1 : 1 < 2 ^ (2 * k) := by
    have : 2 ^ 2 ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hcomm1 : 2 ^ (2 * k) * c1 = c1 * 2 ^ (2 * k) := Nat.mul_comm _ _
  have hcomm2 : 2 ^ (2 * k) * c2 = c2 * 2 ^ (2 * k) := Nat.mul_comm _ _
  have hdiff : u * (2 ^ 64 + 2 - u) = 1 + (c2 - c1) * 2 ^ (2 * k) := by
    have hge1 : 1 ≤ u * (2 ^ 64 + 2 - u) := Nat.mul_pos (by omega) (by omega)
    have hle : c1 * 2 ^ (2 * k) ≤ c2 * 2 ^ (2 * k) := by
      have : (u - 1) * (u - 1) ≤ u * 2 ^ 64 := by omega
      rw [hc1, hc2, hcomm1, hcomm2] at this
      exact this
    rw [Nat.sub_mul]
    omega
  rw [hdiff, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt1]

private theorem montN0_neg_of_inv (m0 y6 : UInt64)
    (h6 : (m0 * y6).toNat % 2 ^ 64 = 1) :
    (m0.toNat * (0 - y6).toNat + 1) % 2 ^ 64 = 0 := by
  have hm6 : (m0.toNat * y6.toNat) % 2 ^ 64 = 1 := by
    rw [← UInt64.toNat_mul, ← Nat.mod_eq_of_lt (UInt64.toNat_lt (m0 * y6))]
    exact h6
  have hy6Pos : 0 < y6.toNat := by
    cases hy : y6.toNat with
    | zero => rw [hy, Nat.mul_zero] at hm6; omega
    | succ k => omega
  have hy6Lt := UInt64.toNat_lt y6
  have hneg : (0 - y6).toNat = 2 ^ 64 - y6.toNat := by
    rw [UInt64.toNat_sub, UInt64.toNat_zero]; omega
  rw [hneg]
  have hmul : m0.toNat * (2 ^ 64 - y6.toNat) + 1 + m0.toNat * y6.toNat =
      m0.toNat * 2 ^ 64 + 1 := by
    have h1' : m0.toNat * (2 ^ 64 - y6.toNat) + m0.toNat * y6.toNat = m0.toNat * 2 ^ 64 := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  have hdiv := Nat.div_add_mod (m0.toNat * y6.toNat) (2 ^ 64)
  rw [hm6] at hdiv
  have hq : m0.toNat * (2 ^ 64 - y6.toNat) + 1 =
      (m0.toNat - (m0.toNat * y6.toNat) / 2 ^ 64) * 2 ^ 64 := by
    have hle : (m0.toNat * y6.toNat) / 2 ^ 64 ≤ m0.toNat := by
      have : m0.toNat * y6.toNat ≤ m0.toNat * 2 ^ 64 := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [Nat.sub_mul]
    have hc : 2 ^ 64 * (m0.toNat * y6.toNat / 2 ^ 64) = (m0.toNat * y6.toNat / 2 ^ 64) * 2 ^ 64 :=
      Nat.mul_comm _ _
    omega
  rw [hq, Nat.mul_mod_left]

private theorem hensel_6_steps (m0 : UInt64) (hodd : m0.toNat % 2 = 1) :
    let y1 := (1 : UInt64) * (2 - m0 * 1)
    let y2 := y1 * (2 - m0 * y1)
    let y3 := y2 * (2 - m0 * y2)
    let y4 := y3 * (2 - m0 * y3)
    let y5 := y4 * (2 - m0 * y4)
    let y6 := y5 * (2 - m0 * y5)
    (m0.toNat * (0 - y6).toNat + 1) % 2 ^ 64 = 0 := by
  intro y1 y2 y3 y4 y5 y6
  have h0 : (m0 * (1 : UInt64)).toNat % 2 ^ 1 = 1 := by
    rw [UInt64.mul_one]; exact hodd
  have h1 : (m0 * y1).toNat % 2 ^ 2 = 1 := hensel_lift_u64 m0 1 1 (by omega) (by omega) h0
  have h2 : (m0 * y2).toNat % 2 ^ 4 = 1 := hensel_lift_u64 m0 y1 2 (by omega) (by omega) h1
  have h3 : (m0 * y3).toNat % 2 ^ 8 = 1 := hensel_lift_u64 m0 y2 4 (by omega) (by omega) h2
  have h4 : (m0 * y4).toNat % 2 ^ 16 = 1 := hensel_lift_u64 m0 y3 8 (by omega) (by omega) h3
  have h5 : (m0 * y5).toNat % 2 ^ 32 = 1 := hensel_lift_u64 m0 y4 16 (by omega) (by omega) h4
  have h6 : (m0 * y6).toNat % 2 ^ 64 = 1 := hensel_lift_u64 m0 y5 32 (by omega) (by omega) h5
  exact montN0_neg_of_inv m0 y6 h6

theorem montN0_spec (m0 : UInt64) (hodd : m0.toNat % 2 = 1) :
    (m0.toNat * (montN0 m0).toNat + 1) % 2 ^ 64 = 0 :=
  hensel_6_steps m0 hodd

private theorem montRedStep256_spec (w0 w1 w2 w3 w4 : UInt64) (m : U256) (n0 : UInt64)
    (hn0 : (m.l0.toNat * n0.toNat + 1) % 2 ^ 64 = 0) :
    let (r0, r1, r2, r3, cout) := montRedStep256 w0 w1 w2 w3 w4 m n0
    (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192 +
      cout.toNat * 2 ^ 256) * 2 ^ 64 =
      (w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192 +
        w4.toNat * 2 ^ 256) + (w0 * n0).toNat * m.toNat ∧
    cout.toNat ≤ 1 := by
  unfold montRedStep256 U256.toNat
  dsimp only
  let q := w0 * n0
  let p0 := macU64 w0 q m.l0 0
  have m0 := macU64_spec w0 q m.l0 0
  let p1 := macU64 w1 q m.l1 p0.2
  have m1 := macU64_spec w1 q m.l1 p0.2
  let p2 := macU64 w2 q m.l2 p1.2
  have m2 := macU64_spec w2 q m.l2 p1.2
  let p3 := macU64 w3 q m.l3 p2.2
  have m3 := macU64_spec w3 q m.l3 p2.2
  have a4 := adcU64_spec w4 p3.2 0
  simp only [UInt64.toNat_zero, Nat.add_zero] at m0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at a4
  have hlo0_mod : (w0.toNat + q.toNat * m.l0.toNat) % 2 ^ 64 = 0 := by
    have hqNat : q.toNat = (w0.toNat * n0.toNat) % 2 ^ 64 := UInt64.toNat_mul w0 n0
    rw [hqNat, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hfact : w0.toNat + w0.toNat * n0.toNat * m.l0.toNat =
        w0.toNat * (m.l0.toNat * n0.toNat + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm n0.toNat m.l0.toNat, Nat.add_comm]
    rw [hfact, Nat.mul_mod, hn0, Nat.mul_zero, Nat.zero_mod]
  have hlo0 : p0.1.toNat = 0 := by
    have hlt := UInt64.toNat_lt p0.1
    have h1 : p0.1.toNat % 2 ^ 64 = 0 := by
      have hsum0 : (p0.1.toNat + p0.2.toNat * 2 ^ 64) % 2 ^ 64 = 0 := by
        rw [show p0.1.toNat + p0.2.toNat * 2 ^ 64 = w0.toNat + q.toNat * m.l0.toNat from m0]
        exact hlo0_mod
      rw [Nat.add_mul_mod_self_right] at hsum0
      exact hsum0
    rw [Nat.mod_eq_of_lt hlt] at h1
    exact h1
  rw [hlo0, Nat.zero_add] at m0
  have s1 := add_chain_step 64 128 rfl m1 m2
  have s2 := add_chain_step 128 192 rfl s1 m3
  have a4' : (adcU64 w4 p3.2 0).1.toNat + (adcU64 w4 p3.2 0).2.toNat * 2 ^ 64 =
      w4.toNat + 0 + p3.2.toNat := by rw [Nat.add_zero]; exact a4.1
  have s3 := add_chain_step 192 256 rfl s2 a4'
  have s3mul : (p1.1.toNat + p2.1.toNat * 2 ^ 64 + p3.1.toNat * 2 ^ 128 +
      (adcU64 w4 p3.2 0).1.toNat * 2 ^ 192 + (adcU64 w4 p3.2 0).2.toNat * 2 ^ 256) * 2 ^ 64 =
      ((w1.toNat + w2.toNat * 2 ^ 64 + w3.toNat * 2 ^ 128 + w4.toNat * 2 ^ 192) +
       (q.toNat * m.l1.toNat + q.toNat * m.l2.toNat * 2 ^ 64 + q.toNat * m.l3.toNat * 2 ^ 128) +
       p0.2.toNat) * 2 ^ 64 := by
    have hs := congrArg (· * 2 ^ 64) s3
    rw [Nat.zero_mul, Nat.add_zero] at hs
    exact hs
  have hm0' : p0.2.toNat * 2 ^ 64 = w0.toNat + q.toNat * m.l0.toNat := m0
  have hrhs : ((w1.toNat + w2.toNat * 2 ^ 64 + w3.toNat * 2 ^ 128 + w4.toNat * 2 ^ 192) +
       (q.toNat * m.l1.toNat + q.toNat * m.l2.toNat * 2 ^ 64 + q.toNat * m.l3.toNat * 2 ^ 128) +
       p0.2.toNat) * 2 ^ 64 =
      (w1.toNat + w2.toNat * 2 ^ 64 + w3.toNat * 2 ^ 128 + w4.toNat * 2 ^ 192) * 2 ^ 64 +
      (q.toNat * m.l1.toNat + q.toNat * m.l2.toNat * 2 ^ 64 + q.toNat * m.l3.toNat * 2 ^ 128) * 2 ^ 64 +
      (w0.toNat + q.toNat * m.l0.toNat) := by
    rw [Nat.add_mul, Nat.add_mul, hm0']
  rw [hrhs] at s3mul
  have hwExp : (w1.toNat + w2.toNat * 2 ^ 64 + w3.toNat * 2 ^ 128 + w4.toNat * 2 ^ 192) * 2 ^ 64 =
      w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192 + w4.toNat * 2 ^ 256 := by
    simp only [Nat.add_mul]
    rw [mul_shift_eq 64 64 128 rfl, mul_shift_eq 128 64 192 rfl,
        mul_shift_eq 192 64 256 rfl]
  have hqExp : (q.toNat * m.l1.toNat + q.toNat * m.l2.toNat * 2 ^ 64 +
      q.toNat * m.l3.toNat * 2 ^ 128) * 2 ^ 64 =
      q.toNat * m.l1.toNat * 2 ^ 64 + q.toNat * m.l2.toNat * 2 ^ 128 +
      q.toNat * m.l3.toNat * 2 ^ 192 := by
    simp only [Nat.add_mul]
    rw [mul_shift_eq 64 64 128 rfl, mul_shift_eq 128 64 192 rfl]
  rw [hwExp, hqExp] at s3mul
  rw [mul_expand4 q.toNat m.l0.toNat m.l1.toNat m.l2.toNat m.l3.toNat]
  refine ⟨?_, a4.2⟩
  rw [s3mul]; ac_rfl

private theorem ctCondSub256_spec (u : U256) (hi : UInt64) (m : U256)
    (hhi : hi.toNat ≤ 1) (hbound : u.toNat + hi.toNat * 2 ^ 256 < 2 * m.toNat) :
    (ctCondSub256 u hi m).toNat = (u.toNat + hi.toNat * 2 ^ 256) % m.toNat ∧
    (ctCondSub256 u hi m).toNat < m.toNat := by
  unfold ctCondSub256; dsimp only
  have ⟨hsub, hbr⟩ := U256.toNat_subWithBorrow u m 0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hsub
  have ⟨hiff, hlt_eq, hge_eq⟩ := condSub_nat (U256.toNat_lt u) (U256.toNat_lt _) (U256.toNat_lt m)
    hhi hbr hbound hsub
  rw [condSubMask_eq _ _ hhi hbr]
  by_cases h : u.toNat + hi.toNat * 2 ^ 256 < m.toNat
  · rw [decide_eq_true (hiff.mpr h), U256.ctSelect_true]; exact hlt_eq h
  · rw [decide_eq_false (fun h1 => h (hiff.mp h1)), U256.ctSelect_false]; exact hge_eq h

private theorem montCiosStep256_spec (t0 t1 t2 t3 t4 ai : UInt64) (b m : U256) (n0 : UInt64)
    (ht : t0.toNat + t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128 + t3.toNat * 2 ^ 192 +
      t4.toNat * 2 ^ 256 < 2 * m.toNat)
    (hb : b.toNat < m.toNat)
    (hn0 : (m.l0.toNat * n0.toNat + 1) % 2 ^ 64 = 0) :
    let (u0, u1, u2, u3, u4) := montCiosStep256 t0 t1 t2 t3 t4 ai b m n0
    ∃ q : Nat,
      (u0.toNat + u1.toNat * 2 ^ 64 + u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192 +
        u4.toNat * 2 ^ 256) * 2 ^ 64 =
        (t0.toNat + t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128 + t3.toNat * 2 ^ 192 +
          t4.toNat * 2 ^ 256) + ai.toNat * b.toNat + q * m.toNat ∧
      u0.toNat + u1.toNat * 2 ^ 64 + u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192 +
        u4.toNat * 2 ^ 256 < 2 * m.toNat ∧
      u4.toNat ≤ 1 := by
  unfold montCiosStep256
  have hrow := U256.mulRow4_spec t0 t1 t2 t3 ai b
  rcases hqr : U256.mulRow4 t0 t1 t2 t3 ai b with ⟨s0, s1, s2, s3, c⟩
  rw [hqr] at hrow; dsimp only at hrow ⊢
  have hadc := adcU64_spec t4 c 0
  rcases hqa : adcU64 t4 c 0 with ⟨s4, s5⟩
  rw [hqa] at hadc; dsimp only at hadc ⊢
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hadc
  have hred := montRedStep256_spec s0 s1 s2 s3 s4 m n0 hn0
  rcases hqm : montRedStep256 s0 s1 s2 s3 s4 m n0 with ⟨u0, u1, u2, u3, c2⟩
  rw [hqm] at hred; dsimp only at hred ⊢
  refine ⟨(s0 * n0).toNat, ?_⟩
  have hqLt := UInt64.toNat_lt (s0 * n0)
  have haiLt := UInt64.toNat_lt ai
  have hmLt := U256.toNat_lt m
  have hs5c2 : (s5 + c2).toNat = s5.toNat + c2.toNat := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  have hmulBound1 : ai.toNat * b.toNat ≤ (2 ^ 64 - 1) * (m.toNat - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmulBound2 : (s0 * n0).toNat * m.toNat ≤ (2 ^ 64 - 1) * m.toNat :=
    Nat.mul_le_mul_right _ (by omega)
  have hsumBound :
      (t0.toNat + t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128 + t3.toNat * 2 ^ 192 +
        t4.toNat * 2 ^ 256) + ai.toNat * b.toNat + (s0 * n0).toNat * m.toNat <
        2 * m.toNat * 2 ^ 64 := by
    have hmPos : 1 ≤ m.toNat := by omega
    have h1 : (2 ^ 64 - 1) * (m.toNat - 1) + (2 ^ 64 - 1) * m.toNat ≤
        (2 ^ 64 - 1) * (2 * m.toNat - 1) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    have h2 : (2 * m.toNat - 1) + (2 ^ 64 - 1) * (2 * m.toNat - 1) =
        2 ^ 64 * (2 * m.toNat - 1) := by
      have : 1 + (2 ^ 64 - 1) = 2 ^ 64 := by decide
      calc (2 * m.toNat - 1) + (2 ^ 64 - 1) * (2 * m.toNat - 1)
          = 1 * (2 * m.toNat - 1) + (2 ^ 64 - 1) * (2 * m.toNat - 1) := by rw [Nat.one_mul]
        _ = (1 + (2 ^ 64 - 1)) * (2 * m.toNat - 1) := by rw [Nat.add_mul]
        _ = 2 ^ 64 * (2 * m.toNat - 1) := by rw [this]
    have h3 : 2 ^ 64 * (2 * m.toNat - 1) < 2 * m.toNat * 2 ^ 64 := by
      rw [Nat.mul_comm (2 * m.toNat) (2 ^ 64)]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos 64)
    have hT : t0.toNat + t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128 + t3.toNat * 2 ^ 192 +
        t4.toNat * 2 ^ 256 ≤ 2 * m.toNat - 1 := Nat.le_sub_one_of_lt ht
    have hsum1 : (t0.toNat + t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128 + t3.toNat * 2 ^ 192 +
        t4.toNat * 2 ^ 256) + (ai.toNat * b.toNat + (s0 * n0).toNat * m.toNat) ≤
        (2 * m.toNat - 1) + (2 ^ 64 - 1) * (2 * m.toNat - 1) :=
      Nat.add_le_add hT (Nat.le_trans (Nat.add_le_add hmulBound1 hmulBound2) h1)
    rw [Nat.add_assoc]
    exact Nat.lt_of_le_of_lt (by rw [h2] at hsum1; exact hsum1) h3
  rw [hs5c2]
  have hadc256 : s4.toNat * 2 ^ 256 + s5.toNat * 2 ^ 256 * 2 ^ 64 =
      t4.toNat * 2 ^ 256 + c.toNat * 2 ^ 256 := by
    have h := congrArg (· * 2 ^ 256) hadc.1
    simp only [Nat.add_mul] at h
    rw [Nat.mul_right_comm s5.toNat (2 ^ 64) (2 ^ 256)] at h
    exact h
  have hcomb0 :
      s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128 + s3.toNat * 2 ^ 192 +
        s4.toNat * 2 ^ 256 + s5.toNat * 2 ^ 256 * 2 ^ 64 =
      (t0.toNat + t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128 + t3.toNat * 2 ^ 192 +
        t4.toNat * 2 ^ 256) + ai.toNat * b.toNat := by
    have h := telescope_right hrow
      (by rw [hadc256]; ac_rfl : s4.toNat * 2 ^ 256 + s5.toNat * 2 ^ 256 * 2 ^ 64 =
        c.toNat * 2 ^ 256 + t4.toNat * 2 ^ 256)
    rw [Nat.add_assoc (s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128 + s3.toNat * 2 ^ 192), h]; ac_rfl
  have hdist : (u0.toNat + u1.toNat * 2 ^ 64 + u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192 +
      (s5.toNat + c2.toNat) * 2 ^ 256) * 2 ^ 64 =
      (u0.toNat + u1.toNat * 2 ^ 64 + u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192 +
        c2.toNat * 2 ^ 256) * 2 ^ 64 + s5.toNat * 2 ^ 256 * 2 ^ 64 := by
    rw [Nat.add_mul s5.toNat c2.toNat (2 ^ 256)]
    have hcomm : (u0.toNat + u1.toNat * 2 ^ 64 + u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192 +
        (s5.toNat * 2 ^ 256 + c2.toNat * 2 ^ 256)) =
        (u0.toNat + u1.toNat * 2 ^ 64 + u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192 +
        c2.toNat * 2 ^ 256) + s5.toNat * 2 ^ 256 := by ac_rfl
    rw [hcomm, Nat.add_mul]
  have heq :
      (u0.toNat + u1.toNat * 2 ^ 64 + u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192 +
        (s5.toNat + c2.toNat) * 2 ^ 256) * 2 ^ 64 =
      (t0.toNat + t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128 + t3.toNat * 2 ^ 192 +
        t4.toNat * 2 ^ 256) + ai.toNat * b.toNat + (s0 * n0).toNat * m.toNat := by
    rw [hdist, hred.1]
    have hrearr :
        (s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128 + s3.toNat * 2 ^ 192 +
          s4.toNat * 2 ^ 256) + (s0 * n0).toNat * m.toNat + s5.toNat * 2 ^ 256 * 2 ^ 64 =
        (s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128 + s3.toNat * 2 ^ 192 +
          s4.toNat * 2 ^ 256 + s5.toNat * 2 ^ 256 * 2 ^ 64) + (s0 * n0).toNat * m.toNat := by
      ac_rfl
    rw [hrearr, hcomb0]
  have hlt2m : u0.toNat + u1.toNat * 2 ^ 64 + u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192 +
      (s5.toNat + c2.toNat) * 2 ^ 256 < 2 * m.toNat :=
    Nat.lt_of_mul_lt_mul_right (by rw [heq]; exact hsumBound)
  have hu4Le : s5.toNat + c2.toNat ≤ 1 := by
    have hlt2 : (s5.toNat + c2.toNat) * 2 ^ 256 < 2 * 2 ^ 256 :=
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_trans hlt2m (Nat.mul_lt_mul_of_pos_left hmLt (by decide)))
    have hlt2' : s5.toNat + c2.toNat < 2 := Nat.lt_of_mul_lt_mul_right hlt2
    omega
  exact ⟨heq, hlt2m, hu4Le⟩

theorem montMul256_spec (a b m : U256) (n0 : UInt64)
    (hb : b.toNat < m.toNat)
    (hn0 : (m.l0.toNat * n0.toNat + 1) % 2 ^ 64 = 0) :
    (montMul256 a b m n0).toNat * 2 ^ 256 % m.toNat = a.toNat * b.toNat % m.toNat ∧
    (montMul256 a b m n0).toNat < m.toNat := by
  unfold montMul256
  have ht0 : (0 : UInt64).toNat + (0 : UInt64).toNat * 2 ^ 64 + (0 : UInt64).toNat * 2 ^ 128 +
      (0 : UInt64).toNat * 2 ^ 192 + (0 : UInt64).toNat * 2 ^ 256 < 2 * m.toNat := by
    simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero]; omega
  have hs0 := montCiosStep256_spec 0 0 0 0 0 a.l0 b m n0 ht0 hb hn0
  rcases hq0 : montCiosStep256 0 0 0 0 0 a.l0 b m n0 with ⟨a0, a1, a2, a3, a4⟩
  rw [hq0] at hs0; dsimp only at hs0 ⊢
  rcases hs0 with ⟨q0, heq0, hlt0, _⟩
  have hs1 := montCiosStep256_spec a0 a1 a2 a3 a4 a.l1 b m n0 hlt0 hb hn0
  rcases hq1 : montCiosStep256 a0 a1 a2 a3 a4 a.l1 b m n0 with ⟨b0, b1, b2, b3, b4⟩
  rw [hq1] at hs1; dsimp only at hs1 ⊢
  rcases hs1 with ⟨q1, heq1, hlt1, _⟩
  have hs2 := montCiosStep256_spec b0 b1 b2 b3 b4 a.l2 b m n0 hlt1 hb hn0
  rcases hq2 : montCiosStep256 b0 b1 b2 b3 b4 a.l2 b m n0 with ⟨c0, c1, c2, c3, c4⟩
  rw [hq2] at hs2; dsimp only at hs2 ⊢
  rcases hs2 with ⟨q2, heq2, hlt2, _⟩
  have hs3 := montCiosStep256_spec c0 c1 c2 c3 c4 a.l3 b m n0 hlt2 hb hn0
  rcases hq3 : montCiosStep256 c0 c1 c2 c3 c4 a.l3 b m n0 with ⟨d0, d1, d2, d3, d4⟩
  rw [hq3] at hs3; dsimp only at hs3 ⊢
  rcases hs3 with ⟨q3, heq3, hlt3, hd4⟩
  simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at heq0
  have hchain := combine4_steps (T0 := 0)
    (P0 := a.l0.toNat * b.toNat + q0 * m.toNat)
    (P1 := a.l1.toNat * b.toNat + q1 * m.toNat)
    (P2 := a.l2.toNat * b.toNat + q2 * m.toNat)
    (P3 := a.l3.toNat * b.toNat + q3 * m.toNat)
    (by rw [Nat.zero_add]; exact heq0)
    (by rw [heq1]; ac_rfl)
    (by rw [heq2]; ac_rfl)
    (by rw [heq3]; ac_rfl)
  have hcomb :
      (U256.toNat ⟨d0, d1, d2, d3⟩ + d4.toNat * 2 ^ 256) * 2 ^ 256 =
        a.toNat * b.toNat +
        (q0 + q1 * 2 ^ 64 + q2 * 2 ^ 128 + q3 * 2 ^ 192) * m.toNat := by
    have hab : a.toNat * b.toNat =
        a.l0.toNat * b.toNat + a.l1.toNat * b.toNat * 2 ^ 64 +
        a.l2.toNat * b.toNat * 2 ^ 128 + a.l3.toNat * b.toNat * 2 ^ 192 :=
      expand4_mul a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat b.toNat
    have hqm := expand4_mul q0 q1 q2 q3 m.toNat
    rw [hab, hqm]
    have hd : U256.toNat ⟨d0, d1, d2, d3⟩ =
        d0.toNat + d1.toNat * 2 ^ 64 + d2.toNat * 2 ^ 128 + d3.toNat * 2 ^ 192 := rfl
    rw [hd]
    rw [Nat.zero_add,
        Nat.add_mul (a.l1.toNat * b.toNat) (q1 * m.toNat),
        Nat.add_mul (a.l2.toNat * b.toNat) (q2 * m.toNat),
        Nat.add_mul (a.l3.toNat * b.toNat) (q3 * m.toNat)] at hchain
    rw [hchain]; ac_rfl
  have ⟨hcsEq, hcsLt⟩ := ctCondSub256_spec ⟨d0, d1, d2, d3⟩ d4 m hd4 hlt3
  refine ⟨?_, hcsLt⟩
  rw [hcsEq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hcomb, Nat.add_mul_mod_self_right]

theorem montReduce256_spec (x : U512) (m : U256) (n0 : UInt64)
    (hx : x.toNat < m.toNat * 2 ^ 256)
    (hn0 : (m.l0.toNat * n0.toNat + 1) % 2 ^ 64 = 0) :
    (montReduce256 x m n0).toNat * 2 ^ 256 % m.toNat = x.toNat % m.toNat ∧
    (montReduce256 x m n0).toNat < m.toNat := by
  unfold montReduce256
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  -- Step 0
  have hr0 := montRedStep256_spec x.l0 x.l1 x.l2 x.l3 x.l4 m n0 hn0
  rcases hqr0 : montRedStep256 x.l0 x.l1 x.l2 x.l3 x.l4 m n0 with ⟨a0, a1, a2, a3, c0⟩
  rw [hqr0] at hr0; dsimp only at hr0 ⊢
  have hk0 := adcU64_spec x.l5 c0 0
  rcases hqk0 : adcU64 x.l5 c0 0 with ⟨a4, k0⟩
  rw [hqk0] at hk0; rw [hz, Nat.add_zero] at hk0; dsimp only at hk0 ⊢
  have hk1 := adcU64_spec x.l6 k0 0
  rcases hqk1 : adcU64 x.l6 k0 0 with ⟨a5, k1⟩
  rw [hqk1] at hk1; rw [hz, Nat.add_zero] at hk1; dsimp only at hk1 ⊢
  have hk2 := adcU64_spec x.l7 k1 0
  rcases hqk2 : adcU64 x.l7 k1 0 with ⟨a6, a7⟩
  rw [hqk2] at hk2; rw [hz, Nat.add_zero] at hk2; dsimp only at hk2 ⊢
  -- Step 1
  have hr1 := montRedStep256_spec a0 a1 a2 a3 a4 m n0 hn0
  rcases hqr1 : montRedStep256 a0 a1 a2 a3 a4 m n0 with ⟨b0, b1, b2, b3, c1⟩
  rw [hqr1] at hr1; dsimp only at hr1 ⊢
  have hj0 := adcU64_spec a5 c1 0
  rcases hqj0 : adcU64 a5 c1 0 with ⟨b4, j0⟩
  rw [hqj0] at hj0; rw [hz, Nat.add_zero] at hj0; dsimp only at hj0 ⊢
  have hj1 := adcU64_spec a6 j0 0
  rcases hqj1 : adcU64 a6 j0 0 with ⟨b5, j1⟩
  rw [hqj1] at hj1; rw [hz, Nat.add_zero] at hj1; dsimp only at hj1 ⊢
  -- Step 2
  have hr2 := montRedStep256_spec b0 b1 b2 b3 b4 m n0 hn0
  rcases hqr2 : montRedStep256 b0 b1 b2 b3 b4 m n0 with ⟨d0, d1, d2, d3, c2⟩
  rw [hqr2] at hr2; dsimp only at hr2 ⊢
  have hh0 := adcU64_spec b5 c2 0
  rcases hqh0 : adcU64 b5 c2 0 with ⟨d4, h0⟩
  rw [hqh0] at hh0; rw [hz, Nat.add_zero] at hh0; dsimp only at hh0 ⊢
  -- Step 3
  have hr3 := montRedStep256_spec d0 d1 d2 d3 d4 m n0 hn0
  rcases hqr3 : montRedStep256 d0 d1 d2 d3 d4 m n0 with ⟨e0, e1, e2, e3, c3⟩
  rw [hqr3] at hr3; dsimp only at hr3 ⊢
  have hb6 : (a7 + j1).toNat = a7.toNat + j1.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hd5 : (a7 + j1 + h0).toNat = a7.toNat + j1.toNat + h0.toNat := by
    rw [UInt64.toNat_add, hb6]; exact Nat.mod_eq_of_lt (by omega)
  have he4 : (a7 + j1 + h0 + c3).toNat = a7.toNat + j1.toNat + h0.toNat + c3.toNat := by
    rw [UInt64.toNat_add, hd5]; exact Nat.mod_eq_of_lt (by omega)
  let T1 := a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * 2 ^ 128 + a3.toNat * 2 ^ 192 +
    a4.toNat * 2 ^ 256 + a5.toNat * 2 ^ 320 + a6.toNat * 2 ^ 384 + a7.toNat * 2 ^ 448
  let T2 := b0.toNat + b1.toNat * 2 ^ 64 + b2.toNat * 2 ^ 128 + b3.toNat * 2 ^ 192 +
    b4.toNat * 2 ^ 256 + b5.toNat * 2 ^ 320 + (a7 + j1).toNat * 2 ^ 384
  let T3 := d0.toNat + d1.toNat * 2 ^ 64 + d2.toNat * 2 ^ 128 + d3.toNat * 2 ^ 192 +
    d4.toNat * 2 ^ 256 + (a7 + j1 + h0).toNat * 2 ^ 320
  let T4 := U256.toNat ⟨e0, e1, e2, e3⟩ + (a7 + j1 + h0 + c3).toNat * 2 ^ 256
  have hstep0 : T1 * 2 ^ 64 = x.toNat + (x.l0 * n0).toNat * m.toNat := by
    have hk0' : a4.toNat * 2 ^ 320 + k0.toNat * 2 ^ 384 = c0.toNat * 2 ^ 320 + x.l5.toNat * 2 ^ 320 := by
      have h := congrArg (· * 2 ^ 320) hk0.1
      rw [Nat.add_mul, Nat.add_mul, mul_shift_eq 64 320 384 rfl] at h
      exact h.trans (Nat.add_comm _ _)
    have hk1' : a5.toNat * 2 ^ 384 + k1.toNat * 2 ^ 448 = k0.toNat * 2 ^ 384 + x.l6.toNat * 2 ^ 384 := by
      have h := congrArg (· * 2 ^ 384) hk1.1
      rw [Nat.add_mul, Nat.add_mul, mul_shift_eq 64 384 448 rfl] at h
      exact h.trans (Nat.add_comm _ _)
    have hk2' : a6.toNat * 2 ^ 448 + a7.toNat * 2 ^ 512 = k1.toNat * 2 ^ 448 + x.l7.toNat * 2 ^ 448 := by
      have h := congrArg (· * 2 ^ 448) hk2.1
      rw [Nat.add_mul, Nat.add_mul, mul_shift_eq 64 448 512 rfl] at h
      exact h.trans (Nat.add_comm _ _)
    have hhr0 : (a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * 2 ^ 128 + a3.toNat * 2 ^ 192) * 2 ^ 64 +
        c0.toNat * 2 ^ 320 =
        x.l0.toNat + x.l1.toNat * 2 ^ 64 + x.l2.toNat * 2 ^ 128 + x.l3.toNat * 2 ^ 192 +
        x.l4.toNat * 2 ^ 256 + (x.l0 * n0).toNat * m.toNat := by
      have h := hr0.1; rw [Nat.add_mul, mul_shift_eq 256 64 320 rfl] at h; exact h
    have c1 := telescope2 hhr0 hk0'
    have c2 := telescope2 c1 hk1'
    have c3 := telescope2 c2 hk2'
    have hT1 : T1 * 2 ^ 64 =
        (a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * 2 ^ 128 + a3.toNat * 2 ^ 192) * 2 ^ 64 +
        a4.toNat * 2 ^ 320 + a5.toNat * 2 ^ 384 + a6.toNat * 2 ^ 448 + a7.toNat * 2 ^ 512 := by
      dsimp only [T1]
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
          mul_shift_eq 256 64 320 rfl, mul_shift_eq 320 64 384 rfl,
          mul_shift_eq 384 64 448 rfl, mul_shift_eq 448 64 512 rfl]
    unfold U512.toNat
    rw [hT1, c3]; ac_rfl
  have hstep1 : T2 * 2 ^ 64 = T1 + (a0 * n0).toNat * m.toNat := by
    have hj0' : b4.toNat * 2 ^ 320 + j0.toNat * 2 ^ 384 = c1.toNat * 2 ^ 320 + a5.toNat * 2 ^ 320 := by
      have h := congrArg (· * 2 ^ 320) hj0.1
      rw [Nat.add_mul, Nat.add_mul, mul_shift_eq 64 320 384 rfl] at h
      exact h.trans (Nat.add_comm _ _)
    have hj1' : b5.toNat * 2 ^ 384 + j1.toNat * 2 ^ 448 = j0.toNat * 2 ^ 384 + a6.toNat * 2 ^ 384 := by
      have h := congrArg (· * 2 ^ 384) hj1.1
      rw [Nat.add_mul, Nat.add_mul, mul_shift_eq 64 384 448 rfl] at h
      exact h.trans (Nat.add_comm _ _)
    have hhr1 : (b0.toNat + b1.toNat * 2 ^ 64 + b2.toNat * 2 ^ 128 + b3.toNat * 2 ^ 192) * 2 ^ 64 +
        c1.toNat * 2 ^ 320 =
        a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * 2 ^ 128 + a3.toNat * 2 ^ 192 +
        a4.toNat * 2 ^ 256 + (a0 * n0).toNat * m.toNat := by
      have h := hr1.1; rw [Nat.add_mul, mul_shift_eq 256 64 320 rfl] at h; exact h
    have c1' := telescope2 hhr1 hj0'
    have c2' := telescope2 c1' hj1'
    have hT2 : T2 * 2 ^ 64 =
        ((b0.toNat + b1.toNat * 2 ^ 64 + b2.toNat * 2 ^ 128 + b3.toNat * 2 ^ 192) * 2 ^ 64 +
          b4.toNat * 2 ^ 320 + b5.toNat * 2 ^ 384 + j1.toNat * 2 ^ 448) + a7.toNat * 2 ^ 448 := by
      dsimp only [T2]; rw [hb6]
      exact shift_t2 (pow2_mul_pow2 256 64 320 rfl) (pow2_mul_pow2 320 64 384 rfl)
        (pow2_mul_pow2 384 64 448 rfl)
    dsimp only [T1]
    rw [hT2, c2']; ac_rfl
  have hstep2 : T3 * 2 ^ 64 = T2 + (b0 * n0).toNat * m.toNat := by
    have hh0' : d4.toNat * 2 ^ 320 + h0.toNat * 2 ^ 384 = c2.toNat * 2 ^ 320 + b5.toNat * 2 ^ 320 := by
      have h := congrArg (· * 2 ^ 320) hh0.1
      rw [Nat.add_mul, Nat.add_mul, mul_shift_eq 64 320 384 rfl] at h
      exact h.trans (Nat.add_comm _ _)
    have hhr2 : (d0.toNat + d1.toNat * 2 ^ 64 + d2.toNat * 2 ^ 128 + d3.toNat * 2 ^ 192) * 2 ^ 64 +
        c2.toNat * 2 ^ 320 =
        b0.toNat + b1.toNat * 2 ^ 64 + b2.toNat * 2 ^ 128 + b3.toNat * 2 ^ 192 +
        b4.toNat * 2 ^ 256 + (b0 * n0).toNat * m.toNat := by
      have h := hr2.1; rw [Nat.add_mul, mul_shift_eq 256 64 320 rfl] at h; exact h
    have c1' := telescope2 hhr2 hh0'
    have hT3 : T3 * 2 ^ 64 =
        ((d0.toNat + d1.toNat * 2 ^ 64 + d2.toNat * 2 ^ 128 + d3.toNat * 2 ^ 192) * 2 ^ 64 +
          d4.toNat * 2 ^ 320 + h0.toNat * 2 ^ 384) + (a7 + j1).toNat * 2 ^ 384 := by
      dsimp only [T3]; rw [hd5, ← hb6]
      exact shift_t3 (pow2_mul_pow2 256 64 320 rfl) (pow2_mul_pow2 320 64 384 rfl)
    dsimp only [T2]
    rw [hT3, c1']; ac_rfl
  have hstep3 : T4 * 2 ^ 64 = T3 + (d0 * n0).toNat * m.toNat := by
    have hT4 : T4 * 2 ^ 64 =
        ((e0.toNat + e1.toNat * 2 ^ 64 + e2.toNat * 2 ^ 128 + e3.toNat * 2 ^ 192) * 2 ^ 64 +
          c3.toNat * 2 ^ 320) + (a7 + j1 + h0).toNat * 2 ^ 320 := by
      dsimp only [T4]; unfold U256.toNat; rw [he4, ← hd5]
      rw [Nat.add_mul (a7 + j1 + h0).toNat c3.toNat (2 ^ 256)]
      have hcomm :
          (e0.toNat + e1.toNat * 2 ^ 64 + e2.toNat * 2 ^ 128 + e3.toNat * 2 ^ 192 +
            ((a7 + j1 + h0).toNat * 2 ^ 256 + c3.toNat * 2 ^ 256)) =
          (e0.toNat + e1.toNat * 2 ^ 64 + e2.toNat * 2 ^ 128 + e3.toNat * 2 ^ 192) +
            c3.toNat * 2 ^ 256 + (a7 + j1 + h0).toNat * 2 ^ 256 := by ac_rfl
      rw [hcomm, Nat.add_mul, Nat.add_mul, mul_shift_eq 256 64 320 rfl,
          mul_shift_eq 256 64 320 rfl]
    have hhr3 : (e0.toNat + e1.toNat * 2 ^ 64 + e2.toNat * 2 ^ 128 + e3.toNat * 2 ^ 192) * 2 ^ 64 +
        c3.toNat * 2 ^ 320 =
        d0.toNat + d1.toNat * 2 ^ 64 + d2.toNat * 2 ^ 128 + d3.toNat * 2 ^ 192 +
        d4.toNat * 2 ^ 256 + (d0 * n0).toNat * m.toNat := by
      have h := hr3.1; rw [Nat.add_mul, mul_shift_eq 256 64 320 rfl] at h; exact h
    dsimp only [T3]
    rw [hT4, hhr3]; ac_rfl
  have hchain := combine4_steps hstep0 hstep1 hstep2 hstep3
  let Q := (x.l0 * n0).toNat + (a0 * n0).toNat * 2 ^ 64 +
    (b0 * n0).toNat * 2 ^ 128 + (d0 * n0).toNat * 2 ^ 192
  have hQlt : Q < 2 ^ 256 := by
    have h1 := limb_lt_step 64 128 rfl (UInt64.toNat_lt (x.l0 * n0)) (UInt64.toNat_lt (a0 * n0))
    have h2 := limb_lt_step 128 192 rfl h1 (UInt64.toNat_lt (b0 * n0))
    exact limb_lt_step 192 256 rfl h2 (UInt64.toNat_lt (d0 * n0))
  have hcomb : T4 * 2 ^ 256 = x.toNat + Q * m.toNat := by
    have hQm := expand4_mul (x.l0 * n0).toNat (a0 * n0).toNat (b0 * n0).toNat (d0 * n0).toNat m.toNat
    rw [hchain]
    change _ = x.toNat + _
    rw [hQm]; ac_rfl
  have hmPos : 0 < m.toNat := by
    cases hm0 : m.toNat with
    | zero => rw [hm0, Nat.zero_mul] at hx; omega
    | succ k => omega
  have hQmLt : Q * m.toNat < 2 ^ 256 * m.toNat :=
    Nat.mul_lt_mul_of_pos_right hQlt hmPos
  have hbound : T4 < 2 * m.toNat := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ 256)
    rw [hcomb]
    rw [Nat.mul_comm (2 ^ 256) m.toNat] at hQmLt
    have h2m : 2 * m.toNat * 2 ^ 256 = m.toNat * 2 ^ 256 + m.toNat * 2 ^ 256 := by
      rw [Nat.two_mul, Nat.add_mul]
    rw [h2m]
    exact Nat.add_lt_add hx hQmLt
  have he4Le : (a7 + j1 + h0 + c3).toNat ≤ 1 := by
    have hm := U256.toNat_lt m
    have hlt2 : (a7 + j1 + h0 + c3).toNat * 2 ^ 256 < 2 * 2 ^ 256 :=
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
        (Nat.lt_trans hbound (Nat.mul_lt_mul_of_pos_left hm (by decide)))
    have hlt2' : (a7 + j1 + h0 + c3).toNat < 2 := Nat.lt_of_mul_lt_mul_right hlt2
    omega
  have ⟨hcsEq, hcsLt⟩ := ctCondSub256_spec ⟨e0, e1, e2, e3⟩ (a7 + j1 + h0 + c3) m he4Le hbound
  refine ⟨?_, hcsLt⟩
  rw [hcsEq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  change T4 * 2 ^ 256 % m.toNat = x.toNat % m.toNat
  rw [hcomb, Nat.add_mul_mod_self_right]

private theorem cancel_two_mod {x y m : Nat} (hodd : m % 2 = 1)
    (h : (x * 2) % m = (y * 2) % m) : x % m = y % m := by
  let rx := x % m
  let ry := y % m
  have hrx : rx < m := Nat.mod_lt x (by omega)
  have hry : ry < m := Nat.mod_lt y (by omega)
  have h2 : (rx * 2) % m = (ry * 2) % m := by
    calc (rx * 2) % m
        = ((x % m) % m * (2 % m)) % m := Nat.mul_mod _ _ _
      _ = (x % m * (2 % m)) % m := by rw [Nat.mod_mod]
      _ = (x * 2) % m := (Nat.mul_mod x 2 m).symm
      _ = (y * 2) % m := h
      _ = (y % m * (2 % m)) % m := Nat.mul_mod y 2 m
      _ = ((y % m) % m * (2 % m)) % m := by rw [Nat.mod_mod]
      _ = (ry * 2) % m := (Nat.mul_mod _ _ _).symm
  by_cases h1 : rx * 2 < m <;> by_cases h2' : ry * 2 < m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2'] at h2; omega
  · have hm2 : (ry * 2) % m = ry * 2 - m := by
      have : ry * 2 = (ry * 2 - m) + m := by omega
      calc (ry * 2) % m = ((ry * 2 - m) + m) % m := congrArg (· % m) this
        _ = (ry * 2 - m) % m := Nat.add_mod_right _ _
        _ = ry * 2 - m := Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_of_lt h1, hm2] at h2; omega
  · have hm1 : (rx * 2) % m = rx * 2 - m := by
      have : rx * 2 = (rx * 2 - m) + m := by omega
      calc (rx * 2) % m = ((rx * 2 - m) + m) % m := congrArg (· % m) this
        _ = (rx * 2 - m) % m := Nat.add_mod_right _ _
        _ = rx * 2 - m := Nat.mod_eq_of_lt (by omega)
    rw [hm1, Nat.mod_eq_of_lt h2'] at h2; omega
  · have hm1 : (rx * 2) % m = rx * 2 - m := by
      have : rx * 2 = (rx * 2 - m) + m := by omega
      calc (rx * 2) % m = ((rx * 2 - m) + m) % m := congrArg (· % m) this
        _ = (rx * 2 - m) % m := Nat.add_mod_right _ _
        _ = rx * 2 - m := Nat.mod_eq_of_lt (by omega)
    have hm2 : (ry * 2) % m = ry * 2 - m := by
      have : ry * 2 = (ry * 2 - m) + m := by omega
      calc (ry * 2) % m = ((ry * 2 - m) + m) % m := congrArg (· % m) this
        _ = (ry * 2 - m) % m := Nat.add_mod_right _ _
        _ = ry * 2 - m := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2] at h2; omega

private theorem cancel_pow2_mod {x y m : Nat} (k : Nat) (hodd : m % 2 = 1)
    (h : (x * 2 ^ k) % m = (y * 2 ^ k) % m) : x % m = y % m := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    apply cancel_two_mod hodd
    simpa [Nat.pow_succ, Nat.mul_assoc] using h

theorem montRoundTrip_spec (a b r2 m : U256) (n0 : UInt64)
    (hmOdd : m.toNat % 2 = 1) (hmGt1 : 1 < m.toNat)
    (hr2 : r2.toNat = 2 ^ 512 % m.toNat)
    (hn0 : (m.l0.toNat * n0.toNat + 1) % 2 ^ 64 = 0) :
    (fromMont256 (montMul256 (toMont256 a r2 m n0) (toMont256 b r2 m n0) m n0) m n0).toNat =
      (a.toNat * b.toNat) % m.toNat := by
  have hr2Lt : r2.toNat < m.toNat :=
    mod_lt_of_eq hr2 (Nat.lt_trans Nat.zero_lt_one hmGt1)
  have h1Lt : U256.one.toNat < m.toNat := by
    have : U256.one.toNat = 1 := rfl
    rw [this]; exact hmGt1
  have ⟨hA_mod, hA_lt⟩ := montMul256_spec a r2 m n0 hr2Lt hn0
  have ⟨hB_mod, hB_lt⟩ := montMul256_spec b r2 m n0 hr2Lt hn0
  let tA := toMont256 a r2 m n0
  let tB := toMont256 b r2 m n0
  have hpow512 : (2 ^ 256 : Nat) * 2 ^ 256 = 2 ^ 512 := pow2_mul_pow2 256 256 512 rfl
  have hA_eq : tA.toNat % m.toNat = (a.toNat * 2 ^ 256) % m.toNat :=
    cancel_pow2_mod 256 hmOdd (hA_mod.trans (mul_mod_pow2_split hr2 hpow512))
  have hB_eq : tB.toNat % m.toNat = (b.toNat * 2 ^ 256) % m.toNat :=
    cancel_pow2_mod 256 hmOdd (hB_mod.trans (mul_mod_pow2_split hr2 hpow512))
  have ⟨hP_mod, _⟩ := montMul256_spec tA tB m n0 hB_lt hn0
  let p := montMul256 tA tB m n0
  have hP_eq : p.toNat % m.toNat = (a.toNat * b.toNat * 2 ^ 256) % m.toNat := by
    apply cancel_pow2_mod 256 hmOdd
    calc p.toNat * 2 ^ 256 % m.toNat
        = tA.toNat * tB.toNat % m.toNat := hP_mod
      _ = (tA.toNat % m.toNat) * (tB.toNat % m.toNat) % m.toNat := Nat.mul_mod _ _ _
      _ = (a.toNat * 2 ^ 256 % m.toNat) * (b.toNat * 2 ^ 256 % m.toNat) % m.toNat := by
          rw [hA_eq, hB_eq]
      _ = (a.toNat * 2 ^ 256) * (b.toNat * 2 ^ 256) % m.toNat := (Nat.mul_mod _ _ _).symm
      _ = a.toNat * b.toNat * 2 ^ 256 * 2 ^ 256 % m.toNat := by
          apply congrArg (· % m.toNat); ac_rfl
  have ⟨hF_mod, hF_lt⟩ := montMul256_spec p U256.one m n0 h1Lt hn0
  have hres_mod : (fromMont256 p m n0).toNat % m.toNat = (a.toNat * b.toNat) % m.toNat := by
    apply cancel_pow2_mod 256 hmOdd
    have h1 : U256.one.toNat = 1 := rfl
    calc (fromMont256 p m n0).toNat * 2 ^ 256 % m.toNat
        = p.toNat * 1 % m.toNat := by
            unfold fromMont256; rw [hF_mod, h1]
      _ = p.toNat % m.toNat := by rw [Nat.mul_one]
      _ = a.toNat * b.toNat * 2 ^ 256 % m.toNat := hP_eq
  unfold fromMont256 at hres_mod ⊢
  rw [Nat.mod_eq_of_lt hF_lt] at hres_mod
  exact hres_mod

/-! ## Constant-time 256-bit Barrett reduction proofs -/

namespace Limbs5

theorem toNat_lt (x : Limbs5) : x.toNat < 2 ^ 320 := by
  unfold toNat
  have h1 := limb_lt_step 64 128 rfl (UInt64.toNat_lt x.l0) (UInt64.toNat_lt x.l1)
  have h2 := limb_lt_step 128 192 rfl h1 (UInt64.toNat_lt x.l2)
  have h3 := limb_lt_step 192 256 rfl h2 (UInt64.toNat_lt x.l3)
  exact limb_lt_step 256 320 rfl h3 (UInt64.toNat_lt x.l4)

theorem ctSelect_true (a b : Limbs5) : ctSelect (ctMask true) a b = a := by
  cases a; cases b; unfold ctSelect; simp only [ctSelectU64_true]

theorem ctSelect_false (a b : Limbs5) : ctSelect (ctMask false) a b = b := by
  cases a; cases b; unfold ctSelect; simp only [ctSelectU64_false]

theorem toNat_subWithBorrow (a b : Limbs5) (bin : UInt64) :
    (subWithBorrow a b bin).1.toNat + b.toNat + (bin &&& 1).toNat =
      a.toNat + (subWithBorrow a b bin).2.toNat * 2 ^ 320 ∧
    (subWithBorrow a b bin).2.toNat ≤ 1 := by
  unfold subWithBorrow toNat
  let p0 := sbbU64 a.l0 b.l0 bin
  have ⟨h0, hb0⟩ := sbbU64_spec a.l0 b.l0 bin
  let p1 := sbbU64 a.l1 b.l1 p0.2
  have ⟨h1, hb1⟩ := sbbU64_spec a.l1 b.l1 p0.2
  let p2 := sbbU64 a.l2 b.l2 p1.2
  have ⟨h2, hb2⟩ := sbbU64_spec a.l2 b.l2 p1.2
  let p3 := sbbU64 a.l3 b.l3 p2.2
  have ⟨h3, hb3⟩ := sbbU64_spec a.l3 b.l3 p2.2
  have ⟨h4, hb4⟩ := sbbU64_spec a.l4 b.l4 p3.2
  rw [u64_and_one_of_le_one hb0] at h1
  rw [u64_and_one_of_le_one hb1] at h2
  rw [u64_and_one_of_le_one hb2] at h3
  rw [u64_and_one_of_le_one hb3] at h4
  have s1 := sub_chain_step 64 128 rfl h0 h1
  have s2 := sub_chain_step 128 192 rfl s1 h2
  have s3 := sub_chain_step 192 256 rfl s2 h3
  have s4 := sub_chain_step 256 320 rfl s3 h4
  exact ⟨s4, hb4⟩

theorem toNat_ctSubIfGeU256 (r : Limbs5) (m : U256) :
    (ctSubIfGeU256 r m).toNat = if m.toNat ≤ r.toNat then r.toNat - m.toNat else r.toNat := by
  unfold ctSubIfGeU256; dsimp only
  have ⟨hsub, hbr⟩ := toNat_subWithBorrow r ⟨m.l0, m.l1, m.l2, m.l3, 0⟩ 0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hsub
  have hm5 : (Limbs5.mk m.l0 m.l1 m.l2 m.l3 0).toNat = m.toNat := by
    unfold toNat U256.toNat; dsimp only
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [h0, Nat.zero_mul, Nat.add_zero]
  rw [hm5] at hsub
  have hbr_eq := borrow_eq_lt (toNat_lt _) (toNat_lt r) hbr hsub
  rw [negBitMask_eq _ hbr]
  by_cases hle : m.toNat ≤ r.toNat
  · rw [ite_eq_right (Nat.not_lt.mpr hle)] at hbr_eq
    have hsub' := add_eq_of_zero_hi hsub hbr_eq
    rw [ite_eq_left hle, hbr_eq]
    have hne : decide ((0 : Nat) = 1) = false := rfl
    rw [hne, ctSelect_false]
    exact Nat.eq_sub_of_add_eq hsub'
  · rw [ite_eq_left (Nat.lt_of_not_ge hle)] at hbr_eq
    rw [ite_eq_right hle, hbr_eq]
    have hne : decide ((1 : Nat) = 1) = true := rfl
    rw [hne, ctSelect_true]

end Limbs5

private theorem mulRow6_spec (acc0 acc1 acc2 acc3 acc4 acc5 ai : UInt64) (b : U384) :
    let (r0, r1, r2, r3, r4, r5, r6) := mulRow6 acc0 acc1 acc2 acc3 acc4 acc5 ai b
    r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192 +
      r4.toNat * 2 ^ 256 + r5.toNat * 2 ^ 320 + r6.toNat * 2 ^ 384 =
      acc0.toNat + acc1.toNat * 2 ^ 64 + acc2.toNat * 2 ^ 128 + acc3.toNat * 2 ^ 192 +
      acc4.toNat * 2 ^ 256 + acc5.toNat * 2 ^ 320 + ai.toNat * b.toNat := by
  unfold mulRow6 U384.toNat; dsimp only
  let p0 := macU64 acc0 ai b.l0 0
  have m0 := macU64_spec acc0 ai b.l0 0
  let p1 := macU64 acc1 ai b.l1 p0.2
  have m1 := macU64_spec acc1 ai b.l1 p0.2
  let p2 := macU64 acc2 ai b.l2 p1.2
  have m2 := macU64_spec acc2 ai b.l2 p1.2
  let p3 := macU64 acc3 ai b.l3 p2.2
  have m3 := macU64_spec acc3 ai b.l3 p2.2
  let p4 := macU64 acc4 ai b.l4 p3.2
  have m4 := macU64_spec acc4 ai b.l4 p3.2
  have m5 := macU64_spec acc5 ai b.l5 p4.2
  simp only [UInt64.toNat_zero] at m0
  have s1 := add_chain_step 64 128 rfl m0 m1
  have s2 := add_chain_step 128 192 rfl s1 m2
  have s3 := add_chain_step 192 256 rfl s2 m3
  have s4 := add_chain_step 256 320 rfl s3 m4
  have s5 := add_chain_step 320 384 rfl s4 m5
  rw [mul_expand6 ai.toNat b.l0.toNat b.l1.toNat b.l2.toNat b.l3.toNat b.l4.toNat b.l5.toNat]
  rw [Nat.add_zero] at s5
  exact s5

private theorem mul5x6Top5_toNat (a : Limbs5) (b : U384)
    (hbound : a.toNat * b.toNat < 2 ^ 640) :
    (mul5x6Top5 a b).toNat = (a.toNat * b.toNat) / 2 ^ 320 := by
  unfold mul5x6Top5
  have h0 := mulRow6_spec 0 0 0 0 0 0 a.l0 b
  rcases hq0 : mulRow6 0 0 0 0 0 0 a.l0 b with ⟨p0, t1, t2, t3, t4, t5, t6⟩
  rw [hq0] at h0; dsimp only at h0 ⊢
  have h1 := mulRow6_spec t1 t2 t3 t4 t5 t6 a.l1 b
  rcases hq1 : mulRow6 t1 t2 t3 t4 t5 t6 a.l1 b with ⟨p1, u2, u3, u4, u5, u6, u7⟩
  rw [hq1] at h1; dsimp only at h1 ⊢
  have h2 := mulRow6_spec u2 u3 u4 u5 u6 u7 a.l2 b
  rcases hq2 : mulRow6 u2 u3 u4 u5 u6 u7 a.l2 b with ⟨p2, v3, v4, v5, v6, v7, v8⟩
  rw [hq2] at h2; dsimp only at h2 ⊢
  have h3 := mulRow6_spec v3 v4 v5 v6 v7 v8 a.l3 b
  rcases hq3 : mulRow6 v3 v4 v5 v6 v7 v8 a.l3 b with ⟨p3, w4, w5, w6, w7, w8, w9⟩
  rw [hq3] at h3; dsimp only at h3 ⊢
  have h4 := mulRow6_spec w4 w5 w6 w7 w8 w9 a.l4 b
  rcases hq4 : mulRow6 w4 w5 w6 w7 w8 w9 a.l4 b with ⟨p4, p5, p6, p7, p8, p9, p10⟩
  rw [hq4] at h4; dsimp only at h4 ⊢
  have h0' : p0.toNat + t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128 + t3.toNat * 2 ^ 192 +
      t4.toNat * 2 ^ 256 + t5.toNat * 2 ^ 320 + t6.toNat * 2 ^ 384 = a.l0.toNat * b.toNat :=
    h0.trans (zero6_u64_add (a.l0.toNat * b.toNat))
  have h1' := lift_row6 64 128 192 256 320 384 448 rfl rfl rfl rfl rfl rfl h1
  have h2' := lift_row6 128 192 256 320 384 448 512 rfl rfl rfl rfl rfl rfl h2
  have h3' := lift_row6 192 256 320 384 448 512 576 rfl rfl rfl rfl rfl rfl h3
  have h4' := lift_row6 256 320 384 448 512 576 640 rfl rfl rfl rfl rfl rfl h4
  have c1 := telescope2
    (by rw [← h0']; ac_rfl : p0.toNat +
      (t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128 + t3.toNat * 2 ^ 192 + t4.toNat * 2 ^ 256 +
        t5.toNat * 2 ^ 320 + t6.toNat * 2 ^ 384) = a.l0.toNat * b.toNat)
    (by rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]; exact h1' :
      p1.toNat * 2 ^ 64 +
      (u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192 + u4.toNat * 2 ^ 256 + u5.toNat * 2 ^ 320 +
        u6.toNat * 2 ^ 384 + u7.toNat * 2 ^ 448) =
      (t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128 + t3.toNat * 2 ^ 192 + t4.toNat * 2 ^ 256 +
        t5.toNat * 2 ^ 320 + t6.toNat * 2 ^ 384) + a.l1.toNat * b.toNat * 2 ^ 64)
  have c2 := telescope2 c1
    (by rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]; exact h2' :
      p2.toNat * 2 ^ 128 +
      (v3.toNat * 2 ^ 192 + v4.toNat * 2 ^ 256 + v5.toNat * 2 ^ 320 + v6.toNat * 2 ^ 384 +
        v7.toNat * 2 ^ 448 + v8.toNat * 2 ^ 512) =
      (u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192 + u4.toNat * 2 ^ 256 + u5.toNat * 2 ^ 320 +
        u6.toNat * 2 ^ 384 + u7.toNat * 2 ^ 448) + a.l2.toNat * b.toNat * 2 ^ 128)
  have c3 := telescope2 c2
    (by rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]; exact h3' :
      p3.toNat * 2 ^ 192 +
      (w4.toNat * 2 ^ 256 + w5.toNat * 2 ^ 320 + w6.toNat * 2 ^ 384 + w7.toNat * 2 ^ 448 +
        w8.toNat * 2 ^ 512 + w9.toNat * 2 ^ 576) =
      (v3.toNat * 2 ^ 192 + v4.toNat * 2 ^ 256 + v5.toNat * 2 ^ 320 + v6.toNat * 2 ^ 384 +
        v7.toNat * 2 ^ 448 + v8.toNat * 2 ^ 512) + a.l3.toNat * b.toNat * 2 ^ 192)
  have c4 := telescope_right c3 h4'
  have ha : a.toNat * b.toNat =
      a.l0.toNat * b.toNat + a.l1.toNat * b.toNat * 2 ^ 64 +
      a.l2.toNat * b.toNat * 2 ^ 128 + a.l3.toNat * b.toNat * 2 ^ 192 +
      a.l4.toNat * b.toNat * 2 ^ 256 :=
    expand5_mul a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat b.toNat
  have hlowLt : p0.toNat + p1.toNat * 2 ^ 64 + p2.toNat * 2 ^ 128 + p3.toNat * 2 ^ 192 +
      p4.toNat * 2 ^ 256 < 2 ^ 320 :=
    Limbs5.toNat_lt ⟨p0, p1, p2, p3, p4⟩
  have htopShift : (Limbs5.mk p5 p6 p7 p8 p9).toNat * 2 ^ 320 =
      p5.toNat * 2 ^ 320 + p6.toNat * 2 ^ 384 + p7.toNat * 2 ^ 448 +
      p8.toNat * 2 ^ 512 + p9.toNat * 2 ^ 576 := by
    unfold Limbs5.toNat; dsimp only
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        mul_shift_eq 64 320 384 rfl, mul_shift_eq 128 320 448 rfl,
        mul_shift_eq 192 320 512 rfl, mul_shift_eq 256 320 576 rfl]
  have hfull : (p0.toNat + p1.toNat * 2 ^ 64 + p2.toNat * 2 ^ 128 + p3.toNat * 2 ^ 192 +
      p4.toNat * 2 ^ 256) +
      (Limbs5.mk p5 p6 p7 p8 p9).toNat * 2 ^ 320 + p10.toNat * 2 ^ 640 =
      a.toNat * b.toNat := by
    rw [htopShift, ha, ← c4]; ac_rfl
  have hp10 : p10.toNat = 0 := eq_zero_of_add_mul_lt hfull hbound
  have hfull' := eq_of_add_zero_mul hfull hp10
  rw [← hfull', Nat.add_mul_div_right _ _ (Nat.two_pow_pos 320), Nat.div_eq_of_lt hlowLt,
      Nat.zero_add]

private theorem mul5x4Low5_toNat (a : Limbs5) (b : U256) :
    (mul5x4Low5 a b).toNat = (a.toNat * b.toNat) % 2 ^ 320 := by
  unfold mul5x4Low5
  have h0 := U256.mulRow4_spec 0 0 0 0 a.l0 b
  rcases hq0 : U256.mulRow4 0 0 0 0 a.l0 b with ⟨r0, t1, t2, t3, t4⟩
  rw [hq0] at h0; dsimp only at h0 ⊢
  have m10 := macU64_spec t1 a.l1 b.l0 0
  rcases hqm10 : macU64 t1 a.l1 b.l0 0 with ⟨r1, c10⟩
  rw [hqm10] at m10; dsimp only at m10 ⊢
  have m11 := macU64_spec t2 a.l1 b.l1 c10
  rcases hqm11 : macU64 t2 a.l1 b.l1 c10 with ⟨u2, c11⟩
  rw [hqm11] at m11; dsimp only at m11 ⊢
  have m12 := macU64_spec t3 a.l1 b.l2 c11
  rcases hqm12 : macU64 t3 a.l1 b.l2 c11 with ⟨u3, c12⟩
  rw [hqm12] at m12; dsimp only at m12 ⊢
  have m20 := macU64_spec u2 a.l2 b.l0 0
  rcases hqm20 : macU64 u2 a.l2 b.l0 0 with ⟨r2, c20⟩
  rw [hqm20] at m20; dsimp only at m20 ⊢
  have m21 := macU64_spec u3 a.l2 b.l1 c20
  rcases hqm21 : macU64 u3 a.l2 b.l1 c20 with ⟨v3, c21⟩
  rw [hqm21] at m21; dsimp only at m21 ⊢
  have m30 := macU64_spec v3 a.l3 b.l0 0
  rcases hqm30 : macU64 v3 a.l3 b.l0 0 with ⟨r3, c30⟩
  rw [hqm30] at m30; dsimp only at m30 ⊢
  simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at h0 m10 m20 m30
  let w4 := t4 + a.l1 * b.l3 + c12 + a.l2 * b.l2 + c21 + a.l3 * b.l1 + c30 + a.l4 * b.l0
  have hw4Mod : w4.toNat % 2 ^ 64 =
      (t4.toNat + a.l1.toNat * b.l3.toNat + c12.toNat + a.l2.toNat * b.l2.toNat + c21.toNat +
       a.l3.toNat * b.l1.toNat + c30.toNat + a.l4.toNat * b.l0.toNat) % 2 ^ 64 := by
    simp only [w4, UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_mod, Nat.add_mod_mod, Nat.mod_add_mod]
  have hw4Lt := UInt64.toNat_lt w4
  rw [Nat.mod_eq_of_lt hw4Lt] at hw4Mod
  have hresLt : (Limbs5.mk r0 r1 r2 r3 w4).toNat < 2 ^ 320 := Limbs5.toNat_lt _
  let high :=
    a.l2.toNat * b.l3.toNat +
    a.l3.toNat * b.l2.toNat + a.l3.toNat * b.l3.toNat * 2 ^ 64 +
    a.l4.toNat * b.l1.toNat + a.l4.toNat * b.l2.toNat * 2 ^ 64 +
    a.l4.toNat * b.l3.toNat * 2 ^ 128
  have hexp : a.toNat * b.toNat =
      a.l0.toNat * b.toNat +
      a.l1.toNat * b.l0.toNat * 2 ^ 64 + a.l1.toNat * b.l1.toNat * 2 ^ 128 +
      a.l1.toNat * b.l2.toNat * 2 ^ 192 + a.l1.toNat * b.l3.toNat * 2 ^ 256 +
      a.l2.toNat * b.l0.toNat * 2 ^ 128 + a.l2.toNat * b.l1.toNat * 2 ^ 192 +
      a.l2.toNat * b.l2.toNat * 2 ^ 256 +
      a.l3.toNat * b.l0.toNat * 2 ^ 192 + a.l3.toNat * b.l1.toNat * 2 ^ 256 +
      a.l4.toNat * b.l0.toNat * 2 ^ 256 +
      high * 2 ^ 320 := by
    have h5 := expand5_mul a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat a.l4.toNat b.toNat
    have hb1 : a.l1.toNat * b.toNat * 2 ^ 64 =
        a.l1.toNat * b.l0.toNat * 2 ^ 64 + a.l1.toNat * b.l1.toNat * 2 ^ 128 +
        a.l1.toNat * b.l2.toNat * 2 ^ 192 + a.l1.toNat * b.l3.toNat * 2 ^ 256 := by
      unfold U256.toNat
      rw [mul_expand4 a.l1.toNat b.l0.toNat b.l1.toNat b.l2.toNat b.l3.toNat,
          Nat.add_mul, Nat.add_mul, Nat.add_mul,
          mul_shift_eq 64 64 128 rfl, mul_shift_eq 128 64 192 rfl,
          mul_shift_eq 192 64 256 rfl]
    have hb2 : a.l2.toNat * b.toNat * 2 ^ 128 =
        a.l2.toNat * b.l0.toNat * 2 ^ 128 + a.l2.toNat * b.l1.toNat * 2 ^ 192 +
        a.l2.toNat * b.l2.toNat * 2 ^ 256 + a.l2.toNat * b.l3.toNat * 2 ^ 320 := by
      unfold U256.toNat
      rw [mul_expand4 a.l2.toNat b.l0.toNat b.l1.toNat b.l2.toNat b.l3.toNat,
          Nat.add_mul, Nat.add_mul, Nat.add_mul,
          mul_shift_eq 64 128 192 rfl, mul_shift_eq 128 128 256 rfl,
          mul_shift_eq 192 128 320 rfl]
    have hb3 : a.l3.toNat * b.toNat * 2 ^ 192 =
        a.l3.toNat * b.l0.toNat * 2 ^ 192 + a.l3.toNat * b.l1.toNat * 2 ^ 256 +
        a.l3.toNat * b.l2.toNat * 2 ^ 320 + a.l3.toNat * b.l3.toNat * 2 ^ 64 * 2 ^ 320 := by
      unfold U256.toNat
      rw [mul_expand4 a.l3.toNat b.l0.toNat b.l1.toNat b.l2.toNat b.l3.toNat,
          Nat.add_mul, Nat.add_mul, Nat.add_mul,
          mul_shift_eq 64 192 256 rfl, mul_shift_eq 128 192 320 rfl,
          mul_shift_eq 192 192 384 rfl, mul_shift_eq 64 320 384 rfl]
    have hb4 : a.l4.toNat * b.toNat * 2 ^ 256 =
        a.l4.toNat * b.l0.toNat * 2 ^ 256 + a.l4.toNat * b.l1.toNat * 2 ^ 320 +
        a.l4.toNat * b.l2.toNat * 2 ^ 64 * 2 ^ 320 + a.l4.toNat * b.l3.toNat * 2 ^ 128 * 2 ^ 320 := by
      unfold U256.toNat
      rw [mul_expand4 a.l4.toNat b.l0.toNat b.l1.toNat b.l2.toNat b.l3.toNat,
          Nat.add_mul, Nat.add_mul, Nat.add_mul,
          mul_shift_eq 64 256 320 rfl,
          mul_shift_eq 128 256 384 rfl, mul_shift_eq 64 320 384 rfl,
          mul_shift_eq 192 256 448 rfl, mul_shift_eq 128 320 448 rfl]
    have hhi : high * 2 ^ 320 =
        a.l2.toNat * b.l3.toNat * 2 ^ 320 +
        a.l3.toNat * b.l2.toNat * 2 ^ 320 + a.l3.toNat * b.l3.toNat * 2 ^ 64 * 2 ^ 320 +
        a.l4.toNat * b.l1.toNat * 2 ^ 320 + a.l4.toNat * b.l2.toNat * 2 ^ 64 * 2 ^ 320 +
        a.l4.toNat * b.l3.toNat * 2 ^ 128 * 2 ^ 320 := by
      dsimp only [high]
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    change (a.l0.toNat + a.l1.toNat * 2 ^ 64 + a.l2.toNat * 2 ^ 128 + a.l3.toNat * 2 ^ 192 +
        a.l4.toNat * 2 ^ 256) * b.toNat = _
    rw [h5, hb1, hb2, hb3, hb4, hhi]; ac_rfl
  let big4 := t4.toNat + a.l1.toNat * b.l3.toNat + c12.toNat + a.l2.toNat * b.l2.toNat +
    c21.toNat + a.l3.toNat * b.l1.toNat + c30.toNat + a.l4.toNat * b.l0.toNat
  have hbig4 : big4 = w4.toNat + (big4 / 2 ^ 64) * 2 ^ 64 := by
    have := Nat.div_add_mod big4 (2 ^ 64)
    rw [← hw4Mod, Nat.mul_comm (2 ^ 64) (big4 / 2 ^ 64)] at this
    omega
  have hbig4_256 : w4.toNat * 2 ^ 256 + (big4 / 2 ^ 64) * 2 ^ 320 =
      t4.toNat * 2 ^ 256 + a.l1.toNat * b.l3.toNat * 2 ^ 256 + c12.toNat * 2 ^ 256 +
      a.l2.toNat * b.l2.toNat * 2 ^ 256 + c21.toNat * 2 ^ 256 +
      a.l3.toNat * b.l1.toNat * 2 ^ 256 + c30.toNat * 2 ^ 256 +
      a.l4.toNat * b.l0.toNat * 2 ^ 256 := by
    have h := congrArg (· * 2 ^ 256) hbig4.symm
    rw [Nat.add_mul, mul_shift_eq 64 256 320 rfl] at h
    dsimp only [big4] at h
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        Nat.add_mul, Nat.add_mul, Nat.add_mul] at h
    exact h
  have hm10' : r1.toNat * 2 ^ 64 + c10.toNat * 2 ^ 128 =
      t1.toNat * 2 ^ 64 + a.l1.toNat * b.l0.toNat * 2 ^ 64 := by
    have h := congrArg (· * 2 ^ 64) m10
    simp only [Nat.add_mul] at h; rw [mul_shift_eq 64 64 128 rfl] at h; exact h
  have hm11' : u2.toNat * 2 ^ 128 + c11.toNat * 2 ^ 192 =
      t2.toNat * 2 ^ 128 + a.l1.toNat * b.l1.toNat * 2 ^ 128 + c10.toNat * 2 ^ 128 := by
    have h := congrArg (· * 2 ^ 128) m11
    simp only [Nat.add_mul] at h; rw [mul_shift_eq 64 128 192 rfl] at h; exact h
  have hm12' : u3.toNat * 2 ^ 192 + c12.toNat * 2 ^ 256 =
      t3.toNat * 2 ^ 192 + a.l1.toNat * b.l2.toNat * 2 ^ 192 + c11.toNat * 2 ^ 192 := by
    have h := congrArg (· * 2 ^ 192) m12
    simp only [Nat.add_mul] at h; rw [mul_shift_eq 64 192 256 rfl] at h; exact h
  have hm20' : r2.toNat * 2 ^ 128 + c20.toNat * 2 ^ 192 =
      u2.toNat * 2 ^ 128 + a.l2.toNat * b.l0.toNat * 2 ^ 128 := by
    have h := congrArg (· * 2 ^ 128) m20
    simp only [Nat.add_mul] at h; rw [mul_shift_eq 64 128 192 rfl] at h; exact h
  have hm21' : v3.toNat * 2 ^ 192 + c21.toNat * 2 ^ 256 =
      u3.toNat * 2 ^ 192 + a.l2.toNat * b.l1.toNat * 2 ^ 192 + c20.toNat * 2 ^ 192 := by
    have h := congrArg (· * 2 ^ 192) m21
    simp only [Nat.add_mul] at h; rw [mul_shift_eq 64 192 256 rfl] at h; exact h
  have hm30' : r3.toNat * 2 ^ 192 + c30.toNat * 2 ^ 256 =
      v3.toNat * 2 ^ 192 + a.l3.toNat * b.l0.toNat * 2 ^ 192 := by
    have h := congrArg (· * 2 ^ 192) m30
    simp only [Nat.add_mul] at h; rw [mul_shift_eq 64 192 256 rfl] at h; exact h
  -- Pure symbolic telescoping across the 7 MAC equations + w4 wrap (zero big-constant `omega`)
  have hrow1 : r1.toNat * 2 ^ 64 + u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192 + c12.toNat * 2 ^ 256 =
      t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128 + t3.toNat * 2 ^ 192 +
      a.l1.toNat * b.l0.toNat * 2 ^ 64 + a.l1.toNat * b.l1.toNat * 2 ^ 128 +
      a.l1.toNat * b.l2.toNat * 2 ^ 192 := by
    have s1 := telescope2 hm10' (by rw [hm11']; ac_rfl :
      u2.toNat * 2 ^ 128 + c11.toNat * 2 ^ 192 = c10.toNat * 2 ^ 128 +
      (t2.toNat * 2 ^ 128 + a.l1.toNat * b.l1.toNat * 2 ^ 128))
    have s2 := telescope2 s1 (by rw [hm12']; ac_rfl :
      u3.toNat * 2 ^ 192 + c12.toNat * 2 ^ 256 = c11.toNat * 2 ^ 192 +
      (t3.toNat * 2 ^ 192 + a.l1.toNat * b.l2.toNat * 2 ^ 192))
    rw [s2]; ac_rfl
  have hrow2 : r2.toNat * 2 ^ 128 + v3.toNat * 2 ^ 192 + c21.toNat * 2 ^ 256 =
      u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192 +
      a.l2.toNat * b.l0.toNat * 2 ^ 128 + a.l2.toNat * b.l1.toNat * 2 ^ 192 := by
    have s1 := telescope2 hm20' (by rw [hm21']; ac_rfl :
      v3.toNat * 2 ^ 192 + c21.toNat * 2 ^ 256 = c20.toNat * 2 ^ 192 +
      (u3.toNat * 2 ^ 192 + a.l2.toNat * b.l1.toNat * 2 ^ 192))
    rw [s1]; ac_rfl
  have hc01 := telescope2
    (by rw [← h0]; ac_rfl : (r0.toNat + t4.toNat * 2 ^ 256) +
      (t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128 + t3.toNat * 2 ^ 192) = a.l0.toNat * b.toNat)
    (by
      have hl : (r1.toNat * 2 ^ 64 + c12.toNat * 2 ^ 256) +
          (u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192) =
          r1.toNat * 2 ^ 64 + u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192 + c12.toNat * 2 ^ 256 := by
        ac_rfl
      rw [hl, hrow1]; ac_rfl : (r1.toNat * 2 ^ 64 + c12.toNat * 2 ^ 256) +
      (u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192) =
      (t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128 + t3.toNat * 2 ^ 192) +
      (a.l1.toNat * b.l0.toNat * 2 ^ 64 + a.l1.toNat * b.l1.toNat * 2 ^ 128 +
       a.l1.toNat * b.l2.toNat * 2 ^ 192))
  have hc02 := telescope2 hc01
    (by
      have hl : (r2.toNat * 2 ^ 128 + c21.toNat * 2 ^ 256) + v3.toNat * 2 ^ 192 =
          r2.toNat * 2 ^ 128 + v3.toNat * 2 ^ 192 + c21.toNat * 2 ^ 256 := by ac_rfl
      rw [hl, hrow2]; ac_rfl : (r2.toNat * 2 ^ 128 + c21.toNat * 2 ^ 256) + v3.toNat * 2 ^ 192 =
      (u2.toNat * 2 ^ 128 + u3.toNat * 2 ^ 192) +
      (a.l2.toNat * b.l0.toNat * 2 ^ 128 + a.l2.toNat * b.l1.toNat * 2 ^ 192))
  have hc03 := telescope_right hc02 hm30'
  have hc04 := telescope_right
    (by rw [← hc03]; ac_rfl :
      (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192) +
        (t4.toNat * 2 ^ 256 + c12.toNat * 2 ^ 256 + c21.toNat * 2 ^ 256 + c30.toNat * 2 ^ 256) =
      a.l0.toNat * b.toNat +
      (a.l1.toNat * b.l0.toNat * 2 ^ 64 + a.l1.toNat * b.l1.toNat * 2 ^ 128 +
       a.l1.toNat * b.l2.toNat * 2 ^ 192) +
      (a.l2.toNat * b.l0.toNat * 2 ^ 128 + a.l2.toNat * b.l1.toNat * 2 ^ 192) +
      a.l3.toNat * b.l0.toNat * 2 ^ 192)
    (by rw [hbig4_256]; ac_rfl :
      (w4.toNat * 2 ^ 256 + (big4 / 2 ^ 64) * 2 ^ 320) =
      (t4.toNat * 2 ^ 256 + c12.toNat * 2 ^ 256 + c21.toNat * 2 ^ 256 + c30.toNat * 2 ^ 256) +
      (a.l1.toNat * b.l3.toNat * 2 ^ 256 + a.l2.toNat * b.l2.toNat * 2 ^ 256 +
       a.l3.toNat * b.l1.toNat * 2 ^ 256 + a.l4.toNat * b.l0.toNat * 2 ^ 256))
  have htot : a.toNat * b.toNat =
      (Limbs5.mk r0 r1 r2 r3 w4).toNat + (big4 / 2 ^ 64 + high) * 2 ^ 320 := by
    have hlow : (Limbs5.mk r0 r1 r2 r3 w4).toNat + (big4 / 2 ^ 64) * 2 ^ 320 =
        a.l0.toNat * b.toNat +
        a.l1.toNat * b.l0.toNat * 2 ^ 64 + a.l1.toNat * b.l1.toNat * 2 ^ 128 +
        a.l1.toNat * b.l2.toNat * 2 ^ 192 + a.l1.toNat * b.l3.toNat * 2 ^ 256 +
        a.l2.toNat * b.l0.toNat * 2 ^ 128 + a.l2.toNat * b.l1.toNat * 2 ^ 192 +
        a.l2.toNat * b.l2.toNat * 2 ^ 256 +
        a.l3.toNat * b.l0.toNat * 2 ^ 192 + a.l3.toNat * b.l1.toNat * 2 ^ 256 +
        a.l4.toNat * b.l0.toNat * 2 ^ 256 := by
      dsimp only [Limbs5.toNat]
      rw [Nat.add_assoc (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192),
          hc04]; ac_rfl
    exact combine_low_high hexp hlow
  rw [htot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hresLt]

theorem barrettMu256_toNat (m : U256) (hm : 2 ^ 192 ≤ m.toNat) :
    (barrettMu256 m).toNat = 2 ^ 512 / m.toNat :=
  (U384.toNat_ofNat _).trans (u384_ofNat_div_pow2 320 192 512 384 m.toNat rfl (by decide) hm)

theorem barrettReduce256_spec (x : U512) (m : U256) (mu : U384)
    (hm : 2 ^ 192 ≤ m.toNat)
    (hmu : mu.toNat = 2 ^ 512 / m.toNat) :
    (barrettReduce256 x m mu).toNat = x.toNat % m.toNat := by
  unfold barrettReduce256; dsimp only
  let q1 : Limbs5 := ⟨x.l3, x.l4, x.l5, x.l6, x.l7⟩
  let q3 : Limbs5 := mul5x6Top5 q1 mu
  let r1 : Limbs5 := ⟨x.l0, x.l1, x.l2, x.l3, x.l4⟩
  let r2 : Limbs5 := mul5x4Low5 q3 m
  have hmPos : 0 < m.toNat := Nat.lt_of_lt_of_le (Nat.two_pow_pos 192) hm
  have hq1_eq : q1.toNat = x.toNat / 2 ^ 192 := by
    have hloLt : x.l0.toNat + x.l1.toNat * 2 ^ 64 + x.l2.toNat * 2 ^ 128 < 2 ^ 192 :=
      limb_lt_step 128 192 rfl (limb_lt_step 64 128 rfl (UInt64.toNat_lt x.l0) (UInt64.toNat_lt x.l1))
        (UInt64.toNat_lt x.l2)
    have hq1Shift : q1.toNat * 2 ^ 192 =
        x.l3.toNat * 2 ^ 192 + x.l4.toNat * 2 ^ 256 + x.l5.toNat * 2 ^ 320 +
        x.l6.toNat * 2 ^ 384 + x.l7.toNat * 2 ^ 448 := by
      unfold q1 Limbs5.toNat; dsimp only
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
          mul_shift_eq 64 192 256 rfl, mul_shift_eq 128 192 320 rfl,
          mul_shift_eq 192 192 384 rfl, mul_shift_eq 256 192 448 rfl]
    have hdecomp : x.toNat = (x.l0.toNat + x.l1.toNat * 2 ^ 64 + x.l2.toNat * 2 ^ 128) +
        q1.toNat * 2 ^ 192 := by
      unfold U512.toNat; rw [hq1Shift]; ac_rfl
    rw [hdecomp, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 192), Nat.div_eq_of_lt hloLt, Nat.zero_add]
  have hr1_eq : r1.toNat = x.toNat % 2 ^ 320 := by
    have hr1Lt : r1.toNat < 2 ^ 320 := Limbs5.toNat_lt r1
    have hhiShift : (x.l5.toNat + x.l6.toNat * 2 ^ 64 + x.l7.toNat * 2 ^ 128) * 2 ^ 320 =
        x.l5.toNat * 2 ^ 320 + x.l6.toNat * 2 ^ 384 + x.l7.toNat * 2 ^ 448 := by
      rw [Nat.add_mul, Nat.add_mul,
          mul_shift_eq 64 320 384 rfl, mul_shift_eq 128 320 448 rfl]
    have hdecomp : x.toNat = r1.toNat +
        (x.l5.toNat + x.l6.toNat * 2 ^ 64 + x.l7.toNat * 2 ^ 128) * 2 ^ 320 := by
      unfold r1 Limbs5.toNat U512.toNat; rw [hhiShift]; ac_rfl
    rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1Lt]
  have hmuLe : mu.toNat ≤ 2 ^ 320 :=
    hmu.symm ▸ div_pow2_le 320 192 512 m.toNat rfl hm
  have hq1Lt : q1.toNat < 2 ^ 320 := Limbs5.toNat_lt q1
  have hprodLt : q1.toNat * mu.toNat < 2 ^ 640 := by
    have hp : (2 ^ 320 : Nat) * 2 ^ 320 = 2 ^ 640 := pow2_mul_pow2 320 320 640 rfl
    calc q1.toNat * mu.toNat
        ≤ q1.toNat * 2 ^ 320 := Nat.mul_le_mul_left _ hmuLe
      _ < 2 ^ 320 * 2 ^ 320 := Nat.mul_lt_mul_of_pos_right hq1Lt (Nat.two_pow_pos 320)
      _ = 2 ^ 640 := hp
  have hq3_eq : q3.toNat = (q1.toNat * mu.toNat) / 2 ^ 320 :=
    mul5x6Top5_toNat q1 mu hprodLt
  have hr2_eq : r2.toNat = (q3.toNat * m.toNat) % 2 ^ 320 :=
    mul5x4Low5_toNat q3 m
  let r0 := (Limbs5.subWithBorrow r1 r2 0).1
  have ⟨hsub, _⟩ := Limbs5.toNat_subWithBorrow r1 r2 0
  have hz : ((0 : UInt64) &&& 1).toNat = 0 := rfl
  rw [hz, Nat.add_zero] at hsub
  have hmLt := U256.toNat_lt m
  have h3mLt320 : 3 * m.toNat < 2 ^ 320 := by
    have h1 : 3 * m.toNat < 3 * 2 ^ 256 := Nat.mul_lt_mul_of_pos_left hmLt (by decide)
    have h2 : 3 * 2 ^ 256 ≤ 2 ^ 320 := by
      have hp : (2 ^ 256 : Nat) * 2 ^ 64 = 2 ^ 320 := pow2_mul_pow2 256 64 320 rfl
      exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ 256) (by decide : 3 ≤ 2 ^ 64))
        (by rw [Nat.mul_comm (2 ^ 64) (2 ^ 256)]; exact Nat.le_of_eq hp)
    exact Nat.lt_of_lt_of_le h1 h2
  have ⟨hq3_le, hr0_eq, hr0Lt3m⟩ := barrett_core hmPos (Nat.two_pow_pos 192) (Nat.two_pow_pos 320)
    (pow2_mul_pow2 192 320 512 rfl) h3mLt320 hq1_eq hq1Lt hmu hmuLe hq3_eq
    hr1_eq (Limbs5.toNat_lt r1) hr2_eq (Limbs5.toNat_lt r2) (Limbs5.toNat_lt r0) hsub
  let rA := Limbs5.ctSubIfGeU256 r0 m
  let rB := Limbs5.ctSubIfGeU256 rA m
  have hrA := Limbs5.toNat_ctSubIfGeU256 r0 m
  have hrB := Limbs5.toNat_ctSubIfGeU256 rA m
  have hrBLt : rB.toNat < m.toNat := by
    have hrA' : rA.toNat = if m.toNat ≤ r0.toNat then r0.toNat - m.toNat else r0.toNat := hrA
    have hrB' : rB.toNat = if m.toNat ≤ rA.toNat then rA.toNat - m.toNat else rA.toNat := hrB
    split at hrA' <;> split at hrB' <;> omega
  have hrBMod : rB.toNat = x.toNat % m.toNat := by
    have hmod_step : ∀ k : Nat, x.toNat = rB.toNat + k * m.toNat → rB.toNat = x.toNat % m.toNat := by
      intro k hk
      rw [hk, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrBLt]
    have hrA' : rA.toNat = if m.toNat ≤ r0.toNat then r0.toNat - m.toNat else r0.toNat := hrA
    have hrB' : rB.toNat = if m.toNat ≤ rA.toNat then rA.toNat - m.toNat else rA.toNat := hrB
    by_cases c1 : m.toNat ≤ r0.toNat
    · rw [ite_eq_left c1] at hrA'
      by_cases c2 : m.toNat ≤ rA.toNat
      · rw [ite_eq_left c2] at hrB'
        apply hmod_step (q3.toNat + 2)
        rw [Nat.add_mul]; omega
      · rw [ite_eq_right c2] at hrB'
        apply hmod_step (q3.toNat + 1)
        rw [Nat.add_mul]; omega
    · rw [ite_eq_right c1] at hrA'
      have c2 : ¬ m.toNat ≤ rA.toNat := by omega
      rw [ite_eq_right c2] at hrB'
      apply hmod_step q3.toNat
      omega
  have hrBl4 : rB.l4.toNat = 0 := by
    have hlt256 : rB.toNat < 2 ^ 256 := Nat.lt_trans hrBLt hmLt
    cases hl4 : rB.l4.toNat with
    | zero => rfl
    | succ k =>
      have hge : 2 ^ 256 ≤ rB.l4.toNat * 2 ^ 256 := by
        rw [hl4, Nat.succ_mul]; exact Nat.le_add_left _ _
      have hge' : 2 ^ 256 ≤ rB.toNat :=
        Nat.le_trans hge (Nat.le_add_left _ _)
      exact absurd (Nat.lt_of_le_of_lt hge' hlt256) (Nat.lt_irrefl _)
  have hproj : (U256.mk rB.l0 rB.l1 rB.l2 rB.l3).toNat = rB.toNat := by
    unfold U256.toNat Limbs5.toNat
    rw [hrBl4, Nat.zero_mul, Nat.add_zero]
  change (U256.mk rB.l0 rB.l1 rB.l2 rB.l3).toNat = x.toNat % m.toNat
  rw [hproj, hrBMod]

end IxMP.Fixed
