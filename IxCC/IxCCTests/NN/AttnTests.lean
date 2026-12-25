/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import Lean
import IxFP
import IxNN.RoPE
import IxNN.Attention

/-!
# `IxCCTests.NN.AttnTests`: Unconditional `expf` / Denominator Proofs + `T = 135` Empirical Matrix

1. **Unconditional `expf_nonpos_bounds` & `blockStats_denom_in_1_64`:** Proves directly on
   `IxFP.Transcendental.expf` (strictly `[propext, Classical.choice, Quot.sound]`) that every
   finite `x ≤ 0` satisfies `0.0f ≤ expf x ≤ 1.0f`, discharging the `hExpNonpos` hypothesis of
   `IxNN.Attention.blockStats_denom_in_1_64_of_expf` and
   `IxNN.Attention.combineSoftmaxPair_denom_bounds_of_expf` unconditionally!
2. **Empirical `T = 135` `RoPE` + `Attention` Invariance Matrix (3 `KV_BLOCK=64` blocks +
   tail of size `7`):** Verifies **0 bit diffs** across:
   * `cacheLen ∈ {0, 1, 13, 63, 64, 65, 100, 134}` + PagedAttention `pageSize ∈ {1, 7, 16, 32, 64, 100}`
   * Chunked prefill `[135]`, `[64, 64, 7]`, `[13, 50, 2, 67, 3]`, `[1, 1, ..., 1]` (decode!)
   * Batches `B ∈ {1, 4, 9}` × `SplitKV ∈ {1, 2, 4}` + multi-`K_TILE` `headDim = 32`
   * Carbon `P0-3.1` (`detMaxU32`), `P1-3.1` (`-0.0f` additive identity), `P1-3.3` (`|θ| ≤ 65536.0f`)
3. **Import-closure & `Lean.collectAxioms` Fences:** Verifies `IxNN.RoPE` and `IxNN.Attention`
   import strictly `Init` + `IxFP`, and ALL proved theorems use only
   `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxCCTests.NN.AttnTests

open IEEEFloat X86Float IxFP.Spec IxFP.Word IxFP.Transcendental IxFP.Transcendental.Domains
open IxNN.Attention

/-! ## Part 1: Unconditional `expf_nonpos_bounds` & `1.0f ≤ l_k ≤ 64.0f` -/

section UnconditionalExpfBounds

private theorem ratOf_pos_normal_bounds {u : UInt32} {be m : Nat}
    (hd : decode (fromBits32 u) = .finite false be m) (hbe : 1 ≤ be) (hm : m < 2 ^ 23) :
    isFiniteF32 u ∧ (2 : Rat) ^ ((be : Int) - 127) ≤ ratOf u ∧ ratOf u ≤ (2 : Rat) ^ ((be : Int) - 126) := by
  have ⟨hf, hrat⟩ := ratOf_f32_normal hd hbe
  simp only [Bool.false_eq_true, ↓reduceIte, Rat.one_mul] at hrat
  have hlo : (2 : Rat) ^ ((be : Int) - 127) ≤ ((2 ^ 23 + m : Nat) : Rat) * (2 : Rat) ^ ((be : Int) - 150) := by
    have h1 : (2 : Rat) ^ ((be : Int) - 127) = ((2 ^ 23 : Nat) : Rat) * (2 : Rat) ^ ((be : Int) - 150) := by
      rw [RatPow.natCast_two_pow 23, two_zpow_mul]; congr 1; omega
    rw [h1]; exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (RatPow.two_zpow_nonneg _)
  have hhi : ((2 ^ 23 + m : Nat) : Rat) * (2 : Rat) ^ ((be : Int) - 150) ≤ (2 : Rat) ^ ((be : Int) - 126) := by
    have h1 : (2 : Rat) ^ ((be : Int) - 126) = ((2 ^ 24 : Nat) : Rat) * (2 : Rat) ^ ((be : Int) - 150) := by
      rw [RatPow.natCast_two_pow 24, two_zpow_mul]; congr 1; omega
    rw [h1]; exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (RatPow.two_zpow_nonneg _)
  exact ⟨hf, hrat ▸ hlo, hrat ▸ hhi⟩

private theorem ratOf_zero_eq : ratOf 0x0000_0000 = 0 := by
  have hd : decode (fromBits32 0x0000_0000) = .finite false 0 0 := by decide
  unfold ratOf; rw [hd]; unfold Value.rat Value.toRat? Value.sig Value.signRat; simp

private theorem ratOf_negHalf_eq : ratOf 0xBF00_0000 = -(2 : Rat) ^ (-1 : Int) := by
  have ⟨_, h⟩ := ratOf_f32_normal (u := 0xBF00_0000) (s := true) (be := 126) (m := 0) (by decide) (by omega)
  simp only [↓reduceIte, Nat.add_zero] at h
  rw [h, Rat.mul_assoc, RatPow.natCast_two_pow 23, two_zpow_mul]; grind

private theorem two_mul_zpow (k : Int) : (2 : Rat) * (2 : Rat) ^ k = (2 : Rat) ^ (1 + k) := by
  have h := two_zpow_mul 1 k; rwa [show (2 : Rat) ^ (1 : Int) = 2 from rfl] at h
private theorem one_onGrid : OnGrid Format.binary32 1 := onGrid_two_zpow 0 (by omega)
private theorem one_abs_le_pow127 : (1 : Rat).abs ≤ (2 : Rat) ^ (127 : Int) :=
  zpow_abs_le_pow127 (k := 0) (by omega)
private theorem pow2f_def_eq (k : Int) :
    pow2f k = if k < -149 then 0x0000_0000 else if k < -126 then (1 : UInt32) <<< (k + 149).toNat.toUInt32
      else if k > 127 then 0x7F80_0000 else ((k + 127).toNat.toUInt32) <<< 23 := rfl
private theorem ldexpf_def_eq (x : UInt32) (k : Int) :
    ldexpf x k = if k < -152 then 0x0000_0000 else if k > 127 then mul32v x 0x7F80_0000
      else if k < -126 then mul32v (mul32v x (pow2f (-126))) (pow2f (k + 126)) else mul32v x (pow2f k) := rfl
private theorem rintfToInt_def_eq (x : UInt32) :
    rintfToInt x = (toInt64Exact32 (add32v x (0x3F00_0000 ||| (x &&& 0x8000_0000)))).1.toBitVec.toInt := rfl
private theorem expf_def_eq (x : UInt32) :
    expf x = if (x &&& 0x7FFF_FFFF) > 0x7F80_0000 then fQNaN
      else if cmp32 x 0xC2CF_F1B5 == .lt then 0x0000_0000
      else if cmp32 x 0x42B1_7218 == .gt then 0x7F80_0000
      else
        let kf := rintfToInt (mul32v x 0x3FB8_AA3B); let kBits := (ofInt32 kf).1
        let r := fma32v kBits 0xB5BF_BE8E (fma32v kBits 0xBF31_7200 x)
        let p := fma32v r (fma32v r (fma32v r (fma32v r (fma32v r 0x3950_0D01 0x3AB6_0B61) 0x3C08_8889) 0x3D2A_AAAB) 0x3E2A_AAAB) 0x3F00_0000
        ldexpf (fma32v (mul32v r r) p (add32v 0x3F80_0000 r)) kf := rfl

private theorem pow2f_nonpos_exact {k : Int} (hkLe : k ≤ 0) :
    isFiniteF32 (pow2f k) ∧ 0 ≤ ratOf (pow2f k) ∧ ratOf (pow2f k) ≤ (2 : Rat) ^ k := by
  rw [pow2f_def_eq]
  by_cases h1 : k < -149
  · simp only [h1, ↓reduceIte]
    exact ⟨by decide, by rw [ratOf_zero_eq]; exact Rat.le_refl, by rw [ratOf_zero_eq]; exact RatPow.two_zpow_nonneg k⟩
  · by_cases h2 : k < -126
    · simp only [h1, h2, ↓reduceIte]
      let sh : Nat := (k + 149).toNat
      have hshLt : sh < 23 := by omega
      have hpowLt : 2 ^ sh < 2 ^ 23 := Nat.pow_lt_pow_right (by decide) hshLt
      have hval : ((1 : UInt32) <<< sh.toUInt32).toNat = 2 ^ sh := by
        rw [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq]
        have hmod : sh.toUInt32.toNat % 32 = sh := by change (sh % 2 ^ 32) % 32 = sh; omega
        rw [hmod]; change (1 * 2 ^ sh) % 2 ^ 32 = 2 ^ sh; rw [Nat.one_mul]; exact Nat.mod_eq_of_lt (by omega)
      have hd : decode (fromBits32 ((1 : UInt32) <<< sh.toUInt32)) = .finite false 0 (2 ^ sh) := by
        rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields]
        have hsign : (fromBits32 ((1 : UInt32) <<< sh.toUInt32)).sign = false := by
          change (((1 : UInt32) <<< sh.toUInt32).toNat / 2 ^ 31 % 2 == 1) = false
          rw [hval, Nat.div_eq_of_lt (by omega)]; rfl
        have hbe : (fromBits32 ((1 : UInt32) <<< sh.toUInt32)).bexp = 0 := by
          change ((1 : UInt32) <<< sh.toUInt32).toNat / 2 ^ 23 % 2 ^ 8 = 0
          rw [hval, Nat.div_eq_of_lt hpowLt]
        have hfr : (fromBits32 ((1 : UInt32) <<< sh.toUInt32)).frac = 2 ^ sh := by
          change ((1 : UInt32) <<< sh.toUInt32).toNat % 2 ^ 23 = 2 ^ sh; rw [hval]; exact Nat.mod_eq_of_lt hpowLt
        have hmax : Format.binary32.maxBExp = 255 := rfl
        rw [hsign, hbe, hfr, hmax]; rfl
      have hrat : ratOf ((1 : UInt32) <<< sh.toUInt32) = (2 : Rat) ^ k := by
        unfold ratOf; rw [hd]; unfold Value.rat Value.toRat? Value.sig Value.qexp
        rw [f32_fracBits, f32_bias]
        simp only [Option.getD_some, Value.signRat, Bool.false_eq_true, ↓reduceIte, Rat.one_mul,
          show max 0 1 = 1 from rfl, RatPow.natCast_two_pow sh, two_zpow_mul]
        congr 1; omega
      exact ⟨by unfold isFiniteF32 Bits.isFinite; rw [hd]; rfl,
             by rw [hrat]; exact RatPow.two_zpow_nonneg k, by rw [hrat]; exact Rat.le_refl⟩
    · have h3 : ¬ (k > 127) := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      let e : Nat := (k + 127).toNat
      have heRange : 1 ≤ e ∧ e ≤ 127 := by omega
      have hval : (e.toUInt32 <<< 23).toNat = e * 2 ^ 23 := by
        rw [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq]
        have hmod : e.toUInt32.toNat = e := Nat.mod_eq_of_lt (by omega)
        have h23 : (23 : UInt32).toNat % 32 = 23 := rfl
        rw [hmod, h23]; exact Nat.mod_eq_of_lt (by omega)
      have hd : decode (fromBits32 (e.toUInt32 <<< 23)) = .finite false e 0 := by
        rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields]
        have hsign : (fromBits32 (e.toUInt32 <<< 23)).sign = false := by
          change ((e.toUInt32 <<< 23).toNat / 2 ^ 31 % 2 == 1) = false
          rw [hval, Nat.div_eq_of_lt (by omega)]; rfl
        have hbe : (fromBits32 (e.toUInt32 <<< 23)).bexp = e := by
          change (e.toUInt32 <<< 23).toNat / 2 ^ 23 % 2 ^ 8 = e
          rw [hval, Nat.mul_div_cancel _ (by decide)]; exact Nat.mod_eq_of_lt (by omega)
        have hfr : (fromBits32 (e.toUInt32 <<< 23)).frac = 0 := by
          change (e.toUInt32 <<< 23).toNat % 2 ^ 23 = 0; rw [hval]; exact Nat.mul_mod_left e (2 ^ 23)
        have hmax : Format.binary32.maxBExp = 255 := rfl
        rw [hsign, hbe, hfr, hmax]; simp [show e ≠ 255 by omega]
      have ⟨hf, hrat⟩ := ratOf_f32_normal hd heRange.1
      simp only [Bool.false_eq_true, ↓reduceIte, Rat.one_mul, Nat.add_zero] at hrat
      rw [RatPow.natCast_two_pow 23, two_zpow_mul,
          show ((23 : Nat) : Int) + ((e : Int) - 150) = k by omega] at hrat
      exact ⟨hf, by rw [hrat]; exact RatPow.two_zpow_nonneg k, by rw [hrat]; exact Rat.le_refl⟩

private theorem ofInt32_exact_of_small {q : Int} (hq : q.natAbs ≤ 2 ^ 23) :
    isFiniteF32 (ofInt32 q).1 ∧ ratOf (ofInt32 q).1 = (q : Rat) := by
  have hrep : Representable Format.binary32 (q : Rat) :=
    representable_int_of_natAbs_le_two_pow f32_wf (by decide) (by rw [f32_p]; omega)
  have hbits : fromBits32 (ofInt32 q).1 =
      (IEEEFloat.Spec.finite Format.binary32 .nearestEven (q : Rat) false).1 := by
    unfold ofInt32 constsF32
    have h1 := congrArg Prod.fst (X86Float.Fast.ofIntU_eq good_f32 .nearestEven q)
    rw [IEEEFloat.Ref.ofInt_eq_spec, SSE.ofInt_eq_finite] at h1
    apply BitVec.eq_of_toNat_eq
    have htn := congrArg BitVec.toNat h1; rw [BitVec.toNat_ofNat] at htn
    have hw : 2 ^ Format.binary32.width = 2 ^ 32 := rfl; rw [hw] at htn
    change ((X86Float.Fast.ofIntU Format.binary32 (IEEEFloat.Fast.Consts.of Format.binary32)
        .nearestEven q).1.toUInt32).toNat = _
    rw [UInt64.toNat_toUInt32]; exact htn
  unfold isFiniteF32 ratOf; rw [hbits]; unfold IEEEFloat.Spec.finite
  by_cases hq0 : (q : Rat) = 0
  · simp only [hq0, ↓reduceIte]; rw [decode_encode (zero_valid_f32 false)]
    exact ⟨rfl, by unfold Value.rat Value.zero Value.toRat? Value.sig Value.signRat; simp⟩
  · simp only [hq0, ↓reduceIte]
    obtain ⟨be, m, h1, h2, h3, -⟩ := round_of_representable f32_wf .nearestEven hrep hq0
    have hd : decode (roundBits Format.binary32 .nearestEven (q : Rat)).1 = .finite (decide ((q : Rat) < 0)) be m := by
      rw [roundBits_def]; dsimp only; rw [h1, decode_encode h2]
    exact ⟨by unfold Bits.isFinite; rw [hd]; rfl, by rw [hd]; unfold Value.rat; rw [← h1, h3]; rfl⟩

private theorem fma32v_zero_left {a b c : UInt32} (ha : isFiniteF32 a) (hb : isFiniteF32 b) (hc : isFiniteF32 c)
    (ha0 : ratOf a = 0) (hcnz : ratOf c ≠ 0) :
    isFiniteF32 (fma32v a b c) ∧ ratOf (fma32v a b c) = ratOf c := by
  have hrep : Representable Format.binary32 (ratOf c) := by
    have hfin : (decode (fromBits32 c)).isFinite = true := hc
    cases hd : decode (fromBits32 c) with
    | nan _ _ => rw [hd] at hfin; simp [Value.isFinite] at hfin
    | inf _ => rw [hd] at hfin; simp [Value.isFinite] at hfin
    | finite s be m =>
      unfold ratOf; rw [hd]; exact ⟨.finite s be m, hd ▸ decode_valid (fromBits32 c), rfl⟩
  unfold isFiniteF32 ratOf; rw [fromBits32_fma32v, SSE.fma_finite ha hb hc]
  have hval : (decode (fromBits32 a)).rat * (decode (fromBits32 b)).rat + (decode (fromBits32 c)).rat = ratOf c := by
    change ratOf a * ratOf b + ratOf c = ratOf c; rw [ha0]; grind
  rw [hval]; unfold IEEEFloat.Spec.finite; simp only [hcnz, ↓reduceIte]
  obtain ⟨be, m, h1, h2, h3, -⟩ := round_of_representable f32_wf .nearestEven hrep hcnz
  have hd : decode (roundBits Format.binary32 .nearestEven (ratOf c)).1 = .finite (decide (ratOf c < 0)) be m := by
    rw [roundBits_def]; dsimp only; rw [h1, decode_encode h2]
  exact ⟨by unfold Bits.isFinite; rw [hd]; rfl, by rw [hd]; unfold Value.rat; rw [← h1, h3]; rfl⟩

private theorem rintfToInt_neg_spec {y : UInt32} (hy : isFiniteF32 y)
    (hLo : -(156 : Rat) ≤ ratOf y) (hNeg : ratOf y < 0) :
    let shifted := add32v y 0xBF00_0000
    let kf := rintfToInt y
    isFiniteF32 shifted ∧ -(157 : Rat) ≤ ratOf shifted ∧ ratOf shifted ≤ -(2 : Rat) ^ (-1 : Int) ∧
    (ratOf shifted - (ratOf y - (2 : Rat) ^ (-1 : Int))).abs ≤ (2 : Rat) ^ (-15 : Int) ∧
    (-157 : Int) ≤ kf ∧ kf ≤ 0 ∧ (kf : Rat) - 1 < ratOf shifted ∧ ratOf shifted ≤ (kf : Rat) := by
  have hySign : (fromBits32 y).sign = true := by
    cases hsb : (fromBits32 y).sign
    · exfalso; have hfin : (decode (fromBits32 y)).isFinite = true := hy
      have hds : decode (fromBits32 y) = decodeFields (fromBits32 y) := by rw [IEEEFloat.decode_eq_decodeFields]
      cases hd : decode (fromBits32 y) with
      | nan _ _ => rw [hd] at hfin; simp [Value.isFinite] at hfin
      | inf _ => rw [hd] at hfin; simp [Value.isFinite] at hfin
      | finite s be m =>
        have hs0 : s = false := by
          rw [hd] at hds; unfold decodeFields at hds; rw [hsb] at hds
          split at hds
          · split at hds <;> cases hds
          · cases hds; rfl
        subst hs0; unfold ratOf at hNeg; rw [hd] at hNeg
        unfold Value.rat Value.toRat? Value.signRat at hNeg
        have hnn := Rat.mul_nonneg (Rat.natCast_nonneg (a := (Value.finite false be m : Value Format.binary32).sig))
          (RatPow.two_zpow_nonneg (Value.finite false be m : Value Format.binary32).qexp)
        simp only [Option.getD_some, Bool.false_eq_true, ↓reduceIte, Rat.one_mul] at hNeg; grind
    · rfl
  have hbias : (0x3F00_0000 : UInt32) ||| (y &&& 0x8000_0000) = 0xBF00_0000 := by
    rw [sign_mask_eq_ite_sign, hySign]; decide
  have hNhFin : isFiniteF32 0xBF00_0000 := by decide
  have hSh := add32v_interval hy hNhFin
    (Grid.onGrid_neg.mpr (onGrid_nat_le_pow24 (n := 157) (by decide)))
    (Grid.onGrid_neg.mpr (onGrid_two_zpow (-1) (by omega)))
    (by rw [Rat.abs_neg]; exact nat_abs_le_pow127 (n := 157) (by decide)) (neg_zpow_abs_le_pow127 (by omega))
    (by rw [ratOf_negHalf_eq]; have : (2 : Rat) ^ (-1 : Int) ≤ (2 : Rat) ^ (0 : Int) := RatPow.two_zpow_le_iff.mpr (by omega); grind)
    (by rw [ratOf_negHalf_eq]; grind)
  have hShErr := add32v_err_le (E := 8) (by omega) (by omega) hy hNhFin (by
    rw [ratOf_negHalf_eq, rat_abs_le_iff]
    have h256 : ((256 : Nat) : Rat) = (2 : Rat) ^ (8 : Int) := RatPow.natCast_two_pow 8
    have h1 : (2 : Rat) ^ (-1 : Int) ≤ (2 : Rat) ^ (0 : Int) := RatPow.two_zpow_le_iff.mpr (by omega)
    have h0 : (0 : Rat) ≤ (2 : Rat) ^ (-1 : Int) := RatPow.two_zpow_nonneg _
    grind)
  rw [ratOf_negHalf_eq] at hShErr
  let shifted := add32v y 0xBF00_0000
  let t := IEEEFloat.Spec.truncate Format.binary32 (decode (fromBits32 shifted))
  have htBounds : (t : Rat) - 1 < ratOf shifted ∧ ratOf shifted ≤ (t : Rat) := by
    have hfin : (decode (fromBits32 shifted)).isFinite = true := hSh.1
    have hshNeg : ratOf shifted ≤ 0 := Rat.le_trans hSh.2.2 (by have := RatPow.two_zpow_nonneg (-1 : Int); grind)
    unfold t IEEEFloat.Spec.truncate
    cases hds : decode (fromBits32 shifted) with
    | nan _ _ => rw [hds] at hfin; simp [Value.isFinite] at hfin
    | inf _ => rw [hds] at hfin; simp [Value.isFinite] at hfin
    | finite s be m =>
      have hreq : (Value.finite s be m : Value Format.binary32).rat = ratOf shifted := by unfold ratOf; rw [hds]
      cases s
      · simp only [Value.sign, Bool.false_eq_true, ↓reduceIte, hreq]
        have hnn : 0 ≤ ratOf shifted := by
          unfold ratOf; rw [hds]; unfold Value.rat Value.toRat? Value.signRat
          simp only [Option.getD_some, Bool.false_eq_true, ↓reduceIte, Rat.one_mul]
          exact Rat.mul_nonneg (Rat.natCast_nonneg (a := (Value.finite false be m : Value Format.binary32).sig))
            (RatPow.two_zpow_nonneg _)
        have h0 : ratOf shifted = 0 := by grind
        rw [h0]; have hf0 : (0 : Rat).floor = 0 := rfl; rw [hf0]; grind
      · simp only [Value.sign, ↓reduceIte, hreq, Rat.intCast_neg]
        have h1 := Rat.floor_le (-ratOf shifted); have h2 := Rat.lt_floor_add_one (-ratOf shifted); grind
  have htRange : (-157 : Int) ≤ t ∧ t ≤ 0 := by
    have hlo' : (-157 : Int) ≤ t := by
      have h1 : ((-157 : Int) : Rat) < ((t + 1 : Int) : Rat) := by rw [Rat.intCast_add]; grind
      have hlt : (-157 : Int) < t + 1 := Rat.intCast_lt_intCast.mp h1; omega
    have hhi' : t ≤ 0 := by
      have h1 : ((t - 1 : Int) : Rat) < ((0 : Int) : Rat) := by
        rw [Rat.intCast_sub]; have := RatPow.two_zpow_pos (-1 : Int); grind
      have hlt : t - 1 < 0 := Rat.intCast_lt_intCast.mp h1; omega
    exact ⟨hlo', hhi'⟩
  have hToInt : IEEEFloat.Spec.toInt? Format.binary32 (-(2 ^ 63 : Int)) (2 ^ 63 - 1) (fromBits32 shifted) = some t := by
    unfold IEEEFloat.Spec.toInt?
    have hfin : (decode (fromBits32 shifted)).isFinite = true := hSh.1
    cases hd : decode (fromBits32 shifted) with
    | inf _ => rw [hd] at hfin; simp [Value.isFinite] at hfin
    | nan _ _ => rw [hd] at hfin; simp [Value.isFinite] at hfin
    | finite s be m =>
      have htEq : IEEEFloat.Spec.truncate Format.binary32 (Value.finite s be m) = t := by simp [t, hd]
      rw [htEq]; simp only [show -(2 ^ 63 : Int) ≤ t ∧ t ≤ 2 ^ 63 - 1 by omega, and_self, ↓reduceIte]
  have hcvtt := (toInt64Exact32_in_range (fromBits32 shifted) t hToInt).1
  simp only [toBits32_fromBits32] at hcvtt
  have hkfEq : rintfToInt y = t := by
    rw [rintfToInt_def_eq, hbias]; change (toInt64Exact32 shifted).1.toBitVec.toInt = t; rw [hcvtt]
    have hbv : (BitVec.ofInt 64 t).toNat.toUInt64.toBitVec = BitVec.ofInt 64 t := by
      apply BitVec.eq_of_toNat_eq; change (BitVec.ofInt 64 t).toNat % 2 ^ 64 = (BitVec.ofInt 64 t).toNat
      exact Nat.mod_eq_of_lt (BitVec.ofInt 64 t).isLt
    rw [hbv, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  refine ⟨hSh.1, hSh.2.1, hSh.2.2, ?_, hkfEq ▸ htRange.1, hkfEq ▸ htRange.2, hkfEq ▸ htBounds.1, hkfEq ▸ htBounds.2⟩
  rwa [show ratOf y + -(2 : Rat) ^ (-1 : Int) = ratOf y - (2 : Rat) ^ (-1 : Int) by grind] at hShErr

private theorem expf_poly_bounds {r : UInt32} (hr : isFiniteF32 r)
    (hLo : -(2 : Rat) ^ (-1 : Int) ≤ ratOf r) (hHi : ratOf r ≤ (2 : Rat) ^ (-1 : Int)) :
    let p2 := fma32v r (fma32v r (fma32v r (fma32v r (fma32v r 0x3950_0D01 0x3AB6_0B61) 0x3C08_8889) 0x3D2A_AAAB) 0x3E2A_AAAB) 0x3F00_0000
    let r2 := mul32v r r
    let add1r := add32v 0x3F80_0000 r
    let er := fma32v r2 p2 add1r
    isFiniteF32 p2 ∧ (2 : Rat) ^ (-2 : Int) ≤ ratOf p2 ∧ ratOf p2 ≤ (3 : Rat) * (2 : Rat) ^ (-2 : Int) ∧
    isFiniteF32 r2 ∧ 0 ≤ ratOf r2 ∧ ratOf r2 ≤ (2 : Rat) ^ (-2 : Int) ∧
    isFiniteF32 add1r ∧ (2 : Rat) ^ (-1 : Int) ≤ ratOf add1r ∧ ratOf add1r ≤ (3 : Rat) * (2 : Rat) ^ (-1 : Int) ∧
    isFiniteF32 er ∧ 0 ≤ ratOf er ∧ ratOf er ≤ 2 := by
  have hStep : ∀ {p c : UInt32} {kp kc kout : Int},
      isFiniteF32 p → isFiniteF32 c → 0 ≤ ratOf p → ratOf p ≤ (2 : Rat) ^ kp →
      (2 : Rat) ^ kc ≤ ratOf c → ratOf c ≤ (2 : Rat) ^ (kc + 1) →
      kp - 1 ≤ kc → kc + 2 ≤ kout → -149 ≤ kout → kout ≤ 127 →
      isFiniteF32 (fma32v r p c) ∧ 0 ≤ ratOf (fma32v r p c) ∧ ratOf (fma32v r p c) ≤ (2 : Rat) ^ kout := by
    intro p c kp kc kout hp hc hp0 hpk hclo hchi h1 h2 hlo' hhi'
    have hmulLo : -(2 : Rat) ^ (kp - 1) ≤ ratOf r * ratOf p := by
      have h1' := Rat.mul_le_mul_of_nonneg_right hLo hp0
      have h2' := Rat.mul_le_mul_of_nonneg_left hpk (RatPow.two_zpow_nonneg (-1 : Int))
      rw [two_zpow_mul] at h2'; grind
    have hmulHi : ratOf r * ratOf p ≤ (2 : Rat) ^ (kp - 1) := by
      have h1' := Rat.mul_le_mul_of_nonneg_right hHi hp0
      have h2' := Rat.mul_le_mul_of_nonneg_left hpk (RatPow.two_zpow_nonneg (-1 : Int))
      rw [two_zpow_mul] at h2'; grind
    have hsum : (2 : Rat) ^ kc + (2 : Rat) ^ (kc + 1) ≤ (2 : Rat) ^ (kc + 2) := by
      have h1' : (2 : Rat) ^ (kc + 1) = 2 * (2 : Rat) ^ kc := by rw [two_mul_zpow]; congr 1; omega
      have h2' : (2 : Rat) ^ (kc + 2) = 2 * (2 : Rat) ^ (kc + 1) := by rw [two_mul_zpow]; congr 1; omega
      have := RatPow.two_zpow_nonneg kc; grind
    have hle1 := RatPow.two_zpow_le_iff.mpr h1; have hle2 := RatPow.two_zpow_le_iff.mpr h2
    exact fma32v_interval hr hp hc Grid.onGrid_zero (onGrid_two_zpow kout hlo')
      zero_abs_le_pow127 (zpow_abs_le_pow127 hhi') (by grind) (by grind)
  have hc7 := ratOf_pos_normal_bounds (u := 0x3950_0D01) (be := 114) (m := 5246209) (by decide) (by omega) (by decide)
  have hc6 := ratOf_pos_normal_bounds (u := 0x3AB6_0B61) (be := 117) (m := 3541857) (by decide) (by omega) (by decide)
  have hc5 := ratOf_pos_normal_bounds (u := 0x3C08_8889) (be := 120) (m := 559241) (by decide) (by omega) (by decide)
  have hc4 := ratOf_pos_normal_bounds (u := 0x3D2A_AAAB) (be := 122) (m := 2796203) (by decide) (by omega) (by decide)
  have hc3 := ratOf_pos_normal_bounds (u := 0x3E2A_AAAB) (be := 124) (m := 2796203) (by decide) (by omega) (by decide)
  have hc2 : isFiniteF32 0x3F00_0000 ∧ ratOf 0x3F00_0000 = (2 : Rat) ^ (-1 : Int) := by
    have ⟨hf, h⟩ := ratOf_f32_normal (u := 0x3F00_0000) (s := false) (be := 126) (m := 0) (by decide) (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte, Rat.one_mul, Nat.add_zero] at h
    rw [RatPow.natCast_two_pow 23, two_zpow_mul] at h; exact ⟨hf, h⟩
  have hp6 := hStep hc7.1 hc6.1 (Rat.le_trans (RatPow.two_zpow_nonneg _) hc7.2.1) hc7.2.2 hc6.2.1 hc6.2.2 (kout := -8) (by omega) (by omega) (by omega) (by omega)
  have hp5 := hStep hp6.1 hc5.1 hp6.2.1 hp6.2.2 hc5.2.1 hc5.2.2 (kout := -5) (by omega) (by omega) (by omega) (by omega)
  have hp4 := hStep hp5.1 hc4.1 hp5.2.1 hp5.2.2 hc4.2.1 hc4.2.2 (kout := -3) (by omega) (by omega) (by omega) (by omega)
  have hp3 := hStep hp4.1 hc3.1 hp4.2.1 hp4.2.2 hc3.2.1 hc3.2.2 (kout := -1) (by omega) (by omega) (by omega) (by omega)
  have hhalf : (2 : Rat) ^ (-1 : Int) = 2 * (2 : Rat) ^ (-2 : Int) := by rw [two_mul_zpow]; rfl
  have h1half : (1 : Rat) = 2 * (2 : Rat) ^ (-1 : Int) := by rw [two_mul_zpow]; rfl
  have h3m : ∀ k : Int, k ≤ 125 → ((3 : Rat) * (2 : Rat) ^ k).abs ≤ (2 : Rat) ^ (127 : Int) := fun k hk => by
    rw [Rat.abs_of_nonneg (Rat.mul_nonneg (by decide) (RatPow.two_zpow_nonneg k))]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (by decide : (3 : Rat) ≤ 4) (RatPow.two_zpow_nonneg k))
      (by rw [show (4 : Rat) = (2 : Rat) ^ (2 : Int) from rfl, two_zpow_mul]; exact RatPow.two_zpow_le_iff.mpr (by omega))
  have hp2 := fma32v_interval hr hp3.1 hc2.1 (onGrid_two_zpow (-2) (by omega))
    (onGrid_natMul_zpow 3 (-2) (by decide) (by omega)) (zpow_abs_le_pow127 (by omega)) (h3m (-2) (by omega))
    (by rw [hc2.2]; have := Rat.mul_le_mul_of_nonneg_right hLo hp3.2.1
        have h2 := Rat.mul_le_mul_of_nonneg_left hp3.2.2 (RatPow.two_zpow_nonneg (-1 : Int)); rw [two_zpow_mul] at h2; grind)
    (by rw [hc2.2]; have := Rat.mul_le_mul_of_nonneg_right hHi hp3.2.1
        have h2 := Rat.mul_le_mul_of_nonneg_left hp3.2.2 (RatPow.two_zpow_nonneg (-1 : Int)); rw [two_zpow_mul] at h2; grind)
  have hr2 := mul32v_interval hr hr Grid.onGrid_zero (onGrid_two_zpow (-2) (by omega))
    zero_abs_le_pow127 (zpow_abs_le_pow127 (by omega))
    (by by_cases h0 : 0 ≤ ratOf r
        · exact Rat.mul_nonneg h0 h0
        · have h := Rat.mul_nonneg (show 0 ≤ -ratOf r by grind) (show 0 ≤ -ratOf r by grind)
          rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h)
    (by have habs : (ratOf r).abs ≤ (2 : Rat) ^ (-1 : Int) := rat_abs_le_iff.mpr ⟨hLo, hHi⟩
        have hm := rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg habs habs
        rw [← rat_abs_mul, two_zpow_mul] at hm; exact (rat_abs_le_iff.mp hm).2)
  have h1Fin : isFiniteF32 0x3F80_0000 := by decide
  have hadd1 := add32v_interval h1Fin hr (onGrid_two_zpow (-1) (by omega))
    (onGrid_natMul_zpow 3 (-1) (by decide) (by omega)) (zpow_abs_le_pow127 (by omega)) (h3m (-1) (by omega))
    (by rw [ratOf_one_eq]; grind) (by rw [ratOf_one_eq]; grind)
  have her := fma32v_interval hr2.1 hp2.1 hadd1.1 Grid.onGrid_zero (onGrid_two_zpow 1 (by omega))
    zero_abs_le_pow127 (zpow_abs_le_pow127 (by omega))
    (by have := Rat.mul_nonneg hr2.2.1 (Rat.le_trans (RatPow.two_zpow_nonneg _) hp2.2.1)
        have := RatPow.two_zpow_nonneg (-1 : Int); grind)
    (by have hm := rat_mul_le_mul_nonneg hr2.2.1 (Rat.le_trans (RatPow.two_zpow_nonneg _) hp2.2.1) hr2.2.2 hp2.2.2
        have hq4 : (2 : Rat) ^ (-2 : Int) * (2 : Rat) ^ (-2 : Int) = (2 : Rat) ^ (-4 : Int) := two_zpow_mul _ _
        have hqle : (2 : Rat) ^ (-4 : Int) ≤ (2 : Rat) ^ (-3 : Int) := RatPow.two_zpow_le_iff.mpr (by omega)
        have h8 : 4 * (2 : Rat) ^ (-3 : Int) = (2 : Rat) ^ (-1 : Int) := by
          rw [show (4 : Rat) = (2 : Rat) ^ (2 : Int) from rfl, two_zpow_mul]; rfl
        have hnn := RatPow.two_zpow_nonneg (-3 : Int)
        have hmul3 : (2 : Rat) ^ (-2 : Int) * ((3 : Rat) * (2 : Rat) ^ (-2 : Int)) = 3 * (2 : Rat) ^ (-4 : Int) := by
          rw [← hq4]; grind
        grind)
  exact ⟨hp2.1, hp2.2.1, hp2.2.2, hr2.1, hr2.2.1, hr2.2.2, hadd1.1, hadd1.2.1, hadd1.2.2, her.1, her.2.1, her.2.2⟩

private theorem rmag_le_one_of_lt_mid {q : Rat} (h1 : 1 < q) (h2 : q < 1 + (2 : Rat) ^ (-24 : Int)) :
    Grid.rmag Format.binary32 .nearestEven false q = 1 := by
  have hqpos : 0 < q := by grind
  have hfl : floorLog2 q = 0 := by
    have h0 := (floorLog2_spec hqpos).1; have h1' := (floorLog2_spec hqpos).2
    have hlt2 : q < (2 : Rat) ^ (1 : Int) := by have := RatPow.two_zpow_le_iff.mpr (show (-24 : Int) ≤ 0 by omega); grind
    have hge0 : 0 ≤ floorLog2 q := by
      false_or_by_contra; have := RatPow.two_zpow_le_iff.mpr (show floorLog2 q + 1 ≤ 0 by omega); grind
    have hle0 : floorLog2 q ≤ 0 := by
      false_or_by_contra; have := RatPow.two_zpow_le_iff.mpr (show 1 ≤ floorLog2 q by omega); grind
    omega
  have hcellQ : Grid.cellQ Format.binary32 q = -23 := by unfold Grid.cellQ Format.quantumExp; rw [hfl, f32_fracBits]; rfl
  have hloGe : 1 ≤ Grid.lo Format.binary32 q := Grid.le_lo f32_wf hqpos (onGrid_two_zpow 0 (by omega)) (Rat.le_of_lt h1)
  have hloLe : Grid.lo Format.binary32 q ≤ 1 := by
    have h1p : (1 : Rat) + (2 : Rat) ^ (-23 : Int) = ((2 ^ 23 + 1 : Nat) : Rat) * (2 : Rat) ^ (-23 : Int) := by
      rw [Rat.natCast_add, Rat.add_mul, RatPow.natCast_two_pow 23, two_zpow_mul]; simp
    have hhiLe := Grid.hi_le f32_wf hqpos (h1p ▸ onGrid_natMul_zpow (2 ^ 23 + 1) (-23) (by decide) (by omega))
      (by have := RatPow.two_zpow_lt_iff.mpr (show (-24 : Int) < -23 by omega); grind)
    have hsub := Grid.hi_sub_lo (f := Format.binary32) (x := q); rw [hcellQ] at hsub; grind
  have hloEq : Grid.lo Format.binary32 q = 1 := Rat.le_antisymm hloLe hloGe
  have hhiEq : Grid.hi Format.binary32 q = 1 + (2 : Rat) ^ (-23 : Int) := by
    have hsub := Grid.hi_sub_lo (f := Format.binary32) (x := q); rw [hcellQ, hloEq] at hsub; grind
  rw [Grid.rmag_nearestEven, hloEq, hhiEq]
  have hcmp : q - 1 < 1 + (2 : Rat) ^ (-23 : Int) - q := by
    have h2' : (2 : Rat) ^ (-23 : Int) = 2 * (2 : Rat) ^ (-24 : Int) := by rw [two_mul_zpow]; rfl
    grind
  simp [hcmp]

private theorem rmag_le_prev_one_of_lt_mid {q : Rat}
    (h1 : (2 : Rat) ^ (-1 : Int) < q) (h2 : q < 1 - (2 : Rat) ^ (-25 : Int)) :
    Grid.rmag Format.binary32 .nearestEven false q ≤ 1 - (2 : Rat) ^ (-24 : Int) := by
  have hqpos : 0 < q := by have := RatPow.two_zpow_pos (-1 : Int); grind
  have hprevEq : (1 : Rat) - (2 : Rat) ^ (-24 : Int) = ((2 ^ 24 - 1 : Nat) : Rat) * (2 : Rat) ^ (-24 : Int) := by
    have hcast : ((2 ^ 24 - 1 : Nat) : Rat) + 1 = ((2 ^ 24 : Nat) : Rat) := by
      rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add]
    have hpow : ((2 ^ 24 : Nat) : Rat) * (2 : Rat) ^ (-24 : Int) = 1 := by rw [RatPow.natCast_two_pow 24, two_zpow_mul]; rfl
    grind
  have hprevG : OnGrid Format.binary32 (1 - (2 : Rat) ^ (-24 : Int)) :=
    hprevEq ▸ onGrid_natMul_zpow (2 ^ 24 - 1) (-24) (by decide) (by omega)
  by_cases hle : q ≤ 1 - (2 : Rat) ^ (-24 : Int)
  · exact rmag_le_of_onGrid hprevG hqpos hle .nearestEven false
  · have hfl : floorLog2 q = -1 := by
      have h0 := (floorLog2_spec hqpos).1; have h1' := (floorLog2_spec hqpos).2
      have hlt1 : q < (2 : Rat) ^ (0 : Int) := by have := RatPow.two_zpow_pos (-25 : Int); grind
      have hge : -1 ≤ floorLog2 q := by
        false_or_by_contra; have := RatPow.two_zpow_le_iff.mpr (show floorLog2 q + 1 ≤ -1 by omega); grind
      have hle' : floorLog2 q ≤ -1 := by
        false_or_by_contra; have := RatPow.two_zpow_le_iff.mpr (show 0 ≤ floorLog2 q by omega); grind
      omega
    have hcellQ : Grid.cellQ Format.binary32 q = -24 := by unfold Grid.cellQ Format.quantumExp; rw [hfl, f32_fracBits]; rfl
    have hloGe := Grid.le_lo f32_wf hqpos hprevG (by grind)
    have hhiLe := Grid.hi_le f32_wf hqpos (onGrid_two_zpow 0 (by omega)) (by have := RatPow.two_zpow_pos (-25 : Int); grind)
    have hsub := Grid.hi_sub_lo (f := Format.binary32) (x := q); rw [hcellQ] at hsub
    have hloEq : Grid.lo Format.binary32 q = 1 - (2 : Rat) ^ (-24 : Int) := by grind
    have hhiEq : Grid.hi Format.binary32 q = 1 := by grind
    rw [Grid.rmag_nearestEven, hloEq, hhiEq]
    have hcmp : q - (1 - (2 : Rat) ^ (-24 : Int)) < 1 - q := by
      have h2' : (2 : Rat) ^ (-24 : Int) = 2 * (2 : Rat) ^ (-25 : Int) := by rw [two_mul_zpow]; rfl
      grind
    simp [hcmp]

private theorem expf_kf0_er_bounds {r : UInt32} (hr : isFiniteF32 r)
    (hGtHalf : -(2 : Rat) ^ (-1 : Int) < ratOf r) (hNeg : ratOf r < 0) :
    let p2 := fma32v r (fma32v r (fma32v r (fma32v r (fma32v r 0x3950_0D01 0x3AB6_0B61) 0x3C08_8889) 0x3D2A_AAAB) 0x3E2A_AAAB) 0x3F00_0000
    let er := fma32v (mul32v r r) p2 (add32v 0x3F80_0000 r)
    isFiniteF32 (ldexpf er 0) ∧ 0 ≤ ratOf (ldexpf er 0) ∧ ratOf (ldexpf er 0) ≤ 1 := by
  have hrLo : -(2 : Rat) ^ (-1 : Int) ≤ ratOf r := Rat.le_of_lt hGtHalf
  have hrHi : ratOf r ≤ (2 : Rat) ^ (-1 : Int) := by have := RatPow.two_zpow_nonneg (-1 : Int); grind
  have hP := expf_poly_bounds hr hrLo hrHi; dsimp only at hP
  let p2 := fma32v r (fma32v r (fma32v r (fma32v r (fma32v r 0x3950_0D01 0x3AB6_0B61) 0x3C08_8889) 0x3D2A_AAAB) 0x3E2A_AAAB) 0x3F00_0000
  let r2 := mul32v r r; let add1r := add32v 0x3F80_0000 r; let er := fma32v r2 p2 add1r
  have herLe1 : ratOf er ≤ 1 := by
    by_cases hc1 : ratOf r ≤ -(2 : Rat) ^ (-22 : Int)
    · have hrrPos : (2 : Rat) ^ (-126 : Int) ≤ ratOf r * ratOf r := by
        have h1 := rat_mul_le_mul_nonneg (RatPow.two_zpow_nonneg (-22 : Int)) (RatPow.two_zpow_nonneg (-22 : Int))
          (by grind : (2 : Rat) ^ (-22 : Int) ≤ -ratOf r) (by grind : (2 : Rat) ^ (-22 : Int) ≤ -ratOf r)
        rw [two_zpow_mul, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h1
        exact Rat.le_trans (RatPow.two_zpow_le_iff.mpr (by omega : (-126 : Int) ≤ -22 + -22)) h1
      have hrrLe1 : ratOf r * ratOf r ≤ (2 : Rat) ^ (-2 : Int) := by
        have h1 := rat_mul_le_mul_nonneg (by grind : 0 ≤ -ratOf r) (by grind : 0 ≤ -ratOf r)
          (by grind : -ratOf r ≤ (2 : Rat) ^ (-1 : Int)) (by grind : -ratOf r ≤ (2 : Rat) ^ (-1 : Int))
        rw [two_zpow_mul, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h1; exact h1
      have hrrPos' : 0 < ratOf r * ratOf r := by have := RatPow.two_zpow_pos (-126 : Int); grind
      have hr2Rmag : ratOf r2 ≤ ratOf r * ratOf r * (1 + (2 : Rat) ^ (-23 : Int)) := by
        have hfl : (-126 : Int) ≤ floorLog2 (ratOf r * ratOf r) := by
          have := (floorLog2_spec hrrPos').2
          false_or_by_contra; have := RatPow.two_zpow_le_iff.mpr (show floorLog2 (ratOf r * ratOf r) + 1 ≤ -126 by omega); grind
        have hcell : Grid.cellQ Format.binary32 (ratOf r * ratOf r) = floorLog2 (ratOf r * ratOf r) - 23 := by
          unfold Grid.cellQ Format.quantumExp; rw [f32_fracBits]; have : Format.binary32.emin = -126 := rfl; rw [this]; omega
        have h2cell : (2 : Rat) ^ Grid.cellQ Format.binary32 (ratOf r * ratOf r) ≤
            ratOf r * ratOf r * (2 : Rat) ^ (-23 : Int) := by
          rw [hcell, show floorLog2 (ratOf r * ratOf r) - 23 = floorLog2 (ratOf r * ratOf r) + (-23 : Int) by omega, ← two_zpow_mul]
          exact Rat.mul_le_mul_of_nonneg_right (floorLog2_spec hrrPos').1 (RatPow.two_zpow_nonneg _)
        have hrm : Grid.rmag Format.binary32 .nearestEven false (ratOf r * ratOf r) ≤
            ratOf r * ratOf r * (1 + (2 : Rat) ^ (-23 : Int)) := by
          have hlo := Grid.lo_le (f := Format.binary32) hrrPos'
          have hsub := Grid.hi_sub_lo (f := Format.binary32) (x := ratOf r * ratOf r)
          rcases Grid.rmag_eq_lo_or_hi (f := Format.binary32) (x := ratOf r * ratOf r) .nearestEven false with h | h <;> (rw [h]; grind)
        have hrmMax : Grid.rmag Format.binary32 .nearestEven false (ratOf r * ratOf r) ≤ Format.binary32.maxFiniteRat :=
          Rat.le_trans (rmag_le_of_onGrid (onGrid_two_zpow (-2) (by omega)) hrrPos' hrrLe1 .nearestEven false)
            (Rat.le_trans (RatPow.two_zpow_le_iff.mpr (by omega)) f32_maxFiniteRat_ge_pow127)
        unfold ratOf; rw [show r2 = mul32v r r from rfl, fromBits32_mul32v, SSE.mul_finite hr hr]
        exact (spec_finite_pos_rat hrrPos' hrmMax _).2 ▸ hrm
      have hr2Le : ratOf r2 ≤ (-ratOf r) * (3 : Rat) / 5 := by
        have hrrHalf : ratOf r * ratOf r ≤ (-ratOf r) * (2 : Rat) ^ (-1 : Int) := by
          have h := Rat.mul_le_mul_of_nonneg_left (by grind : -ratOf r ≤ (2 : Rat) ^ (-1 : Int)) (by grind : 0 ≤ -ratOf r)
          rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h
        have hfac : (2 : Rat) ^ (-1 : Int) * (1 + (2 : Rat) ^ (-23 : Int)) ≤ (3 : Rat) / 5 := by
          have h1 : (2 : Rat) ^ (-23 : Int) ≤ (2 : Rat) ^ (-4 : Int) := RatPow.two_zpow_le_iff.mpr (by omega)
          have h16 : (16 : Rat) * (2 : Rat) ^ (-4 : Int) = 1 := by rw [show (16 : Rat) = (2 : Rat) ^ (4 : Int) from rfl, two_zpow_mul]; rfl
          have h2 : (2 : Rat) * (2 : Rat) ^ (-1 : Int) = 1 := by rw [two_mul_zpow]; rfl
          grind
        have h1 := Rat.mul_le_mul_of_nonneg_left hfac (by grind : 0 ≤ -ratOf r)
        have h2 := Rat.mul_le_mul_of_nonneg_right hrrHalf (by have := RatPow.two_zpow_nonneg (-23 : Int); grind : 0 ≤ 1 + (2 : Rat) ^ (-23 : Int))
        grind
      have haddErr := add32v_err_le (E := 0) (by omega) (by omega) (show isFiniteF32 0x3F80_0000 by decide) hr (by
        rw [ratOf_one_eq, rat_abs_le_iff]; have h2 : (2 : Rat) * (2 : Rat) ^ (-1 : Int) = 1 := by rw [two_mul_zpow]; rfl
        grind)
      rw [ratOf_one_eq] at haddErr
      have hqLe1 : ratOf r2 * ratOf p2 + ratOf add1r ≤ 1 := by
        have hm := rat_mul_le_mul_nonneg hP.2.2.2.2.1 (Rat.le_trans (RatPow.two_zpow_nonneg _) hP.2.1) hr2Le hP.2.2.1
        have h4 : (4 : Rat) * (2 : Rat) ^ (-2 : Int) = 1 := by rw [show (4 : Rat) = (2 : Rat) ^ (2 : Int) from rfl, two_zpow_mul]; rfl
        have h22 : (2 : Rat) ^ (-22 : Int) = 2 * (2 : Rat) ^ (-23 : Int) := by rw [two_mul_zpow]; rfl
        have h23 : (0 : Rat) < (2 : Rat) ^ (-23 : Int) := RatPow.two_zpow_pos _
        have herr := (rat_abs_le_iff.mp haddErr).2; grind
      exact (fma32v_interval hP.2.2.2.1 hP.1 hP.2.2.2.2.2.2.1 Grid.onGrid_zero (onGrid_two_zpow 0 (by omega))
        zero_abs_le_pow127 (zpow_abs_le_pow127 (by omega))
        (by have := Rat.mul_nonneg hP.2.2.2.2.1 (Rat.le_trans (RatPow.two_zpow_nonneg _) hP.2.1)
            have := RatPow.two_zpow_nonneg (-1 : Int); grind) hqLe1).2.2
    · by_cases hc2 : ratOf r < -(2 : Rat) ^ (-25 : Int)
      · have hr2Le : ratOf r2 ≤ (2 : Rat) ^ (-44 : Int) :=
          (mul32v_interval hr hr Grid.onGrid_zero (onGrid_two_zpow (-44) (by omega))
            zero_abs_le_pow127 (zpow_abs_le_pow127 (by omega))
            (by have h := Rat.mul_nonneg (by grind : 0 ≤ -ratOf r) (by grind : 0 ≤ -ratOf r); rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h)
            (by have h := rat_mul_le_mul_nonneg (by grind : 0 ≤ -ratOf r) (by grind : 0 ≤ -ratOf r)
                  (by grind : -ratOf r ≤ (2 : Rat) ^ (-22 : Int)) (by grind : -ratOf r ≤ (2 : Rat) ^ (-22 : Int))
                rw [two_zpow_mul, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h; exact h)).2.2
        have haddLe : ratOf add1r ≤ 1 - (2 : Rat) ^ (-24 : Int) := by
          have h12 : (2 : Rat) ^ (-1 : Int) < 1 + ratOf r := by
            have := RatPow.two_zpow_lt_iff.mpr (show (-22 : Int) < -1 by omega)
            have : (1 : Rat) = 2 * (2 : Rat) ^ (-1 : Int) := by rw [two_mul_zpow]; rfl
            grind
          have hrm := rmag_le_prev_one_of_lt_mid h12 (by grind)
          have hrmMax : Grid.rmag Format.binary32 .nearestEven false (1 + ratOf r) ≤ Format.binary32.maxFiniteRat :=
            Rat.le_trans hrm (Rat.le_trans (by have := RatPow.two_zpow_nonneg (-24 : Int); grind : 1 - (2 : Rat) ^ (-24 : Int) ≤ (2 : Rat) ^ (0 : Int))
              (Rat.le_trans (RatPow.two_zpow_le_iff.mpr (by omega)) f32_maxFiniteRat_ge_pow127))
          unfold ratOf; rw [show add1r = add32v 0x3F80_0000 r from rfl, fromBits32_add32v,
            SSE.add_finite (show isFiniteF32 0x3F80_0000 by decide) hr]
          have hqVal : (decode (fromBits32 0x3F80_0000)).rat + (decode (fromBits32 r)).rat = 1 + ratOf r := by
            change ratOf 0x3F80_0000 + ratOf r = 1 + ratOf r; rw [ratOf_one_eq]
          rw [hqVal]; exact (spec_finite_pos_rat (by have := RatPow.two_zpow_pos (-1 : Int); grind) hrmMax _).2 ▸ hrm
        have hqLe1 : ratOf r2 * ratOf p2 + ratOf add1r ≤ 1 := by
          have h4 : (4 : Rat) * (2 : Rat) ^ (-2 : Int) = 1 := by rw [show (4 : Rat) = (2 : Rat) ^ (2 : Int) from rfl, two_zpow_mul]; rfl
          have hm := rat_mul_le_mul_nonneg hP.2.2.2.2.1 (Rat.le_trans (RatPow.two_zpow_nonneg _) hP.2.1)
            hr2Le (by have := RatPow.two_zpow_nonneg (-2 : Int); grind : ratOf p2 ≤ 1)
          have hlt := RatPow.two_zpow_lt_iff.mpr (show (-44 : Int) < -24 by omega); grind
        exact (fma32v_interval hP.2.2.2.1 hP.1 hP.2.2.2.2.2.2.1 Grid.onGrid_zero (onGrid_two_zpow 0 (by omega))
          zero_abs_le_pow127 (zpow_abs_le_pow127 (by omega))
          (by have := Rat.mul_nonneg hP.2.2.2.2.1 (Rat.le_trans (RatPow.two_zpow_nonneg _) hP.2.1)
              have := RatPow.two_zpow_nonneg (-1 : Int); grind) hqLe1).2.2
      · have hr2Le : ratOf r2 ≤ (2 : Rat) ^ (-50 : Int) :=
          (mul32v_interval hr hr Grid.onGrid_zero (onGrid_two_zpow (-50) (by omega))
            zero_abs_le_pow127 (zpow_abs_le_pow127 (by omega))
            (by have h := Rat.mul_nonneg (by grind : 0 ≤ -ratOf r) (by grind : 0 ≤ -ratOf r); rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h)
            (by have h := rat_mul_le_mul_nonneg (by grind : 0 ≤ -ratOf r) (by grind : 0 ≤ -ratOf r)
                  (by grind : -ratOf r ≤ (2 : Rat) ^ (-25 : Int)) (by grind : -ratOf r ≤ (2 : Rat) ^ (-25 : Int))
                rw [two_zpow_mul, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h; exact h)).2.2
        have haddLe1 : ratOf add1r ≤ 1 :=
          (add32v_interval (show isFiniteF32 0x3F80_0000 by decide) hr (onGrid_two_zpow (-1) (by omega))
            one_onGrid (zpow_abs_le_pow127 (k := -1) (by omega)) one_abs_le_pow127
            (by rw [ratOf_one_eq]; have h12 : (1 : Rat) = 2 * (2 : Rat) ^ (-1 : Int) := by
                  have h := two_mul_zpow (-1); rw [show (1 + -1 : Int) = 0 from rfl] at h; exact h.symm
                grind)
            (by rw [ratOf_one_eq]; grind)).2.2
        let q := ratOf r2 * ratOf p2 + ratOf add1r
        have hqLt : q < 1 + (2 : Rat) ^ (-24 : Int) := by
          have h4 : (4 : Rat) * (2 : Rat) ^ (-2 : Int) = 1 := by rw [show (4 : Rat) = (2 : Rat) ^ (2 : Int) from rfl, two_zpow_mul]; rfl
          have hm := rat_mul_le_mul_nonneg hP.2.2.2.2.1 (Rat.le_trans (RatPow.two_zpow_nonneg _) hP.2.1)
            hr2Le (by have := RatPow.two_zpow_nonneg (-2 : Int); grind : ratOf p2 ≤ 1)
          have hlt := RatPow.two_zpow_lt_iff.mpr (show (-50 : Int) < -24 by omega); grind
        by_cases hqLe1 : q ≤ 1
        · exact (fma32v_interval hP.2.2.2.1 hP.1 hP.2.2.2.2.2.2.1 Grid.onGrid_zero one_onGrid
            zero_abs_le_pow127 one_abs_le_pow127
            (by have := Rat.mul_nonneg hP.2.2.2.2.1 (Rat.le_trans (RatPow.two_zpow_nonneg _) hP.2.1)
                have := RatPow.two_zpow_nonneg (-1 : Int); grind) hqLe1).2.2
        · have hrm1 := rmag_le_one_of_lt_mid (by grind) hqLt
          have hrmMax : Grid.rmag Format.binary32 .nearestEven false q ≤ Format.binary32.maxFiniteRat :=
            hrm1 ▸ Rat.le_trans (RatPow.two_zpow_le_iff.mpr (by omega : (0 : Int) ≤ 127)) f32_maxFiniteRat_ge_pow127
          unfold ratOf; rw [show er = fma32v r2 p2 add1r from rfl, fromBits32_fma32v,
            SSE.fma_finite hP.2.2.2.1 hP.1 hP.2.2.2.2.2.2.1]
          exact ((spec_finite_pos_rat (by grind : 0 < q) hrmMax _).2.trans hrm1) ▸ Rat.le_refl
  dsimp only; rw [ldexpf_def_eq]
  simp only [show ¬ ((0 : Int) < -152) by omega, show ¬ ((0 : Int) > 127) by omega, show ¬ ((0 : Int) < -126) by omega, ↓reduceIte]
  have hp0 := pow2f_nonpos_exact (k := 0) (by omega)
  exact mul32v_interval hP.2.2.2.2.2.2.2.2.2.1 hp0.1 Grid.onGrid_zero one_onGrid
    zero_abs_le_pow127 one_abs_le_pow127 (Rat.mul_nonneg hP.2.2.2.2.2.2.2.2.2.2.1 hp0.2.1)
    (by have h := rat_mul_le_mul_nonneg hP.2.2.2.2.2.2.2.2.2.2.1 hp0.2.1 herLe1 hp0.2.2
        rwa [show (2 : Rat) ^ (0 : Int) = 1 from rfl, Rat.mul_one] at h)

/-- **Unconditional `expf` Non-Positive Bounds (`expf_nonpos_bounds`):**
For EVERY finite `F32` bit pattern `x` with `x ≤ 0`, `IxFP.Transcendental.expf x` is strictly
finite and satisfies **`0.0f ≤ expf x ≤ 1.0f`** (zero external assumptions!). -/
theorem expf_nonpos_bounds (x : UInt32) (hx : isFiniteF32 x) (hle : ratOf x ≤ 0) :
    isFiniteF32 (expf x) ∧ 0 ≤ ratOf (expf x) ∧ ratOf (expf x) ≤ 1 := by
  by_cases hz : ratOf x = 0
  · have hx0 : x = 0x0000_0000 ∨ x = 0x8000_0000 := by
      have hfin : (decode (fromBits32 x)).isFinite = true := hx
      cases hd : decode (fromBits32 x) with
      | nan _ _ => rw [hd] at hfin; simp [Value.isFinite] at hfin
      | inf _ => rw [hd] at hfin; simp [Value.isFinite] at hfin
      | finite s be m =>
        have hzero : be = 0 ∧ m = 0 := by
          unfold ratOf at hz; rw [hd] at hz; unfold Value.rat Value.toRat? Value.sig at hz
          simp only [Option.getD_some] at hz
          have hppos := RatPow.two_zpow_pos (Value.qexp (Value.finite s be m : Value Format.binary32))
          have hsig0 : (((if be = 0 then m else 2 ^ Format.binary32.fracBits + m) : Nat) : Rat) = 0 := by
            false_or_by_contra
            have hpos : (0 : Rat) < ((if be = 0 then m else 2 ^ Format.binary32.fracBits + m : Nat) : Rat) := by
              have := Rat.natCast_nonneg (a := if be = 0 then m else 2 ^ Format.binary32.fracBits + m); grind
            have hmpos := Rat.mul_pos hpos hppos
            cases s <;> (simp [Value.signRat] at hz; grind)
          have hnat0 : (if be = 0 then m else 2 ^ Format.binary32.fracBits + m) = 0 := by exact_mod_cast hsig0
          split at hnat0
          · exact ⟨‹be = 0›, hnat0⟩
          · have : 0 < 2 ^ Format.binary32.fracBits := Nat.two_pow_pos _; omega
        have henc : fromBits32 x = encode (Value.zero s : Value Format.binary32) := by
          rw [← encode_decode (fromBits32 x), hd, hzero.1, hzero.2]; rfl
        cases s
        · left; have h0 : encode (Value.zero false : Value Format.binary32) = fromBits32 0x0000_0000 := by decide
          rw [h0] at henc; exact congrArg toBits32 henc
        · right; have h0 : encode (Value.zero true : Value Format.binary32) = fromBits32 0x8000_0000 := by decide
          rw [h0] at henc; exact congrArg toBits32 henc
    rcases hx0 with rfl | rfl
    · rw [expf_zero_eq_one.1]; exact ⟨by decide, by rw [ratOf_one_eq]; decide, by rw [ratOf_one_eq]; exact Rat.le_refl⟩
    · rw [expf_zero_eq_one.2]; exact ⟨by decide, by rw [ratOf_one_eq]; decide, by rw [ratOf_one_eq]; exact Rat.le_refl⟩
  · have hxNeg : ratOf x < 0 := by grind
    rw [expf_def_eq]
    have hnotNaN : ¬ ((x &&& 0x7FFF_FFFF) > 0x7F80_0000) := fun h => by
      have := (abs_gt_inf_iff_isNaN x).mp h; rw [Bits.isNaN_eq_false_of_isFinite hx] at this; cases this
    simp only [hnotNaN, ↓reduceIte]
    by_cases hltLo : (cmp32 x 0xC2CF_F1B5 == .lt) = true
    · simp only [hltLo, ↓reduceIte]
      exact ⟨by decide, by rw [ratOf_zero_eq]; exact Rat.le_refl, by rw [ratOf_zero_eq]; decide⟩
    · simp only [hltLo, Bool.false_eq_true, ↓reduceIte]
      have hcmpRat : ∀ (u : UInt32), isFiniteF32 u →
          cmp32 x u = if ratOf x < ratOf u then .lt else if ratOf u < ratOf x then .gt else .eq := fun u hu => by
        have hc : cmp32 x u = IEEEFloat.Spec.cmp Format.binary32 (fromBits32 x) (fromBits32 u) := by
          simpa [toBits32_fromBits32] using cmp32_eq_spec (fromBits32 x) (fromBits32 u)
        rw [hc]; unfold IEEEFloat.Spec.cmp
        have hx' : (decode (fromBits32 x)).isFinite = true := hx
        have hu' : (decode (fromBits32 u)).isFinite = true := hu
        cases hdx : decode (fromBits32 x) with
        | nan _ _ => rw [hdx] at hx'; simp [Value.isFinite] at hx'
        | inf _ => rw [hdx] at hx'; simp [Value.isFinite] at hx'
        | finite sx bx mx =>
          cases hdu : decode (fromBits32 u) with
          | nan _ _ => rw [hdu] at hu'; simp [Value.isFinite] at hu'
          | inf _ => rw [hdu] at hu'; simp [Value.isFinite] at hu'
          | finite su bu mu =>
            simp only [Value.isNaN, Bool.false_or, Bool.false_eq_true, ↓reduceIte, show ¬ ((0 : Int) < 0) by omega]
            unfold ratOf; rw [hdx, hdu]
      have hLoVal : -(104 : Rat) ≤ ratOf 0xC2CF_F1B5 := by
        have ⟨_, h⟩ := ratOf_f32_normal (u := 0xC2CF_F1B5) (s := true) (be := 133) (m := 5239221) (by decide) (by omega)
        simp only [↓reduceIte] at h; rw [h]
        have h104 : (104 : Rat) = ((104 * 2 ^ 17 : Nat) : Rat) * (2 : Rat) ^ (-17 : Int) := by
          rw [Rat.natCast_mul, Rat.mul_assoc, RatPow.natCast_two_pow 17, two_zpow_mul]; simp
        have hle' := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (show 2 ^ 23 + 5239221 ≤ 104 * 2 ^ 17 by decide))
          (RatPow.two_zpow_nonneg (-17 : Int))
        grind
      have hHiVal : (0 : Rat) < ratOf 0x42B1_7218 := by
        have h1 := (ratOf_pos_normal_bounds (u := 0x42B1_7218) (be := 133) (m := 3240472) (by decide) (by omega) (by decide)).2.1
        have hpos := RatPow.two_zpow_pos ((133 : Int) - 127); grind
      have hxGe104 : -(104 : Rat) ≤ ratOf x := by
        rw [hcmpRat 0xC2CF_F1B5 (by decide)] at hltLo
        by_cases h : ratOf x < ratOf 0xC2CF_F1B5
        · simp [h] at hltLo
        · grind
      have hnotGtHi : (cmp32 x 0x42B1_7218 == .gt) = false := by
        rw [hcmpRat 0x42B1_7218 (by decide)]; simp [show ratOf x < ratOf 0x42B1_7218 by grind]
      simp only [hnotGtHi, Bool.false_eq_true, ↓reduceIte]
      have hLog2eEq : isFiniteF32 0x3FB8_AA3B ∧ ratOf 0x3FB8_AA3B = ((12102203 : Nat) : Rat) * (2 : Rat) ^ (-23 : Int) := by
        have ⟨hf, h⟩ := ratOf_f32_normal (u := 0x3FB8_AA3B) (s := false) (be := 127) (m := 3713595) (by decide) (by omega)
        simp only [Bool.false_eq_true, ↓reduceIte, Rat.one_mul] at h; exact ⟨hf, h⟩
      have hLog2eBounds : 1 < ratOf 0x3FB8_AA3B ∧ ratOf 0x3FB8_AA3B ≤ (3 : Rat) * (2 : Rat) ^ (-1 : Int) := by
        rw [hLog2eEq.2]
        have h1 : (1 : Rat) = ((2 ^ 23 : Nat) : Rat) * (2 : Rat) ^ (-23 : Int) := by rw [RatPow.natCast_two_pow 23, two_zpow_mul]; rfl
        have h3 : (3 : Rat) * (2 : Rat) ^ (-1 : Int) = ((3 * 2 ^ 22 : Nat) : Rat) * (2 : Rat) ^ (-23 : Int) := by
          rw [Rat.natCast_mul, Rat.mul_assoc, RatPow.natCast_two_pow 22, two_zpow_mul]; rfl
        exact ⟨h1 ▸ Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr (by decide)) (RatPow.two_zpow_pos _),
               h3 ▸ Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by decide)) (RatPow.two_zpow_nonneg _)⟩
      have hxAbsGeMin : (2 : Rat) ^ (-149 : Int) ≤ -ratOf x := by
        have hfin : (decode (fromBits32 x)).isFinite = true := hx
        cases hd : decode (fromBits32 x) with
        | nan _ _ => rw [hd] at hfin; simp [Value.isFinite] at hfin
        | inf _ => rw [hd] at hfin; simp [Value.isFinite] at hfin
        | finite s be m =>
          have hpos : 0 < -ratOf x := by grind
          have hsigPos : 1 ≤ (Value.finite s be m : Value Format.binary32).sig := by
            false_or_by_contra; have hs0 : (Value.finite s be m : Value Format.binary32).sig = 0 := by omega
            unfold ratOf at hpos; rw [hd] at hpos; unfold Value.rat Value.toRat? at hpos; rw [hs0] at hpos; simp at hpos
          have hqGe : (-149 : Int) ≤ (Value.finite s be m : Value Format.binary32).qexp := by
            unfold Value.qexp; rw [f32_bias, f32_fracBits]; omega
          have hratAbs : (Value.finite s be m : Value Format.binary32).rat.abs =
              ((Value.finite s be m : Value Format.binary32).sig : Rat) *
              (2 : Rat) ^ (Value.finite s be m : Value Format.binary32).qexp := by
            unfold Value.rat Value.toRat?; simp only [Option.getD_some, rat_abs_mul]
            rw [Rat.abs_of_nonneg (Rat.natCast_nonneg (a := _)), Rat.abs_of_nonneg (RatPow.two_zpow_nonneg _)]
            cases s <;> simp [Value.signRat, show (-1 : Rat).abs = 1 from rfl, show (1 : Rat).abs = 1 from rfl]
          have h1 : (2 : Rat) ^ (-149 : Int) ≤ (Value.finite s be m : Value Format.binary32).rat.abs := by
            rw [hratAbs]
            have hmul := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hsigPos)
              (RatPow.two_zpow_nonneg (Value.finite s be m : Value Format.binary32).qexp)
            rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul] at hmul
            exact Rat.le_trans (RatPow.two_zpow_le_iff.mpr hqGe) hmul
          have h2 : (Value.finite s be m : Value Format.binary32).rat = ratOf x := by unfold ratOf; rw [hd]
          rwa [h2, rat_abs_of_neg hxNeg] at h1
      let y := mul32v x 0x3FB8_AA3B
      have hyProdLo : -(156 : Rat) ≤ ratOf x * ratOf 0x3FB8_AA3B := by
        have h1 := rat_mul_le_mul_nonneg (by grind : 0 ≤ -ratOf x) (by grind) (by grind : -ratOf x ≤ 104) hLog2eBounds.2
        have h2 : (104 : Rat) * ((3 : Rat) * (2 : Rat) ^ (-1 : Int)) = 156 := by
          have : (2 : Rat) * (2 : Rat) ^ (-1 : Int) = 1 := by rw [two_mul_zpow]; rfl
          grind
        grind
      have hyProdHi : ratOf x * ratOf 0x3FB8_AA3B ≤ -(2 : Rat) ^ (-149 : Int) := by
        have := rat_mul_le_mul_nonneg (RatPow.two_zpow_nonneg (-149 : Int)) (by decide : (0 : Rat) ≤ 1)
          hxAbsGeMin (Rat.le_of_lt hLog2eBounds.1)
        grind
      have hyBounds := mul32v_interval hx hLog2eEq.1
        (Grid.onGrid_neg.mpr (onGrid_nat_le_pow24 (n := 156) (by decide)))
        (Grid.onGrid_neg.mpr (onGrid_two_zpow (-149) (by omega)))
        (by rw [Rat.abs_neg]; exact nat_abs_le_pow127 (n := 156) (by decide)) (neg_zpow_abs_le_pow127 (by omega))
        hyProdLo hyProdHi
      have hyNeg : ratOf y < 0 := by have := RatPow.two_zpow_pos (-149 : Int); grind
      have hyErr := mul32v_err_le (E := 8) (by omega) (by omega) hx hLog2eEq.1 (by
        rw [rat_abs_le_iff]; have h256 : ((256 : Nat) : Rat) = (2 : Rat) ^ (8 : Int) := RatPow.natCast_two_pow 8
        have hp := RatPow.two_zpow_pos (-149 : Int); grind)
      have hkf := rintfToInt_neg_spec hyBounds.1 hyBounds.2.1 hyNeg; dsimp only at hkf
      let kf := rintfToInt y; let kBits := (ofInt32 kf).1
      have hkfRange : (-157 : Int) ≤ kf ∧ kf ≤ 0 := ⟨hkf.2.2.2.2.1, hkf.2.2.2.2.2.1⟩
      let t1 := fma32v kBits 0xBF31_7200 x; let r := fma32v kBits 0xB5BF_BE8E t1
      by_cases hkfSmall : kf < -152
      · change isFiniteF32 (ldexpf _ kf) ∧ 0 ≤ ratOf (ldexpf _ kf) ∧ ratOf (ldexpf _ kf) ≤ 1
        rw [ldexpf_def_eq]; simp only [hkfSmall, ↓reduceIte]
        exact ⟨by decide, by rw [ratOf_zero_eq]; exact Rat.le_refl, by rw [ratOf_zero_eq]; decide⟩
      · have ⟨hkBitsFin, hkBitsRat⟩ := ofInt32_exact_of_small (q := kf) (by omega)
        by_cases hkf0 : kf = 0
        · -- Subcase `kf = 0`: `r = x ∈ (-1/2, 0)`, prove `er ≤ 1` in 3 intervals!
          have hkBits0 : ratOf kBits = 0 := by rw [hkBitsRat, hkf0]; rfl
          have ht1Eq := fma32v_zero_left hkBitsFin (show isFiniteF32 0xBF31_7200 by decide) hx hkBits0 hz
          have hrEq := fma32v_zero_left hkBitsFin (show isFiniteF32 0xB5BF_BE8E by decide) ht1Eq.1 hkBits0 (ht1Eq.2 ▸ hz)
          have hrEqX : ratOf r = ratOf x := hrEq.2.trans ht1Eq.2
          have hyGtHalf : -(2 : Rat) ^ (-1 : Int) < ratOf y := by
            false_or_by_contra
            have h1half : (1 : Rat) = 2 * (2 : Rat) ^ (-1 : Int) := by rw [two_mul_zpow]; rfl
            have hShLeNeg1 := (add32v_interval hyBounds.1 (show isFiniteF32 0xBF00_0000 by decide)
              (Grid.onGrid_neg.mpr (onGrid_nat_le_pow24 (n := 157) (by decide)))
              (Grid.onGrid_neg.mpr (onGrid_two_zpow 0 (by omega)))
              (by rw [Rat.abs_neg]; exact nat_abs_le_pow127 (n := 157) (by decide)) (neg_zpow_abs_le_pow127 (by omega))
              (by rw [ratOf_negHalf_eq]; have : (2 : Rat) ^ (-1 : Int) ≤ (2 : Rat) ^ (0 : Int) := RatPow.two_zpow_le_iff.mpr (by omega); grind)
              (by rw [ratOf_negHalf_eq]; grind)).2.2
            have hShGtNeg1 : (kf : Rat) - 1 < ratOf (add32v y 0xBF00_0000) := hkf.2.2.2.2.2.2.1
            rw [hkf0] at hShGtNeg1; grind
          have hxGtHalf : -(2 : Rat) ^ (-1 : Int) < ratOf x := by
            false_or_by_contra
            have hProdLe : ratOf x * ratOf 0x3FB8_AA3B ≤ -(2 : Rat) ^ (-1 : Int) := by
              have := rat_mul_le_mul_nonneg (RatPow.two_zpow_nonneg (-1 : Int)) (by decide : (0 : Rat) ≤ 1)
                (by grind : (2 : Rat) ^ (-1 : Int) ≤ -ratOf x) (Rat.le_of_lt hLog2eBounds.1)
              grind
            have hyLe := (mul32v_interval hx hLog2eEq.1
              (Grid.onGrid_neg.mpr (onGrid_nat_le_pow24 (n := 156) (by decide)))
              (Grid.onGrid_neg.mpr (onGrid_two_zpow (-1) (by omega)))
              (by rw [Rat.abs_neg]; exact nat_abs_le_pow127 (n := 156) (by decide))
              (neg_zpow_abs_le_pow127 (by omega)) hyProdLo hProdLe).2.2
            grind
          have hres := expf_kf0_er_bounds hrEq.1 (hrEqX ▸ hxGtHalf) (hrEqX ▸ hxNeg)
          dsimp only at hres; change isFiniteF32 (ldexpf _ kf) ∧ 0 ≤ ratOf (ldexpf _ kf) ∧ ratOf (ldexpf _ kf) ≤ 1
          rw [hkf0]; exact hres
        · -- Subcase `-152 ≤ kf ≤ -1`: `|r| ≤ 1/2`, `er ∈ [0, 2]`, `2^kf ≤ 1/2` ⇒ `ldexpf er kf ∈ [0, 1]`!
          have hkfNeg : kf ≤ -1 := by omega
          have hHiEq : isFiniteF32 0xBF31_7200 ∧ ratOf 0xBF31_7200 = -((11629056 : Nat) : Rat) * (2 : Rat) ^ (-24 : Int) := by
            have ⟨hf, h⟩ := ratOf_f32_normal (u := 0xBF31_7200) (s := true) (be := 126) (m := 3240448) (by decide) (by omega)
            simp only [↓reduceIte] at h; exact ⟨hf, by rw [h]; grind⟩
          have hLoEq : isFiniteF32 0xB5BF_BE8E ∧ ratOf 0xB5BF_BE8E = -((12566158 : Nat) : Rat) * (2 : Rat) ^ (-43 : Int) := by
            have ⟨hf, h⟩ := ratOf_f32_normal (u := 0xB5BF_BE8E) (s := true) (be := 107) (m := 4177550) (by decide) (by omega)
            simp only [↓reduceIte] at h; exact ⟨hf, by rw [h]; grind⟩
          have hLn2Sum : ratOf 0xBF31_7200 + ratOf 0xB5BF_BE8E =
              -((11629056 * 2 ^ 19 + 12566158 : Nat) : Rat) * (2 : Rat) ^ (-43 : Int) := by
            have hpow : ((2 ^ 19 : Nat) : Rat) * (2 : Rat) ^ (-43 : Int) = (2 : Rat) ^ (-24 : Int) := by
              rw [RatPow.natCast_two_pow 19, two_zpow_mul]; rfl
            rw [hHiEq.2, hLoEq.2, Rat.natCast_add, Rat.natCast_mul]
            have h1 : ((11629056 : Nat) : Rat) * (2 : Rat) ^ (-24 : Int) =
                ((11629056 : Nat) : Rat) * ((2 ^ 19 : Nat) : Rat) * (2 : Rat) ^ (-43 : Int) := by
              rw [Rat.mul_assoc, hpow]
            grind
          have hCW : (1 + ratOf 0x3FB8_AA3B * (ratOf 0xBF31_7200 + ratOf 0xB5BF_BE8E)).abs ≤ (2 : Rat) ^ (-25 : Int) := by
            rw [hLog2eEq.2, hLn2Sum]
            have h1 : (1 : Rat) = ((2 ^ 66 : Nat) : Rat) * (2 : Rat) ^ (-66 : Int) := by rw [RatPow.natCast_two_pow 66, two_zpow_mul]; rfl
            have hprod : ((12102203 : Nat) : Rat) * (2 : Rat) ^ (-23 : Int) *
                (-((11629056 * 2 ^ 19 + 12566158 : Nat) : Rat) * (2 : Rat) ^ (-43 : Int)) =
                -((12102203 * (11629056 * 2 ^ 19 + 12566158) : Nat) : Rat) * (2 : Rat) ^ (-66 : Int) := by
              have hmul : (2 : Rat) ^ (-23 : Int) * (2 : Rat) ^ (-43 : Int) = (2 : Rat) ^ (-66 : Int) := two_zpow_mul _ _
              rw [Rat.natCast_mul]; grind
            rw [hprod, h1]
            have hsub : ((2 ^ 66 - 12102203 * (11629056 * 2 ^ 19 + 12566158) : Nat) : Rat) +
                ((12102203 * (11629056 * 2 ^ 19 + 12566158) : Nat) : Rat) = ((2 ^ 66 : Nat) : Rat) := by
              rw [← Rat.natCast_add, Nat.sub_add_cancel (by decide)]
            have hdiff : ((2 ^ 66 : Nat) : Rat) * (2 : Rat) ^ (-66 : Int) +
                -((12102203 * (11629056 * 2 ^ 19 + 12566158) : Nat) : Rat) * (2 : Rat) ^ (-66 : Int) =
                (((2 ^ 66 - 12102203 * (11629056 * 2 ^ 19 + 12566158) : Nat) : Rat)) * (2 : Rat) ^ (-66 : Int) := by grind
            rw [hdiff, Rat.abs_of_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := _)) (RatPow.two_zpow_nonneg _))]
            have h25 : (2 : Rat) ^ (-25 : Int) = ((2 ^ 41 : Nat) : Rat) * (2 : Rat) ^ (-66 : Int) := by
              rw [RatPow.natCast_two_pow 41, two_zpow_mul]; rfl
            rw [h25]; exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by decide)) (RatPow.two_zpow_nonneg _)
          have hLn2Le : (ratOf 0xBF31_7200 + ratOf 0xB5BF_BE8E).abs ≤ (3 : Rat) * (2 : Rat) ^ (-2 : Int) := by
            rw [hLn2Sum, show -((11629056 * 2 ^ 19 + 12566158 : Nat) : Rat) * (2 : Rat) ^ (-43 : Int) =
              -(((11629056 * 2 ^ 19 + 12566158 : Nat) : Rat) * (2 : Rat) ^ (-43 : Int)) by grind,
              Rat.abs_neg, Rat.abs_of_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := _)) (RatPow.two_zpow_nonneg _))]
            have h34 : (3 : Rat) * (2 : Rat) ^ (-2 : Int) = ((3 * 2 ^ 41 : Nat) : Rat) * (2 : Rat) ^ (-43 : Int) := by
              rw [Rat.natCast_mul, Rat.mul_assoc, RatPow.natCast_two_pow 41, two_zpow_mul]; rfl
            rw [h34]; exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by decide)) (RatPow.two_zpow_nonneg _)
          have hLoLe : (ratOf 0xB5BF_BE8E).abs ≤ (2 : Rat) ^ (-19 : Int) := by
            rw [hLoEq.2, show -((12566158 : Nat) : Rat) * (2 : Rat) ^ (-43 : Int) =
              -(((12566158 : Nat) : Rat) * (2 : Rat) ^ (-43 : Int)) by grind,
              Rat.abs_neg, Rat.abs_of_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := _)) (RatPow.two_zpow_nonneg _))]
            have h19 : (2 : Rat) ^ (-19 : Int) = ((2 ^ 24 : Nat) : Rat) * (2 : Rat) ^ (-43 : Int) := by
              rw [RatPow.natCast_two_pow 24, two_zpow_mul]; rfl
            rw [h19]; exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by decide)) (RatPow.two_zpow_nonneg _)
          have hkfDiff : ((kf : Rat) - ratOf x * ratOf 0x3FB8_AA3B).abs ≤ (2 : Rat) ^ (-1 : Int) + (2 : Rat) ^ (-14 : Int) := by
            have hshErr := rat_abs_le_iff.mp hkf.2.2.2.1; have hyE := rat_abs_le_iff.mp hyErr
            have hlt1 := hkf.2.2.2.2.2.2.1; have hle0 := hkf.2.2.2.2.2.2.2
            have h14 : (2 : Rat) ^ (-14 : Int) = 2 * (2 : Rat) ^ (-15 : Int) := by rw [two_mul_zpow]; rfl
            have h1half : (1 : Rat) = 2 * (2 : Rat) ^ (-1 : Int) := by rw [two_mul_zpow]; rfl
            rw [rat_abs_le_iff]; grind
          have hExactRem : (ratOf x + (kf : Rat) * (ratOf 0xBF31_7200 + ratOf 0xB5BF_BE8E)).abs ≤
              (7 : Rat) * (2 : Rat) ^ (-4 : Int) := by
            have hid : ratOf x + (kf : Rat) * (ratOf 0xBF31_7200 + ratOf 0xB5BF_BE8E) =
                ratOf x * (1 + ratOf 0x3FB8_AA3B * (ratOf 0xBF31_7200 + ratOf 0xB5BF_BE8E)) +
                ((kf : Rat) - ratOf x * ratOf 0x3FB8_AA3B) * (ratOf 0xBF31_7200 + ratOf 0xB5BF_BE8E) := by grind
            rw [hid]; apply Rat.le_trans (rat_abs_add_le _ _); rw [rat_abs_mul, rat_abs_mul]
            have hxAbs : (ratOf x).abs ≤ (2 : Rat) ^ (7 : Int) := by
              rw [rat_abs_le_iff]; have : ((128 : Nat) : Rat) = (2 : Rat) ^ (7 : Int) := RatPow.natCast_two_pow 7; grind
            have ht1 := rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg hxAbs hCW; rw [two_zpow_mul] at ht1
            have ht2 := rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg hkfDiff hLn2Le
            have ha : (2 : Rat) ^ (7 + (-25 : Int)) ≤ (2 : Rat) ^ (-6 : Int) := RatPow.two_zpow_le_iff.mpr (by omega)
            have hb : (2 : Rat) ^ (-14 : Int) ≤ (2 : Rat) ^ (-6 : Int) := RatPow.two_zpow_le_iff.mpr (by omega)
            have hc3 : 4 * (2 : Rat) ^ (-6 : Int) = (2 : Rat) ^ (-4 : Int) := by rw [show (4 : Rat) = (2 : Rat) ^ (2 : Int) from rfl, two_zpow_mul]; rfl
            have hmul1 : (2 : Rat) ^ (-1 : Int) * (2 : Rat) ^ (-2 : Int) = (2 : Rat) ^ (-3 : Int) := two_zpow_mul _ _
            have hmul2 : 2 * (2 : Rat) ^ (-4 : Int) = (2 : Rat) ^ (-3 : Int) := by rw [two_mul_zpow]; rfl
            have hqle : (2 : Rat) ^ (-2 : Int) ≤ (2 : Rat) ^ (0 : Int) := RatPow.two_zpow_le_iff.mpr (by omega)
            have hnn := RatPow.two_zpow_nonneg (-6 : Int)
            have hmulB1 := Rat.mul_le_mul_of_nonneg_right hb (RatPow.two_zpow_nonneg (-2 : Int))
            have hmulB2 := Rat.mul_le_mul_of_nonneg_left hqle hnn
            grind
          have hkfLoMul : ((kf : Rat) * ratOf 0xB5BF_BE8E).abs ≤ (2 : Rat) ^ (-11 : Int) := by
            rw [rat_abs_mul]
            have hkfAbs : ((kf : Rat)).abs ≤ (2 : Rat) ^ (8 : Int) := by
              rw [rat_abs_le_iff]; have : ((256 : Nat) : Rat) = (2 : Rat) ^ (8 : Int) := RatPow.natCast_two_pow 8
              have hlo' : ((-152 : Int) : Rat) ≤ (kf : Rat) := Rat.intCast_le_intCast.mpr (by omega)
              have hhi' : (kf : Rat) ≤ ((0 : Int) : Rat) := Rat.intCast_le_intCast.mpr (by omega)
              grind
            have := rat_mul_le_mul_nonneg Rat.abs_nonneg Rat.abs_nonneg hkfAbs hLoLe; rwa [two_zpow_mul] at this
          have hq1Abs : (ratOf kBits * ratOf 0xBF31_7200 + ratOf x).abs ≤ (2 : Rat) ^ (-1 : Int) := by
            have hid : ratOf kBits * ratOf 0xBF31_7200 + ratOf x =
                (ratOf x + (kf : Rat) * (ratOf 0xBF31_7200 + ratOf 0xB5BF_BE8E)) + (-((kf : Rat) * ratOf 0xB5BF_BE8E)) := by rw [hkBitsRat]; grind
            rw [hid]; apply Rat.le_trans (rat_abs_add_le _ _); rw [Rat.abs_neg]
            have h11 : (2 : Rat) ^ (-11 : Int) ≤ (2 : Rat) ^ (-4 : Int) := RatPow.two_zpow_le_iff.mpr (by omega)
            have h8 : 8 * (2 : Rat) ^ (-4 : Int) = (2 : Rat) ^ (-1 : Int) := by rw [show (8 : Rat) = (2 : Rat) ^ (3 : Int) from rfl, two_zpow_mul]; rfl
            grind
          have ht1Fin := (fma32v_interval hkBitsFin hHiEq.1 hx (Grid.onGrid_neg.mpr (onGrid_two_zpow (-1) (by omega)))
            (onGrid_two_zpow (-1) (by omega)) (neg_zpow_abs_le_pow127 (by omega)) (zpow_abs_le_pow127 (by omega))
            (rat_abs_le_iff.mp hq1Abs).1 (rat_abs_le_iff.mp hq1Abs).2).1
          have ht1Err := fma32v_err_le (E := -1) (by omega) (by omega) hkBitsFin hHiEq.1 hx hq1Abs
          have hq2Abs : (ratOf kBits * ratOf 0xB5BF_BE8E + ratOf t1).abs ≤ (2 : Rat) ^ (-1 : Int) := by
            have hid : ratOf kBits * ratOf 0xB5BF_BE8E + ratOf t1 =
                (ratOf x + (kf : Rat) * (ratOf 0xBF31_7200 + ratOf 0xB5BF_BE8E)) +
                (ratOf t1 - (ratOf kBits * ratOf 0xBF31_7200 + ratOf x)) := by rw [hkBitsRat]; grind
            rw [hid]; apply Rat.le_trans (rat_abs_add_le _ _)
            have h24 : (2 : Rat) ^ ((-1 : Int) - 23) ≤ (2 : Rat) ^ (-4 : Int) := RatPow.two_zpow_le_iff.mpr (by omega)
            have h8 : 8 * (2 : Rat) ^ (-4 : Int) = (2 : Rat) ^ (-1 : Int) := by rw [show (8 : Rat) = (2 : Rat) ^ (3 : Int) from rfl, two_zpow_mul]; rfl
            grind
          have hrBounds := fma32v_interval hkBitsFin hLoEq.1 ht1Fin
            (Grid.onGrid_neg.mpr (onGrid_two_zpow (-1) (by omega))) (onGrid_two_zpow (-1) (by omega))
            (neg_zpow_abs_le_pow127 (by omega)) (zpow_abs_le_pow127 (by omega))
            (rat_abs_le_iff.mp hq2Abs).1 (rat_abs_le_iff.mp hq2Abs).2
          have hP := expf_poly_bounds hrBounds.1 hrBounds.2.1 hrBounds.2.2; dsimp only at hP
          let er := fma32v (mul32v r r)
            (fma32v r (fma32v r (fma32v r (fma32v r (fma32v r 0x3950_0D01 0x3AB6_0B61) 0x3C08_8889) 0x3D2A_AAAB) 0x3E2A_AAAB) 0x3F00_0000)
            (add32v 0x3F80_0000 r)
          change isFiniteF32 (ldexpf er kf) ∧ 0 ≤ ratOf (ldexpf er kf) ∧ ratOf (ldexpf er kf) ≤ 1
          rw [ldexpf_def_eq]; simp only [hkfSmall, show ¬ (kf > 127) by omega, ↓reduceIte]
          by_cases hsub : kf < -126
          · simp only [hsub, ↓reduceIte]
            have hp1 := pow2f_nonpos_exact (k := -126) (by omega)
            have hp2 := pow2f_nonpos_exact (k := kf + 126) (by omega)
            have hx1 := mul32v_interval hP.2.2.2.2.2.2.2.2.2.1 hp1.1 Grid.onGrid_zero one_onGrid
              zero_abs_le_pow127 one_abs_le_pow127 (Rat.mul_nonneg hP.2.2.2.2.2.2.2.2.2.2.1 hp1.2.1)
              (by have hm := rat_mul_le_mul_nonneg hP.2.2.2.2.2.2.2.2.2.2.1 hp1.2.1 hP.2.2.2.2.2.2.2.2.2.2.2 hp1.2.2
                  rw [two_mul_zpow] at hm; exact Rat.le_trans hm (RatPow.two_zpow_le_iff.mpr (show (1 + -126 : Int) ≤ 0 by omega)))
            exact mul32v_interval hx1.1 hp2.1 Grid.onGrid_zero one_onGrid
              zero_abs_le_pow127 one_abs_le_pow127 (Rat.mul_nonneg hx1.2.1 hp2.2.1)
              (by have hm := rat_mul_le_mul_nonneg hx1.2.1 hp2.2.1 hx1.2.2 hp2.2.2
                  have hle1 : (2 : Rat) ^ (kf + 126) ≤ (2 : Rat) ^ (0 : Int) := RatPow.two_zpow_le_iff.mpr (by omega)
                  grind)
          · simp only [hsub, ↓reduceIte]
            have hpk := pow2f_nonpos_exact (k := kf) (by omega)
            exact mul32v_interval hP.2.2.2.2.2.2.2.2.2.1 hpk.1 Grid.onGrid_zero one_onGrid
              zero_abs_le_pow127 one_abs_le_pow127 (Rat.mul_nonneg hP.2.2.2.2.2.2.2.2.2.2.1 hpk.2.1)
              (by have hm := rat_mul_le_mul_nonneg hP.2.2.2.2.2.2.2.2.2.2.1 hpk.2.1 hP.2.2.2.2.2.2.2.2.2.2.2
                    (Rat.le_trans hpk.2.2 (RatPow.two_zpow_le_iff.mpr hkfNeg))
                  rw [two_mul_zpow] at hm; exact hm)

/-- **Unconditional Per-Block Denominator Bound (`blockStats_denom_in_1_64`):**
Discharges `hExpNonpos` via `expf_nonpos_bounds` — zero external hypotheses! -/
theorem blockStats_denom_in_1_64
    (fetchK fetchV : Nat → Array UInt32) (q : Array UInt32) (scale : UInt32)
    (kStart kEnd headDim : Nat)
    (hCountPos : 1 ≤ kEnd - kStart) (hCountLe : kEnd - kStart ≤ KV_BLOCK)
    (hScoresFin : ∀ i, i < kEnd - kStart →
      isFiniteF32 (mul32v (dotF32KTile16 q (fetchK (kStart + i)) headDim) scale))
    (hScoreSpan : ∀ i j, i < kEnd - kStart → j < kEnd - kStart →
      (ratOf (mul32v (dotF32KTile16 q (fetchK (kStart + i)) headDim) scale) -
       ratOf (mul32v (dotF32KTile16 q (fetchK (kStart + j)) headDim) scale)).abs ≤ (2 : Rat) ^ (127 : Int)) :
    let st := computeAttnBlockStats fetchK fetchV q scale kStart kEnd headDim
    isFiniteF32 st.l ∧ (1 : Rat) ≤ ratOf st.l ∧ ratOf st.l ≤ 64 :=
  blockStats_denom_in_1_64_of_expf fetchK fetchV q scale kStart kEnd headDim
    hCountPos hCountLe hScoresFin hScoreSpan expf_nonpos_bounds

/-- **Unconditional Online-Softmax Merge Denominator Preservation (`combineSoftmaxPair_denom_bounds`):**
Discharges `hExpNonpos` via `expf_nonpos_bounds` — zero external hypotheses! -/
theorem combineSoftmaxPair_denom_bounds
    (left right : AttnBlockStats) (L1 L2 : Nat)
    (hmL : isFiniteF32 left.m) (hmR : isFiniteF32 right.m)
    (hlL : isFiniteF32 left.l) (hlR : isFiniteF32 right.l)
    (hL1 : (1 : Rat) ≤ ratOf left.l ∧ ratOf left.l ≤ (L1 : Rat))
    (hL2 : (1 : Rat) ≤ ratOf right.l ∧ ratOf right.l ≤ (L2 : Rat))
    (hLsum : L1 + L2 < 2 ^ 24)
    (hMSpan : (ratOf left.m - ratOf right.m).abs ≤ (2 : Rat) ^ (127 : Int)) :
    let merged := combineSoftmaxPair left right
    isFiniteF32 merged.l ∧ (1 : Rat) ≤ ratOf merged.l ∧ ratOf merged.l ≤ ((L1 + L2 : Nat) : Rat) :=
  combineSoftmaxPair_denom_bounds_of_expf left right L1 L2 hmL hmR hlL hlR hL1 hL2 hLsum hMSpan expf_nonpos_bounds

end UnconditionalExpfBounds

/-! ## Part 2: Deterministic Synthetic Generator & Empirical `T = 135` `RoPE` + `Attention` Matrix -/

section EmpiricalMatrix

open IxNN.RoPE

/-- Deterministic pseudo-random signed `F32` value in `[-1.5, +1.5]` via SplitMix-style LCG. -/
def synthF32 (seed : Nat) : UInt32 :=
  div32v (ofInt32 ((Int.ofNat (((seed * 2654435761 + 1013904223) % 65536) % 301)) - 150)).1 0x42C8_0000
def synthVec (baseSeed headDim : Nat) : Array UInt32 :=
  Array.ofFn (n := headDim) fun d => synthF32 (baseSeed * 97 + d.val * 13 + 7)
def synthSeq (seqLen headDim salt : Nat) : Array (Array UInt32) :=
  Array.ofFn (n := seqLen) fun t => synthVec (salt * 1009 + t.val * 37 + 3) headDim
def synthInvFreqs (headDim : Nat) : Array UInt32 :=
  Array.ofFn (n := headDim / 2) fun i => div32v 0x3F80_0000 (ofInt32 (Int.ofNat (1 + 2 * i.val))).1
def countVecBitDiffs (a b : Array UInt32) : Nat :=
  if a.size != b.size then a.size + b.size + 1
  else (List.range a.size).foldl (fun acc i => if a.getD i 0 != b.getD i 0 then acc + 1 else acc) 0
def countSeqBitDiffs (a b : Array (Array UInt32)) : Nat :=
  if a.size != b.size then a.size + b.size + 1
  else (List.range a.size).foldl (fun acc i => acc + countVecBitDiffs (a.getD i #[]) (b.getD i #[])) 0
def isFiniteBits (u : UInt32) : Bool := ((u &&& 0x7F80_0000) != 0x7F80_0000)
def vecAllFinite (v : Array UInt32) : Bool := v.all isFiniteBits
def packPages (full : Array (Array UInt32)) (pageSize : Nat) : Array (Array (Array UInt32)) :=
  Array.ofFn (n := (full.size + pageSize - 1) / pageSize) fun p =>
    full.extract (p.val * pageSize) (min full.size ((p.val + 1) * pageSize))

/-! ### Compile-Time `#guard` Negative Controls (`P0-3.1`, `P1-3.1`, `P1-3.3`) & Fast Smoke Checks -/
#guard detMaxU32 0x7FC0_0001 0x3F80_0000 == 0x7FC0_0000
#guard detMaxU32 0x3F80_0000 0x7FC0_0001 == 0x7FC0_0000
#guard detMaxU32 0xFF80_0001 0xBF80_0000 == 0x7FC0_0000
#guard detMaxU32 0x8000_0000 0x0000_0000 == 0x0000_0000
#guard detMaxU32 0x0000_0000 0x8000_0000 == 0x0000_0000
#guard add32v IxNN.Attention.f32NegZero IxNN.Attention.f32NegZero == IxNN.Attention.f32NegZero
#guard add32v IxNN.Attention.f32PosZero IxNN.Attention.f32NegZero == IxNN.Attention.f32PosZero
#guard add32v IxNN.Attention.f32NegZero IxNN.Attention.f32PosZero == IxNN.Attention.f32PosZero
#guard add32v 0x3F80_0000 IxNN.Attention.f32NegZero == 0x3F80_0000
-- Carbon P1-3.3: RoPE bounded-angle guard `|θ| ≤ 65536.0f` accepts ±65536.0f & fails closed to +qNaN on OOB/Inf/NaN
#guard ropeAngleInDomain IxNN.RoPE.ropeMaxAngleBits == true && isFiniteBits (ropeSinCosGuarded IxNN.RoPE.ropeMaxAngleBits).1 && isFiniteBits (ropeSinCosGuarded IxNN.RoPE.ropeMaxAngleBits).2
#guard ropeAngleInDomain 0xC780_0000 == true && isFiniteBits (ropeSinCosGuarded 0xC780_0000).1 && isFiniteBits (ropeSinCosGuarded 0xC780_0000).2
#guard ropeAngleInDomain 0x4780_0001 == false && ropeSinCosGuarded 0x4780_0001 == (IxNN.Attention.f32QNaN, IxNN.Attention.f32QNaN)
#guard ropeAngleInDomain 0xC780_0001 == false && ropeSinCosGuarded 0xC780_0001 == (IxNN.Attention.f32QNaN, IxNN.Attention.f32QNaN)
#guard ropeSinCosGuarded 0x7F80_0000 == (IxNN.Attention.f32QNaN, IxNN.Attention.f32QNaN)
#guard ropeSinCosGuarded 0x7FC0_0000 == (IxNN.Attention.f32QNaN, IxNN.Attention.f32QNaN)
-- Exact `expf` non-positive corner checks (subnormal, tie, underflow boundaries)
#guard expf 0x0000_0000 == 0x3F80_0000 && expf 0x8000_0000 == 0x3F80_0000
#guard cmp32 (expf 0xB280_0000) 0x3F80_0000 != .gt && cmp32 (expf 0xB300_0000) 0x3F80_0000 != .gt
#guard cmp32 (expf 0xB380_0000) 0x3F80_0000 != .gt && cmp32 (expf 0xBE80_0000) 0x3F80_0000 != .gt
#guard cmp32 (expf 0xBF80_0000) 0x3F80_0000 != .gt && expf 0xC2D0_0000 == 0x0000_0000

private def smokeOk : Bool :=
  let seqLen := 70; let headDim := 4; let invFreqs := synthInvFreqs headDim
  let rawQ := synthSeq seqLen headDim 1; let rawK := synthSeq seqLen headDim 2; let fullV := synthSeq seqLen headDim 3
  let fullQ := ropeApplyChunkF32 invFreqs 0 rawQ; let fullK := ropeApplyChunkF32 invFreqs 0 rawK
  let ropePart := ropeApplyPartitionedSeqF32 invFreqs rawQ [13, 50, 7]
  let scale := attnDefaultScale headDim
  let ref := attnTokenFull fullK fullV (fullQ.getD 69 #[]) scale 69 headDim
  let p13 := attnTokenPaged (fullK.extract 0 13) (fullV.extract 0 13) (fullK.extract 13 seqLen) (fullV.extract 13 seqLen) (fullQ.getD 69 #[]) scale 69 headDim
  let p64 := attnTokenPaged (fullK.extract 0 64) (fullV.extract 0 64) (fullK.extract 64 seqLen) (fullV.extract 64 seqLen) (fullQ.getD 69 #[]) scale 69 headDim
  let s2 := attnTokenSplitKV 2 fullK fullV (fullQ.getD 69 #[]) scale 69 headDim
  let s4 := attnTokenSplitKV 4 fullK fullV (fullQ.getD 69 #[]) scale 69 headDim
  countSeqBitDiffs fullQ ropePart == 0 && countVecBitDiffs ref p13 == 0 && countVecBitDiffs ref p64 == 0 &&
  countVecBitDiffs ref s2 == 0 && countVecBitDiffs ref s4 == 0 && vecAllFinite ref

#guard smokeOk == true

/-! ### Full `T = 135` Empirical Test Matrix (3 `KV_BLOCK=64` Blocks: `[0..64), [64..128), [128..135)`) -/
def runFullT135Suite : IO Unit := do
  let seqLen := 135; let headDim := 8; let invFreqs := synthInvFreqs headDim
  let rawQ := synthSeq seqLen headDim 11; let rawK := synthSeq seqLen headDim 22; let fullV := synthSeq seqLen headDim 33
  let scale := attnDefaultScale headDim
  let fullQ := ropeApplyChunkF32 invFreqs 0 rawQ; let fullK := ropeApplyChunkF32 invFreqs 0 rawK
  let chunkPlans : List (String × List Nat) :=
    [("[135]", [135]), ("[64,64,7]", [64, 64, 7]), ("[13,50,2,67,3]", [13, 50, 2, 67, 3]), ("[1x135 decode]", List.replicate seqLen 1)]
  for (label, plan) in chunkPlans do
    let dq := countSeqBitDiffs fullQ (ropeApplyPartitionedSeqF32 invFreqs rawQ plan)
    let dk := countSeqBitDiffs fullK (ropeApplyPartitionedSeqF32 invFreqs rawK plan)
    if dq != 0 || dk != 0 then throw <| IO.userError s!"RoPE chunk mismatch {label}: dq={dq}, dk={dk}"
  for batchSize in [1, 4, 9] do
    let positions := Array.ofFn (n := batchSize) fun b => (b.val * 17) % seqLen
    let batchHeads := Array.ofFn (n := batchSize) fun b => rawQ.getD ((b.val * 17) % seqLen) #[]
    let bOut := ropeApplyBatchF32 invFreqs positions batchHeads
    for b in [0:batchSize] do
      let p := positions.getD b 0
      let d := countVecBitDiffs (bOut.getD b #[]) (fullQ.getD p #[])
      if d != 0 then throw <| IO.userError s!"RoPE batch B={batchSize} lane={b} mismatch: diffs={d}"
  let cacheLens : List Nat := [0, 1, 13, 63, 64, 65, 100, 134]
  for pos in [0, 12, 63, 64, 65, 127, 128, 134] do
    let qPos := fullQ.getD pos #[]
    let ref := attnTokenFull fullK fullV qPos scale pos headDim
    if !vecAllFinite ref then throw <| IO.userError s!"Non-finite attention output at pos={pos}"
    for cLen in cacheLens do
      let got := attnTokenPaged (fullK.extract 0 cLen) (fullV.extract 0 cLen) (fullK.extract cLen seqLen) (fullV.extract cLen seqLen) qPos scale pos headDim
      let d := countVecBitDiffs ref got
      if d != 0 then throw <| IO.userError s!"Prefix-cache mismatch pos={pos}, cacheLen={cLen}: diffs={d}"
  let refLast := attnTokenFull fullK fullV (fullQ.getD 134 #[]) scale 134 headDim
  for pSz in [1, 7, 16, 32, 64, 100] do
    let d := countVecBitDiffs refLast (attnTokenPagedTable pSz (packPages fullK pSz) (packPages fullV pSz) (fullQ.getD 134 #[]) scale 134 headDim)
    if d != 0 then throw <| IO.userError s!"PagedAttention mismatch pageSize={pSz}: diffs={d}"
  let blocks := buildCausalBlockStats (fullKvFetch fullK) (fullKvFetch fullV) (fullQ.getD 134 #[]) scale 134 headDim
  if blocks.size != 3 then throw <| IO.userError s!"Expected 3 KV_BLOCK=64 blocks for T=135, got {blocks.size}"
  for b in [0:blocks.size] do
    let st := blocks.getD b (emptyAttnBlockStats headDim)
    if !(isFiniteBits st.l && cmp32 st.l 0x3F80_0000 != .lt && cmp32 st.l 0x4280_0000 != .gt) then
      throw <| IO.userError s!"Block {b} denominator out of [1.0f, 64.0f]: bits=0x{String.ofList (Nat.toDigits 16 st.l.toNat)}"
  let prefillRef := attnPrefillFull fullQ fullK fullV scale headDim
  for (label, plan) in chunkPlans do
    let d := countSeqBitDiffs prefillRef (attnChunkedPrefill fullQ fullK fullV scale headDim plan)
    if d != 0 then throw <| IO.userError s!"Chunked prefill mismatch {label}: diffs={d}"
  let cLensArr := cacheLens.toArray
  for batchSize in [1, 4, 9] do
    let tasks : Array AttnBatchTask := Array.ofFn (n := batchSize) fun b =>
      let pos := if b.val == 0 then 134 else (134 - b.val * 13) % seqLen
      let cLen := cLensArr.getD (b.val % cLensArr.size) 0
      { prefixK := fullK.extract 0 cLen, prefixV := fullV.extract 0 cLen, newK := fullK.extract cLen seqLen,
        newV := fullV.extract cLen seqLen, q := fullQ.getD pos #[], scale := scale, pos := pos, headDim := headDim }
    for splitKV in [1, 2, 4] do
      let batchOut := attnBatchSplitKV tasks splitKV
      for b in [0:batchSize] do
        let t := tasks.getD b default
        let d1 := countVecBitDiffs (batchOut.getD b #[]) ((attnBatchSplitKV #[t] 1).getD 0 #[])
        let d2 := countVecBitDiffs (batchOut.getD b #[]) (prefillRef.getD t.pos #[])
        if d1 != 0 || d2 != 0 then throw <| IO.userError s!"Batch/SplitKV mismatch B={batchSize} SplitKV={splitKV} lane={b}: d1={d1}, d2={d2}"
  let hd32 := 32; let inv32 := synthInvFreqs hd32
  let q32 := ropeApplyChunkF32 inv32 0 (synthSeq seqLen hd32 41)
  let k32 := ropeApplyChunkF32 inv32 0 (synthSeq seqLen hd32 52)
  let v32 := synthSeq seqLen hd32 63; let sc32 := attnDefaultScale hd32
  let ref32 := attnTokenFull k32 v32 (q32.getD 134 #[]) sc32 134 hd32
  if !vecAllFinite ref32 then throw <| IO.userError "Non-finite multi-K_TILE headDim=32 output"
  for cLen in cacheLens do
    for splitKV in [1, 2, 4] do
      let got := attnTokenPagedSplitKV splitKV (k32.extract 0 cLen) (v32.extract 0 cLen) (k32.extract cLen seqLen) (v32.extract cLen seqLen) (q32.getD 134 #[]) sc32 134 hd32
      let d := countVecBitDiffs ref32 got
      if d != 0 then throw <| IO.userError s!"Multi-K_TILE headDim=32 mismatch cacheLen={cLen} SplitKV={splitKV}: diffs={d}"
  IO.println s!"PASS: RoPE + Attention T={seqLen} (3 KV_BLOCK=64 blocks: 64+64+7): 0 bit diffs across 8 cacheLens, 6 pageSizes, 4 chunkings (incl. 1-by-1 decode), B in [1,4,9] x SplitKV in [1,2,4], headDim=8 & headDim=32 (2x K_TILE=16), and all block denominators in [1.0f, 64.0f]!"

#eval runFullT135Suite

end EmpiricalMatrix

/-! ## Part 3: Import-Closure & Programmatic `Lean.collectAxioms` Standard-Axiom Fences -/

section Fences

open Lean Elab Command

private def importClosure (env : Lean.Environment) (root : Name) : Array Name := Id.run do
  let names := env.header.moduleNames
  let data := env.header.moduleData
  let mut need : Array Name := #[root]
  for i in [0:names.size] do
    let j := names.size - 1 - i
    if need.contains names[j]! then
      for imp in data[j]!.imports do
        unless need.contains imp.module do
          need := need.push imp.module
  return need

private def requireClosure (root : Name) (ok : Name → Bool) (what : String) : CommandElabM Unit := do
  let env ← getEnv
  unless env.header.moduleNames.contains root do
    throwError m!"{root} is not imported"
  for m in importClosure env root do
    unless ok m do
      throwError m!"{root} imports {m}: {what}"

private def requireStandardAxioms (names : List Name) : CommandElabM Unit := do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for n in names do
    let env ← getEnv
    unless env.contains n do
      throwError m!"missing expected theorem {n}"
    for ax in (← Lean.collectAxioms n) do
      unless allowed.contains ax do
        throwError m!"{n} uses non-standard axiom {ax}"

#eval requireClosure `IxNN.RoPE
  (fun m => (`Init).isPrefixOf m || (`IxFP).isPrefixOf m || m == `IxNN.RoPE)
  "IxNN.RoPE must depend strictly on Init and IxFP (zero Mathlib, zero cross-module conflicts)"

#eval requireClosure `IxNN.Attention
  (fun m => (`Init).isPrefixOf m || (`IxFP).isPrefixOf m || m == `IxNN.Attention)
  "IxNN.Attention must depend strictly on Init and IxFP (zero Mathlib, zero cross-module conflicts)"

#eval requireStandardAxioms [
  -- IxNN.RoPE
  `IxNN.RoPE.ropeSinCosGuarded_eq,
  `IxNN.RoPE.ropeApplyHeadF32_size,
  `IxNN.RoPE.ropeApplyChunkF32_size,
  `IxNN.RoPE.ropeApplyBatchF32_size,
  `IxNN.RoPE.rope_batch_chunk_invariant,
  `IxNN.RoPE.rope_batch_chunk_invariant_bits,
  `IxNN.RoPE.rope_partitioned_seq_invariant,
  `IxNN.RoPE.f32_finite_and_rat_le_of_absBitsLe,
  `IxNN.RoPE.rope_sinCos_finite_of_inDomain,
  `IxNN.RoPE.rope_angle_inDomain_of_pos_freq,
  `IxNN.RoPE.rope_finite_of_bounded,
  `IxNN.RoPE.rope_batch_finite_of_bounded,
  -- IxNN.Attention
  `IxNN.Attention.detMaxU32_eq_spec,
  `IxNN.Attention.detMaxU32_finite,
  `IxNN.Attention.leftSplitMid_spec,
  `IxNN.Attention.leftSplitMid_pos,
  `IxNN.Attention.leftSplitReduce_fuel_indep,
  `IxNN.Attention.leftSplitFold_split,
  `IxNN.Attention.evalSplitKVPlan_eq_leftSplitFold,
  `IxNN.Attention.computeAttnBlockStats_congr,
  `IxNN.Attention.buildCausalBlockStats_congr,
  `IxNN.Attention.attnTokenWithFetch_congr,
  `IxNN.Attention.attnTokenSplitKVWithFetch_eq_seq,
  `IxNN.Attention.attn_prefix_cache_invariant,
  `IxNN.Attention.attn_prefix_cache_invariant_bits,
  `IxNN.Attention.attn_paged_table_invariant,
  `IxNN.Attention.attn_chunked_prefill_invariant,
  `IxNN.Attention.attn_batch_splitKV_invariant,
  `IxNN.Attention.attn_batch_splitKV_prefix_invariant_bits,
  `IxNN.Attention.expf_zero_eq_one,
  `IxNN.Attention.blockStats_denom_in_1_64_of_expf,
  `IxNN.Attention.combineSoftmaxPair_denom_bounds_of_expf,
  -- Unconditional expf & denominator bounds (AttnTests)
  `IxCCTests.NN.AttnTests.expf_nonpos_bounds,
  `IxCCTests.NN.AttnTests.blockStats_denom_in_1_64,
  `IxCCTests.NN.AttnTests.combineSoftmaxPair_denom_bounds
]

end Fences

end IxCCTests.NN.AttnTests

def main : IO UInt32 := do
  IxCCTests.NN.AttnTests.runFullT135Suite
  return 0
