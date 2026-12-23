import IxMP.Mpn.NttMul
import IxMP.Field.Prime
import IxMP.Field.Goldilocks

/-!
# Correctness Proofs for 3-Prime Generalized Goldilocks NTT (`IxMP.Mpn.Proof.NttMul`)

Proves:
* Parameterized reduction soundness (`toNat_reduce128Sub`, `addMod_spec`, `subMod_spec`,
  `mulMod_spec`).
* Kernel-checked Pratt primality and primitive root theorems for `p₂` and `p₃`
  (`p2_primRoot`, `p2_prime`, `p3_primRoot`, `p3_prime`), alongside `Goldilocks.goldilocks_prime`
  for `p₁`, plus 32-bit 2-adic root certificates for `w₁, w₂, w₃` and their inverses.
* Exact 3-prime Garner CRT theorem (`garner3_exact`).
* End-to-end big-integer correctness theorems:
  - `nttMulLimbs_spec`
  - `nttSqrLimbs_spec`

Every theorem is proved with zero `sorry` and strictly within the three standard axioms
`[propext, Classical.choice, Quot.sound]`, fenced by `#guard_msgs in #print axioms` at the end.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Word IxMP.Spec IxMP.Field

namespace NttMul

/-! ## Section 1: Parameterized Modular Arithmetic Specs (`p = 2^64 - ε`, `0 < ε < 2^39`) -/

private theorem carry_lt_one_iff (c : UInt64) : (c < 1) ↔ c.toNat = 0 := by
  constructor
  · intro h
    have ht := UInt64.lt_iff_toNat_lt.mp h
    have h1 : (1 : UInt64).toNat = 1 := rfl
    omega
  · intro h
    apply UInt64.lt_iff_toNat_lt.mpr
    have h1 : (1 : UInt64).toNat = 1 := rfl
    omega

private theorem pow2_64_eq : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
private theorem pow2_39_eq : (2 : Nat) ^ 39 = 549755813888 := by decide

theorem canonMod_toNat (modU x : UInt64) (_hpos : 0 < modU.toNat) (hhalf : 2 ^ 64 ≤ 2 * modU.toNat) :
    (canonMod modU x).toNat = x.toNat % modU.toNat := by
  have hx := UInt64.toNat_lt x
  unfold canonMod
  by_cases h : modU ≤ x
  · have hle : modU.toNat ≤ x.toNat := UInt64.le_iff_toNat_le.mp h
    rw [ite_eq_left h, UInt64.toNat_sub]
    have hsub : 2 ^ 64 - modU.toNat + x.toNat - 2 ^ 64 = x.toNat - modU.toNat := by omega
    have hmod : x.toNat % modU.toNat = x.toNat - modU.toNat := by
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hlt2 : x.toNat - modU.toNat < 2 ^ 64 := by omega
    omega
  · have hlt : x.toNat < modU.toNat := by
      have := mt UInt64.le_iff_toNat_le.mpr h
      omega
    rw [ite_eq_right h, Nat.mod_eq_of_lt hlt]

theorem canonMod_lt (modU x : UInt64) (hpos : 0 < modU.toNat) (hhalf : 2 ^ 64 ≤ 2 * modU.toNat) :
    (canonMod modU x).toNat < modU.toNat := by
  rw [canonMod_toNat modU x hpos hhalf]
  exact Nat.mod_lt _ hpos

theorem modU_half_of_eps (eps modU : UInt64) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat) :
    0 < modU.toNat ∧ 2 ^ 64 ≤ 2 * modU.toNat := by
  rw [pow2_64_eq] at hmod ⊢
  rw [pow2_39_eq] at hepsLt
  omega

theorem addMod_spec (eps modU a b : UInt64)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat) :
    (addMod eps modU a b).toNat < modU.toNat ∧
    (addMod eps modU a b).toNat = (a.toNat + b.toNat) % modU.toNat := by
  have ⟨hpos, hhalf⟩ := modU_half_of_eps eps modU hepsLt hmod
  have ha := UInt64.toNat_lt a
  have hb := UInt64.toNat_lt b
  have hspec := addCarry_spec a b 0
  have hco0 : carryOf (0 : UInt64).toNat = 0 := rfl
  rw [hco0, Nat.add_zero] at hspec
  have hcle := addCarryOut_le_one a b 0
  unfold addMod
  dsimp only
  by_cases hc : addCarryOut a b 0 < 1
  · rw [ite_eq_left hc]
    have hc0 := (carry_lt_one_iff _).mp hc
    rw [hc0, Nat.zero_mul, Nat.add_zero] at hspec
    refine ⟨canonMod_lt modU _ hpos hhalf, ?_⟩
    rw [canonMod_toNat modU _ hpos hhalf, hspec]
  · rw [ite_eq_right hc]
    have hcNe := mt (carry_lt_one_iff _).mpr hc
    have hc1 : (addCarryOut a b 0).toNat = 1 := by omega
    rw [hc1, Nat.one_mul] at hspec
    generalize addCarryLo a b 0 = s at hspec ⊢
    have hsLt := UInt64.toNat_lt s
    have hspec2 := addCarry_spec s eps 0
    rw [hco0, Nat.add_zero] at hspec2
    have hcle2 := addCarryOut_le_one s eps 0
    have hpow := pow2_64_eq
    have he39 := pow2_39_eq
    by_cases hc2 : addCarryOut s eps 0 < 1
    · rw [ite_eq_left hc2]
      have hc2z := (carry_lt_one_iff _).mp hc2
      rw [hc2z, Nat.zero_mul, Nat.add_zero] at hspec2
      have hloEq : addCarryLo s eps 0 = s + eps := by
        unfold addCarryLo carryBit
        rw [ite_eq_left (by decide : (0 : UInt64) < 1), UInt64.add_zero]
      rw [hloEq] at hspec2
      refine ⟨canonMod_lt modU _ hpos hhalf, ?_⟩
      rw [canonMod_toNat modU _ hpos hhalf, hspec2]
      have hab : a.toNat + b.toNat = (s.toNat + eps.toNat) + modU.toNat := by omega
      rw [hab, Nat.add_mod_right]
    · rw [ite_eq_right hc2]
      have hc2Ne := mt (carry_lt_one_iff _).mpr hc2
      have hc21 : (addCarryOut s eps 0).toNat = 1 := by omega
      rw [hc21, Nat.one_mul] at hspec2
      have hrN : (s + eps).toNat = s.toNat + eps.toNat - 2 ^ 64 := by
        rw [UInt64.toNat_add]; omega
      have hfinN : (s + eps + eps).toNat = s.toNat + 2 * eps.toNat - 2 ^ 64 := by
        rw [UInt64.toNat_add, hrN]; omega
      have hfinLt : (s + eps + eps).toNat < modU.toNat := by omega
      refine ⟨hfinLt, ?_⟩
      rw [hfinN]
      have hab : a.toNat + b.toNat = (s.toNat + 2 * eps.toNat - 2 ^ 64) + 2 * modU.toNat := by
        omega
      rw [hab, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem subMod_spec (eps modU a b : UInt64)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat) :
    (subMod eps modU a b).toNat < modU.toNat ∧
    (subMod eps modU a b).toNat = (a.toNat + modU.toNat - b.toNat % modU.toNat) % modU.toNat := by
  have ⟨hpos, hhalf⟩ := modU_half_of_eps eps modU hepsLt hmod
  have ha := UInt64.toNat_lt a
  have hb := UInt64.toNat_lt b
  have hpow := pow2_64_eq
  have he39 := pow2_39_eq
  unfold subMod
  dsimp only
  by_cases hlt : a < b
  · rw [ite_eq_left hlt]
    have hlt' : a.toNat < b.toNat := UInt64.lt_iff_toNat_lt.mp hlt
    generalize hd : a - b = d
    have hdN : d.toNat = 2 ^ 64 - b.toNat + a.toNat := by
      rw [← hd, UInt64.toNat_sub]; omega
    by_cases hdLt : d < eps
    · rw [ite_eq_left hdLt]
      have hdLt' : d.toNat < eps.toNat := UInt64.lt_iff_toNat_lt.mp hdLt
      have hrN : (d - eps).toNat = 2 ^ 64 - eps.toNat + d.toNat := by
        rw [UInt64.toNat_sub]; omega
      have hfinN : (d - eps - eps).toNat = 2 ^ 64 + d.toNat - 2 * eps.toNat := by
        rw [UInt64.toNat_sub, hrN]; omega
      have hcan : (d - eps - eps).toNat < modU.toNat := by omega
      refine ⟨hcan, ?_⟩
      rw [hfinN]
      have hbmod : b.toNat % modU.toNat = if b.toNat < modU.toNat then b.toNat else b.toNat - modU.toNat := by
        by_cases hbm : b.toNat < modU.toNat
        · rw [ite_eq_left hbm, Nat.mod_eq_of_lt hbm]
        · rw [ite_eq_right hbm, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hbmod]
      split
      · have : a.toNat + modU.toNat - b.toNat = (2 ^ 64 + d.toNat - 2 * eps.toNat) - modU.toNat := by omega
        omega
      · have : a.toNat + modU.toNat - (b.toNat - modU.toNat) = 2 ^ 64 + d.toNat - 2 * eps.toNat := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right hdLt]
      have hdGe' : eps.toNat ≤ d.toNat := by
        have := mt UInt64.lt_iff_toNat_lt.mpr hdLt; omega
      have hrN : (d - eps).toNat = d.toNat - eps.toNat := by
        rw [UInt64.toNat_sub]; omega
      have hcan : (d - eps).toNat < modU.toNat := by omega
      refine ⟨hcan, ?_⟩
      rw [hrN]
      have hbmod : b.toNat % modU.toNat = if b.toNat < modU.toNat then b.toNat else b.toNat - modU.toNat := by
        by_cases hbm : b.toNat < modU.toNat
        · rw [ite_eq_left hbm, Nat.mod_eq_of_lt hbm]
        · rw [ite_eq_right hbm, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hbmod]
      split
      · have : a.toNat + modU.toNat - b.toNat = d.toNat - eps.toNat := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      · have : a.toNat + modU.toNat - (b.toNat - modU.toNat) = (d.toNat - eps.toNat) + modU.toNat := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right hlt]
    have hge : b.toNat ≤ a.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.mpr hlt; omega
    have hdN : (a - b).toNat = a.toNat - b.toNat := by
      rw [UInt64.toNat_sub]; omega
    refine ⟨canonMod_lt modU _ hpos hhalf, ?_⟩
    rw [canonMod_toNat modU _ hpos hhalf, hdN]
    have hbmod : b.toNat % modU.toNat = if b.toNat < modU.toNat then b.toNat else b.toNat - modU.toNat := by
      by_cases hbm : b.toNat < modU.toNat
      · rw [ite_eq_left hbm, Nat.mod_eq_of_lt hbm]
      · rw [ite_eq_right hbm, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hbmod]
    split
    · have : a.toNat + modU.toNat - b.toNat = (a.toNat - b.toNat) + modU.toNat := by omega
      rw [this, Nat.add_mod_right]
    · have : a.toNat + modU.toNat - (b.toNat - modU.toNat) = (a.toNat - b.toNat) + 2 * modU.toNat := by omega
      rw [this, Nat.add_mul_mod_self_right]

private theorem fold_mod_eq (x y eps p : Nat) (hp : p = 2 ^ 64 - eps) (he : eps ≤ 2 ^ 64) :
    (x + y * 2 ^ 64) % p = (x + y * eps) % p := by
  have h2 : 2 ^ 64 = eps + p := by omega
  calc (x + y * 2 ^ 64) % p
      = (x + y * (eps + p)) % p := by rw [h2]
    _ = ((x + y * eps) + y * p) % p := by rw [Nat.mul_add, ← Nat.add_assoc]
    _ = (x + y * eps) % p := Nat.add_mul_mod_self_right _ _ _

theorem reduce128Sub_spec (eps modU lo hi : UInt64)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat) :
    (reduce128Sub eps modU lo hi).toNat < modU.toNat ∧
    (reduce128Sub eps modU lo hi).toNat = (lo.toNat + hi.toNat * 2 ^ 64) % modU.toNat := by
  have ⟨hpos, hhalf⟩ := modU_half_of_eps eps modU hepsLt hmod
  have hpow := pow2_64_eq
  have he39 := pow2_39_eq
  have hloLt := UInt64.toNat_lt lo
  have hhiLt := UInt64.toNat_lt hi
  have hco0 : carryOf (0 : UInt64).toNat = 0 := rfl
  -- Fold 1
  have hm1 := mulWide_spec hi eps
  have hc1 := addCarry_spec lo (mulWideLo hi eps) 0
  rw [hco0, Nat.add_zero] at hc1
  have hc1Le := addCarryOut_le_one lo (mulWideLo hi eps) 0
  have hp1HiBound : (mulWideHi hi eps).toNat < 2 ^ 39 - 1 := by
    have hmul : hi.toNat * eps.toNat ≤ (2 ^ 64 - 1) * (2 ^ 39 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h1 := Nat.mul_le_mul_right (2 ^ 64) (Nat.le_refl (mulWideHi hi eps).toNat)
    omega
  have hh1N : (mulWideHi hi eps + addCarryOut lo (mulWideLo hi eps) 0).toNat =
      (mulWideHi hi eps).toNat + (addCarryOut lo (mulWideLo hi eps) 0).toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hh1Lt : (mulWideHi hi eps + addCarryOut lo (mulWideLo hi eps) 0).toNat < 2 ^ 39 := by omega
  have hfold1 : (addCarryLo lo (mulWideLo hi eps) 0).toNat +
      (mulWideHi hi eps + addCarryOut lo (mulWideLo hi eps) 0).toNat * 2 ^ 64 =
      lo.toNat + hi.toNat * eps.toNat := by
    rw [hh1N, Nat.add_mul]
    calc (addCarryLo lo (mulWideLo hi eps) 0).toNat +
          ((mulWideHi hi eps).toNat * 2 ^ 64 + (addCarryOut lo (mulWideLo hi eps) 0).toNat * 2 ^ 64)
        = ((addCarryLo lo (mulWideLo hi eps) 0).toNat +
            (addCarryOut lo (mulWideLo hi eps) 0).toNat * 2 ^ 64) +
            (mulWideHi hi eps).toNat * 2 ^ 64 := by
            rw [Nat.add_comm ((mulWideHi hi eps).toNat * 2 ^ 64), ← Nat.add_assoc]
      _ = lo.toNat + (mulWideLo hi eps).toNat + (mulWideHi hi eps).toNat * 2 ^ 64 := by rw [hc1]
      _ = lo.toNat + ((mulWideLo hi eps).toNat + (mulWideHi hi eps).toNat * 2 ^ 64) :=
            Nat.add_assoc ..
      _ = lo.toNat + hi.toNat * eps.toNat := by rw [hm1]
  -- Fold 2
  let s1 := addCarryLo lo (mulWideLo hi eps) 0
  let h1 := mulWideHi hi eps + addCarryOut lo (mulWideLo hi eps) 0
  have hm2 := mulWide_spec h1 eps
  have hc2 := addCarry_spec s1 (mulWideLo h1 eps) 0
  rw [hco0, Nat.add_zero] at hc2
  have hc2Le := addCarryOut_le_one s1 (mulWideLo h1 eps) 0
  have hs1Lt := UInt64.toNat_lt s1
  have hp14 : (2 : Nat) ^ 14 = 16384 := by decide
  have hp54 : (2 : Nat) ^ 54 = 18014398509481984 := by decide
  have hp2HiBound : (mulWideHi h1 eps).toNat < 2 ^ 14 := by
    have hmul : h1.toNat * eps.toNat ≤ (2 ^ 39 - 1) * (2 ^ 39 - 1) :=
      Nat.mul_le_mul (Nat.le_pred_of_lt hh1Lt) (Nat.le_pred_of_lt hepsLt)
    have hlt2 : (2 ^ 39 - 1) * (2 ^ 39 - 1) < 2 ^ 14 * 2 ^ 64 := by
      rw [hp14, hpow, he39]; decide
    have hmul2 : (mulWideHi h1 eps).toNat * 2 ^ 64 < 2 ^ 14 * 2 ^ 64 := by
      have := Nat.le_add_left ((mulWideHi h1 eps).toNat * 2 ^ 64) (mulWideLo h1 eps).toNat
      rw [hm2] at this
      exact Nat.lt_of_le_of_lt (Nat.le_trans this hmul) hlt2
    exact Nat.lt_of_mul_lt_mul_right hmul2
  have hh2N : (mulWideHi h1 eps + addCarryOut s1 (mulWideLo h1 eps) 0).toNat =
      (mulWideHi h1 eps).toNat + (addCarryOut s1 (mulWideLo h1 eps) 0).toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hh2Lt : (mulWideHi h1 eps + addCarryOut s1 (mulWideLo h1 eps) 0).toNat < 2 ^ 14 + 1 := by
    omega
  have hfold2 : (addCarryLo s1 (mulWideLo h1 eps) 0).toNat +
      (mulWideHi h1 eps + addCarryOut s1 (mulWideLo h1 eps) 0).toNat * 2 ^ 64 =
      s1.toNat + h1.toNat * eps.toNat := by
    rw [hh2N, Nat.add_mul]
    calc (addCarryLo s1 (mulWideLo h1 eps) 0).toNat +
          ((mulWideHi h1 eps).toNat * 2 ^ 64 + (addCarryOut s1 (mulWideLo h1 eps) 0).toNat * 2 ^ 64)
        = ((addCarryLo s1 (mulWideLo h1 eps) 0).toNat +
            (addCarryOut s1 (mulWideLo h1 eps) 0).toNat * 2 ^ 64) +
            (mulWideHi h1 eps).toNat * 2 ^ 64 := by
            rw [Nat.add_comm ((mulWideHi h1 eps).toNat * 2 ^ 64), ← Nat.add_assoc]
      _ = s1.toNat + (mulWideLo h1 eps).toNat + (mulWideHi h1 eps).toNat * 2 ^ 64 := by rw [hc2]
      _ = s1.toNat + ((mulWideLo h1 eps).toNat + (mulWideHi h1 eps).toNat * 2 ^ 64) :=
            Nat.add_assoc ..
      _ = s1.toNat + h1.toNat * eps.toNat := by rw [hm2]
  -- Fold 3
  let s2 := addCarryLo s1 (mulWideLo h1 eps) 0
  let h2 := mulWideHi h1 eps + addCarryOut s1 (mulWideLo h1 eps) 0
  have hs2Lt := UInt64.toNat_lt s2
  have ht3Lt : h2.toNat * eps.toNat < 2 ^ 54 := by
    have hmul : h2.toNat * eps.toNat ≤ 2 ^ 14 * (2 ^ 39 - 1) :=
      Nat.mul_le_mul (Nat.le_of_lt_succ hh2Lt) (Nat.le_pred_of_lt hepsLt)
    have hlt2 : 2 ^ 14 * (2 ^ 39 - 1) < 2 ^ 54 := by rw [hp14, he39, hp54]; decide
    exact Nat.lt_of_le_of_lt hmul hlt2
  have ht3N : (h2 * eps).toNat = h2.toNat * eps.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have hc3 := addCarry_spec s2 (h2 * eps) 0
  rw [hco0, Nat.add_zero] at hc3
  have hc3Le := addCarryOut_le_one s2 (h2 * eps) 0
  have hmodEq : (lo.toNat + hi.toNat * 2 ^ 64) % modU.toNat =
      ((addCarryLo s2 (h2 * eps) 0).toNat +
       (addCarryOut s2 (h2 * eps) 0).toNat * 2 ^ 64) % modU.toNat := by
    rw [fold_mod_eq lo.toNat hi.toNat eps.toNat modU.toNat hmod (by omega)]
    rw [← hfold1]
    rw [fold_mod_eq s1.toNat h1.toNat eps.toNat modU.toNat hmod (by omega)]
    rw [← hfold2]
    rw [fold_mod_eq s2.toNat h2.toNat eps.toNat modU.toNat hmod (by omega)]
    rw [← ht3N, ← hc3]
  unfold reduce128Sub
  dsimp only
  change (if addCarryOut s2 (h2 * eps) 0 < 1 then canonMod modU (addCarryLo s2 (h2 * eps) 0)
          else addCarryLo s2 (h2 * eps) 0 + eps).toNat < modU.toNat ∧ _
  by_cases hc : addCarryOut s2 (h2 * eps) 0 < 1
  · rw [ite_eq_left hc]
    have hc0 := (carry_lt_one_iff _).mp hc
    rw [hmodEq, hc0, Nat.zero_mul, Nat.add_zero]
    exact ⟨canonMod_lt modU _ hpos hhalf, canonMod_toNat modU _ hpos hhalf⟩
  · rw [ite_eq_right hc]
    have hcNe := mt (carry_lt_one_iff _).mpr hc
    have hc1 : (addCarryOut s2 (h2 * eps) 0).toNat = 1 := by omega
    rw [hc1, Nat.one_mul] at hc3 hmodEq
    have hs3Lt : (addCarryLo s2 (h2 * eps) 0).toNat < 2 ^ 54 := by omega
    have hrN : (addCarryLo s2 (h2 * eps) 0 + eps).toNat =
        (addCarryLo s2 (h2 * eps) 0).toNat + eps.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hrLt : (addCarryLo s2 (h2 * eps) 0 + eps).toNat < modU.toNat := by omega
    refine ⟨hrLt, ?_⟩
    rw [hmodEq, fold_mod_eq _ 1 eps.toNat modU.toNat hmod (by omega), Nat.one_mul, ← hrN,
      Nat.mod_eq_of_lt hrLt]

theorem toNat_reduce128Sub (eps modU lo hi : UInt64)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat) :
    (reduce128Sub eps modU lo hi).toNat = (lo.toNat + hi.toNat * 2 ^ 64) % modU.toNat :=
  (reduce128Sub_spec eps modU lo hi hepsPos hepsLt hmod).2

theorem reduce128Sub_lt (eps modU lo hi : UInt64)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat) :
    (reduce128Sub eps modU lo hi).toNat < modU.toNat :=
  (reduce128Sub_spec eps modU lo hi hepsPos hepsLt hmod).1

theorem mulMod_spec (eps modU a b : UInt64)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat) :
    (mulMod eps modU a b).toNat < modU.toNat ∧
    (mulMod eps modU a b).toNat = (a.toNat * b.toNat) % modU.toNat := by
  unfold mulMod
  have ⟨hlt, heq⟩ := reduce128Sub_spec eps modU (mulWideLo a b) (mulWideHi a b) hepsPos hepsLt hmod
  rw [mulWide_spec] at heq
  exact ⟨hlt, heq⟩

theorem sqrNMod_spec (eps modU x : UInt64) (k : Nat)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat) :
    (sqrNMod eps modU x k).toNat < modU.toNat ∧
    (sqrNMod eps modU x k).toNat = x.toNat ^ (2 ^ k) % modU.toNat := by
  have ⟨hpos, hhalf⟩ := modU_half_of_eps eps modU hepsLt hmod
  induction k generalizing x with
  | zero =>
    unfold sqrNMod
    rw [Nat.pow_zero, Nat.pow_one]
    exact ⟨canonMod_lt modU x hpos hhalf, canonMod_toNat modU x hpos hhalf⟩
  | succ k' ih =>
    unfold sqrNMod
    have ⟨hmlt, hmeq⟩ := mulMod_spec eps modU x x hepsPos hepsLt hmod
    have ⟨hihlt, hiheq⟩ := ih (mulMod eps modU x x)
    refine ⟨hihlt, ?_⟩
    rw [hiheq, hmeq, ← Nat.pow_mod (x.toNat * x.toNat) (2 ^ k'), ← Nat.pow_two, ← Nat.pow_mul]
    have hpow : 2 * 2 ^ k' = 2 ^ (k' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]

/-- Canonical version of `powModFuel_spec`. -/
theorem powModFuel_spec (eps modU acc base : UInt64) (exp fuel : Nat)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat)
    (hacc : acc.toNat < modU.toNat)
    (hfuel : exp < fuel) :
    (powModFuel eps modU acc base exp fuel).toNat < modU.toNat ∧
    (powModFuel eps modU acc base exp fuel).toNat =
      (acc.toNat * base.toNat ^ exp) % modU.toNat := by
  induction fuel generalizing acc base exp with
  | zero => omega
  | succ fuel' ih =>
    unfold powModFuel
    by_cases h0 : exp = 0
    · rw [ite_eq_left h0, h0, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hacc]
      exact ⟨hacc, rfl⟩
    · rw [ite_eq_right h0]
      have hdiv : exp / 2 < fuel' := by omega
      have ⟨hsqLt, hsqEq⟩ := mulMod_spec eps modU base base hepsPos hepsLt hmod
      by_cases hodd : exp % 2 = 1
      · rw [ite_eq_left hodd]
        have ⟨hmLt, hmEq⟩ := mulMod_spec eps modU acc base hepsPos hepsLt hmod
        have ⟨hihLt, hihEq⟩ := ih (mulMod eps modU acc base) (mulMod eps modU base base)
          (exp / 2) hmLt hdiv
        refine ⟨hihLt, ?_⟩
        rw [hihEq, hmEq, hsqEq]
        rw [Nat.mul_mod ((acc.toNat * base.toNat) % modU.toNat), Nat.mod_mod, ← Nat.mul_mod]
        have hsqPow : (base.toNat * base.toNat % modU.toNat) ^ (exp / 2) % modU.toNat =
            base.toNat ^ (2 * (exp / 2)) % modU.toNat := by
          rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
        rw [Nat.mul_mod (acc.toNat * base.toNat), hsqPow, ← Nat.mul_mod]
        have he : exp = 1 + 2 * (exp / 2) := by omega
        calc (acc.toNat * base.toNat * base.toNat ^ (2 * (exp / 2))) % modU.toNat
            = (acc.toNat * (base.toNat ^ 1 * base.toNat ^ (2 * (exp / 2)))) % modU.toNat := by
                rw [Nat.pow_one, Nat.mul_assoc]
          _ = (acc.toNat * base.toNat ^ exp) % modU.toNat := by
                rw [← Nat.pow_add, ← he]
      · rw [ite_eq_right hodd]
        have ⟨hihLt, hihEq⟩ := ih acc (mulMod eps modU base base) (exp / 2) hacc hdiv
        refine ⟨hihLt, ?_⟩
        rw [hihEq, hsqEq]
        have hsqPow : (base.toNat * base.toNat % modU.toNat) ^ (exp / 2) % modU.toNat =
            base.toNat ^ (2 * (exp / 2)) % modU.toNat := by
          rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
        rw [Nat.mul_mod acc.toNat, hsqPow, ← Nat.mul_mod]
        have he : exp = 2 * (exp / 2) := by omega
        rw [← he]

theorem invPow2Mod_spec (eps modU : UInt64) (k : Nat)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat)
    (hodd : modU.toNat % 2 = 1) :
    (invPow2Mod eps modU k).toNat < modU.toNat ∧
    (2 ^ k * (invPow2Mod eps modU k).toNat) % modU.toNat = 1 := by
  have ⟨hpos, _⟩ := modU_half_of_eps eps modU hepsLt hmod
  have hpow := pow2_64_eq
  have he39 := pow2_39_eq
  have h1lt : 1 < modU.toNat := by omega
  have h1ltU : (1 : UInt64).toNat < modU.toNat := h1lt
  unfold invPow2Mod
  have ⟨hlt, heq⟩ := powModFuel_spec eps modU 1 (inv2Mod modU) k (k + 1)
    hepsPos hepsLt hmod h1ltU (Nat.lt_succ_self k)
  refine ⟨hlt, ?_⟩
  rw [heq]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1, Nat.one_mul, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_pow]
  have hinv2 : (inv2Mod modU).toNat = modU.toNat / 2 + 1 := by
    unfold inv2Mod
    have hshr : (modU >>> 1).toNat = modU.toNat / 2 := by
      rw [toNat_shr modU 1 (by decide)]
      have h1' : (1 : UInt64).toNat = 1 := rfl
      rw [h1', Nat.pow_one]
    rw [UInt64.toNat_add, hshr, h1, Nat.mod_eq_of_lt (by omega)]
  have htwo : (2 * (inv2Mod modU).toNat) % modU.toNat = 1 := by
    rw [hinv2]
    have hm : 2 * (modU.toNat / 2 + 1) = 1 + modU.toNat := by omega
    rw [hm, Nat.add_mod_right, Nat.mod_eq_of_lt h1lt]
  rw [Nat.pow_mod, htwo, Nat.one_pow, Nat.mod_eq_of_lt h1lt]

/-! ## Section 2: Primes `p₁, p₂, p₃`, Primitive Roots, and Exact 3-Prime Garner CRT -/

abbrev p1 : Nat := 18446744069414584321
abbrev p2 : Nat := 18446744056529682433
abbrev p3 : Nat := 18446743824601448449

theorem eps1_spec : 0 < eps1.toNat ∧ eps1.toNat < 2 ^ 39 ∧ modU1.toNat = 2 ^ 64 - eps1.toNat ∧
    modU1.toNat = p1 ∧ p1 % 2 = 1 := by decide
theorem eps2_spec : 0 < eps2.toNat ∧ eps2.toNat < 2 ^ 39 ∧ modU2.toNat = 2 ^ 64 - eps2.toNat ∧
    modU2.toNat = p2 ∧ p2 % 2 = 1 := by decide
theorem eps3_spec : 0 < eps3.toNat ∧ eps3.toNat < 2 ^ 39 ∧ modU3.toNat = 2 ^ 64 - eps3.toNat ∧
    modU3.toNat = p3 ∧ p3 % 2 = 1 := by decide

theorem p1_prime : IsPrime p1 := Goldilocks.goldilocks_prime

private theorem isPrime_331 : IsPrime 331 := by
  have hpr : HasPrimRoot 331 3 := by
    apply hasPrimRoot_of_factors 331 3 [2, 3, 5, 11] (by decide) (by decide)
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact isPrime_of_checkSmallPrime (by decide)
    · exact pow_mod_eq_of_cert 331 3 (331 - 1) 1 [(1, 3), (4, 280), (10, 1)] (by decide) rfl
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · have h := pow_mod_eq_of_cert 331 3 ((331 - 1) / 2) 330 [(10, 131), (5, 330)] (by decide) rfl
        rw [h]; decide
      · have h := pow_mod_eq_of_cert 331 3 ((331 - 1) / 3) 299 [(6, 67), (14, 299)] (by decide) rfl
        rw [h]; decide
      · have h := pow_mod_eq_of_cert 331 3 ((331 - 1) / 5) 64 [(4, 81), (2, 64)] (by decide) rfl
        rw [h]; decide
      · have h := pow_mod_eq_of_cert 331 3 ((331 - 1) / 11) 270 [(1, 3), (14, 270)] (by decide) rfl
        rw [h]; decide
  exact isPrime_of_primRoot hpr

private theorem isPrime_353 : IsPrime 353 := by
  have hpr : HasPrimRoot 353 3 := by
    apply hasPrimRoot_of_factors 353 3 [2, 2, 2, 2, 2, 11] (by decide) (by decide)
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact isPrime_of_checkSmallPrime (by decide)
    · exact pow_mod_eq_of_cert 353 3 (353 - 1) 1 [(1, 3), (6, 304), (0, 1)] (by decide) rfl
    · intro r hr
      have h2 : (3 : Nat) ^ ((353 - 1) / 2) % 353 ≠ 1 := by
        have h := pow_mod_eq_of_cert 353 3 ((353 - 1) / 2) 352 [(11, 294), (0, 352)] (by decide) rfl
        rw [h]; decide
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h2
      · exact h2
      · exact h2
      · exact h2
      · exact h2
      · have h := pow_mod_eq_of_cert 353 3 ((353 - 1) / 11) 140 [(2, 9), (0, 140)] (by decide) rfl
        rw [h]; decide
  exact isPrime_of_primRoot hpr

private theorem isPrime_29389 : IsPrime 29389 := by
  have hpr : HasPrimRoot 29389 2 := by
    apply hasPrimRoot_of_factors 29389 2 [2, 2, 3, 31, 79] (by decide) (by decide)
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact isPrime_of_checkSmallPrime (by decide)
    · exact pow_mod_eq_of_cert 29389 2 (29389 - 1) 1
        [(7, 128), (2, 88), (12, 24053), (12, 1)] (by decide) rfl
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · have h := pow_mod_eq_of_cert 29389 2 ((29389 - 1) / 2) 29388
          [(3, 8), (9, 17476), (6, 8440), (6, 29388)] (by decide) rfl
        rw [h]; decide
      · have h := pow_mod_eq_of_cert 29389 2 ((29389 - 1) / 2) 29388
          [(3, 8), (9, 17476), (6, 8440), (6, 29388)] (by decide) rfl
        rw [h]; decide
      · have h := pow_mod_eq_of_cert 29389 2 ((29389 - 1) / 3) 22908
          [(2, 4), (6, 3712), (4, 1524), (4, 22908)] (by decide) rfl
        rw [h]; decide
      · have h := pow_mod_eq_of_cert 29389 2 ((29389 - 1) / 31) 4824
          [(3, 8), (11, 11126), (4, 4824)] (by decide) rfl
        rw [h]; decide
      · have h := pow_mod_eq_of_cert 29389 2 ((29389 - 1) / 79) 6640
          [(1, 2), (7, 12743), (4, 6640)] (by decide) rfl
        rw [h]; decide
  exact isPrime_of_primRoot hpr

private def p2Factors : List Nat :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   3, 3, 7, 11, 31, 151, 331]

private def p3Factors : List Nat :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   3, 3, 23, 353, 29389]

/-- Generator `10` is a primitive root modulo `p₂ = 2^64 - 4 * 2^32 + 1`. -/
theorem p2_primRoot : HasPrimRoot p2 10 := by
  apply hasPrimRoot_of_factors p2 10 p2Factors (by decide) (by decide)
  · intro r hr
    simp only [p2Factors, List.mem_cons, List.not_mem_nil, or_false] at hr
    by_cases h331 : r = 331
    · subst h331; exact isPrime_331
    · rcases hr with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd rfl h331 | exact isPrime_of_checkSmallPrime (by decide)
  · exact pow_mod_eq_of_cert p2 10 (p2 - 1) 1
      [(15, 1000000000000000), (15, 11911241357160155987), (15, 15154910073064016708),
       (15, 17585679882380142138), (15, 3931386203009114047), (15, 344564841466468507),
       (15, 8009676942139866675), (12, 9250378454391169702), (0, 2997013778145393899),
       (0, 10546379127569381875), (0, 7391627980840327614), (0, 13411782404561976566),
       (0, 2551094903968242672), (0, 1885417118967681750), (0, 14770582847055432363), (0, 1)]
      (by decide) rfl
  · intro r hr
    have h2 : (10 : Nat) ^ ((p2 - 1) / 2) % p2 ≠ 1 := by
      have h := pow_mod_eq_of_cert p2 10 ((p2 - 1) / 2) 18446744056529682432
        [(7, 10000000), (15, 10254262630437039064), (15, 7431202155743130427),
         (15, 14354190796224417275), (15, 9432279481209435638), (15, 2847466243431546061),
         (15, 14345122421346054929), (14, 16066894459989355699), (0, 10058931270353816025),
         (0, 15811218209749987497), (0, 9283827809970865086), (0, 3098707799722396557),
         (0, 14792374405362634223), (0, 6154681394908582640), (0, 18004463517987380651),
         (0, 18446744056529682432)] (by decide) rfl
      rw [h]; decide
    have h3 : (10 : Nat) ^ ((p2 - 1) / 3) % p2 ≠ 1 := by
      have h := pow_mod_eq_of_cert p2 10 ((p2 - 1) / 3) 4909109449160095961
        [(5, 100000), (5, 4313533683654405989), (5, 15800081934691139474),
         (5, 2430655336827705855), (5, 16078439518880310924), (5, 11472658051317985616),
         (5, 10492870707087633476), (4, 13229883646614227146), (0, 6869946764083149316),
         (0, 9585331940619567941), (0, 10785830441233893606), (0, 18049929669674937782),
         (0, 11479021500266774636), (0, 4378269430614254937), (0, 15727128138531497105),
         (0, 4909109449160095961)] (by decide) rfl
      rw [h]; decide
    simp only [p2Factors, List.mem_cons, List.not_mem_nil, or_false] at hr
    by_cases hr2 : r = 2
    · subst hr2; exact h2
    by_cases hr3 : r = 3
    · subst hr3; exact h3
    rcases hr with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hr2 | exact absurd rfl hr3 | skip
    · have h := pow_mod_eq_of_cert p2 10 ((p2 - 1) / 7) 18135572291065179362
        [(2, 100), (4, 12517931625175357873), (9, 16319007116262325972),
         (2, 5279267440805064243), (4, 14687431232022901310), (9, 4007997882432302498),
         (2, 3267727312008480307), (4, 14053513048731541191), (0, 850859410376903462),
         (0, 16666034772721703740), (0, 8708903735902599139), (0, 7407121536749799758),
         (0, 2332220585164362272), (0, 16606241806523198776), (0, 6982077254464044415),
         (0, 18135572291065179362)] (by decide) rfl
      rw [h]; decide
    · have h := pow_mod_eq_of_cert p2 10 ((p2 - 1) / 11) 16906711788340648372
        [(1, 10), (7, 200469552591530707), (4, 5111019336780402102),
         (5, 10391844747027478748), (13, 3399504661376987983), (1, 1728548477161907885),
         (7, 10161120177917059479), (4, 6041811682967634318), (0, 11532976159014280597),
         (0, 7982752088715294438), (0, 1873023032113938088), (0, 2485005900458327282),
         (0, 1654118705725491772), (0, 4658389716002526334), (0, 10944412014158977140),
         (0, 16906711788340648372)] (by decide) rfl
      rw [h]; decide
    · have h := pow_mod_eq_of_cert p2 10 ((p2 - 1) / 31) 1322453430792558730
        [(8, 100000000), (4, 8654429331919314396), (2, 14861719840076486757),
         (1, 16356076402723977758), (0, 3126835263025398036), (8, 2423805142112938690),
         (4, 1413935626349226365), (0, 10808996952094665563), (0, 12961140410310767794),
         (0, 10910644943585012420), (0, 5589330787775394657), (0, 7223154845918181010),
         (0, 10033747335319643065), (0, 16382401761912583427), (0, 1322453430792558730)]
        (by decide) rfl
      rw [h]; decide
    · have h := pow_mod_eq_of_cert p2 10 ((p2 - 1) / 151) 2442396011086095377
        [(1, 10), (11, 12447167810101367236), (2, 3644281660235268422),
         (0, 9975665580620000116), (3, 7975818068177315752), (6, 12342186995435118734),
         (4, 3468019439851830497), (0, 6109940093948667279), (0, 16126708129948326994),
         (0, 6545921962200825428), (0, 2779271452206552372), (0, 2672665661651595862),
         (0, 2599257492389919842), (0, 9332010900652582182), (0, 2442396011086095377)]
        (by decide) rfl
      rw [h]; decide
    · have h := pow_mod_eq_of_cert p2 10 ((p2 - 1) / 331) 11207923402785514401
        [(12, 1000000000000), (5, 17145531773787850254), (15, 8716608147345621293),
         (14, 6894797215595738329), (7, 7366093456800203123), (4, 6869321221781943872),
         (0, 1755583785785438514), (0, 15360020018581763701), (0, 13294231115259973912),
         (0, 16555699804009491103), (0, 15822018525711540941), (0, 8976531509754562286),
         (0, 11241544577531581496), (0, 11207923402785514401)] (by decide) rfl
      rw [h]; decide

/-- `p₂ = 2^64 - 4 * 2^32 + 1` is prime. -/
theorem p2_prime : IsPrime p2 := isPrime_of_primRoot p2_primRoot

/-- Generator `17` is a primitive root modulo `p₃ = 2^64 - 58 * 2^32 + 1`. -/
theorem p3_primRoot : HasPrimRoot p3 17 := by
  apply hasPrimRoot_of_factors p3 17 p3Factors (by decide) (by decide)
  · intro r hr
    simp only [p3Factors, List.mem_cons, List.not_mem_nil, or_false] at hr
    by_cases h29 : r = 29389
    · subst h29; exact isPrime_29389
    by_cases h353 : r = 353
    · subst h353; exact isPrime_353
    rcases hr with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl h29 | exact absurd rfl h353 | exact isPrime_of_checkSmallPrime (by decide)
  · exact pow_mod_eq_of_cert p3 17 (p3 - 1) 1
      [(15, 2862423051509815793), (15, 1056565897039868879), (15, 17368474986812735855),
       (15, 8449949473364662813), (15, 6596788059838988669), (15, 16201623583538189853),
       (12, 13212493596176811556), (6, 17692348514595601287), (0, 12863978581590468401),
       (0, 6103391801692408556), (0, 185293637592872989), (0, 14530146003611598223),
       (0, 12314021090931175653), (0, 3426883688475121214), (0, 15130144634955955525), (0, 1)]
      (by decide) rfl
  · intro r hr
    have h2 : (17 : Nat) ^ ((p3 - 1) / 2) % p3 ≠ 1 := by
      have h := pow_mod_eq_of_cert p3 17 ((p3 - 1) / 2) 18446743824601448448
        [(7, 410338673), (15, 7538081248014325476), (15, 10102862404225135282),
         (15, 218305759080863712), (15, 14954037338364586793), (15, 15077468508556489959),
         (14, 16683585652413860684), (3, 8196056441320966731), (0, 12137812609757233825),
         (0, 15379208345772754846), (0, 3502375657302355418), (0, 4793408130138183740),
         (0, 1902964595642445760), (0, 3987178473062154994), (0, 12395037495867188202),
         (0, 18446743824601448448)] (by decide) rfl
      rw [h]; decide
    have h3 : (17 : Nat) ^ ((p3 - 1) / 3) % p3 ≠ 1 := by
      have h := pow_mod_eq_of_cert p3 17 ((p3 - 1) / 3) 2136144942761289303
        [(5, 1419857), (5, 6808062591439815842), (5, 4055685218058280858),
         (5, 11233836618103345643), (5, 7835174780347678011), (5, 4679313009164216624),
         (4, 1051139005088585624), (2, 8158761997538867377), (0, 14248265419945811378),
         (0, 7093400758624634179), (0, 6384140018279655408), (0, 6709910668501337973),
         (0, 8540088688743897892), (0, 8849369165710236631), (0, 10330216051989153041),
         (0, 2136144942761289303)] (by decide) rfl
      rw [h]; decide
    simp only [p3Factors, List.mem_cons, List.not_mem_nil, or_false] at hr
    by_cases hr2 : r = 2
    · subst hr2; exact h2
    by_cases hr3 : r = 3
    · subst hr3; exact h3
    rcases hr with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hr2 | exact absurd rfl hr3 | skip
    · have h := pow_mod_eq_of_cert p3 17 ((p3 - 1) / 23) 4796998902914669353
        [(11, 34271896307633), (2, 1411635910965696153), (1, 11399783411573001840),
         (6, 18253492868991358179), (4, 9546629735552505889), (2, 7969990525854406569),
         (10, 16085611915492783876), (0, 15634565585644906127), (0, 1834773020985988447),
         (0, 9654349896225313011), (0, 1245169164627953180), (0, 3138197699340269018),
         (0, 11866706996622616556), (0, 2599195359400903612), (0, 4796998902914669353)]
        (by decide) rfl
      rw [h]; decide
    · have h := pow_mod_eq_of_cert p3 17 ((p3 - 1) / 353) 15691002128944289811
        [(11, 34271896307633), (9, 2637620556391944660), (10, 4734400166927945521),
         (7, 6817195451255815317), (8, 7757347347615896799), (6, 6346967916620269121),
         (0, 17926929668663751366), (0, 18237023608273241927), (0, 17687172777569139045),
         (0, 7725565945310275848), (0, 14940384242994997189), (0, 125565816725943582),
         (0, 16461731519513234195), (0, 15691002128944289811)] (by decide) rfl
      rw [h]; decide
    · have h := pow_mod_eq_of_cert p3 17 ((p3 - 1) / 29389) 12521303088304625557
        [(2, 289), (3, 1660945109070613162), (10, 7065071305335816953),
         (13, 18159254977328593265), (14, 1694641293230265079), (0, 8192862170879911760),
         (0, 12889458458395852139), (0, 3589542923716999449), (0, 8419236568099887945),
         (0, 15467413489661121837), (0, 1188743607017529293), (0, 14832389577750089166),
         (0, 12521303088304625557)] (by decide) rfl
      rw [h]; decide

/-- `p₃ = 2^64 - 58 * 2^32 + 1` is prime. -/
theorem p3_prime : IsPrime p3 := isPrime_of_primRoot p3_primRoot

/-- Compute `x ^ (2 ^ k) mod p` recursively by squaring (for kernel root checks). -/
private def sqPowMod (p x : Nat) : Nat → Nat
  | 0 => x % p
  | k + 1 => sqPowMod p ((x * x) % p) k

private theorem sqPowMod_eq (p x : Nat) : ∀ k, sqPowMod p x k = x ^ (2 ^ k) % p
  | 0 => by simp only [sqPowMod, Nat.pow_zero, Nat.pow_one]
  | k + 1 => by
    unfold sqPowMod
    rw [sqPowMod_eq p ((x * x) % p) k, ← Nat.pow_mod (x * x) (2 ^ k), ← Nat.pow_two,
      ← Nat.pow_mul]
    have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]

theorem w1_root_spec :
    w1.toNat ^ (2 ^ 31) % p1 = p1 - 1 ∧ (w1.toNat * iw1.toNat) % p1 = 1 := by
  refine ⟨?_, by decide⟩
  rw [← sqPowMod_eq p1 w1.toNat 31]; decide

theorem w2_root_spec :
    w2.toNat ^ (2 ^ 31) % p2 = p2 - 1 ∧ (w2.toNat * iw2.toNat) % p2 = 1 := by
  refine ⟨?_, by decide⟩
  rw [← sqPowMod_eq p2 w2.toNat 31]; decide

theorem w3_root_spec :
    w3.toNat ^ (2 ^ 31) % p3 = p3 - 1 ∧ (w3.toNat * iw3.toNat) % p3 = 1 := by
  refine ⟨?_, by decide⟩
  rw [← sqPowMod_eq p3 w3.toNat 31]; decide

private theorem coprime_of_isPrime_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.Coprime p q := by
  unfold Nat.Coprime
  rcases hp.2 (Nat.gcd p q) (Nat.gcd_dvd_left p q) with h1 | hEq
  · exact h1
  · have hpdvd : p ∣ q := hEq ▸ Nat.gcd_dvd_right p q
    rcases hq.2 p hpdvd with hq1 | hqp
    · have := hp.1; omega
    · exact absurd hqp hne

private theorem dvd_sub_of_mod_eq {a b m : Nat} (hle : b ≤ a) (hm : a % m = b % m) :
    m ∣ (a - b) := by
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  refine ⟨a / m - b / m, ?_⟩
  rw [Nat.mul_sub]
  omega

/-- **Exact 3-prime Garner CRT uniqueness and reconstruction**: for any `C < p₁ * p₂ * p₃`,
Garner's formula reconstructs `C` exactly from `(C % p₁, C % p₂, C % p₃)`. -/
theorem garner3_exact (C : Nat) (hC : C < p1 * p2 * p3) :
    let r1 := C % p1
    let r2 := C % p2
    let r3 := C % p3
    let x1 := r1
    let x2 := (((r2 + p2 - x1 % p2) % p2) * inv12.toNat) % p2
    let x3 := (((r3 + p3 - (x1 + p1 * x2) % p3) % p3) * inv123.toNat) % p3
    x1 + p1 * x2 + p1 * p2 * x3 = C := by
  dsimp only
  let r1 := C % p1
  let r2 := C % p2
  let r3 := C % p3
  let x1 := r1
  let x2 := (((r2 + p2 - x1 % p2) % p2) * inv12.toNat) % p2
  let x3 := (((r3 + p3 - (x1 + p1 * x2) % p3) % p3) * inv123.toNat) % p3
  have hx1Lt : x1 < p1 := Nat.mod_lt C (by decide)
  have hx2Lt : x2 < p2 := Nat.mod_lt _ (by decide)
  have hx3Lt : x3 < p3 := Nat.mod_lt _ (by decide)
  have hinv12 : (p1 * inv12.toNat) % p2 = 1 := by decide
  have hinv123 : (p1 * p2 * inv123.toNat) % p3 = 1 := by decide
  have h12Bound : x1 + p1 * x2 < p1 * p2 := by
    have hmul : p1 * (x2 + 1) ≤ p1 * p2 := Nat.mul_le_mul_left p1 hx2Lt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hC'Lt : x1 + p1 * x2 + p1 * p2 * x3 < p1 * p2 * p3 := by
    have hmul : p1 * p2 * (x3 + 1) ≤ p1 * p2 * p3 := Nat.mul_le_mul_left (p1 * p2) hx3Lt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hmod1 : (x1 + p1 * x2 + p1 * p2 * x3) % p1 = C % p1 := by
    have hassoc : p1 * p2 * x3 = p1 * (p2 * x3) := Nat.mul_assoc p1 p2 x3
    rw [hassoc, Nat.add_assoc, ← Nat.mul_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx1Lt]
  have hsubCancel : ∀ (a b m : Nat), a < m → b < m →
      (b + (a + m - b) % m) % m = a := by
    intro a b m ha hb
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : b + (a + m - b) = a + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have hmod2 : (x1 + p1 * x2 + p1 * p2 * x3) % p2 = C % p2 := by
    have hcomm : p1 * p2 * x3 = (p1 * x3) * p2 := by
      rw [Nat.mul_right_comm]
    rw [hcomm, Nat.add_mul_mod_self_right]
    rw [Nat.add_mod x1 (p1 * x2), Nat.mul_mod p1 x2, Nat.mod_mod, ← Nat.mul_mod]
    have hrearr : p1 * ((r2 + p2 - x1 % p2) % p2 * inv12.toNat) % p2 =
        ((r2 + p2 - x1 % p2) % p2 * (p1 * inv12.toNat)) % p2 := by
      congr 1; exact Nat.mul_left_comm _ _ _
    rw [hrearr, Nat.mul_mod _ (p1 * inv12.toNat), hinv12, Nat.mul_one, Nat.mod_mod, Nat.mod_mod]
    exact hsubCancel r2 (x1 % p2) p2 (Nat.mod_lt C (by decide)) (Nat.mod_lt x1 (by decide))
  have hmod3 : (x1 + p1 * x2 + p1 * p2 * x3) % p3 = C % p3 := by
    let s12 := x1 + p1 * x2
    have hstep : (s12 + p1 * p2 * x3) % p3 =
        (s12 % p3 + (p1 * p2 * x3) % p3) % p3 := Nat.add_mod s12 (p1 * p2 * x3) p3
    change (s12 + p1 * p2 * x3) % p3 = r3
    rw [hstep, Nat.mul_mod (p1 * p2) x3]
    have hx3def : x3 = ((r3 + p3 - s12 % p3) % p3 * inv123.toNat) % p3 := rfl
    rw [hx3def, Nat.mod_mod, ← Nat.mul_mod]
    have hrearr : (p1 * p2) * ((r3 + p3 - s12 % p3) % p3 * inv123.toNat) % p3 =
        ((r3 + p3 - s12 % p3) % p3 * (p1 * p2 * inv123.toNat)) % p3 := by
      congr 1; exact Nat.mul_left_comm _ _ _
    rw [hrearr, Nat.mul_mod _ (p1 * p2 * inv123.toNat), hinv123, Nat.mul_one, Nat.mod_mod, Nat.mod_mod]
    exact hsubCancel r3 (s12 % p3) p3 (Nat.mod_lt C (by decide)) (Nat.mod_lt s12 (by decide))
  have hcop12 : Nat.Coprime p1 p2 := coprime_of_isPrime_ne p1_prime p2_prime (by decide)
  have hcop13 : Nat.Coprime p1 p3 := coprime_of_isPrime_ne p1_prime p3_prime (by decide)
  have hcop23 : Nat.Coprime p2 p3 := coprime_of_isPrime_ne p2_prime p3_prime (by decide)
  have hcop123 : Nat.Coprime (p1 * p2) p3 := Nat.Coprime.mul_left hcop13 hcop23
  have hdvd_zero : ∀ a b, a < p1 * p2 * p3 → b < p1 * p2 * p3 → b ≤ a →
      a % p1 = b % p1 → a % p2 = b % p2 → a % p3 = b % p3 → a = b := by
    intro a b ha hb hle hm1 hm2 hm3
    have hd1 : p1 ∣ (a - b) := dvd_sub_of_mod_eq hle hm1
    have hd2 : p2 ∣ (a - b) := dvd_sub_of_mod_eq hle hm2
    have hd3 : p3 ∣ (a - b) := dvd_sub_of_mod_eq hle hm3
    have hd12 : p1 * p2 ∣ (a - b) := hcop12.mul_dvd_of_dvd_of_dvd hd1 hd2
    have hd123 : p1 * p2 * p3 ∣ (a - b) := hcop123.mul_dvd_of_dvd_of_dvd hd12 hd3
    by_cases heq : a - b = 0
    · omega
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero heq) hd123
      omega
  by_cases hle : C ≤ x1 + p1 * x2 + p1 * p2 * x3
  · exact hdvd_zero _ _ hC'Lt hC hle hmod1 hmod2 hmod3
  · exact (hdvd_zero _ _ hC hC'Lt (Nat.le_of_not_le hle) hmod1.symm hmod2.symm hmod3.symm).symm

/-! ## Section 3: Pure-`Nat` Sums, Polynomial Eval, Linear Convolution, and DIF/DIT Specs -/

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

theorem pow155_lt_p1p2p3 : 2 ^ 155 < p1 * p2 * p3 := by
  have h1 : 2 ^ 63 < p1 := by decide
  have h2 : 2 ^ 63 < p2 := by decide
  have h3 : 2 ^ 63 < p3 := by decide
  have h12 : 2 ^ 63 * 2 ^ 63 < p1 * p2 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have h123 : (2 ^ 63 * 2 ^ 63) * 2 ^ 63 < p1 * p2 * p3 := Nat.mul_lt_mul_of_lt_of_lt h12 h3
  have hpow : 2 ^ 155 < (2 ^ 63 * 2 ^ 63) * 2 ^ 63 := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  exact Nat.lt_trans hpow h123

theorem p1p2_lt_pow128 : p1 * p2 < 2 ^ 128 := by
  have h1 : p1 < 2 ^ 64 := by decide
  have h2 : p2 < 2 ^ 64 := by decide
  have hm := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  rwa [← Nat.pow_add] at hm

theorem p1p2p3_lt_pow192 : p1 * p2 * p3 < 2 ^ 192 := by
  have h3 : p3 < 2 ^ 64 := by decide
  have hm := Nat.mul_lt_mul_of_lt_of_lt p1p2_lt_pow128 h3
  rwa [← Nat.pow_add] at hm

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
  | succ k' ih =>
    unfold ditSpec; dsimp only
    split <;> exact Nat.mod_lt _ hp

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

/-! ## Section 4: Array-Level Loop Specifications -/

private theorem limbAt_set_eq {a : Array UInt64} {p : Nat} {v : UInt64} (hp : p < a.size) :
    limbAt (a.set p v hp) p = v := by
  have h1 : p < (a.set p v hp).size := by rw [Array.size_set]; exact hp
  rw [limbAt_of_lt h1, Array.getElem_set_self]

private theorem limbAt_set_ne {a : Array UInt64} {p j : Nat} {v : UInt64} (hp : p < a.size)
    (hne : p ≠ j) : limbAt (a.set p v hp) j = limbAt a j := by
  by_cases hj : j < a.size
  · have h1 : j < (a.set p v hp).size := by rw [Array.size_set]; exact hj
    rw [limbAt_of_lt h1, limbAt_of_lt hj, Array.getElem_set_ne _ _ hne]
  · have h1 : (a.set p v hp).size ≤ j := by rw [Array.size_set]; omega
    rw [limbAt_of_le h1, limbAt_of_le (by omega)]

theorem loadModLoop_spec (modU : UInt64) (a buf : Array UInt64) (i rem : Nat)
    (ha : i + rem ≤ a.size) (hb : i + rem ≤ buf.size)
    (hpos : 0 < modU.toNat) (hhalf : 2 ^ 64 ≤ 2 * modU.toNat) :
    let out := loadModLoop modU a buf i rem ha hb
    (∀ j, i ≤ j → j < i + rem → (limbAt out j).toNat = (limbAt a j).toNat % modU.toNat) ∧
    (∀ j, j < i ∨ i + rem ≤ j → limbAt out j = limbAt buf j) := by
  induction rem generalizing buf i with
  | zero =>
    refine ⟨fun j h1 h2 => by omega, fun j _ => rfl⟩
  | succ rem' ih =>
    unfold loadModLoop
    let v := canonMod modU (a[i]'(by omega))
    let buf' := buf.set i v (by omega)
    have ⟨hmid, hout⟩ := ih buf' (i + 1) (by omega) (by rw [Array.size_set]; omega)
    refine ⟨?_, ?_⟩
    · intro j hj1 hj2
      by_cases hji : j = i
      · subst hji
        rw [hout j (Or.inl (by omega)), limbAt_set_eq (by omega)]
        rw [limbAt_of_lt (a := a) (by omega)]
        exact canonMod_toNat modU (a[j]'(by omega)) hpos hhalf
      · exact hmid j (by omega) (by omega)
    · intro j hj
      rw [hout j (by omega), limbAt_set_ne (by omega) (by omega)]

theorem loadMod_spec (modU : UInt64) (a : Array UInt64) (n : Nat) (h : a.size ≤ n)
    (hpos : 0 < modU.toNat) (hhalf : 2 ^ 64 ≤ 2 * modU.toNat) :
    ∀ j, j < n → (limbAt (loadMod modU a n h) j).toNat = (limbAt a j).toNat % modU.toNat := by
  unfold loadMod
  have ⟨hmid, hout⟩ := loadModLoop_spec modU a (Array.replicate n 0) 0 a.size
    (by omega) (by rw [Array.size_replicate]; omega) hpos hhalf
  intro j hj
  by_cases hja : j < a.size
  · exact hmid j (Nat.zero_le j) (by omega)
  · rw [hout j (Or.inr (by omega))]
    have hjr : j < (Array.replicate n (0 : UInt64)).size := by rw [Array.size_replicate]; exact hj
    rw [limbAt_of_lt hjr, Array.getElem_replicate, limbAt_of_le (a := a) (by omega),
      UInt64.toNat_zero, Nat.zero_mod]

theorem pointwiseMulLoop_spec (eps modU : UInt64) (buf1 buf2 : Array UInt64) (i rem : Nat)
    (h1 : i + rem ≤ buf1.size) (h2 : i + rem ≤ buf2.size)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat) :
    let out := pointwiseMulLoop eps modU buf1 buf2 i rem h1 h2
    (∀ j, i ≤ j → j < i + rem →
      (limbAt out j).toNat = ((limbAt buf1 j).toNat * (limbAt buf2 j).toNat) % modU.toNat) ∧
    (∀ j, j < i ∨ i + rem ≤ j → limbAt out j = limbAt buf1 j) := by
  induction rem generalizing buf1 i with
  | zero => exact ⟨fun j h1' h2' => by omega, fun _ _ => rfl⟩
  | succ rem' ih =>
    unfold pointwiseMulLoop
    let v := mulMod eps modU (buf1[i]'(by omega)) (buf2[i]'(by omega))
    let buf1' := buf1.set i v (by omega)
    have ⟨hmid, hout⟩ := ih buf1' (i + 1) (by rw [Array.size_set]; omega) (by omega)
    refine ⟨?_, ?_⟩
    · intro j hj1 hj2
      by_cases hji : j = i
      · subst hji
        rw [hout j (Or.inl (by omega)), limbAt_set_eq (by omega)]
        rw [limbAt_of_lt (a := buf1) (by omega), limbAt_of_lt (a := buf2) (by omega)]
        exact (mulMod_spec eps modU _ _ hepsPos hepsLt hmod).2
      · have h := hmid j (by omega) (by omega)
        rwa [limbAt_set_ne (by omega) (by omega)] at h
    · intro j hj
      rw [hout j (by omega), limbAt_set_ne (by omega) (by omega)]

theorem pointwiseSqrLoop_spec (eps modU : UInt64) (buf : Array UInt64) (i rem : Nat)
    (h : i + rem ≤ buf.size)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat) :
    let out := pointwiseSqrLoop eps modU buf i rem h
    (∀ j, i ≤ j → j < i + rem →
      (limbAt out j).toNat = ((limbAt buf j).toNat * (limbAt buf j).toNat) % modU.toNat) ∧
    (∀ j, j < i ∨ i + rem ≤ j → limbAt out j = limbAt buf j) := by
  induction rem generalizing buf i with
  | zero => exact ⟨fun j h1' h2' => by omega, fun _ _ => rfl⟩
  | succ rem' ih =>
    unfold pointwiseSqrLoop
    let x := buf[i]'(by omega)
    let buf' := buf.set i (mulMod eps modU x x) (by omega)
    have ⟨hmid, hout⟩ := ih buf' (i + 1) (by rw [Array.size_set]; omega)
    refine ⟨?_, ?_⟩
    · intro j hj1 hj2
      by_cases hji : j = i
      · subst hji
        rw [hout j (Or.inl (by omega)), limbAt_set_eq (by omega),
          limbAt_of_lt (a := buf) (by omega)]
        exact (mulMod_spec eps modU _ _ hepsPos hepsLt hmod).2
      · have h' := hmid j (by omega) (by omega)
        rwa [limbAt_set_ne (by omega) (by omega)] at h'
    · intro j hj
      rw [hout j (by omega), limbAt_set_ne (by omega) (by omega)]

theorem scaleModLoop_spec (eps modU s : UInt64) (buf : Array UInt64) (i rem : Nat)
    (h : i + rem ≤ buf.size)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat) :
    let out := scaleModLoop eps modU s buf i rem h
    (∀ j, i ≤ j → j < i + rem →
      (limbAt out j).toNat = ((limbAt buf j).toNat * s.toNat) % modU.toNat) ∧
    (∀ j, j < i ∨ i + rem ≤ j → limbAt out j = limbAt buf j) := by
  induction rem generalizing buf i with
  | zero => exact ⟨fun j h1' h2' => by omega, fun _ _ => rfl⟩
  | succ rem' ih =>
    unfold scaleModLoop
    let v := mulMod eps modU (buf[i]'(by omega)) s
    let buf' := buf.set i v (by omega)
    have ⟨hmid, hout⟩ := ih buf' (i + 1) (by rw [Array.size_set]; omega)
    refine ⟨?_, ?_⟩
    · intro j hj1 hj2
      by_cases hji : j = i
      · subst hji
        rw [hout j (Or.inl (by omega)), limbAt_set_eq (by omega),
          limbAt_of_lt (a := buf) (by omega)]
        exact (mulMod_spec eps modU _ _ hepsPos hepsLt hmod).2
      · have h' := hmid j (by omega) (by omega)
        rwa [limbAt_set_ne (by omega) (by omega)] at h'
    · intro j hj
      rw [hout j (by omega), limbAt_set_ne (by omega) (by omega)]

theorem difFwdInner_spec (eps modU wlen : UInt64) (buf : Array UInt64)
    (off half : Nat) (hbound : off + (half + half) ≤ buf.size)
    (i rem : Nat) (hrem : i + rem = half) (w : UInt64)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat) :
    let p := modU.toNat
    let out := difFwdInner eps modU wlen buf off half hbound i rem hrem w
    (∀ j, j < rem →
      (limbAt out (off + i + j)).toNat =
        ((limbAt buf (off + i + j)).toNat + (limbAt buf (off + i + j + half)).toNat) % p) ∧
    (∀ j, j < rem →
      (limbAt out (off + i + j + half)).toNat =
        (((limbAt buf (off + i + j)).toNat + p - (limbAt buf (off + i + j + half)).toNat % p) *
         ((w.toNat * wlen.toNat ^ j) % p)) % p) ∧
    (∀ idx, (idx < off + i ∨ (off + half ≤ idx ∧ idx < off + half + i) ∨
      off + (half + half) ≤ idx) → limbAt out idx = limbAt buf idx) := by
  induction rem generalizing buf i w with
  | zero =>
    exact ⟨fun j hj => by omega, fun j hj => by omega, fun _ _ => rfl⟩
  | succ rem' ih =>
    unfold difFwdInner
    let j0 := off + i
    let j1 := j0 + half
    let u := buf[j0]'(by omega)
    let v := buf[j1]'(by omega)
    let s := addMod eps modU u v
    let d := subMod eps modU u v
    let t := mulMod eps modU d w
    let buf1 := buf.set j0 s (by omega)
    let buf2 := buf1.set j1 t (by rw [Array.size_set]; omega)
    let w' := mulMod eps modU w wlen
    have ⟨hlo, hhi, hkeep⟩ := ih buf2 (by rw [Array.size_set, Array.size_set]; omega)
      (i + 1) (by omega) w'
    have hbuf2_eq : ∀ idx, idx ≠ j0 → idx ≠ j1 → limbAt buf2 idx = limbAt buf idx := by
      intro idx h0 h1
      rw [limbAt_set_ne (by rw [Array.size_set]; omega) h1.symm,
        limbAt_set_ne (by omega) h0.symm]
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        have hk0 : limbAt (difFwdInner eps modU wlen buf2 off half
            (by rw [Array.size_set, Array.size_set]; omega) (i + 1) rem' (by omega) w') j0 =
            limbAt buf2 j0 := hkeep j0 (Or.inl (by omega))
        have hstep0 : limbAt buf2 j0 = s := by
          rw [limbAt_set_ne (by rw [Array.size_set]; omega) (by omega), limbAt_set_eq (by omega)]
        have heq0 : off + i + 0 = j0 := Nat.add_zero _
        rw [heq0, hk0, hstep0, limbAt_of_lt (a := buf) (by omega),
            limbAt_of_lt (a := buf) (by omega)]
        exact (addMod_spec eps modU u v hepsPos hepsLt hmod).2
      | succ j' =>
        have he1 : off + i + (j' + 1) = off + (i + 1) + j' := by omega
        rw [he1, hlo j' (by omega),
          hbuf2_eq (off + (i + 1) + j') (by omega) (by omega),
          hbuf2_eq (off + (i + 1) + j' + half) (by omega) (by omega)]
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.pow_zero, Nat.mul_one]
        have hk1 : limbAt (difFwdInner eps modU wlen buf2 off half
            (by rw [Array.size_set, Array.size_set]; omega) (i + 1) rem' (by omega) w') j1 =
            limbAt buf2 j1 := hkeep j1 (Or.inr (Or.inl ⟨by omega, by omega⟩))
        have hstep1 : limbAt buf2 j1 = t := limbAt_set_eq (by rw [Array.size_set]; omega)
        have heq1 : off + i + 0 + half = j1 := by simp only [Nat.add_zero]; rfl
        have h1 : (limbAt (difFwdInner eps modU wlen buf2 off half
            (by rw [Array.size_set, Array.size_set]; omega) (i + 1) rem' (by omega) w') j1).toNat =
            t.toNat := congrArg UInt64.toNat (hk1.trans hstep1)
        rw [heq1, h1, limbAt_of_lt (a := buf) (by omega), limbAt_of_lt (a := buf) (by omega)]
        rw [(mulMod_spec eps modU d w hepsPos hepsLt hmod).2,
          (subMod_spec eps modU u v hepsPos hepsLt hmod).2]
        rw [Nat.mul_mod ((u.toNat + modU.toNat - v.toNat % modU.toNat) % modU.toNat),
          Nat.mod_mod, ← Nat.mul_mod, Nat.mul_mod _ (w.toNat % modU.toNat), Nat.mod_mod,
          ← Nat.mul_mod]
        simp only [Nat.add_zero]; rfl
      | succ j' =>
        have he1 : off + i + (j' + 1) = off + (i + 1) + j' := by omega
        rw [he1, hhi j' (by omega),
          hbuf2_eq (off + (i + 1) + j') (by omega) (by omega),
          hbuf2_eq (off + (i + 1) + j' + half) (by omega) (by omega)]
        congr 2
        rw [Nat.mul_mod w'.toNat, (mulMod_spec eps modU w wlen hepsPos hepsLt hmod).2,
          Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, ← Nat.pow_succ']
    · intro idx hidx
      rw [hkeep idx (by omega), hbuf2_eq idx (by omega) (by omega)]

theorem difFwdBlocks_spec (eps modU wlen : UInt64) (buf : Array UInt64)
    (half off rem : Nat) (hbound : off + rem * (half + half) ≤ buf.size)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat) :
    let p := modU.toNat
    let out := difFwdBlocks eps modU wlen buf half off rem hbound
    (∀ q j, q < rem → j < half →
      (limbAt out (off + q * (half + half) + j)).toNat =
        ((limbAt buf (off + q * (half + half) + j)).toNat +
         (limbAt buf (off + q * (half + half) + j + half)).toNat) % p) ∧
    (∀ q j, q < rem → j < half →
      (limbAt out (off + q * (half + half) + j + half)).toNat =
        (((limbAt buf (off + q * (half + half) + j)).toNat + p -
          (limbAt buf (off + q * (half + half) + j + half)).toNat % p) *
         (wlen.toNat ^ j % p)) % p) ∧
    (∀ idx, idx < off ∨ off + rem * (half + half) ≤ idx →
      limbAt out idx = limbAt buf idx) := by
  induction rem generalizing buf off with
  | zero =>
    exact ⟨fun _ _ hq => by omega, fun _ _ hq => by omega, fun _ _ => rfl⟩
  | succ rem' ih =>
    unfold difFwdBlocks
    have hm : (rem' + 1) * (half + half) = rem' * (half + half) + (half + half) :=
      Nat.succ_mul rem' (half + half)
    let buf' := difFwdInner eps modU wlen buf off half (by omega) 0 half (Nat.zero_add half) 1
    have hsz : buf'.size = buf.size := difFwdInner_size ..
    have ⟨hlo1, hhi1, hkeep1⟩ := difFwdInner_spec eps modU wlen buf off half (by omega)
      0 half (Nat.zero_add half) 1 hepsPos hepsLt hmod
    have ⟨hlo2, hhi2, hkeep2⟩ := ih buf' (off + (half + half)) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro q j hq hj
      cases q with
      | zero =>
        rw [Nat.zero_mul, Nat.add_zero, hkeep2 _ (Or.inl (by omega))]
        have h := hlo1 j hj
        rwa [Nat.add_zero] at h
      | succ q' =>
        have he : off + (q' + 1) * (half + half) + j =
            off + (half + half) + q' * (half + half) + j := by
          rw [Nat.succ_mul]; omega
        rw [he, hlo2 q' j (by omega) hj,
          hkeep1 _ (Or.inr (Or.inr (by omega))),
          hkeep1 _ (Or.inr (Or.inr (by omega)))]
    · intro q j hq hj
      cases q with
      | zero =>
        rw [Nat.zero_mul, Nat.add_zero, hkeep2 _ (Or.inl (by omega))]
        have h := hhi1 j hj
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rwa [Nat.add_zero, h1, Nat.one_mul] at h
      | succ q' =>
        have he : off + (q' + 1) * (half + half) + j =
            off + (half + half) + q' * (half + half) + j := by
          rw [Nat.succ_mul]; omega
        rw [he, hhi2 q' j (by omega) hj,
          hkeep1 _ (Or.inr (Or.inr (by omega))),
          hkeep1 _ (Or.inr (Or.inr (by omega)))]
    · intro idx hidx
      rw [hkeep2 idx (by omega), hkeep1 idx (by omega)]

theorem difFwdStages_spec (eps modU : UInt64) (buf : Array UInt64)
    (s numBlocks : Nat) (wlen : UInt64) (hsz : numBlocks * 2 ^ s = buf.size)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat)
    (hcan : ∀ i, i < buf.size → (limbAt buf i).toNat < modU.toNat) :
    (∀ q idx, q < numBlocks → idx < 2 ^ s →
      (limbAt (difFwdStages eps modU buf s numBlocks wlen hsz) (q * 2 ^ s + idx)).toNat =
        difSpec modU.toNat s wlen.toNat (fun i => (limbAt buf (q * 2 ^ s + i)).toNat) idx) := by
  induction s generalizing buf numBlocks wlen with
  | zero =>
    intro q idx hq hidx
    unfold difFwdStages difSpec
    have hidx0 : idx = 0 := by rw [Nat.pow_zero] at hidx; omega
    subst hidx0
    have hlt : q * 2 ^ 0 + 0 < buf.size := by
      have : q * 2 ^ 0 = q := by rw [Nat.pow_zero, Nat.mul_one]
      have hnb : numBlocks = buf.size := by rwa [Nat.pow_zero, Nat.mul_one] at hsz
      omega
    exact (Nat.mod_eq_of_lt (hcan _ hlt)).symm
  | succ s' ih =>
    intro q idx hq hidx
    unfold difFwdStages
    let half := 1 <<< s'
    have hhalf : half = 2 ^ s' := by dsimp only [half]; rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hpow : 2 ^ (s' + 1) = half + half := by rw [hhalf, Nat.pow_succ]; omega
    have hbound : 0 + numBlocks * (half + half) ≤ buf.size := by
      rw [Nat.zero_add, ← hpow, hsz]; exact Nat.le_refl _
    let buf' := difFwdBlocks eps modU wlen buf half 0 numBlocks hbound
    have ⟨hlo, hhi, _⟩ := difFwdBlocks_spec eps modU wlen buf half 0 numBlocks hbound
      hepsPos hepsLt hmod
    have hsz1 : buf'.size = buf.size := difFwdBlocks_size ..
    have hsz' : (numBlocks + numBlocks) * 2 ^ s' = buf'.size := by
      rw [hsz1, ← hsz, hpow, hhalf, Nat.add_mul, Nat.mul_add]
    have hcan' : ∀ i, i < buf'.size → (limbAt buf' i).toNat < modU.toNat := by
      intro i hi
      rw [hsz1, ← hsz, hpow] at hi
      have hhhPos : 0 < half + half := by
        have := Nat.two_pow_pos s'; rw [hhalf]; omega
      have hblk : i / (half + half) < numBlocks := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hrem : i % (half + half) < half + half := Nat.mod_lt i hhhPos
      have he : i = i / (half + half) * (half + half) + i % (half + half) := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      have ⟨hposM, _⟩ := modU_half_of_eps eps modU hepsLt hmod
      by_cases hj : i % (half + half) < half
      · have h := hlo (i / (half + half)) (i % (half + half)) hblk hj
        rw [Nat.zero_add, ← he] at h
        rw [h]; exact Nat.mod_lt _ hposM
      · have h := hhi (i / (half + half)) (i % (half + half) - half) hblk (by omega)
        have he2 : 0 + i / (half + half) * (half + half) + (i % (half + half) - half) + half = i := by
          omega
        rw [he2] at h
        rw [h]; exact Nat.mod_lt _ hposM
    let wlen' := mulMod eps modU wlen wlen
    have hwlen' : wlen'.toNat = (wlen.toNat * wlen.toNat) % modU.toNat :=
      (mulMod_spec eps modU wlen wlen hepsPos hepsLt hmod).2
    have hih := ih buf' (numBlocks + numBlocks) wlen' hsz' hcan'
    unfold difSpec
    dsimp only
    by_cases hlt : idx < 2 ^ s'
    · rw [ite_eq_left hlt]
      have hq' : 2 * q < numBlocks + numBlocks := by omega
      have he : q * 2 ^ (s' + 1) + idx = (2 * q) * 2 ^ s' + idx := by
        rw [Nat.pow_succ]
        congr 1
        rw [Nat.mul_comm (2 ^ s') 2, ← Nat.mul_assoc, Nat.mul_comm q 2]
      rw [he, hih (2 * q) idx hq' hlt, hwlen']
      apply difSpec_congr
      intro i hi
      have h1 := hlo q i hq (by omega)
      have he2 : 2 * q * 2 ^ s' + i = 0 + q * (half + half) + i := by
        rw [Nat.zero_add, ← hpow, Nat.pow_succ]
        congr 1
        rw [Nat.mul_comm (2 ^ s') 2, ← Nat.mul_assoc, Nat.mul_comm q 2]
      have he3 : q * 2 ^ (s' + 1) + i = 0 + q * (half + half) + i := by
        rw [Nat.zero_add, ← hpow]
      have he4 : q * 2 ^ (s' + 1) + (i + 2 ^ s') = 0 + q * (half + half) + i + half := by
        rw [Nat.zero_add, ← hpow, hhalf]; omega
      rw [he2, h1, he3, he4, Nat.mod_mod]
      exact hlt
    · rw [ite_eq_right hlt]
      have hq' : 2 * q + 1 < numBlocks + numBlocks := by omega
      have hj : idx - 2 ^ s' < 2 ^ s' := by omega
      have he : q * 2 ^ (s' + 1) + idx = (2 * q + 1) * 2 ^ s' + (idx - 2 ^ s') := by
        rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
        have : 2 * q * 2 ^ s' = q * (2 ^ s' * 2) := by
          rw [Nat.mul_comm (2 ^ s') 2, ← Nat.mul_assoc, Nat.mul_comm q 2]
        omega
      rw [he, hih (2 * q + 1) (idx - 2 ^ s') hq' hj, hwlen']
      apply difSpec_congr
      intro i hi
      have h1 := hhi q i hq (by omega)
      have he2 : (2 * q + 1) * 2 ^ s' + i = 0 + q * (half + half) + i + half := by
        rw [Nat.zero_add, ← hpow, hhalf, Nat.pow_succ, Nat.add_mul, Nat.one_mul]
        have : 2 * q * 2 ^ s' = q * (2 ^ s' * 2) := by
          rw [Nat.mul_comm (2 ^ s') 2, ← Nat.mul_assoc, Nat.mul_comm q 2]
        omega
      have he3 : q * 2 ^ (s' + 1) + i = 0 + q * (half + half) + i := by
        rw [Nat.zero_add, ← hpow]
      have he4 : q * 2 ^ (s' + 1) + (i + 2 ^ s') = 0 + q * (half + half) + i + half := by
        rw [Nat.zero_add, ← hpow, hhalf]; omega
      rw [he2, h1, he3, he4, Nat.mod_mod]
      exact hj

theorem ditInvInner_spec (eps modU wlen : UInt64) (buf : Array UInt64)
    (off half : Nat) (hbound : off + (half + half) ≤ buf.size)
    (i rem : Nat) (hrem : i + rem = half) (w : UInt64)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat) :
    let p := modU.toNat
    let out := ditInvInner eps modU wlen buf off half hbound i rem hrem w
    (∀ j, j < rem →
      (limbAt out (off + i + j)).toNat =
        ((limbAt buf (off + i + j)).toNat +
         ((w.toNat * wlen.toNat ^ j) % p) * (limbAt buf (off + i + j + half)).toNat) % p) ∧
    (∀ j, j < rem →
      (limbAt out (off + i + j + half)).toNat =
        ((limbAt buf (off + i + j)).toNat + p -
         (((w.toNat * wlen.toNat ^ j) % p) * (limbAt buf (off + i + j + half)).toNat) % p) % p) ∧
    (∀ idx, (idx < off + i ∨ (off + half ≤ idx ∧ idx < off + half + i) ∨
      off + (half + half) ≤ idx) → limbAt out idx = limbAt buf idx) := by
  induction rem generalizing buf i w with
  | zero => exact ⟨fun j hj => by omega, fun j hj => by omega, fun _ _ => rfl⟩
  | succ rem' ih =>
    unfold ditInvInner
    let j0 := off + i
    let j1 := j0 + half
    let u := buf[j0]'(by omega)
    let v := buf[j1]'(by omega)
    let t := mulMod eps modU v w
    let s := addMod eps modU u t
    let d := subMod eps modU u t
    let buf1 := buf.set j0 s (by omega)
    let buf2 := buf1.set j1 d (by rw [Array.size_set]; omega)
    let w' := mulMod eps modU w wlen
    have ⟨hlo, hhi, hkeep⟩ := ih buf2 (by rw [Array.size_set, Array.size_set]; omega)
      (i + 1) (by omega) w'
    have hbuf2_eq : ∀ idx, idx ≠ j0 → idx ≠ j1 → limbAt buf2 idx = limbAt buf idx := by
      intro idx h0 h1
      rw [limbAt_set_ne (by rw [Array.size_set]; omega) h1.symm,
        limbAt_set_ne (by omega) h0.symm]
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.pow_zero, Nat.mul_one]
        have hk0 : limbAt (ditInvInner eps modU wlen buf2 off half
            (by rw [Array.size_set, Array.size_set]; omega) (i + 1) rem' (by omega) w') j0 =
            limbAt buf2 j0 := hkeep j0 (Or.inl (by omega))
        have hstep0 : limbAt buf2 j0 = s := by
          rw [limbAt_set_ne (by rw [Array.size_set]; omega) (by omega), limbAt_set_eq (by omega)]
        have heq0 : off + i + 0 = j0 := Nat.add_zero _
        rw [heq0, hk0, hstep0, limbAt_of_lt (a := buf) (by omega),
            limbAt_of_lt (a := buf) (by omega)]
        rw [(addMod_spec eps modU u t hepsPos hepsLt hmod).2,
          (mulMod_spec eps modU v w hepsPos hepsLt hmod).2,
          Nat.mul_comm v.toNat w.toNat,
          Nat.add_mod u.toNat, Nat.mod_mod]
        have hm1 : (w.toNat * v.toNat) % modU.toNat =
            ((w.toNat % modU.toNat) * v.toNat) % modU.toNat := by
          rw [Nat.mul_mod (w.toNat % modU.toNat), Nat.mod_mod, ← Nat.mul_mod]
        rw [hm1, ← Nat.add_mod]
      | succ j' =>
        have he1 : off + i + (j' + 1) = off + (i + 1) + j' := by omega
        rw [he1, hlo j' (by omega),
          hbuf2_eq (off + (i + 1) + j') (by omega) (by omega),
          hbuf2_eq (off + (i + 1) + j' + half) (by omega) (by omega)]
        congr 2
        rw [Nat.mul_mod w'.toNat, (mulMod_spec eps modU w wlen hepsPos hepsLt hmod).2,
          Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, ← Nat.pow_succ']
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.pow_zero, Nat.mul_one]
        have hk1 : limbAt (ditInvInner eps modU wlen buf2 off half
            (by rw [Array.size_set, Array.size_set]; omega) (i + 1) rem' (by omega) w') j1 =
            limbAt buf2 j1 := hkeep j1 (Or.inr (Or.inl ⟨by omega, by omega⟩))
        have hstep1 : limbAt buf2 j1 = d := limbAt_set_eq (by rw [Array.size_set]; omega)
        have heq1 : off + i + 0 + half = j1 := by simp only [Nat.add_zero]; rfl
        rw [heq1, hk1, hstep1, limbAt_of_lt (a := buf) (by omega),
            limbAt_of_lt (a := buf) (by omega)]
        rw [(subMod_spec eps modU u t hepsPos hepsLt hmod).2,
          (mulMod_spec eps modU v w hepsPos hepsLt hmod).2]
        have hm1 : (v.toNat * w.toNat) % modU.toNat =
            ((w.toNat % modU.toNat) * v.toNat) % modU.toNat := by
          rw [Nat.mul_comm, Nat.mul_mod (w.toNat % modU.toNat), Nat.mod_mod, ← Nat.mul_mod]
        rw [Nat.mod_mod, hm1]
        simp only [Nat.add_zero]; rfl
      | succ j' =>
        have he1 : off + i + (j' + 1) = off + (i + 1) + j' := by omega
        rw [he1, hhi j' (by omega),
          hbuf2_eq (off + (i + 1) + j') (by omega) (by omega),
          hbuf2_eq (off + (i + 1) + j' + half) (by omega) (by omega)]
        congr 3
        rw [Nat.mul_mod w'.toNat, (mulMod_spec eps modU w wlen hepsPos hepsLt hmod).2,
          Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, ← Nat.pow_succ']
    · intro idx hidx
      rw [hkeep idx (by omega), hbuf2_eq idx (by omega) (by omega)]

theorem ditInvBlocks_spec (eps modU wlen : UInt64) (buf : Array UInt64)
    (half off rem : Nat) (hbound : off + rem * (half + half) ≤ buf.size)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat) :
    let p := modU.toNat
    let out := ditInvBlocks eps modU wlen buf half off rem hbound
    (∀ q j, q < rem → j < half →
      (limbAt out (off + q * (half + half) + j)).toNat =
        ((limbAt buf (off + q * (half + half) + j)).toNat +
         (wlen.toNat ^ j % p) * (limbAt buf (off + q * (half + half) + j + half)).toNat) % p) ∧
    (∀ q j, q < rem → j < half →
      (limbAt out (off + q * (half + half) + j + half)).toNat =
        ((limbAt buf (off + q * (half + half) + j)).toNat + p -
         ((wlen.toNat ^ j % p) * (limbAt buf (off + q * (half + half) + j + half)).toNat) % p) % p) ∧
    (∀ idx, idx < off ∨ off + rem * (half + half) ≤ idx →
      limbAt out idx = limbAt buf idx) := by
  induction rem generalizing buf off with
  | zero => exact ⟨fun _ _ hq => by omega, fun _ _ hq => by omega, fun _ _ => rfl⟩
  | succ rem' ih =>
    unfold ditInvBlocks
    have hm : (rem' + 1) * (half + half) = rem' * (half + half) + (half + half) :=
      Nat.succ_mul rem' (half + half)
    let buf' := ditInvInner eps modU wlen buf off half (by omega) 0 half (Nat.zero_add half) 1
    have hsz : buf'.size = buf.size := ditInvInner_size ..
    have ⟨hlo1, hhi1, hkeep1⟩ := ditInvInner_spec eps modU wlen buf off half (by omega)
      0 half (Nat.zero_add half) 1 hepsPos hepsLt hmod
    have ⟨hlo2, hhi2, hkeep2⟩ := ih buf' (off + (half + half)) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro q j hq hj
      cases q with
      | zero =>
        rw [Nat.zero_mul, Nat.add_zero, hkeep2 _ (Or.inl (by omega))]
        have h := hlo1 j hj
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rwa [Nat.add_zero, h1, Nat.one_mul] at h
      | succ q' =>
        have he : off + (q' + 1) * (half + half) + j =
            off + (half + half) + q' * (half + half) + j := by
          rw [Nat.succ_mul]; omega
        rw [he, hlo2 q' j (by omega) hj,
          hkeep1 _ (Or.inr (Or.inr (by omega))),
          hkeep1 _ (Or.inr (Or.inr (by omega)))]
    · intro q j hq hj
      cases q with
      | zero =>
        rw [Nat.zero_mul, Nat.add_zero, hkeep2 _ (Or.inl (by omega))]
        have h := hhi1 j hj
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rwa [Nat.add_zero, h1, Nat.one_mul] at h
      | succ q' =>
        have he : off + (q' + 1) * (half + half) + j =
            off + (half + half) + q' * (half + half) + j := by
          rw [Nat.succ_mul]; omega
        rw [he, hhi2 q' j (by omega) hj,
          hkeep1 _ (Or.inr (Or.inr (by omega))),
          hkeep1 _ (Or.inr (Or.inr (by omega)))]
    · intro idx hidx
      rw [hkeep2 idx (by omega), hkeep1 idx (by omega)]

theorem ditInvStagesLoop_spec (eps modU rootInv : UInt64) (buf orig : Array UInt64)
    (rem t numBlocks half : Nat)
    (hsz : numBlocks * (half + half) = buf.size)
    (hdiv : rem = 0 ∨ 2 ^ (rem - 1) ∣ numBlocks)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat)
    (hhalf : half = 2 ^ t)
    (hremPos : 0 < rem)
    (hpre : ∀ q idx, q < numBlocks + numBlocks → idx < 2 ^ t →
      (limbAt buf (q * 2 ^ t + idx)).toNat =
        ditSpec modU.toNat t (rootInv.toNat ^ (2 ^ rem) % modU.toNat)
          (fun i => (limbAt orig (q * 2 ^ t + i)).toNat) idx) :
    ∀ q idx, q < numBlocks / 2 ^ (rem - 1) → idx < 2 ^ (t + rem) →
      (limbAt (ditInvStagesLoop eps modU rootInv buf rem numBlocks half hsz hdiv)
        (q * 2 ^ (t + rem) + idx)).toNat =
      ditSpec modU.toNat (t + rem) rootInv.toNat
        (fun i => (limbAt orig (q * 2 ^ (t + rem) + i)).toNat) idx := by
  induction rem generalizing buf t numBlocks half with
  | zero => omega
  | succ rem' ih =>
    unfold ditInvStagesLoop
    let wlen := sqrNMod eps modU rootInv rem'
    have ⟨_, hwlenEq⟩ := sqrNMod_spec eps modU rootInv rem' hepsPos hepsLt hmod
    have hbound : 0 + numBlocks * (half + half) ≤ buf.size := by
      rw [Nat.zero_add, hsz]; exact Nat.le_refl _
    let buf' := ditInvBlocks eps modU wlen buf half 0 numBlocks hbound
    have ⟨hlo, hhi, _⟩ := ditInvBlocks_spec eps modU wlen buf half 0 numBlocks hbound
      hepsPos hepsLt hmod
    have hwSq : (wlen.toNat * wlen.toNat) % modU.toNat =
        rootInv.toNat ^ (2 ^ (rem' + 1)) % modU.toNat := by
      rw [Nat.mul_mod wlen.toNat, hwlenEq, Nat.mod_mod, ← Nat.mul_mod,
        ← Nat.pow_two, ← Nat.pow_mul]
      have he : 2 ^ rem' * 2 = 2 ^ (rem' + 1) := (Nat.pow_succ 2 rem').symm
      rw [he]
    have hstep : ∀ q idx, q < numBlocks → idx < 2 ^ (t + 1) →
        (limbAt buf' (q * 2 ^ (t + 1) + idx)).toNat =
          ditSpec modU.toNat (t + 1) (rootInv.toNat ^ (2 ^ rem') % modU.toNat)
            (fun i => (limbAt orig (q * 2 ^ (t + 1) + i)).toNat) idx := by
      intro q idx hq hidx
      have hpow : 2 ^ (t + 1) = half + half := by rw [hhalf, Nat.pow_succ]; omega
      have hhl : ∀ j, j < 2 ^ t →
          (limbAt buf (q * 2 ^ (t + 1) + j)).toNat =
            ditSpec modU.toNat t ((wlen.toNat * wlen.toNat) % modU.toNat)
              (fun i => (limbAt orig (q * 2 ^ (t + 1) + i)).toNat) j := by
        intro j hj
        have he : q * 2 ^ (t + 1) + j = (2 * q) * 2 ^ t + j := by
          rw [Nat.pow_succ]; congr 1
          rw [Nat.mul_comm (2 ^ t) 2, ← Nat.mul_assoc, Nat.mul_comm q 2]
        rw [he, hpre (2 * q) j (by omega) hj, hwSq]
        apply ditSpec_congr
        · intro i _
          have he2 : 2 * q * 2 ^ t + i = q * 2 ^ (t + 1) + i := by
            rw [Nat.pow_succ]; congr 1
            rw [Nat.mul_comm (2 ^ t) 2, ← Nat.mul_assoc, Nat.mul_comm q 2]
          rw [he2]
        · exact hj
      have hhr : ∀ j, j < 2 ^ t →
          (limbAt buf (q * 2 ^ (t + 1) + j + half)).toNat =
            ditSpec modU.toNat t ((wlen.toNat * wlen.toNat) % modU.toNat)
              (fun i => (limbAt orig (q * 2 ^ (t + 1) + (i + 2 ^ t))).toNat) j := by
        intro j hj
        have he : q * 2 ^ (t + 1) + j + half = (2 * q + 1) * 2 ^ t + j := by
          rw [hhalf, Nat.pow_succ, Nat.add_mul, Nat.one_mul]
          have : 2 * q * 2 ^ t = q * (2 ^ t * 2) := by
            rw [Nat.mul_comm (2 ^ t) 2, ← Nat.mul_assoc, Nat.mul_comm q 2]
          omega
        rw [he, hpre (2 * q + 1) j (by omega) hj, hwSq]
        apply ditSpec_congr
        · intro i _
          have he2 : (2 * q + 1) * 2 ^ t + i = q * 2 ^ (t + 1) + (i + 2 ^ t) := by
            rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
            have : 2 * q * 2 ^ t = q * (2 ^ t * 2) := by
              rw [Nat.mul_comm (2 ^ t) 2, ← Nat.mul_assoc, Nat.mul_comm q 2]
            omega
          rw [he2]
        · exact hj
      have hsqEq2 : ((rootInv.toNat ^ 2 ^ rem' % modU.toNat) *
          (rootInv.toNat ^ 2 ^ rem' % modU.toNat) % modU.toNat) =
          ((wlen.toNat * wlen.toNat) % modU.toNat) := by
        have hw : rootInv.toNat ^ 2 ^ rem' % modU.toNat = wlen.toNat := hwlenEq.symm
        rw [hw]
      unfold ditSpec
      dsimp only
      by_cases hlt : idx < 2 ^ t
      · rw [ite_eq_left hlt]
        have h1 := hlo q idx hq (by omega)
        have he : 0 + q * (half + half) + idx = q * 2 ^ (t + 1) + idx := by
          rw [Nat.zero_add, ← hpow]
        rw [he] at h1
        rw [h1, hhl idx hlt, hhr idx hlt]
        have hwe : (wlen.toNat ^ idx % modU.toNat) =
            ((rootInv.toNat ^ 2 ^ rem' % modU.toNat) ^ idx % modU.toNat) := by
          rw [hwlenEq, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
        rw [hwe, hsqEq2]
      · rw [ite_eq_right hlt]
        let j := idx - 2 ^ t
        have hj : j < 2 ^ t := by omega
        have h1 := hhi q j hq (by omega)
        have he : 0 + q * (half + half) + j = q * 2 ^ (t + 1) + j := by
          rw [Nat.zero_add, ← hpow]
        have he2 : q * 2 ^ (t + 1) + j + half = q * 2 ^ (t + 1) + idx := by
          rw [hhalf]; omega
        rw [he, hhl j hj, hhr j hj, he2] at h1
        rw [h1]
        have hwe : (wlen.toNat ^ j % modU.toNat) =
            ((rootInv.toNat ^ 2 ^ rem' % modU.toNat) ^ j % modU.toNat) := by
          rw [hwlenEq, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
        rw [hwe, hsqEq2]
    cases rem' with
    | zero =>
      intro q idx hq hidx
      simp only [Nat.zero_add, Nat.sub_self, Nat.pow_zero, Nat.div_one, Nat.pow_one] at hq hstep ⊢
      have h := hstep q idx hq hidx
      rw [h]
      have hmod_rt : ∀ (k' : Nat) (f : Nat → Nat) (j : Nat),
          ditSpec modU.toNat k' (rootInv.toNat % modU.toNat) f j =
          ditSpec modU.toNat k' rootInv.toNat f j := by
        intro k'
        induction k' with
        | zero => intro f j; rfl
        | succ k'' _ =>
          intro f j
          unfold ditSpec; dsimp only
          have hsq : (rootInv.toNat % modU.toNat * (rootInv.toNat % modU.toNat)) % modU.toNat =
              (rootInv.toNat * rootInv.toNat) % modU.toNat :=
            (Nat.mul_mod rootInv.toNat rootInv.toNat modU.toNat).symm
          rw [hsq]
          split
          · rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
          · rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
      exact hmod_rt (t + 1) _ idx
    | succ rem'' =>
      dsimp only
      have hd : 2 ^ (rem'' + 1) ∣ numBlocks := by
        rcases hdiv with h0 | hd
        · cases h0
        · exact hd
      have hnb : numBlocks = numBlocks / 2 + numBlocks / 2 := by
        have h2 : 2 ∣ numBlocks := by
          have hp : 2 ^ (rem'' + 1) = 2 * 2 ^ rem'' := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hp] at hd
          exact Nat.dvd_trans ⟨2 ^ rem'', rfl⟩ hd
        omega
      have hhalf' : half + half = 2 ^ (t + 1) := by rw [hhalf, Nat.pow_succ]; omega
      have hdiv_eq : (numBlocks / 2) / 2 ^ rem'' = numBlocks / 2 ^ (rem'' + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      have ht_eq : (t + 1) + (rem'' + 1) = t + (rem'' + 1 + 1) := by omega
      have hih := ih buf' (t + 1) (numBlocks / 2) (half + half)
        (by
          calc numBlocks / 2 * (half + half + (half + half))
              = (numBlocks / 2 + numBlocks / 2) * (half + half) := by rw [Nat.mul_add, Nat.add_mul]
            _ = numBlocks * (half + half) := by rw [← hnb]
            _ = buf.size := hsz
            _ = buf'.size := (ditInvBlocks_size ..).symm)
        (by right; rcases hd with ⟨q, hq⟩; refine ⟨q, ?_⟩
            rw [Nat.add_sub_cancel, hq, Nat.pow_succ, Nat.mul_right_comm,
              Nat.mul_comm (2 ^ rem'' * q) 2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)])
        hhalf' (Nat.succ_pos rem'')
        (fun q idx hq hidx => hstep q idx (by omega) hidx)
      intro q idx hq hidx
      rw [← ht_eq]
      exact hih q idx (by simp only [Nat.add_sub_cancel] at hq ⊢; rwa [hdiv_eq]) (by rwa [ht_eq])

theorem ditInvStages_spec (eps modU : UInt64) (buf : Array UInt64)
    (s numBlocks : Nat) (rootInv : UInt64) (hsz : numBlocks * 2 ^ s = buf.size)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat)
    (hcan : ∀ i, i < buf.size → (limbAt buf i).toNat < modU.toNat) :
    (∀ q idx, q < numBlocks → idx < 2 ^ s →
      (limbAt (ditInvStages eps modU buf s numBlocks rootInv hsz) (q * 2 ^ s + idx)).toNat =
        ditSpec modU.toNat s rootInv.toNat (fun i => (limbAt buf (q * 2 ^ s + i)).toNat) idx) := by
  cases s with
  | zero =>
    intro q idx hq hidx
    unfold ditInvStages ditSpec
    have hidx0 : idx = 0 := by rw [Nat.pow_zero] at hidx; omega
    subst hidx0
    have hlt : q * 2 ^ 0 + 0 < buf.size := by
      have hnb : numBlocks = buf.size := by rwa [Nat.pow_zero, Nat.mul_one] at hsz
      rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero]; omega
    exact (Nat.mod_eq_of_lt (hcan _ hlt)).symm
  | succ s' =>
    intro q idx hq hidx
    unfold ditInvStages
    dsimp only
    have hhalf : (1 : Nat) <<< s' = 2 ^ s' := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    simp only [hhalf]
    have hq' : q < (numBlocks * 2 ^ s') / 2 ^ s' := by
      rw [Nat.mul_div_cancel _ (Nat.two_pow_pos s')]; exact hq
    have hpre : ∀ q0 i0, q0 < numBlocks * 2 ^ s' + numBlocks * 2 ^ s' → i0 < 2 ^ 0 →
        (limbAt buf (q0 * 2 ^ 0 + i0)).toNat =
          ditSpec modU.toNat 0 (rootInv.toNat ^ (2 ^ (s' + 1)) % modU.toNat)
            (fun i => (limbAt buf (q0 * 2 ^ 0 + i)).toNat) i0 := by
      intro q0 i0 hq0 hi0
      unfold ditSpec
      have hi : i0 = 0 := by rw [Nat.pow_zero] at hi0; omega
      subst hi
      have hsz2 : numBlocks * 2 ^ s' + numBlocks * 2 ^ s' = buf.size := by
        rw [← hsz, Nat.pow_succ, Nat.mul_two, Nat.mul_add]
      have hlt : q0 * 2 ^ 0 + 0 < buf.size := by
        rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero]; omega
      exact (Nat.mod_eq_of_lt (hcan _ hlt)).symm
    have h := ditInvStagesLoop_spec eps modU rootInv buf buf (s' + 1) 0 (numBlocks * 2 ^ s') 1
      (by rw [← hsz, Nat.pow_succ, Nat.mul_assoc])
      (Or.inr ⟨numBlocks, Nat.mul_comm _ _⟩)
      hepsPos hepsLt hmod rfl (Nat.succ_pos s') hpre q idx hq' (by rw [Nat.zero_add]; exact hidx)
    rwa [Nat.zero_add] at h

/-! ## Section 5: Single-Prime Convolution and Squaring Correctness -/

theorem convolvePrime_spec (eps modU w iw : UInt64) (a b : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (ha : a.size ≤ n) (hb : b.size ≤ n)
    (hsum : a.size + b.size ≤ n) (hk1 : 1 ≤ k) (hk32 : k ≤ 32)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat)
    (hodd : modU.toNat % 2 = 1)
    (hwHalf : w.toNat ^ (2 ^ 31) % modU.toNat = modU.toNat - 1)
    (hwInv : (w.toNat * iw.toNat) % modU.toNat = 1) :
    (∀ idx, idx < n →
      (limbAt (convolvePrime eps modU w iw a b k n hn ha hb) idx).toNat < modU.toNat ∧
      (limbAt (convolvePrime eps modU w iw a b k n hn ha hb) idx).toNat = linConv a b idx % modU.toNat) := by
  have ⟨hpos, hhalf⟩ := modU_half_of_eps eps modU hepsLt hmod
  have hp2 : 2 ≤ modU.toNat := by omega
  unfold convolvePrime
  let root := sqrNMod eps modU w (32 - k)
  let rootInv := sqrNMod eps modU iw (32 - k)
  let invN := invPow2Mod eps modU k
  have ⟨hrootLt, hrootEq⟩ := sqrNMod_spec eps modU w (32 - k) hepsPos hepsLt hmod
  have ⟨hrootInvLt, hrootInvEq⟩ := sqrNMod_spec eps modU iw (32 - k) hepsPos hepsLt hmod
  have ⟨hinvNLt, hinvNEq⟩ := invPow2Mod_spec eps modU k hepsPos hepsLt hmod hodd
  have hrootHalf : 0 < k → root.toNat ^ (2 ^ (k - 1)) % modU.toNat = modU.toNat - 1 := by
    intro _
    calc root.toNat ^ (2 ^ (k - 1)) % modU.toNat
        = (w.toNat ^ (2 ^ (32 - k)) % modU.toNat) ^ (2 ^ (k - 1)) % modU.toNat := by rw [hrootEq]
      _ = (w.toNat ^ (2 ^ (32 - k))) ^ (2 ^ (k - 1)) % modU.toNat := (Nat.pow_mod ..).symm
      _ = w.toNat ^ (2 ^ (32 - k) * 2 ^ (k - 1)) % modU.toNat := by rw [← Nat.pow_mul]
      _ = w.toNat ^ (2 ^ (32 - k + (k - 1))) % modU.toNat := by rw [← Nat.pow_add]
      _ = w.toNat ^ (2 ^ 31) % modU.toNat := by rw [show 32 - k + (k - 1) = 31 by omega]
      _ = modU.toNat - 1 := hwHalf
  have hrootInvPair : (root.toNat * rootInv.toNat) % modU.toNat = 1 := by
    rw [Nat.mul_mod, hrootEq, hrootInvEq, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod,
      ← Nat.mul_pow, Nat.pow_mod, hwInv, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
  let buf1 := loadMod modU a n ha
  let buf2 := loadMod modU b n hb
  have hbuf1Spec := loadMod_spec modU a n ha hpos hhalf
  have hbuf2Spec := loadMod_spec modU b n hb hpos hhalf
  have hbuf1Sz : buf1.size = n := loadMod_size ..
  have hbuf2Sz : buf2.size = n := loadMod_size ..
  have hbuf1Can : ∀ i, i < buf1.size → (limbAt buf1 i).toNat < modU.toNat := by
    intro i hi; rw [hbuf1Sz] at hi; rw [hbuf1Spec i hi]; exact Nat.mod_lt _ hpos
  have hbuf2Can : ∀ i, i < buf2.size → (limbAt buf2 i).toNat < modU.toNat := by
    intro i hi; rw [hbuf2Sz] at hi; rw [hbuf2Spec i hi]; exact Nat.mod_lt _ hpos
  have h1 : 1 * 2 ^ k = buf1.size := by rw [Nat.one_mul, hbuf1Sz, hn]
  have h2 : 1 * 2 ^ k = buf2.size := by rw [Nat.one_mul, hbuf2Sz, hn]
  let f1 := difFwdStages eps modU buf1 k 1 root h1
  let f2 := difFwdStages eps modU buf2 k 1 root h2
  have hf1Sz : f1.size = n := by rw [difFwdStages_size, hbuf1Sz]
  have hf2Sz : f2.size = n := by rw [difFwdStages_size, hbuf2Sz]
  have hf1Spec := difFwdStages_spec eps modU buf1 k 1 root h1 hepsPos hepsLt hmod hbuf1Can
  have hf2Spec := difFwdStages_spec eps modU buf2 k 1 root h2 hepsPos hepsLt hmod hbuf2Can
  let prod := pointwiseMulLoop eps modU f1 f2 0 n (by omega) (by omega)
  have hprodSz : prod.size = n := by rw [pointwiseMulLoop_size, hf1Sz]
  have ⟨hprodMid, _⟩ := pointwiseMulLoop_spec eps modU f1 f2 0 n (by omega) (by omega)
    hepsPos hepsLt hmod
  have hprodCan : ∀ i, i < prod.size → (limbAt prod i).toNat < modU.toNat := by
    intro i hi; rw [hprodSz] at hi
    rw [hprodMid i (Nat.zero_le i) (by omega)]
    exact Nat.mod_lt _ hpos
  have hprodEqDif : ∀ idx, idx < 2 ^ k →
      (limbAt prod idx).toNat % modU.toNat = difSpec modU.toNat k root.toNat (linConv a b) idx % modU.toNat := by
    intro idx hidx
    have hidxN : idx < n := by omega
    rw [hprodMid idx (Nat.zero_le idx) (by omega), Nat.mod_mod]
    have ha1 := hf1Spec 0 idx (by omega) hidx
    have hb1 := hf2Spec 0 idx (by omega) hidx
    rw [Nat.zero_mul, Nat.zero_add] at ha1 hb1
    rw [ha1, hb1]
    rw [difSpec_eq_evalMod modU.toNat k root.toNat _ hp2 hrootHalf idx hidx]
    rw [difSpec_eq_evalMod modU.toNat k root.toNat _ hp2 hrootHalf idx hidx]
    rw [difSpec_eq_evalMod modU.toNat k root.toNat _ hp2 hrootHalf idx hidx]
    rw [evalMod_congr (f := fun i => (limbAt buf1 (0 + i)).toNat) (g := fun i => (limbAt a i).toNat)
          (fun i hi => by rw [Nat.zero_add, hbuf1Spec i (by omega), Nat.mod_mod])]
    rw [evalMod_congr (f := fun i => (limbAt buf2 (0 + i)).toNat) (g := fun i => (limbAt b i).toNat)
          (fun i hi => by rw [Nat.zero_add, hbuf2Spec i (by omega), Nat.mod_mod])]
    rw [← hn]
    have hconv := linConv_evalMod modU.toNat a b n (root.toNat ^ bitRev k idx) hsum
    rw [hconv, Nat.mod_mod]
  have hp1 : 1 * 2 ^ k = prod.size := by rw [Nat.one_mul, hprodSz, hn]
  let inv := ditInvStages eps modU prod k 1 rootInv hp1
  have hinvSz : inv.size = n := by rw [ditInvStages_size, hprodSz]
  have hinvSpec := ditInvStages_spec eps modU prod k 1 rootInv hp1 hepsPos hepsLt hmod hprodCan
  intro idx hidx
  have ⟨hscaleMid, _⟩ := scaleModLoop_spec eps modU invN inv 0 n (by omega) hepsPos hepsLt hmod
  have hsc := hscaleMid idx (Nat.zero_le idx) (by omega)
  rw [hsc]
  refine ⟨Nat.mod_lt _ hpos, ?_⟩
  have hdi := hinvSpec 0 idx (by omega) (by omega)
  simp only [Nat.zero_mul, Nat.zero_add] at hdi
  rw [hdi, ditSpec_difSpec_cancel modU.toNat k root.toNat rootInv.toNat (linConv a b)
        (fun i => (limbAt prod i).toNat) hp2 hrootInvPair hprodEqDif idx (by omega)]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mul_right_comm (2 ^ k) (linConv a b idx) invN.toNat]
  rw [Nat.mul_mod (2 ^ k * invN.toNat), hinvNEq, Nat.one_mul, Nat.mod_mod]

theorem squarePrime_spec (eps modU w iw : UInt64) (a : Array UInt64) (k n : Nat)
    (hn : n = 2 ^ k) (ha : a.size ≤ n)
    (hsum : a.size + a.size ≤ n) (hk1 : 1 ≤ k) (hk32 : k ≤ 32)
    (hepsPos : 0 < eps.toNat) (hepsLt : eps.toNat < 2 ^ 39)
    (hmod : modU.toNat = 2 ^ 64 - eps.toNat)
    (hodd : modU.toNat % 2 = 1)
    (hwHalf : w.toNat ^ (2 ^ 31) % modU.toNat = modU.toNat - 1)
    (hwInv : (w.toNat * iw.toNat) % modU.toNat = 1) :
    (∀ idx, idx < n →
      (limbAt (squarePrime eps modU w iw a k n hn ha) idx).toNat < modU.toNat ∧
      (limbAt (squarePrime eps modU w iw a k n hn ha) idx).toNat = linConv a a idx % modU.toNat) := by
  have ⟨hpos, hhalf⟩ := modU_half_of_eps eps modU hepsLt hmod
  have hp2 : 2 ≤ modU.toNat := by omega
  unfold squarePrime
  let root := sqrNMod eps modU w (32 - k)
  let rootInv := sqrNMod eps modU iw (32 - k)
  let invN := invPow2Mod eps modU k
  have ⟨_, hrootEq⟩ := sqrNMod_spec eps modU w (32 - k) hepsPos hepsLt hmod
  have ⟨_, hrootInvEq⟩ := sqrNMod_spec eps modU iw (32 - k) hepsPos hepsLt hmod
  have ⟨_, hinvNEq⟩ := invPow2Mod_spec eps modU k hepsPos hepsLt hmod hodd
  have hrootHalf : 0 < k → root.toNat ^ (2 ^ (k - 1)) % modU.toNat = modU.toNat - 1 := by
    intro _
    calc root.toNat ^ (2 ^ (k - 1)) % modU.toNat
        = (w.toNat ^ (2 ^ (32 - k)) % modU.toNat) ^ (2 ^ (k - 1)) % modU.toNat := by rw [hrootEq]
      _ = (w.toNat ^ (2 ^ (32 - k))) ^ (2 ^ (k - 1)) % modU.toNat := (Nat.pow_mod ..).symm
      _ = w.toNat ^ (2 ^ (32 - k) * 2 ^ (k - 1)) % modU.toNat := by rw [← Nat.pow_mul]
      _ = w.toNat ^ (2 ^ (32 - k + (k - 1))) % modU.toNat := by rw [← Nat.pow_add]
      _ = w.toNat ^ (2 ^ 31) % modU.toNat := by rw [show 32 - k + (k - 1) = 31 by omega]
      _ = modU.toNat - 1 := hwHalf
  have hrootInvPair : (root.toNat * rootInv.toNat) % modU.toNat = 1 := by
    rw [Nat.mul_mod, hrootEq, hrootInvEq, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod,
      ← Nat.mul_pow, Nat.pow_mod, hwInv, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
  let buf := loadMod modU a n ha
  have hbufSpec := loadMod_spec modU a n ha hpos hhalf
  have hbufSz : buf.size = n := loadMod_size ..
  have hbufCan : ∀ i, i < buf.size → (limbAt buf i).toNat < modU.toNat := by
    intro i hi; rw [hbufSz] at hi; rw [hbufSpec i hi]; exact Nat.mod_lt _ hpos
  have h1 : 1 * 2 ^ k = buf.size := by rw [Nat.one_mul, hbufSz, hn]
  let f := difFwdStages eps modU buf k 1 root h1
  have hfSz : f.size = n := by rw [difFwdStages_size, hbufSz]
  have hfSpec := difFwdStages_spec eps modU buf k 1 root h1 hepsPos hepsLt hmod hbufCan
  let sq := pointwiseSqrLoop eps modU f 0 n (by omega)
  have hsqSz : sq.size = n := by rw [pointwiseSqrLoop_size, hfSz]
  have ⟨hsqMid, _⟩ := pointwiseSqrLoop_spec eps modU f 0 n (by omega) hepsPos hepsLt hmod
  have hsqCan : ∀ i, i < sq.size → (limbAt sq i).toNat < modU.toNat := by
    intro i hi; rw [hsqSz] at hi
    rw [hsqMid i (Nat.zero_le i) (by omega)]; exact Nat.mod_lt _ hpos
  have hsqEqDif : ∀ idx, idx < 2 ^ k →
      (limbAt sq idx).toNat % modU.toNat = difSpec modU.toNat k root.toNat (linConv a a) idx % modU.toNat := by
    intro idx hidx
    rw [hsqMid idx (Nat.zero_le idx) (by omega), Nat.mod_mod]
    have ha1 := hfSpec 0 idx (by omega) hidx
    rw [Nat.zero_mul, Nat.zero_add] at ha1
    rw [ha1, difSpec_eq_evalMod modU.toNat k root.toNat _ hp2 hrootHalf idx hidx,
      difSpec_eq_evalMod modU.toNat k root.toNat _ hp2 hrootHalf idx hidx,
      evalMod_congr (g := fun i => (limbAt a i).toNat) (fun i hi => by
        rw [Nat.zero_add, hbufSpec i (by omega), Nat.mod_mod]),
      ← hn]
    have hconv := linConv_evalMod modU.toNat a a n (root.toNat ^ bitRev k idx) hsum
    rw [hconv, Nat.mod_mod]
  have hp1 : 1 * 2 ^ k = sq.size := by rw [Nat.one_mul, hsqSz, hn]
  let inv := ditInvStages eps modU sq k 1 rootInv hp1
  have hinvSz : inv.size = n := by rw [ditInvStages_size, hsqSz]
  have hinvSpec := ditInvStages_spec eps modU sq k 1 rootInv hp1 hepsPos hepsLt hmod hsqCan
  have ⟨hscaleMid, _⟩ := scaleModLoop_spec eps modU invN inv 0 n (by omega) hepsPos hepsLt hmod
  intro idx hidx
  rw [hscaleMid idx (Nat.zero_le idx) (by omega)]
  refine ⟨Nat.mod_lt _ hpos, ?_⟩
  have hdi := hinvSpec 0 idx (by omega) (by omega)
  simp only [Nat.zero_mul, Nat.zero_add] at hdi
  rw [hdi, ditSpec_difSpec_cancel modU.toNat k root.toNat rootInv.toNat (linConv a a)
        (fun i => (limbAt sq i).toNat) hp2 hrootInvPair hsqEqDif idx (by omega),
      Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_right_comm (2 ^ k) (linConv a a idx) invN.toNat,
      Nat.mul_mod (2 ^ k * invN.toNat), hinvNEq, Nat.one_mul, Nat.mod_mod]

/-! ## Section 6: Garner CRT Carry Loop and Public End-to-End Theorems -/

private theorem p1p2_split : p1 * p2 = p1p2Lo.toNat + p1p2Hi.toNat * 2 ^ 64 := by decide
private theorem p1_mod_p3_eq : p1 % p3 = p1ModP3.toNat := by decide
private theorem p1p2_mod_p3_eq : (p1 * p2) % p3 = p1p2ModP3.toNat := by decide

private theorem garnerStep_spec (r1 r2 r3 cy0 cy1 : UInt64) (C : Nat)
    (hC : C < 2 ^ 155)
    (hr1 : r1.toNat = C % p1) (hr2 : r2.toNat = C % p2) (hr3 : r3.toNat = C % p3)
    (hcy : cy0.toNat + cy1.toNat * 2 ^ 64 < 2 ^ 92) :
    let x1 := r1
    let x1Mod2 := canonMod modU2 x1
    let d12 := subMod eps2 modU2 r2 x1Mod2
    let x2 := mulMod eps2 modU2 d12 inv12
    let x1Mod3 := canonMod modU3 x1
    let x2Mod3 := canonMod modU3 x2
    let t12Mod3 := addMod eps3 modU3 x1Mod3 (mulMod eps3 modU3 p1ModP3 x2Mod3)
    let d123 := subMod eps3 modU3 r3 t12Mod3
    let x3 := mulMod eps3 modU3 d123 inv123
    let p1x2Lo := mulWideLo modU1 x2
    let p1x2Hi := mulWideHi modU1 x2
    let s0 := addCarryLo p1x2Lo x1 0
    let ca := addCarryOut p1x2Lo x1 0
    let s1 := addCarryLo p1x2Hi ca 0
    let aLo := mulWideLo p1p2Lo x3
    let aHi := mulWideHi p1p2Lo x3
    let bLo := mulWideLo p1p2Hi x3
    let bHi := mulWideHi p1p2Hi x3
    let t1 := addCarryLo aHi bLo 0
    let tc := addCarryOut aHi bLo 0
    let t2 := bHi + tc
    let u0 := addCarryLo s0 aLo 0
    let uc0 := addCarryOut s0 aLo 0
    let u1 := addCarryLo s1 t1 uc0
    let uc1 := addCarryOut s1 t1 uc0
    let u2 := addCarryLo t2 uc1 0
    let d0 := addCarryLo u0 cy0 0
    let dc0 := addCarryOut u0 cy0 0
    let d1 := addCarryLo u1 cy1 dc0
    let dc1 := addCarryOut u1 cy1 dc0
    let d2 := addCarryLo u2 dc1 0
    d1.toNat + d2.toNat * 2 ^ 64 < 2 ^ 92 ∧
    d0.toNat + 2 ^ 64 * (d1.toNat + d2.toNat * 2 ^ 64) = C + (cy0.toNat + cy1.toNat * 2 ^ 64) := by
  have ⟨_, _, _, hmp1, _⟩ := eps1_spec
  have ⟨he2p, he2l, hm2, hmp2, _⟩ := eps2_spec
  have ⟨he3p, he3l, hm3, hmp3, _⟩ := eps3_spec
  have ⟨hpos2, hhalf2⟩ := modU_half_of_eps eps2 modU2 he2l hm2
  have ⟨hpos3, hhalf3⟩ := modU_half_of_eps eps3 modU3 he3l hm3
  have hp1Pos : 0 < p1 := by decide
  have hp2Pos : 0 < p2 := by decide
  have hp3Pos : 0 < p3 := by decide
  have hco0 : carryOf (0 : UInt64).toNat = 0 := rfl
  have hB : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := (Nat.pow_add 2 64 64).symm
  have h192 : (2 : Nat) ^ 192 = 2 ^ 128 * 2 ^ 64 := (Nat.pow_add 2 128 64).symm
  intro x1 x1Mod2 d12 x2 x1Mod3 x2Mod3 t12Mod3 d123 x3
        p1x2Lo p1x2Hi s0 ca s1 aLo aHi bLo bHi t1 tc t2 u0 uc0 u1 uc1 u2 d0 dc0 d1 dc1 d2
  have hx1Lt : x1.toNat < p1 := by rw [hr1]; exact Nat.mod_lt _ hp1Pos
  have hx2Eq : x2.toNat = (((r2.toNat + p2 - x1.toNat % p2) % p2) * inv12.toNat) % p2 := by
    have hm := (mulMod_spec eps2 modU2 d12 inv12 he2p he2l hm2).2
    have hs := (subMod_spec eps2 modU2 r2 x1Mod2 he2p he2l hm2).2
    have hc := canonMod_toNat modU2 x1 hpos2 hhalf2
    rw [hmp2] at hm hs hc
    change (mulMod eps2 modU2 d12 inv12).toNat = _
    rw [hm, hs, hc, Nat.mod_mod, Nat.mul_mod _ inv12.toNat, Nat.mod_mod, ← Nat.mul_mod]
  have hx2Lt : x2.toNat < p2 := by rw [hx2Eq]; exact Nat.mod_lt _ hp2Pos
  have ht12Eq : t12Mod3.toNat = (x1.toNat + p1 * x2.toNat) % p3 := by
    have ha := (addMod_spec eps3 modU3 x1Mod3 (mulMod eps3 modU3 p1ModP3 x2Mod3) he3p he3l hm3).2
    have hm := (mulMod_spec eps3 modU3 p1ModP3 x2Mod3 he3p he3l hm3).2
    have hc1 := canonMod_toNat modU3 x1 hpos3 hhalf3
    have hc2 := canonMod_toNat modU3 x2 hpos3 hhalf3
    rw [hmp3] at ha hm hc1 hc2
    change (addMod eps3 modU3 x1Mod3 (mulMod eps3 modU3 p1ModP3 x2Mod3)).toNat = _
    rw [ha, hc1, hm, hc2, Nat.add_mod (x1.toNat % p3), Nat.mod_mod,
      Nat.mul_mod p1ModP3.toNat, Nat.mod_mod, ← p1_mod_p3_eq]
    rw [Nat.mod_mod p1 p3, Nat.mod_mod x2.toNat p3, ← Nat.mul_mod p1 x2.toNat,
      ← Nat.add_mod x1.toNat (p1 * x2.toNat)]
  have hx3Eq : x3.toNat =
      (((r3.toNat + p3 - (x1.toNat + p1 * x2.toNat) % p3) % p3) * inv123.toNat) % p3 := by
    have hm := (mulMod_spec eps3 modU3 d123 inv123 he3p he3l hm3).2
    have hs := (subMod_spec eps3 modU3 r3 t12Mod3 he3p he3l hm3).2
    rw [hmp3] at hm hs
    change (mulMod eps3 modU3 d123 inv123).toNat = _
    rw [hm, hs, ht12Eq, Nat.mod_mod, Nat.mul_mod _ inv123.toNat, Nat.mod_mod, ← Nat.mul_mod]
  have hx3Lt : x3.toNat < p3 := by rw [hx3Eq]; exact Nat.mod_lt _ hp3Pos
  have hCLt : C < p1 * p2 * p3 := Nat.lt_trans hC pow155_lt_p1p2p3
  have hGarner : x1.toNat + p1 * x2.toNat + p1 * p2 * x3.toNat = C := by
    have hg := garner3_exact C hCLt
    dsimp only at hg
    rw [← hr1, ← hr2, ← hr3] at hg
    rw [hx3Eq, hx2Eq]
    exact hg
  -- s = x1 + p1 * x2 (< p1 * p2 < 2^128)
  have hmp1x2 : p1x2Lo.toNat + p1x2Hi.toNat * 2 ^ 64 = p1 * x2.toNat := by
    have h := mulWide_spec modU1 x2; rwa [hmp1] at h
  have hcs : s0.toNat + ca.toNat * 2 ^ 64 = p1x2Lo.toNat + x1.toNat := by
    have h := addCarry_spec p1x2Lo x1 0; rwa [hco0, Nat.add_zero] at h
  have hs128 : x1.toNat + p1 * x2.toNat < 2 ^ 128 := by
    have hm : p1 * (x2.toNat + 1) ≤ p1 * p2 := Nat.mul_le_mul_left p1 hx2Lt
    rw [Nat.mul_add, Nat.mul_one] at hm
    have hb : x1.toNat + p1 * x2.toNat < p1 * p2 := by
      calc x1.toNat + p1 * x2.toNat
          < p1 + p1 * x2.toNat := Nat.add_lt_add_right hx1Lt _
        _ = p1 * x2.toNat + p1 := Nat.add_comm ..
        _ ≤ p1 * p2 := hm
    exact Nat.lt_trans hb p1p2_lt_pow128
  have hs1NoOv : p1x2Hi.toNat + ca.toNat < 2 ^ 64 := by
    have hle : (p1x2Hi.toNat + ca.toNat) * 2 ^ 64 ≤ x1.toNat + p1 * x2.toNat := by
      calc (p1x2Hi.toNat + ca.toNat) * 2 ^ 64
          = ca.toNat * 2 ^ 64 + p1x2Hi.toNat * 2 ^ 64 := by rw [Nat.add_mul, Nat.add_comm]
        _ ≤ (p1x2Lo.toNat + x1.toNat) + p1x2Hi.toNat * 2 ^ 64 :=
            Nat.add_le_add_right (hcs ▸ Nat.le_add_left _ _) _
        _ = x1.toNat + (p1x2Lo.toNat + p1x2Hi.toNat * 2 ^ 64) := by
            rw [Nat.add_comm p1x2Lo.toNat x1.toNat, Nat.add_assoc]
        _ = x1.toNat + p1 * x2.toNat := by rw [hmp1x2]
    exact Nat.lt_of_mul_lt_mul_right (h128 ▸ Nat.lt_of_le_of_lt hle hs128)
  have hs1Eq : s1.toNat = p1x2Hi.toNat + ca.toNat := by
    have hc := addCarry_spec p1x2Hi ca 0; rw [hco0, Nat.add_zero] at hc
    have hlo : s1.toNat < 2 ^ 64 := UInt64.toNat_lt s1
    have hcz : (addCarryOut p1x2Hi ca 0).toNat = 0 := by
      by_cases hz : (addCarryOut p1x2Hi ca 0).toNat = 0
      · exact hz
      · have hge := Nat.le_mul_of_pos_left (2 ^ 64) (Nat.pos_of_ne_zero hz)
        have hle := Nat.le_add_left ((addCarryOut p1x2Hi ca 0).toNat * 2 ^ 64) s1.toNat
        rw [hc] at hle
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hge hle) hs1NoOv) (Nat.lt_irrefl _)
    rw [hcz, Nat.zero_mul, Nat.add_zero] at hc; exact hc
  have hsVal : s0.toNat + s1.toNat * 2 ^ 64 = x1.toNat + p1 * x2.toNat := by
    calc s0.toNat + s1.toNat * 2 ^ 64
        = s0.toNat + (p1x2Hi.toNat * 2 ^ 64 + ca.toNat * 2 ^ 64) := by rw [hs1Eq, Nat.add_mul]
      _ = (s0.toNat + ca.toNat * 2 ^ 64) + p1x2Hi.toNat * 2 ^ 64 := by
          rw [Nat.add_comm (p1x2Hi.toNat * 2 ^ 64), ← Nat.add_assoc]
      _ = (p1x2Lo.toNat + x1.toNat) + p1x2Hi.toNat * 2 ^ 64 := by rw [hcs]
      _ = x1.toNat + (p1x2Lo.toNat + p1x2Hi.toNat * 2 ^ 64) := by
          rw [Nat.add_comm p1x2Lo.toNat x1.toNat, Nat.add_assoc]
      _ = x1.toNat + p1 * x2.toNat := by rw [hmp1x2]
  -- t = p1 * p2 * x3 (< p1 * p2 * p3 < 2^192)
  have hma : aLo.toNat + aHi.toNat * 2 ^ 64 = p1p2Lo.toNat * x3.toNat := mulWide_spec p1p2Lo x3
  have hmb : bLo.toNat + bHi.toNat * 2 ^ 64 = p1p2Hi.toNat * x3.toNat := mulWide_spec p1p2Hi x3
  have hct : t1.toNat + tc.toNat * 2 ^ 64 = aHi.toNat + bLo.toNat := by
    have h := addCarry_spec aHi bLo 0; rwa [hco0, Nat.add_zero] at h
  have ht192 : p1 * p2 * x3.toNat < 2 ^ 192 := by
    have hm : p1 * p2 * (x3.toNat + 1) ≤ p1 * p2 * p3 := Nat.mul_le_mul_left (p1 * p2) hx3Lt
    have hlt : p1 * p2 * x3.toNat < p1 * p2 * (x3.toNat + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos hp1Pos hp2Pos)
    exact Nat.lt_trans (Nat.lt_of_lt_of_le hlt hm) p1p2p3_lt_pow192
  have htMul : aLo.toNat + (aHi.toNat + bLo.toNat) * 2 ^ 64 + bHi.toNat * 2 ^ 128 =
      p1 * p2 * x3.toNat := by
    calc aLo.toNat + (aHi.toNat + bLo.toNat) * 2 ^ 64 + bHi.toNat * 2 ^ 128
        = (aLo.toNat + aHi.toNat * 2 ^ 64) + (bLo.toNat + bHi.toNat * 2 ^ 64) * 2 ^ 64 := by
          rw [Nat.add_mul aHi.toNat bLo.toNat, Nat.add_mul bLo.toNat (bHi.toNat * 2 ^ 64),
              Nat.mul_assoc bHi.toNat, ← h128,
              Nat.add_assoc aLo.toNat, Nat.add_assoc aLo.toNat,
              Nat.add_assoc (aHi.toNat * 2 ^ 64)]
      _ = p1p2Lo.toNat * x3.toNat + p1p2Hi.toNat * x3.toNat * 2 ^ 64 := by rw [hma, hmb]
      _ = (p1p2Lo.toNat + p1p2Hi.toNat * 2 ^ 64) * x3.toNat := by
          rw [Nat.add_mul, Nat.mul_right_comm p1p2Hi.toNat (2 ^ 64) x3.toNat]
      _ = p1 * p2 * x3.toNat := by rw [← p1p2_split]
  have ht2NoOv : bHi.toNat + tc.toNat < 2 ^ 64 := by
    have hle : (bHi.toNat + tc.toNat) * 2 ^ 128 ≤ p1 * p2 * x3.toNat := by
      have htc_le : tc.toNat * 2 ^ 128 ≤ (aHi.toNat + bLo.toNat) * 2 ^ 64 := by
        rw [h128, ← Nat.mul_assoc, ← hct]
        exact Nat.mul_le_mul_right (2 ^ 64) (Nat.le_add_left _ _)
      calc (bHi.toNat + tc.toNat) * 2 ^ 128
          = tc.toNat * 2 ^ 128 + bHi.toNat * 2 ^ 128 := by rw [Nat.add_mul, Nat.add_comm]
        _ ≤ (aHi.toNat + bLo.toNat) * 2 ^ 64 + bHi.toNat * 2 ^ 128 :=
            Nat.add_le_add_right htc_le _
        _ ≤ aLo.toNat + ((aHi.toNat + bLo.toNat) * 2 ^ 64 + bHi.toNat * 2 ^ 128) :=
            Nat.le_add_left _ _
        _ = p1 * p2 * x3.toNat := by rw [← Nat.add_assoc, htMul]
    have hlt : (bHi.toNat + tc.toNat) * 2 ^ 128 < 2 ^ 64 * 2 ^ 128 := by
      rw [Nat.mul_comm (2 ^ 64) (2 ^ 128), ← h192]
      exact Nat.lt_of_le_of_lt hle ht192
    exact Nat.lt_of_mul_lt_mul_right hlt
  have ht2Eq : t2.toNat = bHi.toNat + tc.toNat := by
    change (bHi + tc).toNat = _
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt ht2NoOv]
  have htVal : aLo.toNat + t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128 = p1 * p2 * x3.toNat := by
    have hmid : t1.toNat * 2 ^ 64 + tc.toNat * 2 ^ 128 = (aHi.toNat + bLo.toNat) * 2 ^ 64 := by
      rw [h128, ← Nat.mul_assoc, ← Nat.add_mul, hct]
    calc aLo.toNat + t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128
        = aLo.toNat + (t1.toNat * 2 ^ 64 + tc.toNat * 2 ^ 128) + bHi.toNat * 2 ^ 128 := by
          rw [ht2Eq, Nat.add_mul, Nat.add_comm (bHi.toNat * 2 ^ 128),
              ← Nat.add_assoc (aLo.toNat + t1.toNat * 2 ^ 64), Nat.add_assoc aLo.toNat]
      _ = aLo.toNat + (aHi.toNat + bLo.toNat) * 2 ^ 64 + bHi.toNat * 2 ^ 128 := by rw [hmid]
      _ = p1 * p2 * x3.toNat := htMul
  -- Helper for 3-limb carry chain
  have hcarry_id : ∀ (x0 x1' x2' y0 y1' : UInt64),
      let z0 := addCarryLo x0 y0 0
      let c0 := addCarryOut x0 y0 0
      let z1 := addCarryLo x1' y1' c0
      let c1 := addCarryOut x1' y1' c0
      let z2 := addCarryLo x2' c1 0
      z0.toNat + z1.toNat * 2 ^ 64 +
        (z2.toNat + (addCarryOut x2' c1 0).toNat * 2 ^ 64) * 2 ^ 128 =
      (x0.toNat + x1'.toNat * 2 ^ 64 + x2'.toNat * 2 ^ 128) +
        (y0.toNat + y1'.toNat * 2 ^ 64) := by
    intro x0 x1' x2' y0 y1' z0 c0 z1 c1 z2
    have h0 : z0.toNat + c0.toNat * 2 ^ 64 = x0.toNat + y0.toNat := by
      have h := addCarry_spec x0 y0 0; rwa [hco0, Nat.add_zero] at h
    have hc0 : carryOf c0.toNat = c0.toNat := by
      have hle := addCarryOut_le_one x0 y0 0
      unfold carryOf
      by_cases hz : c0.toNat = 0
      · rw [hz, ite_eq_left rfl]
      · rw [ite_eq_right hz]; exact (Nat.le_antisymm hle (Nat.pos_of_ne_zero hz)).symm
    have h1 : z1.toNat + c1.toNat * 2 ^ 64 = x1'.toNat + y1'.toNat + c0.toNat := by
      have h := addCarry_spec x1' y1' c0; rwa [hc0] at h
    have h2 : z2.toNat + (addCarryOut x2' c1 0).toNat * 2 ^ 64 = x2'.toNat + c1.toNat := by
      have h := addCarry_spec x2' c1 0; rwa [hco0, Nat.add_zero] at h
    calc z0.toNat + z1.toNat * 2 ^ 64 + (z2.toNat + (addCarryOut x2' c1 0).toNat * 2 ^ 64) * 2 ^ 128
        = z0.toNat + z1.toNat * 2 ^ 64 + (x2'.toNat + c1.toNat) * 2 ^ 128 := by rw [h2]
      _ = z0.toNat + (z1.toNat + c1.toNat * 2 ^ 64) * 2 ^ 64 + x2'.toNat * 2 ^ 128 := by
          rw [Nat.add_mul x2'.toNat c1.toNat, Nat.add_mul z1.toNat (c1.toNat * 2 ^ 64),
              Nat.mul_assoc c1.toNat, ← h128, Nat.add_comm (x2'.toNat * 2 ^ 128),
              ← Nat.add_assoc (z0.toNat + z1.toNat * 2 ^ 64), Nat.add_assoc z0.toNat]
      _ = z0.toNat + (x1'.toNat + y1'.toNat + c0.toNat) * 2 ^ 64 + x2'.toNat * 2 ^ 128 := by
          rw [h1]
      _ = (z0.toNat + c0.toNat * 2 ^ 64) + (x1'.toNat + y1'.toNat) * 2 ^ 64 + x2'.toNat * 2 ^ 128 := by
          rw [Nat.add_mul (x1'.toNat + y1'.toNat) c0.toNat,
              Nat.add_comm ((x1'.toNat + y1'.toNat) * 2 ^ 64), ← Nat.add_assoc z0.toNat]
      _ = (x0.toNat + y0.toNat) + (x1'.toNat * 2 ^ 64 + y1'.toNat * 2 ^ 64) + x2'.toNat * 2 ^ 128 := by
          rw [h0, Nat.add_mul]
      _ = (x0.toNat + x1'.toNat * 2 ^ 64 + x2'.toNat * 2 ^ 128) + (y0.toNat + y1'.toNat * 2 ^ 64) := by
          rw [Nat.add_assoc x0.toNat y0.toNat,
              Nat.add_comm y0.toNat (x1'.toNat * 2 ^ 64 + y1'.toNat * 2 ^ 64),
              Nat.add_assoc (x1'.toNat * 2 ^ 64) (y1'.toNat * 2 ^ 64) y0.toNat,
              ← Nat.add_assoc x0.toNat,
              Nat.add_assoc (x0.toNat + x1'.toNat * 2 ^ 64),
              Nat.add_comm (y1'.toNat * 2 ^ 64 + y0.toNat) (x2'.toNat * 2 ^ 128),
              ← Nat.add_assoc (x0.toNat + x1'.toNat * 2 ^ 64),
              Nat.add_comm (y1'.toNat * 2 ^ 64) y0.toNat]
  -- Apply hcarry_id to u = t + s = C
  have huSum : u0.toNat + u1.toNat * 2 ^ 64 +
      (u2.toNat + (addCarryOut t2 uc1 0).toNat * 2 ^ 64) * 2 ^ 128 = C := by
    have h := hcarry_id s0 s1 t2 aLo t1
    -- wait: t2 is third arg in hcarry_id (s0, s1, t2) + (aLo, t1)
    dsimp only at h
    rw [← hGarner, ← hsVal, ← htVal]
    calc u0.toNat + u1.toNat * 2 ^ 64 +
          (u2.toNat + (addCarryOut t2 uc1 0).toNat * 2 ^ 64) * 2 ^ 128
        = (s0.toNat + s1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128) +
            (aLo.toNat + t1.toNat * 2 ^ 64) := h
      _ = (s0.toNat + s1.toNat * 2 ^ 64) +
            (aLo.toNat + t1.toNat * 2 ^ 64 + t2.toNat * 2 ^ 128) := by
          rw [Nat.add_assoc (s0.toNat + s1.toNat * 2 ^ 64),
              Nat.add_comm (t2.toNat * 2 ^ 128)]
  have h155_192 : (2 : Nat) ^ 155 < 2 ^ 192 := Nat.pow_lt_pow_right (by decide) (by decide)
  have huc2z : (addCarryOut t2 uc1 0).toNat = 0 := by
    by_cases hz : (addCarryOut t2 uc1 0).toNat = 0
    · exact hz
    · have hge : 2 ^ 192 ≤ (addCarryOut t2 uc1 0).toNat * 2 ^ 192 :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hz)
      have hle : (addCarryOut t2 uc1 0).toNat * 2 ^ 192 ≤ C := by
        calc (addCarryOut t2 uc1 0).toNat * 2 ^ 192
            = ((addCarryOut t2 uc1 0).toNat * 2 ^ 64) * 2 ^ 128 := by rw [h192, Nat.mul_assoc, Nat.mul_comm (2 ^ 64)]
          _ ≤ (u2.toNat + (addCarryOut t2 uc1 0).toNat * 2 ^ 64) * 2 ^ 128 :=
              Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
          _ ≤ u0.toNat + u1.toNat * 2 ^ 64 + (u2.toNat + (addCarryOut t2 uc1 0).toNat * 2 ^ 64) * 2 ^ 128 :=
              Nat.le_add_left _ _
          _ = C := huSum
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hge hle) (Nat.lt_trans hC h155_192))
        (Nat.lt_irrefl _)
  rw [huc2z, Nat.zero_mul, Nat.add_zero] at huSum
  -- Apply hcarry_id to d = u + cy = C + cy
  have hdSum : d0.toNat + d1.toNat * 2 ^ 64 +
      (d2.toNat + (addCarryOut u2 dc1 0).toNat * 2 ^ 64) * 2 ^ 128 =
      C + (cy0.toNat + cy1.toNat * 2 ^ 64) := by
    have h := hcarry_id u0 u1 u2 cy0 cy1
    dsimp only at h
    rw [← huSum]; exact h
  have hsum156 : (2 : Nat) ^ 155 + 2 ^ 92 < 2 ^ 92 * 2 ^ 64 := by
    have hp1 : (2 : Nat) ^ 92 * 2 ^ 64 = 2 ^ 156 := (Nat.pow_add 2 92 64).symm
    have hp2 : (2 : Nat) ^ 156 = 2 ^ 155 + 2 ^ 155 := by rw [Nat.pow_succ, Nat.mul_two]
    have hp3 : (2 : Nat) ^ 92 < 2 ^ 155 := Nat.pow_lt_pow_right (by decide) (by decide)
    rw [hp1, hp2]; exact Nat.add_lt_add_left hp3 _
  have hcySumLt : C + (cy0.toNat + cy1.toNat * 2 ^ 64) < 2 ^ 92 * 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add hC hcy) hsum156
  have hdc2z : (addCarryOut u2 dc1 0).toNat = 0 := by
    by_cases hz : (addCarryOut u2 dc1 0).toNat = 0
    · exact hz
    · have h156_192 : (2 : Nat) ^ 92 * 2 ^ 64 < 2 ^ 192 := by
        rw [← Nat.pow_add]; exact Nat.pow_lt_pow_right (by decide) (by decide)
      have hge : 2 ^ 192 ≤ (addCarryOut u2 dc1 0).toNat * 2 ^ 192 :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hz)
      have hle : (addCarryOut u2 dc1 0).toNat * 2 ^ 192 ≤ C + (cy0.toNat + cy1.toNat * 2 ^ 64) := by
        calc (addCarryOut u2 dc1 0).toNat * 2 ^ 192
            = ((addCarryOut u2 dc1 0).toNat * 2 ^ 64) * 2 ^ 128 := by rw [h192, Nat.mul_assoc, Nat.mul_comm (2 ^ 64)]
          _ ≤ (d2.toNat + (addCarryOut u2 dc1 0).toNat * 2 ^ 64) * 2 ^ 128 :=
              Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
          _ ≤ d0.toNat + d1.toNat * 2 ^ 64 + (d2.toNat + (addCarryOut u2 dc1 0).toNat * 2 ^ 64) * 2 ^ 128 :=
              Nat.le_add_left _ _
          _ = C + (cy0.toNat + cy1.toNat * 2 ^ 64) := hdSum
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hge hle) (Nat.lt_trans hcySumLt h156_192))
        (Nat.lt_irrefl _)
  rw [hdc2z, Nat.zero_mul, Nat.add_zero] at hdSum
  have hd12 : d0.toNat + 2 ^ 64 * (d1.toNat + d2.toNat * 2 ^ 64) =
      C + (cy0.toNat + cy1.toNat * 2 ^ 64) := by
    calc d0.toNat + 2 ^ 64 * (d1.toNat + d2.toNat * 2 ^ 64)
        = d0.toNat + (d1.toNat * 2 ^ 64 + d2.toNat * 2 ^ 128) := by
          rw [Nat.mul_add, Nat.mul_comm (2 ^ 64) d1.toNat, ← Nat.mul_assoc,
              Nat.mul_comm (2 ^ 64) d2.toNat, Nat.mul_assoc, ← h128]
      _ = d0.toNat + d1.toNat * 2 ^ 64 + d2.toNat * 2 ^ 128 := (Nat.add_assoc ..).symm
      _ = C + (cy0.toNat + cy1.toNat * 2 ^ 64) := hdSum
  have hcy'Bound : d1.toNat + d2.toNat * 2 ^ 64 < 2 ^ 92 := by
    have hle : (d1.toNat + d2.toNat * 2 ^ 64) * 2 ^ 64 ≤ C + (cy0.toNat + cy1.toNat * 2 ^ 64) := by
      rw [Nat.mul_comm, ← hd12]; exact Nat.le_add_left _ _
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hle hcySumLt)
  exact ⟨hcy'Bound, hd12⟩

theorem garnerLoop_spec (a b b1 b2 b3 out : Array UInt64) (i rem : Nat) (cy0 cy1 : UInt64)
    (h1 : i + rem ≤ b1.size) (h2 : i + rem ≤ b2.size) (h3 : i + rem ≤ b3.size)
    (ho : i + rem ≤ out.size)
    (hcap : a.size + b.size ≤ 2 ^ 28)
    (hb1 : ∀ j, i ≤ j → j < i + rem → (limbAt b1 j).toNat = linConv a b j % p1)
    (hb2 : ∀ j, i ≤ j → j < i + rem → (limbAt b2 j).toNat = linConv a b j % p2)
    (hb3 : ∀ j, i ≤ j → j < i + rem → (limbAt b3 j).toNat = linConv a b j % p3)
    (hcy : cy0.toNat + cy1.toNat * 2 ^ 64 < 2 ^ 92) :
    ∃ cy0' cy1' : UInt64,
      let out' := garnerLoop b1 b2 b3 out i rem cy0 cy1 h1 h2 h3 ho
      (∀ j, j < i → limbAt out' j = limbAt out j) ∧
      natOfWindow out' i rem + (cy0'.toNat + cy1'.toNat * 2 ^ 64) * (2 ^ 64) ^ rem =
        sumRange (fun j => linConv a b (i + j) * (2 ^ 64) ^ j) rem +
          (cy0.toNat + cy1.toNat * 2 ^ 64) := by
  induction rem generalizing out i cy0 cy1 with
  | zero =>
    exact ⟨cy0, cy1, fun _ _ => rfl, by
      simp only [natOfWindow_zero, Nat.pow_zero, Nat.mul_one, sumRange, Nat.zero_add]⟩
  | succ rem' ih =>
    unfold garnerLoop garnerDigits garnerSum3 garnerAddCarryD1 garnerAddCarryD2
    have hr1 : (b1[i]'(by omega)).toNat = linConv a b i % p1 := by
      have := hb1 i (Nat.le_refl i) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have hr2 : (b2[i]'(by omega)).toNat = linConv a b i % p2 := by
      have := hb2 i (Nat.le_refl i) (by omega); rwa [limbAt_of_lt (by omega)] at this
    have hr3 : (b3[i]'(by omega)).toNat = linConv a b i % p3 := by
      have := hb3 i (Nat.le_refl i) (by omega); rwa [limbAt_of_lt (by omega)] at this
    let r1 := b1[i]'(by omega)
    let r2 := b2[i]'(by omega)
    let r3 := b3[i]'(by omega)
    let x1 := r1
    let x1Mod2 := canonMod modU2 x1
    let d12 := subMod eps2 modU2 r2 x1Mod2
    let x2 := mulMod eps2 modU2 d12 inv12
    let x1Mod3 := canonMod modU3 x1
    let x2Mod3 := canonMod modU3 x2
    let t12Mod3 := addMod eps3 modU3 x1Mod3 (mulMod eps3 modU3 p1ModP3 x2Mod3)
    let d123 := subMod eps3 modU3 r3 t12Mod3
    let x3 := mulMod eps3 modU3 d123 inv123
    let p1x2Lo := mulWideLo modU1 x2
    let p1x2Hi := mulWideHi modU1 x2
    let s0 := addCarryLo p1x2Lo x1 0
    let ca := addCarryOut p1x2Lo x1 0
    let s1 := addCarryLo p1x2Hi ca 0
    let aLo := mulWideLo p1p2Lo x3
    let aHi := mulWideHi p1p2Lo x3
    let bLo := mulWideLo p1p2Hi x3
    let bHi := mulWideHi p1p2Hi x3
    let t1 := addCarryLo aHi bLo 0
    let tc := addCarryOut aHi bLo 0
    let t2 := bHi + tc
    let u0 := addCarryLo s0 aLo 0
    let uc0 := addCarryOut s0 aLo 0
    let u1 := addCarryLo s1 t1 uc0
    let uc1 := addCarryOut s1 t1 uc0
    let u2 := addCarryLo t2 uc1 0
    let d0 := addCarryLo u0 cy0 0
    let dc0 := addCarryOut u0 cy0 0
    let d1 := addCarryLo u1 cy1 dc0
    let dc1 := addCarryOut u1 cy1 dc0
    let d2 := addCarryLo u2 dc1 0
    have ⟨hcy'Bound, hd12⟩ := garnerStep_spec r1 r2 r3 cy0 cy1 (linConv a b i)
      (linConv_lt_bound a b i hcap) hr1 hr2 hr3 hcy
    have ho1 : i + 1 + rem' ≤ (out.set i d0 (by omega)).size := by
      rw [Array.size_set]; omega
    obtain ⟨cy0', cy1', hkeep', hwin'⟩ := ih (out.set i d0 (by omega)) (i + 1) d1 d2
      (by omega) (by omega) (by omega) ho1
      (fun j hj1 hj2 => hb1 j (by omega) (by omega))
      (fun j hj1 hj2 => hb2 j (by omega) (by omega))
      (fun j hj1 hj2 => hb3 j (by omega) (by omega))
      hcy'Bound
    refine ⟨cy0', cy1', ?_, ?_⟩
    · intro j hj
      rw [hkeep' j (by omega), limbAt_set_ne (by omega) (by omega)]
    · rw [natOfWindow_succ, hkeep' i (by omega), limbAt_set_eq (by omega)]
      have hpow_succ : (2 ^ 64) ^ (rem' + 1) = 2 ^ 64 * (2 ^ 64) ^ rem' := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hsumShift :
          sumRange (fun j => linConv a b (i + j) * (2 ^ 64) ^ j) (rem' + 1) =
            linConv a b i + 2 ^ 64 * sumRange (fun j => linConv a b (i + 1 + j) * (2 ^ 64) ^ j) rem' := by
        have hsp : rem' + 1 = 1 + rem' := by omega
        rw [hsp, sumRange_split]
        simp only [sumRange, Nat.zero_add, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
        congr 1
        rw [← sumRange_mul_left]
        apply sumRange_congr
        intro j _
        have hidx : i + (1 + j) = i + 1 + j := by omega
        have hpow1 : (2 ^ 64) ^ (1 + j) = 2 ^ 64 * (2 ^ 64) ^ j := by rw [Nat.pow_add, Nat.pow_one]
        rw [hidx, hpow1, Nat.mul_left_comm]
      rw [Nat.add_assoc, hpow_succ, ← Nat.mul_assoc,
          Nat.mul_comm (cy0'.toNat + cy1'.toNat * 2 ^ 64) (2 ^ 64),
          Nat.mul_assoc, ← Nat.mul_add, hwin', hsumShift]
      change d0.toNat + 2 ^ 64 * (d1.toNat + d2.toNat * 2 ^ 64) =
          linConv a b i + (cy0.toNat + cy1.toNat * 2 ^ 64) at hd12
      calc d0.toNat + 2 ^ 64 *
              (sumRange (fun j => linConv a b (i + 1 + j) * (2 ^ 64) ^ j) rem' +
                (d1.toNat + d2.toNat * 2 ^ 64))
          = d0.toNat + 2 ^ 64 * (d1.toNat + d2.toNat * 2 ^ 64) +
              2 ^ 64 * sumRange (fun j => linConv a b (i + 1 + j) * (2 ^ 64) ^ j) rem' := by
            rw [Nat.mul_add, Nat.add_assoc,
              Nat.add_comm (2 ^ 64 * sumRange (fun j => linConv a b (i + 1 + j) * (2 ^ 64) ^ j) rem'),
              ← Nat.add_assoc]
        _ = linConv a b i + (cy0.toNat + cy1.toNat * 2 ^ 64) +
              2 ^ 64 * sumRange (fun j => linConv a b (i + 1 + j) * (2 ^ 64) ^ j) rem' := by
            rw [hd12]
        _ = linConv a b i +
              2 ^ 64 * sumRange (fun j => linConv a b (i + 1 + j) * (2 ^ 64) ^ j) rem' +
              (cy0.toNat + cy1.toNat * 2 ^ 64) := by
            rw [Nat.add_right_comm]

end NttMul

/-- **End-to-end correctness of 3-prime NTT big-integer multiplication (`nttMulLimbs`).** -/
theorem nttMulLimbs_spec (a b : Array UInt64) (h : a.size + b.size ≤ 2 ^ 28) :
    (nttMulLimbs a b).size = a.size + b.size ∧
    natOfLimbs (nttMulLimbs a b).toList = natOfLimbs a.toList * natOfLimbs b.toList := by
  unfold nttMulLimbs
  by_cases hempty : (a.size = 0 || b.size = 0) = true
  · rw [ite_eq_left hempty]
    have hz : a.size = 0 ∨ b.size = 0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hempty; exact hempty
    refine ⟨Array.size_replicate .., ?_⟩
    have hzero : natOfLimbs (Array.replicate (a.size + b.size) (0 : UInt64)).toList = 0 := by
      rw [← NttMul.sumRange_limbs_eq_natOfLimbs,
        NttMul.sumRange_congr (g := fun _ => 0)]
      · exact NttMul.sumRange_zero_fun _
      · intro j hj
        rw [limbAt_of_lt hj, Array.getElem_replicate, UInt64.toNat_zero, Nat.zero_mul]
    rw [hzero]
    rcases hz with ha0 | hb0
    · have hae : a.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact ha0)
      rw [hae, natOfLimbs_nil, Nat.zero_mul]
    · have hbe : b.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact hb0)
      rw [hbe, natOfLimbs_nil, Nat.mul_zero]
  · rw [ite_eq_right hempty]
    have hne : 0 < a.size ∧ 0 < b.size := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hempty; omega
    have hcap : a.size + b.size ≤ 1 <<< 28 := by
      have : (1 : Nat) <<< 28 = 2 ^ 28 := by decide
      omega
    rw [dite_eq_left hcap]
    let outLen := a.size + b.size
    let k := NttMul.nextLog2 outLen
    let n := 1 <<< k
    have hn : n = 2 ^ k := by dsimp only [n]; rw [Nat.shiftLeft_eq, Nat.one_mul]
    have ⟨hk32', hge'⟩ := NttMul.nextLog2_spec outLen h
    have hge : outLen ≤ n := by rw [hn]; exact hge'
    have hk1 : 1 ≤ k := by
      by_cases h0 : k = 0
      · change outLen ≤ 2 ^ k at hge'
        rw [h0, Nat.pow_zero] at hge'; omega
      · omega
    have hk32 : k ≤ 32 := by omega
    have ha : a.size ≤ n := by omega
    have hb : b.size ≤ n := by omega
    have ⟨he1p, he1l, hm1, hmp1, ho1⟩ := NttMul.eps1_spec
    have ⟨he2p, he2l, hm2, hmp2, ho2⟩ := NttMul.eps2_spec
    have ⟨he3p, he3l, hm3, hmp3, ho3⟩ := NttMul.eps3_spec
    have ⟨hw1h, hw1i⟩ := NttMul.w1_root_spec
    have ⟨hw2h, hw2i⟩ := NttMul.w2_root_spec
    have ⟨hw3h, hw3i⟩ := NttMul.w3_root_spec
    let b1 := NttMul.convolvePrime NttMul.eps1 NttMul.modU1 NttMul.w1 NttMul.iw1 a b k n hn ha hb
    let b2 := NttMul.convolvePrime NttMul.eps2 NttMul.modU2 NttMul.w2 NttMul.iw2 a b k n hn ha hb
    let b3 := NttMul.convolvePrime NttMul.eps3 NttMul.modU3 NttMul.w3 NttMul.iw3 a b k n hn ha hb
    have hb1Spec := NttMul.convolvePrime_spec NttMul.eps1 NttMul.modU1 NttMul.w1 NttMul.iw1 a b k n hn ha hb hge hk1 hk32
      he1p he1l hm1 (hmp1.symm ▸ ho1) (hmp1.symm ▸ hw1h) (hmp1.symm ▸ hw1i)
    have hb2Spec := NttMul.convolvePrime_spec NttMul.eps2 NttMul.modU2 NttMul.w2 NttMul.iw2 a b k n hn ha hb hge hk1 hk32
      he2p he2l hm2 (hmp2.symm ▸ ho2) (hmp2.symm ▸ hw2h) (hmp2.symm ▸ hw2i)
    have hb3Spec := NttMul.convolvePrime_spec NttMul.eps3 NttMul.modU3 NttMul.w3 NttMul.iw3 a b k n hn ha hb hge hk1 hk32
      he3p he3l hm3 (hmp3.symm ▸ ho3) (hmp3.symm ▸ hw3h) (hmp3.symm ▸ hw3i)
    have h1 : 0 + outLen ≤ b1.size := by rw [Nat.zero_add, NttMul.convolvePrime_size]; exact hge
    have h2 : 0 + outLen ≤ b2.size := by rw [Nat.zero_add, NttMul.convolvePrime_size]; exact hge
    have h3 : 0 + outLen ≤ b3.size := by rw [Nat.zero_add, NttMul.convolvePrime_size]; exact hge
    let out0 := Array.replicate outLen (0 : UInt64)
    have ho : 0 + outLen ≤ out0.size := by rw [Nat.zero_add, Array.size_replicate]; exact Nat.le_refl _
    have hsz : (NttMul.garnerLoop b1 b2 b3 out0 0 outLen 0 0 h1 h2 h3 ho).size = outLen := by
      rw [NttMul.garnerLoop_size, Array.size_replicate]
    refine ⟨hsz, ?_⟩
    obtain ⟨cy0', cy1', _, hwin⟩ := NttMul.garnerLoop_spec a b b1 b2 b3 out0 0 outLen 0 0 h1 h2 h3 ho h
      (fun j _ hj => by have := (hb1Spec j (by omega)).2; rwa [hmp1] at this)
      (fun j _ hj => by have := (hb2Spec j (by omega)).2; rwa [hmp2] at this)
      (fun j _ hj => by have := (hb3Spec j (by omega)).2; rwa [hmp3] at this)
      (by show 0 + 0 * 2 ^ 64 < 2 ^ 92; decide)
    simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hwin
    have hprodLt : natOfLimbs a.toList * natOfLimbs b.toList < (2 ^ 64) ^ outLen := by
      have haLt := natOfLimbs_lt a.toList
      have hbLt := natOfLimbs_lt b.toList
      rw [Array.length_toList] at haLt hbLt
      have hmul := Nat.mul_lt_mul_of_lt_of_lt haLt hbLt
      rwa [← Nat.pow_add] at hmul
    rw [NttMul.linConv_weighted_sum a b] at hwin
    have hcy0 : cy0'.toNat + cy1'.toNat * 2 ^ 64 = 0 := by
      by_cases hz : cy0'.toNat + cy1'.toNat * 2 ^ 64 = 0
      · exact hz
      · have hpos : 1 ≤ cy0'.toNat + cy1'.toNat * 2 ^ 64 := Nat.pos_of_ne_zero hz
        have hgeP : (2 ^ 64) ^ outLen ≤
            (cy0'.toNat + cy1'.toNat * 2 ^ 64) * (2 ^ 64) ^ outLen :=
          Nat.le_mul_of_pos_left _ hpos
        omega
    rw [hcy0, Nat.zero_mul, Nat.add_zero] at hwin
    rw [natOfLimbs_toList, hsz, hwin]

/-- **End-to-end correctness of 3-prime NTT big-integer squaring (`nttSqrLimbs`).** -/
theorem nttSqrLimbs_spec (a : Array UInt64) (h : 2 * a.size ≤ 2 ^ 28) :
    (nttSqrLimbs a).size = 2 * a.size ∧
    natOfLimbs (nttSqrLimbs a).toList = natOfLimbs a.toList * natOfLimbs a.toList := by
  have h' : a.size + a.size ≤ 2 ^ 28 := by omega
  have hsz2 : a.size + a.size = 2 * a.size := by omega
  unfold nttSqrLimbs
  by_cases ha0 : a.size = 0
  · rw [ite_eq_left ha0]
    have hae : a.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact ha0)
    rw [hae, natOfLimbs_nil, ha0]; decide
  · rw [ite_eq_right ha0]
    have hcap : a.size + a.size ≤ 1 <<< 28 := by
      have : (1 : Nat) <<< 28 = 2 ^ 28 := by decide
      omega
    rw [dite_eq_left hcap]
    let outLen := a.size + a.size
    let k := NttMul.nextLog2 outLen
    let n := 1 <<< k
    have hn : n = 2 ^ k := by dsimp only [n]; rw [Nat.shiftLeft_eq, Nat.one_mul]
    have ⟨hk32', hge'⟩ := NttMul.nextLog2_spec outLen h'
    have hge : outLen ≤ n := by rw [hn]; exact hge'
    have hk1 : 1 ≤ k := by
      by_cases h0 : k = 0
      · change outLen ≤ 2 ^ k at hge'
        rw [h0, Nat.pow_zero] at hge'; omega
      · omega
    have hk32 : k ≤ 32 := by omega
    have ha : a.size ≤ n := by omega
    have ⟨he1p, he1l, hm1, hmp1, ho1⟩ := NttMul.eps1_spec
    have ⟨he2p, he2l, hm2, hmp2, ho2⟩ := NttMul.eps2_spec
    have ⟨he3p, he3l, hm3, hmp3, ho3⟩ := NttMul.eps3_spec
    have ⟨hw1h, hw1i⟩ := NttMul.w1_root_spec
    have ⟨hw2h, hw2i⟩ := NttMul.w2_root_spec
    have ⟨hw3h, hw3i⟩ := NttMul.w3_root_spec
    let b1 := NttMul.squarePrime NttMul.eps1 NttMul.modU1 NttMul.w1 NttMul.iw1 a k n hn ha
    let b2 := NttMul.squarePrime NttMul.eps2 NttMul.modU2 NttMul.w2 NttMul.iw2 a k n hn ha
    let b3 := NttMul.squarePrime NttMul.eps3 NttMul.modU3 NttMul.w3 NttMul.iw3 a k n hn ha
    have hb1Spec := NttMul.squarePrime_spec NttMul.eps1 NttMul.modU1 NttMul.w1 NttMul.iw1 a k n hn ha hge hk1 hk32
      he1p he1l hm1 (hmp1.symm ▸ ho1) (hmp1.symm ▸ hw1h) (hmp1.symm ▸ hw1i)
    have hb2Spec := NttMul.squarePrime_spec NttMul.eps2 NttMul.modU2 NttMul.w2 NttMul.iw2 a k n hn ha hge hk1 hk32
      he2p he2l hm2 (hmp2.symm ▸ ho2) (hmp2.symm ▸ hw2h) (hmp2.symm ▸ hw2i)
    have hb3Spec := NttMul.squarePrime_spec NttMul.eps3 NttMul.modU3 NttMul.w3 NttMul.iw3 a k n hn ha hge hk1 hk32
      he3p he3l hm3 (hmp3.symm ▸ ho3) (hmp3.symm ▸ hw3h) (hmp3.symm ▸ hw3i)
    have h1 : 0 + outLen ≤ b1.size := by rw [Nat.zero_add, NttMul.squarePrime_size]; exact hge
    have h2 : 0 + outLen ≤ b2.size := by rw [Nat.zero_add, NttMul.squarePrime_size]; exact hge
    have h3 : 0 + outLen ≤ b3.size := by rw [Nat.zero_add, NttMul.squarePrime_size]; exact hge
    let out0 := Array.replicate outLen (0 : UInt64)
    have ho : 0 + outLen ≤ out0.size := by rw [Nat.zero_add, Array.size_replicate]; exact Nat.le_refl _
    have hsz : (NttMul.garnerLoop b1 b2 b3 out0 0 outLen 0 0 h1 h2 h3 ho).size = outLen := by
      rw [NttMul.garnerLoop_size, Array.size_replicate]
    refine ⟨hsz.trans hsz2, ?_⟩
    obtain ⟨cy0', cy1', _, hwin⟩ := NttMul.garnerLoop_spec a a b1 b2 b3 out0 0 outLen 0 0 h1 h2 h3 ho h'
      (fun j _ hj => by have := (hb1Spec j (by omega)).2; rwa [hmp1] at this)
      (fun j _ hj => by have := (hb2Spec j (by omega)).2; rwa [hmp2] at this)
      (fun j _ hj => by have := (hb3Spec j (by omega)).2; rwa [hmp3] at this)
      (by show 0 + 0 * 2 ^ 64 < 2 ^ 92; decide)
    simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hwin
    have hprodLt : natOfLimbs a.toList * natOfLimbs a.toList < (2 ^ 64) ^ outLen := by
      have haLt := natOfLimbs_lt a.toList
      rw [Array.length_toList] at haLt
      have hmul := Nat.mul_lt_mul_of_lt_of_lt haLt haLt
      rwa [← Nat.pow_add] at hmul
    rw [NttMul.linConv_weighted_sum a a] at hwin
    have hcy0 : cy0'.toNat + cy1'.toNat * 2 ^ 64 = 0 := by
      by_cases hz : cy0'.toNat + cy1'.toNat * 2 ^ 64 = 0
      · exact hz
      · have hpos : 1 ≤ cy0'.toNat + cy1'.toNat * 2 ^ 64 := Nat.pos_of_ne_zero hz
        have hgeP : (2 ^ 64) ^ outLen ≤
            (cy0'.toNat + cy1'.toNat * 2 ^ 64) * (2 ^ 64) ^ outLen :=
          Nat.le_mul_of_pos_left _ hpos
        omega
    rw [hcy0, Nat.zero_mul, Nat.add_zero] at hwin
    rw [natOfLimbs_toList, hsz, hwin]

/-! ## Axiom Fences -/

/-- info: 'IxMP.Mpn.NttMul.toNat_reduce128Sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttMul.toNat_reduce128Sub

/-- info: 'IxMP.Mpn.NttMul.p2_primRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttMul.p2_primRoot

/-- info: 'IxMP.Mpn.NttMul.p2_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttMul.p2_prime

/-- info: 'IxMP.Mpn.NttMul.p3_primRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttMul.p3_primRoot

/-- info: 'IxMP.Mpn.NttMul.p3_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttMul.p3_prime

/-- info: 'IxMP.Mpn.NttMul.garner3_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttMul.garner3_exact

/-- info: 'IxMP.Mpn.nttMulLimbs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.nttMulLimbs_spec

/-- info: 'IxMP.Mpn.nttSqrLimbs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.nttSqrLimbs_spec

end IxMP.Mpn
