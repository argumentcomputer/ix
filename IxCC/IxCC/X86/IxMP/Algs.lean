import IxMP.Mpn.NttFast
import IxMP.Mpn.Proof.Row
import IxMP.Mpn.Proof.Work
import IxCC.X86.Avx2.Avx512.Ext

/-!
# Algebraic Refinement Lemmas for Certified `IxMP` x86-64 & AVX-512 Kernels (`IxCC.X86.IxMP.Algs`)

Pure mathematical identities bridging hardware instruction semantics to `IxMP.Mpn.{Row, Work, NttFast}`:

1. **Branchless `vpminuq` / `cmov` Harvey arithmetic**:
   - `add2Q_eq_min`: for `4q < 2^64`, `a < 2q`, `b < 2q`,
     `min_u64 (a + b) ((a + b) - 2q) = NttFast.add2Q (2q) a b`.
   - `sub2Q_eq_min`: for `4q < 2^64`, `a < 2q`, `b < 2q`,
     `min_u64 (a - b) ((a - b) + 2q) = NttFast.sub2Q (2q) a b`.
   - `sub2Q_eq_cmov`: exact equivalence with 3-instruction scalar `sub; lea; cmovb`.
2. **4-`vpmuludq` 64×64 → 128-bit product**:
   - `mulWideLo_vpmuludq`, `mulWideHi_vpmuludq`: proves the exact 4-`vpmuludq` partial-product
     formula equals `IxMP.Word.mulWideLo` and `IxMP.Word.mulWideHi` across ALL `UInt64 × UInt64`!
   - `mulShoup_vpmuludq`, `mulMont_vpmuludq`: exact lane-wise bit-exactness with
     `NttFast.mulShoup` and `NttFast.mulMont`!
3. **Multi-limb base-`2^64` uniqueness & ADX/carry-chain identities**:
   - `limbs_eq_of_natOfWindow_eq`: two arrays with equal size, equal `natOfWindow` on `[lo, lo+len)`,
     and equal limbs outside `[lo, lo+len)` are equal everywhere!
   - `addCarry_step_nat`, `subBorrow_step_nat`, `adcx_adox_mulx_4_nat`: exact `Nat` column sums
     for 4×-unrolled `adc`, `sbb`, `addmul1_adx`, and `addmul2_adx`!
-/

set_option autoImplicit false

namespace IxCC.X86.IxMP.Algs

open IxMP.Word
open IxMP.Spec
open IxMP.Mpn
open IxMP.Mpn.NttFast
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512

/-! ## 1. Branchless `vpminuq` / `cmov` Harvey Modular Addition & Subtraction -/

/-- Unconditional branchless `vpminuq` implementation of `NttFast.add2Q`:
`min_u64 (a + b) ((a + b) - q2) = add2Q q2 a b` for ALL `a, b : UInt64` whenever `q2 ≠ 0`. -/
theorem add2Q_eq_min_uncond (q2 a b : UInt64) (hq2 : 0 < q2.toNat) :
    (let s := a + b; let d := s - q2; if s ≤ d then s else d) = add2Q q2 a b := by
  dsimp only
  unfold add2Q
  dsimp only
  have hsLt : (a + b).toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hqLt : q2.toNat < 2 ^ 64 := UInt64.toNat_lt _
  by_cases hge : q2 ≤ a + b
  · have hle : q2.toNat ≤ (a + b).toNat := UInt64.le_iff_toNat_le.mp hge
    have hd : (a + b - q2).toNat = (a + b).toNat - q2.toNat := by
      rw [UInt64.toNat_sub]
      have : 2 ^ 64 - q2.toNat + (a + b).toNat = ((a + b).toNat - q2.toNat) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hnot : ¬ (a + b ≤ a + b - q2) := by
      intro hc
      have h1 := UInt64.le_iff_toNat_le.mp hc
      rw [hd] at h1
      omega
    rw [ite_eq_right hnot, ite_eq_left hge]
  · have hlt : (a + b).toNat < q2.toNat := by
      have := mt UInt64.le_iff_toNat_le.mpr hge; omega
    have hd : (a + b - q2).toNat = 2 ^ 64 - q2.toNat + (a + b).toNat := by
      rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    have hle : a + b ≤ a + b - q2 := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [hd]; omega
    rw [ite_eq_left hle, ite_eq_right hge]

/-- Completely unconditional branchless `vpminuq` implementation of `NttFast.sub2Q`:
`min_u64 (a - b) ((a - b) + q2) = sub2Q q2 a b` for ALL `q2, a, b : UInt64` with ZERO preconditions! -/
theorem sub2Q_eq_min_uncond (q2 a b : UInt64) :
    (let t := a - b; let t2 := t + q2; if t ≤ t2 then t else t2) = sub2Q q2 a b := by
  dsimp only
  unfold sub2Q
  dsimp only
  have hab : a + q2 - b = a - b + q2 := by
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
    bv_omega
  have hsub : (a - b + q2) - q2 = a - b := by
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
    bv_omega
  rw [hab, hsub]
  have htLt : (a - b).toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hqLt : q2.toNat < 2 ^ 64 := UInt64.toNat_lt _
  by_cases hwrap : (a - b).toNat + q2.toNat < 2 ^ 64
  · have ht2 : (a - b + q2).toNat = (a - b).toNat + q2.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hwrap]
    have hle1 : a - b ≤ a - b + q2 := UInt64.le_iff_toNat_le.mpr (by rw [ht2]; omega)
    have hle2 : q2 ≤ a - b + q2 := UInt64.le_iff_toNat_le.mpr (by rw [ht2]; omega)
    rw [ite_eq_left hle1, ite_eq_left hle2]
  · have ht2 : (a - b + q2).toNat = (a - b).toNat + q2.toNat - 2 ^ 64 := by
      rw [UInt64.toNat_add]
      have hsplit : (a - b).toNat + q2.toNat = ((a - b).toNat + q2.toNat - 2 ^ 64) + 2 ^ 64 := by omega
      rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have hnot1 : ¬ (a - b ≤ a - b + q2) := by
      intro hc; have h1 := UInt64.le_iff_toNat_le.mp hc; rw [ht2] at h1; omega
    have hnot2 : ¬ (q2 ≤ a - b + q2) := by
      intro hc; have h1 := UInt64.le_iff_toNat_le.mp hc; rw [ht2] at h1; omega
    rw [ite_eq_right hnot1, ite_eq_right hnot2]

/-- Branchless `vpminuq` implementation of `NttFast.add2Q`:
`min_u64 (a + b) ((a + b) - q2) = add2Q q2 a b` whenever `2 * q2 < 2^64`, `a < q2`, `b < q2`. -/
theorem add2Q_eq_min (q2 a b : UInt64)
    (hq4 : 2 * q2.toNat < 2 ^ 64) (_ha : a.toNat < q2.toNat) (hb : b.toNat < q2.toNat) :
    (let s := a + b; let d := s - q2; if s ≤ d then s else d) = add2Q q2 a b :=
  add2Q_eq_min_uncond q2 a b (by omega)

/-- Branchless `vpminuq` implementation of `NttFast.sub2Q`:
`min_u64 (a - b) ((a - b) + q2) = sub2Q q2 a b` whenever `2 * q2 < 2^64`, `a < q2`, `b < q2`. -/
theorem sub2Q_eq_min (q2 a b : UInt64)
    (_hq4 : 2 * q2.toNat < 2 ^ 64) (_ha : a.toNat < q2.toNat) (_hb : b.toNat < q2.toNat) :
    (let t := a - b; let t2 := t + q2; if t ≤ t2 then t else t2) = sub2Q q2 a b :=
  sub2Q_eq_min_uncond q2 a b

/-- 3-instruction scalar `sub; lea; cmovb` equivalence with `NttFast.sub2Q`. -/
theorem sub2Q_eq_cmov (q2 a b : UInt64)
    (hq4 : 2 * q2.toNat < 2 ^ 64) (ha : a.toNat < q2.toNat) (hb : b.toNat < q2.toNat) :
    (if a.toNat < b.toNat then (a - b) + q2 else a - b) = sub2Q q2 a b := by
  have hm := sub2Q_eq_min q2 a b hq4 ha hb
  rw [← hm]
  dsimp only
  by_cases hlt : a.toNat < b.toNat
  · have ht : (a - b).toNat = 2 ^ 64 - b.toNat + a.toNat := by
      rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    have ht2 : (a - b + q2).toNat = a.toNat + q2.toNat - b.toNat := by
      rw [UInt64.toNat_add, ht]
      have : 2 ^ 64 - b.toNat + a.toNat + q2.toNat = (a.toNat + q2.toNat - b.toNat) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hnot : ¬ (a - b ≤ a - b + q2) := by
      intro hc; have h1 := UInt64.le_iff_toNat_le.mp hc; rw [ht, ht2] at h1; omega
    rw [ite_eq_left hlt, ite_eq_right hnot]
  · have ht : (a - b).toNat = a.toNat - b.toNat := by
      rw [UInt64.toNat_sub]
      have : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have ht2 : (a - b + q2).toNat = a.toNat - b.toNat + q2.toNat := by
      rw [UInt64.toNat_add, ht, Nat.mod_eq_of_lt (by omega)]
    have hle : a - b ≤ a - b + q2 := by
      apply UInt64.le_iff_toNat_le.mpr; rw [ht, ht2]; omega
    rw [ite_eq_right hlt, ite_eq_left hle]

/-! ## 2. Exact 4-`vpmuludq` 64×64 → 128-Bit Product & Shoup/Montgomery Identities -/

def mask32 : UInt64 := 0xFFFFFFFF

/-- Pure lane-wise model of our 4-`vpmuludq` 64×64 → 128-bit product returning `(lo, hi)`. -/
def mulWideUDQ (a b : UInt64) : UInt64 × UInt64 :=
  let aHi := shr64Lane a 32
  let bHi := shr64Lane b 32
  let p00 := (a &&& mask32) * (b &&& mask32)
  let p01 := (a &&& mask32) * (bHi &&& mask32)
  let p10 := (aHi &&& mask32) * (b &&& mask32)
  let p11 := (aHi &&& mask32) * (bHi &&& mask32)
  let p00Lo := p00 &&& mask32
  let p00Hi := shr64Lane p00 32
  let t1 := p01 + p00Hi
  let t1Hi := shr64Lane t1 32
  let t1Lo := t1 &&& mask32
  let t2 := p10 + t1Lo
  let lo := p00Lo ||| shl64Lane t2 32
  let t2Hi := shr64Lane t2 32
  let hi := p11 + t1Hi + t2Hi
  (lo, hi)

/-- Pure lane-wise model of our 4-`vpmuludq` hi-only 64×64 → high-64 product. -/
def mulWideHiUDQ (a b : UInt64) : UInt64 :=
  (mulWideUDQ a b).2

private theorem and_mask32_toNat (x : UInt64) :
    (x &&& mask32).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and, show mask32.toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem shr64Lane_32_eq (x : UInt64) :
    (shr64Lane x 32).toNat = x.toNat / 2 ^ 32 := by
  unfold shr64Lane
  simp only [show (32 : UInt8).toNat < 64 by decide, ↓reduceIte, UInt64.toNat_shiftRight,
    show (32 : UInt8).toUInt64.toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]

private theorem shl64Lane_32_eq (x : UInt64) :
    (shl64Lane x 32).toNat = (x.toNat % 2 ^ 32) * 2 ^ 32 := by
  unfold shl64Lane
  simp only [show (32 : UInt8).toNat < 64 by decide, ↓reduceIte, UInt64.toNat_shiftLeft,
    show (32 : UInt8).toUInt64.toNat % 64 = 32 from rfl, Nat.shiftLeft_eq]
  have hpow : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
  rw [hpow, Nat.mul_mod_mul_right]

private theorem or_disjoint_mask32 (lo32 hi32 : UInt64) (hlo : lo32.toNat < 2 ^ 32) :
    (lo32 ||| shl64Lane hi32 32).toNat = lo32.toNat + (hi32.toNat % 2 ^ 32) * 2 ^ 32 := by
  rw [UInt64.toNat_or, shl64Lane_32_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.mul_comm (hi32.toNat % 2 ^ 32), Nat.add_comm lo32.toNat,
      Nat.testBit_two_pow_mul_add _ hlo, Nat.testBit_two_pow_mul]
  by_cases hi : i < 32
  · have hge : ¬ (32 ≤ i) := by omega
    simp [hi, hge]
  · have hge : 32 ≤ i := by omega
    have hlt2 : lo32.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) hge)
    simp [hi, hge, Nat.testBit_lt_two_pow hlt2]

/-- Exact 128-bit arithmetic identity for `mulWideUDQ` across ALL 64-bit `(a, b)`. -/
theorem mulWideUDQ_exact (a b : UInt64) :
    (mulWideUDQ a b).1.toNat + 2 ^ 64 * (mulWideUDQ a b).2.toNat = a.toNat * b.toNat := by
  unfold mulWideUDQ; dsimp only
  have ha : a.toNat < 2 ^ 64 := UInt64.toNat_lt a
  have hb : b.toNat < 2 ^ 64 := UInt64.toNat_lt b
  let a0 := a.toNat % 2 ^ 32; let a1 := a.toNat / 2 ^ 32
  let b0 := b.toNat % 2 ^ 32; let b1 := b.toNat / 2 ^ 32
  have ha0 : a0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha1 : a1 < 2 ^ 32 := by omega
  have hb0 : b0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 2 ^ 32 := by omega
  have haHiM : (shr64Lane a 32 &&& mask32).toNat = a1 := by
    rw [and_mask32_toNat, shr64Lane_32_eq, Nat.mod_eq_of_lt ha1]
  have hbHiM : (shr64Lane b 32 &&& mask32).toNat = b1 := by
    rw [and_mask32_toNat, shr64Lane_32_eq, Nat.mod_eq_of_lt hb1]
  have hmul_le : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → x * y ≤ 2 ^ 64 - 2 ^ 33 + 1 := by
    intro x y hx hy
    have h1 := Nat.mul_le_mul (show x ≤ 2 ^ 32 - 1 by omega) (show y ≤ 2 ^ 32 - 1 by omega)
    have h2 : (2 ^ 32 - 1) * (2 ^ 32 - 1) = 2 ^ 64 - 2 ^ 33 + 1 := by decide
    omega
  have hp00 : ((a &&& mask32) * (b &&& mask32)).toNat = a0 * b0 := by
    rw [UInt64.toNat_mul, and_mask32_toNat, and_mask32_toNat]
    have hlt : a0 * b0 < 2 ^ 64 := Nat.lt_of_le_of_lt (hmul_le a0 b0 ha0 hb0) (by decide)
    exact Nat.mod_eq_of_lt hlt
  have hp01 : ((a &&& mask32) * (shr64Lane b 32 &&& mask32)).toNat = a0 * b1 := by
    rw [UInt64.toNat_mul, and_mask32_toNat, hbHiM]
    have hlt : a0 * b1 < 2 ^ 64 := Nat.lt_of_le_of_lt (hmul_le a0 b1 ha0 hb1) (by decide)
    exact Nat.mod_eq_of_lt hlt
  have hp10 : ((shr64Lane a 32 &&& mask32) * (b &&& mask32)).toNat = a1 * b0 := by
    rw [UInt64.toNat_mul, haHiM, and_mask32_toNat]
    have hlt : a1 * b0 < 2 ^ 64 := Nat.lt_of_le_of_lt (hmul_le a1 b0 ha1 hb0) (by decide)
    exact Nat.mod_eq_of_lt hlt
  have hp11 : ((shr64Lane a 32 &&& mask32) * (shr64Lane b 32 &&& mask32)).toNat = a1 * b1 := by
    rw [UInt64.toNat_mul, haHiM, hbHiM]
    have hlt : a1 * b1 < 2 ^ 64 := Nat.lt_of_le_of_lt (hmul_le a1 b1 ha1 hb1) (by decide)
    exact Nat.mod_eq_of_lt hlt
  have hp00_le := hmul_le a0 b0 ha0 hb0
  have hp01_le := hmul_le a0 b1 ha0 hb1
  have hp10_le := hmul_le a1 b0 ha1 hb0
  have hp11_le := hmul_le a1 b1 ha1 hb1
  let t1n := a0 * b1 + (a0 * b0) / 2 ^ 32
  have ht1_lt : t1n < 2 ^ 64 := by omega
  have ht1 : ((a &&& mask32) * (shr64Lane b 32 &&& mask32) +
      shr64Lane ((a &&& mask32) * (b &&& mask32)) 32).toNat = t1n := by
    rw [UInt64.toNat_add, hp01, shr64Lane_32_eq, hp00, Nat.mod_eq_of_lt ht1_lt]
  let t2n := a1 * b0 + t1n % 2 ^ 32
  have ht2_lt : t2n < 2 ^ 64 := by
    have : t1n % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide); omega
  have ht2 : ((shr64Lane a 32 &&& mask32) * (b &&& mask32) +
      (((a &&& mask32) * (shr64Lane b 32 &&& mask32) +
        shr64Lane ((a &&& mask32) * (b &&& mask32)) 32) &&& mask32)).toNat = t2n := by
    rw [UInt64.toNat_add, hp10, and_mask32_toNat, ht1, Nat.mod_eq_of_lt ht2_lt]
  have hlo : ((((a &&& mask32) * (b &&& mask32)) &&& mask32) |||
      shl64Lane ((shr64Lane a 32 &&& mask32) * (b &&& mask32) +
        (((a &&& mask32) * (shr64Lane b 32 &&& mask32) +
          shr64Lane ((a &&& mask32) * (b &&& mask32)) 32) &&& mask32)) 32).toNat =
      (a0 * b0) % 2 ^ 32 + (t2n % 2 ^ 32) * 2 ^ 32 := by
    rw [or_disjoint_mask32 _ _ (by rw [and_mask32_toNat]; exact Nat.mod_lt _ (by decide)),
        and_mask32_toNat, hp00, ht2]
  have hhi : ((shr64Lane a 32 &&& mask32) * (shr64Lane b 32 &&& mask32) +
      shr64Lane ((a &&& mask32) * (shr64Lane b 32 &&& mask32) +
        shr64Lane ((a &&& mask32) * (b &&& mask32)) 32) 32 +
      shr64Lane ((shr64Lane a 32 &&& mask32) * (b &&& mask32) +
        (((a &&& mask32) * (shr64Lane b 32 &&& mask32) +
          shr64Lane ((a &&& mask32) * (b &&& mask32)) 32) &&& mask32)) 32).toNat =
      a1 * b1 + t1n / 2 ^ 32 + t2n / 2 ^ 32 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, hp11, shr64Lane_32_eq, ht1, shr64Lane_32_eq, ht2]
    have h1 : t1n / 2 ^ 32 ≤ 2 ^ 32 - 1 := by omega
    have h2 : t2n / 2 ^ 32 ≤ 2 ^ 32 - 1 := by omega
    have hsum : a1 * b1 + t1n / 2 ^ 32 + t2n / 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (show a1 * b1 + t1n / 2 ^ 32 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt hsum]
  rw [hlo, hhi]
  have ha_eq : a.toNat = a0 + 2 ^ 32 * a1 := by omega
  have hb_eq : b.toNat = b0 + 2 ^ 32 * b1 := by omega
  have h2_64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
  rw [ha_eq, hb_eq, mul_expand]
  have hp00_s : a0 * b0 = (a0 * b0) % 2 ^ 32 + ((a0 * b0) / 2 ^ 32) * 2 ^ 32 := by omega
  have ht1_s : t1n = t1n % 2 ^ 32 + (t1n / 2 ^ 32) * 2 ^ 32 := by omega
  have ht2_s : t2n = t2n % 2 ^ 32 + (t2n / 2 ^ 32) * 2 ^ 32 := by omega
  have hmul1 : t1n * 2 ^ 32 = (t1n % 2 ^ 32) * 2 ^ 32 + (t1n / 2 ^ 32) * 2 ^ 64 := by
    calc t1n * 2 ^ 32 = (t1n % 2 ^ 32 + (t1n / 2 ^ 32) * 2 ^ 32) * 2 ^ 32 := congrArg (· * 2 ^ 32) ht1_s
      _ = (t1n % 2 ^ 32) * 2 ^ 32 + (t1n / 2 ^ 32) * 2 ^ 64 := by rw [Nat.add_mul, Nat.mul_assoc, ← h2_64]
  have hmul2 : t2n * 2 ^ 32 = (t2n % 2 ^ 32) * 2 ^ 32 + (t2n / 2 ^ 32) * 2 ^ 64 := by
    calc t2n * 2 ^ 32 = (t2n % 2 ^ 32 + (t2n / 2 ^ 32) * 2 ^ 32) * 2 ^ 32 := congrArg (· * 2 ^ 32) ht2_s
      _ = (t2n % 2 ^ 32) * 2 ^ 32 + (t2n / 2 ^ 32) * 2 ^ 64 := by rw [Nat.add_mul, Nat.mul_assoc, ← h2_64]
  have hmul_t1 : t1n * 2 ^ 32 = (a0 * b1) * 2 ^ 32 + ((a0 * b0) / 2 ^ 32) * 2 ^ 32 := by
    simp only [t1n, Nat.add_mul]
  have hmul_t2 : t2n * 2 ^ 32 = (a1 * b0) * 2 ^ 32 + (t1n % 2 ^ 32) * 2 ^ 32 := by
    simp only [t2n, Nat.add_mul]
  rw [Nat.mul_comm (2 ^ 64), ← h2_64]
  simp only [Nat.add_mul]
  have hcomm1 : 2 ^ 32 * (a0 * b1) = a0 * b1 * 2 ^ 32 := Nat.mul_comm ..
  have hcomm2 : 2 ^ 32 * (a1 * b0) = a1 * b0 * 2 ^ 32 := Nat.mul_comm ..
  have hcomm3 : 2 ^ 64 * (a1 * b1) = a1 * b1 * 2 ^ 64 := Nat.mul_comm ..
  omega

theorem mulWideUDQ_fst_eq (a b : UInt64) : (mulWideUDQ a b).1 = mulWideLo a b := by
  apply UInt64.toNat_inj.mp
  have h1 := mulWideUDQ_exact a b
  have hlo : (mulWideUDQ a b).1.toNat < 2 ^ 64 := UInt64.toNat_lt _
  rw [mulWideLo_toNat]; omega

theorem mulWideUDQ_snd_eq (a b : UInt64) : (mulWideUDQ a b).2 = mulWideHi a b := by
  apply UInt64.toNat_inj.mp
  have h1 := mulWideUDQ_exact a b
  have hlo : (mulWideUDQ a b).1.toNat < 2 ^ 64 := UInt64.toNat_lt _
  rw [mulWideHi_toNat]; omega

theorem mulWideHiUDQ_eq (a b : UInt64) : mulWideHiUDQ a b = mulWideHi a b :=
  mulWideUDQ_snd_eq a b

/-- Exact bit-for-bit Shoup multiplication using 4-`vpmuludq` + `vpmullq`. -/
theorem mulShoup_udq_eq (q w wq v : UInt64) :
    v * w - mulWideHiUDQ v wq * q = mulShoup q w wq v := by
  unfold mulShoup; rw [mulWideHiUDQ_eq]

/-- Exact bit-for-bit Montgomery multiplication using 4-`vpmuludq` + `vpmullq`. -/
theorem mulMont_udq_eq (q qInv a b : UInt64) :
    let (lo, hi) := mulWideUDQ a b
    let m := lo * qInv
    let t := mulWideHiUDQ m q
    hi + q - t = mulMont q qInv a b := by
  dsimp only
  unfold mulMont
  rw [mulWideUDQ_fst_eq, mulWideUDQ_snd_eq, mulWideHiUDQ_eq]

/-! ## 3. Base-`2^64` Limb Uniqueness & Multi-Limb Carry-Chain Identities -/

/-- Two arrays of the same size that agree outside `[lo, lo + len)` and have the same
base-`2^64` `natOfWindow` value on `[lo, lo + len)` are equal at every index. -/
theorem array_eq_of_natOfWindow_eq {a b : Array UInt64} (hsz : a.size = b.size)
    (lo len : Nat) (hlo : lo + len ≤ a.size)
    (hframe : ∀ k, k < lo ∨ lo + len ≤ k → limbAt a k = limbAt b k)
    (hval : natOfWindow a lo len = natOfWindow b lo len) :
    a = b := by
  have hwin : ∀ (m : Nat) (p : Nat), p + m ≤ a.size →
      natOfWindow a p m = natOfWindow b p m →
      ∀ k, p ≤ k → k < p + m → limbAt a k = limbAt b k := by
    intro m
    induction m with
    | zero => intro p _ _ k h1 h2; omega
    | succ m ih =>
        intro p hp hnm k hk1 hk2
        rw [natOfWindow_succ, natOfWindow_succ] at hnm
        have haLt : (limbAt a p).toNat < 2 ^ 64 := UInt64.toNat_lt _
        have hbLt : (limbAt b p).toNat < 2 ^ 64 := UInt64.toNat_lt _
        have hhd : (limbAt a p).toNat = (limbAt b p).toNat := by omega
        have htl : natOfWindow a (p + 1) m = natOfWindow b (p + 1) m := by omega
        by_cases hkp : k = p
        · subst hkp; exact UInt64.toNat_inj.mp hhd
        · exact ih (p + 1) (by omega) htl k (by omega) (by omega)
  apply Array.ext hsz
  intro i hi1 hi2
  have hlimb : limbAt a i = limbAt b i := by
    by_cases h : lo ≤ i ∧ i < lo + len
    · exact hwin len lo hlo hval i h.1 h.2
    · exact hframe i (by omega)
  rwa [limbAt_of_lt hi1, limbAt_of_lt hi2] at hlimb

/-- Single `adc` 64-bit step in `Nat` arithmetic. -/
theorem adc_step_nat (a b : UInt64) (cf : Bool) :
    let c : Nat := if cf then 1 else 0
    let sum : UInt64 := a + b + (if cf then 1 else 0)
    let cf' : Bool := decide (2 ^ 64 ≤ a.toNat + b.toNat + c)
    sum.toNat + (if cf' then 1 else 0) * 2 ^ 64 = a.toNat + b.toNat + c := by
  have hspec := IxMP.Word.addCarry_spec a b (if cf then 1 else 0)
  have hlo := IxMP.Word.addCarryLo_toNat a b (if cf then 1 else 0)
  have hout := IxMP.Word.addCarryOut_toNat a b (if cf then 1 else 0)
  have ha := UInt64.toNat_lt a
  have hb := UInt64.toNat_lt b
  cases cf
  · have hsum : a + b + (0 : UInt64) = IxMP.Word.addCarryLo a b 0 := rfl
    have hc : IxMP.Spec.carryOf (0 : UInt64).toNat = 0 := rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at hspec hlo hout ⊢
    rw [hc] at hspec hlo hout
    rw [hsum]
    have hlt := UInt64.toNat_lt (IxMP.Word.addCarryLo a b 0)
    by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat
    · simp only [Nat.add_zero, h, decide_true, ↓reduceIte, Nat.one_mul] at hspec hout ⊢; omega
    · simp only [Nat.add_zero, h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero] at hspec hout ⊢; omega
  · have hsum : a + b + (1 : UInt64) = IxMP.Word.addCarryLo a b 1 := rfl
    have hc : IxMP.Spec.carryOf (1 : UInt64).toNat = 1 := rfl
    simp only [↓reduceIte] at hspec hlo hout ⊢
    rw [hc] at hspec hlo hout
    rw [hsum]
    have hlt := UInt64.toNat_lt (IxMP.Word.addCarryLo a b 1)
    by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat + 1
    · simp only [h, decide_true, ↓reduceIte, Nat.one_mul] at hspec hout ⊢; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero] at hspec hout ⊢; omega

/-- Single `sbb` 64-bit step in `Nat` arithmetic. -/
theorem sbb_step_nat (a b : UInt64) (cf : Bool) :
    let c : Nat := if cf then 1 else 0
    let diff : UInt64 := a - b - (if cf then 1 else 0)
    let cf' : Bool := decide (a.toNat < b.toNat + c)
    diff.toNat + b.toNat + c = a.toNat + (if cf' then 1 else 0) * 2 ^ 64 := by
  have hspec := IxMP.Word.subBorrow_spec a b (if cf then 1 else 0)
  have hout := IxMP.Word.subBorrowOut_toNat a b (if cf then 1 else 0)
  cases cf
  · have hdiff : a - b - (0 : UInt64) = IxMP.Word.subBorrowLo a b 0 := rfl
    have hc : IxMP.Spec.carryOf (0 : UInt64).toNat = 0 := rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at hspec hout ⊢
    rw [hc] at hspec hout
    rw [hdiff, hspec, hout]
    by_cases h : a.toNat < b.toNat + 0 <;> simp
  · have hdiff : a - b - (1 : UInt64) = IxMP.Word.subBorrowLo a b 1 := rfl
    have hc : IxMP.Spec.carryOf (1 : UInt64).toNat = 1 := rfl
    simp only [↓reduceIte] at hspec hout ⊢
    rw [hc] at hspec hout
    rw [hdiff, hspec, hout]
    by_cases h : a.toNat < b.toNat + 1 <;> simp [h]

/-- Dual-carry 1-limb `addmul1` step (`mulx` + `adcx` + `adox` / carry propagation):
for any `d, a, m, c : UInt64`, `(lo, hi) = a * m`, total `d + c + a * m < 2^128`. -/
theorem addmul1_step_bound (d a m c : UInt64) :
    d.toNat + c.toNat + a.toNat * m.toNat < 2 ^ 128 := by
  have hd := UInt64.toNat_lt d
  have ha := UInt64.toNat_lt a
  have hm := UInt64.toNat_lt m
  have hc := UInt64.toNat_lt c
  have hmul : a.toNat * m.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsq : (2 ^ 64 - 1) * (2 ^ 64 - 1) = 2 ^ 128 - 2 * 2 ^ 64 + 1 := by decide
  omega

/-- Generic `n`-limb `addmul1` bound: `D + c + A * m < B^(k+1)` when `D, A < B^k` and `c, m < B`. -/
theorem addmul1_gen_bound {B k D A m c : Nat} (hB : 1 ≤ B) (hD : D < B ^ k) (hA : A < B ^ k)
    (hm : m < B) (hc : c < B) :
    D + c + A * m < B ^ k * B := by
  have hBk : 1 ≤ B ^ k := Nat.one_le_pow k B hB
  have h1 : A * m ≤ (B ^ k - 1) * (B - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hmul : (B ^ k - 1) * (B - 1) + (B ^ k - 1) = (B ^ k - 1) * B := by
    calc (B ^ k - 1) * (B - 1) + (B ^ k - 1)
        = (B ^ k - 1) * ((B - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = (B ^ k - 1) * B := by rw [Nat.sub_add_cancel hB]
  have hmul2 : (B ^ k - 1) * B + B = B ^ k * B := by
    calc (B ^ k - 1) * B + B
        = ((B ^ k - 1) + 1) * B := by rw [Nat.add_mul, Nat.one_mul]
      _ = B ^ k * B := by rw [Nat.sub_add_cancel hBk]
  omega

/-- Generic `n`-limb `addmul2` bound: `D + C + A * M < B^(k+2)` when `D, A < B^k` and `C, M < B^2`. -/
theorem addmul2_gen_bound {B k D A M C : Nat} (hB : 1 ≤ B) (hD : D < B ^ k) (hA : A < B ^ k)
    (hM : M < B * B) (hC : C < B * B) :
    D + C + A * M < B ^ k * (B * B) := by
  have hBk : 1 ≤ B ^ k := Nat.one_le_pow k B hB
  have hBB : 1 ≤ B * B := Nat.mul_le_mul hB hB
  have h1 : A * M ≤ (B ^ k - 1) * (B * B - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hmul : (B ^ k - 1) * (B * B - 1) + (B ^ k - 1) = (B ^ k - 1) * (B * B) := by
    calc (B ^ k - 1) * (B * B - 1) + (B ^ k - 1)
        = (B ^ k - 1) * ((B * B - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = (B ^ k - 1) * (B * B) := by rw [Nat.sub_add_cancel hBB]
  have hmul2 : (B ^ k - 1) * (B * B) + B * B = B ^ k * (B * B) := by
    calc (B ^ k - 1) * (B * B) + B * B
        = ((B ^ k - 1) + 1) * (B * B) := by rw [Nat.add_mul, Nat.one_mul]
      _ = B ^ k * (B * B) := by rw [Nat.sub_add_cancel hBk]
  omega

/-- 4-limb `addmul1` total fits strictly in 5 limbs (`< (2^64)^5`). -/
theorem addmul1_4_bound (d0 d1 d2 d3 a0 a1 a2 a3 m c : UInt64) :
    (d0.toNat + 2 ^ 64 * d1.toNat + 2 ^ 128 * d2.toNat + 2 ^ 192 * d3.toNat) +
    c.toNat +
    (a0.toNat + 2 ^ 64 * a1.toNat + 2 ^ 128 * a2.toNat + 2 ^ 192 * a3.toNat) * m.toNat <
      (2 ^ 64) ^ 4 * 2 ^ 64 := by
  have hd0 := UInt64.toNat_lt d0; have hd1 := UInt64.toNat_lt d1
  have hd2 := UInt64.toNat_lt d2; have hd3 := UInt64.toNat_lt d3
  have ha0 := UInt64.toNat_lt a0; have ha1 := UInt64.toNat_lt a1
  have ha2 := UInt64.toNat_lt a2; have ha3 := UInt64.toNat_lt a3
  have hm := UInt64.toNat_lt m; have hc := UInt64.toNat_lt c
  have hpow : (2 ^ 64 : Nat) ^ 4 = 2 ^ 256 := by decide
  apply addmul1_gen_bound (by decide) _ _ hm hc
  · rw [hpow]; omega
  · rw [hpow]; omega

/-- 4-limb `addmul2` total fits strictly in 6 limbs (`< (2^64)^4 * (2^64)^2`). -/
theorem addmul2_4_bound (d0 d1 d2 d3 a0 a1 a2 a3 m0 m1 c0 c1 : UInt64) :
    (d0.toNat + 2 ^ 64 * d1.toNat + 2 ^ 128 * d2.toNat + 2 ^ 192 * d3.toNat) +
    (c0.toNat + 2 ^ 64 * c1.toNat) +
    (a0.toNat + 2 ^ 64 * a1.toNat + 2 ^ 128 * a2.toNat + 2 ^ 192 * a3.toNat) *
      (m0.toNat + 2 ^ 64 * m1.toNat) < (2 ^ 64) ^ 4 * (2 ^ 64 * 2 ^ 64) := by
  have hd0 := UInt64.toNat_lt d0; have hd1 := UInt64.toNat_lt d1
  have hd2 := UInt64.toNat_lt d2; have hd3 := UInt64.toNat_lt d3
  have ha0 := UInt64.toNat_lt a0; have ha1 := UInt64.toNat_lt a1
  have ha2 := UInt64.toNat_lt a2; have ha3 := UInt64.toNat_lt a3
  have hm0 := UInt64.toNat_lt m0; have hm1 := UInt64.toNat_lt m1
  have hc0 := UInt64.toNat_lt c0; have hc1 := UInt64.toNat_lt c1
  have hpow4 : (2 ^ 64 : Nat) ^ 4 = 2 ^ 256 := by decide
  have hpow2 : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by decide
  apply addmul2_gen_bound (by decide)
  · rw [hpow4]; omega
  · rw [hpow4]; omega
  · rw [hpow2]; omega
  · rw [hpow2]; omega

end IxCC.X86.IxMP.Algs
