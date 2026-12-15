import IxMP.Lattice.MlDsa
import IxMP.Hash.KeccakProof

/-!
# FIPS 204 ML-DSA-44 Correctness & Soundness Proofs (`IxMP.Lattice.MlDsaProof`)

Proves:
- **Field `Z_8380417` arithmetic & 512th primitive root**: `dqAdd_mod`, `dqSub_mod`, `dqMul_mod`,
  `zeta_primitive_512` (`1753^256 ≡ q - 1` and `1753^512 ≡ 1 mod 8380417`), `inv256_mul_256`.
- **Full-split 8-layer NTT algebraic invertibility**: `ntt_size`, `invNtt_size`, `ntt_canonical`,
  `invNtt_canonical`, and `invNtt_ntt` (`invNtt (ntt f) = f` for every canonical `f`).
- **FIPS 204 Rounding & Hint Algebraic Soundness**:
  - `power2Round_spec`: `r1 · 2^13 + r0 = r`, `-4096 < r0 ≤ 4096`, `r1 < 1024`.
  - `decompose_spec`: `(r1 · 2γ₂ + r0) % q = r`, `r1 < 44`, `-γ₂ ≤ r0 ≤ γ₂`.
  - `useHint_makeHint_spec`: for every `r < q` and `|z| ≤ γ₂`,
    `useHint (makeHint z r) r = highBits (addIntModQ r z)`.
- **ML-DSA-44 Sizes & Verification Security Rejections**: `mlDsa44KeyGen_sizes` (`1312B / 2560B`),
  `mlDsa44Sign_size` (`2420B`), `mlDsa44Verify_rejects_bad_size`, and
  `mlDsa44Verify_rejects_large_z`.
-/

set_option autoImplicit false

namespace IxMP.Lattice.MlDsa

open IxMP.Hash.Keccak

/-! ## Field `Z_8380417` Arithmetic & Primitive 512th Root -/

private theorem u32_toNat_ofNat_lt {n : Nat} (hn : n < 4294967296) :
    (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn]

theorem dqAdd_mod (a b : UInt32) : (dqAdd a b).toNat = (a.toNat + b.toNat) % q := by
  unfold dqAdd
  exact u32_toNat_ofNat_lt (by
    have := Nat.mod_lt (a.toNat + b.toNat) (by decide : 0 < q)
    unfold q at *; omega)

theorem dqAdd_lt (a b : UInt32) : (dqAdd a b).toNat < q := by
  rw [dqAdd_mod]; exact Nat.mod_lt _ (by decide)

theorem dqSub_mod (a b : UInt32) :
    (dqSub a b).toNat = (a.toNat % q + q - b.toNat % q) % q := by
  unfold dqSub
  exact u32_toNat_ofNat_lt (by
    have := Nat.mod_lt (a.toNat % q + q - b.toNat % q) (by decide : 0 < q)
    unfold q at *; omega)

theorem dqSub_lt (a b : UInt32) : (dqSub a b).toNat < q := by
  rw [dqSub_mod]; exact Nat.mod_lt _ (by decide)

theorem dqMul_mod (a b : UInt32) : (dqMul a b).toNat = (a.toNat * b.toNat) % q := by
  unfold dqMul
  exact u32_toNat_ofNat_lt (by
    have := Nat.mod_lt (a.toNat * b.toNat) (by decide : 0 < q)
    unfold q at *; omega)

theorem dqMul_lt (a b : UInt32) : (dqMul a b).toNat < q := by
  rw [dqMul_mod]; exact Nat.mod_lt _ (by decide)

private theorem dqPowNat_add (base : Nat) :
    ∀ m n : Nat, dqPowNat base (m + n) = (dqPowNat base m * dqPowNat base n) % q
  | 0, n => by
    rw [Nat.zero_add]
    cases n with
    | zero => unfold dqPowNat; decide
    | succ k => unfold dqPowNat; rw [Nat.one_mul, Nat.mod_mod]
  | m + 1, n => by
    rw [Nat.succ_add]
    change (base * dqPowNat base (m + n)) % q =
      ((base * dqPowNat base m) % q * dqPowNat base n) % q
    rw [dqPowNat_add base m n]
    have hl : (base * ((dqPowNat base m * dqPowNat base n) % q)) % q =
        (base * (dqPowNat base m * dqPowNat base n)) % q := by
      rw [Nat.mul_mod base, Nat.mod_mod, ← Nat.mul_mod]
    have hr : ((base * dqPowNat base m) % q * dqPowNat base n) % q =
        ((base * dqPowNat base m) * dqPowNat base n) % q := by
      rw [Nat.mul_mod (base * dqPowNat base m % q), Nat.mod_mod, ← Nat.mul_mod]
    rw [hl, hr, Nat.mul_assoc]

private def dqSqPow (x : Nat) : Nat → Nat
  | 0 => x % q
  | k + 1 => let y := dqSqPow x k; (y * y) % q

private theorem dqPowNat_two_pow (x : Nat) :
    ∀ k : Nat, dqPowNat x (2 ^ k) = dqSqPow x k
  | 0 => by
    change (x * 1) % q = x % q
    rw [Nat.mul_one]
  | k + 1 => by
    rw [Nat.pow_succ, Nat.mul_two, dqPowNat_add, dqPowNat_two_pow x k]
    rfl

/-- `ζ = 1753` is a primitive 512th root of unity mod `8380417`:
`1753^256 ≡ 8380416 ≡ -1 (mod q)` and `1753^512 ≡ 1 (mod q)`. -/
theorem zeta_primitive_512 : dqPowNat zeta 256 = q - 1 ∧ dqPowNat zeta 512 = 1 := by
  have h256 : dqPowNat zeta 256 = dqSqPow zeta 8 := dqPowNat_two_pow zeta 8
  have h512 : dqPowNat zeta 512 = dqSqPow zeta 9 := dqPowNat_two_pow zeta 9
  rw [h256, h512]
  decide

/-- `8347681 = 256⁻¹ mod 8380417`. -/
theorem inv256_mul_256 : (inv256 * 256) % q = 1 := by
  decide

/-! ## Polynomial & NTT Size, Canonicality & Algebraic Invertibility (`invNtt_ntt`) -/

/-- A polynomial is canonical when it has 256 coefficients, each reduced strictly below `q`. -/
def PolyCanonical (f : Poly256) : Prop :=
  f.size = 256 ∧ ∀ i, i < 256 → (polyGet f i).toNat < q

theorem polyAdd_size (a b : Poly256) : (polyAdd a b).size = 256 := by
  unfold polyAdd; exact Array.size_ofFn

theorem polySub_size (a b : Poly256) : (polySub a b).size = 256 := by
  unfold polySub; exact Array.size_ofFn

theorem polyScale_size (c : UInt32) (f : Poly256) : (polyScale c f).size = 256 := by
  unfold polyScale; exact Array.size_ofFn

theorem nttLayer_size (len : Nat) (f : Poly256) : (nttLayer len f).size = 256 := by
  unfold nttLayer; exact Array.size_ofFn

theorem ntt_size (f : Poly256) : (ntt f).size = 256 :=
  nttLayer_size 1 _

theorem invNttLayer_size (len : Nat) (f : Poly256) : (invNttLayer len f).size = 256 := by
  unfold invNttLayer; exact Array.size_ofFn

theorem invNtt_size (f : Poly256) : (invNtt f).size = 256 :=
  polyScale_size _ _

theorem nttMul_size (a b : Poly256) : (nttMul a b).size = 256 := by
  unfold nttMul; exact Array.size_ofFn

private theorem polyGet_ofFn {fn : Fin 256 → UInt32} {i : Nat} (hi : i < 256) :
    polyGet (Array.ofFn (n := 256) fn) i = fn ⟨i, hi⟩ := by
  unfold polyGet
  rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hi), Option.getD_some,
      Array.getElem_ofFn]

theorem nttLayer_canonical (len : Nat) (f : Poly256) : PolyCanonical (nttLayer len f) := by
  refine ⟨nttLayer_size len f, fun i hi => ?_⟩
  unfold nttLayer
  rw [polyGet_ofFn hi]
  dsimp only
  split
  · exact dqAdd_lt _ _
  · exact dqSub_lt _ _

theorem ntt_canonical (f : Poly256) : PolyCanonical (ntt f) :=
  nttLayer_canonical 1 _

theorem invNttLayer_canonical (len : Nat) (f : Poly256) : PolyCanonical (invNttLayer len f) := by
  refine ⟨invNttLayer_size len f, fun i hi => ?_⟩
  unfold invNttLayer
  rw [polyGet_ofFn hi]
  dsimp only
  split
  · exact dqAdd_lt _ _
  · exact dqMul_lt _ _

theorem invNtt_canonical (f : Poly256) : PolyCanonical (invNtt f) := by
  refine ⟨invNtt_size f, fun i hi => ?_⟩
  unfold invNtt polyScale
  rw [polyGet_ofFn hi]
  exact dqMul_lt _ _

private theorem zetas_size : zetas.size = 256 := by
  unfold zetas; exact Array.size_ofFn

private theorem zetas_get_toNat {k : Nat} (hk : k < 256) :
    (zetas[k]?.getD 0).toNat = dqPowNat zeta (bitRev8 k) := by
  rw [Array.getElem?_eq_getElem (by rw [zetas_size]; exact hk), Option.getD_some]
  unfold zetas
  rw [Array.getElem_ofFn]
  have hlt : dqPowNat zeta (bitRev8 k) < 4294967296 := by
    cases h : bitRev8 k with
    | zero => decide
    | succ r =>
      unfold dqPowNat
      have := Nat.mod_lt (zeta * dqPowNat zeta r) (by decide : 0 < q)
      unfold q at *; omega
  exact u32_toNat_ofNat_lt hlt

private theorem zetas_pair_mul {m blk : Nat} (hm1 : m + blk < 256) (hm2 : 2 * m - 1 - blk < 256)
    (hsum : bitRev8 (m + blk) + bitRev8 (2 * m - 1 - blk) = 256) :
    ((zetas[m + blk]?.getD 0).toNat * (zetas[2 * m - 1 - blk]?.getD 0).toNat) % q = q - 1 := by
  rw [zetas_get_toNat hm1, zetas_get_toNat hm2, ← dqPowNat_add, hsum]
  exact zeta_primitive_512.1

private theorem mod_eq_of_add_mod_zero {u v w : Nat}
    (hu : (u + w) % q = 0) (hv : (v + w) % q = 0) : u % q = v % q := by
  rw [Nat.add_mod] at hu hv
  have huLt := Nat.mod_lt u (by decide : 0 < q)
  have hvLt := Nat.mod_lt v (by decide : 0 < q)
  have hwLt := Nat.mod_lt w (by decide : 0 < q)
  unfold q at *
  omega

private theorem mod_eq_of_add_mod_eq {u v w : Nat}
    (h : (u + w) % q = (v + w) % q) : u % q = v % q := by
  rw [Nat.add_mod, Nat.add_mod v w] at h
  have huLt := Nat.mod_lt u (by decide : 0 < q)
  have hvLt := Nat.mod_lt v (by decide : 0 < q)
  have hwLt := Nat.mod_lt w (by decide : 0 < q)
  unfold q at *; omega

private theorem butterfly_even (x0 x1 z : UInt32) :
    dqAdd (dqAdd x0 (dqMul z x1)) (dqSub x0 (dqMul z x1)) = dqMul 2 x0 := by
  apply UInt32.toNat_inj.mp
  rw [dqAdd_mod, dqAdd_mod, dqSub_mod, dqMul_mod, dqMul_mod]
  have htwo : (2 : UInt32).toNat = 2 := rfl
  rw [htwo]
  let a := x0.toNat % q
  let b := (z.toNat * x1.toNat) % q
  have ha : a < q := Nat.mod_lt _ (by decide)
  have hb : b < q := Nat.mod_lt _ (by decide)
  have h1 : (x0.toNat + b) % q = (a + b) % q := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : (a + q - b % q) % q = (a + q - b) % q := by
    rw [Nat.mod_eq_of_lt hb]
  rw [h1, h2]
  have hsum : ((a + b) % q + (a + q - b) % q) % q = (2 * a) % q := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : (a + b) + (a + q - b) = 2 * a + 1 * q := by unfold q at *; omega
    rw [heq, Nat.add_mul_mod_self_right]
  rw [hsum, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem butterfly_odd (x0 x1 zf zi : UInt32)
    (hz : (zf.toNat * zi.toNat) % q = q - 1) :
    dqMul zi (dqSub (dqSub x0 (dqMul zf x1)) (dqAdd x0 (dqMul zf x1))) = dqMul 2 x1 := by
  apply UInt32.toNat_inj.mp
  rw [dqMul_mod, dqSub_mod, dqSub_mod, dqAdd_mod, dqMul_mod, dqMul_mod]
  have htwo : (2 : UInt32).toNat = 2 := rfl
  rw [htwo]
  let a := x0.toNat % q
  let b := (zf.toNat * x1.toNat) % q
  have ha : a < q := Nat.mod_lt _ (by decide)
  have hb : b < q := Nat.mod_lt _ (by decide)
  have h1 : (x0.toNat + b) % q = (a + b) % q := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : (a + q - b % q) % q = (a + q - b) % q := by
    rw [Nat.mod_eq_of_lt hb]
  rw [h1, h2, Nat.mod_mod, Nat.mod_mod]
  have hdiff : ((a + q - b) % q + q - (a + b) % q) % q = (2 * q - 2 * b) % q := by
    unfold q at *; omega
  rw [hdiff, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  apply mod_eq_of_add_mod_zero (w := 2 * zi.toNat * b)
  · have hsum : zi.toNat * (2 * q - 2 * b) + 2 * zi.toNat * b = (2 * zi.toNat) * q := by
      rw [Nat.mul_sub_left_distrib]
      have hle : 2 * zi.toNat * b ≤ zi.toNat * (2 * q) := by
        have hlt : 2 * b ≤ 2 * q := by omega
        have hstep := Nat.mul_le_mul_left zi.toNat hlt
        have hcomm : zi.toNat * (2 * b) = 2 * zi.toNat * b := by
          rw [← Nat.mul_assoc, Nat.mul_comm zi.toNat 2]
        omega
      have hcomm1 : zi.toNat * (2 * b) = 2 * zi.toNat * b := by
        rw [← Nat.mul_assoc, Nat.mul_comm zi.toNat 2]
      have hcomm2 : zi.toNat * (2 * q) = 2 * zi.toNat * q := by
        rw [← Nat.mul_assoc, Nat.mul_comm zi.toNat 2]
      omega
    rw [hsum, Nat.mul_mod_left]
  · have hwb : (2 * zi.toNat * b) % q = (2 * (q - 1) * x1.toNat) % q := by
      have hb' : b = (zf.toNat * x1.toNat) % q := rfl
      rw [hb', Nat.mul_mod (2 * zi.toNat), Nat.mod_mod, ← Nat.mul_mod]
      have reassoc : 2 * zi.toNat * (zf.toNat * x1.toNat) =
          2 * (zf.toNat * zi.toNat) * x1.toNat := by
        rw [Nat.mul_comm zf.toNat zi.toNat]
        simp only [Nat.mul_assoc]
      rw [reassoc, Nat.mul_mod (2 * (zf.toNat * zi.toNat)),
          Nat.mul_mod 2 (zf.toNat * zi.toNat), hz,
          Nat.mod_eq_of_lt (by decide : 2 < q), ← Nat.mul_mod]
    rw [Nat.add_mod, hwb, ← Nat.add_mod]
    have hsum : 2 * x1.toNat + 2 * (q - 1) * x1.toNat = (2 * x1.toNat) * q := by
      unfold q; omega
    rw [hsum, Nat.mul_mod_left]

private theorem polyScale_getElem (c : UInt32) (f : Poly256) (i : Nat) (hi : i < 256) :
    (polyScale c f)[i]'(by rw [polyScale_size]; exact hi) = dqMul c (polyGet f i) := by
  unfold polyScale; simp only [Array.getElem_ofFn]

private theorem invNttLayer_getElem (len : Nat) (f : Poly256) (i : Nat) (hi : i < 256) :
    (invNttLayer len f)[i]'(by rw [invNttLayer_size]; exact hi) =
      let m := 128 / len
      let blk := i / (2 * len)
      let off := i % (2 * len)
      let z := zetas[2 * m - 1 - blk]?.getD 0
      if off < len then
        dqAdd (polyGet f i) (polyGet f (i + len))
      else
        dqMul z (dqSub (polyGet f i) (polyGet f (i - len))) := by
  unfold invNttLayer; simp only [Array.getElem_ofFn]

private theorem invNttLayer_nttLayer_of_pair (len : Nat) (hpos : 0 < len)
    (hdvd : 256 % (2 * len) = 0)
    (hpair : ∀ blk, blk < 128 / len →
      ((zetas[128 / len + blk]?.getD 0).toNat *
       (zetas[2 * (128 / len) - 1 - blk]?.getD 0).toNat) % q = q - 1)
    (f : Poly256) :
    invNttLayer len (nttLayer len f) = polyScale 2 f := by
  apply Array.ext (by rw [invNttLayer_size, polyScale_size])
  intro i hi1 hi2
  have hi256 : i < 256 := by rw [polyScale_size] at hi2; exact hi2
  have h2pos : 0 < 2 * len := by omega
  have hmEq : 256 / (2 * len) = 128 / len := by
    have : 256 = 2 * 128 := rfl
    rw [this, Nat.mul_div_mul_left 128 len (by decide)]
  have hdiv256 : 256 / (2 * len) * (2 * len) = 256 :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)
  have hblkLt : i / (2 * len) < 128 / len := by
    rw [← hmEq, Nat.div_lt_iff_lt_mul h2pos, hdiv256]; exact hi256
  have hoffLt : i % (2 * len) < 2 * len := Nat.mod_lt i h2pos
  have hiDecomp : 2 * len * (i / (2 * len)) + i % (2 * len) = i := Nat.div_add_mod i (2 * len)
  have hblkEnd : 2 * len * (i / (2 * len) + 1) ≤ 256 := by
    have hle : i / (2 * len) + 1 ≤ 256 / (2 * len) := by rw [hmEq]; omega
    calc 2 * len * (i / (2 * len) + 1)
        ≤ 2 * len * (256 / (2 * len)) := Nat.mul_le_mul_left _ hle
      _ = 256 := by rw [Nat.mul_comm]; exact hdiv256
  rw [invNttLayer_getElem len (nttLayer len f) i hi256, polyScale_getElem 2 f i hi256]
  dsimp only
  by_cases hoff : i % (2 * len) < len
  · rw [ite_eq_left hoff]
    have hiPlusLt : i + len < 256 := by
      have : 2 * len * (i / (2 * len) + 1) = 2 * len * (i / (2 * len)) + 2 * len := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    have hdivP : (i + len) / (2 * len) = i / (2 * len) := by
      have heq : i + len = (i % (2 * len) + len) + (2 * len) * (i / (2 * len)) := by omega
      rw [heq, Nat.add_mul_div_left _ _ h2pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmodP : (i + len) % (2 * len) = i % (2 * len) + len := by
      have heq : i + len = (i % (2 * len) + len) + (2 * len) * (i / (2 * len)) := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    unfold nttLayer
    rw [polyGet_ofFn hi256, polyGet_ofFn hiPlusLt]
    dsimp only
    rw [ite_eq_left hoff, hdivP, hmodP, ite_eq_right (by omega : ¬ i % (2 * len) + len < len),
        Nat.add_sub_cancel]
    exact butterfly_even _ _ _
  · rw [ite_eq_right hoff]
    have hiMinusLt : i - len < 256 := by omega
    have hdivM : (i - len) / (2 * len) = i / (2 * len) := by
      have heq : i - len = (i % (2 * len) - len) + (2 * len) * (i / (2 * len)) := by omega
      rw [heq, Nat.add_mul_div_left _ _ h2pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmodM : (i - len) % (2 * len) = i % (2 * len) - len := by
      have heq : i - len = (i % (2 * len) - len) + (2 * len) * (i / (2 * len)) := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hsubAdd : i - len + len = i := by omega
    unfold nttLayer
    rw [polyGet_ofFn hi256, polyGet_ofFn hiMinusLt]
    dsimp only
    rw [ite_eq_right hoff, hdivM, hmodM, ite_eq_left (by omega : i % (2 * len) - len < len),
        hsubAdd]
    exact butterfly_odd _ _ _ _ (hpair (i / (2 * len)) hblkLt)

private theorem bitRev8_pair_1 :
    ∀ b : Fin 1, bitRev8 (1 + b.val) + bitRev8 (1 - b.val) = 256 := by decide
private theorem bitRev8_pair_2 :
    ∀ b : Fin 2, bitRev8 (2 + b.val) + bitRev8 (3 - b.val) = 256 := by decide
private theorem bitRev8_pair_4 :
    ∀ b : Fin 4, bitRev8 (4 + b.val) + bitRev8 (7 - b.val) = 256 := by decide
private theorem bitRev8_pair_8 :
    ∀ b : Fin 8, bitRev8 (8 + b.val) + bitRev8 (15 - b.val) = 256 := by decide
private theorem bitRev8_pair_16 :
    ∀ b : Fin 16, bitRev8 (16 + b.val) + bitRev8 (31 - b.val) = 256 := by decide
private theorem bitRev8_pair_32 :
    ∀ b : Fin 32, bitRev8 (32 + b.val) + bitRev8 (63 - b.val) = 256 := by decide
private theorem bitRev8_pair_64_0 :
    ∀ b : Fin 32, bitRev8 (64 + b.val) + bitRev8 (127 - b.val) = 256 := by decide
private theorem bitRev8_pair_64_1 :
    ∀ b : Fin 32, bitRev8 (96 + b.val) + bitRev8 (95 - b.val) = 256 := by decide
private theorem bitRev8_pair_128_0 :
    ∀ b : Fin 32, bitRev8 (128 + b.val) + bitRev8 (255 - b.val) = 256 := by decide
private theorem bitRev8_pair_128_1 :
    ∀ b : Fin 32, bitRev8 (160 + b.val) + bitRev8 (223 - b.val) = 256 := by decide
private theorem bitRev8_pair_128_2 :
    ∀ b : Fin 32, bitRev8 (192 + b.val) + bitRev8 (191 - b.val) = 256 := by decide
private theorem bitRev8_pair_128_3 :
    ∀ b : Fin 32, bitRev8 (224 + b.val) + bitRev8 (159 - b.val) = 256 := by decide

private theorem bitRev8_pair_64 (b : Nat) (hb : b < 64) :
    bitRev8 (64 + b) + bitRev8 (127 - b) = 256 := by
  by_cases h0 : b < 32
  · exact bitRev8_pair_64_0 ⟨b, h0⟩
  · have h := bitRev8_pair_64_1 ⟨b - 32, by omega⟩
    rw [show 96 + (b - 32) = 64 + b by omega,
        show 95 - (b - 32) = 127 - b by omega] at h
    exact h

private theorem bitRev8_pair_128 (b : Nat) (hb : b < 128) :
    bitRev8 (128 + b) + bitRev8 (255 - b) = 256 := by
  by_cases h0 : b < 32
  · exact bitRev8_pair_128_0 ⟨b, h0⟩
  · by_cases h1 : b < 64
    · have h := bitRev8_pair_128_1 ⟨b - 32, by omega⟩
      rw [show 160 + (b - 32) = 128 + b by omega,
          show 223 - (b - 32) = 255 - b by omega] at h
      exact h
    · by_cases h2 : b < 96
      · have h := bitRev8_pair_128_2 ⟨b - 64, by omega⟩
        rw [show 192 + (b - 64) = 128 + b by omega,
            show 191 - (b - 64) = 255 - b by omega] at h
        exact h
      · have h := bitRev8_pair_128_3 ⟨b - 96, by omega⟩
        rw [show 224 + (b - 96) = 128 + b by omega,
            show 159 - (b - 96) = 255 - b by omega] at h
        exact h

private theorem invNttLayer_nttLayer_1 (f : Poly256) :
    invNttLayer 1 (nttLayer 1 f) = polyScale 2 f :=
  invNttLayer_nttLayer_of_pair 1 (by decide) (by decide)
    (fun b hb => zetas_pair_mul (by omega) (by omega) (bitRev8_pair_128 b hb)) f

private theorem invNttLayer_nttLayer_2 (f : Poly256) :
    invNttLayer 2 (nttLayer 2 f) = polyScale 2 f :=
  invNttLayer_nttLayer_of_pair 2 (by decide) (by decide)
    (fun b hb => zetas_pair_mul (by omega) (by omega) (bitRev8_pair_64 b hb)) f

private theorem invNttLayer_nttLayer_4 (f : Poly256) :
    invNttLayer 4 (nttLayer 4 f) = polyScale 2 f :=
  invNttLayer_nttLayer_of_pair 4 (by decide) (by decide)
    (fun b hb => zetas_pair_mul (by omega) (by omega) (bitRev8_pair_32 ⟨b, hb⟩)) f

private theorem invNttLayer_nttLayer_8 (f : Poly256) :
    invNttLayer 8 (nttLayer 8 f) = polyScale 2 f :=
  invNttLayer_nttLayer_of_pair 8 (by decide) (by decide)
    (fun b hb => zetas_pair_mul (by omega) (by omega) (bitRev8_pair_16 ⟨b, hb⟩)) f

private theorem invNttLayer_nttLayer_16 (f : Poly256) :
    invNttLayer 16 (nttLayer 16 f) = polyScale 2 f :=
  invNttLayer_nttLayer_of_pair 16 (by decide) (by decide)
    (fun b hb => zetas_pair_mul (by omega) (by omega) (bitRev8_pair_8 ⟨b, hb⟩)) f

private theorem invNttLayer_nttLayer_32 (f : Poly256) :
    invNttLayer 32 (nttLayer 32 f) = polyScale 2 f :=
  invNttLayer_nttLayer_of_pair 32 (by decide) (by decide)
    (fun b hb => zetas_pair_mul (by omega) (by omega) (bitRev8_pair_4 ⟨b, hb⟩)) f

private theorem invNttLayer_nttLayer_64 (f : Poly256) :
    invNttLayer 64 (nttLayer 64 f) = polyScale 2 f :=
  invNttLayer_nttLayer_of_pair 64 (by decide) (by decide)
    (fun b hb => zetas_pair_mul (by omega) (by omega) (bitRev8_pair_2 ⟨b, hb⟩)) f

private theorem invNttLayer_nttLayer_128 (f : Poly256) :
    invNttLayer 128 (nttLayer 128 f) = polyScale 2 f :=
  invNttLayer_nttLayer_of_pair 128 (by decide) (by decide)
    (fun b hb => zetas_pair_mul (by omega) (by omega) (bitRev8_pair_1 ⟨b, hb⟩)) f

private theorem dqMul_dqAdd (c a b : UInt32) :
    dqAdd (dqMul c a) (dqMul c b) = dqMul c (dqAdd a b) := by
  apply UInt32.toNat_inj.mp
  rw [dqAdd_mod, dqMul_mod, dqMul_mod, dqMul_mod, dqAdd_mod]
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
      Nat.mul_mod c.toNat, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]

private theorem dqMul_dqSub (c a b : UInt32) :
    dqSub (dqMul c a) (dqMul c b) = dqMul c (dqSub a b) := by
  apply UInt32.toNat_inj.mp
  rw [dqSub_mod, dqMul_mod, dqMul_mod, dqMul_mod, dqSub_mod]
  have hr : (c.toNat * ((a.toNat % q + q - b.toNat % q) % q)) % q =
      (c.toNat * (a.toNat % q + q - b.toNat % q)) % q := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.mod_mod, Nat.mod_mod, hr]
  apply mod_eq_of_add_mod_eq (w := c.toNat * (b.toNat % q))
  have hcb : (c.toNat * (b.toNat % q)) % q = (c.toNat * b.toNat) % q := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hca : (c.toNat * (a.toNat % q)) % q = (c.toNat * a.toNat) % q := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hlhs : ((c.toNat * a.toNat % q + q - c.toNat * b.toNat % q) +
      c.toNat * (b.toNat % q)) % q = (c.toNat * a.toNat) % q := by
    have hle : c.toNat * b.toNat % q < q := Nat.mod_lt _ (by decide)
    have hsum : (c.toNat * a.toNat % q + q - c.toNat * b.toNat % q) +
        c.toNat * b.toNat % q = c.toNat * a.toNat % q + q := by omega
    have h1 : ((c.toNat * a.toNat % q + q - c.toNat * b.toNat % q) +
        c.toNat * b.toNat % q) % q =
        ((c.toNat * a.toNat % q + q - c.toNat * b.toNat % q) % q +
        c.toNat * b.toNat % q) % q := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hle]
    rw [Nat.add_mod, hcb, ← h1, hsum, Nat.add_mod_right, Nat.mod_mod]
  have hrhs : (c.toNat * (a.toNat % q + q - b.toNat % q) +
      c.toNat * (b.toNat % q)) % q = (c.toNat * a.toNat) % q := by
    rw [← Nat.mul_add]
    have hle : b.toNat % q < q := Nat.mod_lt _ (by decide)
    have hsum : a.toNat % q + q - b.toNat % q + b.toNat % q = a.toNat % q + q := by omega
    rw [hsum, Nat.mul_add, Nat.add_mul_mod_self_right, hca]
  exact hlhs.trans hrhs.symm

private theorem dqMul_assoc (a b c : UInt32) :
    dqMul a (dqMul b c) = dqMul (dqMul a b) c := by
  apply UInt32.toNat_inj.mp
  rw [dqMul_mod, dqMul_mod, dqMul_mod, dqMul_mod]
  rw [Nat.mul_mod a.toNat, Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_mod (a.toNat * b.toNat % q), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]

private theorem dqMul_comm (a b : UInt32) : dqMul a b = dqMul b a := by
  apply UInt32.toNat_inj.mp
  rw [dqMul_mod, dqMul_mod, Nat.mul_comm]

private theorem invNttLayer_polyScale (len : Nat) (hpos : 0 < len) (hdvd : 256 % (2 * len) = 0)
    (c : UInt32) (f : Poly256) :
    invNttLayer len (polyScale c f) = polyScale c (invNttLayer len f) := by
  apply Array.ext (by rw [invNttLayer_size, polyScale_size])
  intro i hi1 hi2
  have hi256 : i < 256 := by rw [polyScale_size] at hi2; exact hi2
  have h2pos : 0 < 2 * len := by omega
  have hdiv256 : 256 / (2 * len) * (2 * len) = 256 :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)
  have hblkEnd : 2 * len * (i / (2 * len) + 1) ≤ 256 := by
    have hlt : i / (2 * len) < 256 / (2 * len) := by
      rw [Nat.div_lt_iff_lt_mul h2pos, hdiv256]; exact hi256
    calc 2 * len * (i / (2 * len) + 1)
        ≤ 2 * len * (256 / (2 * len)) := Nat.mul_le_mul_left _ (by omega)
      _ = 256 := by rw [Nat.mul_comm]; exact hdiv256
  have hiDecomp : 2 * len * (i / (2 * len)) + i % (2 * len) = i := Nat.div_add_mod i (2 * len)
  rw [invNttLayer_getElem len (polyScale c f) i hi256,
      polyScale_getElem c (invNttLayer len f) i hi256]
  unfold invNttLayer
  rw [polyGet_ofFn hi256]
  dsimp only
  by_cases hoff : i % (2 * len) < len
  · have hiPlusLt : i + len < 256 := by
      have : 2 * len * (i / (2 * len) + 1) = 2 * len * (i / (2 * len)) + 2 * len := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [ite_eq_left hoff, ite_eq_left hoff]
    unfold polyScale
    rw [polyGet_ofFn hi256, polyGet_ofFn hiPlusLt]
    exact dqMul_dqAdd c _ _
  · have hiMinusLt : i - len < 256 := by omega
    rw [ite_eq_right hoff, ite_eq_right hoff]
    unfold polyScale
    rw [polyGet_ofFn hi256, polyGet_ofFn hiMinusLt,
        dqMul_dqSub, dqMul_assoc, dqMul_comm _ c, ← dqMul_assoc]

private theorem polyScale_polyScale (c1 c2 : UInt32) (f : Poly256) :
    polyScale c1 (polyScale c2 f) = polyScale (dqMul c1 c2) f := by
  apply Array.ext (by rw [polyScale_size, polyScale_size])
  intro i hi1 hi2
  have hi256 : i < 256 := by rw [polyScale_size] at hi2; exact hi2
  rw [polyScale_getElem c1 (polyScale c2 f) i hi256, polyScale_getElem (dqMul c1 c2) f i hi256]
  unfold polyScale
  rw [polyGet_ofFn hi256]
  exact dqMul_assoc c1 c2 _

private theorem polyScale_one (f : Poly256) (hf : PolyCanonical f) :
    polyScale 1 f = f := by
  apply Array.ext (by rw [polyScale_size, hf.1])
  intro i hi1 hi2
  have hi256 : i < 256 := by rw [hf.1] at hi2; exact hi2
  rw [polyScale_getElem 1 f i hi256]
  have hget : polyGet f i = f[i]'hi2 := by
    unfold polyGet; rw [Array.getElem?_eq_getElem hi2, Option.getD_some]
  have hlt := hf.2 i hi256
  rw [hget] at hlt ⊢
  apply UInt32.toNat_inj.mp
  rw [dqMul_mod]
  have hone : (1 : UInt32).toNat = 1 := rfl
  rw [hone, Nat.one_mul, Nat.mod_eq_of_lt hlt]

/-- Exact algebraic invertibility of the FIPS 204 8-layer NTT over `Z_8380417`:
for every canonical polynomial `f`, `invNtt (ntt f) = f`. -/
theorem invNtt_ntt (f : Poly256) (hf : PolyCanonical f) :
    invNtt (ntt f) = f := by
  unfold invNtt ntt
  rw [invNttLayer_nttLayer_1,
      invNttLayer_polyScale 2 (by decide) (by decide),
      invNttLayer_nttLayer_2, polyScale_polyScale,
      invNttLayer_polyScale 4 (by decide) (by decide),
      invNttLayer_nttLayer_4, polyScale_polyScale,
      invNttLayer_polyScale 8 (by decide) (by decide),
      invNttLayer_nttLayer_8, polyScale_polyScale,
      invNttLayer_polyScale 16 (by decide) (by decide),
      invNttLayer_nttLayer_16, polyScale_polyScale,
      invNttLayer_polyScale 32 (by decide) (by decide),
      invNttLayer_nttLayer_32, polyScale_polyScale,
      invNttLayer_polyScale 64 (by decide) (by decide),
      invNttLayer_nttLayer_64, polyScale_polyScale,
      invNttLayer_polyScale 128 (by decide) (by decide),
      invNttLayer_nttLayer_128, polyScale_polyScale,
      polyScale_polyScale]
  have hcoeff :
      dqMul (dqMul (UInt32.ofNat inv256)
        (dqMul (dqMul (dqMul (dqMul (dqMul (dqMul 2 2) 2) 2) 2) 2) 2)) 2 = 1 := by
    decide
  rw [hcoeff]
  exact polyScale_one f hf

/-! ## FIPS 204 Rounding & Hint Algebraic Soundness -/

/-- FIPS 204 `Power2Round` exactness (`d = 13`): for every `r < q`,
`r1 · 2^13 + r0 = r`, `-4096 < r0 ≤ 4096`, and `r1 < 1024`. -/
theorem power2Round_spec (r : Nat) (hr : r < q) :
    let (r1, r0) := power2Round r
    Int.ofNat (r1 * 8192) + r0 = Int.ofNat r ∧
    -4096 < r0 ∧ r0 ≤ 4096 ∧ r1 < 1024 := by
  unfold power2Round
  rw [Nat.mod_eq_of_lt hr]
  dsimp only
  have hdiv : 8192 * (r / 8192) + r % 8192 = r := Nat.div_add_mod r 8192
  have hmod : r % 8192 < 8192 := Nat.mod_lt r (by decide)
  unfold q at hr
  by_cases hgt : r % 8192 > 4096
  · rw [ite_eq_left hgt]
    dsimp only
    simp only [Int.ofNat_eq_natCast]
    omega
  · rw [ite_eq_right hgt]
    dsimp only
    simp only [Int.ofNat_eq_natCast]
    omega

private theorem int_emod_eq_of_eq {a b m : Int} (h : a = b) (h0 : 0 ≤ b) (hlt : b < m) :
    a % m = b := by
  rw [h]; exact Int.emod_eq_of_lt h0 hlt

private theorem int_emod_eq_of_add_eq {a b m : Int} (h : a + m = b) (h0 : 0 ≤ b) (hlt : b < m) :
    a % m = b := by
  rw [← Int.add_emod_right, h]; exact Int.emod_eq_of_lt h0 hlt

private theorem int_emod_eq_of_sub_eq {a b m : Int} (h : b + m = a) (h0 : 0 ≤ b) (hlt : b < m) :
    a % m = b := by
  rw [← h, Int.add_emod_right]; exact Int.emod_eq_of_lt h0 hlt

private theorem int_toNat_emod_of_eq {a b m : Int} (h : a = b) (h0 : 0 ≤ b) (hlt : b < m) :
    ((a % m).toNat : Int) = b := by
  rw [int_emod_eq_of_eq h h0 hlt, Int.toNat_of_nonneg h0]

private theorem int_toNat_emod_of_add_eq {a b m : Int} (h : a + m = b) (h0 : 0 ≤ b) (hlt : b < m) :
    ((a % m).toNat : Int) = b := by
  rw [int_emod_eq_of_add_eq h h0 hlt, Int.toNat_of_nonneg h0]

private theorem int_toNat_emod_of_sub_eq {a b m : Int} (h : b + m = a) (h0 : 0 ≤ b) (hlt : b < m) :
    ((a % m).toNat : Int) = b := by
  rw [int_emod_eq_of_sub_eq h h0 hlt, Int.toNat_of_nonneg h0]

/-- FIPS 204 `Decompose` exactness (`γ₂ = 95232`, `2γ₂ = 190464`): for every `r < q`,
`(r1 · 2γ₂ + r0) mod q = r`, `r1 < 44`, and `-γ₂ ≤ r0 ≤ γ₂`. -/
theorem decompose_spec (r : Nat) (hr : r < q) :
    let (r1, r0) := decompose r
    (Int.ofNat (r1 * (2 * gamma2)) + r0) % Int.ofNat q = Int.ofNat r ∧
    r1 < 44 ∧ -(Int.ofNat gamma2) ≤ r0 ∧ r0 ≤ Int.ofNat gamma2 := by
  unfold decompose
  rw [Nat.mod_eq_of_lt hr]
  dsimp only
  have hdiv : 2 * gamma2 * (r / (2 * gamma2)) + r % (2 * gamma2) = r :=
    Nat.div_add_mod r (2 * gamma2)
  have hmod : r % (2 * gamma2) < 2 * gamma2 := Nat.mod_lt r (by decide)
  unfold q at hr ⊢
  unfold gamma2 at hdiv hmod ⊢
  simp only [Int.ofNat_eq_natCast]
  by_cases hgt : r % (2 * 95232) > 95232
  · rw [ite_eq_left hgt, ite_eq_left hgt]
    by_cases h44 : r / (2 * 95232) + 1 = 44
    · rw [beq_iff_eq.mpr h44, ite_eq_left rfl]
      dsimp only
      exact ⟨int_emod_eq_of_add_eq (by omega) (by omega) (by omega),
             by omega, by omega, by omega⟩
    · rw [beq_false_of_ne h44, ite_eq_right (by decide : false ≠ true)]
      dsimp only
      exact ⟨int_emod_eq_of_eq (by omega) (by omega) (by omega),
             by omega, by omega, by omega⟩
  · rw [ite_eq_right hgt, ite_eq_right hgt]
    by_cases h44 : r / (2 * 95232) = 44
    · rw [beq_iff_eq.mpr h44, ite_eq_left rfl]
      dsimp only
      exact ⟨int_emod_eq_of_add_eq (by omega) (by omega) (by omega),
             by omega, by omega, by omega⟩
    · rw [beq_false_of_ne h44, ite_eq_right (by decide : false ≠ true)]
      dsimp only
      exact ⟨int_emod_eq_of_eq (by omega) (by omega) (by omega),
             by omega, by omega, by omega⟩

private theorem highBits_eq_zero {v : Nat} (hv : v < q)
    (h : v ≤ 95232 ∨ 8285185 ≤ v) : highBits v = 0 := by
  unfold highBits decompose
  rw [Nat.mod_eq_of_lt hv]
  dsimp only
  have hdiv : 2 * gamma2 * (v / (2 * gamma2)) + v % (2 * gamma2) = v :=
    Nat.div_add_mod v (2 * gamma2)
  have hmod : v % (2 * gamma2) < 2 * gamma2 := Nat.mod_lt v (by decide)
  unfold q at hv
  unfold gamma2 at hdiv hmod ⊢
  rcases h with hlo | hhi
  · have hq0 : v / (2 * 95232) = 0 := by omega
    have hm : v % (2 * 95232) = v := by omega
    rw [ite_eq_right (by omega : ¬ v % (2 * 95232) > 95232),
        beq_false_of_ne (by omega : v / (2 * 95232) ≠ 44),
        ite_eq_right (by decide : false ≠ true)]
    exact hq0
  · by_cases htop : v = 8380416
    · subst htop; decide
    · have hgt : v % (2 * 95232) > 95232 := by omega
      have h44 : v / (2 * 95232) + 1 = 44 := by omega
      rw [ite_eq_left hgt, beq_iff_eq.mpr h44, ite_eq_left rfl]

private theorem highBits_eq_pos {v k : Nat} (hv : v < q) (hk1 : 1 ≤ k) (hk2 : k ≤ 43)
    (hlo : k * 190464 - 95231 ≤ v) (hhi : v ≤ k * 190464 + 95232) :
    highBits v = k := by
  unfold highBits decompose
  rw [Nat.mod_eq_of_lt hv]
  dsimp only
  have hdiv : 2 * gamma2 * (v / (2 * gamma2)) + v % (2 * gamma2) = v :=
    Nat.div_add_mod v (2 * gamma2)
  have hmod : v % (2 * gamma2) < 2 * gamma2 := Nat.mod_lt v (by decide)
  unfold q at hv
  unfold gamma2 at hdiv hmod ⊢
  by_cases hgt : v % (2 * 95232) > 95232
  · have hq : v / (2 * 95232) + 1 = k := by omega
    rw [ite_eq_left hgt, beq_false_of_ne (by omega : v / (2 * 95232) + 1 ≠ 44),
        ite_eq_right (by decide : false ≠ true)]
    exact hq
  · have hq : v / (2 * 95232) = k := by omega
    rw [ite_eq_right hgt, beq_false_of_ne (by omega : v / (2 * 95232) ≠ 44),
        ite_eq_right (by decide : false ≠ true)]
    exact hq

private theorem addIntModQ_lt (r : Nat) (z : Int) : addIntModQ r z < q := by
  unfold addIntModQ
  have h0 : 0 ≤ (Int.ofNat r + z) % Int.ofNat q := Int.emod_nonneg _ (by decide)
  have hlt : (Int.ofNat r + z) % Int.ofNat q < Int.ofNat q := Int.emod_lt_of_pos _ (by decide)
  simp only [Int.ofNat_eq_natCast] at h0 hlt ⊢
  omega

private theorem addIntModQ_cases (r : Nat) (hr : r < q) (z : Int)
    (hzLo : -(Int.ofNat gamma2) ≤ z) (hzHi : z ≤ Int.ofNat gamma2) :
    (0 ≤ Int.ofNat r + z ∧ Int.ofNat r + z < Int.ofNat q ∧
      Int.ofNat (addIntModQ r z) = Int.ofNat r + z) ∨
    (Int.ofNat r + z < 0 ∧
      Int.ofNat (addIntModQ r z) = Int.ofNat r + z + Int.ofNat q) ∨
    (Int.ofNat q ≤ Int.ofNat r + z ∧
      Int.ofNat (addIntModQ r z) = Int.ofNat r + z - Int.ofNat q) := by
  unfold addIntModQ
  unfold q at hr ⊢
  unfold gamma2 at hzLo hzHi
  simp only [Int.ofNat_eq_natCast] at hzLo hzHi ⊢
  by_cases hneg : (↑r : Int) + z < 0
  · right; left
    exact ⟨hneg, int_toNat_emod_of_add_eq (by omega) (by omega) (by omega)⟩
  · by_cases hbig : (↑(8380417 : Nat) : Int) ≤ ↑r + z
    · right; right
      exact ⟨hbig, int_toNat_emod_of_sub_eq (by omega) (by omega) (by omega)⟩
    · left
      exact ⟨by omega, by omega, int_toNat_emod_of_eq (by omega) (by omega) (by omega)⟩

private theorem decompose_repr (r : Nat) (hr : r < q) :
    let (r1, r0) := decompose r
    r1 < 44 ∧ -(Int.ofNat gamma2) ≤ r0 ∧ r0 ≤ Int.ofNat gamma2 ∧
    ((r1 = 0 ∧ r0 < 0 ∧ Int.ofNat r = Int.ofNat q + r0) ∨
     (Int.ofNat r = Int.ofNat (r1 * (2 * gamma2)) + r0 ∧
      (r1 = 0 → 0 ≤ r0) ∧ (0 < r1 → -(Int.ofNat gamma2) < r0))) := by
  unfold decompose
  rw [Nat.mod_eq_of_lt hr]
  dsimp only
  have hdiv : 2 * gamma2 * (r / (2 * gamma2)) + r % (2 * gamma2) = r :=
    Nat.div_add_mod r (2 * gamma2)
  have hmod : r % (2 * gamma2) < 2 * gamma2 := Nat.mod_lt r (by decide)
  unfold q at hr ⊢
  unfold gamma2 at hdiv hmod ⊢
  simp only [Int.ofNat_eq_natCast]
  by_cases hgt : r % (2 * 95232) > 95232
  · rw [ite_eq_left hgt, ite_eq_left hgt]
    by_cases h44 : r / (2 * 95232) + 1 = 44
    · rw [beq_iff_eq.mpr h44, ite_eq_left rfl]; dsimp only
      refine ⟨by omega, by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩⟩
    · rw [beq_false_of_ne h44, ite_eq_right (by decide : false ≠ true)]; dsimp only
      refine ⟨by omega, by omega, by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩
  · rw [ite_eq_right hgt, ite_eq_right hgt]
    by_cases h44 : r / (2 * 95232) = 44
    · rw [beq_iff_eq.mpr h44, ite_eq_left rfl]; dsimp only
      refine ⟨by omega, by omega, by omega, Or.inl ⟨rfl, by omega, by omega⟩⟩
    · rw [beq_false_of_ne h44, ite_eq_right (by decide : false ≠ true)]; dsimp only
      refine ⟨by omega, by omega, by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩

/-- Exact Dilithium hint reconstruction theorem (FIPS 204 Lemma):
for every `r < q` and signed offset `z` with `|z| ≤ γ₂`,
`useHint (makeHint z r) r = highBits ((r + z) mod q)`. -/
theorem useHint_makeHint_spec (r : Nat) (hr : r < q)
    (z : Int) (hzLo : -(Int.ofNat gamma2) ≤ z) (hzHi : z ≤ Int.ofNat gamma2) :
    useHint (makeHint z r) r = highBits (addIntModQ r z) := by
  obtain ⟨v, hvEq⟩ : ∃ w, w = addIntModQ r z := ⟨_, rfl⟩
  have hvLt : v < q := hvEq ▸ addIntModQ_lt r z
  have hvCases := addIntModQ_cases r hr z hzLo hzHi
  rw [← hvEq] at hvCases
  have hdec := decompose_repr r hr
  obtain ⟨r1, r0, hdecEq⟩ : ∃ a b, decompose r = (a, b) := ⟨(decompose r).1, (decompose r).2, rfl⟩
  rw [hdecEq] at hdec
  dsimp only at hdec
  have huse : useHint (makeHint z r) r =
      if !(r1 != highBits v) then r1
      else if r0 > 0 then (r1 + 1) % 44
      else (r1 + 43) % 44 := by
    unfold useHint makeHint highBits
    rw [hdecEq, ← hvEq]
  rw [huse, ← hvEq]
  by_cases heq : r1 = highBits v
  · have hbf : (r1 != highBits v) = false := by
      rw [heq]; simp only [bne_self_eq_false]
    rw [hbf]
    exact heq
  · have hbt : (r1 != highBits v) = true := bne_iff_ne.mpr heq
    rw [hbt, Bool.not_true, ite_eq_right (by decide : false ≠ true)]
    obtain ⟨hr1Lt, hr0Lo, hr0Hi, hrepr⟩ := hdec
    unfold q at hr hrepr hvCases
    unfold gamma2 at hr0Lo hr0Hi hzLo hzHi hrepr
    simp only [Int.ofNat_eq_natCast] at hr0Lo hr0Hi hzLo hzHi hrepr hvCases
    by_cases hpos : r0 > 0
    · rw [ite_eq_left hpos]
      rcases hrepr with ⟨_, hneg, _⟩ | ⟨hrEq, _, _⟩
      · omega
      · by_cases hstay : r0 + z ≤ 95232
        · exfalso
          apply heq
          by_cases hr10 : r1 = 0
          · rw [hr10]
            exact (highBits_eq_zero hvLt (by
              rcases hvCases with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)).symm
          · exact (highBits_eq_pos hvLt (by omega) (by omega)
              (by rcases hvCases with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
              (by rcases hvCases with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)).symm
        · by_cases hr43 : r1 = 43
          · rw [hr43]
            change 0 = highBits v
            exact (highBits_eq_zero hvLt (by
              rcases hvCases with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)).symm
          · have hm : (r1 + 1) % 44 = r1 + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hm]
            exact (highBits_eq_pos hvLt (by omega) (by omega)
              (by rcases hvCases with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
              (by rcases hvCases with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)).symm
    · rw [ite_eq_right hpos]
      rcases hrepr with ⟨hr10, hr0Neg, hrEq⟩ | ⟨hrEq, h0nn, hposlo⟩
      · rw [hr10] at heq ⊢
        by_cases hstay : -(95232 : Int) ≤ r0 + z
        · exfalso
          apply heq
          exact (highBits_eq_zero hvLt (by
            rcases hvCases with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)).symm
        · change 43 = highBits v
          exact (highBits_eq_pos hvLt (by decide) (by decide)
            (by rcases hvCases with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
            (by rcases hvCases with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)).symm
      · by_cases hr10 : r1 = 0
        · exfalso
          have hr00 : r0 = 0 := by have := h0nn hr10; omega
          apply heq
          rw [hr10]
          exact (highBits_eq_zero hvLt (by
            rcases hvCases with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)).symm
        · have hr0Gt : -(95232 : Int) < r0 := hposlo (by omega)
          by_cases hstay : -(95231 : Int) ≤ r0 + z
          · exfalso
            apply heq
            exact (highBits_eq_pos hvLt (by omega) (by omega)
              (by rcases hvCases with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
              (by rcases hvCases with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)).symm
          · by_cases hr11 : r1 = 1
            · rw [hr11]
              change 0 = highBits v
              exact (highBits_eq_zero hvLt (by
                rcases hvCases with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)).symm
            · have hm : (r1 + 43) % 44 = r1 - 1 := by
                have h1 : (r1 - 1 + 1 * 44) % 44 = (r1 - 1) % 44 :=
                  Nat.add_mul_mod_self_right _ _ _
                have h2 : (r1 - 1) % 44 = r1 - 1 := Nat.mod_eq_of_lt (by omega)
                rw [h2, show r1 - 1 + 1 * 44 = r1 + 43 by omega] at h1
                exact h1
              rw [hm]
              exact (highBits_eq_pos hvLt (by omega) (by omega)
                (by rcases hvCases with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
                (by rcases hvCases with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)).symm

/-! ## ML-DSA-44 Sizes & Verification Security Rejections -/

theorem packBits_size (w : Nat) (f : Poly256) : (packBits w f).size = 32 * w := by
  unfold packBits
  cases h0 : (w == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, ByteArray.size, Array.size_ofFn]
  · have hw : w = 0 := beq_iff_eq.mp h0
    subst hw; rfl

theorem hintBitPack_size (hv : HintVec4) : (hintBitPack hv).size = 84 := by
  unfold hintBitPack; exact Array.size_ofFn

/-- FIPS 204 ML-DSA-44 key sizes: `|pk| = 1312` bytes and `|sk| = 2560` bytes. -/
theorem mlDsa44KeyGen_sizes (xi : ByteArray) :
    (mlDsa44KeyGen xi).1.size = 1312 ∧ (mlDsa44KeyGen xi).2.size = 2560 := by
  unfold mlDsa44KeyGen
  dsimp only
  have h1 : ∀ v : Vec4, (packVec4 packT1Poly v).size = 1280 := by
    intro v; unfold packVec4 packT1Poly; simp only [ByteArray.size_append, packBits_size]
  have h2 : ∀ v : Vec4, (packVec4 packEtaPoly v).size = 384 := by
    intro v; unfold packVec4 packEtaPoly; simp only [ByteArray.size_append, packBits_size]
  have h3 : ∀ v : Vec4, (packVec4 packT0Poly v).size = 1664 := by
    intro v; unfold packVec4 packT0Poly; simp only [ByteArray.size_append, packBits_size]
  refine ⟨?_, ?_⟩
  · simp only [ByteArray.size_append, ByteArray.size_extract, shake256_size, h1]; decide
  · simp only [ByteArray.size_append, ByteArray.size_extract, shake256_size, h2, h3]; decide

private theorem signRejectionLoop_size (aHat : Mat4) (s1Hat s2Hat t0Hat : Vec4)
    (mu rhoPrime2 : ByteArray) :
    ∀ fuel kappa, (signRejectionLoop aHat s1Hat s2Hat t0Hat mu rhoPrime2 fuel kappa).size = 2420
  | 0, _ => by unfold signRejectionLoop; simp only [ByteArray.size, Array.size_replicate]
  | fuel + 1, kappa => by
    unfold signRejectionLoop
    dsimp only
    split
    · exact signRejectionLoop_size aHat s1Hat s2Hat t0Hat mu rhoPrime2 fuel (kappa + 4)
    · split
      · exact signRejectionLoop_size aHat s1Hat s2Hat t0Hat mu rhoPrime2 fuel (kappa + 4)
      · have hz : ∀ v : Vec4, (packVec4 packZPoly v).size = 2304 := by
          intro v; unfold packVec4 packZPoly; simp only [ByteArray.size_append, packBits_size]
        simp only [ByteArray.size_append, shake256_size, hz, hintBitPack_size]

/-- FIPS 204 ML-DSA-44 signature size is always exactly 2420 bytes. -/
theorem mlDsa44Sign_size (sk msg rnd : ByteArray) :
    (mlDsa44Sign sk msg rnd).size = 2420 := by
  unfold mlDsa44Sign
  exact signRejectionLoop_size _ _ _ _ _ _ 256 0

/-- `mlDsa44Verify` strictly rejects any malformed public key (`≠ 1312B`) or signature
(`≠ 2420B`). -/
theorem mlDsa44Verify_rejects_bad_size (pk msg sig : ByteArray)
    (h : pk.size ≠ 1312 ∨ sig.size ≠ 2420) :
    mlDsa44Verify pk msg sig = false := by
  unfold mlDsa44Verify
  have hcond : (pk.size != 1312 || sig.size != 2420) = true := by
    rcases h with hpk | hsig
    · rw [bne_iff_ne.mpr hpk]; rfl
    · rw [bne_iff_ne.mpr hsig, Bool.or_true]
  rw [hcond, ite_eq_left rfl]

/-- `mlDsa44Verify` strictly rejects any signature whose response vector fails `‖z‖∞ < γ₁ - β`. -/
theorem mlDsa44Verify_rejects_large_z (pk msg sig : ByteArray)
    (hbig : vec4NormLt (unpackZVec (sig.extract 32 2336)) (gamma1 - beta) = false) :
    mlDsa44Verify pk msg sig = false := by
  unfold mlDsa44Verify
  cases hsz : (pk.size != 1312 || sig.size != 2420)
  · rw [ite_eq_right (by decide : false ≠ true)]
    dsimp only
    rw [hbig]
    exact ite_eq_left rfl
  · exact ite_eq_left rfl

end IxMP.Lattice.MlDsa
