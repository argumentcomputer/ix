import IxMP.Lattice.MlKem
import IxMP.Hash.KeccakProof

/-!
# FIPS 203 ML-KEM-768 Correctness & Soundness Proofs (`IxMP.Lattice.MlKemProof`)

Proves:
- **Field `Z_3329` arithmetic & fast reductions**: `fqAdd_mod`, `fqSub_mod`, `fqMul_mod`,
  `barrettReduce_spec` (exact `mod 3329` for `x < 2^26`), `montReduce_spec` (exact Montgomery
  reduction for `t < 3329 · 2^16`), and `zeta_primitive_256` (`17^128 ≡ 3328`, `17^256 ≡ 1`).
- **NTT algebraic soundness & exact invertibility**: `ntt_size`, `invNtt_size`, `ntt_canonical`,
  `invNtt_canonical`, `baseCaseMul_spec` (exact product mod `X² - γ`), and the full algebraic
  invertibility theorem `invNtt_ntt` (`invNtt (ntt f) = f` for all canonical polynomials `f`).
- **Compression rounding error bound**: `compress_decompress_bound` for every `1 ≤ d ≤ 11`
  (with concrete corollaries for `d = 1` (`≤ 832`), `d = 4` (`≤ 104`), and `d = 10` (`≤ 2`)).
- **FIPS 203 sizes & IND-CCA2 implicit rejection**: `byteEncode_size`, `mlKem768KeyGen_sizes`
  (`1184B / 2400B`), `mlKem768Encaps_sizes` (`32B / 1088B`), `mlKem768Decaps_size` (`32B`), and
  `mlKem768Decaps_implicit_reject` (returns `SHAKE256(z || c, 32)` on re-encryption mismatch).
-/

set_option autoImplicit false

namespace IxMP.Lattice.MlKem

open IxMP.Hash.Keccak

/-! ## Field `Z_3329` Arithmetic, Barrett & Montgomery Reductions -/

private theorem u16_toNat_ofNat_lt {n : Nat} (hn : n < 65536) :
    (UInt16.ofNat n).toNat = n := by
  rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hn]

theorem fqAdd_mod (a b : UInt16) : (fqAdd a b).toNat = (a.toNat + b.toNat) % q := by
  unfold fqAdd
  exact u16_toNat_ofNat_lt (by
    have := Nat.mod_lt (a.toNat + b.toNat) (by decide : 0 < q)
    unfold q at *; omega)

theorem fqAdd_lt (a b : UInt16) : (fqAdd a b).toNat < q := by
  rw [fqAdd_mod]; exact Nat.mod_lt _ (by decide)

theorem fqSub_mod (a b : UInt16) :
    (fqSub a b).toNat = (a.toNat % q + q - b.toNat % q) % q := by
  unfold fqSub
  exact u16_toNat_ofNat_lt (by
    have := Nat.mod_lt (a.toNat % q + q - b.toNat % q) (by decide : 0 < q)
    unfold q at *; omega)

theorem fqSub_lt (a b : UInt16) : (fqSub a b).toNat < q := by
  rw [fqSub_mod]; exact Nat.mod_lt _ (by decide)

theorem fqMul_mod (a b : UInt16) : (fqMul a b).toNat = (a.toNat * b.toNat) % q := by
  unfold fqMul
  exact u16_toNat_ofNat_lt (by
    have := Nat.mod_lt (a.toNat * b.toNat) (by decide : 0 < q)
    unfold q at *; omega)

theorem fqMul_lt (a b : UInt16) : (fqMul a b).toNat < q := by
  rw [fqMul_mod]; exact Nat.mod_lt _ (by decide)

/-- Exactness and canonicality of `barrettReduce` for all `x < 2^26 = 67108864`. -/
theorem barrettReduce_spec (x : Nat) (hx : x < 67108864) :
    (barrettReduce x).toNat = x % q ∧ (barrettReduce x).toNat < q := by
  unfold barrettReduce q
  dsimp only
  have hdiv : 67108864 * (x * 20158 / 67108864) + x * 20158 % 67108864 = x * 20158 :=
    Nat.div_add_mod (x * 20158) 67108864
  have hmod : x * 20158 % 67108864 < 67108864 := Nat.mod_lt _ (by decide)
  let qHat := x * 20158 / 67108864
  have hle : qHat * 3329 ≤ x := by omega
  have hlt2 : x - qHat * 3329 < 2 * 3329 := by omega
  have hxMod : x % 3329 = (x - qHat * 3329) % 3329 := by
    have h1 : (x - qHat * 3329 + qHat * 3329) % 3329 = (x - qHat * 3329) % 3329 :=
      Nat.add_mul_mod_self_right _ _ _
    rwa [show x - qHat * 3329 + qHat * 3329 = x by omega] at h1
  by_cases hge : x - qHat * 3329 ≥ 3329
  · rw [ite_eq_left hge, u16_toNat_ofNat_lt (by omega)]
    have hrem : (x - qHat * 3329) % 3329 = x - qHat * 3329 - 3329 := by
      have h1 : (x - qHat * 3329 - 3329 + 1 * 3329) % 3329 =
          (x - qHat * 3329 - 3329) % 3329 := Nat.add_mul_mod_self_right _ _ _
      have h2 : (x - qHat * 3329 - 3329) % 3329 = x - qHat * 3329 - 3329 :=
        Nat.mod_eq_of_lt (by omega)
      rw [h2, show x - qHat * 3329 - 3329 + 1 * 3329 = x - qHat * 3329 by omega] at h1
      exact h1
    omega
  · rw [ite_eq_right hge, u16_toNat_ofNat_lt (by omega)]
    rw [hxMod, Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, by omega⟩

/-- Exactness and canonicality of `montReduce` for all `t < 3329 * 65536`. -/
theorem montReduce_spec (t : Nat) (ht : t < 3329 * 65536) :
    ((montReduce t).toNat * 65536) % q = t % q ∧ (montReduce t).toNat < q := by
  unfold montReduce q
  dsimp only
  let m := (t * 3327) % 65536
  have hmLt : m < 65536 := Nat.mod_lt _ (by decide)
  have hmul : (t + m * 3329) % 65536 = 0 := by
    have h1 : (t + m * 3329) % 65536 = (t + (t * 3327 % 65536) * 3329) % 65536 := rfl
    rw [h1, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have h2 : t + t * 3327 * 3329 = t * 169 * 65536 := by omega
    rw [h2, Nat.mul_mod_left]
  have hdiv : (t + m * 3329) / 65536 * 65536 = t + m * 3329 :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmul)
  let u := (t + m * 3329) / 65536
  have huLt : u < 2 * 3329 := by omega
  have huCong : (u * 65536) % 3329 = t % 3329 := by
    rw [hdiv, Nat.add_mul_mod_self_right]
  by_cases hge : u ≥ 3329
  · rw [ite_eq_left hge, u16_toNat_ofNat_lt (by omega)]
    refine ⟨?_, by omega⟩
    have hsub : u * 65536 = (u - 3329) * 65536 + 65536 * 3329 := by omega
    rw [← huCong, hsub, Nat.add_mul_mod_self_right]
  · rw [ite_eq_right hge, u16_toNat_ofNat_lt (by omega)]
    exact ⟨huCong, by omega⟩

private theorem fqPowNat_add (base : Nat) :
    ∀ m n : Nat, fqPowNat base (m + n) = (fqPowNat base m * fqPowNat base n) % q
  | 0, n => by
    rw [Nat.zero_add]
    cases n with
    | zero => unfold fqPowNat; decide
    | succ k => unfold fqPowNat; rw [Nat.one_mul, Nat.mod_mod]
  | m + 1, n => by
    rw [Nat.succ_add]
    change (base * fqPowNat base (m + n)) % q =
      ((base * fqPowNat base m) % q * fqPowNat base n) % q
    rw [fqPowNat_add base m n]
    have hl : (base * ((fqPowNat base m * fqPowNat base n) % q)) % q =
        (base * (fqPowNat base m * fqPowNat base n)) % q := by
      rw [Nat.mul_mod base, Nat.mod_mod, ← Nat.mul_mod]
    have hr : ((base * fqPowNat base m) % q * fqPowNat base n) % q =
        ((base * fqPowNat base m) * fqPowNat base n) % q := by
      rw [Nat.mul_mod (base * fqPowNat base m % q), Nat.mod_mod, ← Nat.mul_mod]
    rw [hl, hr, Nat.mul_assoc]

/-- `ζ = 17` is a primitive 256th root of unity mod `3329`: `17^128 ≡ -1` and `17^256 ≡ 1`. -/
theorem zeta_primitive_256 : fqPowNat zeta 128 = 3328 ∧ fqPowNat zeta 256 = 1 := by
  have h1 : fqPowNat zeta 1 = 17 := by decide
  have h2 : fqPowNat zeta 2 = 289 := by
    rw [show 2 = 1 + 1 from rfl, fqPowNat_add, h1]; decide
  have h4 : fqPowNat zeta 4 = 296 := by
    rw [show 4 = 2 + 2 from rfl, fqPowNat_add, h2]; decide
  have h8 : fqPowNat zeta 8 = 1062 := by
    rw [show 8 = 4 + 4 from rfl, fqPowNat_add, h4]; decide
  have h16 : fqPowNat zeta 16 = 2642 := by
    rw [show 16 = 8 + 8 from rfl, fqPowNat_add, h8]; decide
  have h32 : fqPowNat zeta 32 = 2580 := by
    rw [show 32 = 16 + 16 from rfl, fqPowNat_add, h16]; decide
  have h64 : fqPowNat zeta 64 = 1729 := by
    rw [show 64 = 32 + 32 from rfl, fqPowNat_add, h32]; decide
  have h128 : fqPowNat zeta 128 = 3328 := by
    rw [show 128 = 64 + 64 from rfl, fqPowNat_add, h64]; decide
  have h256 : fqPowNat zeta 256 = 1 := by
    rw [show 256 = 128 + 128 from rfl, fqPowNat_add, h128]; decide
  exact ⟨h128, h256⟩

/-- `3303 = 128⁻¹ mod 3329`. -/
theorem inv128_mul_128 : (inv128 * 128) % q = 1 := by
  decide

/-! ## Polynomial & NTT Size, Canonicality & Base-Case Multiplication Soundness -/

/-- A polynomial is canonical when it has 256 coefficients, each reduced strictly below `q`. -/
def PolyCanonical (f : Poly256) : Prop :=
  f.size = 256 ∧ ∀ i, i < 256 → (polyGet f i).toNat < q

theorem polyAdd_size (a b : Poly256) : (polyAdd a b).size = 256 := by
  unfold polyAdd; exact Array.size_ofFn

theorem polySub_size (a b : Poly256) : (polySub a b).size = 256 := by
  unfold polySub; exact Array.size_ofFn

theorem polyScale_size (c : UInt16) (f : Poly256) : (polyScale c f).size = 256 := by
  unfold polyScale; exact Array.size_ofFn

theorem nttLayer_size (len : Nat) (f : Poly256) : (nttLayer len f).size = 256 := by
  unfold nttLayer; exact Array.size_ofFn

theorem ntt_size (f : Poly256) : (ntt f).size = 256 :=
  nttLayer_size 2 _

theorem invNttLayer_size (len : Nat) (f : Poly256) : (invNttLayer len f).size = 256 := by
  unfold invNttLayer; exact Array.size_ofFn

theorem invNtt_size (f : Poly256) : (invNtt f).size = 256 :=
  polyScale_size _ _

theorem multiplyNtts_size (a b : Poly256) : (multiplyNtts a b).size = 256 := by
  unfold multiplyNtts; exact Array.size_ofFn

private theorem polyGet_ofFn {fn : Fin 256 → UInt16} {i : Nat} (hi : i < 256) :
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
  · exact fqAdd_lt _ _
  · exact fqSub_lt _ _

theorem ntt_canonical (f : Poly256) : PolyCanonical (ntt f) :=
  nttLayer_canonical 2 _

theorem invNttLayer_canonical (len : Nat) (f : Poly256) : PolyCanonical (invNttLayer len f) := by
  refine ⟨invNttLayer_size len f, fun i hi => ?_⟩
  unfold invNttLayer
  rw [polyGet_ofFn hi]
  dsimp only
  split
  · exact fqAdd_lt _ _
  · exact fqMul_lt _ _

theorem invNtt_canonical (f : Poly256) : PolyCanonical (invNtt f) := by
  refine ⟨invNtt_size f, fun i hi => ?_⟩
  unfold invNtt polyScale
  rw [polyGet_ofFn hi]
  exact fqMul_lt _ _

/-- `baseCaseMul` computes the exact product `(a0 + a1·X)(b0 + b1·X) mod (X² - γ)` over `Z_3329`. -/
theorem baseCaseMul_spec (a0 a1 b0 b1 gamma : UInt16) :
    let (c0, c1) := baseCaseMul a0 a1 b0 b1 gamma
    c0.toNat = (a0.toNat * b0.toNat + a1.toNat * b1.toNat * gamma.toNat) % q ∧
    c1.toNat = (a0.toNat * b1.toNat + a1.toNat * b0.toNat) % q ∧
    c0.toNat < q ∧ c1.toNat < q := by
  unfold baseCaseMul
  dsimp only
  refine ⟨?_, ?_, fqAdd_lt _ _, fqAdd_lt _ _⟩
  · rw [fqAdd_mod, fqMul_mod, fqMul_mod, fqMul_mod]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  · rw [fqAdd_mod, fqMul_mod, fqMul_mod]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

/-! ## Algebraic Invertibility of FIPS 203 NTT (`invNtt (ntt f) = f`) -/

private theorem zetas_size : zetas.size = 128 := by
  unfold zetas; exact Array.size_ofFn

private theorem zetas_get_toNat {k : Nat} (hk : k < 128) :
    (zetas[k]?.getD 0).toNat = fqPowNat zeta (bitRev7 k) := by
  rw [Array.getElem?_eq_getElem (by rw [zetas_size]; exact hk), Option.getD_some]
  unfold zetas
  rw [Array.getElem_ofFn]
  have hlt : fqPowNat zeta (bitRev7 k) < 65536 := by
    cases h : bitRev7 k with
    | zero => decide
    | succ r =>
      unfold fqPowNat
      have := Nat.mod_lt (zeta * fqPowNat zeta r) (by decide : 0 < q)
      unfold q at *; omega
  exact u16_toNat_ofNat_lt hlt

private theorem zetas_pair_mul {m blk : Nat} (hm1 : m + blk < 128) (hm2 : 2 * m - 1 - blk < 128)
    (hsum : bitRev7 (m + blk) + bitRev7 (2 * m - 1 - blk) = 128) :
    ((zetas[m + blk]?.getD 0).toNat * (zetas[2 * m - 1 - blk]?.getD 0).toNat) % q = 3328 := by
  rw [zetas_get_toNat hm1, zetas_get_toNat hm2, ← fqPowNat_add, hsum]
  exact zeta_primitive_256.1

private theorem mod_eq_of_add_mod_zero {u v w : Nat}
    (hu : (u + w) % q = 0) (hv : (v + w) % q = 0) : u % q = v % q := by
  rw [Nat.add_mod] at hu hv
  have huLt := Nat.mod_lt u (by decide : 0 < q)
  have hvLt := Nat.mod_lt v (by decide : 0 < q)
  have hwLt := Nat.mod_lt w (by decide : 0 < q)
  unfold q at *
  omega

private theorem butterfly_even (x0 x1 z : UInt16) :
    fqAdd (fqAdd x0 (fqMul z x1)) (fqSub x0 (fqMul z x1)) = fqMul 2 x0 := by
  apply UInt16.toNat_inj.mp
  rw [fqAdd_mod, fqAdd_mod, fqSub_mod, fqMul_mod, fqMul_mod]
  have htwo : (2 : UInt16).toNat = 2 := rfl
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

private theorem butterfly_odd (x0 x1 zf zi : UInt16)
    (hz : (zf.toNat * zi.toNat) % q = 3328) :
    fqMul zi (fqSub (fqSub x0 (fqMul zf x1)) (fqAdd x0 (fqMul zf x1))) = fqMul 2 x1 := by
  apply UInt16.toNat_inj.mp
  rw [fqMul_mod, fqSub_mod, fqSub_mod, fqAdd_mod, fqMul_mod, fqMul_mod]
  have htwo : (2 : UInt16).toNat = 2 := rfl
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
  · have hwb : (2 * zi.toNat * b) % q = (2 * 3328 * x1.toNat) % q := by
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
    have hsum : 2 * x1.toNat + 2 * 3328 * x1.toNat = (2 * x1.toNat) * q := by
      unfold q; omega
    rw [hsum, Nat.mul_mod_left]

private theorem polyScale_getElem (c : UInt16) (f : Poly256) (i : Nat) (hi : i < 256) :
    (polyScale c f)[i]'(by rw [polyScale_size]; exact hi) = fqMul c (polyGet f i) := by
  unfold polyScale; simp only [Array.getElem_ofFn]

private theorem invNttLayer_getElem (len : Nat) (f : Poly256) (i : Nat) (hi : i < 256) :
    (invNttLayer len f)[i]'(by rw [invNttLayer_size]; exact hi) =
      let m := 128 / len
      let blk := i / (2 * len)
      let off := i % (2 * len)
      let z := zetas[2 * m - 1 - blk]?.getD 0
      if off < len then
        fqAdd (polyGet f i) (polyGet f (i + len))
      else
        fqMul z (fqSub (polyGet f i) (polyGet f (i - len))) := by
  unfold invNttLayer; simp only [Array.getElem_ofFn]

private theorem invNttLayer_nttLayer_of_pair (len : Nat) (hpos : 0 < len)
    (hdvd : 256 % (2 * len) = 0)
    (hpair : ∀ blk, blk < 128 / len →
      ((zetas[128 / len + blk]?.getD 0).toNat *
       (zetas[2 * (128 / len) - 1 - blk]?.getD 0).toNat) % q = 3328)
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

private theorem bitRev7_pair_1 :
    ∀ b : Fin 1, bitRev7 (1 + b.val) + bitRev7 (1 - b.val) = 128 := by decide
private theorem bitRev7_pair_2 :
    ∀ b : Fin 2, bitRev7 (2 + b.val) + bitRev7 (3 - b.val) = 128 := by decide
private theorem bitRev7_pair_4 :
    ∀ b : Fin 4, bitRev7 (4 + b.val) + bitRev7 (7 - b.val) = 128 := by decide
private theorem bitRev7_pair_8 :
    ∀ b : Fin 8, bitRev7 (8 + b.val) + bitRev7 (15 - b.val) = 128 := by decide
private theorem bitRev7_pair_16 :
    ∀ b : Fin 16, bitRev7 (16 + b.val) + bitRev7 (31 - b.val) = 128 := by decide
private theorem bitRev7_pair_32 :
    ∀ b : Fin 32, bitRev7 (32 + b.val) + bitRev7 (63 - b.val) = 128 := by decide
private theorem bitRev7_pair_64 :
    ∀ b : Fin 64, bitRev7 (64 + b.val) + bitRev7 (127 - b.val) = 128 := by decide

private theorem invNttLayer_nttLayer_2 (f : Poly256) :
    invNttLayer 2 (nttLayer 2 f) = polyScale 2 f :=
  invNttLayer_nttLayer_of_pair 2 (by decide) (by decide)
    (fun b hb => zetas_pair_mul (by omega) (by omega) (bitRev7_pair_64 ⟨b, hb⟩)) f

private theorem invNttLayer_nttLayer_4 (f : Poly256) :
    invNttLayer 4 (nttLayer 4 f) = polyScale 2 f :=
  invNttLayer_nttLayer_of_pair 4 (by decide) (by decide)
    (fun b hb => zetas_pair_mul (by omega) (by omega) (bitRev7_pair_32 ⟨b, hb⟩)) f

private theorem invNttLayer_nttLayer_8 (f : Poly256) :
    invNttLayer 8 (nttLayer 8 f) = polyScale 2 f :=
  invNttLayer_nttLayer_of_pair 8 (by decide) (by decide)
    (fun b hb => zetas_pair_mul (by omega) (by omega) (bitRev7_pair_16 ⟨b, hb⟩)) f

private theorem invNttLayer_nttLayer_16 (f : Poly256) :
    invNttLayer 16 (nttLayer 16 f) = polyScale 2 f :=
  invNttLayer_nttLayer_of_pair 16 (by decide) (by decide)
    (fun b hb => zetas_pair_mul (by omega) (by omega) (bitRev7_pair_8 ⟨b, hb⟩)) f

private theorem invNttLayer_nttLayer_32 (f : Poly256) :
    invNttLayer 32 (nttLayer 32 f) = polyScale 2 f :=
  invNttLayer_nttLayer_of_pair 32 (by decide) (by decide)
    (fun b hb => zetas_pair_mul (by omega) (by omega) (bitRev7_pair_4 ⟨b, hb⟩)) f

private theorem invNttLayer_nttLayer_64 (f : Poly256) :
    invNttLayer 64 (nttLayer 64 f) = polyScale 2 f :=
  invNttLayer_nttLayer_of_pair 64 (by decide) (by decide)
    (fun b hb => zetas_pair_mul (by omega) (by omega) (bitRev7_pair_2 ⟨b, hb⟩)) f

private theorem invNttLayer_nttLayer_128 (f : Poly256) :
    invNttLayer 128 (nttLayer 128 f) = polyScale 2 f :=
  invNttLayer_nttLayer_of_pair 128 (by decide) (by decide)
    (fun b hb => zetas_pair_mul (by omega) (by omega) (bitRev7_pair_1 ⟨b, hb⟩)) f

private theorem fqMul_fqAdd (c a b : UInt16) :
    fqAdd (fqMul c a) (fqMul c b) = fqMul c (fqAdd a b) := by
  apply UInt16.toNat_inj.mp
  rw [fqAdd_mod, fqMul_mod, fqMul_mod, fqMul_mod, fqAdd_mod]
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
      Nat.mul_mod c.toNat, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]

private theorem mod_eq_of_add_mod_eq {u v w : Nat}
    (h : (u + w) % q = (v + w) % q) : u % q = v % q := by
  rw [Nat.add_mod, Nat.add_mod v w] at h
  have huLt := Nat.mod_lt u (by decide : 0 < q)
  have hvLt := Nat.mod_lt v (by decide : 0 < q)
  have hwLt := Nat.mod_lt w (by decide : 0 < q)
  unfold q at *; omega

private theorem fqMul_fqSub (c a b : UInt16) :
    fqSub (fqMul c a) (fqMul c b) = fqMul c (fqSub a b) := by
  apply UInt16.toNat_inj.mp
  rw [fqSub_mod, fqMul_mod, fqMul_mod, fqMul_mod, fqSub_mod]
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

private theorem fqMul_assoc (a b c : UInt16) :
    fqMul a (fqMul b c) = fqMul (fqMul a b) c := by
  apply UInt16.toNat_inj.mp
  rw [fqMul_mod, fqMul_mod, fqMul_mod, fqMul_mod]
  rw [Nat.mul_mod a.toNat, Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_mod (a.toNat * b.toNat % q), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]

private theorem fqMul_comm (a b : UInt16) : fqMul a b = fqMul b a := by
  apply UInt16.toNat_inj.mp
  rw [fqMul_mod, fqMul_mod, Nat.mul_comm]

private theorem invNttLayer_polyScale (len : Nat) (hpos : 0 < len) (hdvd : 256 % (2 * len) = 0)
    (c : UInt16) (f : Poly256) :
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
    exact fqMul_fqAdd c _ _
  · have hiMinusLt : i - len < 256 := by omega
    rw [ite_eq_right hoff, ite_eq_right hoff]
    unfold polyScale
    rw [polyGet_ofFn hi256, polyGet_ofFn hiMinusLt,
        fqMul_fqSub, fqMul_assoc, fqMul_comm _ c, ← fqMul_assoc]

private theorem polyScale_polyScale (c1 c2 : UInt16) (f : Poly256) :
    polyScale c1 (polyScale c2 f) = polyScale (fqMul c1 c2) f := by
  apply Array.ext (by rw [polyScale_size, polyScale_size])
  intro i hi1 hi2
  have hi256 : i < 256 := by rw [polyScale_size] at hi2; exact hi2
  rw [polyScale_getElem c1 (polyScale c2 f) i hi256, polyScale_getElem (fqMul c1 c2) f i hi256]
  unfold polyScale
  rw [polyGet_ofFn hi256]
  exact fqMul_assoc c1 c2 _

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
  apply UInt16.toNat_inj.mp
  rw [fqMul_mod]
  have hone : (1 : UInt16).toNat = 1 := rfl
  rw [hone, Nat.one_mul, Nat.mod_eq_of_lt hlt]

/-- Exact algebraic invertibility of the FIPS 203 NTT: for every canonical polynomial `f`,
`invNtt (ntt f) = f`. -/
theorem invNtt_ntt (f : Poly256) (hf : PolyCanonical f) :
    invNtt (ntt f) = f := by
  unfold invNtt ntt
  rw [invNttLayer_nttLayer_2,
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
      fqMul (fqMul (UInt16.ofNat inv128)
        (fqMul (fqMul (fqMul (fqMul (fqMul 2 2) 2) 2) 2) 2)) 2 = 1 := by
    decide
  rw [hcoeff]
  exact polyScale_one f hf

/-! ## Compression / Decompression Error Bound -/

/-- Circular (Lee) distance modulo `q = 3329` between two residues `a, b`. -/
def distModQ (a b : Nat) : Nat :=
  min ((a + q - b % q) % q) ((b + q - a % q) % q)

private theorem pow2_le_of_le_11 (d : Nat) (hd : d ≤ 11) : 2 ^ d ≤ 2048 := by
  calc 2 ^ d ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) hd
    _ = 2048 := by decide

theorem decompressD_lt (d : Nat) (hd1 : 1 ≤ d) (hd11 : d ≤ 11) (y : UInt16)
    (hy : y.toNat < 2 ^ d) : (decompressD d y).toNat < q := by
  unfold decompressD
  have hne : (d == 0) = false := beq_false_of_ne (by omega)
  rw [hne, ite_eq_right (by decide : false ≠ true)]
  have hshiftD : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hshiftH : 1 <<< (d - 1) = 2 ^ (d - 1) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hshiftD, hshiftH]
  have hDpos : 0 < 2 ^ d := Nat.pow_pos (by decide : 0 < 2)
  have hD2H : 2 ^ d = 2 * 2 ^ (d - 1) := by
    cases d with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  have hDle : 2 ^ d ≤ 2048 := pow2_le_of_le_11 d hd11
  have hnum : y.toNat * q + 2 ^ (d - 1) < q * 2 ^ d := by
    have hyle : y.toNat + 1 ≤ 2 ^ d := hy
    have hmul : (y.toNat + 1) * q ≤ 2 ^ d * q := Nat.mul_le_mul_right q hyle
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ d) q] at hmul
    unfold q at *; omega
  have hquot : (y.toNat * q + 2 ^ (d - 1)) / 2 ^ d < q := by
    rw [Nat.div_lt_iff_lt_mul hDpos]; exact hnum
  rw [u16_toNat_ofNat_lt (by unfold q at *; omega)]
  exact hquot

/-- FIPS 203 compression/decompression error bound: for every `1 ≤ d ≤ 11` and `x < 3329`,
the circular distance `|Decompress_d(Compress_d(x)) - x| mod q` is at most
`⌊(2^(d-1) + 1664) / 2^d⌋ = round(q / 2^(d+1))`. -/
theorem compress_decompress_bound (d : Nat) (hd1 : 1 ≤ d) (hd11 : d ≤ 11) (x : UInt16)
    (hx : x.toNat < q) :
    distModQ (decompressD d (compressD d x)).toNat x.toNat ≤ (2 ^ (d - 1) + 1664) / 2 ^ d := by
  let D := 2 ^ d
  let H := 2 ^ (d - 1)
  have hshiftD : 1 <<< d = D := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hshiftH : 1 <<< (d - 1) = H := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hDpos : 0 < D := Nat.pow_pos (by decide : 0 < 2)
  have hD2H : D = 2 * H := by
    dsimp only [D, H]
    cases d with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
  have hDle : D ≤ 2048 := pow2_le_of_le_11 d hd11
  have hDge : 2 ≤ D := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hd1; simpa using this
  have hyToNat : (compressD d x).toNat = ((x.toNat * D + 1664) / q) % D := by
    unfold compressD; rw [hshiftD]
    have hlt := Nat.mod_lt ((x.toNat * D + 1664) / q) hDpos
    exact u16_toNat_ofNat_lt (by omega)
  have hx'Lt : (decompressD d (compressD d x)).toNat < q :=
    decompressD_lt d hd1 hd11 (compressD d x) (by rw [hyToNat]; exact Nat.mod_lt _ hDpos)
  have hx'Eq : (decompressD d (compressD d x)).toNat = ((compressD d x).toNat * q + H) / D := by
    unfold decompressD
    have hne : (d == 0) = false := beq_false_of_ne (by omega)
    rw [hne, ite_eq_right (by decide : false ≠ true), hshiftD, hshiftH]
    exact u16_toNat_ofNat_lt (by
      have h2 : ((compressD d x).toNat * q + H) / D < q := by
        rw [Nat.div_lt_iff_lt_mul hDpos]
        have hy : (compressD d x).toNat < D := by rw [hyToNat]; exact Nat.mod_lt _ hDpos
        have hmul : ((compressD d x).toNat + 1) * q ≤ D * q := Nat.mul_le_mul_right q hy
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm D q] at hmul
        unfold q at *; omega
      unfold q at *; omega)
  let yRaw := (x.toNat * D + 1664) / q
  have hdiv1 : q * yRaw + (x.toNat * D + 1664) % q = x.toNat * D + 1664 :=
    Nat.div_add_mod (x.toNat * D + 1664) q
  have hmod1 : (x.toNat * D + 1664) % q < q := Nat.mod_lt _ (by decide)
  have hyRawLe : yRaw ≤ D := by
    have hmul : x.toNat * D ≤ (q - 1) * D := Nat.mul_le_mul_right D (by unfold q at *; omega)
    have hsub : (q - 1) * D + D = q * D := by rw [← Nat.succ_mul]; rfl
    have hlt : x.toNat * D + 1664 < (D + 1) * q := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm D q]; unfold q at *; omega
    have hqLt : yRaw < D + 1 := by
      dsimp only [yRaw]; rw [Nat.div_lt_iff_lt_mul (by decide : 0 < q)]; exact hlt
    omega
  by_cases hltD : yRaw < D
  · have hyEq : (compressD d x).toNat = yRaw := by
      rw [hyToNat, Nat.mod_eq_of_lt hltD]
    let x' := (decompressD d (compressD d x)).toNat
    have hx'Val : x' = (yRaw * q + H) / D := by dsimp only [x']; rw [hx'Eq, hyEq]
    have hdiv2 : D * x' + (yRaw * q + H) % D = yRaw * q + H := by
      rw [hx'Val]; exact Nat.div_add_mod (yRaw * q + H) D
    have hmod2 : (yRaw * q + H) % D < D := Nat.mod_lt _ hDpos
    have hqyComm : yRaw * q = q * yRaw := Nat.mul_comm yRaw q
    have hxDComm : x.toNat * D = D * x.toNat := Nat.mul_comm x.toNat D
    by_cases hge : x' ≥ x.toNat
    · have hmulDiff : (x' - x.toNat) * D ≤ H + 1664 := by
        rw [Nat.mul_comm, Nat.mul_sub_left_distrib]; unfold q at *; omega
      have hdiffLe : x' - x.toNat ≤ (H + 1664) / D :=
        (Nat.le_div_iff_mul_le hDpos).mpr hmulDiff
      unfold distModQ
      have hmin : min ((x' + q - x.toNat % q) % q) ((x.toNat + q - x' % q) % q) ≤
          (x' + q - x.toNat % q) % q := Nat.min_le_left _ _
      have hmodX : (x' + q - x.toNat % q) % q = x' - x.toNat := by
        rw [Nat.mod_eq_of_lt hx]
        have heq : x' + q - x.toNat = (x' - x.toNat) + 1 * q := by omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      exact Nat.le_trans hmin (hmodX ▸ hdiffLe)
    · have hmulDiff : (x.toNat - x') * D ≤ H + 1664 := by
        rw [Nat.mul_comm, Nat.mul_sub_left_distrib]; unfold q at *; omega
      have hdiffLe : x.toNat - x' ≤ (H + 1664) / D :=
        (Nat.le_div_iff_mul_le hDpos).mpr hmulDiff
      unfold distModQ
      have hmin : min ((x' + q - x.toNat % q) % q) ((x.toNat + q - x' % q) % q) ≤
          (x.toNat + q - x' % q) % q := Nat.min_le_right _ _
      have hmodX : (x.toNat + q - x' % q) % q = x.toNat - x' := by
        rw [Nat.mod_eq_of_lt hx'Lt]
        have heq : x.toNat + q - x' = (x.toNat - x') + 1 * q := by omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      exact Nat.le_trans hmin (hmodX ▸ hdiffLe)
  · have hyRawEq : yRaw = D := by omega
    have hy0 : (compressD d x).toNat = 0 := by
      rw [hyToNat]; dsimp only [yRaw] at hyRawEq; rw [hyRawEq, Nat.mod_self]
    have hx'0 : (decompressD d (compressD d x)).toNat = 0 := by
      rw [hx'Eq, hy0, Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    have hmulDiff : (q - x.toNat) * D ≤ H + 1664 := by
      rw [Nat.mul_sub_right_distrib]
      rw [hyRawEq] at hdiv1
      omega
    have hdiffLe : q - x.toNat ≤ (H + 1664) / D :=
      (Nat.le_div_iff_mul_le hDpos).mpr hmulDiff
    have hxPos : 0 < x.toNat := by
      by_cases hx0 : x.toNat = 0
      · rw [hx0, Nat.zero_mul, hyRawEq] at hdiv1
        unfold q at *; omega
      · omega
    unfold distModQ
    rw [hx'0]
    have hmin : min ((0 + q - x.toNat % q) % q) ((x.toNat + q - 0 % q) % q) ≤
        (0 + q - x.toNat % q) % q := Nat.min_le_left _ _
    have hmodX : (0 + q - x.toNat % q) % q = q - x.toNat := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega)]
    exact Nat.le_trans hmin (hmodX ▸ hdiffLe)

theorem compress_decompress_bound_1 (x : UInt16) (hx : x.toNat < q) :
    distModQ (decompressD 1 (compressD 1 x)).toNat x.toNat ≤ 832 :=
  compress_decompress_bound 1 (by decide) (by decide) x hx

theorem compress_decompress_bound_4 (x : UInt16) (hx : x.toNat < q) :
    distModQ (decompressD 4 (compressD 4 x)).toNat x.toNat ≤ 104 :=
  compress_decompress_bound 4 (by decide) (by decide) x hx

theorem compress_decompress_bound_10 (x : UInt16) (hx : x.toNat < q) :
    distModQ (decompressD 10 (compressD 10 x)).toNat x.toNat ≤ 2 :=
  compress_decompress_bound 10 (by decide) (by decide) x hx

/-! ## FIPS 203 Byte / Key / Ciphertext Sizes & Implicit Rejection -/

theorem byteEncode_size (d : Nat) (f : Poly256) : (byteEncode d f).size = 32 * d := by
  unfold byteEncode
  cases h0 : (d == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, ByteArray.size, Array.size_ofFn]
  · have hd : d = 0 := beq_iff_eq.mp h0
    subst hd
    rfl

theorem byteDecode_size (d : Nat) (bs : ByteArray) : (byteDecode d bs).size = 256 := by
  unfold byteDecode; exact Array.size_ofFn

theorem kPkeKeyGen_sizes (d : ByteArray) :
    (kPkeKeyGen d).1.size = 1184 ∧ (kPkeKeyGen d).2.size = 1152 := by
  unfold kPkeKeyGen
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [ByteArray.size_append, byteEncode_size, ByteArray.size_extract, sha3_512_size]
    decide
  · simp only [ByteArray.size_append, byteEncode_size]

theorem kPkeEncrypt_size (ekPke m r : ByteArray) :
    (kPkeEncrypt ekPke m r).size = 1088 := by
  unfold kPkeEncrypt
  dsimp only
  simp only [ByteArray.size_append, byteEncode_size]

theorem kPkeDecrypt_size (dkPke c : ByteArray) :
    (kPkeDecrypt dkPke c).size = 32 := by
  unfold kPkeDecrypt
  dsimp only
  exact byteEncode_size 1 _

/-- FIPS 203 ML-KEM-768 key sizes: `|ek| = 1184` bytes and `|dk| = 2400` bytes (for 32B `z`). -/
theorem mlKem768KeyGen_sizes (d z : ByteArray) (hz : z.size = 32) :
    (mlKem768KeyGen d z).1.size = 1184 ∧ (mlKem768KeyGen d z).2.size = 2400 := by
  unfold mlKem768KeyGen
  have hk := kPkeKeyGen_sizes d
  dsimp only
  refine ⟨hk.1, ?_⟩
  simp only [ByteArray.size_append, sha3_256_size, hk.1, hk.2, hz]

/-- FIPS 203 ML-KEM-768 encapsulation output sizes: `|K| = 32` bytes and `|c| = 1088` bytes. -/
theorem mlKem768Encaps_sizes (ek m : ByteArray) :
    (mlKem768Encaps ek m).1.size = 32 ∧ (mlKem768Encaps ek m).2.size = 1088 := by
  unfold mlKem768Encaps
  dsimp only
  refine ⟨?_, kPkeEncrypt_size _ _ _⟩
  rw [ByteArray.size_extract, sha3_512_size]
  decide

/-- FIPS 203 ML-KEM-768 decapsulation always outputs a 32-byte shared secret. -/
theorem mlKem768Decaps_size (dk c : ByteArray) :
    (mlKem768Decaps dk c).size = 32 := by
  unfold mlKem768Decaps
  dsimp only
  split
  · rw [ByteArray.size_extract, sha3_512_size]; decide
  · exact shake256_size _ 32

/-- Fujisaki-Okamoto IND-CCA2 implicit rejection for ML-KEM-768 (FIPS 203 §7.3):
whenever re-encryption `c' = K-PKE.Encrypt(ekPKE, m', r')` disagrees with `c`,
`mlKem768Decaps dk c` returns `J(z || c) = SHAKE256(z || c, 32)`. -/
theorem mlKem768Decaps_implicit_reject (dk c : ByteArray)
    (hne :
      let dkPke := dk.extract 0 1152
      let ekPke := dk.extract 1152 2336
      let h := dk.extract 2336 2368
      let m' := kPkeDecrypt dkPke c
      let r' := (sha3_512 (m' ++ h)).extract 32 64
      c ≠ kPkeEncrypt ekPke m' r') :
    mlKem768Decaps dk c = shake256 (dk.extract 2368 2400 ++ c) 32 := by
  unfold mlKem768Decaps
  dsimp only
  have hdataNe :
      c.data ≠ (kPkeEncrypt (dk.extract 1152 2336) (kPkeDecrypt (dk.extract 0 1152) c)
        ((sha3_512 (kPkeDecrypt (dk.extract 0 1152) c ++ dk.extract 2336 2368)).extract
          32 64)).data :=
    fun hd => hne (ByteArray.ext hd)
  have hfalse :
      (c.data == (kPkeEncrypt (dk.extract 1152 2336) (kPkeDecrypt (dk.extract 0 1152) c)
        ((sha3_512 (kPkeDecrypt (dk.extract 0 1152) c ++ dk.extract 2336 2368)).extract
          32 64)).data) = false :=
    beq_false_of_ne hdataNe
  rw [hfalse, ite_eq_right (by decide : false ≠ true)]

end IxMP.Lattice.MlKem
