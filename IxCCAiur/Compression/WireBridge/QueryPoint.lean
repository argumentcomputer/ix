import IxCCAiur.Compression.WireBridge.ReducedOpenings
import IxCCAiur.Compression.WireBridge.Pins

/-! # The query point of a height, mirror against CertiFRI (`WireBridge.QueryPoint`)

`finalizeBuckets` walks the buckets tallest first, dropping from the query's index bits the
levels between consecutive heights, and evaluates the bucket of height `h` at
`7 · g_h ^ rev(bits)`. From the bits of `index` over a first domain of `2 ^ n` points, the bits
left at height `h` are those of `index >>> (n - h)` (`bitListDrop_bitsOfNat`), and the point is
CertiFRI's `cosetPoint n (n - h) (index >>> (n - h))` (`cast_queryPoint`).
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open CertiFri CertiFri.Fri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire CertiFri.P3.Encoding

theorem bitListDrop_bitsOfNat : ∀ (k n idx : Nat), k ≤ n →
    bitListDrop k (bitsOfNat n idx) = bitsOfNat (n - k) (idx >>> k)
  | 0, n, idx, _ => by simp [bitListDrop]
  | k + 1, n + 1, idx, h => by
    simp only [bitsOfNat, bitListDrop]
    rw [bitListDrop_bitsOfNat k n (idx / 2) (by omega), show n + 1 - (k + 1) = n - k by omega,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ',
      Nat.mul_comm]

/-- **The mirror's query point at height `h` is CertiFRI's coset point of level `n - h`.** -/
theorem cast_queryPoint (n h idx : Nat) (hh : h ≤ n) (hn : n ≤ 32) :
    ((glMul glCosetShift (glExpByBits (glTwoAdicGen h)
        (bitListRevOnto (bitsOfNat h (idx >>> (n - h))) .nil)) : Nat) : ZP) =
      Goldilocks.toZMod (TwoAdicOps.cosetShift (F := Goldilocks) *
        domainPoint (F := Goldilocks) n (n - h) (idx >>> (n - h))) := by
  rw [cast_glMul, cast_glExpByBits_rev h h _ (by omega), Goldilocks.toZMod_mul,
    toZMod_cosetShift, toZMod_domainPoint n (n - h) _ (by omega) hn,
    show n - (n - h) = h by omega]
  rfl

/-- The model of CertiFRI's coset point. -/
theorem toModel_cosetPoint (n j idx : Nat) :
    GoldilocksExt3.toModel (cosetPoint (F := Goldilocks) (EF := GoldilocksExt3) n j idx) =
      Fp3Model.embed (Goldilocks.toZMod (TwoAdicOps.cosetShift (F := Goldilocks) *
        domainPoint (F := Goldilocks) n j idx)) :=
  toModel_embed _

end WireBridge
