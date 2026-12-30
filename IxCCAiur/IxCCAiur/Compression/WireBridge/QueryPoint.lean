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
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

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


/-! ## One finalized bucket -/

/-- **The head of `finalizeBuckets`, in the field model.** An accepted finalization of a bucket
of height `h` at the query point `x` (the coset shift times `genH` to the reversed remaining
bits) puts first a bucket of height `h` whose reduced opening is `ro₀ / (ζ - x) + ro₁ / (ζ' - x)`,
plus `ro₂ / (z₀ - x)` under pinning, with `ζ - x`, `ζ' - x` (and `z₀ - x` under pinning) nonzero,
followed by the accepted finalization of the other buckets. -/
theorem finalizeBuckets_cons_spec (b : Bucket) (brest : BucketList) (info : HeightInfo)
    (irest : HeightInfoList) (curBits : BitList) (prevH logBlowup : Nat) (zeta : ExtGl)
    (pinning : Nat) (z0 : ExtGl)
    (h : (finalizeBuckets (.cons b brest) (.cons info irest) curBits prevH logBlowup zeta pinning
      z0).ok ≠ 0) :
    ∃ (rb : RollBucket),
      (finalizeBuckets (.cons b brest) (.cons info irest) curBits prevH logBlowup zeta pinning
        z0).rollBuckets =
        .cons rb (finalizeBuckets brest irest (bitListDrop (prevH - b.height) curBits) b.height
          logBlowup zeta pinning z0).rollBuckets ∧
      (finalizeBuckets brest irest (bitListDrop (prevH - b.height) curBits) b.height logBlowup zeta
        pinning z0).ok ≠ 0 ∧
      rb.height = b.height ∧
      toF3 zeta - Fp3Model.embed ((glMul glCosetShift (glExpByBits info.genH
        (bitListRevOnto (bitListDrop (prevH - b.height) curBits) .nil)) : Nat) : ZP) ≠ 0 ∧
      toF3 info.zetaNext - Fp3Model.embed ((glMul glCosetShift (glExpByBits info.genH
        (bitListRevOnto (bitListDrop (prevH - b.height) curBits) .nil)) : Nat) : ZP) ≠ 0 ∧
      (pinning = 1 → toF3 z0 - Fp3Model.embed ((glMul glCosetShift (glExpByBits info.genH
        (bitListRevOnto (bitListDrop (prevH - b.height) curBits) .nil)) : Nat) : ZP) ≠ 0) ∧
      toF3 rb.ro =
        (toF3 zeta - Fp3Model.embed ((glMul glCosetShift (glExpByBits info.genH
          (bitListRevOnto (bitListDrop (prevH - b.height) curBits) .nil)) : Nat) : ZP))⁻¹ *
            toF3 b.ro0 +
        (toF3 info.zetaNext - Fp3Model.embed ((glMul glCosetShift (glExpByBits info.genH
          (bitListRevOnto (bitListDrop (prevH - b.height) curBits) .nil)) : Nat) : ZP))⁻¹ *
            toF3 b.ro1 +
        (if pinning = 1 then
          (toF3 z0 - Fp3Model.embed ((glMul glCosetShift (glExpByBits info.genH
            (bitListRevOnto (bitListDrop (prevH - b.height) curBits) .nil)) : Nat) : ZP))⁻¹ *
              toF3 b.ro2
        else 0) := by
  generalize hx : glMul glCosetShift (glExpByBits info.genH
    (bitListRevOnto (bitListDrop (prevH - b.height) curBits) .nil)) = x
  have hsub : ∀ e : ExtGl, toF3 (extSub e (extOfBase x)) = toF3 e - Fp3Model.embed (x : ZP) :=
    fun e => by rw [toF3_extSub, toF3_extOfBase]
  have hnz : ∀ e : ExtGl, extIsZero (extSub e (extOfBase x)) ≠ 1 →
      toF3 e - Fp3Model.embed (x : ZP) ≠ 0 := fun e he h0 =>
    he ((toF3_eq_zero_iff _).mp (by rw [hsub]; exact h0))
  generalize htl : finalizeBuckets brest irest (bitListDrop (prevH - b.height) curBits) b.height
    logBlowup zeta pinning z0 = tl
  unfold finalizeBuckets at h ⊢
  dsimp only at h ⊢
  rw [hx, htl] at h ⊢
  by_cases hbad : (extIsZero (extSub zeta (extOfBase x)) == 1 ||
      extIsZero (extSub info.zetaNext (extOfBase x)) == 1 ||
      (pinning == 1 && extIsZero (extSub z0 (extOfBase x)) == 1)) = true
  · rw [ite_eq_left hbad] at h; exact absurd rfl h
  rw [ite_eq_right hbad] at h ⊢
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, not_or, not_and] at hbad
  obtain ⟨⟨h0, h1⟩, h2⟩ := hbad
  have htail : tl.ok ≠ 0 := by
    intro hz
    apply h
    simp [hz]
  refine ⟨_, rfl, htail, rfl, hnz _ h0, hnz _ h1, fun hp => hnz _ (h2 hp), ?_⟩
  dsimp only
  by_cases hp : pinning = 1
  · simp only [hp, beq_self_eq_true, ↓reduceIte, toF3_extAdd, toF3_extMul, toF3_extInvDirect,
      hsub]
  · have hp' : (pinning == 1) = false := beq_false_of_ne hp
    simp only [hp, hp', Bool.false_eq_true, ↓reduceIte, toF3_extAdd, toF3_extMul,
      toF3_extInvDirect, hsub, add_zero]

end WireBridge
