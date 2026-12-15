import IxMP.Field.Goldilocks

/-!
# Certified Goldilocks Quintic Extension `Fp5` (`IxMP.Field.Fp5`)

Unboxed 5-limb extension field `𝔽_{p^5} = 𝔽_p[X] / (X^5 - 3)` over the Goldilocks prime
`p = 2^64 - 2^32 + 1`.

- `mul`, `sqr`, `norm`, and `inv` accumulate 160-bit `(lo, hi, ov)` sums across products and reduce
  once per limb via `Goldilocks.reduce160`, with `X^5 = 3` handled in the 160-bit accumulator.
- `frobenius` applies the Frobenius endomorphism `φ(x) = x^p` via the precomputed 5th root of
  unity `w = 3^((p - 1) / 5) mod p = 1041288259238279555` (certified via `checkPow16`).
- `inv` computes `a⁻¹ = N(a)⁻¹ · φ(a)φ²(a)φ³(a)φ⁴(a)` where `N(a) ∈ 𝔽_p`.
-/

set_option autoImplicit false

namespace IxMP.Field

/-- Unboxed 5-limb element `c0 + c1·X + c2·X² + c3·X³ + c4·X⁴ ∈ 𝔽_p[X]/(X^5 - 3)`. -/
structure Fp5 where
  c0 : Goldilocks
  c1 : Goldilocks
  c2 : Goldilocks
  c3 : Goldilocks
  c4 : Goldilocks
  deriving DecidableEq, Repr, BEq

namespace Fp5

open Goldilocks

/-- Every limb is canonical (`< p`). -/
def Canonical (a : Fp5) : Prop :=
  a.c0.Canonical ∧ a.c1.Canonical ∧ a.c2.Canonical ∧ a.c3.Canonical ∧ a.c4.Canonical

/-- Canonicalize all 5 limbs into `[0, p)`. -/
@[inline] def canonicalize (a : Fp5) : Fp5 :=
  ⟨a.c0.canonicalize, a.c1.canonicalize, a.c2.canonicalize, a.c3.canonicalize, a.c4.canonicalize⟩

/-- Semantic 5-tuple of residues in `[0, p)`. -/
def toTuple (a : Fp5) : Nat × Nat × Nat × Nat × Nat :=
  (a.c0.toNat, a.c1.toNat, a.c2.toNat, a.c3.toNat, a.c4.toNat)

/-- Nonzero predicate modulo `p`. -/
def IsNonZero (a : Fp5) : Prop :=
  a.c0.toNat ≠ 0 ∨ a.c1.toNat ≠ 0 ∨ a.c2.toNat ≠ 0 ∨ a.c3.toNat ≠ 0 ∨ a.c4.toNat ≠ 0

@[inline] def zero : Fp5 :=
  ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

@[inline] def one : Fp5 :=
  ⟨Goldilocks.one, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

@[inline] def ofBase (x : Goldilocks) : Fp5 :=
  ⟨x.canonicalize, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

/-- Multiply a Goldilocks element by `3` (two additions, zero multiplies). -/
@[inline] def mul3 (x : Goldilocks) : Goldilocks :=
  Goldilocks.add x (Goldilocks.add x x)

/-- Addition in `Fp5`. -/
@[inline] def add (a b : Fp5) : Fp5 :=
  ⟨Goldilocks.add a.c0 b.c0, Goldilocks.add a.c1 b.c1, Goldilocks.add a.c2 b.c2,
   Goldilocks.add a.c3 b.c3, Goldilocks.add a.c4 b.c4⟩

/-- Subtraction in `Fp5`. -/
@[inline] def sub (a b : Fp5) : Fp5 :=
  ⟨Goldilocks.sub a.c0 b.c0, Goldilocks.sub a.c1 b.c1, Goldilocks.sub a.c2 b.c2,
   Goldilocks.sub a.c3 b.c3, Goldilocks.sub a.c4 b.c4⟩

/-- Negation in `Fp5`. -/
@[inline] def neg (a : Fp5) : Fp5 :=
  ⟨Goldilocks.neg a.c0, Goldilocks.neg a.c1, Goldilocks.neg a.c2,
   Goldilocks.neg a.c3, Goldilocks.neg a.c4⟩

/-- Scalar multiplication by `s ∈ 𝔽_p`. -/
@[inline] def mulBase (s : Goldilocks) (a : Fp5) : Fp5 :=
  ⟨Goldilocks.mul s a.c0, Goldilocks.mul s a.c1, Goldilocks.mul s a.c2,
   Goldilocks.mul s a.c3, Goldilocks.mul s a.c4⟩

/-- Multiply by `X` modulo `X^5 - 3`: `(c0, c1, c2, c3, c4) ↦ (3·c4, c0, c1, c2, c3)`. -/
@[inline] def mulX (a : Fp5) : Fp5 :=
  ⟨mul3 a.c4, a.c0.canonicalize, a.c1.canonicalize, a.c2.canonicalize, a.c3.canonicalize⟩

/-- Unboxed 160-bit unsigned accumulator `lo + hi * 2^64 + ov * 2^128` for lazy Goldilocks
reduction across multi-product sums. -/
private structure Acc160 where
  lo : UInt64
  hi : UInt64
  ov : UInt64

/-- Exact 64×64→128 product lifted into a 160-bit accumulator (`ov = 0`). -/
@[inline] private def mul160 (a b : UInt64) : Acc160 :=
  let hiP := IxMP.Word.mulWideHi a b
  let loP := IxMP.Word.mulWideLo a b
  ⟨loP, hiP, 0⟩

/-- Add two 160-bit accumulators with hardware carry propagation (`add` + `adc` + `adc`). -/
@[inline] private def add160 (a b : Acc160) : Acc160 :=
  let lo := IxMP.Word.addCarryLo a.lo b.lo 0
  let c0 := IxMP.Word.addCarryOut a.lo b.lo 0
  let hi := IxMP.Word.addCarryLo a.hi b.hi c0
  let c1 := IxMP.Word.addCarryOut a.hi b.hi c0
  let ov := IxMP.Word.addCarryLo a.ov b.ov c1
  ⟨lo, hi, ov⟩

/-- Multiply-accumulate `acc + a * b` into a 160-bit accumulator. -/
@[inline] private def mulAdd160 (acc : Acc160) (a b : UInt64) : Acc160 :=
  let hiP := IxMP.Word.mulWideHi a b
  let loP := IxMP.Word.mulWideLo a b
  let lo := IxMP.Word.addCarryLo acc.lo loP 0
  let c0 := IxMP.Word.addCarryOut acc.lo loP 0
  let hi := IxMP.Word.addCarryLo acc.hi hiP c0
  let c1 := IxMP.Word.addCarryOut acc.hi hiP c0
  let ov := IxMP.Word.addCarryLo acc.ov 0 c1
  ⟨lo, hi, ov⟩

/-- Double a 160-bit accumulator (`2 * a`). -/
@[inline] private def dbl160 (a : Acc160) : Acc160 :=
  add160 a a

/-- Multiply a 160-bit accumulator by `3` via two 160-bit additions. -/
@[inline] private def mul3_160 (a : Acc160) : Acc160 :=
  add160 a (add160 a a)

/-- Reduce a 160-bit accumulator modulo the Goldilocks prime. -/
@[inline] private def reduceAcc160 (x : Acc160) : Goldilocks :=
  Goldilocks.reduce160 x.lo x.hi x.ov

/-- `c0` limb of `a * b` in `Fp5`, shared by `mul`, `norm`, and `inv`. -/
@[inline] private def mulC0 (a b : Fp5) : Goldilocks :=
  let w0 := mul160 a.c1.val b.c4.val
  let w1 := mulAdd160 w0 a.c2.val b.c3.val
  let w2 := mulAdd160 w1 a.c3.val b.c2.val
  let w3 := mulAdd160 w2 a.c4.val b.c1.val
  reduceAcc160 (add160 (mul160 a.c0.val b.c0.val) (mul3_160 w3))

/-- Multiplication in `𝔽_p[X] / (X^5 - 3)` using lazy 160-bit accumulators (5 reductions). -/
def mul (a b : Fp5) : Fp5 :=
  let d0 := mulC0 a b
  let u1 := mulAdd160 (mul160 a.c0.val b.c1.val) a.c1.val b.c0.val
  let w1 := mulAdd160 (mulAdd160 (mul160 a.c2.val b.c4.val) a.c3.val b.c3.val) a.c4.val b.c2.val
  let d1 := reduceAcc160 (add160 u1 (mul3_160 w1))
  let u2 := mulAdd160 (mulAdd160 (mul160 a.c0.val b.c2.val) a.c1.val b.c1.val) a.c2.val b.c0.val
  let w2 := mulAdd160 (mul160 a.c3.val b.c4.val) a.c4.val b.c3.val
  let d2 := reduceAcc160 (add160 u2 (mul3_160 w2))
  let u3 := mulAdd160
    (mulAdd160 (mulAdd160 (mul160 a.c0.val b.c3.val) a.c1.val b.c2.val) a.c2.val b.c1.val)
    a.c3.val b.c0.val
  let d3 := reduceAcc160 (add160 u3 (mul3_160 (mul160 a.c4.val b.c4.val)))
  let u4 := mulAdd160
    (mulAdd160
      (mulAdd160 (mulAdd160 (mul160 a.c0.val b.c4.val) a.c1.val b.c3.val) a.c2.val b.c2.val)
      a.c3.val b.c1.val)
    a.c4.val b.c0.val
  let d4 := reduceAcc160 u4
  ⟨d0, d1, d2, d3, d4⟩

/-- Dedicated squaring in `Fp5` (15 base multiplies, 5 lazy 160-bit reductions). -/
def sqr (a : Fp5) : Fp5 :=
  let d0 := reduceAcc160 (add160 (mul160 a.c0.val a.c0.val)
    (mul3_160 (dbl160 (mulAdd160 (mul160 a.c1.val a.c4.val) a.c2.val a.c3.val))))
  let d1 := reduceAcc160 (add160 (dbl160 (mul160 a.c0.val a.c1.val))
    (mul3_160 (mulAdd160 (dbl160 (mul160 a.c2.val a.c4.val)) a.c3.val a.c3.val)))
  let d2 := reduceAcc160 (add160 (mulAdd160 (dbl160 (mul160 a.c0.val a.c2.val)) a.c1.val a.c1.val)
    (mul3_160 (dbl160 (mul160 a.c3.val a.c4.val))))
  let d3 := reduceAcc160 (add160
    (dbl160 (mulAdd160 (mul160 a.c0.val a.c3.val) a.c1.val a.c2.val))
    (mul3_160 (mul160 a.c4.val a.c4.val)))
  let d4 := reduceAcc160 (mulAdd160
    (dbl160 (mulAdd160 (mul160 a.c0.val a.c4.val) a.c1.val a.c3.val))
    a.c2.val a.c2.val)
  ⟨d0, d1, d2, d3, d4⟩

/-- Primitive 5th root of unity `w = 3^((p - 1) / 5) mod p = 1041288259238279555`,
constructed from 32-bit halves so no `Nat` literal reaches `2^63`. -/
@[inline] def W1 : Goldilocks := ⟨((242443815 : UInt64) <<< 32) ||| 2695805315⟩
@[inline] def W2 : Goldilocks := ⟨((3683572864 : UInt64) <<< 32) ||| 767603302⟩
@[inline] def W3 : Goldilocks := ⟨((49264066 : UInt64) <<< 32) ||| 2800964161⟩
@[inline] def W4 : Goldilocks := ⟨((319686548 : UInt64) <<< 32) ||| 2325561814⟩

/-- Frobenius endomorphism `φ(x) = x^p` on `𝔽_p[X]/(X^5 - 3)`. -/
@[inline] def frobenius (a : Fp5) : Fp5 :=
  ⟨a.c0.canonicalize, Goldilocks.mul a.c1 W1, Goldilocks.mul a.c2 W2,
   Goldilocks.mul a.c3 W3, Goldilocks.mul a.c4 W4⟩

/-- Twice-iterated Frobenius `φ²(x) = x^(p²)`. -/
@[inline] def frobenius2 (a : Fp5) : Fp5 :=
  ⟨a.c0.canonicalize, Goldilocks.mul a.c1 W2, Goldilocks.mul a.c2 W4,
   Goldilocks.mul a.c3 W1, Goldilocks.mul a.c4 W3⟩

/-- Conjugate product `φ(a) · φ²(a) · φ³(a) · φ⁴(a)` using 2 `Fp5` multiplies. -/
def frobeniusChain (a : Fp5) : Fp5 :=
  let f1 := frobenius a
  let f2 := frobenius f1
  let p12 := mul f1 f2
  mul p12 (frobenius2 p12)

/-- Norm `N(a) ∈ 𝔽_p` (`c0` coefficient of `a · frobeniusChain a`, whose other 4 limbs vanish). -/
def norm (a : Fp5) : Goldilocks :=
  mulC0 a (frobeniusChain a)

/-- Frobenius-based multiplicative inverse in `Fp5`. Returns `0` for `0`. -/
def inv (a : Fp5) : Fp5 :=
  let t := frobeniusChain a
  mulBase (Goldilocks.inv (mulC0 a t)) t

/-- Binary exponentiation `a ^ e` in `Fp5`. -/
def powLoop (acc base : Fp5) : Nat → Fp5
  | 0 => acc
  | e + 1 =>
    let e' := e + 1
    let acc' := if e' % 2 = 1 then mul acc base else acc
    powLoop acc' (sqr base) (e' / 2)
termination_by e => e

def pow (a : Fp5) (e : Nat) : Fp5 := powLoop one a e

instance : Zero Fp5 := ⟨zero⟩
instance : One Fp5 := ⟨one⟩
instance : Add Fp5 := ⟨add⟩
instance : Sub Fp5 := ⟨sub⟩
instance : Neg Fp5 := ⟨neg⟩
instance : Mul Fp5 := ⟨mul⟩
instance : Pow Fp5 Nat := ⟨pow⟩

/-! ## Basic Component & Canonical Lemmas -/

theorem w1_toNat : W1.toNat = 1041288259238279555 := by decide
theorem w2_toNat : W2.toNat = 15820824984080659046 := by decide
theorem w3_toNat : W3.toNat = 211587555138949697 := by decide
theorem w4_toNat : W4.toNat = 1373043270956696022 := by decide

theorem canonical_zero : zero.Canonical := by
  unfold zero Canonical; dsimp only
  exact ⟨Goldilocks.canonical_zero, Goldilocks.canonical_zero, Goldilocks.canonical_zero,
   Goldilocks.canonical_zero, Goldilocks.canonical_zero⟩

theorem canonical_one : one.Canonical := by
  unfold one Canonical; dsimp only
  exact ⟨Goldilocks.canonical_one, Goldilocks.canonical_zero, Goldilocks.canonical_zero,
   Goldilocks.canonical_zero, Goldilocks.canonical_zero⟩

theorem canonical_canonicalize (a : Fp5) : (canonicalize a).Canonical := by
  unfold canonicalize Canonical; dsimp only
  exact ⟨Goldilocks.canonical_canonicalize a.c0, Goldilocks.canonical_canonicalize a.c1,
   Goldilocks.canonical_canonicalize a.c2, Goldilocks.canonical_canonicalize a.c3,
   Goldilocks.canonical_canonicalize a.c4⟩

theorem canonical_ofBase (x : Goldilocks) : (ofBase x).Canonical := by
  unfold ofBase Canonical; dsimp only
  exact ⟨Goldilocks.canonical_canonicalize x, Goldilocks.canonical_zero, Goldilocks.canonical_zero,
   Goldilocks.canonical_zero, Goldilocks.canonical_zero⟩

theorem canonical_add (a b : Fp5) : (add a b).Canonical := by
  unfold add Canonical; dsimp only
  exact ⟨Goldilocks.canonical_add a.c0 b.c0, Goldilocks.canonical_add a.c1 b.c1,
   Goldilocks.canonical_add a.c2 b.c2, Goldilocks.canonical_add a.c3 b.c3,
   Goldilocks.canonical_add a.c4 b.c4⟩

theorem canonical_sub (a b : Fp5) : (sub a b).Canonical := by
  unfold sub Canonical; dsimp only
  exact ⟨Goldilocks.canonical_sub a.c0 b.c0, Goldilocks.canonical_sub a.c1 b.c1,
   Goldilocks.canonical_sub a.c2 b.c2, Goldilocks.canonical_sub a.c3 b.c3,
   Goldilocks.canonical_sub a.c4 b.c4⟩

theorem canonical_neg (a : Fp5) : (neg a).Canonical := by
  unfold neg Canonical; dsimp only
  exact ⟨Goldilocks.canonical_neg a.c0, Goldilocks.canonical_neg a.c1,
   Goldilocks.canonical_neg a.c2, Goldilocks.canonical_neg a.c3, Goldilocks.canonical_neg a.c4⟩

theorem canonical_mulBase (s : Goldilocks) (a : Fp5) : (mulBase s a).Canonical := by
  unfold mulBase Canonical; dsimp only
  exact ⟨Goldilocks.canonical_mul s a.c0, Goldilocks.canonical_mul s a.c1,
   Goldilocks.canonical_mul s a.c2, Goldilocks.canonical_mul s a.c3,
   Goldilocks.canonical_mul s a.c4⟩

theorem canonical_mulX (a : Fp5) : (mulX a).Canonical := by
  unfold mulX mul3 Canonical; dsimp only
  refine ⟨?_, Goldilocks.canonical_canonicalize a.c0,
    Goldilocks.canonical_canonicalize a.c1, Goldilocks.canonical_canonicalize a.c2,
    Goldilocks.canonical_canonicalize a.c3⟩
  apply Goldilocks.canonical_add

theorem canonical_mul (a b : Fp5) : (mul a b).Canonical := by
  unfold mul mulC0 reduceAcc160 Canonical; dsimp only
  exact ⟨Goldilocks.reduce160_canonical _ _ _, Goldilocks.reduce160_canonical _ _ _,
    Goldilocks.reduce160_canonical _ _ _, Goldilocks.reduce160_canonical _ _ _,
    Goldilocks.reduce160_canonical _ _ _⟩

theorem canonical_sqr (a : Fp5) : (sqr a).Canonical := by
  unfold sqr reduceAcc160 Canonical; dsimp only
  exact ⟨Goldilocks.reduce160_canonical _ _ _, Goldilocks.reduce160_canonical _ _ _,
    Goldilocks.reduce160_canonical _ _ _, Goldilocks.reduce160_canonical _ _ _,
    Goldilocks.reduce160_canonical _ _ _⟩

theorem canonical_frobenius (a : Fp5) : (frobenius a).Canonical := by
  unfold frobenius Canonical; dsimp only
  exact ⟨Goldilocks.canonical_canonicalize a.c0, Goldilocks.canonical_mul a.c1 W1,
   Goldilocks.canonical_mul a.c2 W2, Goldilocks.canonical_mul a.c3 W3,
   Goldilocks.canonical_mul a.c4 W4⟩

theorem canonical_frobenius2 (a : Fp5) : (frobenius2 a).Canonical := by
  unfold frobenius2 Canonical; dsimp only
  exact ⟨Goldilocks.canonical_canonicalize a.c0, Goldilocks.canonical_mul a.c1 W2,
   Goldilocks.canonical_mul a.c2 W4, Goldilocks.canonical_mul a.c3 W1,
   Goldilocks.canonical_mul a.c4 W3⟩

theorem canonical_norm (a : Fp5) : (norm a).Canonical := by
  unfold norm mulC0 reduceAcc160; dsimp only
  exact Goldilocks.reduce160_canonical _ _ _

theorem canonical_inv (a : Fp5) : (inv a).Canonical := by
  unfold inv; dsimp only; apply canonical_mulBase

theorem ext_of_toNat {a b : Fp5} (ha : a.Canonical) (hb : b.Canonical)
    (h0 : a.c0.toNat = b.c0.toNat) (h1 : a.c1.toNat = b.c1.toNat) (h2 : a.c2.toNat = b.c2.toNat)
    (h3 : a.c3.toNat = b.c3.toNat) (h4 : a.c4.toNat = b.c4.toNat) : a = b := by
  cases a; cases b
  congr 1
  · exact eq_of_toNat_eq ha.1 hb.1 h0
  · exact eq_of_toNat_eq ha.2.1 hb.2.1 h1
  · exact eq_of_toNat_eq ha.2.2.1 hb.2.2.1 h2
  · exact eq_of_toNat_eq ha.2.2.2.1 hb.2.2.2.1 h3
  · exact eq_of_toNat_eq ha.2.2.2.2 hb.2.2.2.2 h4

theorem toNat_mul3 (x : Goldilocks) : (mul3 x).toNat = (3 * x.toNat) % modulus := by
  unfold mul3
  rw [Goldilocks.toNat_add, Goldilocks.toNat_add, Nat.add_mod_mod,
    show x.toNat + (x.toNat + x.toNat) = 3 * x.toNat by omega]

theorem canonical_mul3 (x : Goldilocks) : (mul3 x).Canonical := by
  unfold mul3; exact Goldilocks.canonical_add x (Goldilocks.add x x)

theorem mul3_eq_mul (x : Goldilocks) : mul3 x = Goldilocks.mul ⟨3⟩ x := by
  apply eq_of_toNat_eq (canonical_mul3 x) (Goldilocks.canonical_mul ⟨3⟩ x)
  rw [toNat_mul3, Goldilocks.toNat_mul]; rfl

theorem mul3_add (x y : Goldilocks) :
    mul3 (Goldilocks.add x y) = Goldilocks.add (mul3 x) (mul3 y) := by
  rw [mul3_eq_mul, mul3_eq_mul, mul3_eq_mul, Goldilocks.mul_add]

theorem mul3_mul (s x : Goldilocks) :
    mul3 (Goldilocks.mul s x) = Goldilocks.mul s (mul3 x) := by
  rw [mul3_eq_mul, mul3_eq_mul, ← Goldilocks.mul_assoc, Goldilocks.mul_comm ⟨3⟩ s,
    Goldilocks.mul_assoc]

/-! ## Modular Congruence Helpers & Component Multiplication Specs -/

private theorem modEq_add {x1 y1 x2 y2 : Nat}
    (h1 : x1 % modulus = y1 % modulus) (h2 : x2 % modulus = y2 % modulus) :
    (x1 + x2) % modulus = (y1 + y2) % modulus := by
  rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

private theorem modEq_mul {x1 y1 x2 y2 : Nat}
    (h1 : x1 % modulus = y1 % modulus) (h2 : x2 % modulus = y2 % modulus) :
    (x1 * x2) % modulus = (y1 * y2) % modulus := by
  rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

private theorem modEq_add2 (a b : Nat) :
    (a % modulus + b % modulus) % modulus = (a + b) % modulus :=
  (Nat.add_mod a b modulus).symm

private theorem modEq_val_mul (x y : Goldilocks) :
    (x.val.toNat * y.val.toNat) % modulus = (x.toNat * y.toNat) % modulus :=
  Nat.mul_mod x.val.toNat y.val.toNat modulus

private def Acc160.val (x : Acc160) : Nat :=
  x.lo.toNat + x.hi.toNat * 2 ^ 64 + x.ov.toNat * 2 ^ 128

private theorem Acc160.ov_lt_of_val_lt {x : Acc160} {k : Nat} (h : x.val < k * 2 ^ 128) :
    x.ov.toNat < k :=
  Nat.not_le.mp fun hge =>
    Nat.lt_irrefl _ (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.mul_le_mul_right (2 ^ 128) hge) (Nat.le_add_left _ _)) h)

private theorem combine160 {r0 r1 c0 c1 a0 a1 a2 b0 b1 b2 B B2 : Nat}
    (h0 : r0 + c0 * B = a0 + b0)
    (h1 : r1 * B + c1 * B2 = a1 * B + b1 * B + c0 * B) :
    r0 + r1 * B + (a2 * B2 + b2 * B2 + c1 * B2) =
      a0 + a1 * B + a2 * B2 + (b0 + b1 * B + b2 * B2) := by
  calc r0 + r1 * B + (a2 * B2 + b2 * B2 + c1 * B2)
    _ = r0 + (r1 * B + c1 * B2) + (a2 * B2 + b2 * B2) := by
        rw [Nat.add_comm (a2 * B2 + b2 * B2) (c1 * B2), ← Nat.add_assoc (r0 + r1 * B),
          Nat.add_assoc r0 (r1 * B) (c1 * B2)]
    _ = (r0 + c0 * B) + (a1 * B + b1 * B) + (a2 * B2 + b2 * B2) := by
        rw [h1, Nat.add_comm (a1 * B + b1 * B) (c0 * B), ← Nat.add_assoc r0]
    _ = (a0 + b0) + (a1 * B + b1 * B) + (a2 * B2 + b2 * B2) := by rw [h0]
    _ = a0 + a1 * B + a2 * B2 + (b0 + b1 * B + b2 * B2) := by
        rw [Nat.add_add_add_comm a0 b0 (a1 * B) (b1 * B),
          Nat.add_add_add_comm (a0 + a1 * B) (b0 + b1 * B) (a2 * B2) (b2 * B2)]

private theorem mul160_spec (a b : UInt64) :
    (mul160 a b).val = a.toNat * b.toNat ∧ (mul160 a b).val < 1 * 2 ^ 128 := by
  have hv : (mul160 a b).val = a.toNat * b.toNat := by
    unfold mul160 Acc160.val; dsimp only
    rw [UInt64.toNat_zero, Nat.zero_mul, Nat.add_zero]
    exact IxMP.Word.mulWide_spec a b
  refine ⟨hv, ?_⟩
  rw [hv, Nat.one_mul, show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]
  exact Nat.mul_lt_mul_of_lt_of_lt (UInt64.toNat_lt a) (UInt64.toNat_lt b)

private theorem add160_val (a b : Acc160) (hov : a.ov.toNat + b.ov.toNat + 1 < 2 ^ 64) :
    (add160 a b).val = a.val + b.val := by
  unfold add160 Acc160.val
  dsimp only
  have h0 := IxMP.Word.addCarry_spec a.lo b.lo 0
  rw [show IxMP.Spec.carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at h0
  have hc0 := IxMP.Word.addCarryOut_le_one a.lo b.lo 0
  have h1 := IxMP.Word.addCarry_spec a.hi b.hi (IxMP.Word.addCarryOut a.lo b.lo 0)
  rw [IxMP.Spec.carryOf_of_le_one hc0] at h1
  have hc1 := IxMP.Word.addCarryOut_le_one a.hi b.hi (IxMP.Word.addCarryOut a.lo b.lo 0)
  have h2spec := IxMP.Word.addCarry_spec a.ov b.ov
    (IxMP.Word.addCarryOut a.hi b.hi (IxMP.Word.addCarryOut a.lo b.lo 0))
  rw [IxMP.Spec.carryOf_of_le_one hc1] at h2spec
  have h2c0 : (IxMP.Word.addCarryOut a.ov b.ov
      (IxMP.Word.addCarryOut a.hi b.hi (IxMP.Word.addCarryOut a.lo b.lo 0))).toNat = 0 := by
    have hlt : a.ov.toNat + b.ov.toNat +
        (IxMP.Word.addCarryOut a.hi b.hi (IxMP.Word.addCarryOut a.lo b.lo 0)).toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hc1 _) hov
    cases hq : (IxMP.Word.addCarryOut a.ov b.ov
        (IxMP.Word.addCarryOut a.hi b.hi (IxMP.Word.addCarryOut a.lo b.lo 0))).toNat with
    | zero => rfl
    | succ k =>
      exfalso
      rw [hq, Nat.succ_mul] at h2spec
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_add_left (2 ^ 64) (k * 2 ^ 64))
          (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h2spec))) hlt)
  rw [h2c0, Nat.zero_mul, Nat.add_zero] at h2spec
  rw [h2spec]
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := rfl
  have hmul1 :
      (IxMP.Word.addCarryLo a.hi b.hi (IxMP.Word.addCarryOut a.lo b.lo 0)).toNat * 2 ^ 64 +
      (IxMP.Word.addCarryOut a.hi b.hi (IxMP.Word.addCarryOut a.lo b.lo 0)).toNat * 2 ^ 128 =
      a.hi.toNat * 2 ^ 64 + b.hi.toNat * 2 ^ 64 +
      (IxMP.Word.addCarryOut a.lo b.lo 0).toNat * 2 ^ 64 := by
    have h1' := congrArg (· * 2 ^ 64) h1
    simp only [Nat.add_mul] at h1'
    rw [Nat.mul_assoc, ← h128] at h1'
    exact h1'
  simp only [Nat.add_mul]
  exact combine160 h0 hmul1

private theorem add160_spec {a b : Acc160} {ka kb : Nat}
    (ha : a.val < ka * 2 ^ 128) (hb : b.val < kb * 2 ^ 128) (hkB : ka + kb < 2 ^ 64) :
    (add160 a b).val = a.val + b.val ∧ (add160 a b).val < (ka + kb) * 2 ^ 128 := by
  have hoa := Acc160.ov_lt_of_val_lt ha
  have hob := Acc160.ov_lt_of_val_lt hb
  have hov : a.ov.toNat + b.ov.toNat + 1 < 2 ^ 64 := by
    rw [Nat.add_right_comm]
    exact Nat.lt_trans (Nat.add_lt_add_of_le_of_lt (Nat.succ_le_of_lt hoa) hob) hkB
  have hv := add160_val a b hov
  refine ⟨hv, ?_⟩
  rw [hv, Nat.add_mul]
  exact Nat.add_lt_add ha hb

private theorem mulAdd160_spec {acc : Acc160} {k : Nat}
    (hk : acc.val < k * 2 ^ 128) (hkB : k + 1 < 2 ^ 64) (a b : UInt64) :
    (mulAdd160 acc a b).val = acc.val + a.toNat * b.toNat ∧
    (mulAdd160 acc a b).val < (k + 1) * 2 ^ 128 := by
  have hdef : mulAdd160 acc a b = add160 acc (mul160 a b) := rfl
  have ⟨hmv, hmlt⟩ := mul160_spec a b
  have ⟨hv, hlt⟩ := add160_spec hk hmlt hkB
  rw [hdef, hv, hmv]
  exact ⟨rfl, by rw [← hmv, ← hv]; exact hlt⟩

private theorem dbl160_spec {a : Acc160} {k : Nat}
    (ha : a.val < k * 2 ^ 128) (hkB : k + k < 2 ^ 64) :
    (dbl160 a).val = 2 * a.val ∧ (dbl160 a).val < (2 * k) * 2 ^ 128 := by
  have ⟨hv, hlt⟩ := add160_spec ha ha hkB
  unfold dbl160
  rw [hv, ← Nat.two_mul] at hlt ⊢
  rw [← Nat.two_mul] at hlt
  exact ⟨rfl, hlt⟩

private theorem mul3_160_spec {a : Acc160} {k : Nat}
    (ha : a.val < k * 2 ^ 128) (hkB : k + (k + k) < 2 ^ 64) :
    (mul3_160 a).val = 3 * a.val ∧ (mul3_160 a).val < (3 * k) * 2 ^ 128 := by
  have hk2 : k + k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ k) hkB
  have ⟨hv2, hlt2⟩ := add160_spec ha ha hk2
  have ⟨hv3, hlt3⟩ := add160_spec ha hlt2 hkB
  unfold mul3_160
  rw [hv3, hv2] at hlt3 ⊢
  have h3a : a.val + (a.val + a.val) = 3 * a.val := by
    rw [show (3 : Nat) = 1 + 2 from rfl, Nat.add_mul, Nat.one_mul, Nat.two_mul]
  have h3k : k + (k + k) = 3 * k := by
    rw [show (3 : Nat) = 1 + 2 from rfl, Nat.add_mul, Nat.one_mul, Nat.two_mul]
  rw [h3a] at hlt3 ⊢
  rw [h3k] at hlt3
  exact ⟨rfl, hlt3⟩

private theorem reduceAcc160_toNat {x : Acc160} {k : Nat}
    (hx : x.val < k * 2 ^ 128) (hk : k ≤ 2 ^ 32 - 1) :
    (reduceAcc160 x).toNat = x.val % modulus :=
  Goldilocks.reduce160_toNat x.lo x.hi x.ov
    (Nat.lt_of_lt_of_le (Acc160.ov_lt_of_val_lt hx) hk)

private theorem modEq_c0 {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Nat}
    (h0 : x0 % modulus = y0 % modulus) (h1 : x1 % modulus = y1 % modulus)
    (h2 : x2 % modulus = y2 % modulus) (h3 : x3 % modulus = y3 % modulus)
    (h4 : x4 % modulus = y4 % modulus) :
    (x0 + 3 * ((x1 + x2) + (x3 + x4))) % modulus =
      (y0 + 3 * ((y1 + y2) + (y3 + y4))) % modulus :=
  modEq_add h0 (modEq_mul rfl (modEq_add (modEq_add h1 h2) (modEq_add h3 h4)))

private theorem modEq_c1 {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Nat}
    (h0 : x0 % modulus = y0 % modulus) (h1 : x1 % modulus = y1 % modulus)
    (h2 : x2 % modulus = y2 % modulus) (h3 : x3 % modulus = y3 % modulus)
    (h4 : x4 % modulus = y4 % modulus) :
    ((x0 + x1) + 3 * ((x2 + x3) + x4)) % modulus =
      ((y0 + y1) + 3 * ((y2 + y3) + y4)) % modulus :=
  modEq_add (modEq_add h0 h1) (modEq_mul rfl (modEq_add (modEq_add h2 h3) h4))

private theorem modEq_c2 {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Nat}
    (h0 : x0 % modulus = y0 % modulus) (h1 : x1 % modulus = y1 % modulus)
    (h2 : x2 % modulus = y2 % modulus) (h3 : x3 % modulus = y3 % modulus)
    (h4 : x4 % modulus = y4 % modulus) :
    (((x0 + x1) + x2) + 3 * (x3 + x4)) % modulus =
      (((y0 + y1) + y2) + 3 * (y3 + y4)) % modulus :=
  modEq_add (modEq_add (modEq_add h0 h1) h2) (modEq_mul rfl (modEq_add h3 h4))

private theorem modEq_c3 {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Nat}
    (h0 : x0 % modulus = y0 % modulus) (h1 : x1 % modulus = y1 % modulus)
    (h2 : x2 % modulus = y2 % modulus) (h3 : x3 % modulus = y3 % modulus)
    (h4 : x4 % modulus = y4 % modulus) :
    (((x0 + x1) + (x2 + x3)) + 3 * x4) % modulus =
      (((y0 + y1) + (y2 + y3)) + 3 * y4) % modulus :=
  modEq_add (modEq_add (modEq_add h0 h1) (modEq_add h2 h3)) (modEq_mul rfl h4)

private theorem modEq_c4 {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Nat}
    (h0 : x0 % modulus = y0 % modulus) (h1 : x1 % modulus = y1 % modulus)
    (h2 : x2 % modulus = y2 % modulus) (h3 : x3 % modulus = y3 % modulus)
    (h4 : x4 % modulus = y4 % modulus) :
    (((x0 + x1) + (x2 + x3)) + x4) % modulus =
      (((y0 + y1) + (y2 + y3)) + y4) % modulus :=
  modEq_add (modEq_add (modEq_add h0 h1) (modEq_add h2 h3)) h4

private theorem toNat_mul_c0 (a b : Fp5) :
    (mul a b).c0.toNat =
      (a.c0.toNat * b.c0.toNat +
        3 * ((a.c1.toNat * b.c4.toNat + a.c2.toNat * b.c3.toNat) +
             (a.c3.toNat * b.c2.toNat + a.c4.toNat * b.c1.toNat))) % modulus := by
  unfold mul mulC0; dsimp only
  have ⟨hw0, hlt0⟩ := mul160_spec a.c1.val b.c4.val
  have ⟨hw1, hlt1⟩ := mulAdd160_spec hlt0 (by decide) a.c2.val b.c3.val
  have ⟨hw2, hlt2⟩ := mulAdd160_spec hlt1 (by decide) a.c3.val b.c2.val
  have ⟨hw3, hlt3⟩ := mulAdd160_spec hlt2 (by decide) a.c4.val b.c1.val
  have ⟨hm3, hltm3⟩ := mul3_160_spec hlt3 (by decide)
  have ⟨hp0, hltp0⟩ := mul160_spec a.c0.val b.c0.val
  have ⟨hsum, hltS⟩ := add160_spec hltp0 hltm3 (by decide)
  rw [reduceAcc160_toNat hltS (by decide), hsum, hp0, hm3, hw3, hw2, hw1, hw0,
    Nat.add_assoc (a.c1.val.toNat * b.c4.val.toNat + a.c2.val.toNat * b.c3.val.toNat)]
  exact modEq_c0 (modEq_val_mul _ _) (modEq_val_mul _ _) (modEq_val_mul _ _)
    (modEq_val_mul _ _) (modEq_val_mul _ _)

private theorem toNat_mul_c1 (a b : Fp5) :
    (mul a b).c1.toNat =
      ((a.c0.toNat * b.c1.toNat + a.c1.toNat * b.c0.toNat) +
        3 * ((a.c2.toNat * b.c4.toNat + a.c3.toNat * b.c3.toNat) +
             a.c4.toNat * b.c2.toNat)) % modulus := by
  unfold mul; dsimp only
  have ⟨hu0, hltu0⟩ := mul160_spec a.c0.val b.c1.val
  have ⟨hu1, hltu1⟩ := mulAdd160_spec hltu0 (by decide) a.c1.val b.c0.val
  have ⟨hw0, hltw0⟩ := mul160_spec a.c2.val b.c4.val
  have ⟨hw1, hltw1⟩ := mulAdd160_spec hltw0 (by decide) a.c3.val b.c3.val
  have ⟨hw2, hltw2⟩ := mulAdd160_spec hltw1 (by decide) a.c4.val b.c2.val
  have ⟨hm3, hltm3⟩ := mul3_160_spec hltw2 (by decide)
  have ⟨hsum, hltS⟩ := add160_spec hltu1 hltm3 (by decide)
  rw [reduceAcc160_toNat hltS (by decide), hsum, hu1, hu0, hm3, hw2, hw1, hw0]
  exact modEq_c1 (modEq_val_mul _ _) (modEq_val_mul _ _) (modEq_val_mul _ _)
    (modEq_val_mul _ _) (modEq_val_mul _ _)

private theorem toNat_mul_c2 (a b : Fp5) :
    (mul a b).c2.toNat =
      (((a.c0.toNat * b.c2.toNat + a.c1.toNat * b.c1.toNat) + a.c2.toNat * b.c0.toNat) +
        3 * (a.c3.toNat * b.c4.toNat + a.c4.toNat * b.c3.toNat)) % modulus := by
  unfold mul; dsimp only
  have ⟨hu0, hltu0⟩ := mul160_spec a.c0.val b.c2.val
  have ⟨hu1, hltu1⟩ := mulAdd160_spec hltu0 (by decide) a.c1.val b.c1.val
  have ⟨hu2, hltu2⟩ := mulAdd160_spec hltu1 (by decide) a.c2.val b.c0.val
  have ⟨hw0, hltw0⟩ := mul160_spec a.c3.val b.c4.val
  have ⟨hw1, hltw1⟩ := mulAdd160_spec hltw0 (by decide) a.c4.val b.c3.val
  have ⟨hm3, hltm3⟩ := mul3_160_spec hltw1 (by decide)
  have ⟨hsum, hltS⟩ := add160_spec hltu2 hltm3 (by decide)
  rw [reduceAcc160_toNat hltS (by decide), hsum, hu2, hu1, hu0, hm3, hw1, hw0]
  exact modEq_c2 (modEq_val_mul _ _) (modEq_val_mul _ _) (modEq_val_mul _ _)
    (modEq_val_mul _ _) (modEq_val_mul _ _)

private theorem toNat_mul_c3 (a b : Fp5) :
    (mul a b).c3.toNat =
      (((a.c0.toNat * b.c3.toNat + a.c1.toNat * b.c2.toNat) +
        (a.c2.toNat * b.c1.toNat + a.c3.toNat * b.c0.toNat)) +
        3 * (a.c4.toNat * b.c4.toNat)) % modulus := by
  unfold mul; dsimp only
  have ⟨hu0, hltu0⟩ := mul160_spec a.c0.val b.c3.val
  have ⟨hu1, hltu1⟩ := mulAdd160_spec hltu0 (by decide) a.c1.val b.c2.val
  have ⟨hu2, hltu2⟩ := mulAdd160_spec hltu1 (by decide) a.c2.val b.c1.val
  have ⟨hu3, hltu3⟩ := mulAdd160_spec hltu2 (by decide) a.c3.val b.c0.val
  have ⟨hw0, hltw0⟩ := mul160_spec a.c4.val b.c4.val
  have ⟨hm3, hltm3⟩ := mul3_160_spec hltw0 (by decide)
  have ⟨hsum, hltS⟩ := add160_spec hltu3 hltm3 (by decide)
  rw [reduceAcc160_toNat hltS (by decide), hsum, hu3, hu2, hu1, hu0, hm3, hw0,
    Nat.add_assoc (a.c0.val.toNat * b.c3.val.toNat + a.c1.val.toNat * b.c2.val.toNat)]
  exact modEq_c3 (modEq_val_mul _ _) (modEq_val_mul _ _) (modEq_val_mul _ _)
    (modEq_val_mul _ _) (modEq_val_mul _ _)

private theorem toNat_mul_c4 (a b : Fp5) :
    (mul a b).c4.toNat =
      (((a.c0.toNat * b.c4.toNat + a.c1.toNat * b.c3.toNat) +
        (a.c2.toNat * b.c2.toNat + a.c3.toNat * b.c1.toNat)) +
        a.c4.toNat * b.c0.toNat) % modulus := by
  unfold mul; dsimp only
  have ⟨hu0, hltu0⟩ := mul160_spec a.c0.val b.c4.val
  have ⟨hu1, hltu1⟩ := mulAdd160_spec hltu0 (by decide) a.c1.val b.c3.val
  have ⟨hu2, hltu2⟩ := mulAdd160_spec hltu1 (by decide) a.c2.val b.c2.val
  have ⟨hu3, hltu3⟩ := mulAdd160_spec hltu2 (by decide) a.c3.val b.c1.val
  have ⟨hu4, hltu4⟩ := mulAdd160_spec hltu3 (by decide) a.c4.val b.c0.val
  rw [reduceAcc160_toNat hltu4 (by decide), hu4, hu3, hu2, hu1, hu0,
    Nat.add_assoc (a.c0.val.toNat * b.c4.val.toNat + a.c1.val.toNat * b.c3.val.toNat)]
  exact modEq_c4 (modEq_val_mul _ _) (modEq_val_mul _ _) (modEq_val_mul _ _)
    (modEq_val_mul _ _) (modEq_val_mul _ _)

/-! ## Ring Laws via `Goldilocks` Component Algebra -/

theorem add_comm (a b : Fp5) : add a b = add b a := by
  unfold add; simp only [Goldilocks.add_comm]

theorem add_assoc (a b c : Fp5) : add (add a b) c = add a (add b c) := by
  unfold add; simp only [Goldilocks.add_assoc]

theorem zero_add (a : Fp5) : add zero a = canonicalize a := by
  unfold add zero canonicalize; dsimp only; simp only [Goldilocks.zero_add]

theorem add_zero (a : Fp5) : add a zero = canonicalize a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : Fp5) : add a (neg a) = zero := by
  unfold add neg zero; dsimp only; simp only [Goldilocks.add_neg_cancel]

theorem sub_eq_add_neg (a b : Fp5) : sub a b = add a (neg b) := by
  unfold sub add neg; dsimp only; simp only [Goldilocks.sub_eq_add_neg]

theorem mulBase_add (s : Goldilocks) (a b : Fp5) :
    mulBase s (add a b) = add (mulBase s a) (mulBase s b) := by
  unfold mulBase add; dsimp only; simp only [Goldilocks.mul_add]

theorem add_mulBase (s t : Goldilocks) (a : Fp5) :
    mulBase (Goldilocks.add s t) a = add (mulBase s a) (mulBase t a) := by
  unfold mulBase add; dsimp only; simp only [Goldilocks.add_mul]

theorem mulBase_mulBase (s t : Goldilocks) (a : Fp5) :
    mulBase s (mulBase t a) = mulBase (Goldilocks.mul s t) a := by
  unfold mulBase; simp only [Goldilocks.mul_assoc]

theorem mulBase_zero (a : Fp5) : mulBase Goldilocks.zero a = zero := by
  unfold mulBase zero; simp only [Goldilocks.zero_mul]

theorem mulBase_one (a : Fp5) : mulBase Goldilocks.one a = canonicalize a := by
  unfold mulBase canonicalize; simp only [Goldilocks.one_mul]

theorem mulX_add (a b : Fp5) : mulX (add a b) = add (mulX a) (mulX b) := by
  apply ext_of_toNat (canonical_mulX (add a b)) (canonical_add (mulX a) (mulX b))
  · unfold mulX add; dsimp only; rw [mul3_add]
  · unfold mulX add; dsimp only; rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_add,
      Goldilocks.toNat_add, Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize]
  · unfold mulX add; dsimp only; rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_add,
      Goldilocks.toNat_add, Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize]
  · unfold mulX add; dsimp only; rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_add,
      Goldilocks.toNat_add, Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize]
  · unfold mulX add; dsimp only; rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_add,
      Goldilocks.toNat_add, Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize]

theorem mulX_mulBase (s : Goldilocks) (a : Fp5) :
    mulX (mulBase s a) = mulBase s (mulX a) := by
  apply ext_of_toNat (canonical_mulX (mulBase s a)) (canonical_mulBase s (mulX a))
  · unfold mulX mulBase; dsimp only; rw [mul3_mul]
  · unfold mulX mulBase; dsimp only; rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul,
      Goldilocks.toNat_mul, Goldilocks.toNat_canonicalize]
  · unfold mulX mulBase; dsimp only; rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul,
      Goldilocks.toNat_mul, Goldilocks.toNat_canonicalize]
  · unfold mulX mulBase; dsimp only; rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul,
      Goldilocks.toNat_mul, Goldilocks.toNat_canonicalize]
  · unfold mulX mulBase; dsimp only; rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul,
      Goldilocks.toNat_mul, Goldilocks.toNat_canonicalize]

theorem mul_comm (a b : Fp5) : mul a b = mul b a := by
  have hm : ∀ u v : Nat, u * v = v * u := Nat.mul_comm
  apply ext_of_toNat (canonical_mul a b) (canonical_mul b a)
  · rw [toNat_mul_c0, toNat_mul_c0]
    rw [hm a.c0.toNat b.c0.toNat, hm a.c1.toNat b.c4.toNat, hm a.c2.toNat b.c3.toNat,
      hm a.c3.toNat b.c2.toNat, hm a.c4.toNat b.c1.toNat]
    congr 1; omega
  · rw [toNat_mul_c1, toNat_mul_c1]
    rw [hm a.c0.toNat b.c1.toNat, hm a.c1.toNat b.c0.toNat, hm a.c2.toNat b.c4.toNat,
      hm a.c3.toNat b.c3.toNat, hm a.c4.toNat b.c2.toNat]
    congr 1; omega
  · rw [toNat_mul_c2, toNat_mul_c2]
    rw [hm a.c0.toNat b.c2.toNat, hm a.c1.toNat b.c1.toNat, hm a.c2.toNat b.c0.toNat,
      hm a.c3.toNat b.c4.toNat, hm a.c4.toNat b.c3.toNat]
    congr 1; omega
  · rw [toNat_mul_c3, toNat_mul_c3]
    rw [hm a.c0.toNat b.c3.toNat, hm a.c1.toNat b.c2.toNat, hm a.c2.toNat b.c1.toNat,
      hm a.c3.toNat b.c0.toNat, hm a.c4.toNat b.c4.toNat]
    congr 1; omega
  · rw [toNat_mul_c4, toNat_mul_c4]
    rw [hm a.c0.toNat b.c4.toNat, hm a.c1.toNat b.c3.toNat, hm a.c2.toNat b.c2.toNat,
      hm a.c3.toNat b.c1.toNat, hm a.c4.toNat b.c0.toNat]
    congr 1; omega

theorem sqr_eq_mul (a : Fp5) : sqr a = mul a a := by
  have hm : ∀ u v : Nat, u * v = v * u := Nat.mul_comm
  apply ext_of_toNat (canonical_sqr a) (canonical_mul a a)
  · rw [toNat_mul_c0]; unfold sqr; dsimp only
    have ⟨hp0, hltp0⟩ := mul160_spec a.c0.val a.c0.val
    have ⟨hw0, hltw0⟩ := mul160_spec a.c1.val a.c4.val
    have ⟨hw1, hltw1⟩ := mulAdd160_spec hltw0 (by decide) a.c2.val a.c3.val
    have ⟨hd, hltd⟩ := dbl160_spec hltw1 (by decide)
    have ⟨hm3, hltm3⟩ := mul3_160_spec hltd (by decide)
    have ⟨hsum, hltS⟩ := add160_spec hltp0 hltm3 (by decide)
    rw [reduceAcc160_toNat hltS (by decide), hsum, hp0, hm3, hd, hw1, hw0]
    have hrearr :
        a.c0.val.toNat * a.c0.val.toNat +
          3 * (2 * (a.c1.val.toNat * a.c4.val.toNat + a.c2.val.toNat * a.c3.val.toNat)) =
        a.c0.val.toNat * a.c0.val.toNat +
          3 * ((a.c1.val.toNat * a.c4.val.toNat + a.c2.val.toNat * a.c3.val.toNat) +
               (a.c3.val.toNat * a.c2.val.toNat + a.c4.val.toNat * a.c1.val.toNat)) := by
      rw [hm a.c3.val.toNat a.c2.val.toNat, hm a.c4.val.toNat a.c1.val.toNat]; omega
    rw [hrearr]
    exact modEq_c0 (modEq_val_mul _ _) (modEq_val_mul _ _) (modEq_val_mul _ _)
      (modEq_val_mul _ _) (modEq_val_mul _ _)
  · rw [toNat_mul_c1]; unfold sqr; dsimp only
    have ⟨hu0, hltu0⟩ := mul160_spec a.c0.val a.c1.val
    have ⟨hdu, hltdu⟩ := dbl160_spec hltu0 (by decide)
    have ⟨hw0, hltw0⟩ := mul160_spec a.c2.val a.c4.val
    have ⟨hdw, hltdw⟩ := dbl160_spec hltw0 (by decide)
    have ⟨hw1, hltw1⟩ := mulAdd160_spec hltdw (by decide) a.c3.val a.c3.val
    have ⟨hm3, hltm3⟩ := mul3_160_spec hltw1 (by decide)
    have ⟨hsum, hltS⟩ := add160_spec hltdu hltm3 (by decide)
    rw [reduceAcc160_toNat hltS (by decide), hsum, hdu, hu0, hm3, hw1, hdw, hw0]
    have hrearr :
        2 * (a.c0.val.toNat * a.c1.val.toNat) +
          3 * (2 * (a.c2.val.toNat * a.c4.val.toNat) + a.c3.val.toNat * a.c3.val.toNat) =
        (a.c0.val.toNat * a.c1.val.toNat + a.c1.val.toNat * a.c0.val.toNat) +
          3 * ((a.c2.val.toNat * a.c4.val.toNat + a.c3.val.toNat * a.c3.val.toNat) +
               a.c4.val.toNat * a.c2.val.toNat) := by
      rw [hm a.c1.val.toNat a.c0.val.toNat, hm a.c4.val.toNat a.c2.val.toNat]; omega
    rw [hrearr]
    exact modEq_c1 (modEq_val_mul _ _) (modEq_val_mul _ _) (modEq_val_mul _ _)
      (modEq_val_mul _ _) (modEq_val_mul _ _)
  · rw [toNat_mul_c2]; unfold sqr; dsimp only
    have ⟨hu0, hltu0⟩ := mul160_spec a.c0.val a.c2.val
    have ⟨hdu, hltdu⟩ := dbl160_spec hltu0 (by decide)
    have ⟨hu1, hltu1⟩ := mulAdd160_spec hltdu (by decide) a.c1.val a.c1.val
    have ⟨hw0, hltw0⟩ := mul160_spec a.c3.val a.c4.val
    have ⟨hdw, hltdw⟩ := dbl160_spec hltw0 (by decide)
    have ⟨hm3, hltm3⟩ := mul3_160_spec hltdw (by decide)
    have ⟨hsum, hltS⟩ := add160_spec hltu1 hltm3 (by decide)
    rw [reduceAcc160_toNat hltS (by decide), hsum, hu1, hdu, hu0, hm3, hdw, hw0]
    have hrearr :
        2 * (a.c0.val.toNat * a.c2.val.toNat) + a.c1.val.toNat * a.c1.val.toNat +
          3 * (2 * (a.c3.val.toNat * a.c4.val.toNat)) =
        ((a.c0.val.toNat * a.c2.val.toNat + a.c1.val.toNat * a.c1.val.toNat) +
          a.c2.val.toNat * a.c0.val.toNat) +
          3 * (a.c3.val.toNat * a.c4.val.toNat + a.c4.val.toNat * a.c3.val.toNat) := by
      rw [hm a.c2.val.toNat a.c0.val.toNat, hm a.c4.val.toNat a.c3.val.toNat]; omega
    rw [hrearr]
    exact modEq_c2 (modEq_val_mul _ _) (modEq_val_mul _ _) (modEq_val_mul _ _)
      (modEq_val_mul _ _) (modEq_val_mul _ _)
  · rw [toNat_mul_c3]; unfold sqr; dsimp only
    have ⟨hu0, hltu0⟩ := mul160_spec a.c0.val a.c3.val
    have ⟨hu1, hltu1⟩ := mulAdd160_spec hltu0 (by decide) a.c1.val a.c2.val
    have ⟨hdu, hltdu⟩ := dbl160_spec hltu1 (by decide)
    have ⟨hw0, hltw0⟩ := mul160_spec a.c4.val a.c4.val
    have ⟨hm3, hltm3⟩ := mul3_160_spec hltw0 (by decide)
    have ⟨hsum, hltS⟩ := add160_spec hltdu hltm3 (by decide)
    rw [reduceAcc160_toNat hltS (by decide), hsum, hdu, hu1, hu0, hm3, hw0]
    have hrearr :
        2 * (a.c0.val.toNat * a.c3.val.toNat + a.c1.val.toNat * a.c2.val.toNat) +
          3 * (a.c4.val.toNat * a.c4.val.toNat) =
        ((a.c0.val.toNat * a.c3.val.toNat + a.c1.val.toNat * a.c2.val.toNat) +
          (a.c2.val.toNat * a.c1.val.toNat + a.c3.val.toNat * a.c0.val.toNat)) +
          3 * (a.c4.val.toNat * a.c4.val.toNat) := by
      rw [hm a.c2.val.toNat a.c1.val.toNat, hm a.c3.val.toNat a.c0.val.toNat]; omega
    rw [hrearr]
    exact modEq_c3 (modEq_val_mul _ _) (modEq_val_mul _ _) (modEq_val_mul _ _)
      (modEq_val_mul _ _) (modEq_val_mul _ _)
  · rw [toNat_mul_c4]; unfold sqr; dsimp only
    have ⟨hu0, hltu0⟩ := mul160_spec a.c0.val a.c4.val
    have ⟨hu1, hltu1⟩ := mulAdd160_spec hltu0 (by decide) a.c1.val a.c3.val
    have ⟨hdu, hltdu⟩ := dbl160_spec hltu1 (by decide)
    have ⟨hu2, hltu2⟩ := mulAdd160_spec hltdu (by decide) a.c2.val a.c2.val
    rw [reduceAcc160_toNat hltu2 (by decide), hu2, hdu, hu1, hu0]
    have hrearr :
        2 * (a.c0.val.toNat * a.c4.val.toNat + a.c1.val.toNat * a.c3.val.toNat) +
          a.c2.val.toNat * a.c2.val.toNat =
        ((a.c0.val.toNat * a.c4.val.toNat + a.c1.val.toNat * a.c3.val.toNat) +
          (a.c2.val.toNat * a.c2.val.toNat + a.c3.val.toNat * a.c1.val.toNat)) +
          a.c4.val.toNat * a.c0.val.toNat := by
      rw [hm a.c3.val.toNat a.c1.val.toNat, hm a.c4.val.toNat a.c0.val.toNat]; omega
    rw [hrearr]
    exact modEq_c4 (modEq_val_mul _ _) (modEq_val_mul _ _) (modEq_val_mul _ _)
      (modEq_val_mul _ _) (modEq_val_mul _ _)

theorem zero_mul (a : Fp5) : mul zero a = zero := by
  apply ext_of_toNat (canonical_mul zero a) canonical_zero
  · rw [toNat_mul_c0]; unfold zero; dsimp only; simp only [Goldilocks.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.mul_zero, Nat.zero_mod]
  · rw [toNat_mul_c1]; unfold zero; dsimp only; simp only [Goldilocks.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.mul_zero, Nat.zero_mod]
  · rw [toNat_mul_c2]; unfold zero; dsimp only; simp only [Goldilocks.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.mul_zero, Nat.zero_mod]
  · rw [toNat_mul_c3]; unfold zero; dsimp only; simp only [Goldilocks.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.mul_zero, Nat.zero_mod]
  · rw [toNat_mul_c4]; unfold zero; dsimp only; simp only [Goldilocks.toNat_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_mod]

theorem mul_zero (a : Fp5) : mul a zero = zero := by rw [mul_comm, zero_mul]

theorem ofBase_mul (s : Goldilocks) (b : Fp5) : mul (ofBase s) b = mulBase s b := by
  apply ext_of_toNat (canonical_mul (ofBase s) b) (canonical_mulBase s b)
  · rw [toNat_mul_c0]; unfold ofBase mulBase; dsimp only
    simp only [Goldilocks.toNat_canonicalize, Goldilocks.toNat_zero, Goldilocks.toNat_mul,
      Nat.zero_mul, Nat.add_zero, Nat.mul_zero]
  · rw [toNat_mul_c1]; unfold ofBase mulBase; dsimp only
    simp only [Goldilocks.toNat_canonicalize, Goldilocks.toNat_zero, Goldilocks.toNat_mul,
      Nat.zero_mul, Nat.add_zero, Nat.mul_zero]
  · rw [toNat_mul_c2]; unfold ofBase mulBase; dsimp only
    simp only [Goldilocks.toNat_canonicalize, Goldilocks.toNat_zero, Goldilocks.toNat_mul,
      Nat.zero_mul, Nat.add_zero, Nat.mul_zero]
  · rw [toNat_mul_c3]; unfold ofBase mulBase; dsimp only
    simp only [Goldilocks.toNat_canonicalize, Goldilocks.toNat_zero, Goldilocks.toNat_mul,
      Nat.zero_mul, Nat.add_zero, Nat.mul_zero]
  · rw [toNat_mul_c4]; unfold ofBase mulBase; dsimp only
    simp only [Goldilocks.toNat_canonicalize, Goldilocks.toNat_zero, Goldilocks.toNat_mul,
      Nat.zero_mul, Nat.add_zero]

theorem one_mul (a : Fp5) : mul one a = canonicalize a := by
  have h1 : one = ofBase Goldilocks.one := by
    apply ext_of_toNat canonical_one (canonical_ofBase Goldilocks.one)
    · unfold one ofBase; dsimp only; rw [Goldilocks.toNat_canonicalize]
    · rfl
    · rfl
    · rfl
    · rfl
  rw [h1, ofBase_mul, mulBase_one]

theorem mul_one (a : Fp5) : mul a one = canonicalize a := by rw [mul_comm, one_mul]

theorem mulX_mul (a b : Fp5) : mul (mulX a) b = mulX (mul a b) := by
  apply ext_of_toNat (canonical_mul (mulX a) b) (canonical_mulX (mul a b))
  · rw [toNat_mul_c0]; unfold mulX; dsimp only
    simp only [Goldilocks.toNat_canonicalize]
    rw [toNat_mul3, toNat_mul3, toNat_mul_c4]
    rw [Nat.mul_mod_mod, modEq_c0 (Nat.mod_mul_mod _ _ _) rfl rfl rfl rfl]
    congr 1; simp only [Nat.mul_add, Nat.mul_assoc]; omega
  · rw [toNat_mul_c1]; unfold mulX; dsimp only
    simp only [Goldilocks.toNat_canonicalize]
    rw [toNat_mul_c0, toNat_mul3]
    rw [modEq_c1 (Nat.mod_mul_mod _ _ _) rfl rfl rfl rfl]
    congr 1; simp only [Nat.mul_add, Nat.mul_assoc]; omega
  · rw [toNat_mul_c2]; unfold mulX; dsimp only
    simp only [Goldilocks.toNat_canonicalize]
    rw [toNat_mul_c1, toNat_mul3]
    rw [modEq_c2 (Nat.mod_mul_mod _ _ _) rfl rfl rfl rfl]
    congr 1; simp only [Nat.mul_add, Nat.mul_assoc]; omega
  · rw [toNat_mul_c3]; unfold mulX; dsimp only
    simp only [Goldilocks.toNat_canonicalize]
    rw [toNat_mul_c2, toNat_mul3]
    rw [modEq_c3 (Nat.mod_mul_mod _ _ _) rfl rfl rfl rfl]
    congr 1; simp only [Nat.mul_add, Nat.mul_assoc]; omega
  · rw [toNat_mul_c4]; unfold mulX; dsimp only
    simp only [Goldilocks.toNat_canonicalize]
    rw [toNat_mul_c3, toNat_mul3]
    rw [modEq_c4 (Nat.mod_mul_mod _ _ _) rfl rfl rfl rfl]
    congr 1; simp only [Nat.mul_assoc]; omega

theorem add_mul (a b c : Fp5) : mul (add a b) c = add (mul a c) (mul b c) := by
  apply ext_of_toNat (canonical_mul (add a b) c) (canonical_add (mul a c) (mul b c))
  · rw [toNat_mul_c0]; unfold add; dsimp only
    rw [Goldilocks.toNat_add, Goldilocks.toNat_add, Goldilocks.toNat_add,
      Goldilocks.toNat_add, Goldilocks.toNat_add, Goldilocks.toNat_add,
      toNat_mul_c0, toNat_mul_c0, modEq_add2]
    rw [modEq_c0 (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)
      (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)]
    congr 1; simp only [Nat.add_mul, Nat.mul_add]; omega
  · rw [toNat_mul_c1]; unfold add; dsimp only
    rw [Goldilocks.toNat_add, Goldilocks.toNat_add, Goldilocks.toNat_add,
      Goldilocks.toNat_add, Goldilocks.toNat_add, Goldilocks.toNat_add,
      toNat_mul_c1, toNat_mul_c1, modEq_add2]
    rw [modEq_c1 (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)
      (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)]
    congr 1; simp only [Nat.add_mul, Nat.mul_add]; omega
  · rw [toNat_mul_c2]; unfold add; dsimp only
    rw [Goldilocks.toNat_add, Goldilocks.toNat_add, Goldilocks.toNat_add,
      Goldilocks.toNat_add, Goldilocks.toNat_add, Goldilocks.toNat_add,
      toNat_mul_c2, toNat_mul_c2, modEq_add2]
    rw [modEq_c2 (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)
      (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)]
    congr 1; simp only [Nat.add_mul, Nat.mul_add]; omega
  · rw [toNat_mul_c3]; unfold add; dsimp only
    rw [Goldilocks.toNat_add, Goldilocks.toNat_add, Goldilocks.toNat_add,
      Goldilocks.toNat_add, Goldilocks.toNat_add, Goldilocks.toNat_add,
      toNat_mul_c3, toNat_mul_c3, modEq_add2]
    rw [modEq_c3 (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)
      (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)]
    congr 1; simp only [Nat.add_mul, Nat.mul_add]; omega
  · rw [toNat_mul_c4]; unfold add; dsimp only
    rw [Goldilocks.toNat_add, Goldilocks.toNat_add, Goldilocks.toNat_add,
      Goldilocks.toNat_add, Goldilocks.toNat_add, Goldilocks.toNat_add,
      toNat_mul_c4, toNat_mul_c4, modEq_add2]
    rw [modEq_c4 (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)
      (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)]
    congr 1; simp only [Nat.add_mul]; omega

theorem mul_add (a b c : Fp5) : mul a (add b c) = add (mul a b) (mul a c) := by
  rw [mul_comm, add_mul, mul_comm b a, mul_comm c a]

theorem mulBase_mul (s : Goldilocks) (a b : Fp5) :
    mul (mulBase s a) b = mulBase s (mul a b) := by
  apply ext_of_toNat (canonical_mul (mulBase s a) b) (canonical_mulBase s (mul a b))
  · rw [toNat_mul_c0]; unfold mulBase; dsimp only
    rw [Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      toNat_mul_c0, Nat.mul_mod_mod]
    rw [modEq_c0 (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)
      (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)]
    congr 1; simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm s.toNat 3]
  · rw [toNat_mul_c1]; unfold mulBase; dsimp only
    rw [Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      toNat_mul_c1, Nat.mul_mod_mod]
    rw [modEq_c1 (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)
      (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)]
    congr 1; simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm s.toNat 3]
  · rw [toNat_mul_c2]; unfold mulBase; dsimp only
    rw [Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      toNat_mul_c2, Nat.mul_mod_mod]
    rw [modEq_c2 (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)
      (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)]
    congr 1; simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm s.toNat 3]
  · rw [toNat_mul_c3]; unfold mulBase; dsimp only
    rw [Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      toNat_mul_c3, Nat.mul_mod_mod]
    rw [modEq_c3 (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)
      (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)]
    congr 1; simp only [Nat.mul_add, Nat.mul_assoc]; rw [Nat.mul_left_comm s.toNat 3]
  · rw [toNat_mul_c4]; unfold mulBase; dsimp only
    rw [Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      toNat_mul_c4, Nat.mul_mod_mod]
    rw [modEq_c4 (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)
      (Nat.mod_mul_mod _ _ _) (Nat.mod_mul_mod _ _ _)]
    congr 1; simp only [Nat.mul_add, Nat.mul_assoc]

theorem mul_canonicalize (a b : Fp5) : mul (canonicalize a) (canonicalize b) = mul a b := by
  apply ext_of_toNat (canonical_mul _ _) (canonical_mul a b)
  · rw [toNat_mul_c0, toNat_mul_c0]; unfold canonicalize; dsimp only; simp only [Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c1, toNat_mul_c1]; unfold canonicalize; dsimp only; simp only [Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c2, toNat_mul_c2]; unfold canonicalize; dsimp only; simp only [Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c3, toNat_mul_c3]; unfold canonicalize; dsimp only; simp only [Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c4, toNat_mul_c4]; unfold canonicalize; dsimp only; simp only [Goldilocks.toNat_canonicalize]

theorem mul_canonicalize_left (a b : Fp5) : mul (canonicalize a) b = mul a b := by
  apply ext_of_toNat (canonical_mul _ _) (canonical_mul a b)
  · rw [toNat_mul_c0, toNat_mul_c0]; unfold canonicalize; dsimp only; simp only [Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c1, toNat_mul_c1]; unfold canonicalize; dsimp only; simp only [Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c2, toNat_mul_c2]; unfold canonicalize; dsimp only; simp only [Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c3, toNat_mul_c3]; unfold canonicalize; dsimp only; simp only [Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c4, toNat_mul_c4]; unfold canonicalize; dsimp only; simp only [Goldilocks.toNat_canonicalize]

theorem mul_canonicalize_right (a b : Fp5) : mul a (canonicalize b) = mul a b := by
  rw [mul_comm, mul_canonicalize_left, mul_comm]

/-! ## Polynomial Ring `𝔽_p[X]` & Quotient Homomorphism `modX5Sub3` -/

private def pCoeff : List Goldilocks → Nat → Nat
  | [], _ => 0
  | c :: _, 0 => c.toNat
  | _ :: cs, i + 1 => pCoeff cs i

private def pEquiv (p q : List Goldilocks) : Prop :=
  ∀ i : Nat, pCoeff p i = pCoeff q i

private def pAdd : List Goldilocks → List Goldilocks → List Goldilocks
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => Goldilocks.add a b :: pAdd ps qs

private def pNeg : List Goldilocks → List Goldilocks
  | [] => []
  | a :: ps => Goldilocks.neg a :: pNeg ps

private def pSub (p q : List Goldilocks) : List Goldilocks := pAdd p (pNeg q)

private def pScale (s : Goldilocks) : List Goldilocks → List Goldilocks
  | [] => []
  | a :: ps => Goldilocks.mul s a :: pScale s ps

private def pShift (p : List Goldilocks) : List Goldilocks := Goldilocks.zero :: p

private def pShiftN : Nat → List Goldilocks → List Goldilocks
  | 0, p => p
  | n + 1, p => pShift (pShiftN n p)

private def pMul : List Goldilocks → List Goldilocks → List Goldilocks
  | [], _ => []
  | c :: cs, q => pAdd (pScale c q) (pShift (pMul cs q))

private def modX5Sub3 : List Goldilocks → Fp5
  | [] => zero
  | c :: cs => add (ofBase c) (mulX (modX5Sub3 cs))

private theorem pCoeff_lt (p : List Goldilocks) (i : Nat) : pCoeff p i < modulus := by
  induction p generalizing i with
  | nil => unfold pCoeff; decide
  | cons c cs ih =>
    cases i with
    | zero => exact Goldilocks.toNat_lt c
    | succ i => exact ih i

private theorem pCoeff_pAdd : ∀ p q i, pCoeff (pAdd p q) i = (pCoeff p i + pCoeff q i) % modulus
  | [], q, i => by
    change pCoeff q i = (0 + pCoeff q i) % modulus
    rw [Nat.zero_add, Nat.mod_eq_of_lt (pCoeff_lt q i)]
  | a :: ps, [], i => by
    change pCoeff (a :: ps) i = (pCoeff (a :: ps) i + 0) % modulus
    rw [Nat.add_zero, Nat.mod_eq_of_lt (pCoeff_lt (a :: ps) i)]
  | a :: ps, b :: qs, 0 => Goldilocks.toNat_add a b
  | _ :: ps, _ :: qs, i + 1 => pCoeff_pAdd ps qs i

private theorem pCoeff_pNeg : ∀ p i, pCoeff (pNeg p) i = (modulus - pCoeff p i) % modulus
  | [], _ => by change 0 = (modulus - 0) % modulus; rw [Nat.sub_zero, Nat.mod_self]
  | a :: _, 0 => Goldilocks.toNat_neg a
  | _ :: ps, i + 1 => pCoeff_pNeg ps i

private theorem pCoeff_pScale : ∀ s p i, pCoeff (pScale s p) i = (s.toNat * pCoeff p i) % modulus
  | _, [], _ => by change 0 = (_ * 0) % modulus; rw [Nat.mul_zero, Nat.zero_mod]
  | s, a :: _, 0 => Goldilocks.toNat_mul s a
  | s, _ :: ps, i + 1 => pCoeff_pScale s ps i

private theorem pCoeff_pShift_zero (p : List Goldilocks) : pCoeff (pShift p) 0 = 0 := rfl
private theorem pCoeff_pShift_succ (p : List Goldilocks) (i : Nat) :
    pCoeff (pShift p) (i + 1) = pCoeff p i := rfl

private theorem pCoeff_pShiftN (n : Nat) (p : List Goldilocks) (i : Nat) :
    pCoeff (pShiftN n p) i = if i < n then 0 else pCoeff p (i - n) := by
  induction n generalizing i with
  | zero => simp [pShiftN]
  | succ n ih =>
    cases i with
    | zero => simp [pShiftN, pShift, pCoeff, Goldilocks.toNat_zero]
    | succ i =>
      rw [pShiftN, pCoeff_pShift_succ, ih i]
      by_cases h : i < n
      · rw [ite_eq_left h, ite_eq_left (by omega : i + 1 < n + 1)]
      · rw [ite_eq_right h, ite_eq_right (by omega : ¬ i + 1 < n + 1), Nat.succ_sub_succ]

private theorem modX5Sub3_canonical (p : List Goldilocks) : (modX5Sub3 p).Canonical := by
  cases p with
  | nil => exact canonical_zero
  | cons _ _ => exact canonical_add _ _

private theorem canonicalize_of_canonical {a : Fp5} (ha : a.Canonical) : canonicalize a = a :=
  ext_of_toNat (canonical_canonicalize a) ha
    (Goldilocks.toNat_canonicalize _) (Goldilocks.toNat_canonicalize _)
    (Goldilocks.toNat_canonicalize _) (Goldilocks.toNat_canonicalize _)
    (Goldilocks.toNat_canonicalize _)

private theorem ofBase_zero : ofBase Goldilocks.zero = zero := by
  apply ext_of_toNat (canonical_ofBase Goldilocks.zero) canonical_zero
  · unfold ofBase zero; dsimp only; rw [Goldilocks.toNat_canonicalize]
  · rfl
  · rfl
  · rfl
  · rfl

private theorem mulX_zero : mulX zero = zero := by
  apply ext_of_toNat (canonical_mulX zero) canonical_zero
  · unfold mulX zero; dsimp only; rw [toNat_mul3, Goldilocks.toNat_zero, Nat.mul_zero, Nat.zero_mod]
  · unfold mulX zero; dsimp only; rw [Goldilocks.toNat_canonicalize]
  · unfold mulX zero; dsimp only; rw [Goldilocks.toNat_canonicalize]
  · unfold mulX zero; dsimp only; rw [Goldilocks.toNat_canonicalize]
  · unfold mulX zero; dsimp only; rw [Goldilocks.toNat_canonicalize]

private theorem modX5Sub3_of_list5 (a : Fp5) :
    modX5Sub3 [a.c0, a.c1, a.c2, a.c3, a.c4] = canonicalize a := by
  apply ext_of_toNat (modX5Sub3_canonical _) (canonical_canonicalize a)
  all_goals
    simp only [modX5Sub3, add, ofBase, mulX, zero, canonicalize,
      Goldilocks.toNat_add, toNat_mul3, Goldilocks.toNat_zero, Goldilocks.toNat_canonicalize,
      Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.zero_add,
      Nat.mod_eq_of_lt (Goldilocks.toNat_lt _)]

private theorem modX5Sub3_pAdd : ∀ p q, modX5Sub3 (pAdd p q) = add (modX5Sub3 p) (modX5Sub3 q)
  | [], q => by
    change modX5Sub3 q = add zero (modX5Sub3 q)
    rw [zero_add, canonicalize_of_canonical (modX5Sub3_canonical q)]
  | a :: ps, [] => by
    change modX5Sub3 (a :: ps) = add (modX5Sub3 (a :: ps)) zero
    rw [add_zero, canonicalize_of_canonical (modX5Sub3_canonical (a :: ps))]
  | a :: ps, b :: qs => by
    unfold pAdd modX5Sub3
    rw [modX5Sub3_pAdd ps qs, mulX_add]
    have hof : ofBase (Goldilocks.add a b) = add (ofBase a) (ofBase b) := by
      apply ext_of_toNat (canonical_ofBase _) (canonical_add _ _)
      · unfold ofBase add; dsimp only
        rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_add, Goldilocks.toNat_add,
          Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize]
      · unfold ofBase add; dsimp only; rw [Goldilocks.toNat_add, Goldilocks.toNat_zero]; rfl
      · unfold ofBase add; dsimp only; rw [Goldilocks.toNat_add, Goldilocks.toNat_zero]; rfl
      · unfold ofBase add; dsimp only; rw [Goldilocks.toNat_add, Goldilocks.toNat_zero]; rfl
      · unfold ofBase add; dsimp only; rw [Goldilocks.toNat_add, Goldilocks.toNat_zero]; rfl
    rw [hof, add_assoc, ← add_assoc (ofBase b), add_comm (ofBase b) (mulX (modX5Sub3 ps)),
      add_assoc (mulX (modX5Sub3 ps)), ← add_assoc]

private theorem modX5Sub3_pScale (s : Goldilocks) :
    ∀ p, modX5Sub3 (pScale s p) = mulBase s (modX5Sub3 p)
  | [] => by
    change zero = mulBase s zero
    apply ext_of_toNat canonical_zero (canonical_mulBase s zero)
    all_goals unfold zero mulBase; dsimp only; rw [Goldilocks.toNat_mul, Goldilocks.toNat_zero, Nat.mul_zero, Nat.zero_mod]
  | c :: cs => by
    unfold pScale modX5Sub3
    rw [modX5Sub3_pScale s cs, mulBase_add, mulX_mulBase]
    have hof : ofBase (Goldilocks.mul s c) = mulBase s (ofBase c) := by
      apply ext_of_toNat (canonical_ofBase _) (canonical_mulBase _ _)
      · unfold ofBase mulBase; dsimp only
        rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
          Goldilocks.toNat_canonicalize]
      · unfold ofBase mulBase; dsimp only; rw [Goldilocks.toNat_mul, Goldilocks.toNat_zero, Nat.mul_zero, Nat.zero_mod]
      · unfold ofBase mulBase; dsimp only; rw [Goldilocks.toNat_mul, Goldilocks.toNat_zero, Nat.mul_zero, Nat.zero_mod]
      · unfold ofBase mulBase; dsimp only; rw [Goldilocks.toNat_mul, Goldilocks.toNat_zero, Nat.mul_zero, Nat.zero_mod]
      · unfold ofBase mulBase; dsimp only; rw [Goldilocks.toNat_mul, Goldilocks.toNat_zero, Nat.mul_zero, Nat.zero_mod]
    rw [hof]

private theorem modX5Sub3_pShift (p : List Goldilocks) :
    modX5Sub3 (pShift p) = mulX (modX5Sub3 p) := by
  change add (ofBase Goldilocks.zero) (mulX (modX5Sub3 p)) = mulX (modX5Sub3 p)
  rw [ofBase_zero, zero_add, canonicalize_of_canonical (canonical_mulX _)]

private theorem modX5Sub3_pMul :
    ∀ p q, modX5Sub3 (pMul p q) = mul (modX5Sub3 p) (modX5Sub3 q)
  | [], q => by change zero = mul zero (modX5Sub3 q); rw [zero_mul]
  | c :: cs, q => by
    change modX5Sub3 (pAdd (pScale c q) (pShift (pMul cs q))) =
      mul (add (ofBase c) (mulX (modX5Sub3 cs))) (modX5Sub3 q)
    rw [modX5Sub3_pAdd, modX5Sub3_pScale, modX5Sub3_pShift, modX5Sub3_pMul cs q,
      add_mul, ofBase_mul, mulX_mul]

private theorem modX5Sub3_zero_of_pZero : ∀ p, (∀ i, pCoeff p i = 0) → modX5Sub3 p = zero
  | [], _ => rfl
  | c :: cs, h => by
    unfold modX5Sub3
    have hc0 : c.toNat = 0 := h 0
    have hcs : modX5Sub3 cs = zero := modX5Sub3_zero_of_pZero cs (fun i => h (i + 1))
    rw [hcs, mulX_zero, add_zero]
    apply ext_of_toNat (canonical_canonicalize _) canonical_zero
    · unfold canonicalize ofBase zero; dsimp only
      rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize, hc0]; rfl
    · unfold canonicalize ofBase zero; dsimp only; rw [Goldilocks.toNat_canonicalize]
    · unfold canonicalize ofBase zero; dsimp only; rw [Goldilocks.toNat_canonicalize]
    · unfold canonicalize ofBase zero; dsimp only; rw [Goldilocks.toNat_canonicalize]
    · unfold canonicalize ofBase zero; dsimp only; rw [Goldilocks.toNat_canonicalize]

private theorem modX5Sub3_congr : ∀ p q, pEquiv p q → modX5Sub3 p = modX5Sub3 q
  | [], q, h => (modX5Sub3_zero_of_pZero q (fun i => (h i).symm)).symm
  | c :: cs, [], h => modX5Sub3_zero_of_pZero (c :: cs) h
  | a :: ps, b :: qs, h => by
    unfold modX5Sub3
    have hab : ofBase a = ofBase b := by
      apply ext_of_toNat (canonical_ofBase a) (canonical_ofBase b)
      · unfold ofBase; dsimp only
        rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize]; exact h 0
      · rfl
      · rfl
      · rfl
      · rfl
    rw [hab, modX5Sub3_congr ps qs (fun i => h (i + 1))]

private theorem pAdd_equiv_congr {p1 p2 q1 q2 : List Goldilocks}
    (hp : pEquiv p1 p2) (hq : pEquiv q1 q2) : pEquiv (pAdd p1 q1) (pAdd p2 q2) := fun i => by
  rw [pCoeff_pAdd, pCoeff_pAdd, hp i, hq i]

private theorem pScale_equiv_congr (s : Goldilocks) {p1 p2 : List Goldilocks}
    (hp : pEquiv p1 p2) : pEquiv (pScale s p1) (pScale s p2) := fun i => by
  rw [pCoeff_pScale, pCoeff_pScale, hp i]

private theorem pShift_equiv_congr {p1 p2 : List Goldilocks}
    (hp : pEquiv p1 p2) : pEquiv (pShift p1) (pShift p2) := fun i => by
  cases i with
  | zero => rfl
  | succ i => exact hp i

private theorem pAdd_assoc_equiv (p q r : List Goldilocks) :
    pEquiv (pAdd (pAdd p q) r) (pAdd p (pAdd q r)) := fun i => by
  rw [pCoeff_pAdd, pCoeff_pAdd, pCoeff_pAdd, pCoeff_pAdd,
    Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem pAdd_comm_equiv (p q : List Goldilocks) :
    pEquiv (pAdd p q) (pAdd q p) := fun i => by
  rw [pCoeff_pAdd, pCoeff_pAdd, Nat.add_comm]

private theorem pScale_pAdd_equiv (s : Goldilocks) (p q : List Goldilocks) :
    pEquiv (pScale s (pAdd p q)) (pAdd (pScale s p) (pScale s q)) := fun i => by
  rw [pCoeff_pScale, pCoeff_pAdd, pCoeff_pAdd, pCoeff_pScale, pCoeff_pScale,
    Nat.mul_mod_mod, modEq_add2, Nat.mul_add]

private theorem pShift_pAdd_equiv (p q : List Goldilocks) :
    pEquiv (pShift (pAdd p q)) (pAdd (pShift p) (pShift q)) := fun i => by
  cases i with
  | zero =>
    rw [pCoeff_pShift_zero, pCoeff_pAdd, pCoeff_pShift_zero, pCoeff_pShift_zero]; rfl
  | succ i =>
    rw [pCoeff_pShift_succ, pCoeff_pAdd, pCoeff_pAdd, pCoeff_pShift_succ, pCoeff_pShift_succ]

private theorem pShift_pScale_equiv (s : Goldilocks) (p : List Goldilocks) :
    pEquiv (pShift (pScale s p)) (pScale s (pShift p)) := fun i => by
  cases i with
  | zero =>
    rw [pCoeff_pShift_zero, pCoeff_pScale, pCoeff_pShift_zero, Nat.mul_zero, Nat.zero_mod]
  | succ i =>
    rw [pCoeff_pShift_succ, pCoeff_pScale, pCoeff_pScale, pCoeff_pShift_succ]

private theorem pMul_add_left_equiv :
    ∀ p q r, pEquiv (pMul (pAdd p q) r) (pAdd (pMul p r) (pMul q r))
  | [], q, r => fun i => by
    change pCoeff (pMul q r) i = pCoeff (pAdd [] (pMul q r)) i
    rfl
  | a :: ps, [], r => fun i => by
    change pCoeff (pMul (a :: ps) r) i = pCoeff (pAdd (pMul (a :: ps) r) []) i
    rw [pCoeff_pAdd]; change pCoeff (pMul (a :: ps) r) i = (pCoeff (pMul (a :: ps) r) i + 0) % modulus
    rw [Nat.add_zero, Nat.mod_eq_of_lt (pCoeff_lt _ _)]
  | a :: ps, b :: qs, r => fun i => by
    change pCoeff (pAdd (pScale (Goldilocks.add a b) r) (pShift (pMul (pAdd ps qs) r))) i =
      pCoeff (pAdd (pAdd (pScale a r) (pShift (pMul ps r)))
                   (pAdd (pScale b r) (pShift (pMul qs r)))) i
    have hsc : pEquiv (pScale (Goldilocks.add a b) r) (pAdd (pScale a r) (pScale b r)) := fun j => by
      rw [pCoeff_pScale, Goldilocks.toNat_add, pCoeff_pAdd, pCoeff_pScale, pCoeff_pScale,
        Nat.mod_mul_mod, modEq_add2, Nat.add_mul]
    have hsh : pEquiv (pShift (pMul (pAdd ps qs) r)) (pAdd (pShift (pMul ps r)) (pShift (pMul qs r))) :=
      fun j => (pShift_equiv_congr (pMul_add_left_equiv ps qs r) j).trans (pShift_pAdd_equiv _ _ j)
    have h1 := pAdd_equiv_congr hsc hsh i
    rw [h1]
    simp only [pCoeff_pAdd]
    rw [modEq_add2, modEq_add2]
    congr 1; omega

private theorem pMul_pScale_left_equiv (s : Goldilocks) :
    ∀ p q, pEquiv (pMul (pScale s p) q) (pScale s (pMul p q))
  | [], q => fun _ => rfl
  | c :: cs, q => fun i => by
    change pCoeff (pAdd (pScale (Goldilocks.mul s c) q) (pShift (pMul (pScale s cs) q))) i =
      pCoeff (pScale s (pAdd (pScale c q) (pShift (pMul cs q)))) i
    have h1 : pEquiv (pScale (Goldilocks.mul s c) q) (pScale s (pScale c q)) := fun j => by
      rw [pCoeff_pScale, Goldilocks.toNat_mul, pCoeff_pScale, pCoeff_pScale,
        Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
    have h2 : pEquiv (pShift (pMul (pScale s cs) q)) (pScale s (pShift (pMul cs q))) := fun j =>
      (pShift_equiv_congr (pMul_pScale_left_equiv s cs q) j).trans (pShift_pScale_equiv s _ j)
    exact (pAdd_equiv_congr h1 h2 i).trans (pScale_pAdd_equiv s _ _ i).symm

private theorem pMul_pShift_left_equiv (p q : List Goldilocks) :
    pEquiv (pMul (pShift p) q) (pShift (pMul p q)) := fun i => by
  change pCoeff (pAdd (pScale Goldilocks.zero q) (pShift (pMul p q))) i =
    pCoeff (pShift (pMul p q)) i
  rw [pCoeff_pAdd, pCoeff_pScale, Goldilocks.toNat_zero, Nat.zero_mul, Nat.zero_mod,
    Nat.zero_add, Nat.mod_eq_of_lt (pCoeff_lt _ _)]

private theorem pMul_assoc_equiv :
    ∀ p q r, pEquiv (pMul (pMul p q) r) (pMul p (pMul q r))
  | [], _, _ => fun _ => rfl
  | c :: cs, q, r => fun i => by
    change pCoeff (pMul (pAdd (pScale c q) (pShift (pMul cs q))) r) i =
      pCoeff (pAdd (pScale c (pMul q r)) (pShift (pMul cs (pMul q r)))) i
    rw [pMul_add_left_equiv (pScale c q) (pShift (pMul cs q)) r i,
      pCoeff_pAdd, pCoeff_pAdd,
      pMul_pScale_left_equiv c q r i,
      pMul_pShift_left_equiv (pMul cs q) r i,
      pShift_equiv_congr (pMul_assoc_equiv cs q r) i]

private theorem pMul_equiv_congr_left {p1 p2 : List Goldilocks} (q : List Goldilocks)
    (hp : pEquiv p1 p2) : pEquiv (pMul p1 q) (pMul p2 q) := by
  induction p1 generalizing p2 with
  | nil =>
    induction p2 with
    | nil => exact fun _ => rfl
    | cons b bs ih2 =>
      intro i
      change 0 = pCoeff (pAdd (pScale b q) (pShift (pMul bs q))) i
      have hb0 : b.toNat = 0 := (hp 0).symm
      rw [pCoeff_pAdd, pCoeff_pScale, hb0, Nat.zero_mul, Nat.zero_mod, Nat.zero_add]
      have hbs : pEquiv [] bs := fun j => hp (j + 1)
      have h0 : pCoeff (pShift (pMul bs q)) i = 0 := by
        cases i with
        | zero => rfl
        | succ i => exact (ih2 hbs i).symm
      rw [h0]; rfl
  | cons a ps ih1 =>
    cases p2 with
    | nil =>
      intro i
      change pCoeff (pAdd (pScale a q) (pShift (pMul ps q))) i = 0
      have ha0 : a.toNat = 0 := hp 0
      rw [pCoeff_pAdd, pCoeff_pScale, ha0, Nat.zero_mul, Nat.zero_mod, Nat.zero_add]
      have hps : pEquiv ps [] := fun j => hp (j + 1)
      cases i with
      | zero => rfl
      | succ i => rw [pCoeff_pShift_succ, ih1 hps i]; rfl
    | cons b bs =>
      intro i
      change pCoeff (pAdd (pScale a q) (pShift (pMul ps q))) i =
        pCoeff (pAdd (pScale b q) (pShift (pMul bs q))) i
      have hab : a.toNat = b.toNat := hp 0
      have hps : pEquiv ps bs := fun j => hp (j + 1)
      rw [pCoeff_pAdd, pCoeff_pAdd, pCoeff_pScale, pCoeff_pScale, hab,
        pShift_equiv_congr (ih1 hps) i]

private theorem pMul_nil_right : ∀ p, pEquiv (pMul p []) []
  | [] => fun _ => rfl
  | c :: cs => fun i => by
    change pCoeff (pAdd (pScale c []) (pShift (pMul cs []))) i = 0
    rw [pCoeff_pAdd, pCoeff_pScale]
    change (c.toNat * 0 % modulus + pCoeff (pShift (pMul cs [])) i) % modulus = 0
    cases i with
    | zero => simp only [Nat.mul_zero, Nat.zero_mod, pCoeff_pShift_zero, Nat.add_zero]
    | succ i =>
      rw [Nat.mul_zero, Nat.zero_mod, Nat.zero_add, pCoeff_pShift_succ, pMul_nil_right cs i]
      rfl

private theorem pMul_comm_equiv : ∀ p q, pEquiv (pMul p q) (pMul q p)
  | [], q => fun i => (pMul_nil_right q i).symm
  | a :: ps, q => by
    induction q with
    | nil => exact pMul_nil_right (a :: ps)
    | cons b bs ihq =>
      intro i
      change pCoeff (pAdd (pScale a (b :: bs)) (pShift (pMul ps (b :: bs)))) i =
        pCoeff (pAdd (pScale b (a :: ps)) (pShift (pMul bs (a :: ps)))) i
      cases i with
      | zero =>
        rw [pCoeff_pAdd, pCoeff_pAdd, pCoeff_pScale, pCoeff_pScale,
          pCoeff_pShift_zero, pCoeff_pShift_zero, Nat.add_zero, Nat.add_zero]
        change (a.toNat * b.toNat % modulus) % modulus = (b.toNat * a.toNat % modulus) % modulus
        rw [Nat.mul_comm a.toNat b.toNat]
      | succ j =>
        rw [pCoeff_pAdd, pCoeff_pAdd, pCoeff_pScale, pCoeff_pScale, pCoeff_pShift_succ,
          pCoeff_pShift_succ]
        change ((a.toNat * pCoeff bs j) % modulus + pCoeff (pMul ps (b :: bs)) j) % modulus =
          ((b.toNat * pCoeff ps j) % modulus + pCoeff (pMul bs (a :: ps)) j) % modulus
        rw [pMul_comm_equiv ps (b :: bs) j, ← ihq j]
        change ((a.toNat * pCoeff bs j) % modulus +
            pCoeff (pAdd (pScale b ps) (pShift (pMul bs ps))) j) % modulus =
          ((b.toNat * pCoeff ps j) % modulus +
            pCoeff (pAdd (pScale a bs) (pShift (pMul ps bs))) j) % modulus
        rw [pCoeff_pAdd, pCoeff_pAdd, pCoeff_pScale, pCoeff_pScale]
        cases j with
        | zero =>
          rw [pCoeff_pShift_zero, pCoeff_pShift_zero, Nat.add_zero, Nat.add_zero,
            Nat.mod_mod, Nat.mod_mod, modEq_add2, modEq_add2, Nat.add_comm]
        | succ j =>
          rw [pCoeff_pShift_succ, pCoeff_pShift_succ, ← pMul_comm_equiv ps bs j]
          have hnorm : ∀ x y z : Nat,
              (x % modulus + (y % modulus + z) % modulus) % modulus =
              (x + (y + z)) % modulus := fun x y z => by
            rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_left_comm, Nat.mod_add_mod,
              Nat.add_left_comm]
          rw [hnorm, hnorm]
          congr 1; omega

private theorem pMul_equiv_congr {p1 p2 q1 q2 : List Goldilocks}
    (hp : pEquiv p1 p2) (hq : pEquiv q1 q2) : pEquiv (pMul p1 q1) (pMul p2 q2) := fun i =>
  ((pMul_equiv_congr_left q1 hp i).trans (pMul_comm_equiv p2 q1 i)).trans
    ((pMul_equiv_congr_left p2 hq i).trans (pMul_comm_equiv q2 p2 i))

/-- **Associativity of `Fp5.mul`** (proved via the polynomial quotient homomorphism `modX5Sub3`). -/
theorem mul_assoc (a b c : Fp5) : mul (mul a b) c = mul a (mul b c) := by
  have h1 : mul (mul (canonicalize a) (canonicalize b)) (canonicalize c) =
      mul (canonicalize a) (mul (canonicalize b) (canonicalize c)) := by
    rw [← modX5Sub3_of_list5 a, ← modX5Sub3_of_list5 b, ← modX5Sub3_of_list5 c,
      ← modX5Sub3_pMul, ← modX5Sub3_pMul, ← modX5Sub3_pMul, ← modX5Sub3_pMul]
    exact modX5Sub3_congr _ _ (pMul_assoc_equiv _ _ _)
  rw [mul_canonicalize a b, mul_canonicalize_right _ c, mul_canonicalize b c,
    mul_canonicalize_left a _] at h1
  exact h1

/-! ## Frobenius Homomorphism & Norm in Base Field `𝔽_p` -/

theorem frobenius_add (a b : Fp5) : frobenius (add a b) = add (frobenius a) (frobenius b) := by
  apply ext_of_toNat (canonical_frobenius (add a b)) (canonical_add (frobenius a) (frobenius b))
  · unfold frobenius add; dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_add, Goldilocks.toNat_add,
      Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize]
  · unfold frobenius add; dsimp only; rw [Goldilocks.add_mul]
  · unfold frobenius add; dsimp only; rw [Goldilocks.add_mul]
  · unfold frobenius add; dsimp only; rw [Goldilocks.add_mul]
  · unfold frobenius add; dsimp only; rw [Goldilocks.add_mul]

private theorem mul_const_eq (x y z : Goldilocks) (hz : z.val.toNat < modulus)
    (h : x.toNat * y.toNat % modulus = z.val.toNat) : Goldilocks.mul x y = z := by
  apply Goldilocks.eq_of_toNat_eq (Goldilocks.canonical_mul x y) hz
  rw [Goldilocks.toNat_mul, h]
  exact (Nat.mod_eq_of_lt hz).symm

private theorem w_mul_rules :
    Goldilocks.mul W1 W1 = W2 ∧ Goldilocks.mul W1 W2 = W3 ∧ Goldilocks.mul W1 W3 = W4 ∧
    Goldilocks.mul W1 W4 = Goldilocks.one ∧
    Goldilocks.mul W2 W2 = W4 ∧ Goldilocks.mul W2 W3 = Goldilocks.one ∧
    Goldilocks.mul W2 W4 = W1 ∧ Goldilocks.mul W3 W3 = W1 ∧
    Goldilocks.mul W3 W4 = W2 ∧ Goldilocks.mul W4 W4 = W3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_const_eq W1 W1 W2 (by decide) (by rw [w1_toNat]; decide)
  · exact mul_const_eq W1 W2 W3 (by decide) (by rw [w1_toNat, w2_toNat]; decide)
  · exact mul_const_eq W1 W3 W4 (by decide) (by rw [w1_toNat, w3_toNat]; decide)
  · exact mul_const_eq W1 W4 Goldilocks.one (by decide) (by rw [w1_toNat, w4_toNat]; decide)
  · exact mul_const_eq W2 W2 W4 (by decide) (by rw [w2_toNat]; decide)
  · exact mul_const_eq W2 W3 Goldilocks.one (by decide) (by rw [w2_toNat, w3_toNat]; decide)
  · exact mul_const_eq W2 W4 W1 (by decide) (by rw [w2_toNat, w4_toNat]; decide)
  · exact mul_const_eq W3 W3 W1 (by decide) (by rw [w3_toNat]; decide)
  · exact mul_const_eq W3 W4 W2 (by decide) (by rw [w3_toNat, w4_toNat]; decide)
  · exact mul_const_eq W4 W4 W3 (by decide) (by rw [w4_toNat]; decide)

theorem frobenius2_eq (a : Fp5) : frobenius2 a = frobenius (frobenius a) := by
  obtain ⟨h11, _, _, _, h22, _, h24, h33, _, h44⟩ := w_mul_rules
  apply ext_of_toNat (canonical_frobenius2 a) (canonical_frobenius (frobenius a))
  · unfold frobenius2 frobenius; dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize]
  · unfold frobenius2 frobenius; dsimp only; rw [Goldilocks.mul_assoc, h11]
  · unfold frobenius2 frobenius; dsimp only; rw [Goldilocks.mul_assoc, h22]
  · unfold frobenius2 frobenius; dsimp only; rw [Goldilocks.mul_assoc, h33]
  · unfold frobenius2 frobenius; dsimp only; rw [Goldilocks.mul_assoc, h44]

theorem frobenius_five (a : Fp5) :
    frobenius (frobenius (frobenius (frobenius (frobenius a)))) = canonicalize a := by
  obtain ⟨h11, h12, h13, h14, h22, h23, h24, h33, h34, h44⟩ := w_mul_rules
  have h21 : Goldilocks.mul W2 W1 = W3 := by rw [Goldilocks.mul_comm, h12]
  have h31 : Goldilocks.mul W3 W1 = W4 := by rw [Goldilocks.mul_comm, h13]
  have h32 : Goldilocks.mul W3 W2 = Goldilocks.one := by rw [Goldilocks.mul_comm, h23]
  have h41 : Goldilocks.mul W4 W1 = Goldilocks.one := by rw [Goldilocks.mul_comm, h14]
  have h42 : Goldilocks.mul W4 W2 = W1 := by rw [Goldilocks.mul_comm, h24]
  have h43 : Goldilocks.mul W4 W3 = W2 := by rw [Goldilocks.mul_comm, h34]
  apply ext_of_toNat (canonical_frobenius _) (canonical_canonicalize a)
  · unfold frobenius canonicalize; dsimp only; simp only [Goldilocks.toNat_canonicalize]
  · unfold frobenius canonicalize; dsimp only
    rw [Goldilocks.mul_assoc, h11, Goldilocks.mul_assoc, h12, Goldilocks.mul_assoc, h13,
      Goldilocks.mul_assoc, h14, Goldilocks.mul_one]
  · unfold frobenius canonicalize; dsimp only
    rw [Goldilocks.mul_assoc, h22, Goldilocks.mul_assoc, h24, Goldilocks.mul_assoc, h21,
      Goldilocks.mul_assoc, h23, Goldilocks.mul_one]
  · unfold frobenius canonicalize; dsimp only
    rw [Goldilocks.mul_assoc, h33, Goldilocks.mul_assoc, h31, Goldilocks.mul_assoc, h34,
      Goldilocks.mul_assoc, h32, Goldilocks.mul_one]
  · unfold frobenius canonicalize; dsimp only
    rw [Goldilocks.mul_assoc, h44, Goldilocks.mul_assoc, h43, Goldilocks.mul_assoc, h42,
      Goldilocks.mul_assoc, h41, Goldilocks.mul_one]

private theorem mul_w_pair (x y wx wy w : Goldilocks) (hw : Goldilocks.mul wx wy = w) :
    ((x.toNat * wx.toNat) % modulus * ((y.toNat * wy.toNat) % modulus)) % modulus =
      ((x.toNat * y.toNat) * w.toNat) % modulus := by
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod]
  have h1 : x.toNat * wx.toNat * (y.toNat * wy.toNat) =
      (x.toNat * y.toNat) * (wx.toNat * wy.toNat) := by
    rw [Nat.mul_assoc x.toNat, Nat.mul_left_comm wx.toNat y.toNat, ← Nat.mul_assoc]
  rw [h1, Nat.mul_mod (x.toNat * y.toNat), ← Goldilocks.toNat_mul wx wy, hw, Nat.mod_mul_mod]

/-- **Frobenius is multiplicative**: `φ(a · b) = φ(a) · φ(b)`. -/
theorem frobenius_mul (a b : Fp5) : frobenius (mul a b) = mul (frobenius a) (frobenius b) := by
  obtain ⟨h11, h12, h13, h14, h22, h23, h24, h33, h34, h44⟩ := w_mul_rules
  have h21 : Goldilocks.mul W2 W1 = W3 := by rw [Goldilocks.mul_comm, h12]
  have h31 : Goldilocks.mul W3 W1 = W4 := by rw [Goldilocks.mul_comm, h13]
  have h32 : Goldilocks.mul W3 W2 = Goldilocks.one := by rw [Goldilocks.mul_comm, h23]
  have h41 : Goldilocks.mul W4 W1 = Goldilocks.one := by rw [Goldilocks.mul_comm, h14]
  have h42 : Goldilocks.mul W4 W2 = W1 := by rw [Goldilocks.mul_comm, h24]
  have h43 : Goldilocks.mul W4 W3 = W2 := by rw [Goldilocks.mul_comm, h34]
  apply ext_of_toNat (canonical_frobenius (mul a b)) (canonical_mul (frobenius a) (frobenius b))
  · unfold frobenius; dsimp only
    rw [Goldilocks.toNat_canonicalize, toNat_mul_c0, toNat_mul_c0]
    dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize,
      Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul]
    symm
    rw [modEq_c0 rfl (mul_w_pair _ _ _ _ _ h14) (mul_w_pair _ _ _ _ _ h23)
      (mul_w_pair _ _ _ _ _ h32) (mul_w_pair _ _ _ _ _ h41)]
    simp only [Goldilocks.toNat_one, Nat.mul_one]
  · unfold frobenius; dsimp only
    rw [Goldilocks.toNat_mul, toNat_mul_c1, toNat_mul_c1, Nat.mod_mul_mod]
    dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize,
      Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul]
    symm
    rw [modEq_c1 (Nat.mul_mod_mod _ _ _) (Nat.mod_mul_mod _ _ _)
      (mul_w_pair _ _ _ _ _ h24) (mul_w_pair _ _ _ _ _ h33) (mul_w_pair _ _ _ _ _ h42)]
    congr 1; simp only [Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_comm W1.toNat b.c0.toNat]
  · unfold frobenius; dsimp only
    rw [Goldilocks.toNat_mul, toNat_mul_c2, toNat_mul_c2, Nat.mod_mul_mod]
    dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize,
      Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul]
    symm
    rw [modEq_c2 (Nat.mul_mod_mod _ _ _) (mul_w_pair _ _ _ _ _ h11)
      (Nat.mod_mul_mod _ _ _) (mul_w_pair _ _ _ _ _ h34) (mul_w_pair _ _ _ _ _ h43)]
    congr 1; simp only [Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_comm W2.toNat b.c0.toNat]
  · unfold frobenius; dsimp only
    rw [Goldilocks.toNat_mul, toNat_mul_c3, toNat_mul_c3, Nat.mod_mul_mod]
    dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize,
      Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul]
    symm
    rw [modEq_c3 (Nat.mul_mod_mod _ _ _) (mul_w_pair _ _ _ _ _ h12)
      (mul_w_pair _ _ _ _ _ h21) (Nat.mod_mul_mod _ _ _) (mul_w_pair _ _ _ _ _ h44)]
    congr 1; simp only [Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_comm W3.toNat b.c0.toNat]
  · unfold frobenius; dsimp only
    rw [Goldilocks.toNat_mul, toNat_mul_c4, toNat_mul_c4, Nat.mod_mul_mod]
    dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize,
      Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul,
      Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul, Goldilocks.toNat_mul]
    symm
    rw [modEq_c4 (Nat.mul_mod_mod _ _ _) (mul_w_pair _ _ _ _ _ h13)
      (mul_w_pair _ _ _ _ _ h22) (mul_w_pair _ _ _ _ _ h31) (Nat.mod_mul_mod _ _ _)]
    congr 1; simp only [Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_comm W4.toNat b.c0.toNat]

/-- `a · frobeniusChain a` is fixed by `frobenius`, hence lies in the base field `𝔽_p`. -/
theorem mul_frobeniusChain_eq_ofBase (a : Fp5) :
    mul a (frobeniusChain a) = ofBase (norm a) := by
  let f1 := frobenius a
  let f2 := frobenius f1
  let f3 := frobenius f2
  let f4 := frobenius f3
  have hchain : frobeniusChain a = mul (mul f1 f2) (mul f3 f4) := by
    unfold frobeniusChain
    dsimp only
    rw [frobenius2_eq, frobenius_mul, frobenius_mul]
  have hfix : frobenius (mul a (frobeniusChain a)) = mul a (frobeniusChain a) := by
    rw [hchain, frobenius_mul, frobenius_mul, frobenius_mul, frobenius_mul]
    have hf5 : frobenius f4 = canonicalize a := frobenius_five a
    rw [hf5]
    change mul f1 (mul (mul f2 f3) (mul f4 (canonicalize a))) = mul a (mul (mul f1 f2) (mul f3 f4))
    rw [mul_canonicalize_right f4 a, ← mul_assoc (mul f2 f3) f4 a,
      mul_comm (mul (mul f2 f3) f4) a, ← mul_assoc f1 a, mul_comm f1 a,
      mul_assoc a f1, ← mul_assoc f1 (mul f2 f3) f4, ← mul_assoc f1 f2 f3,
      mul_assoc (mul f1 f2) f3 f4]
  have hkill : ∀ (x w : Goldilocks), w.toNat ≠ 1 → Goldilocks.mul x w = x → x.toNat = 0 := by
    intro x w hw heq
    have hmul0 : (Goldilocks.mul x (Goldilocks.sub w Goldilocks.one)).toNat = 0 := by
      have hsub : (Goldilocks.sub (Goldilocks.mul x w) x).toNat = 0 := by
        rw [heq, Goldilocks.sub_eq_add_neg, Goldilocks.add_neg_cancel]; rfl
      rw [Goldilocks.toNat_sub, Goldilocks.toNat_mul] at hsub
      rw [Goldilocks.toNat_mul, Goldilocks.toNat_sub, Goldilocks.toNat_one]
      have hx := Goldilocks.toNat_lt x
      have hwLt := Goldilocks.toNat_lt w
      by_cases hw0 : w.toNat = 0
      · rw [hw0, Nat.mul_zero, Nat.zero_mod, Nat.zero_add] at hsub
        rw [hw0, Nat.zero_add]
        have hx0 : x.toNat = 0 := by
          dsimp only [modulus, goldilocksMod] at hx hsub; omega
        rw [hx0, Nat.zero_mul, Nat.zero_mod]
      · have hmod : (w.toNat + modulus - 1) % modulus = w.toNat - 1 := by
          have h1 : w.toNat + modulus - 1 = (w.toNat - 1) + modulus := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have heqN : (x.toNat * w.toNat) % modulus = x.toNat := by
          dsimp only [modulus, goldilocksMod] at hx hsub ⊢; omega
        have hsplit : x.toNat * (w.toNat - 1) + x.toNat = x.toNat * w.toNat := by
          rw [Nat.mul_sub, Nat.mul_one]
          have : x.toNat ≤ x.toNat * w.toNat := Nat.le_mul_of_pos_right _ (by omega)
          omega
        have hsum : (x.toNat * (w.toNat - 1) % modulus + x.toNat) % modulus = x.toNat := by
          rw [Nat.mod_add_mod, hsplit, heqN]
        have hlt := Nat.mod_lt (x.toNat * (w.toNat - 1)) (by decide : 0 < modulus)
        dsimp only [modulus, goldilocksMod] at hx hlt hsum ⊢
        omega
    rcases (Goldilocks.mul_eq_zero_iff x (Goldilocks.sub w Goldilocks.one)).mp hmul0 with hx0 | hw0
    · exact hx0
    · exfalso
      rw [Goldilocks.toNat_sub, Goldilocks.toNat_one] at hw0
      have hwLt := Goldilocks.toNat_lt w
      dsimp only [modulus, goldilocksMod] at hw0 hwLt
      omega
  have hc1 : (mul a (frobeniusChain a)).c1.toNat = 0 :=
    hkill _ W1 (by rw [w1_toNat]; decide) (congrArg Fp5.c1 hfix)
  have hc2 : (mul a (frobeniusChain a)).c2.toNat = 0 :=
    hkill _ W2 (by rw [w2_toNat]; decide) (congrArg Fp5.c2 hfix)
  have hc3 : (mul a (frobeniusChain a)).c3.toNat = 0 :=
    hkill _ W3 (by rw [w3_toNat]; decide) (congrArg Fp5.c3 hfix)
  have hc4 : (mul a (frobeniusChain a)).c4.toNat = 0 :=
    hkill _ W4 (by rw [w4_toNat]; decide) (congrArg Fp5.c4 hfix)
  apply ext_of_toNat (canonical_mul a (frobeniusChain a)) (canonical_ofBase (norm a))
  · unfold ofBase; dsimp only; rw [Goldilocks.toNat_canonicalize]; rfl
  · exact hc1
  · exact hc2
  · exact hc3
  · exact hc4

/-- `norm` is multiplicative: `N(a · b) = N(a) · N(b)`. -/
theorem norm_mul (a b : Fp5) : norm (mul a b) = Goldilocks.mul (norm a) (norm b) := by
  have hrearr : ∀ x1 y1 x2 y2 : Fp5,
      mul (mul x1 y1) (mul x2 y2) = mul (mul x1 x2) (mul y1 y2) := fun x1 y1 x2 y2 => by
    rw [mul_assoc x1 y1, ← mul_assoc y1 x2 y2, mul_comm y1 x2, mul_assoc x2 y1 y2, ← mul_assoc]
  have hchain : frobeniusChain (mul a b) = mul (frobeniusChain a) (frobeniusChain b) := by
    let pA := mul (frobenius a) (frobenius (frobenius a))
    let pB := mul (frobenius b) (frobenius (frobenius b))
    have hf2mul : ∀ x y : Fp5, frobenius2 (mul x y) = mul (frobenius2 x) (frobenius2 y) :=
      fun x y => by rw [frobenius2_eq, frobenius_mul, frobenius_mul, ← frobenius2_eq, ← frobenius2_eq]
    have hp : mul (frobenius (mul a b)) (frobenius (frobenius (mul a b))) = mul pA pB := by
      rw [frobenius_mul, frobenius_mul]
      exact hrearr (frobenius a) (frobenius b) (frobenius (frobenius a)) (frobenius (frobenius b))
    unfold frobeniusChain; dsimp only
    rw [hp, hf2mul pA pB]
    exact hrearr pA pB (frobenius2 pA) (frobenius2 pB)
  have h1 : mul (mul a b) (frobeniusChain (mul a b)) =
      mul (mul a (frobeniusChain a)) (mul b (frobeniusChain b)) := by
    rw [hchain, mul_assoc a b, ← mul_assoc b (frobeniusChain a),
      mul_comm b (frobeniusChain a), mul_assoc (frobeniusChain a) b, ← mul_assoc]
  rw [mul_frobeniusChain_eq_ofBase, mul_frobeniusChain_eq_ofBase,
    mul_frobeniusChain_eq_ofBase, ofBase_mul] at h1
  have hc0 := congrArg Fp5.c0 h1
  apply eq_of_toNat_eq (canonical_norm (mul a b)) (Goldilocks.canonical_mul (norm a) (norm b))
  have hto := congrArg Goldilocks.toNat hc0
  unfold ofBase mulBase at hto; dsimp only at hto
  rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul, Goldilocks.toNat_canonicalize] at hto
  rw [Goldilocks.toNat_mul]
  exact hto

theorem norm_one : norm one = Goldilocks.one := by
  have h1 : frobenius one = one := by
    apply ext_of_toNat (canonical_frobenius one) canonical_one
    · unfold frobenius one; dsimp only; rw [Goldilocks.toNat_canonicalize]
    · unfold frobenius one; dsimp only; rw [Goldilocks.zero_mul]
    · unfold frobenius one; dsimp only; rw [Goldilocks.zero_mul]
    · unfold frobenius one; dsimp only; rw [Goldilocks.zero_mul]
    · unfold frobenius one; dsimp only; rw [Goldilocks.zero_mul]
  have h2 : frobenius2 one = one := by rw [frobenius2_eq, h1, h1]
  have hcanOne : canonicalize one = one := canonicalize_of_canonical canonical_one
  have hchain : frobeniusChain one = one := by
    unfold frobeniusChain; dsimp only; rw [h1, h1, one_mul, hcanOne, h2, one_mul, hcanOne]
  have hbase := mul_frobeniusChain_eq_ofBase one
  rw [hchain, one_mul, hcanOne] at hbase
  have hc0 := congrArg Fp5.c0 hbase
  apply Goldilocks.eq_of_toNat_eq (canonical_norm one) Goldilocks.canonical_one
  have hto := congrArg Goldilocks.toNat hc0
  unfold one ofBase at hto; dsimp only at hto
  rw [Goldilocks.toNat_canonicalize] at hto
  exact hto.symm

/-! ## Irreducibility of `X^5 - 3` over `𝔽_p` & Unconditional `mul_inv_cancel` -/

/-- Certificate that `3 ^ ((p - 1) / 5) % p = 1041288259238279555 ≠ 1`, so `3` is not a 5th power. -/
theorem three_pow_fifth_ne_one : 3 ^ ((modulus - 1) / 5) % modulus ≠ 1 := by
  have h := pow_mod_eq_of_cert modulus 3 ((modulus - 1) / 5) 1041288259238279555
    [(3, 27), (3, 18146227335632249676), (3, 1476312435746325245), (3, 7718127497810112429),
     (3, 18034960527778926828), (3, 3577033139501399366), (3, 9469574911218810240),
     (3, 14063892808589640276), (0, 15423748610660725286), (0, 5325329911042243272),
     (0, 2298967105118016451), (0, 1609244475207906152), (0, 6996469297471152138),
     (0, 2921070153775533243), (0, 15587202262274831207), (0, 1041288259238279555)]
    (by decide) rfl
  rw [h]; decide

/-- No element of `𝔽_p` has 5th power equal to `3`. -/
theorem no_fifth_root_three (r : Nat) : r ^ 5 % modulus ≠ 3 := by
  intro hr
  have hrNe : r % modulus ≠ 0 := by
    intro h0
    rw [Nat.pow_mod, h0, Nat.zero_pow (by decide), Nat.zero_mod] at hr
    omega
  have hferm := fermat_of_primRoot goldilocks_primRoot hrNe
  have h5 : 5 * ((modulus - 1) / 5) = modulus - 1 := by decide
  have h3 : 3 ^ ((modulus - 1) / 5) % modulus = 1 := by
    rw [← hr, ← Nat.pow_mod, ← Nat.pow_mul, h5]
    exact hferm
  exact three_pow_fifth_ne_one h3

private theorem exists_goldilocks_inv {x : Goldilocks} (hx : x.toNat ≠ 0) :
    ∃ y : Goldilocks, Goldilocks.mul x y = Goldilocks.one ∧ Goldilocks.mul y x = Goldilocks.one :=
  ⟨Goldilocks.inv x, Goldilocks.mul_inv_cancel hx, Goldilocks.inv_mul_cancel hx⟩

private def HasDeg (p : List Goldilocks) (d : Nat) : Prop :=
  pCoeff p d ≠ 0 ∧ ∀ i, d < i → pCoeff p i = 0

private def pZero (p : List Goldilocks) : Prop := ∀ i, pCoeff p i = 0

private theorem pDeg_exists : ∀ (p : List Goldilocks),
    pZero p ∨ ∃ d, HasDeg p d
  | [] => Or.inl (fun _ => rfl)
  | c :: cs => by
    rcases pDeg_exists cs with hcs0 | ⟨d, hdNe, hdGt⟩
    · by_cases hc0 : c.toNat = 0
      · exact Or.inl (fun i => by cases i with | zero => exact hc0 | succ i => exact hcs0 i)
      · exact Or.inr ⟨0, hc0, fun i hi => by cases i with | zero => omega | succ i => exact hcs0 i⟩
    · exact Or.inr ⟨d + 1, hdNe, fun i hi => by
        cases i with | zero => omega | succ i => exact hdGt i (by omega)⟩

private theorem pCoeff_pMul_top (p q : List Goldilocks) (dp dq : Nat)
    (hp : HasDeg p dp) (hq : HasDeg q dq) :
    HasDeg (pMul p q) (dp + dq) := by
  induction p generalizing dp with
  | nil => exact False.elim (hp.1 rfl)
  | cons c cs ih =>
    cases dp with
    | zero =>
      rw [Nat.zero_add]
      have hcs0 : pEquiv cs [] := fun i => hp.2 (i + 1) (by omega)
      have hm0 : pEquiv (pMul cs q) [] := pMul_equiv_congr_left q hcs0
      have hsh0 : pEquiv (pShift (pMul cs q)) [] := fun i => by
        cases i with | zero => rfl | succ i => exact hm0 i
      refine ⟨?_, ?_⟩
      · change pCoeff (pAdd (pScale c q) (pShift (pMul cs q))) dq ≠ 0
        rw [pCoeff_pAdd, pCoeff_pScale, hsh0 dq, show pCoeff [] dq = 0 from rfl,
          Nat.add_zero, Nat.mod_mod]
        intro h0
        rcases mul_mod_eq_zero_of_primRoot goldilocks_primRoot h0 with hc0 | hq0
        · rw [Nat.mod_eq_of_lt (Goldilocks.toNat_lt c)] at hc0; exact hp.1 hc0
        · rw [Nat.mod_eq_of_lt (pCoeff_lt q dq)] at hq0; exact hq.1 hq0
      · intro i hi
        change pCoeff (pAdd (pScale c q) (pShift (pMul cs q))) i = 0
        rw [pCoeff_pAdd, pCoeff_pScale, hq.2 i hi, Nat.mul_zero, Nat.zero_mod, hsh0 i]
        rfl
    | succ dp' =>
      have hih := ih dp' ⟨hp.1, fun i hi => hp.2 (i + 1) (by omega)⟩
      rw [Nat.succ_add]
      refine ⟨?_, ?_⟩
      · change pCoeff (pAdd (pScale c q) (pShift (pMul cs q))) (dp' + dq + 1) ≠ 0
        rw [pCoeff_pAdd, pCoeff_pScale, hq.2 (dp' + dq + 1) (by omega), Nat.mul_zero,
          Nat.zero_mod, Nat.zero_add, pCoeff_pShift_succ, Nat.mod_eq_of_lt (pCoeff_lt _ _)]
        exact hih.1
      · intro i hi
        cases i with
        | zero => omega
        | succ i =>
          change pCoeff (pAdd (pScale c q) (pShift (pMul cs q))) (i + 1) = 0
          rw [pCoeff_pAdd, pCoeff_pScale, hq.2 (i + 1) (by omega), Nat.mul_zero,
            Nat.zero_mod, Nat.zero_add, pCoeff_pShift_succ, hih.2 i (by omega), Nat.zero_mod]

private theorem hasDeg_unique {p : List Goldilocks} {d1 d2 : Nat}
    (h1 : HasDeg p d1) (h2 : HasDeg p d2) : d1 = d2 := by
  by_cases hlt : d1 < d2
  · exact False.elim (h2.1 (h1.2 d2 hlt))
  · by_cases hgt : d2 < d1
    · exact False.elim (h1.1 (h2.2 d1 hgt))
    · omega

private def pCoeffG : List Goldilocks → Nat → Goldilocks
  | [], _ => Goldilocks.zero
  | c :: _, 0 => c
  | _ :: cs, i + 1 => pCoeffG cs i

private theorem pCoeffG_toNat : ∀ p i, (pCoeffG p i).toNat = pCoeff p i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: cs, i + 1 => pCoeffG_toNat cs i

private theorem pDivMod_exists (d : List Goldilocks) (dd : Nat) (hd : HasDeg d dd) :
    ∀ (dp : Nat) (p : List Goldilocks), (∀ i, dp < i → pCoeff p i = 0) →
      ∃ q r, pEquiv p (pAdd (pMul q d) r) ∧ (pZero r ∨ ∃ dr, dr < dd ∧ HasDeg r dr) := by
  intro dp
  induction dp using Nat.strongRecOn with
  | ind dp ih =>
    intro p hbound
    by_cases hlt : dp < dd
    · rcases pDeg_exists p with hp0 | ⟨dr, hdr⟩
      · exact ⟨[], p, fun _ => rfl, Or.inl hp0⟩
      · have hdrLe : dr ≤ dp := Nat.le_of_not_lt fun hgt => hdr.1 (hbound dr hgt)
        exact ⟨[], p, fun _ => rfl, Or.inr ⟨dr, by omega, hdr⟩⟩
    · by_cases htop : pCoeff p dp = 0
      · cases dp with
        | zero =>
          refine ⟨[], p, fun _ => rfl,
            Or.inl (fun i => by cases i with | zero => exact htop | succ i => exact hbound (i + 1) (by omega))⟩
        | succ dp' =>
          exact ih dp' (Nat.lt_succ_self _) p (fun i hi => by
            by_cases heq : i = dp' + 1
            · rw [heq]; exact htop
            · exact hbound i (by omega))
      · obtain ⟨invD, _, hinvD⟩ := exists_goldilocks_inv (by rw [pCoeffG_toNat]; exact hd.1)
        let s := Goldilocks.mul (pCoeffG p dp) invD
        let k := dp - dd
        let term := pScale s (pShiftN k d)
        let t := pSub p term
        have htBound : ∀ i, dp ≤ i → pCoeff t i = 0 := by
          intro i hi
          unfold t pSub
          rw [pCoeff_pAdd, pCoeff_pNeg, pCoeff_pScale, pCoeff_pShiftN]
          rw [ite_eq_right (by omega : ¬ i < k)]
          by_cases heq : i = dp
          · rw [heq]
            have hsub : dp - k = dd := by omega
            rw [hsub]
            have hsc : (s.toNat * pCoeff d dd) % modulus = pCoeff p dp := by
              rw [← pCoeffG_toNat d dd, ← Goldilocks.toNat_mul]
              dsimp only [s]
              rw [Goldilocks.mul_assoc, hinvD, Goldilocks.mul_one,
                Goldilocks.toNat_canonicalize, pCoeffG_toNat]
            rw [hsc]
            have hltp := pCoeff_lt p dp
            rw [Nat.add_mod_mod,
              show pCoeff p dp + (modulus - pCoeff p dp) = modulus by omega, Nat.mod_self]
          · rw [hbound i (by omega), hd.2 (i - k) (by omega), Nat.mul_zero, Nat.zero_mod,
              Nat.sub_zero, Nat.mod_self]
            rfl
        have hEqShift : pEquiv (pMul (pShiftN k [s]) d) term := by
          have hsMul : ∀ m, pEquiv (pMul (pShiftN m [s]) d) (pScale s (pShiftN m d)) := by
            intro m
            induction m with
            | zero =>
              intro i
              change pCoeff (pAdd (pScale s d) (pShift (pMul [] d))) i = pCoeff (pScale s d) i
              rw [pCoeff_pAdd]
              have h0 : pCoeff (pShift (pMul [] d)) i = 0 := by cases i <;> rfl
              rw [h0, Nat.add_zero, Nat.mod_eq_of_lt (pCoeff_lt _ _)]
            | succ m ihm =>
              intro i
              change pCoeff (pMul (pShift (pShiftN m [s])) d) i =
                pCoeff (pScale s (pShift (pShiftN m d))) i
              rw [pMul_pShift_left_equiv, pShift_equiv_congr ihm i, pShift_pScale_equiv]
          exact hsMul k
        have hpEq : pEquiv p (pAdd (pMul (pShiftN k [s]) d) t) := fun i => by
          rw [pCoeff_pAdd, hEqShift i]
          unfold t pSub
          rw [pCoeff_pAdd, pCoeff_pNeg]
          have hpLt := pCoeff_lt p i
          have hmLt := pCoeff_lt term i
          rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_mod_mod]
          have hsum : pCoeff term i + pCoeff p i + (modulus - pCoeff term i) =
              pCoeff p i + modulus := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hpLt]
        cases dp with
        | zero =>
          have ht0 : pZero t := fun i => htBound i (Nat.zero_le i)
          exact ⟨pShiftN k [s], t, hpEq, Or.inl ht0⟩
        | succ dp' =>
          obtain ⟨q', r, htEq, hrCond⟩ := ih dp' (Nat.lt_succ_self _) t
            (fun i hi => htBound i (by omega))
          refine ⟨pAdd (pShiftN k [s]) q', r, ?_, hrCond⟩
          intro i
          rw [hpEq i, pCoeff_pAdd, htEq i, ← pCoeff_pAdd, ← pAdd_assoc_equiv _ _ _ i,
            pCoeff_pAdd, ← pMul_add_left_equiv (pShiftN k [s]) q' d i, ← pCoeff_pAdd]

private def pDvd (g p : List Goldilocks) : Prop :=
  ∃ h, pEquiv p (pMul g h)

private theorem pDvd_add {g p q : List Goldilocks} (hp : pDvd g p) (hq : pDvd g q) :
    pDvd g (pAdd p q) := by
  rcases hp with ⟨h1, hh1⟩
  rcases hq with ⟨h2, hh2⟩
  refine ⟨pAdd h1 h2, fun i => ?_⟩
  rw [pCoeff_pAdd, hh1 i, hh2 i, pMul_comm_equiv g (pAdd h1 h2) i,
    pMul_add_left_equiv h1 h2 g i, pCoeff_pAdd, pMul_comm_equiv h1 g i, pMul_comm_equiv h2 g i]

private theorem pDvd_mul_left {g p : List Goldilocks} (k : List Goldilocks) (hp : pDvd g p) :
    pDvd g (pMul k p) := by
  rcases hp with ⟨h, hh⟩
  refine ⟨pMul k h, fun i => ?_⟩
  rw [pMul_equiv_congr (fun _ => rfl) hh i, ← pMul_assoc_equiv k g h i,
    pMul_equiv_congr_left h (pMul_comm_equiv k g) i, pMul_assoc_equiv g k h i]

private theorem pMul_one_left (q : List Goldilocks) : pEquiv (pMul [Goldilocks.one] q) q := fun i => by
  change pCoeff (pAdd (pScale Goldilocks.one q) (pShift (pMul [] q))) i = pCoeff q i
  rw [pCoeff_pAdd, pCoeff_pScale]
  have h0 : pCoeff (pShift (pMul [] q)) i = 0 := by cases i <;> rfl
  rw [h0, Nat.add_zero, Goldilocks.toNat_one, Nat.one_mul, Nat.mod_mod,
    Nat.mod_eq_of_lt (pCoeff_lt q i)]

private theorem pBezout_exists :
    ∀ (dq : Nat) (p q : List Goldilocks), HasDeg q dq →
      ∃ u v g dg, HasDeg g dg ∧ pDvd g p ∧ pDvd g q ∧ pEquiv (pAdd (pMul u p) (pMul v q)) g := by
  intro dq
  induction dq using Nat.strongRecOn with
  | ind dq ih =>
    intro p q hq
    rcases pDeg_exists p with hp0 | ⟨dp, hdp⟩
    · refine ⟨[], [Goldilocks.one], q, dq, hq,
        ⟨[], fun i => by rw [hp0 i, pMul_comm_equiv q [] i]; rfl⟩,
        ⟨[Goldilocks.one], fun i => by rw [pMul_comm_equiv q [Goldilocks.one] i, pMul_one_left q i]⟩,
        fun i => by change pCoeff (pMul [Goldilocks.one] q) i = pCoeff q i; exact pMul_one_left q i⟩
    · obtain ⟨k, r, hdiv, hrCond⟩ := pDivMod_exists q dq hq dp p hdp.2
      rcases hrCond with hr0 | ⟨dr, hdrLt, hdr⟩
      · refine ⟨[], [Goldilocks.one], q, dq, hq,
          ⟨k, fun i => by
            rw [hdiv i, pCoeff_pAdd, hr0 i, Nat.add_zero, Nat.mod_eq_of_lt (pCoeff_lt _ _),
              pMul_comm_equiv k q i]⟩,
          ⟨[Goldilocks.one], fun i => by rw [pMul_comm_equiv q [Goldilocks.one] i, pMul_one_left q i]⟩,
          fun i => by change pCoeff (pMul [Goldilocks.one] q) i = pCoeff q i; exact pMul_one_left q i⟩
      · obtain ⟨u, v, g, dg, hdg, hgp, hgr, hbez⟩ := ih dr hdrLt q r hdr
        have hgp' : pDvd g p := by
          rcases pDvd_add (pDvd_mul_left k hgp) hgr with ⟨h, hh⟩
          exact ⟨h, fun i => (hdiv i).trans (hh i)⟩
        refine ⟨v, pSub u (pMul v k), g, dg, hdg, hgp', hgp, ?_⟩
        intro i
        have hrEq : pEquiv r (pSub p (pMul k q)) := fun j => by
          have hj := hdiv j
          unfold pSub
          rw [pCoeff_pAdd, pCoeff_pNeg, hj, pCoeff_pAdd]
          have hkq := pCoeff_lt (pMul k q) j
          have hrl := pCoeff_lt r j
          rw [Nat.mod_add_mod, Nat.add_mod_mod,
            show pCoeff (pMul k q) j + pCoeff r j + (modulus - pCoeff (pMul k q) j) =
              pCoeff r j + modulus by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hrl]
        have hnegMul : ∀ a b, pEquiv (pMul (pNeg a) b) (pNeg (pMul a b)) := fun a b j => by
          have h0 : pEquiv (pAdd (pMul a b) (pMul (pNeg a) b)) [] := fun t => by
            rw [← pMul_add_left_equiv a (pNeg a) b t]
            have ha0 : pEquiv (pAdd a (pNeg a)) [] := fun s => by
              rw [pCoeff_pAdd, pCoeff_pNeg]
              have hs := pCoeff_lt a s
              rw [Nat.add_mod_mod,
                show pCoeff a s + (modulus - pCoeff a s) = modulus by omega, Nat.mod_self]; rfl
            exact pMul_equiv_congr_left b ha0 t
          have hsum := h0 j
          rw [pCoeff_pAdd] at hsum
          have ha := pCoeff_lt (pMul a b) j
          have hb := pCoeff_lt (pMul (pNeg a) b) j
          rw [pCoeff_pNeg]
          change (pCoeff (pMul a b) j + pCoeff (pMul (pNeg a) b) j) % modulus = 0 at hsum
          dsimp only [modulus, goldilocksMod] at ha hb hsum ⊢
          omega
        have h1 : pEquiv (pAdd (pMul v p) (pMul (pSub u (pMul v k)) q))
            (pAdd (pMul u q) (pMul v r)) := by
          intro j
          unfold pSub
          rw [pCoeff_pAdd, pMul_add_left_equiv u (pNeg (pMul v k)) q j, pCoeff_pAdd,
            hnegMul (pMul v k) q j, pCoeff_pNeg, pMul_assoc_equiv v k q j,
            pCoeff_pAdd, pMul_equiv_congr (fun _ => rfl) hrEq j]
          unfold pSub
          rw [pMul_comm_equiv v (pAdd p (pNeg (pMul k q))) j,
            pMul_add_left_equiv p (pNeg (pMul k q)) v j, pCoeff_pAdd,
            pMul_comm_equiv p v j, hnegMul (pMul k q) v j, pCoeff_pNeg,
            pMul_comm_equiv (pMul k q) v j]
          rw [Nat.add_mod_mod, Nat.add_mod_mod]
          congr 1; omega
        exact (h1 i).trans (hbez i)

/-- Canonical `-3 mod p = p - 3`, constructed without `Goldilocks.neg` to avoid `whnf` expansion. -/
private def neg3 : Goldilocks := ⟨Goldilocks.MOD_U64 - 3⟩

private theorem neg3_toNat : neg3.toNat = modulus - 3 := rfl

/-- The defining polynomial `X^5 - 3 ∈ 𝔽_p[X]`. -/
private def polyX5Sub3 : List Goldilocks :=
  [neg3, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.one]

private theorem modX5Sub3_polyX5Sub3 : modX5Sub3 polyX5Sub3 = zero := by
  apply ext_of_toNat (modX5Sub3_canonical _) canonical_zero
  all_goals
    simp only [modX5Sub3, polyX5Sub3, add, mulX, zero, ofBase,
      Goldilocks.toNat_add, Goldilocks.toNat_zero, Goldilocks.toNat_one,
      Goldilocks.toNat_canonicalize, toNat_mul3, neg3_toNat]
    decide

private theorem hasDeg_polyX5Sub3 : HasDeg polyX5Sub3 5 := by
  refine ⟨by decide, fun i hi => ?_⟩
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => omega
  | _ + 6 => rfl

/-- Polynomial evaluation `p(x) ∈ 𝔽_p` via Horner's rule. -/
private def evalPoly (x : Goldilocks) : List Goldilocks → Goldilocks
  | [] => Goldilocks.zero
  | c :: cs => Goldilocks.add c (Goldilocks.mul x (evalPoly x cs))

private theorem evalPoly_canonical (x : Goldilocks) : ∀ p, (evalPoly x p).Canonical
  | [] => Goldilocks.canonical_zero
  | _ :: _ => Goldilocks.canonical_add _ _

private theorem evalPoly_pAdd (x : Goldilocks) :
    ∀ p q, evalPoly x (pAdd p q) = Goldilocks.add (evalPoly x p) (evalPoly x q)
  | [], q => by
    change evalPoly x q = Goldilocks.add Goldilocks.zero (evalPoly x q)
    rw [Goldilocks.zero_add]
    exact eq_of_toNat_eq (evalPoly_canonical x q) (Goldilocks.canonical_canonicalize _)
      (Goldilocks.toNat_canonicalize _).symm
  | a :: ps, [] => by
    change evalPoly x (a :: ps) = Goldilocks.add (evalPoly x (a :: ps)) Goldilocks.zero
    rw [Goldilocks.add_zero]
    exact eq_of_toNat_eq (evalPoly_canonical x (a :: ps)) (Goldilocks.canonical_canonicalize _)
      (Goldilocks.toNat_canonicalize _).symm
  | a :: ps, b :: qs => by
    change Goldilocks.add (Goldilocks.add a b) (Goldilocks.mul x (evalPoly x (pAdd ps qs))) =
      Goldilocks.add (Goldilocks.add a (Goldilocks.mul x (evalPoly x ps)))
        (Goldilocks.add b (Goldilocks.mul x (evalPoly x qs)))
    rw [evalPoly_pAdd x ps qs, Goldilocks.mul_add, Goldilocks.add_assoc, ← Goldilocks.add_assoc b,
      Goldilocks.add_comm b, Goldilocks.add_assoc, ← Goldilocks.add_assoc]

private theorem evalPoly_pScale (x s : Goldilocks) :
    ∀ p, evalPoly x (pScale s p) = Goldilocks.mul s (evalPoly x p)
  | [] => by change Goldilocks.zero = Goldilocks.mul s Goldilocks.zero; rw [Goldilocks.mul_zero]
  | a :: ps => by
    change Goldilocks.add (Goldilocks.mul s a) (Goldilocks.mul x (evalPoly x (pScale s ps))) =
      Goldilocks.mul s (Goldilocks.add a (Goldilocks.mul x (evalPoly x ps)))
    rw [evalPoly_pScale x s ps, Goldilocks.mul_add, ← Goldilocks.mul_assoc,
      Goldilocks.mul_comm x s, Goldilocks.mul_assoc]

private theorem evalPoly_pShift (x : Goldilocks) (p : List Goldilocks) :
    evalPoly x (pShift p) = Goldilocks.mul x (evalPoly x p) := by
  change Goldilocks.add Goldilocks.zero (Goldilocks.mul x (evalPoly x p)) =
    Goldilocks.mul x (evalPoly x p)
  rw [Goldilocks.zero_add]
  exact eq_of_toNat_eq (Goldilocks.canonical_canonicalize _) (Goldilocks.canonical_mul _ _)
    (Goldilocks.toNat_canonicalize _)

private theorem evalPoly_pMul (x : Goldilocks) :
    ∀ p q, evalPoly x (pMul p q) = Goldilocks.mul (evalPoly x p) (evalPoly x q)
  | [], q => by change Goldilocks.zero = Goldilocks.mul Goldilocks.zero (evalPoly x q); rw [Goldilocks.zero_mul]
  | a :: ps, q => by
    change evalPoly x (pAdd (pScale a q) (pShift (pMul ps q))) =
      Goldilocks.mul (Goldilocks.add a (Goldilocks.mul x (evalPoly x ps))) (evalPoly x q)
    rw [evalPoly_pAdd, evalPoly_pScale, evalPoly_pShift, evalPoly_pMul x ps q,
      Goldilocks.add_mul, Goldilocks.mul_assoc]

private theorem evalPoly_zero_of_pZero (x : Goldilocks) :
    ∀ p, (∀ i, pCoeff p i = 0) → evalPoly x p = Goldilocks.zero
  | [], _ => rfl
  | c :: cs, h => by
    change Goldilocks.add c (Goldilocks.mul x (evalPoly x cs)) = Goldilocks.zero
    rw [evalPoly_zero_of_pZero x cs (fun i => h (i + 1)), Goldilocks.mul_zero]
    apply eq_of_toNat_eq (Goldilocks.canonical_add _ _) Goldilocks.canonical_zero
    have h0 : c.toNat = 0 := h 0
    rw [Goldilocks.toNat_add, Goldilocks.toNat_zero, h0]; rfl

private theorem evalPoly_congr (x : Goldilocks) :
    ∀ p q, pEquiv p q → evalPoly x p = evalPoly x q
  | [], q, h => (evalPoly_zero_of_pZero x q (fun i => (h i).symm)).symm
  | c :: cs, [], h => evalPoly_zero_of_pZero x (c :: cs) h
  | a :: ps, b :: qs, h => by
    change Goldilocks.add a (Goldilocks.mul x (evalPoly x ps)) =
      Goldilocks.add b (Goldilocks.mul x (evalPoly x qs))
    rw [evalPoly_congr x ps qs (fun i => h (i + 1))]
    apply eq_of_toNat_eq (Goldilocks.canonical_add _ _) (Goldilocks.canonical_add _ _)
    have h0 : a.toNat = b.toNat := h 0
    rw [Goldilocks.toNat_add, Goldilocks.toNat_add, h0]

/-- No degree-1 polynomial divides `X^5 - 3` over `𝔽_p`. -/
private theorem no_deg1_factor (f h : List Goldilocks) (hf : HasDeg f 1) (_hh : HasDeg h 4)
    (heq : pEquiv polyX5Sub3 (pMul f h)) : False := by
  let f0 := pCoeffG f 0
  let f1 := pCoeffG f 1
  have hf1Ne : f1.toNat ≠ 0 := by rw [pCoeffG_toNat]; exact hf.1
  obtain ⟨inv1, _, hinv1⟩ := exists_goldilocks_inv hf1Ne
  obtain ⟨r, hr⟩ : ∃ r : Goldilocks, Goldilocks.mul r f1 = Goldilocks.neg f0 :=
    ⟨Goldilocks.mul (Goldilocks.neg f0) inv1, by
      rw [Goldilocks.mul_assoc, hinv1, Goldilocks.mul_one]
      exact eq_of_toNat_eq (Goldilocks.canonical_canonicalize _) (Goldilocks.canonical_neg _)
        (Goldilocks.toNat_canonicalize _)⟩
  have hfEq : pEquiv f [f0, f1] := fun i => by
    match i with
    | 0 => exact (pCoeffG_toNat f 0).symm
    | 1 => exact (pCoeffG_toNat f 1).symm
    | i + 2 => exact hf.2 (i + 2) (by omega)
  have hfEval : evalPoly r f = Goldilocks.zero := by
    rw [evalPoly_congr r f [f0, f1] hfEq]
    change Goldilocks.add f0 (Goldilocks.mul r (Goldilocks.add f1 (Goldilocks.mul r Goldilocks.zero))) =
      Goldilocks.zero
    rw [Goldilocks.mul_zero, Goldilocks.add_zero]
    have hmul : Goldilocks.mul r f1.canonicalize = Goldilocks.neg f0 := by
      apply eq_of_toNat_eq (Goldilocks.canonical_mul _ _) (Goldilocks.canonical_neg _)
      rw [Goldilocks.toNat_mul, Goldilocks.toNat_canonicalize, ← Goldilocks.toNat_mul, hr]
    rw [hmul, Goldilocks.add_neg_cancel]
  have h5Eval : evalPoly r polyX5Sub3 = Goldilocks.zero := by
    rw [evalPoly_congr r _ _ heq, evalPoly_pMul, hfEval, Goldilocks.zero_mul]
  have hr5 : r.toNat ^ 5 % modulus = 3 := by
    have h0 := congrArg Goldilocks.toNat h5Eval
    simp only [polyX5Sub3, evalPoly, Goldilocks.mul_zero, Goldilocks.add_zero, Goldilocks.zero_add,
      Goldilocks.toNat_zero, Goldilocks.toNat_add, Goldilocks.toNat_mul,
      Goldilocks.toNat_canonicalize, Goldilocks.toNat_one, neg3_toNat] at h0
    have hrPow : (r.toNat * (r.toNat * (r.toNat * (r.toNat * (r.toNat * 1 % modulus) % modulus) %
        modulus) % modulus) % modulus) = r.toNat ^ 5 % modulus := by
      simp only [Nat.mul_one, Nat.mul_mod_mod]
      rw [show (5 : Nat) = 1 + (1 + (1 + (1 + 1))) from rfl]
      simp only [Nat.pow_add, Nat.pow_one]
    rw [hrPow] at h0
    have hlt := Nat.mod_lt (r.toNat ^ 5) (by decide : 0 < modulus)
    dsimp only [modulus, goldilocksMod] at h0 hlt ⊢
    omega
  exact no_fifth_root_three r.toNat hr5

private theorem int_mod_add_zero (P x y : Int) (hx : x % P = 0) (hy : y % P = 0) :
    (x + y) % P = 0 := by
  rw [Int.add_emod, hx, hy, Int.add_zero, Int.zero_emod]

private theorem int_mod_sub_zero (P x y : Int) (hx : x % P = 0) (hy : y % P = 0) :
    (x - y) % P = 0 := by
  rw [Int.sub_emod, hx, hy, Int.sub_zero, Int.zero_emod]

private theorem int_mod_mul_zero (P k : Int) {x : Int} (hx : x % P = 0) :
    (k * x) % P = 0 := by
  rw [Int.mul_emod, hx, Int.mul_zero, Int.zero_emod]

private theorem int_natMod_eq (x m : Nat) : ((x : Int) % (m : Int)) = ((x % m : Nat) : Int) := rfl

private theorem int_natPow (x : Nat) : ∀ k : Nat, ((x : Int) ^ k) = ((x ^ k : Nat) : Int)
  | 0 => rfl
  | k + 1 => by rw [Int.pow_succ, int_natPow x k, Nat.pow_succ]; rfl

private theorem int_pow2 (x : Int) : x ^ 2 = x * x := by
  rw [show (2 : Nat) = 1 + 1 from rfl, Int.pow_add, Int.pow_one]

private theorem int_mul_pow (x y : Int) : ∀ k : Nat, (x * y) ^ k = x ^ k * y ^ k
  | 0 => by simp only [Int.pow_zero, Int.mul_one]
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, int_mul_pow x y k,
      Int.mul_assoc (x ^ k) (y ^ k) (x * y), Int.mul_left_comm (y ^ k) x y,
      ← Int.mul_assoc (x ^ k) x (y ^ k * y)]

private theorem int_pow_sub_mod_zero (P x y : Int) :
    ∀ k : Nat, (x - y) % P = 0 → (x ^ k - y ^ k) % P = 0
  | 0, _ => by simp
  | k + 1, hxy => by
    have h1 : x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) := by
      rw [Int.pow_succ, Int.pow_succ, Int.sub_mul, Int.mul_sub, Int.mul_comm (x ^ k) x,
        Int.mul_comm (y ^ k) y, Int.mul_comm y (x ^ k)]
      omega
    rw [h1]
    exact int_mod_add_zero P _ _ (by rw [Int.mul_emod, hxy, Int.zero_mul, Int.zero_emod])
      (int_mod_mul_zero P y (int_pow_sub_mod_zero P x y k hxy))

private theorem int_sub_mod_eq_zero_of_mod_eq {x y m : Nat} (h : x % m = y % m) :
    ((x : Int) - (y : Int)) % (m : Int) = 0 := by
  rw [Int.sub_emod, int_natMod_eq, int_natMod_eq, h, Int.sub_self, Int.zero_emod]

private theorem nat_mod_eq_of_int_sub_mod_zero {x y m : Nat} (hm : 0 < m)
    (h : ((x : Int) - (y : Int)) % (m : Int) = 0) : x % m = y % m := by
  have h1 : (((x % m : Nat) : Int) - ((y % m : Nat) : Int)) % (m : Int) = 0 := by
    rw [Int.sub_emod, int_natMod_eq, int_natMod_eq] at h
    exact h
  have hxm := Nat.mod_lt x hm
  have hym := Nat.mod_lt y hm
  by_cases hle : y % m ≤ x % m
  · have hcast : ((x % m - y % m : Nat) : Int) = ((x % m : Nat) : Int) - ((y % m : Nat) : Int) := by
      omega
    rw [← hcast, int_natMod_eq] at h1
    have h0 : (x % m - y % m) % m = 0 := Int.ofNat.inj h1
    rw [Nat.mod_eq_of_lt (by omega)] at h0
    omega
  · have h2 : (((y % m : Nat) : Int) - ((x % m : Nat) : Int)) % (m : Int) = 0 := by
      have hneg : (((y % m : Nat) : Int) - ((x % m : Nat) : Int)) =
          0 - (((x % m : Nat) : Int) - ((y % m : Nat) : Int)) := by omega
      rw [hneg]
      exact int_mod_sub_zero _ _ _ (Int.zero_emod _) h1
    have hcast : ((y % m - x % m : Nat) : Int) = ((y % m : Nat) : Int) - ((x % m : Nat) : Int) := by
      omega
    rw [← hcast, int_natMod_eq] at h2
    have h0 : (y % m - x % m) % m = 0 := Int.ofNat.inj h2
    rw [Nat.mod_eq_of_lt (by omega)] at h0
    omega

private theorem deg2_elim_quad_cub (P A B C D E : Int)
    (hc4 : (A + C) % P = 0)
    (hc3 : (B + A * C + D) % P = 0)
    (hc2 : (B * C + A * D + E) % P = 0)
    (hc1 : (B * D + A * E) % P = 0)
    (hc0 : (B * E + 3) % P = 0) :
    (A ^ 4 - 3 * A ^ 2 * B + B ^ 2) % P = 0 ∧
    (A * B * (A ^ 2 - 2 * B) - 3) % P = 0 := by
  have hD : (D - (A * A - B)) % P = 0 := by
    have h1 : D - (A * A - B) = (B + A * C + D) - A * (A + C) := by
      rw [Int.mul_add]; omega
    rw [h1]
    exact int_mod_sub_zero P _ _ hc3 (int_mod_mul_zero P A hc4)
  have hE : (E - (2 * A * B - A * A * A)) % P = 0 := by
    have h1 : E - (2 * A * B - A * A * A) =
        (B * C + A * D + E) - B * (A + C) - A * (D - (A * A - B)) := by
      rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_assoc 2 A B, ← Int.mul_assoc A A A,
        Int.mul_comm B A]
      omega
    rw [h1]
    exact int_mod_sub_zero P _ _ (int_mod_sub_zero P _ _ hc2 (int_mod_mul_zero P B hc4))
      (int_mod_mul_zero P A hD)
  refine ⟨?_, ?_⟩
  · have h1 : A ^ 4 - 3 * A ^ 2 * B + B ^ 2 =
        B * (D - (A * A - B)) + A * (E - (2 * A * B - A * A * A)) - (B * D + A * E) := by
      have hp4 : A ^ 4 = A * (A * A * A) := by
        rw [show (4 : Nat) = 1 + (1 + (1 + 1)) from rfl]
        simp only [Int.pow_add, Int.pow_one, Int.mul_assoc]
      have hm1 : B * (A * A) = A * A * B := Int.mul_comm B (A * A)
      have hm2 : A * (2 * A * B) = 2 * (A * A * B) := by
        rw [Int.mul_assoc 2 A B, Int.mul_left_comm A 2, ← Int.mul_assoc A A B]
      rw [hp4, int_pow2 A, int_pow2 B, Int.mul_assoc 3 (A * A) B, Int.mul_sub, Int.mul_sub,
        Int.mul_sub, Int.mul_sub, hm1, hm2]
      omega
    rw [h1]
    exact int_mod_sub_zero P _ _
      (int_mod_add_zero P _ _ (int_mod_mul_zero P B hD) (int_mod_mul_zero P A hE)) hc1
  · have h1 : A * B * (A ^ 2 - 2 * B) - 3 = B * (E - (2 * A * B - A * A * A)) - (B * E + 3) := by
      have hm1 : B * (2 * A * B) = 2 * (A * B * B) := by
        rw [Int.mul_assoc 2 A B, Int.mul_left_comm B 2, Int.mul_left_comm B A, ← Int.mul_assoc A B B]
      have hm2 : B * (A * A * A) = A * B * (A * A) := by
        rw [Int.mul_assoc A A A, Int.mul_left_comm B A, ← Int.mul_assoc A B]
      have hm3 : A * B * (2 * B) = 2 * (A * B * B) := by
        rw [Int.mul_left_comm (A * B) 2, Int.mul_assoc]
      rw [int_pow2 A, Int.mul_sub, Int.mul_sub, Int.mul_sub, hm1, hm2, hm3]
      omega
    rw [h1]
    exact int_mod_sub_zero P _ _ (int_mod_mul_zero P B hE) hc0

private theorem deg2_elim_fifth (P A B : Int)
    (hQuad : (A ^ 4 - 3 * A ^ 2 * B + B ^ 2) % P = 0)
    (hCub : (A * B * (A ^ 2 - 2 * B) - 3) % P = 0) :
    ((A * A - B) ^ 5 - 3 * A ^ 5) % P = 0 := by
  let S : Int := A * A
  have hS : A ^ 2 = S := int_pow2 A
  have hS2 : A ^ 4 = S * S := by
    rw [show (4 : Nat) = 2 + 2 from rfl, Int.pow_add, hS]
  rw [hS, hS2] at hQuad
  rw [hS] at hCub
  have hStep1 : ((S - B) ^ 2 - S * B) % P = 0 := by
    have h1 : (S - B) ^ 2 - S * B = S * S - 3 * S * B + B ^ 2 := by
      rw [int_pow2 (S - B), int_pow2 B, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_assoc 3 S B,
        Int.mul_comm B S]
      omega
    rw [h1]; exact hQuad
  have hStep2 : ((S - B) ^ 5 - S * B * (S * B) * (S - B)) % P = 0 := by
    have h1 : (S - B) ^ 5 - S * B * (S * B) * (S - B) =
        ((S - B) ^ 2 - S * B) * (((S - B) ^ 2 + S * B) * (S - B)) := by
      have hp5 : (S - B) ^ 5 = (S - B) ^ 2 * (S - B) ^ 2 * (S - B) := by
        rw [show (5 : Nat) = 2 + 2 + 1 from rfl, Int.pow_add, Int.pow_add, Int.pow_one]
      rw [hp5, Int.sub_mul, Int.mul_assoc ((S - B) ^ 2), Int.mul_assoc (S * B),
        Int.add_mul, Int.mul_add, Int.mul_add, ← Int.mul_assoc ((S - B) ^ 2),
        ← Int.mul_assoc (S * B), Int.mul_left_comm ((S - B) ^ 2) (S * B) (S - B)]
      omega
    rw [h1, Int.mul_emod, hStep1, Int.zero_mul, Int.zero_emod]
  have hStep3 : (S * B * (S * B) * (S - B) - S * S * S * B * (S - 2 * B)) % P = 0 := by
    have h1 : S * B * (S * B) * (S - B) - S * S * S * B * (S - 2 * B) =
        -(S * S * B) * (S * S - 3 * S * B + B ^ 2) := by
      rw [int_pow2 B]
      simp only [Int.mul_sub, Int.mul_add, Int.neg_mul]
      have hm1 : S * B * (S * B) * S = S * S * S * (B * B) := by
        rw [Int.mul_assoc S B (S * B), Int.mul_left_comm B S B, ← Int.mul_assoc S S (B * B),
          Int.mul_right_comm (S * S) (B * B) S]
      have hm2 : S * B * (S * B) * B = S * S * B * (B * B) := by
        rw [Int.mul_assoc S B (S * B), Int.mul_left_comm B S B, ← Int.mul_assoc S S (B * B),
          Int.mul_assoc (S * S) (B * B) B, Int.mul_assoc B B B, ← Int.mul_assoc (S * S) B]
      have hm3 : S * S * S * B * S = S * S * B * (S * S) := by
        rw [Int.mul_right_comm (S * S) S B, Int.mul_assoc (S * S * B) S S]
      have hm4 : S * S * S * B * (2 * B) = 2 * (S * S * S * (B * B)) := by
        rw [Int.mul_left_comm (S * S * S * B) 2 B, Int.mul_assoc (S * S * S) B B]
      have hm5 : S * S * B * (3 * S * B) = 3 * (S * S * S * (B * B)) := by
        rw [Int.mul_assoc (S * S) B (3 * S * B), Int.mul_left_comm B (3 * S) B,
          ← Int.mul_assoc (S * S) (3 * S) (B * B), Int.mul_left_comm (S * S) 3 S,
          Int.mul_assoc 3 (S * S * S) (B * B)]
      rw [hm1, hm2, hm3, hm4, hm5]; omega
    rw [h1, Int.mul_emod, hQuad, Int.mul_zero, Int.zero_emod]
  have hA5 : S * S * S * B * (S - 2 * B) = A ^ 5 * (A * B * (S - 2 * B)) := by
    have hp5 : A ^ 5 = S * S * A := by
      rw [show (5 : Nat) = 2 + 2 + 1 from rfl, Int.pow_add, Int.pow_add, Int.pow_one, hS]
    rw [hp5, Int.mul_assoc (S * S) A (A * B * (S - 2 * B)), Int.mul_assoc A B (S - 2 * B),
      ← Int.mul_assoc A A (B * (S - 2 * B)), show A * A = S from rfl,
      ← Int.mul_assoc (S * S) S (B * (S - 2 * B)), ← Int.mul_assoc (S * S * S) B (S - 2 * B)]
  have hdiff : (S - B) ^ 5 - 3 * A ^ 5 =
      ((S - B) ^ 5 - S * B * (S * B) * (S - B)) +
      (S * B * (S * B) * (S - B) - S * S * S * B * (S - 2 * B)) +
      A ^ 5 * (A * B * (S - 2 * B) - 3) := by
    rw [Int.mul_sub (A ^ 5), ← hA5, Int.mul_comm (A ^ 5) 3]; omega
  rw [hdiff]
  exact int_mod_add_zero P _ _ (int_mod_add_zero P _ _ hStep2 hStep3) (int_mod_mul_zero P (A ^ 5) hCub)

/-- Pure `Nat`/`Int` algebraic core of degree-2 irreducibility of `X^5 - 3` over `𝔽_p`:
if `X^5 - 3 ≡ (X^2 + a X + b)(X^3 + c X^2 + d X + e) (mod p)`, then `(a^2 - b)^5 ≡ 3 a^5`,
contradicting `no_fifth_root_three`. -/
private theorem no_deg2_factor_nat (a b c d e : Nat) (haLt : a < modulus) (hbLt : b < modulus)
    (hc4N : (a + c) % modulus = 0)
    (hc3N : (b + a * c + d) % modulus = 0)
    (hc2N : (b * c + a * d + e) % modulus = 0)
    (hc1N : (b * d + a * e) % modulus = 0)
    (hc0N : (b * e + 3) % modulus = 0) : False := by
  have hc4 : ((a : Int) + (c : Int)) % (modulus : Int) = 0 := by
    change ((a + c : Nat) : Int) % (modulus : Int) = 0
    rw [int_natMod_eq, hc4N]; rfl
  have hc3 : ((b : Int) + (a : Int) * (c : Int) + (d : Int)) % (modulus : Int) = 0 := by
    change ((b + a * c + d : Nat) : Int) % (modulus : Int) = 0
    rw [int_natMod_eq, hc3N]; rfl
  have hc2 : ((b : Int) * (c : Int) + (a : Int) * (d : Int) + (e : Int)) % (modulus : Int) = 0 := by
    change ((b * c + a * d + e : Nat) : Int) % (modulus : Int) = 0
    rw [int_natMod_eq, hc2N]; rfl
  have hc1 : ((b : Int) * (d : Int) + (a : Int) * (e : Int)) % (modulus : Int) = 0 := by
    change ((b * d + a * e : Nat) : Int) % (modulus : Int) = 0
    rw [int_natMod_eq, hc1N]; rfl
  have hc0 : ((b : Int) * (e : Int) + 3) % (modulus : Int) = 0 := by
    change ((b * e + 3 : Nat) : Int) % (modulus : Int) = 0
    rw [int_natMod_eq, hc0N]; rfl
  obtain ⟨hQuad, hCub⟩ := deg2_elim_quad_cub (modulus : Int) a b c d e hc4 hc3 hc2 hc1 hc0
  by_cases ha0 : a = 0
  · subst ha0
    have h03 : (((0 : Nat) : Int) - ((3 : Nat) : Int)) % (modulus : Int) = 0 := by
      rw [show ((0 : Nat) : Int) = 0 from rfl, Int.zero_mul, Int.zero_mul] at hCub
      exact hCub
    have hbad := nat_mod_eq_of_int_sub_mod_zero (by decide : 0 < modulus) h03
    exact absurd hbad (by decide)
  · have hStep4 := deg2_elim_fifth (modulus : Int) a b hQuad hCub
    have haModNe : a % modulus ≠ 0 := by rw [Nat.mod_eq_of_lt haLt]; exact ha0
    obtain ⟨invAN, hinvA⟩ : ∃ invAN : Nat, (a * invAN) % modulus = 1 :=
      ⟨a ^ (modulus - 2) % modulus, mul_inv_of_primRoot goldilocks_primRoot haModNe⟩
    let rN : Nat := ((a * a % modulus + modulus - b) * invAN) % modulus
    have hNatEq : (rN * a + b) % modulus = (a * a) % modulus := by
      have h1 : (rN * a) % modulus = (a * a % modulus + modulus - b) % modulus := by
        dsimp only [rN]
        rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod (a * a % modulus + modulus - b),
          Nat.mul_comm invAN a, hinvA, Nat.mul_one, Nat.mod_mod]
      rw [Nat.add_mod, h1, ← Nat.add_mod,
        Nat.sub_add_cancel (by omega : b ≤ a * a % modulus + modulus),
        Nat.add_mod_right, Nat.mod_mod]
    have hRA : ((rN : Int) * (a : Int) - ((a : Int) * (a : Int) - (b : Int))) % (modulus : Int) = 0 := by
      have hsub := int_sub_mod_eq_zero_of_mod_eq hNatEq
      have hrew : ((rN : Int) * (a : Int) - ((a : Int) * (a : Int) - (b : Int))) =
          ((rN * a + b : Nat) : Int) - ((a * a : Nat) : Int) := by
        have h1 : ((rN * a + b : Nat) : Int) = (rN : Int) * (a : Int) + (b : Int) := rfl
        have h2 : ((a * a : Nat) : Int) = (a : Int) * (a : Int) := rfl
        rw [h1, h2]; omega
      rw [hrew]; exact hsub
    have hR5A5 := int_pow_sub_mod_zero (modulus : Int)
      ((rN : Int) * (a : Int)) ((a : Int) * (a : Int) - (b : Int)) 5 hRA
    have hFinalI : (((rN ^ 5 * a ^ 5 : Nat) : Int) - ((3 * a ^ 5 : Nat) : Int)) % (modulus : Int) = 0 := by
      have h1 : (((rN ^ 5 * a ^ 5 : Nat) : Int) - ((3 * a ^ 5 : Nat) : Int)) =
          (((rN : Int) * (a : Int)) ^ 5 - ((a : Int) * (a : Int) - (b : Int)) ^ 5) +
          (((a : Int) * (a : Int) - (b : Int)) ^ 5 - 3 * (a : Int) ^ 5) := by
        rw [int_mul_pow (rN : Int) (a : Int) 5, int_natPow rN 5, int_natPow a 5]
        have hm1 : ((rN ^ 5 * a ^ 5 : Nat) : Int) = ((rN ^ 5 : Nat) : Int) * ((a ^ 5 : Nat) : Int) := rfl
        have hm2 : ((3 * a ^ 5 : Nat) : Int) = (3 : Int) * ((a ^ 5 : Nat) : Int) := rfl
        rw [hm1, hm2]; omega
      rw [h1]
      exact int_mod_add_zero (modulus : Int) _ _ hR5A5 hStep4
    have hModEq : (rN ^ 5 * a ^ 5) % modulus = (3 * a ^ 5) % modulus :=
      nat_mod_eq_of_int_sub_mod_zero (by decide : 0 < modulus) hFinalI
    have hInvPow : ∀ k : Nat, (a ^ k * invAN ^ k) % modulus = 1 := by
      intro k
      induction k with
      | zero => rw [Nat.pow_zero, Nat.pow_zero]; decide
      | succ k ih =>
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc (a ^ k) a (invAN ^ k * invAN),
          Nat.mul_left_comm a (invAN ^ k) invAN, ← Nat.mul_assoc (a ^ k) (invAN ^ k) (a * invAN),
          Nat.mul_mod, ih, hinvA]
        decide
    have hR5Eq : rN ^ 5 % modulus = 3 := by
      have h1 : (rN ^ 5 * a ^ 5 * invAN ^ 5) % modulus = (3 * a ^ 5 * invAN ^ 5) % modulus := by
        rw [Nat.mul_mod (rN ^ 5 * a ^ 5), hModEq, ← Nat.mul_mod]
      rw [Nat.mul_assoc (rN ^ 5), Nat.mul_mod (rN ^ 5), hInvPow 5, Nat.mul_one, Nat.mod_mod,
        Nat.mul_assoc 3, Nat.mul_mod 3, hInvPow 5, Nat.mul_one, Nat.mod_mod] at h1
      rw [h1]; decide
    exact no_fifth_root_three rN hR5Eq

private theorem pCoeff_quad_cubic (b a e d c m3 : Goldilocks) :
    pCoeff (pMul [b, a, Goldilocks.one] [e, d, c, m3]) 5 = m3.toNat ∧
    pCoeff (pMul [b, a, Goldilocks.one] [e, d, c, m3]) 4 = (a.toNat * m3.toNat + c.toNat) % modulus ∧
    pCoeff (pMul [b, a, Goldilocks.one] [e, d, c, m3]) 3 =
      (b.toNat * m3.toNat + a.toNat * c.toNat + d.toNat) % modulus ∧
    pCoeff (pMul [b, a, Goldilocks.one] [e, d, c, m3]) 2 =
      (b.toNat * c.toNat + a.toNat * d.toNat + e.toNat) % modulus ∧
    pCoeff (pMul [b, a, Goldilocks.one] [e, d, c, m3]) 1 =
      (b.toNat * d.toNat + a.toNat * e.toNat) % modulus ∧
    pCoeff (pMul [b, a, Goldilocks.one] [e, d, c, m3]) 0 = (b.toNat * e.toNat) % modulus := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [pMul, pCoeff_pAdd, pCoeff_pScale, pCoeff, pCoeff_pShift_succ,
      Goldilocks.toNat_one, Nat.one_mul, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.add_zero,
      Nat.mod_eq_of_lt (Goldilocks.toNat_lt _)]
  · simp only [pMul, pCoeff_pAdd, pCoeff_pScale, pCoeff, pCoeff_pShift_succ,
      Goldilocks.toNat_one, Nat.one_mul, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.add_zero,
      Nat.mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
  · simp only [pMul, pCoeff_pAdd, pCoeff_pScale, pCoeff, pCoeff_pShift_succ,
      Goldilocks.toNat_one, Nat.one_mul, Nat.add_zero,
      Nat.mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
    rw [Nat.add_assoc]
  · simp only [pMul, pCoeff_pAdd, pCoeff_pScale, pCoeff, pCoeff_pShift_succ, pCoeff_pShift_zero,
      Goldilocks.toNat_one, Nat.one_mul, Nat.add_zero,
      Nat.mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
    rw [Nat.add_assoc]
  · simp only [pMul, pCoeff_pAdd, pCoeff_pScale, pCoeff, pCoeff_pShift_succ, pCoeff_pShift_zero,
      Nat.add_zero, Nat.mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
  · simp only [pMul, pCoeff_pAdd, pCoeff_pScale, pCoeff, pCoeff_pShift_zero,
      Nat.add_zero, Nat.mod_mod]

/-- No degree-2 polynomial divides `X^5 - 3` over `𝔽_p`. -/
private theorem no_deg2_factor (f h : List Goldilocks) (hf : HasDeg f 2) (hh : HasDeg h 3)
    (heq : pEquiv polyX5Sub3 (pMul f h)) : False := by
  let f2 := pCoeffG f 2
  have hf2Ne : f2.toNat ≠ 0 := by rw [pCoeffG_toNat]; exact hf.1
  obtain ⟨invF2, _, hinvF2⟩ := exists_goldilocks_inv hf2Ne
  let fm := pScale invF2 f
  let hm := pScale f2 h
  have hprod : pEquiv polyX5Sub3 (pMul fm hm) := fun i => by
    rw [heq i]
    have h1 : pEquiv (pMul fm hm) (pScale (Goldilocks.mul invF2 f2) (pMul f h)) := fun j => by
      rw [pMul_pScale_left_equiv invF2 f hm j, pScale_equiv_congr invF2 (pMul_comm_equiv f hm) j,
        pScale_equiv_congr invF2 (pMul_pScale_left_equiv f2 h f) j,
        pScale_equiv_congr invF2 (pScale_equiv_congr f2 (pMul_comm_equiv h f)) j,
        pCoeff_pScale, pCoeff_pScale, pCoeff_pScale, Goldilocks.toNat_mul,
        Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]
    rw [h1 i, hinvF2, pCoeff_pScale, Goldilocks.toNat_one,
      Nat.one_mul, Nat.mod_eq_of_lt (pCoeff_lt _ _)]
  let b := pCoeffG fm 0
  let a := pCoeffG fm 1
  let e := pCoeffG hm 0
  let d := pCoeffG hm 1
  let c := pCoeffG hm 2
  let m3 := pCoeffG hm 3
  have hfm2 : pCoeff fm 2 = 1 := by
    rw [pCoeff_pScale, ← pCoeffG_toNat f 2, ← Goldilocks.toNat_mul, hinvF2, Goldilocks.toNat_one]
  have hfmGt : ∀ i, 2 < i → pCoeff fm i = 0 := fun i hi => by
    rw [pCoeff_pScale, hf.2 i hi, Nat.mul_zero, Nat.zero_mod]
  have hhmGt : ∀ i, 3 < i → pCoeff hm i = 0 := fun i hi => by
    rw [pCoeff_pScale, hh.2 i hi, Nat.mul_zero, Nat.zero_mod]
  have hfmEq : pEquiv fm [b, a, Goldilocks.one] := fun i => by
    match i with
    | 0 => exact (pCoeffG_toNat fm 0).symm
    | 1 => exact (pCoeffG_toNat fm 1).symm
    | 2 => exact hfm2
    | i + 3 => exact hfmGt (i + 3) (by omega)
  have hhmEq : pEquiv hm [e, d, c, m3] := fun i => by
    match i with
    | 0 => exact (pCoeffG_toNat hm 0).symm
    | 1 => exact (pCoeffG_toNat hm 1).symm
    | 2 => exact (pCoeffG_toNat hm 2).symm
    | 3 => exact (pCoeffG_toNat hm 3).symm
    | i + 4 => exact hhmGt (i + 4) (by omega)
  have hprod5 : pEquiv polyX5Sub3 (pMul [b, a, Goldilocks.one] [e, d, c, m3]) :=
    fun i => (hprod i).trans (pMul_equiv_congr hfmEq hhmEq i)
  obtain ⟨h5, h4, h3, h2, h1, h0⟩ := pCoeff_quad_cubic b a e d c m3
  have hm3 : m3.toNat = 1 := by
    have hp5 := hprod5 5
    rw [h5] at hp5
    exact hp5.symm
  have hc4 : (a.toNat + c.toNat) % modulus = 0 := by
    have hp4 := hprod5 4
    rw [h4, hm3, Nat.mul_one] at hp4
    exact hp4.symm
  have hc3 : (b.toNat + a.toNat * c.toNat + d.toNat) % modulus = 0 := by
    have hp3 := hprod5 3
    rw [h3, hm3, Nat.mul_one] at hp3
    exact hp3.symm
  have hc2 : (b.toNat * c.toNat + a.toNat * d.toNat + e.toNat) % modulus = 0 := by
    have hp2 := hprod5 2
    rw [h2] at hp2
    exact hp2.symm
  have hc1 : (b.toNat * d.toNat + a.toNat * e.toNat) % modulus = 0 := by
    have hp1 := hprod5 1
    rw [h1] at hp1
    exact hp1.symm
  have hc0 : (b.toNat * e.toNat + 3) % modulus = 0 := by
    have hp0 := hprod5 0
    rw [h0] at hp0
    change neg3.toNat = (b.toNat * e.toNat) % modulus at hp0
    rw [neg3_toNat] at hp0
    rw [Nat.add_mod, ← hp0]
    decide
  exact no_deg2_factor_nat a.toNat b.toNat c.toNat d.toNat e.toNat
    (Goldilocks.toNat_lt a) (Goldilocks.toNat_lt b) hc4 hc3 hc2 hc1 hc0

/-- Every nonzero element `a : Fp5` has a multiplicative inverse in `Fp5`. -/
private theorem exists_inv_of_nonzero {a : Fp5} (ha : a.IsNonZero) :
    ∃ b : Fp5, mul a b = one := by
  let pa : List Goldilocks := [a.c0, a.c1, a.c2, a.c3, a.c4]
  have hpaNz : ¬ pZero pa := by
    intro hz
    rcases ha with h | h | h | h | h
    · exact h (hz 0)
    · exact h (hz 1)
    · exact h (hz 2)
    · exact h (hz 3)
    · exact h (hz 4)
  rcases pDeg_exists pa with hz | ⟨da, hda⟩
  · exact False.elim (hpaNz hz)
  · have hdaLe : da ≤ 4 := Nat.le_of_not_lt fun hgt => by
      have : pCoeff pa da = 0 := by
        match da with
        | 0 | 1 | 2 | 3 | 4 => omega
        | _ + 5 => rfl
      exact hda.1 this
    obtain ⟨u, v, g, dg, hdg, hgdvd5, hgdvda, hbez⟩ := pBezout_exists da polyX5Sub3 pa hda
    rcases hgdvda with ⟨ha', hpaEq⟩
    have hdgLe4 : dg ≤ 4 := by
      rcases pDeg_exists ha' with hz' | ⟨dha', hdha'⟩
      · exfalso
        have : pCoeff pa da = 0 := by
          have hzEq : pEquiv ha' [] := hz'
          rw [hpaEq da, pMul_comm_equiv g ha' da, pMul_equiv_congr_left g hzEq da]; rfl
        exact hda.1 this
      · have htop := pCoeff_pMul_top g ha' dg dha' hdg hdha'
        have hEqDeg : da = dg + dha' := hasDeg_unique hda
          ⟨by rw [hpaEq]; exact htop.1, fun i hi => by rw [hpaEq]; exact htop.2 i hi⟩
        omega
    rcases hgdvd5 with ⟨h, h5Eq⟩
    rcases pDeg_exists h with hz' | ⟨dh, hdh⟩
    · exfalso
      have : pCoeff polyX5Sub3 5 = 0 := by
        have hzEq : pEquiv h [] := hz'
        rw [h5Eq 5, pMul_comm_equiv g h 5, pMul_equiv_congr_left g hzEq 5]; rfl
      exact hasDeg_polyX5Sub3.1 this
    · have htop := pCoeff_pMul_top g h dg dh hdg hdh
      have hsum5 : dg + dh = 5 := (hasDeg_unique hasDeg_polyX5Sub3
        ⟨by rw [h5Eq]; exact htop.1, fun i hi => by rw [h5Eq]; exact htop.2 i hi⟩).symm
      have hdg0 : dg = 0 := by
        match dg with
        | 0 => rfl
        | 1 => exact False.elim (no_deg1_factor g h hdg (by rw [show dh = 4 by omega] at hdh; exact hdh) h5Eq)
        | 2 => exact False.elim (no_deg2_factor g h hdg (by rw [show dh = 3 by omega] at hdh; exact hdh) h5Eq)
        | 3 => exact False.elim (no_deg2_factor h g (by rw [show dh = 2 by omega] at hdh; exact hdh) hdg
            (fun i => (h5Eq i).trans (pMul_comm_equiv g h i)))
        | 4 => exact False.elim (no_deg1_factor h g (by rw [show dh = 1 by omega] at hdh; exact hdh) hdg
            (fun i => (h5Eq i).trans (pMul_comm_equiv g h i)))
        | _ + 5 => omega
      subst hdg0
      let c := pCoeffG g 0
      have hcNe : c.toNat ≠ 0 := by rw [pCoeffG_toNat]; exact hdg.1
      obtain ⟨invC, _, hinvC⟩ := exists_goldilocks_inv hcNe
      have hgEq : pEquiv g [c] := fun i => by
        cases i with
        | zero => exact (pCoeffG_toNat g 0).symm
        | succ i => exact hdg.2 (i + 1) (by omega)
      have hmod := modX5Sub3_congr _ _ (fun i => (hbez i).trans (hgEq i))
      rw [modX5Sub3_pAdd, modX5Sub3_pMul, modX5Sub3_pMul, modX5Sub3_polyX5Sub3, mul_zero,
        zero_add, modX5Sub3_of_list5 a] at hmod
      have hmodC : modX5Sub3 [c] = ofBase c := by
        change add (ofBase c) (mulX zero) = ofBase c
        rw [mulX_zero, add_zero, canonicalize_of_canonical (canonical_ofBase c)]
      rw [hmodC, mul_canonicalize_right, canonicalize_of_canonical (canonical_mul _ _)] at hmod
      refine ⟨mulBase invC (modX5Sub3 v), ?_⟩
      rw [mul_comm, mulBase_mul, hmod]
      apply ext_of_toNat (canonical_mulBase invC (ofBase c)) canonical_one
      · unfold mulBase ofBase one; dsimp only
        rw [Goldilocks.toNat_mul, Goldilocks.toNat_canonicalize, ← Goldilocks.toNat_mul, hinvC]
      · unfold mulBase ofBase one; dsimp only; rw [Goldilocks.mul_zero]
      · unfold mulBase ofBase one; dsimp only; rw [Goldilocks.mul_zero]
      · unfold mulBase ofBase one; dsimp only; rw [Goldilocks.mul_zero]
      · unfold mulBase ofBase one; dsimp only; rw [Goldilocks.mul_zero]

/-- **Nonzero `Fp5` elements have nonzero norm in `𝔽_p`.** -/
theorem norm_ne_zero {a : Fp5} (ha : a.IsNonZero) : (norm a).toNat ≠ 0 := by
  obtain ⟨b, hab⟩ := exists_inv_of_nonzero ha
  have hn := congrArg norm hab
  rw [norm_mul, norm_one] at hn
  intro h0
  have hz := congrArg Goldilocks.toNat hn
  rw [Goldilocks.toNat_mul, h0, Nat.zero_mul, Nat.zero_mod, Goldilocks.toNat_one] at hz
  omega

/-- **`Fp5` multiplicative inverse cancellation**: `a * inv a = 1` for every nonzero `a : Fp5`. -/
theorem mul_inv_cancel {a : Fp5} (ha : a.IsNonZero) : mul a (inv a) = one := by
  have hnormNe := norm_ne_zero ha
  have hinvEq : inv a = mulBase (Goldilocks.inv (norm a)) (frobeniusChain a) := rfl
  rw [hinvEq, mul_comm, mulBase_mul, mul_comm (frobeniusChain a) a,
    mul_frobeniusChain_eq_ofBase a]
  apply ext_of_toNat (canonical_mulBase _ _) canonical_one
  · unfold mulBase ofBase one; dsimp only
    rw [Goldilocks.toNat_mul, Goldilocks.toNat_canonicalize, ← Goldilocks.toNat_mul,
      Goldilocks.inv_mul_cancel hnormNe]
  · unfold mulBase ofBase one; dsimp only; rw [Goldilocks.mul_zero]
  · unfold mulBase ofBase one; dsimp only; rw [Goldilocks.mul_zero]
  · unfold mulBase ofBase one; dsimp only; rw [Goldilocks.mul_zero]
  · unfold mulBase ofBase one; dsimp only; rw [Goldilocks.mul_zero]

theorem inv_mul_cancel {a : Fp5} (ha : a.IsNonZero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv_cancel ha]

theorem inv_zero : inv zero = zero := by
  have hinvEq : inv zero = mulBase (Goldilocks.inv (norm zero)) (frobeniusChain zero) := rfl
  have hf0 : frobenius zero = zero := by
    apply ext_of_toNat (canonical_frobenius zero) canonical_zero
    · unfold frobenius zero; dsimp only; rw [Goldilocks.toNat_canonicalize]
    · unfold frobenius zero; dsimp only; rw [Goldilocks.zero_mul]
    · unfold frobenius zero; dsimp only; rw [Goldilocks.zero_mul]
    · unfold frobenius zero; dsimp only; rw [Goldilocks.zero_mul]
    · unfold frobenius zero; dsimp only; rw [Goldilocks.zero_mul]
  have hf20 : frobenius2 zero = zero := by rw [frobenius2_eq, hf0, hf0]
  have hc0 : frobeniusChain zero = zero := by
    unfold frobeniusChain; dsimp only; rw [hf0, hf0, zero_mul, hf20, zero_mul]
  rw [hinvEq, hc0]
  apply ext_of_toNat (canonical_mulBase _ _) canonical_zero
  all_goals unfold mulBase zero; dsimp only; rw [Goldilocks.mul_zero]

end Fp5
end IxMP.Field
