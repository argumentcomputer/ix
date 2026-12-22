import IxMP.Field.Goldilocks

/-!
# Certified Goldilocks Sextic Extension `Fp6` (`IxMP.Field.Fp6`)

Unboxed 6-limb binomial extension field `𝔽_{p^6} = 𝔽_p[X] / (X^6 - 7)` over the Goldilocks prime
`p = 2^64 - 2^32 + 1`, with non-residue `w = 7`.

- `mul`, `sqr`, `norm`, and `inv` accumulate 160-bit `(lo, hi, ov)` sums across products and reduce
  once per limb via `Goldilocks.reduce160`, with `X^6 = 7` handled in the 160-bit accumulator.
- `mulByW` multiplies an `Fp6` element by the non-residue `w = 7` (via `Goldilocks` single-fold
  `mul7`); `mulX` multiplies by the extension generator `X` modulo `X^6 - 7`.
- `frobenius` applies the Frobenius endomorphism `φ(x) = x^p` via the primitive 6th root of unity
  `ζ = 7^((p - 1) / 6) mod p = 0xfffffffe00000002` (certified via `checkPow16`).
- `inv` computes `a⁻¹ = N(a)⁻¹ · φ(a)φ²(a)φ³(a)φ⁴(a)φ⁵(a)` where `N(a) ∈ 𝔽_p`, factored through
  the cubic subfield as `f3 = φ³(a)`, `t0 = a · f3`, `adj = f3 · φ(t0) · φ²(t0)`.
- Irreducibility of `X^6 - 7` over `𝔽_p` is established via the quadratic-cubic tower
  `𝔽_p ⊂ K = 𝔽_p[Y]/(Y^2 - 7) ⊂ L = K[Z]/(Z^3 - Y) ≅ 𝔽_p[X]/(X^6 - 7)`, using
  `goldilocks_primRoot` to prove `7` is neither a square nor a cube in `𝔽_p`, and `N_{K/𝔽_p}(Y) = -7`
  to prove `Y` is not a cube in `K`.
-/

set_option autoImplicit false

namespace IxMP.Field

/-- Unboxed 6-limb element `c0 + c1·X + c2·X² + c3·X³ + c4·X⁴ + c5·X⁵ ∈ 𝔽_p[X]/(X^6 - 7)`. -/
structure Fp6 where
  c0 : Goldilocks
  c1 : Goldilocks
  c2 : Goldilocks
  c3 : Goldilocks
  c4 : Goldilocks
  c5 : Goldilocks
  deriving DecidableEq, Repr, BEq

namespace Fp6

open Goldilocks IxMP.Word IxMP.Spec

/-- The binomial non-residue `w = 7` of `𝔽_p[X]/(X^6 - 7)`. -/
@[inline] def W : Goldilocks := ⟨7⟩

/-- Every limb is canonical (`< p`). -/
def Canonical (a : Fp6) : Prop :=
  a.c0.Canonical ∧ a.c1.Canonical ∧ a.c2.Canonical ∧
  a.c3.Canonical ∧ a.c4.Canonical ∧ a.c5.Canonical

/-- Canonicalize all 6 limbs into `[0, p)`. -/
@[inline] def canonicalize (a : Fp6) : Fp6 :=
  ⟨a.c0.canonicalize, a.c1.canonicalize, a.c2.canonicalize,
   a.c3.canonicalize, a.c4.canonicalize, a.c5.canonicalize⟩

/-- Semantic 6-tuple of residues in `[0, p)`. -/
def toTuple (a : Fp6) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (a.c0.toNat, a.c1.toNat, a.c2.toNat, a.c3.toNat, a.c4.toNat, a.c5.toNat)

/-- Nonzero predicate modulo `p`. -/
def IsNonZero (a : Fp6) : Prop :=
  a.c0.toNat ≠ 0 ∨ a.c1.toNat ≠ 0 ∨ a.c2.toNat ≠ 0 ∨
  a.c3.toNat ≠ 0 ∨ a.c4.toNat ≠ 0 ∨ a.c5.toNat ≠ 0

@[inline] def zero : Fp6 :=
  ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.zero,
   Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

@[inline] def one : Fp6 :=
  ⟨Goldilocks.one, Goldilocks.zero, Goldilocks.zero,
   Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

@[inline] def ofBase (x : Goldilocks) : Fp6 :=
  ⟨x.canonicalize, Goldilocks.zero, Goldilocks.zero,
   Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

/-- Multiply a Goldilocks element by `7` via a single 64×64 wide product (`hi ≤ 6`) and one
`ε`-fold (`hi * 2^64 ≡ hi * ε`). Works unconditionally for non-canonical inputs. -/
@[inline] def mul7 (a : Goldilocks) : Goldilocks :=
  let hi := mulWideHi a.val 7
  let lo := mulWideLo a.val 7
  let t := hi * EPSILON
  let s := lo + t
  let c := addCarryOut lo t 0
  if c < 1 then ⟨canonicalizeU64 s⟩
  else ⟨s + EPSILON⟩

/-- Addition in `Fp6`. -/
@[inline] def add (a b : Fp6) : Fp6 :=
  ⟨Goldilocks.add a.c0 b.c0, Goldilocks.add a.c1 b.c1, Goldilocks.add a.c2 b.c2,
   Goldilocks.add a.c3 b.c3, Goldilocks.add a.c4 b.c4, Goldilocks.add a.c5 b.c5⟩

/-- Subtraction in `Fp6`. -/
@[inline] def sub (a b : Fp6) : Fp6 :=
  ⟨Goldilocks.sub a.c0 b.c0, Goldilocks.sub a.c1 b.c1, Goldilocks.sub a.c2 b.c2,
   Goldilocks.sub a.c3 b.c3, Goldilocks.sub a.c4 b.c4, Goldilocks.sub a.c5 b.c5⟩

/-- Negation in `Fp6`. -/
@[inline] def neg (a : Fp6) : Fp6 :=
  ⟨Goldilocks.neg a.c0, Goldilocks.neg a.c1, Goldilocks.neg a.c2,
   Goldilocks.neg a.c3, Goldilocks.neg a.c4, Goldilocks.neg a.c5⟩

/-- Scalar multiplication by `s ∈ 𝔽_p`. -/
@[inline] def mulBase (s : Goldilocks) (a : Fp6) : Fp6 :=
  ⟨Goldilocks.mul s a.c0, Goldilocks.mul s a.c1, Goldilocks.mul s a.c2,
   Goldilocks.mul s a.c3, Goldilocks.mul s a.c4, Goldilocks.mul s a.c5⟩

/-- Multiply by the non-residue `w = 7 ∈ 𝔽_p`. -/
@[inline] def mulByW (a : Fp6) : Fp6 :=
  ⟨mul7 a.c0, mul7 a.c1, mul7 a.c2, mul7 a.c3, mul7 a.c4, mul7 a.c5⟩

/-- Multiply by `X` modulo `X^6 - 7`: `(c0, c1, c2, c3, c4, c5) ↦ (7·c5, c0, c1, c2, c3, c4)`. -/
@[inline] def mulX (a : Fp6) : Fp6 :=
  ⟨mul7 a.c5, a.c0.canonicalize, a.c1.canonicalize,
   a.c2.canonicalize, a.c3.canonicalize, a.c4.canonicalize⟩

/-- Unboxed 160-bit unsigned accumulator `lo + hi * 2^64 + ov * 2^128` for lazy Goldilocks
reduction across multi-product sums. -/
private structure Acc160 where
  lo : UInt64
  hi : UInt64
  ov : UInt64

@[inline] private def mul160 (a b : UInt64) : Acc160 :=
  let hiP := IxMP.Word.mulWideHi a b
  let loP := IxMP.Word.mulWideLo a b
  ⟨loP, hiP, 0⟩

@[inline] private def add160 (a b : Acc160) : Acc160 :=
  let lo := IxMP.Word.addCarryLo a.lo b.lo 0
  let c0 := IxMP.Word.addCarryOut a.lo b.lo 0
  let hi := IxMP.Word.addCarryLo a.hi b.hi c0
  let c1 := IxMP.Word.addCarryOut a.hi b.hi c0
  let ov := IxMP.Word.addCarryLo a.ov b.ov c1
  ⟨lo, hi, ov⟩

@[inline] private def mulAdd160 (acc : Acc160) (a b : UInt64) : Acc160 :=
  let hiP := IxMP.Word.mulWideHi a b
  let loP := IxMP.Word.mulWideLo a b
  let lo := IxMP.Word.addCarryLo acc.lo loP 0
  let c0 := IxMP.Word.addCarryOut acc.lo loP 0
  let hi := IxMP.Word.addCarryLo acc.hi hiP c0
  let c1 := IxMP.Word.addCarryOut acc.hi hiP c0
  let ov := IxMP.Word.addCarryLo acc.ov 0 c1
  ⟨lo, hi, ov⟩

@[inline] private def dbl160 (a : Acc160) : Acc160 :=
  add160 a a

@[inline] private def mul7_160 (a : Acc160) : Acc160 :=
  let a2 := dbl160 a
  let a4 := dbl160 a2
  add160 a (add160 a2 a4)

@[inline] private def reduceAcc160 (x : Acc160) : Goldilocks :=
  Goldilocks.reduce160 x.lo x.hi x.ov

/-- `c0` limb of `a * b` in `Fp6`, shared by `mul`, `norm`, and `inv`. -/
@[inline] private def mulC0 (a b : Fp6) : Goldilocks :=
  let w0 := mul160 a.c1.val b.c5.val
  let w1 := mulAdd160 w0 a.c2.val b.c4.val
  let w2 := mulAdd160 w1 a.c3.val b.c3.val
  let w3 := mulAdd160 w2 a.c4.val b.c2.val
  let w4 := mulAdd160 w3 a.c5.val b.c1.val
  reduceAcc160 (add160 (mul160 a.c0.val b.c0.val) (mul7_160 w4))

/-- Multiplication in `𝔽_p[X] / (X^6 - 7)` using lazy 160-bit accumulators (6 reductions). -/
def mul (a b : Fp6) : Fp6 :=
  let d0 := mulC0 a b
  let u1 := mulAdd160 (mul160 a.c0.val b.c1.val) a.c1.val b.c0.val
  let w1 := mulAdd160
    (mulAdd160 (mulAdd160 (mul160 a.c2.val b.c5.val) a.c3.val b.c4.val) a.c4.val b.c3.val)
    a.c5.val b.c2.val
  let d1 := reduceAcc160 (add160 u1 (mul7_160 w1))
  let u2 := mulAdd160 (mulAdd160 (mul160 a.c0.val b.c2.val) a.c1.val b.c1.val) a.c2.val b.c0.val
  let w2 := mulAdd160 (mulAdd160 (mul160 a.c3.val b.c5.val) a.c4.val b.c4.val) a.c5.val b.c3.val
  let d2 := reduceAcc160 (add160 u2 (mul7_160 w2))
  let u3 := mulAdd160
    (mulAdd160 (mulAdd160 (mul160 a.c0.val b.c3.val) a.c1.val b.c2.val) a.c2.val b.c1.val)
    a.c3.val b.c0.val
  let w3 := mulAdd160 (mul160 a.c4.val b.c5.val) a.c5.val b.c4.val
  let d3 := reduceAcc160 (add160 u3 (mul7_160 w3))
  let u4 := mulAdd160
    (mulAdd160
      (mulAdd160 (mulAdd160 (mul160 a.c0.val b.c4.val) a.c1.val b.c3.val) a.c2.val b.c2.val)
      a.c3.val b.c1.val)
    a.c4.val b.c0.val
  let d4 := reduceAcc160 (add160 u4 (mul7_160 (mul160 a.c5.val b.c5.val)))
  let u5 := mulAdd160
    (mulAdd160
      (mulAdd160
        (mulAdd160 (mulAdd160 (mul160 a.c0.val b.c5.val) a.c1.val b.c4.val) a.c2.val b.c3.val)
        a.c3.val b.c2.val)
      a.c4.val b.c1.val)
    a.c5.val b.c0.val
  let d5 := reduceAcc160 u5
  ⟨d0, d1, d2, d3, d4, d5⟩

/-- Dedicated squaring in `Fp6` (21 base multiplies, 6 lazy 160-bit reductions). -/
def sqr (a : Fp6) : Fp6 :=
  let d0 := reduceAcc160 (add160 (mul160 a.c0.val a.c0.val)
    (mul7_160 (mulAdd160 (dbl160 (mulAdd160 (mul160 a.c1.val a.c5.val) a.c2.val a.c4.val))
      a.c3.val a.c3.val)))
  let d1 := reduceAcc160 (add160 (dbl160 (mul160 a.c0.val a.c1.val))
    (mul7_160 (dbl160 (mulAdd160 (mul160 a.c2.val a.c5.val) a.c3.val a.c4.val))))
  let d2 := reduceAcc160 (add160
    (mulAdd160 (dbl160 (mul160 a.c0.val a.c2.val)) a.c1.val a.c1.val)
    (mul7_160 (mulAdd160 (dbl160 (mul160 a.c3.val a.c5.val)) a.c4.val a.c4.val)))
  let d3 := reduceAcc160 (add160
    (dbl160 (mulAdd160 (mul160 a.c0.val a.c3.val) a.c1.val a.c2.val))
    (mul7_160 (dbl160 (mul160 a.c4.val a.c5.val))))
  let d4 := reduceAcc160 (add160
    (mulAdd160 (dbl160 (mulAdd160 (mul160 a.c0.val a.c4.val) a.c1.val a.c3.val))
      a.c2.val a.c2.val)
    (mul7_160 (mul160 a.c5.val a.c5.val)))
  let d5 := reduceAcc160
    (dbl160 (mulAdd160 (mulAdd160 (mul160 a.c0.val a.c5.val) a.c1.val a.c4.val) a.c2.val a.c3.val))
  ⟨d0, d1, d2, d3, d4, d5⟩

/-- Powers of the primitive 6th root of unity `ζ = 7^((p - 1) / 6) mod p = 0xfffffffe00000002`,
constructed from 32-bit halves so no `Nat` literal reaches `2^63`. -/
@[inline] def Z1 : Goldilocks := ⟨((0xfffffffe : UInt64) <<< 32) ||| 0x00000002⟩
@[inline] def Z2 : Goldilocks := ⟨((0xfffffffe : UInt64) <<< 32) ||| 0x00000001⟩
@[inline] def Z3 : Goldilocks := ⟨((0xffffffff : UInt64) <<< 32) ||| 0x00000000⟩
@[inline] def Z4 : Goldilocks := ⟨((0x00000000 : UInt64) <<< 32) ||| 0xffffffff⟩
@[inline] def Z5 : Goldilocks := ⟨((0x00000001 : UInt64) <<< 32) ||| 0x00000000⟩

/-- Frobenius endomorphism `φ(x) = x^p` on `𝔽_p[X]/(X^6 - 7)`. -/
@[inline] def frobenius (a : Fp6) : Fp6 :=
  ⟨a.c0.canonicalize, Goldilocks.mul a.c1 Z1, Goldilocks.mul a.c2 Z2,
   Goldilocks.mul a.c3 Z3, Goldilocks.mul a.c4 Z4, Goldilocks.mul a.c5 Z5⟩

/-- Twice-iterated Frobenius `φ²(x) = x^(p²)`. -/
@[inline] def frobenius2 (a : Fp6) : Fp6 :=
  ⟨a.c0.canonicalize, Goldilocks.mul a.c1 Z2, Goldilocks.mul a.c2 Z4,
   a.c3.canonicalize, Goldilocks.mul a.c4 Z2, Goldilocks.mul a.c5 Z4⟩

/-- Thrice-iterated Frobenius `φ³(x) = x^(p³)`, negating the odd limbs since `ζ³ = -1`. -/
@[inline] def frobenius3 (a : Fp6) : Fp6 :=
  ⟨a.c0.canonicalize, Goldilocks.neg a.c1, a.c2.canonicalize,
   Goldilocks.neg a.c3, a.c4.canonicalize, Goldilocks.neg a.c5⟩

/-- Iterated Frobenius `φ^k(x) = x^(p^k)` in `O(1)` via `k % 6`. -/
def frobeniusN (k : Nat) (a : Fp6) : Fp6 :=
  match k % 6 with
  | 0 => canonicalize a
  | 1 => frobenius a
  | 2 => frobenius2 a
  | 3 => frobenius3 a
  | 4 => frobenius (frobenius3 a)
  | _ => frobenius2 (frobenius3 a)

/-- Conjugate product `φ(a) · φ²(a) · φ³(a) · φ⁴(a) · φ⁵(a)` factored through the cubic subfield
`t0 = a · φ³(a)` using 3 `Fp6` multiplies. -/
def frobeniusChain (a : Fp6) : Fp6 :=
  let f3 := frobenius3 a
  let t0 := mul a f3
  let t1 := frobenius t0
  let t2 := frobenius t1
  mul f3 (mul t1 t2)

/-- Norm `N(a) ∈ 𝔽_p` (`c0` coefficient of `a · frobeniusChain a`, whose other 5 limbs vanish). -/
def norm (a : Fp6) : Goldilocks :=
  mulC0 a (frobeniusChain a)

/-- Frobenius-based multiplicative inverse in `Fp6`. Returns `0` for `0`. -/
def inv (a : Fp6) : Fp6 :=
  let t := frobeniusChain a
  mulBase (Goldilocks.inv (mulC0 a t)) t

/-- Binary exponentiation `a ^ e` in `Fp6`. -/
def powLoop (acc base : Fp6) : Nat → Fp6
  | 0 => acc
  | e + 1 =>
    let e' := e + 1
    let acc' := if e' % 2 = 1 then mul acc base else acc
    powLoop acc' (sqr base) (e' / 2)
termination_by e => e

def pow (a : Fp6) (e : Nat) : Fp6 := powLoop one a e

instance : Inhabited Fp6 := ⟨zero⟩
instance : Zero Fp6 := ⟨zero⟩
instance : One Fp6 := ⟨one⟩
instance : Add Fp6 := ⟨add⟩
instance : Sub Fp6 := ⟨sub⟩
instance : Neg Fp6 := ⟨neg⟩
instance : Mul Fp6 := ⟨mul⟩
instance : Pow Fp6 Nat := ⟨pow⟩

/-! ## Basic Component & Canonical Lemmas -/

theorem z1_toNat : Z1.toNat = 18446744065119617026 := by decide
theorem z2_toNat : Z2.toNat = 18446744065119617025 := by decide
theorem z3_toNat : Z3.toNat = 18446744069414584320 := by decide
theorem z4_toNat : Z4.toNat = 4294967295 := by decide
theorem z5_toNat : Z5.toNat = 4294967296 := by decide

theorem mul7_spec (a : Goldilocks) :
    (mul7 a).Canonical ∧ (mul7 a).toNat = (7 * a.toNat) % modulus := by
  unfold mul7
  dsimp only
  have haLt := UInt64.toNat_lt a.val
  let lo := mulWideLo a.val 7
  let hi := mulWideHi a.val 7
  have hp : lo.toNat + hi.toNat * 2 ^ 64 = a.val.toNat * 7 := by
    have h := mulWide_spec a.val 7
    rw [show (7 : UInt64).toNat = 7 from rfl] at h
    exact h
  have hloLt := UInt64.toNat_lt lo
  have hhiLt : hi.toNat ≤ 6 := by omega
  let t := hi * EPSILON
  have htN : t.toNat = hi.toNat * (2 ^ 32 - 1) := by
    dsimp only [t]; rw [UInt64.toNat_mul, epsilon_toNat]; exact Nat.mod_eq_of_lt (by omega)
  have hc := addCarryOut_toNat lo t 0
  rw [show carryOf (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at hc
  by_cases hlt : addCarryOut lo t 0 < 1
  · rw [ite_eq_left hlt]
    have hc0 : (addCarryOut lo t 0).toNat = 0 := by
      have := UInt64.lt_iff_toNat_lt.mp hlt; have h1 : (1 : UInt64).toNat = 1 := rfl; omega
    rw [hc0] at hc
    have hsum : lo.toNat + t.toNat < 2 ^ 64 := by omega
    refine ⟨canonicalizeU64_lt (lo + t), ?_⟩
    unfold Goldilocks.toNat
    dsimp only
    rw [canonicalizeU64_toNat, Nat.mod_mod, UInt64.toNat_add, Nat.mod_eq_of_lt hsum,
      Nat.mul_mod_mod]
    dsimp only [modulus, goldilocksMod]
    omega
  · rw [ite_eq_right hlt]
    have hcNe : (addCarryOut lo t 0).toNat ≠ 0 := fun hz => hlt (by
      apply UInt64.lt_iff_toNat_lt.mpr; have h1 : (1 : UInt64).toNat = 1 := rfl; omega)
    have hsum : 2 ^ 64 ≤ lo.toNat + t.toNat := by omega
    have hsN : (lo + t).toNat = lo.toNat + t.toNat - 2 ^ 64 := by
      rw [UInt64.toNat_add]; omega
    have hfinN : (lo + t + EPSILON).toNat = lo.toNat + t.toNat + (2 ^ 32 - 1) - 2 ^ 64 := by
      rw [UInt64.toNat_add, hsN, epsilon_toNat]; omega
    have hcan : (⟨lo + t + EPSILON⟩ : Goldilocks).Canonical := by
      unfold Goldilocks.Canonical; dsimp only; rw [hfinN]
      dsimp only [modulus, goldilocksMod]; omega
    refine ⟨hcan, ?_⟩
    rw [toNat_eq_val_of_canonical hcan]
    dsimp only
    rw [hfinN]
    unfold Goldilocks.toNat
    rw [Nat.mul_mod_mod]
    dsimp only [modulus, goldilocksMod]
    omega

theorem canonical_mul7 (a : Goldilocks) : (mul7 a).Canonical := (mul7_spec a).1
theorem toNat_mul7 (a : Goldilocks) : (mul7 a).toNat = (7 * a.toNat) % modulus := (mul7_spec a).2

theorem mul7_eq_mul (x : Goldilocks) : mul7 x = Goldilocks.mul W x := by
  apply eq_of_toNat_eq (canonical_mul7 x) (Goldilocks.canonical_mul W x)
  rw [toNat_mul7, Goldilocks.toNat_mul]; rfl

theorem canonical_zero : zero.Canonical := by
  unfold zero Canonical; dsimp only
  exact ⟨Goldilocks.canonical_zero, Goldilocks.canonical_zero, Goldilocks.canonical_zero,
   Goldilocks.canonical_zero, Goldilocks.canonical_zero, Goldilocks.canonical_zero⟩

theorem canonical_one : one.Canonical := by
  unfold one Canonical; dsimp only
  exact ⟨Goldilocks.canonical_one, Goldilocks.canonical_zero, Goldilocks.canonical_zero,
   Goldilocks.canonical_zero, Goldilocks.canonical_zero, Goldilocks.canonical_zero⟩

theorem canonical_canonicalize (a : Fp6) : (canonicalize a).Canonical := by
  unfold canonicalize Canonical; dsimp only
  exact ⟨Goldilocks.canonical_canonicalize a.c0, Goldilocks.canonical_canonicalize a.c1,
   Goldilocks.canonical_canonicalize a.c2, Goldilocks.canonical_canonicalize a.c3,
   Goldilocks.canonical_canonicalize a.c4, Goldilocks.canonical_canonicalize a.c5⟩

theorem canonical_ofBase (x : Goldilocks) : (ofBase x).Canonical := by
  unfold ofBase Canonical; dsimp only
  exact ⟨Goldilocks.canonical_canonicalize x, Goldilocks.canonical_zero, Goldilocks.canonical_zero,
   Goldilocks.canonical_zero, Goldilocks.canonical_zero, Goldilocks.canonical_zero⟩

theorem canonical_add (a b : Fp6) : (add a b).Canonical := by
  unfold add Canonical; dsimp only
  exact ⟨Goldilocks.canonical_add a.c0 b.c0, Goldilocks.canonical_add a.c1 b.c1,
   Goldilocks.canonical_add a.c2 b.c2, Goldilocks.canonical_add a.c3 b.c3,
   Goldilocks.canonical_add a.c4 b.c4, Goldilocks.canonical_add a.c5 b.c5⟩

theorem canonical_sub (a b : Fp6) : (sub a b).Canonical := by
  unfold sub Canonical; dsimp only
  exact ⟨Goldilocks.canonical_sub a.c0 b.c0, Goldilocks.canonical_sub a.c1 b.c1,
   Goldilocks.canonical_sub a.c2 b.c2, Goldilocks.canonical_sub a.c3 b.c3,
   Goldilocks.canonical_sub a.c4 b.c4, Goldilocks.canonical_sub a.c5 b.c5⟩

theorem canonical_neg (a : Fp6) : (neg a).Canonical := by
  unfold neg Canonical; dsimp only
  exact ⟨Goldilocks.canonical_neg a.c0, Goldilocks.canonical_neg a.c1,
   Goldilocks.canonical_neg a.c2, Goldilocks.canonical_neg a.c3,
   Goldilocks.canonical_neg a.c4, Goldilocks.canonical_neg a.c5⟩

theorem canonical_mulBase (s : Goldilocks) (a : Fp6) : (mulBase s a).Canonical := by
  unfold mulBase Canonical; dsimp only
  exact ⟨Goldilocks.canonical_mul s a.c0, Goldilocks.canonical_mul s a.c1,
   Goldilocks.canonical_mul s a.c2, Goldilocks.canonical_mul s a.c3,
   Goldilocks.canonical_mul s a.c4, Goldilocks.canonical_mul s a.c5⟩

theorem canonical_mulByW (a : Fp6) : (mulByW a).Canonical := by
  unfold mulByW Canonical; dsimp only
  exact ⟨canonical_mul7 a.c0, canonical_mul7 a.c1, canonical_mul7 a.c2,
   canonical_mul7 a.c3, canonical_mul7 a.c4, canonical_mul7 a.c5⟩

theorem canonical_mulX (a : Fp6) : (mulX a).Canonical := by
  unfold mulX Canonical; dsimp only
  exact ⟨canonical_mul7 a.c5, Goldilocks.canonical_canonicalize a.c0,
   Goldilocks.canonical_canonicalize a.c1, Goldilocks.canonical_canonicalize a.c2,
   Goldilocks.canonical_canonicalize a.c3, Goldilocks.canonical_canonicalize a.c4⟩

theorem canonical_mul (a b : Fp6) : (mul a b).Canonical := by
  unfold mul mulC0 reduceAcc160 Canonical; dsimp only
  exact ⟨Goldilocks.reduce160_canonical _ _ _, Goldilocks.reduce160_canonical _ _ _,
   Goldilocks.reduce160_canonical _ _ _, Goldilocks.reduce160_canonical _ _ _,
   Goldilocks.reduce160_canonical _ _ _, Goldilocks.reduce160_canonical _ _ _⟩

theorem canonical_sqr (a : Fp6) : (sqr a).Canonical := by
  unfold sqr reduceAcc160 Canonical; dsimp only
  exact ⟨Goldilocks.reduce160_canonical _ _ _, Goldilocks.reduce160_canonical _ _ _,
   Goldilocks.reduce160_canonical _ _ _, Goldilocks.reduce160_canonical _ _ _,
   Goldilocks.reduce160_canonical _ _ _, Goldilocks.reduce160_canonical _ _ _⟩

theorem canonical_frobenius (a : Fp6) : (frobenius a).Canonical := by
  unfold frobenius Canonical; dsimp only
  exact ⟨Goldilocks.canonical_canonicalize a.c0, Goldilocks.canonical_mul a.c1 Z1,
   Goldilocks.canonical_mul a.c2 Z2, Goldilocks.canonical_mul a.c3 Z3,
   Goldilocks.canonical_mul a.c4 Z4, Goldilocks.canonical_mul a.c5 Z5⟩

theorem canonical_frobenius2 (a : Fp6) : (frobenius2 a).Canonical := by
  unfold frobenius2 Canonical; dsimp only
  exact ⟨Goldilocks.canonical_canonicalize a.c0, Goldilocks.canonical_mul a.c1 Z2,
   Goldilocks.canonical_mul a.c2 Z4, Goldilocks.canonical_canonicalize a.c3,
   Goldilocks.canonical_mul a.c4 Z2, Goldilocks.canonical_mul a.c5 Z4⟩

theorem canonical_frobenius3 (a : Fp6) : (frobenius3 a).Canonical := by
  unfold frobenius3 Canonical; dsimp only
  exact ⟨Goldilocks.canonical_canonicalize a.c0, Goldilocks.canonical_neg a.c1,
   Goldilocks.canonical_canonicalize a.c2, Goldilocks.canonical_neg a.c3,
   Goldilocks.canonical_canonicalize a.c4, Goldilocks.canonical_neg a.c5⟩

theorem canonical_frobeniusN (k : Nat) (a : Fp6) : (frobeniusN k a).Canonical := by
  unfold frobeniusN
  split
  · exact canonical_canonicalize a
  · exact canonical_frobenius a
  · exact canonical_frobenius2 a
  · exact canonical_frobenius3 a
  · exact canonical_frobenius _
  · exact canonical_frobenius2 _

theorem canonical_norm (a : Fp6) : (norm a).Canonical := by
  unfold norm mulC0 reduceAcc160; dsimp only
  exact Goldilocks.reduce160_canonical _ _ _

theorem canonical_inv (a : Fp6) : (inv a).Canonical := by
  unfold inv; dsimp only; apply canonical_mulBase

private theorem canonical_powLoop (e : Nat) :
    ∀ (acc base : Fp6), acc.Canonical → (powLoop acc base e).Canonical := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro acc base hacc
    match e with
    | 0 => unfold powLoop; exact hacc
    | e + 1 =>
      rw [powLoop.eq_2]
      have hlt : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by decide)
      apply ih ((e + 1) / 2) hlt
      split
      · exact canonical_mul acc base
      · exact hacc

theorem canonical_pow (a : Fp6) (e : Nat) : (pow a e).Canonical :=
  canonical_powLoop e one a canonical_one

theorem ext_of_toNat {a b : Fp6} (ha : a.Canonical) (hb : b.Canonical)
    (h0 : a.c0.toNat = b.c0.toNat) (h1 : a.c1.toNat = b.c1.toNat) (h2 : a.c2.toNat = b.c2.toNat)
    (h3 : a.c3.toNat = b.c3.toNat) (h4 : a.c4.toNat = b.c4.toNat) (h5 : a.c5.toNat = b.c5.toNat) :
    a = b := by
  cases a; cases b
  congr 1
  · exact eq_of_toNat_eq ha.1 hb.1 h0
  · exact eq_of_toNat_eq ha.2.1 hb.2.1 h1
  · exact eq_of_toNat_eq ha.2.2.1 hb.2.2.1 h2
  · exact eq_of_toNat_eq ha.2.2.2.1 hb.2.2.2.1 h3
  · exact eq_of_toNat_eq ha.2.2.2.2.1 hb.2.2.2.2.1 h4
  · exact eq_of_toNat_eq ha.2.2.2.2.2 hb.2.2.2.2.2 h5

private theorem canonicalize_of_canonical_gl {x : Goldilocks} (hx : x.Canonical) :
    x.canonicalize = x :=
  eq_of_toNat_eq (Goldilocks.canonical_canonicalize x) hx (Goldilocks.toNat_canonicalize x)

theorem canonicalize_of_canonical {a : Fp6} (ha : a.Canonical) : canonicalize a = a := by
  cases a
  unfold canonicalize
  dsimp only
  rw [canonicalize_of_canonical_gl ha.1, canonicalize_of_canonical_gl ha.2.1,
    canonicalize_of_canonical_gl ha.2.2.1, canonicalize_of_canonical_gl ha.2.2.2.1,
    canonicalize_of_canonical_gl ha.2.2.2.2.1, canonicalize_of_canonical_gl ha.2.2.2.2.2]

/-! ## 160-Bit Accumulator Specs & Component Multiplication Formulas -/

private theorem modEq_add {x1 y1 x2 y2 : Nat}
    (h1 : x1 % modulus = y1 % modulus) (h2 : x2 % modulus = y2 % modulus) :
    (x1 + x2) % modulus = (y1 + y2) % modulus := by
  rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

private theorem modEq_mul {x1 y1 x2 y2 : Nat}
    (h1 : x1 % modulus = y1 % modulus) (h2 : x2 % modulus = y2 % modulus) :
    (x1 * x2) % modulus = (y1 * y2) % modulus := by
  rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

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

private theorem mul7_160_spec {a : Acc160} {k : Nat}
    (ha : a.val < k * 2 ^ 128) (hkB : 7 * k < 2 ^ 64) :
    (mul7_160 a).val = 7 * a.val ∧ (mul7_160 a).val < (7 * k) * 2 ^ 128 := by
  have ⟨hv2, hlt2⟩ := dbl160_spec ha (by omega)
  have ⟨hv4, hlt4⟩ := dbl160_spec hlt2 (by omega)
  have ⟨hv6, hlt6⟩ := add160_spec hlt2 hlt4 (by omega)
  have ⟨hv7, hlt7⟩ := add160_spec ha hlt6 (by omega)
  unfold mul7_160
  dsimp only
  rw [hv7, hv6, hv4, hv2] at hlt7 ⊢
  have h7a : a.val + (2 * a.val + 2 * (2 * a.val)) = 7 * a.val := by omega
  have h7k : k + (2 * k + 2 * (2 * k)) = 7 * k := by omega
  rw [h7a] at hlt7 ⊢
  rw [h7k] at hlt7
  exact ⟨rfl, hlt7⟩

private theorem reduceAcc160_toNat {x : Acc160} {k : Nat}
    (hx : x.val < k * 2 ^ 128) (hk : k ≤ 2 ^ 32 - 1) :
    (reduceAcc160 x).toNat = x.val % modulus :=
  Goldilocks.reduce160_toNat x.lo x.hi x.ov
    (Nat.lt_of_lt_of_le (Acc160.ov_lt_of_val_lt hx) hk)

private theorem toNat_mul_c0 (a b : Fp6) :
    (mul a b).c0.toNat =
      (a.c0.toNat * b.c0.toNat +
        7 * (a.c1.toNat * b.c5.toNat + a.c2.toNat * b.c4.toNat +
             a.c3.toNat * b.c3.toNat + a.c4.toNat * b.c2.toNat +
             a.c5.toNat * b.c1.toNat)) % modulus := by
  unfold mul mulC0; dsimp only
  have ⟨hw0, hlt0⟩ := mul160_spec a.c1.val b.c5.val
  have ⟨hw1, hlt1⟩ := mulAdd160_spec hlt0 (by decide) a.c2.val b.c4.val
  have ⟨hw2, hlt2⟩ := mulAdd160_spec hlt1 (by decide) a.c3.val b.c3.val
  have ⟨hw3, hlt3⟩ := mulAdd160_spec hlt2 (by decide) a.c4.val b.c2.val
  have ⟨hw4, hlt4⟩ := mulAdd160_spec hlt3 (by decide) a.c5.val b.c1.val
  have ⟨h7v, h7lt⟩ := mul7_160_spec hlt4 (by decide)
  have ⟨hu0, hult0⟩ := mul160_spec a.c0.val b.c0.val
  have ⟨hsv, hslt⟩ := add160_spec hult0 h7lt (by decide)
  rw [reduceAcc160_toNat hslt (by decide), hsv, hu0, h7v, hw4, hw3, hw2, hw1, hw0]
  exact modEq_add (modEq_val_mul _ _)
    (modEq_mul rfl (modEq_add (modEq_add (modEq_add (modEq_add
      (modEq_val_mul _ _) (modEq_val_mul _ _)) (modEq_val_mul _ _))
      (modEq_val_mul _ _)) (modEq_val_mul _ _)))

private theorem toNat_mul_c1 (a b : Fp6) :
    (mul a b).c1.toNat =
      (a.c0.toNat * b.c1.toNat + a.c1.toNat * b.c0.toNat +
        7 * (a.c2.toNat * b.c5.toNat + a.c3.toNat * b.c4.toNat +
             a.c4.toNat * b.c3.toNat + a.c5.toNat * b.c2.toNat)) % modulus := by
  unfold mul; dsimp only
  have ⟨hu0, hult0⟩ := mul160_spec a.c0.val b.c1.val
  have ⟨hu1, hult1⟩ := mulAdd160_spec hult0 (by decide) a.c1.val b.c0.val
  have ⟨hw0, hlt0⟩ := mul160_spec a.c2.val b.c5.val
  have ⟨hw1, hlt1⟩ := mulAdd160_spec hlt0 (by decide) a.c3.val b.c4.val
  have ⟨hw2, hlt2⟩ := mulAdd160_spec hlt1 (by decide) a.c4.val b.c3.val
  have ⟨hw3, hlt3⟩ := mulAdd160_spec hlt2 (by decide) a.c5.val b.c2.val
  have ⟨h7v, h7lt⟩ := mul7_160_spec hlt3 (by decide)
  have ⟨hsv, hslt⟩ := add160_spec hult1 h7lt (by decide)
  rw [reduceAcc160_toNat hslt (by decide), hsv, hu1, hu0, h7v, hw3, hw2, hw1, hw0]
  exact modEq_add (modEq_add (modEq_val_mul _ _) (modEq_val_mul _ _))
    (modEq_mul rfl (modEq_add (modEq_add (modEq_add
      (modEq_val_mul _ _) (modEq_val_mul _ _)) (modEq_val_mul _ _)) (modEq_val_mul _ _)))

private theorem toNat_mul_c2 (a b : Fp6) :
    (mul a b).c2.toNat =
      (a.c0.toNat * b.c2.toNat + a.c1.toNat * b.c1.toNat + a.c2.toNat * b.c0.toNat +
        7 * (a.c3.toNat * b.c5.toNat + a.c4.toNat * b.c4.toNat +
             a.c5.toNat * b.c3.toNat)) % modulus := by
  unfold mul; dsimp only
  have ⟨hu0, hult0⟩ := mul160_spec a.c0.val b.c2.val
  have ⟨hu1, hult1⟩ := mulAdd160_spec hult0 (by decide) a.c1.val b.c1.val
  have ⟨hu2, hult2⟩ := mulAdd160_spec hult1 (by decide) a.c2.val b.c0.val
  have ⟨hw0, hlt0⟩ := mul160_spec a.c3.val b.c5.val
  have ⟨hw1, hlt1⟩ := mulAdd160_spec hlt0 (by decide) a.c4.val b.c4.val
  have ⟨hw2, hlt2⟩ := mulAdd160_spec hlt1 (by decide) a.c5.val b.c3.val
  have ⟨h7v, h7lt⟩ := mul7_160_spec hlt2 (by decide)
  have ⟨hsv, hslt⟩ := add160_spec hult2 h7lt (by decide)
  rw [reduceAcc160_toNat hslt (by decide), hsv, hu2, hu1, hu0, h7v, hw2, hw1, hw0]
  exact modEq_add (modEq_add (modEq_add (modEq_val_mul _ _) (modEq_val_mul _ _)) (modEq_val_mul _ _))
    (modEq_mul rfl (modEq_add (modEq_add (modEq_val_mul _ _) (modEq_val_mul _ _)) (modEq_val_mul _ _)))

private theorem toNat_mul_c3 (a b : Fp6) :
    (mul a b).c3.toNat =
      (a.c0.toNat * b.c3.toNat + a.c1.toNat * b.c2.toNat +
       a.c2.toNat * b.c1.toNat + a.c3.toNat * b.c0.toNat +
        7 * (a.c4.toNat * b.c5.toNat + a.c5.toNat * b.c4.toNat)) % modulus := by
  unfold mul; dsimp only
  have ⟨hu0, hult0⟩ := mul160_spec a.c0.val b.c3.val
  have ⟨hu1, hult1⟩ := mulAdd160_spec hult0 (by decide) a.c1.val b.c2.val
  have ⟨hu2, hult2⟩ := mulAdd160_spec hult1 (by decide) a.c2.val b.c1.val
  have ⟨hu3, hult3⟩ := mulAdd160_spec hult2 (by decide) a.c3.val b.c0.val
  have ⟨hw0, hlt0⟩ := mul160_spec a.c4.val b.c5.val
  have ⟨hw1, hlt1⟩ := mulAdd160_spec hlt0 (by decide) a.c5.val b.c4.val
  have ⟨h7v, h7lt⟩ := mul7_160_spec hlt1 (by decide)
  have ⟨hsv, hslt⟩ := add160_spec hult3 h7lt (by decide)
  rw [reduceAcc160_toNat hslt (by decide), hsv, hu3, hu2, hu1, hu0, h7v, hw1, hw0]
  exact modEq_add (modEq_add (modEq_add (modEq_add (modEq_val_mul _ _) (modEq_val_mul _ _))
      (modEq_val_mul _ _)) (modEq_val_mul _ _))
    (modEq_mul rfl (modEq_add (modEq_val_mul _ _) (modEq_val_mul _ _)))

private theorem toNat_mul_c4 (a b : Fp6) :
    (mul a b).c4.toNat =
      (a.c0.toNat * b.c4.toNat + a.c1.toNat * b.c3.toNat +
       a.c2.toNat * b.c2.toNat + a.c3.toNat * b.c1.toNat + a.c4.toNat * b.c0.toNat +
        7 * (a.c5.toNat * b.c5.toNat)) % modulus := by
  unfold mul; dsimp only
  have ⟨hu0, hult0⟩ := mul160_spec a.c0.val b.c4.val
  have ⟨hu1, hult1⟩ := mulAdd160_spec hult0 (by decide) a.c1.val b.c3.val
  have ⟨hu2, hult2⟩ := mulAdd160_spec hult1 (by decide) a.c2.val b.c2.val
  have ⟨hu3, hult3⟩ := mulAdd160_spec hult2 (by decide) a.c3.val b.c1.val
  have ⟨hu4, hult4⟩ := mulAdd160_spec hult3 (by decide) a.c4.val b.c0.val
  have ⟨hw0, hlt0⟩ := mul160_spec a.c5.val b.c5.val
  have ⟨h7v, h7lt⟩ := mul7_160_spec hlt0 (by decide)
  have ⟨hsv, hslt⟩ := add160_spec hult4 h7lt (by decide)
  rw [reduceAcc160_toNat hslt (by decide), hsv, hu4, hu3, hu2, hu1, hu0, h7v, hw0]
  exact modEq_add (modEq_add (modEq_add (modEq_add (modEq_add
      (modEq_val_mul _ _) (modEq_val_mul _ _)) (modEq_val_mul _ _))
      (modEq_val_mul _ _)) (modEq_val_mul _ _))
    (modEq_mul rfl (modEq_val_mul _ _))

private theorem toNat_mul_c5 (a b : Fp6) :
    (mul a b).c5.toNat =
      (a.c0.toNat * b.c5.toNat + a.c1.toNat * b.c4.toNat +
       a.c2.toNat * b.c3.toNat + a.c3.toNat * b.c2.toNat +
       a.c4.toNat * b.c1.toNat + a.c5.toNat * b.c0.toNat) % modulus := by
  unfold mul; dsimp only
  have ⟨hu0, hult0⟩ := mul160_spec a.c0.val b.c5.val
  have ⟨hu1, hult1⟩ := mulAdd160_spec hult0 (by decide) a.c1.val b.c4.val
  have ⟨hu2, hult2⟩ := mulAdd160_spec hult1 (by decide) a.c2.val b.c3.val
  have ⟨hu3, hult3⟩ := mulAdd160_spec hult2 (by decide) a.c3.val b.c2.val
  have ⟨hu4, hult4⟩ := mulAdd160_spec hult3 (by decide) a.c4.val b.c1.val
  have ⟨hu5, hult5⟩ := mulAdd160_spec hult4 (by decide) a.c5.val b.c0.val
  rw [reduceAcc160_toNat hult5 (by decide), hu5, hu4, hu3, hu2, hu1, hu0]
  exact modEq_add (modEq_add (modEq_add (modEq_add (modEq_add
      (modEq_val_mul _ _) (modEq_val_mul _ _)) (modEq_val_mul _ _))
      (modEq_val_mul _ _)) (modEq_val_mul _ _)) (modEq_val_mul _ _)

/-! ## Additive & Scalar Ring Laws -/

theorem add_comm (a b : Fp6) : add a b = add b a := by
  unfold add; simp only [Goldilocks.add_comm]

theorem add_assoc (a b c : Fp6) : add (add a b) c = add a (add b c) := by
  unfold add; simp only [Goldilocks.add_assoc]

theorem zero_add (a : Fp6) : add zero a = canonicalize a := by
  unfold add zero canonicalize; simp only [Goldilocks.zero_add]

theorem add_zero (a : Fp6) : add a zero = canonicalize a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : Fp6) : add a (neg a) = zero := by
  unfold add neg zero; simp only [Goldilocks.add_neg_cancel]

theorem sub_eq_add_neg (a b : Fp6) : sub a b = add a (neg b) := by
  unfold sub add neg; simp only [Goldilocks.sub_eq_add_neg]

theorem mulBase_add (s : Goldilocks) (a b : Fp6) :
    mulBase s (add a b) = add (mulBase s a) (mulBase s b) := by
  unfold mulBase add; simp only [Goldilocks.mul_add]

theorem mulByW_eq_mulBase (a : Fp6) : mulByW a = mulBase W a := by
  unfold mulByW mulBase; simp only [mul7_eq_mul]

theorem mul_canonicalize_left (a b : Fp6) : mul (canonicalize a) b = mul a b := by
  apply ext_of_toNat (canonical_mul _ _) (canonical_mul _ _)
  · rw [toNat_mul_c0, toNat_mul_c0]; simp only [canonicalize, Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c1, toNat_mul_c1]; simp only [canonicalize, Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c2, toNat_mul_c2]; simp only [canonicalize, Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c3, toNat_mul_c3]; simp only [canonicalize, Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c4, toNat_mul_c4]; simp only [canonicalize, Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c5, toNat_mul_c5]; simp only [canonicalize, Goldilocks.toNat_canonicalize]

theorem mul_canonicalize_right (a b : Fp6) : mul a (canonicalize b) = mul a b := by
  apply ext_of_toNat (canonical_mul _ _) (canonical_mul _ _)
  · rw [toNat_mul_c0, toNat_mul_c0]; simp only [canonicalize, Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c1, toNat_mul_c1]; simp only [canonicalize, Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c2, toNat_mul_c2]; simp only [canonicalize, Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c3, toNat_mul_c3]; simp only [canonicalize, Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c4, toNat_mul_c4]; simp only [canonicalize, Goldilocks.toNat_canonicalize]
  · rw [toNat_mul_c5, toNat_mul_c5]; simp only [canonicalize, Goldilocks.toNat_canonicalize]

theorem sqr_eq_mul (a : Fp6) : sqr a = mul a a := by
  apply ext_of_toNat (canonical_sqr a) (canonical_mul a a)
  · unfold sqr; dsimp only
    have ⟨h00, hl00⟩ := mul160_spec a.c0.val a.c0.val
    have ⟨h15, hl15⟩ := mul160_spec a.c1.val a.c5.val
    have ⟨h24, hl24⟩ := mulAdd160_spec hl15 (by decide) a.c2.val a.c4.val
    have ⟨hd, hld⟩ := dbl160_spec hl24 (by decide)
    have ⟨h33, hl33⟩ := mulAdd160_spec hld (by decide) a.c3.val a.c3.val
    have ⟨h7, hl7⟩ := mul7_160_spec hl33 (by decide)
    have ⟨hs, hls⟩ := add160_spec hl00 hl7 (by decide)
    rw [reduceAcc160_toNat hls (by decide), toNat_mul_c0, hs, h00, h7, h33, hd, h24, h15]
    rw [show a.c0.val.toNat * a.c0.val.toNat + 7 * (2 * (a.c1.val.toNat * a.c5.val.toNat +
        a.c2.val.toNat * a.c4.val.toNat) + a.c3.val.toNat * a.c3.val.toNat) =
        a.c0.val.toNat * a.c0.val.toNat + 7 * (a.c1.val.toNat * a.c5.val.toNat +
        a.c2.val.toNat * a.c4.val.toNat + a.c3.val.toNat * a.c3.val.toNat +
        a.c4.val.toNat * a.c2.val.toNat + a.c5.val.toNat * a.c1.val.toNat) by
      rw [Nat.mul_comm a.c4.val.toNat, Nat.mul_comm a.c5.val.toNat]; omega]
    exact modEq_add (modEq_val_mul _ _)
      (modEq_mul rfl (modEq_add (modEq_add (modEq_add (modEq_add
        (modEq_val_mul _ _) (modEq_val_mul _ _)) (modEq_val_mul _ _))
        (modEq_val_mul _ _)) (modEq_val_mul _ _)))
  · unfold sqr; dsimp only
    have ⟨h01, hl01⟩ := mul160_spec a.c0.val a.c1.val
    have ⟨hd01, hld01⟩ := dbl160_spec hl01 (by decide)
    have ⟨h25, hl25⟩ := mul160_spec a.c2.val a.c5.val
    have ⟨h34, hl34⟩ := mulAdd160_spec hl25 (by decide) a.c3.val a.c4.val
    have ⟨hd, hld⟩ := dbl160_spec hl34 (by decide)
    have ⟨h7, hl7⟩ := mul7_160_spec hld (by decide)
    have ⟨hs, hls⟩ := add160_spec hld01 hl7 (by decide)
    rw [reduceAcc160_toNat hls (by decide), toNat_mul_c1, hs, hd01, h01, h7, hd, h34, h25]
    rw [show 2 * (a.c0.val.toNat * a.c1.val.toNat) + 7 * (2 * (a.c2.val.toNat * a.c5.val.toNat +
        a.c3.val.toNat * a.c4.val.toNat)) =
        a.c0.val.toNat * a.c1.val.toNat + a.c1.val.toNat * a.c0.val.toNat +
        7 * (a.c2.val.toNat * a.c5.val.toNat + a.c3.val.toNat * a.c4.val.toNat +
        a.c4.val.toNat * a.c3.val.toNat + a.c5.val.toNat * a.c2.val.toNat) by
      rw [Nat.mul_comm a.c1.val.toNat, Nat.mul_comm a.c4.val.toNat, Nat.mul_comm a.c5.val.toNat]; omega]
    exact modEq_add (modEq_add (modEq_val_mul _ _) (modEq_val_mul _ _))
      (modEq_mul rfl (modEq_add (modEq_add (modEq_add
        (modEq_val_mul _ _) (modEq_val_mul _ _)) (modEq_val_mul _ _)) (modEq_val_mul _ _)))
  · unfold sqr; dsimp only
    have ⟨h02, hl02⟩ := mul160_spec a.c0.val a.c2.val
    have ⟨hd02, hld02⟩ := dbl160_spec hl02 (by decide)
    have ⟨h11, hl11⟩ := mulAdd160_spec hld02 (by decide) a.c1.val a.c1.val
    have ⟨h35, hl35⟩ := mul160_spec a.c3.val a.c5.val
    have ⟨hd35, hld35⟩ := dbl160_spec hl35 (by decide)
    have ⟨h44, hl44⟩ := mulAdd160_spec hld35 (by decide) a.c4.val a.c4.val
    have ⟨h7, hl7⟩ := mul7_160_spec hl44 (by decide)
    have ⟨hs, hls⟩ := add160_spec hl11 hl7 (by decide)
    rw [reduceAcc160_toNat hls (by decide), toNat_mul_c2, hs, h11, hd02, h02, h7, h44, hd35, h35]
    rw [show 2 * (a.c0.val.toNat * a.c2.val.toNat) + a.c1.val.toNat * a.c1.val.toNat +
        7 * (2 * (a.c3.val.toNat * a.c5.val.toNat) + a.c4.val.toNat * a.c4.val.toNat) =
        a.c0.val.toNat * a.c2.val.toNat + a.c1.val.toNat * a.c1.val.toNat +
        a.c2.val.toNat * a.c0.val.toNat +
        7 * (a.c3.val.toNat * a.c5.val.toNat + a.c4.val.toNat * a.c4.val.toNat +
        a.c5.val.toNat * a.c3.val.toNat) by
      rw [Nat.mul_comm a.c2.val.toNat, Nat.mul_comm a.c5.val.toNat]; omega]
    exact modEq_add (modEq_add (modEq_add (modEq_val_mul _ _) (modEq_val_mul _ _)) (modEq_val_mul _ _))
      (modEq_mul rfl (modEq_add (modEq_add (modEq_val_mul _ _) (modEq_val_mul _ _)) (modEq_val_mul _ _)))
  · unfold sqr; dsimp only
    have ⟨h03, hl03⟩ := mul160_spec a.c0.val a.c3.val
    have ⟨h12, hl12⟩ := mulAdd160_spec hl03 (by decide) a.c1.val a.c2.val
    have ⟨hd12, hld12⟩ := dbl160_spec hl12 (by decide)
    have ⟨h45, hl45⟩ := mul160_spec a.c4.val a.c5.val
    have ⟨hd45, hld45⟩ := dbl160_spec hl45 (by decide)
    have ⟨h7, hl7⟩ := mul7_160_spec hld45 (by decide)
    have ⟨hs, hls⟩ := add160_spec hld12 hl7 (by decide)
    rw [reduceAcc160_toNat hls (by decide), toNat_mul_c3, hs, hd12, h12, h03, h7, hd45, h45]
    rw [show 2 * (a.c0.val.toNat * a.c3.val.toNat + a.c1.val.toNat * a.c2.val.toNat) +
        7 * (2 * (a.c4.val.toNat * a.c5.val.toNat)) =
        a.c0.val.toNat * a.c3.val.toNat + a.c1.val.toNat * a.c2.val.toNat +
        a.c2.val.toNat * a.c1.val.toNat + a.c3.val.toNat * a.c0.val.toNat +
        7 * (a.c4.val.toNat * a.c5.val.toNat + a.c5.val.toNat * a.c4.val.toNat) by
      rw [Nat.mul_comm a.c2.val.toNat, Nat.mul_comm a.c3.val.toNat, Nat.mul_comm a.c5.val.toNat]; omega]
    exact modEq_add (modEq_add (modEq_add (modEq_add (modEq_val_mul _ _) (modEq_val_mul _ _))
        (modEq_val_mul _ _)) (modEq_val_mul _ _))
      (modEq_mul rfl (modEq_add (modEq_val_mul _ _) (modEq_val_mul _ _)))
  · unfold sqr; dsimp only
    have ⟨h04, hl04⟩ := mul160_spec a.c0.val a.c4.val
    have ⟨h13, hl13⟩ := mulAdd160_spec hl04 (by decide) a.c1.val a.c3.val
    have ⟨hd13, hld13⟩ := dbl160_spec hl13 (by decide)
    have ⟨h22, hl22⟩ := mulAdd160_spec hld13 (by decide) a.c2.val a.c2.val
    have ⟨h55, hl55⟩ := mul160_spec a.c5.val a.c5.val
    have ⟨h7, hl7⟩ := mul7_160_spec hl55 (by decide)
    have ⟨hs, hls⟩ := add160_spec hl22 hl7 (by decide)
    rw [reduceAcc160_toNat hls (by decide), toNat_mul_c4, hs, h22, hd13, h13, h04, h7, h55]
    rw [show 2 * (a.c0.val.toNat * a.c4.val.toNat + a.c1.val.toNat * a.c3.val.toNat) +
        a.c2.val.toNat * a.c2.val.toNat + 7 * (a.c5.val.toNat * a.c5.val.toNat) =
        a.c0.val.toNat * a.c4.val.toNat + a.c1.val.toNat * a.c3.val.toNat +
        a.c2.val.toNat * a.c2.val.toNat + a.c3.val.toNat * a.c1.val.toNat +
        a.c4.val.toNat * a.c0.val.toNat + 7 * (a.c5.val.toNat * a.c5.val.toNat) by
      rw [Nat.mul_comm a.c3.val.toNat, Nat.mul_comm a.c4.val.toNat]; omega]
    exact modEq_add (modEq_add (modEq_add (modEq_add (modEq_add
        (modEq_val_mul _ _) (modEq_val_mul _ _)) (modEq_val_mul _ _))
        (modEq_val_mul _ _)) (modEq_val_mul _ _))
      (modEq_mul rfl (modEq_val_mul _ _))
  · unfold sqr; dsimp only
    have ⟨h05, hl05⟩ := mul160_spec a.c0.val a.c5.val
    have ⟨h14, hl14⟩ := mulAdd160_spec hl05 (by decide) a.c1.val a.c4.val
    have ⟨h23, hl23⟩ := mulAdd160_spec hl14 (by decide) a.c2.val a.c3.val
    have ⟨hd, hld⟩ := dbl160_spec hl23 (by decide)
    rw [reduceAcc160_toNat hld (by decide), toNat_mul_c5, hd, h23, h14, h05]
    rw [show 2 * (a.c0.val.toNat * a.c5.val.toNat + a.c1.val.toNat * a.c4.val.toNat +
        a.c2.val.toNat * a.c3.val.toNat) =
        a.c0.val.toNat * a.c5.val.toNat + a.c1.val.toNat * a.c4.val.toNat +
        a.c2.val.toNat * a.c3.val.toNat + a.c3.val.toNat * a.c2.val.toNat +
        a.c4.val.toNat * a.c1.val.toNat + a.c5.val.toNat * a.c0.val.toNat by
      rw [Nat.mul_comm a.c3.val.toNat, Nat.mul_comm a.c4.val.toNat, Nat.mul_comm a.c5.val.toNat]; omega]
    exact modEq_add (modEq_add (modEq_add (modEq_add (modEq_add
        (modEq_val_mul _ _) (modEq_val_mul _ _)) (modEq_val_mul _ _))
        (modEq_val_mul _ _)) (modEq_val_mul _ _)) (modEq_val_mul _ _)

/-! ## Tower Field Proof: `𝔽_p ⊂ K = 𝔽_p[Y]/(Y² - 7) ⊂ L = K[Z]/(Z³ - Y) ≅ Fp6` -/

private structure FpM where
  val : Nat
  hlt : val < modulus

namespace FpM

private theorem ext {a b : FpM} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private def ofNat (n : Nat) : FpM := ⟨n % modulus, Nat.mod_lt n (by decide)⟩
private def ofGL (x : Goldilocks) : FpM := ⟨x.toNat, Goldilocks.toNat_lt x⟩
private def zero : FpM := ⟨0, by decide⟩
private def one : FpM := ⟨1, by decide⟩
private def add (a b : FpM) : FpM := ⟨(a.val + b.val) % modulus, Nat.mod_lt _ (by decide)⟩
private def neg (a : FpM) : FpM := ⟨(modulus - a.val) % modulus, Nat.mod_lt _ (by decide)⟩
private def sub (a b : FpM) : FpM := add a (neg b)
private def mul (a b : FpM) : FpM := ⟨(a.val * b.val) % modulus, Nat.mod_lt _ (by decide)⟩
private def inv (a : FpM) : FpM := ⟨a.val ^ (modulus - 2) % modulus, Nat.mod_lt _ (by decide)⟩

private instance : Zero FpM := ⟨zero⟩
private instance : One FpM := ⟨one⟩
private instance : Add FpM := ⟨add⟩
private instance : Sub FpM := ⟨sub⟩
private instance : Neg FpM := ⟨neg⟩
private instance : Mul FpM := ⟨mul⟩

private theorem add_comm (a b : FpM) : a + b = b + a :=
  ext (by change (a.val + b.val) % modulus = (b.val + a.val) % modulus; rw [Nat.add_comm])

private theorem add_assoc (a b c : FpM) : (a + b) + c = a + (b + c) :=
  ext (by
    change ((a.val + b.val) % modulus + c.val) % modulus =
      (a.val + (b.val + c.val) % modulus) % modulus
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod a.val, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_assoc])

private theorem zero_add (a : FpM) : 0 + a = a :=
  ext (by change (0 + a.val) % modulus = a.val; rw [Nat.zero_add, Nat.mod_eq_of_lt a.hlt])

private theorem add_zero (a : FpM) : a + 0 = a := by rw [add_comm, zero_add]

private theorem add_neg_cancel (a : FpM) : a + (-a) = 0 :=
  ext (by
    change (a.val + (modulus - a.val) % modulus) % modulus = 0
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h := a.hlt
    rw [show a.val + (modulus - a.val) = modulus by omega, Nat.mod_self])

private theorem neg_add_cancel (a : FpM) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]

private theorem sub_eq_add_neg (a b : FpM) : a - b = a + (-b) := rfl

private theorem neg_zero : (-0 : FpM) = 0 :=
  ext (by change (modulus - 0) % modulus = 0; rw [Nat.sub_zero, Nat.mod_self])

private theorem mul_comm (a b : FpM) : a * b = b * a :=
  ext (by change (a.val * b.val) % modulus = (b.val * a.val) % modulus; rw [Nat.mul_comm])

private theorem mul_assoc (a b c : FpM) : (a * b) * c = a * (b * c) :=
  ext (by
    change ((a.val * b.val) % modulus * c.val) % modulus =
      (a.val * ((b.val * c.val) % modulus)) % modulus
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_mod a.val, Nat.mod_mod, ← Nat.mul_mod,
      Nat.mul_assoc])

private theorem one_mul (a : FpM) : 1 * a = a :=
  ext (by change (1 * a.val) % modulus = a.val; rw [Nat.one_mul, Nat.mod_eq_of_lt a.hlt])

private theorem mul_one (a : FpM) : a * 1 = a := by rw [mul_comm, one_mul]

private theorem zero_mul (a : FpM) : 0 * a = 0 :=
  ext (by change (0 * a.val) % modulus = 0; rw [Nat.zero_mul, Nat.zero_mod])

private theorem mul_zero (a : FpM) : a * 0 = 0 := by rw [mul_comm, zero_mul]

private theorem mul_add (a b c : FpM) : a * (b + c) = a * b + a * c :=
  ext (by
    change (a.val * ((b.val + c.val) % modulus)) % modulus =
      ((a.val * b.val) % modulus + (a.val * c.val) % modulus) % modulus
    rw [Nat.mul_mod a.val, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_mod,
      ← Nat.add_mod, Nat.mul_add])

private theorem add_mul (a b c : FpM) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

private theorem mul_neg (a b : FpM) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = 0 := by rw [← mul_add, add_neg_cancel, mul_zero]
  calc a * (-b)
    _ = 0 + a * (-b) := (zero_add _).symm
    _ = (-(a * b) + a * b) + a * (-b) := by rw [neg_add_cancel]
    _ = -(a * b) + (a * b + a * (-b)) := add_assoc _ _ _
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := add_zero _

private theorem neg_mul (a b : FpM) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

private theorem neg_neg (a : FpM) : -(-a) = a := by
  calc -(-a)
    _ = 0 + -(-a) := (zero_add _).symm
    _ = (a + (-a)) + -(-a) := by rw [add_neg_cancel]
    _ = a + ((-a) + -(-a)) := add_assoc _ _ _
    _ = a + 0 := by rw [add_neg_cancel]
    _ = a := add_zero _

private theorem mul_sub (a b c : FpM) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, mul_add, mul_neg]

private theorem sub_mul (a b c : FpM) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

private theorem neg_add (a b : FpM) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0 := by
    calc (a + b) + ((-a) + (-b))
      _ = (a + (-a)) + (b + (-b)) := by
          rw [add_assoc, ← add_assoc b (-a), add_comm b (-a), add_assoc (-a) b, ← add_assoc]
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := zero_add _
  calc -(a + b)
    _ = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + ((-a) + (-b))) := by rw [h]
    _ = (-(a + b) + (a + b)) + ((-a) + (-b)) := (add_assoc _ _ _).symm
    _ = 0 + ((-a) + (-b)) := by rw [neg_add_cancel]
    _ = (-a) + (-b) := zero_add _

private theorem mul_inv_cancel {a : FpM} (ha : a ≠ 0) : a * inv a = 1 := by
  apply ext
  change (a.val * (a.val ^ (modulus - 2) % modulus)) % modulus = 1
  have hne : a.val % modulus ≠ 0 := by
    rw [Nat.mod_eq_of_lt a.hlt]
    intro hz; exact ha (ext hz)
  exact mul_inv_of_primRoot goldilocks_primRoot hne

private theorem inv_mul_cancel {a : FpM} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

private theorem mul_eq_zero_iff {a b : FpM} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    have hv : (a.val * b.val) % modulus = 0 := congrArg FpM.val h
    rcases mul_mod_eq_zero_of_primRoot goldilocks_primRoot hv with ha | hb
    · rw [Nat.mod_eq_of_lt a.hlt] at ha; exact Or.inl (ext ha)
    · rw [Nat.mod_eq_of_lt b.hlt] at hb; exact Or.inr (ext hb)
  · rintro (rfl | rfl)
    · exact zero_mul _
    · exact mul_zero _

private theorem pow_nat_eq_mod {a : FpM} (h : a * a = ofNat 7) : False := by
  have h1 : (a.val ^ 2) % modulus = 7 := by
    have := congrArg FpM.val h
    change (a.val * a.val) % modulus = 7 % modulus at this
    rw [Nat.pow_two]; exact this.trans (by decide)
  have ha0 : a.val % modulus ≠ 0 := by
    intro hz
    rw [Nat.pow_mod, hz, Nat.zero_pow (by decide), Nat.zero_mod] at h1
    omega
  have hfermat := fermat_of_primRoot goldilocks_primRoot ha0
  have heq : (7 : Nat) ^ ((modulus - 1) / 2) % modulus = 1 := by
    have hmul : 2 * ((modulus - 1) / 2) = modulus - 1 := by decide
    rw [← h1, ← Nat.pow_mod, ← Nat.pow_mul, hmul]
    exact hfermat
  exact goldilocks_primRoot.2.2 ((modulus - 1) / 2) (by decide) (by decide) heq

theorem seven_non_square_nat (r : Nat) : r ^ 2 % modulus ≠ 7 := by
  intro hr
  apply pow_nat_eq_mod (a := ofNat r)
  apply ext
  change (r % modulus * (r % modulus)) % modulus = 7 % modulus
  rw [← Nat.mul_mod, ← Nat.pow_two, hr]; decide

theorem seven_non_cube_nat (r : Nat) : r ^ 3 % modulus ≠ 7 := by
  intro hr
  have hr0 : r % modulus ≠ 0 := by
    intro hz
    rw [Nat.pow_mod, hz, Nat.zero_pow (by decide), Nat.zero_mod] at hr
    omega
  have hfermat := fermat_of_primRoot goldilocks_primRoot hr0
  have heq : (7 : Nat) ^ ((modulus - 1) / 3) % modulus = 1 := by
    have hmul : 3 * ((modulus - 1) / 3) = modulus - 1 := by decide
    rw [← hr, ← Nat.pow_mod, ← Nat.pow_mul, hmul]
    exact hfermat
  exact goldilocks_primRoot.2.2 ((modulus - 1) / 3) (by decide) (by decide) heq

private theorem no_sqrt_7 (r : FpM) : r * r ≠ ofNat 7 := by
  intro h
  have hv : (r.val * r.val) % modulus = 7 % modulus := congrArg FpM.val h
  rw [← Nat.pow_two] at hv
  exact seven_non_square_nat r.val (hv.trans (by decide))

private theorem no_cube_7 (r : FpM) : r * r * r ≠ ofNat 7 := by
  intro h
  have hv : ((r.val * r.val) % modulus * r.val) % modulus = 7 % modulus := congrArg FpM.val h
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
    show r.val * r.val * r.val = r.val ^ 3 by
      rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_add, Nat.pow_two, Nat.pow_one]] at hv
  exact seven_non_cube_nat r.val (hv.trans (by decide))

end FpM

/-- Quadratic extension `K = 𝔽_p[Y] / (Y² - 7)`. -/
private structure K2 where
  a : FpM
  b : FpM

namespace K2

private theorem ext {x y : K2} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; cases ha; cases hb; rfl

private def seven : FpM := FpM.ofNat 7
private def zero : K2 := ⟨0, 0⟩
private def one : K2 := ⟨1, 0⟩
private def Y : K2 := ⟨0, 1⟩
private def add (x y : K2) : K2 := ⟨x.a + y.a, x.b + y.b⟩
private def neg (x : K2) : K2 := ⟨-x.a, -x.b⟩
private def sub (x y : K2) : K2 := add x (neg y)
private def mul (x y : K2) : K2 :=
  ⟨x.a * y.a + seven * (x.b * y.b), x.a * y.b + x.b * y.a⟩
private def conj (x : K2) : K2 := ⟨x.a, -x.b⟩
private def norm (x : K2) : FpM := x.a * x.a - seven * (x.b * x.b)
private def scale (s : FpM) (x : K2) : K2 := ⟨s * x.a, s * x.b⟩
private def inv (x : K2) : K2 := scale (FpM.inv (norm x)) (conj x)

private instance : Zero K2 := ⟨zero⟩
private instance : One K2 := ⟨one⟩
private instance : Add K2 := ⟨add⟩
private instance : Sub K2 := ⟨sub⟩
private instance : Neg K2 := ⟨neg⟩
private instance : Mul K2 := ⟨mul⟩

private theorem add_comm (x y : K2) : x + y = y + x :=
  ext (FpM.add_comm _ _) (FpM.add_comm _ _)

private theorem add_assoc (x y z : K2) : (x + y) + z = x + (y + z) :=
  ext (FpM.add_assoc _ _ _) (FpM.add_assoc _ _ _)

private theorem zero_add (x : K2) : 0 + x = x :=
  ext (FpM.zero_add _) (FpM.zero_add _)

private theorem add_zero (x : K2) : x + 0 = x := by rw [add_comm, zero_add]

private theorem add_neg_cancel (x : K2) : x + (-x) = 0 :=
  ext (FpM.add_neg_cancel _) (FpM.add_neg_cancel _)

private theorem neg_add_cancel (x : K2) : (-x) + x = 0 := by rw [add_comm, add_neg_cancel]

private theorem sub_eq_add_neg (x y : K2) : x - y = x + (-y) := rfl

private theorem mul_comm (x y : K2) : x * y = y * x := by
  apply ext
  · change x.a * y.a + seven * (x.b * y.b) = y.a * x.a + seven * (y.b * x.b)
    rw [FpM.mul_comm x.a, FpM.mul_comm x.b]
  · change x.a * y.b + x.b * y.a = y.a * x.b + y.b * x.a
    rw [FpM.mul_comm x.a, FpM.mul_comm x.b, FpM.add_comm]

private theorem zero_mul (x : K2) : 0 * x = 0 := by
  apply ext
  · change 0 * x.a + seven * (0 * x.b) = 0
    simp only [FpM.zero_mul, FpM.mul_zero, FpM.add_zero]
  · change 0 * x.b + 0 * x.a = 0
    simp only [FpM.zero_mul, FpM.add_zero]

private theorem mul_zero (x : K2) : x * 0 = 0 := by rw [mul_comm, zero_mul]

private theorem one_mul (x : K2) : 1 * x = x := by
  apply ext
  · change 1 * x.a + seven * (0 * x.b) = x.a
    simp only [FpM.one_mul, FpM.zero_mul, FpM.mul_zero, FpM.add_zero]
  · change 1 * x.b + 0 * x.a = x.b
    simp only [FpM.one_mul, FpM.zero_mul, FpM.add_zero]

private theorem mul_one (x : K2) : x * 1 = x := by rw [mul_comm, one_mul]

private theorem add_shuffle4 (p q r s : FpM) : (p + q) + (r + s) = (p + r) + (q + s) := by
  rw [FpM.add_assoc, ← FpM.add_assoc q r s, FpM.add_comm q r, FpM.add_assoc r q s, ← FpM.add_assoc]

private theorem mul_add (x y z : K2) : x * (y + z) = x * y + x * z := by
  apply ext
  · change x.a * (y.a + z.a) + seven * (x.b * (y.b + z.b)) =
      (x.a * y.a + seven * (x.b * y.b)) + (x.a * z.a + seven * (x.b * z.b))
    simp only [FpM.mul_add]
    exact add_shuffle4 _ _ _ _
  · change x.a * (y.b + z.b) + x.b * (y.a + z.a) =
      (x.a * y.b + x.b * y.a) + (x.a * z.b + x.b * z.a)
    simp only [FpM.mul_add]
    exact add_shuffle4 _ _ _ _

private theorem add_mul (x y z : K2) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

private theorem mul_assoc (x y z : K2) : (x * y) * z = x * (y * z) := by
  apply ext
  · change (x.a * y.a + seven * (x.b * y.b)) * z.a +
      seven * ((x.a * y.b + x.b * y.a) * z.b) =
      x.a * (y.a * z.a + seven * (y.b * z.b)) +
      seven * (x.b * (y.a * z.b + y.b * z.a))
    simp only [FpM.add_mul, FpM.mul_add, FpM.mul_assoc]
    rw [show seven * (x.a * (y.b * z.b)) = x.a * (seven * (y.b * z.b)) by
      rw [← FpM.mul_assoc, FpM.mul_comm seven x.a, FpM.mul_assoc]]
    rw [show seven * (x.b * (y.b * z.a)) = seven * (x.b * y.b) * z.a by
      rw [FpM.mul_assoc, FpM.mul_assoc]]
    rw [show seven * (x.b * (y.a * z.b)) = seven * (x.b * y.a) * z.b by
      rw [FpM.mul_assoc seven (x.b * y.a) z.b, FpM.mul_assoc x.b y.a z.b]]
    -- Rearrange `(t0 + t1) + (t2 + t3) = (t0 + t2) + (t3 + t1)`
    rw [add_shuffle4, FpM.add_comm (seven * (x.b * y.a) * z.b)]
  · change (x.a * y.a + seven * (x.b * y.b)) * z.b +
      (x.a * y.b + x.b * y.a) * z.a =
      x.a * (y.a * z.b + y.b * z.a) +
      x.b * (y.a * z.a + seven * (y.b * z.b))
    simp only [FpM.add_mul, FpM.mul_add, FpM.mul_assoc]
    rw [show seven * (x.b * (y.b * z.b)) = x.b * (seven * (y.b * z.b)) by
      rw [← FpM.mul_assoc, FpM.mul_comm seven x.b, FpM.mul_assoc]]
    rw [add_shuffle4, FpM.add_comm (x.b * (seven * (y.b * z.b)))]

private theorem mul_neg (x y : K2) : x * (-y) = -(x * y) := by
  have h : x * y + x * (-y) = 0 := by rw [← mul_add, add_neg_cancel, mul_zero]
  calc x * (-y)
    _ = 0 + x * (-y) := (zero_add _).symm
    _ = (-(x * y) + x * y) + x * (-y) := by rw [neg_add_cancel]
    _ = -(x * y) + (x * y + x * (-y)) := add_assoc _ _ _
    _ = -(x * y) + 0 := by rw [h]
    _ = -(x * y) := add_zero _

private theorem neg_mul (x y : K2) : (-x) * y = -(x * y) := by
  rw [mul_comm, mul_neg, mul_comm]

private theorem mul_sub (x y z : K2) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, sub_eq_add_neg, mul_add, mul_neg]

private theorem sub_mul (x y z : K2) : (x - y) * z = x * z - y * z := by
  rw [mul_comm, mul_sub, mul_comm z x, mul_comm z y]

private theorem neg_neg (x : K2) : -(-x) = x :=
  ext (FpM.neg_neg _) (FpM.neg_neg _)

private theorem mul_conj (x : K2) : x * conj x = ⟨norm x, 0⟩ := by
  apply ext
  · change x.a * x.a + seven * (x.b * (-x.b)) = x.a * x.a - seven * (x.b * x.b)
    rw [FpM.mul_neg, FpM.mul_neg, FpM.sub_eq_add_neg]
  · change x.a * (-x.b) + x.b * x.a = 0
    rw [FpM.mul_neg, FpM.mul_comm x.b x.a, FpM.neg_add_cancel]

private theorem k2_add_shuffle4 (p q r s : K2) : (p + q) + (r + s) = (p + r) + (q + s) := by
  rw [K2.add_assoc, ← K2.add_assoc q r s, K2.add_comm q r, K2.add_assoc r q s, ← K2.add_assoc]

private theorem conj_mul (x y : K2) : conj (x * y) = conj x * conj y := by
  apply ext
  · change x.a * y.a + seven * (x.b * y.b) = x.a * y.a + seven * ((-x.b) * (-y.b))
    have hnn : (-x.b) * (-y.b) = x.b * y.b := by rw [FpM.neg_mul, FpM.mul_neg, FpM.neg_neg]
    rw [hnn]
  · change -(x.a * y.b + x.b * y.a) = x.a * (-y.b) + (-x.b) * y.a
    rw [FpM.neg_add, FpM.mul_neg, FpM.neg_mul]

private theorem norm_mul (x y : K2) : norm (x * y) = norm x * norm y := by
  have h1 : (x * y) * conj (x * y) = (x * conj x) * (y * conj y) := by
    rw [conj_mul, mul_assoc, ← mul_assoc y (conj x) (conj y), mul_comm y (conj x),
      mul_assoc (conj x) y (conj y), ← mul_assoc]
  rw [mul_conj, mul_conj, mul_conj] at h1
  have ha := congrArg K2.a h1
  change norm (x * y) = norm x * norm y + seven * (0 * 0) at ha
  simpa only [FpM.zero_mul, FpM.mul_zero, FpM.add_zero] using ha

private theorem norm_ne_zero {x : K2} (hx : x ≠ 0) : norm x ≠ 0 := by
  intro hn
  have hsq : x.a * x.a = seven * (x.b * x.b) := by
    have h0 : x.a * x.a + -(seven * (x.b * x.b)) = 0 := hn
    calc x.a * x.a
      _ = x.a * x.a + 0 := (FpM.add_zero _).symm
      _ = x.a * x.a + (-(seven * (x.b * x.b)) + seven * (x.b * x.b)) := by rw [FpM.neg_add_cancel]
      _ = (x.a * x.a + -(seven * (x.b * x.b))) + seven * (x.b * x.b) := (FpM.add_assoc _ _ _).symm
      _ = 0 + seven * (x.b * x.b) := by rw [h0]
      _ = seven * (x.b * x.b) := FpM.zero_add _
  by_cases hb : x.b = 0
  · rw [hb, FpM.mul_zero, FpM.mul_zero] at hsq
    rcases FpM.mul_eq_zero_iff.mp hsq with ha | ha
    · exact hx (ext ha hb)
    · exact hx (ext ha hb)
  · have hinv := FpM.mul_inv_cancel hb
    have hbad : (x.a * FpM.inv x.b) * (x.a * FpM.inv x.b) = seven := by
      calc (x.a * FpM.inv x.b) * (x.a * FpM.inv x.b)
        _ = (x.a * x.a) * (FpM.inv x.b * FpM.inv x.b) := by
            rw [FpM.mul_assoc, ← FpM.mul_assoc (FpM.inv x.b) x.a, FpM.mul_comm (FpM.inv x.b) x.a,
              FpM.mul_assoc x.a, ← FpM.mul_assoc]
        _ = (seven * (x.b * x.b)) * (FpM.inv x.b * FpM.inv x.b) := by rw [hsq]
        _ = seven * ((x.b * FpM.inv x.b) * (x.b * FpM.inv x.b)) := by
            rw [FpM.mul_assoc, FpM.mul_assoc x.b x.b, ← FpM.mul_assoc x.b (FpM.inv x.b),
              FpM.mul_comm x.b (FpM.inv x.b), FpM.mul_assoc (FpM.inv x.b) x.b,
              ← FpM.mul_assoc x.b]
            rw [FpM.mul_comm (FpM.inv x.b) x.b]
        _ = seven * (1 * 1) := by rw [hinv]
        _ = seven := by rw [FpM.one_mul, FpM.mul_one]
    exact FpM.no_sqrt_7 (x.a * FpM.inv x.b) hbad

private theorem mul_inv_cancel {x : K2} (hx : x ≠ 0) : x * inv x = 1 := by
  have hn := norm_ne_zero hx
  have h1 : x * inv x = scale (FpM.inv (norm x)) (x * conj x) := by
    apply ext
    · change x.a * (FpM.inv (norm x) * x.a) + seven * (x.b * (FpM.inv (norm x) * (-x.b))) =
        FpM.inv (norm x) * (x.a * x.a + seven * (x.b * (-x.b)))
      simp only [FpM.mul_add, ← FpM.mul_assoc]
      rw [FpM.mul_comm x.a (FpM.inv (norm x)),
        FpM.mul_assoc seven x.b (FpM.inv (norm x)),
        FpM.mul_comm x.b (FpM.inv (norm x)),
        ← FpM.mul_assoc seven (FpM.inv (norm x)) x.b,
        FpM.mul_comm seven (FpM.inv (norm x))]
    · change x.a * (FpM.inv (norm x) * (-x.b)) + x.b * (FpM.inv (norm x) * x.a) =
        FpM.inv (norm x) * (x.a * (-x.b) + x.b * x.a)
      simp only [FpM.mul_add, ← FpM.mul_assoc]
      rw [FpM.mul_comm x.a (FpM.inv (norm x)), FpM.mul_comm x.b (FpM.inv (norm x))]
  rw [h1, mul_conj]
  exact ext (FpM.inv_mul_cancel hn) (FpM.mul_zero _)

private theorem inv_mul_cancel {x : K2} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm, mul_inv_cancel hx]

private theorem mul_eq_zero_iff {x y : K2} : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      calc y
        _ = 1 * y := (one_mul y).symm
        _ = (inv x * x) * y := by rw [inv_mul_cancel hx]
        _ = inv x * (x * y) := mul_assoc _ _ _
        _ = inv x * 0 := by rw [h]
        _ = 0 := mul_zero _
  · rintro (rfl | rfl)
    · exact zero_mul _
    · exact mul_zero _

/-- `Y` has no cube root in `K = 𝔽_p[Y]/(Y² - 7)` because `N(α)³ = N(Y) = -7` would give
`(-N(α))³ = 7` in `𝔽_p`, contradicting `seven_non_cube_nat`. -/
private theorem no_cube_Y (α : K2) : α * α * α ≠ Y := by
  intro h
  have hn := congrArg norm h
  rw [norm_mul, norm_mul] at hn
  have hnY : norm Y = -seven := by
    change 0 * 0 - seven * (1 * 1) = -seven
    rw [FpM.zero_mul, FpM.one_mul, FpM.mul_one, FpM.sub_eq_add_neg, FpM.zero_add]
  rw [hnY] at hn
  have hbad : (-norm α) * (-norm α) * (-norm α) = seven := by
    have hneg3 : (-norm α) * (-norm α) * (-norm α) = -(norm α * norm α * norm α) := by
      have h1 : (-norm α) * (-norm α) = norm α * norm α := by
        rw [FpM.neg_mul, FpM.mul_neg, FpM.neg_neg]
      rw [h1, FpM.mul_neg]
    rw [hneg3, hn, FpM.neg_neg]
  exact FpM.no_cube_7 (-norm α) hbad

private instance : Std.Associative (α := K2) (· + ·) := ⟨K2.add_assoc⟩
private instance : Std.Commutative (α := K2) (· + ·) := ⟨K2.add_comm⟩
private instance : Std.Associative (α := K2) (· * ·) := ⟨K2.mul_assoc⟩
private instance : Std.Commutative (α := K2) (· * ·) := ⟨K2.mul_comm⟩

end K2

/-- Cubic extension `L = K[Z] / (Z³ - Y)`, isomorphic to `𝔽_p[X]/(X^6 - 7)` via `X ↦ Z`. -/
private structure L3 where
  u : K2
  v : K2
  w : K2

namespace L3

private theorem ext {x y : L3} (hu : x.u = y.u) (hv : x.v = y.v) (hw : x.w = y.w) : x = y := by
  cases x; cases y; cases hu; cases hv; cases hw; rfl

private def zero : L3 := ⟨0, 0, 0⟩
private def one : L3 := ⟨1, 0, 0⟩
private def add (x y : L3) : L3 := ⟨x.u + y.u, x.v + y.v, x.w + y.w⟩
private def mul (x y : L3) : L3 :=
  ⟨x.u * y.u + K2.Y * (x.v * y.w + x.w * y.v),
   x.u * y.v + x.v * y.u + K2.Y * (x.w * y.w),
   x.u * y.w + x.v * y.v + x.w * y.u⟩

private instance : Zero L3 := ⟨zero⟩
private instance : One L3 := ⟨one⟩
private instance : Add L3 := ⟨add⟩
private instance : Mul L3 := ⟨mul⟩

private theorem add_comm (x y : L3) : x + y = y + x :=
  ext (K2.add_comm _ _) (K2.add_comm _ _) (K2.add_comm _ _)

private theorem k2_sum_rearr3 (a b c d e f : K2) :
    ((a + b) + c) + ((d + e) + f) = ((a + d) + (b + e)) + (c + f) := by
  calc ((a + b) + c) + ((d + e) + f)
    _ = ((a + b) + (d + e)) + (c + f) := K2.k2_add_shuffle4 _ _ _ _
    _ = ((a + d) + (b + e)) + (c + f) := by rw [K2.k2_add_shuffle4 a b d e]

private theorem k2_sum_rearr3_symm (a b c d e f : K2) :
    ((a + d) + (b + e)) + (c + f) = ((a + b) + c) + ((d + e) + f) :=
  (k2_sum_rearr3 a b c d e f).symm

private theorem mul_comm (x y : L3) : x * y = y * x := by
  apply ext
  · change x.u * y.u + K2.Y * (x.v * y.w + x.w * y.v) =
      y.u * x.u + K2.Y * (y.v * x.w + y.w * x.v)
    ac_rfl
  · change x.u * y.v + x.v * y.u + K2.Y * (x.w * y.w) =
      y.u * x.v + y.v * x.u + K2.Y * (y.w * x.w)
    ac_rfl
  · change x.u * y.w + x.v * y.v + x.w * y.u =
      y.u * x.w + y.v * x.v + y.w * x.u
    ac_rfl

private theorem zero_mul (x : L3) : 0 * x = 0 := by
  apply ext
  · change 0 * x.u + K2.Y * (0 * x.w + 0 * x.v) = 0
    simp only [K2.zero_mul, K2.mul_zero, K2.add_zero]
  · change 0 * x.v + 0 * x.u + K2.Y * (0 * x.w) = 0
    simp only [K2.zero_mul, K2.mul_zero, K2.add_zero]
  · change 0 * x.w + 0 * x.v + 0 * x.u = 0
    simp only [K2.zero_mul, K2.add_zero]

private theorem mul_zero (x : L3) : x * 0 = 0 := by rw [mul_comm, zero_mul]

private theorem one_mul (x : L3) : 1 * x = x := by
  apply ext
  · change 1 * x.u + K2.Y * (0 * x.w + 0 * x.v) = x.u
    simp only [K2.one_mul, K2.zero_mul, K2.mul_zero, K2.add_zero]
  · change 1 * x.v + 0 * x.u + K2.Y * (0 * x.w) = x.v
    simp only [K2.one_mul, K2.zero_mul, K2.mul_zero, K2.add_zero]
  · change 1 * x.w + 0 * x.v + 0 * x.u = x.w
    simp only [K2.one_mul, K2.zero_mul, K2.add_zero]

private theorem mul_one (x : L3) : x * 1 = x := by rw [mul_comm, one_mul]

private theorem mul_add (x y z : L3) : x * (y + z) = x * y + x * z := by
  apply ext
  · change x.u * (y.u + z.u) + K2.Y * (x.v * (y.w + z.w) + x.w * (y.v + z.v)) =
      (x.u * y.u + K2.Y * (x.v * y.w + x.w * y.v)) + (x.u * z.u + K2.Y * (x.v * z.w + x.w * z.v))
    simp only [K2.mul_add]
    rw [K2.k2_add_shuffle4 (K2.Y * (x.v * y.w)) (K2.Y * (x.v * z.w))
        (K2.Y * (x.w * y.v)) (K2.Y * (x.w * z.v)),
      K2.k2_add_shuffle4 (x.u * y.u) (x.u * z.u)]
  · change x.u * (y.v + z.v) + x.v * (y.u + z.u) + K2.Y * (x.w * (y.w + z.w)) =
      (x.u * y.v + x.v * y.u + K2.Y * (x.w * y.w)) + (x.u * z.v + x.v * z.u + K2.Y * (x.w * z.w))
    simp only [K2.mul_add]
    exact k2_sum_rearr3_symm (x.u * y.v) (x.v * y.u) (K2.Y * (x.w * y.w))
      (x.u * z.v) (x.v * z.u) (K2.Y * (x.w * z.w))
  · change x.u * (y.w + z.w) + x.v * (y.v + z.v) + x.w * (y.u + z.u) =
      (x.u * y.w + x.v * y.v + x.w * y.u) + (x.u * z.w + x.v * z.v + x.w * z.u)
    simp only [K2.mul_add]
    exact k2_sum_rearr3_symm (x.u * y.w) (x.v * y.v) (x.w * y.u)
      (x.u * z.w) (x.v * z.v) (x.w * z.u)

private theorem add_mul (x y z : L3) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

private theorem k2_pull_Y (a b c : K2) : a * (K2.Y * (b * c)) = K2.Y * (a * (b * c)) := by
  rw [← K2.mul_assoc, K2.mul_comm a K2.Y, K2.mul_assoc]

private theorem k2_pull_Y2 (a b c : K2) : K2.Y * (a * (K2.Y * (b * c))) =
    (K2.Y * K2.Y) * (a * (b * c)) := by
  rw [k2_pull_Y, ← K2.mul_assoc]

private theorem mul_assoc (x y z : L3) : (x * y) * z = x * (y * z) := by
  apply ext
  · change
      (x.u * y.u + K2.Y * (x.v * y.w + x.w * y.v)) * z.u +
      K2.Y * ((x.u * y.v + x.v * y.u + K2.Y * (x.w * y.w)) * z.w +
              (x.u * y.w + x.v * y.v + x.w * y.u) * z.v) =
      x.u * (y.u * z.u + K2.Y * (y.v * z.w + y.w * z.v)) +
      K2.Y * (x.v * (y.u * z.w + y.v * z.v + y.w * z.u) +
              x.w * (y.u * z.v + y.v * z.u + K2.Y * (y.w * z.w)))
    simp only [K2.add_mul, K2.mul_add, K2.mul_assoc, k2_pull_Y]
    ac_rfl
  · change
      (x.u * y.u + K2.Y * (x.v * y.w + x.w * y.v)) * z.v +
      (x.u * y.v + x.v * y.u + K2.Y * (x.w * y.w)) * z.u +
      K2.Y * ((x.u * y.w + x.v * y.v + x.w * y.u) * z.w) =
      x.u * (y.u * z.v + y.v * z.u + K2.Y * (y.w * z.w)) +
      x.v * (y.u * z.u + K2.Y * (y.v * z.w + y.w * z.v)) +
      K2.Y * (x.w * (y.u * z.w + y.v * z.v + y.w * z.u))
    simp only [K2.add_mul, K2.mul_add, K2.mul_assoc, k2_pull_Y]
    ac_rfl
  · change
      (x.u * y.u + K2.Y * (x.v * y.w + x.w * y.v)) * z.w +
      (x.u * y.v + x.v * y.u + K2.Y * (x.w * y.w)) * z.v +
      (x.u * y.w + x.v * y.v + x.w * y.u) * z.u =
      x.u * (y.u * z.w + y.v * z.v + y.w * z.u) +
      x.v * (y.u * z.v + y.v * z.u + K2.Y * (y.w * z.w)) +
      x.w * (y.u * z.u + K2.Y * (y.v * z.w + y.w * z.v))
    simp only [K2.add_mul, K2.mul_add, K2.mul_assoc, k2_pull_Y]
    ac_rfl

private def norm (x : L3) : K2 :=
  x.u * x.u * x.u + K2.Y * (x.v * x.v * x.v) + K2.Y * K2.Y * (x.w * x.w * x.w) -
    (K2.Y * (x.u * x.v * x.w) + K2.Y * (x.u * x.v * x.w) + K2.Y * (x.u * x.v * x.w))

private def adj (x : L3) : L3 :=
  ⟨x.u * x.u - K2.Y * (x.v * x.w),
   K2.Y * (x.w * x.w) - x.u * x.v,
   x.v * x.v - x.u * x.w⟩

private def scale (s : K2) (x : L3) : L3 := ⟨s * x.u, s * x.v, s * x.w⟩

private theorem k2_ring_cancel (a b : K2) : a + (b - a) = b := by
  rw [K2.sub_eq_add_neg, K2.add_comm b (-a), ← K2.add_assoc, K2.add_neg_cancel, K2.zero_add]

private theorem k2_sub_self (a : K2) : a - a = 0 := by
  rw [K2.sub_eq_add_neg, K2.add_neg_cancel]

private theorem mul_adj (x : L3) : x * adj x = ⟨norm x, 0, 0⟩ := by
  apply ext
  · change
      x.u * (x.u * x.u - K2.Y * (x.v * x.w)) +
      K2.Y * (x.v * (x.v * x.v - x.u * x.w) + x.w * (K2.Y * (x.w * x.w) - x.u * x.v)) =
      norm x
    unfold norm
    simp only [K2.mul_add, K2.sub_eq_add_neg, K2.mul_neg, K2.mul_assoc,
      k2_pull_Y]
    have hneg : ∀ a b : K2, -(a + b) = (-a) + (-b) := fun a b => by
      have h : (a + b) + ((-a) + (-b)) = 0 := by
        rw [K2.k2_add_shuffle4, K2.add_neg_cancel, K2.add_neg_cancel, K2.zero_add]
      calc -(a + b)
        _ = -(a + b) + 0 := (K2.add_zero _).symm
        _ = -(a + b) + ((a + b) + ((-a) + (-b))) := by rw [h]
        _ = (-(a + b) + (a + b)) + ((-a) + (-b)) := (K2.add_assoc _ _ _).symm
        _ = 0 + ((-a) + (-b)) := by rw [K2.neg_add_cancel]
        _ = (-a) + (-b) := K2.zero_add _
    simp only [hneg]
    ac_rfl
  · change
      x.u * (K2.Y * (x.w * x.w) - x.u * x.v) +
      x.v * (x.u * x.u - K2.Y * (x.v * x.w)) +
      K2.Y * (x.w * (x.v * x.v - x.u * x.w)) = 0
    simp only [K2.sub_eq_add_neg, K2.mul_add, K2.mul_neg]
    let A := K2.Y * (x.w * (x.u * x.w))
    let B := x.v * (x.u * x.u)
    let C := K2.Y * (x.w * (x.v * x.v))
    rw [show x.u * (K2.Y * (x.w * x.w)) = A by dsimp only [A]; ac_rfl,
      show x.u * (x.u * x.v) = B by dsimp only [B]; ac_rfl,
      show x.v * (K2.Y * (x.v * x.w)) = C by dsimp only [C]; ac_rfl,
      show K2.Y * (x.w * (x.v * x.v)) = C by rfl,
      show K2.Y * (x.w * (x.u * x.w)) = A by rfl]
    calc (A + -B) + (B + -C) + (C + -A)
      _ = (A + -A) + (B + -B) + (C + -C) := by ac_rfl
      _ = 0 := by simp only [K2.add_neg_cancel, K2.zero_add]
  · change
      x.u * (x.v * x.v - x.u * x.w) +
      x.v * (K2.Y * (x.w * x.w) - x.u * x.v) +
      x.w * (x.u * x.u - K2.Y * (x.v * x.w)) = 0
    simp only [K2.sub_eq_add_neg, K2.mul_add, K2.mul_neg]
    let A := x.v * (x.u * x.v)
    let B := x.w * (x.u * x.u)
    let C := x.w * (K2.Y * (x.v * x.w))
    rw [show x.u * (x.v * x.v) = A by dsimp only [A]; ac_rfl,
      show x.u * (x.u * x.w) = B by dsimp only [B]; ac_rfl,
      show x.v * (K2.Y * (x.w * x.w)) = C by dsimp only [C]; ac_rfl,
      show x.v * (x.u * x.v) = A by rfl,
      show x.w * (x.u * x.u) = B by rfl,
      show x.w * (K2.Y * (x.v * x.w)) = C by rfl]
    calc (A + -B) + (C + -A) + (B + -C)
      _ = (A + -A) + (B + -B) + (C + -C) := by ac_rfl
      _ = 0 := by simp only [K2.add_neg_cancel, K2.zero_add]

private theorem norm_monic_eq (a b : K2) :
    let r1 := b * b - a
    let r0 := a * b - K2.Y
    r0 * r0 - b * r0 * r1 + a * r1 * r1 = norm ⟨a, b, 1⟩ := by
  dsimp only
  unfold norm
  have hneg : ∀ p q : K2, -(p + q) = (-p) + (-q) := fun p q => by
    have h : (p + q) + ((-p) + (-q)) = 0 := by
      rw [K2.k2_add_shuffle4, K2.add_neg_cancel, K2.add_neg_cancel, K2.zero_add]
    calc -(p + q)
      _ = -(p + q) + 0 := (K2.add_zero _).symm
      _ = -(p + q) + ((p + q) + ((-p) + (-q))) := by rw [h]
      _ = (-(p + q) + (p + q)) + ((-p) + (-q)) := (K2.add_assoc _ _ _).symm
      _ = 0 + ((-p) + (-q)) := by rw [K2.neg_add_cancel]
      _ = (-p) + (-q) := K2.zero_add _
  simp only [K2.mul_one, K2.sub_eq_add_neg, K2.add_mul, K2.mul_add,
    K2.neg_mul, K2.mul_neg, K2.neg_neg, hneg]
  let T1 := a * a * a
  let T2 := K2.Y * (b * b * b)
  let T3 := K2.Y * K2.Y
  let T4 := K2.Y * (a * b)
  let T5 := a * a * (b * b)
  let T6 := a * (b * b * (b * b))
  have e1 : a * b * (a * b) = T5 := by dsimp only [T5]; ac_rfl
  have e2 : a * b * K2.Y = T4 := by dsimp only [T4]; ac_rfl
  have e3 : K2.Y * (a * b) = T4 := rfl
  have e4 : b * (a * b) * (b * b) = T6 := by dsimp only [T6]; ac_rfl
  have e5 : b * (a * b) * a = T5 := by dsimp only [T5]; ac_rfl
  have e6 : b * K2.Y * (b * b) = T2 := by dsimp only [T2]; ac_rfl
  have e7 : b * K2.Y * a = T4 := by dsimp only [T4]; ac_rfl
  have e8 : a * (b * b) * (b * b) = T6 := by dsimp only [T6]; ac_rfl
  have e9 : a * (b * b) * a = T5 := by dsimp only [T5]; ac_rfl
  have e10 : a * a * (b * b) = T5 := rfl
  have e11 : a * a * a = T1 := rfl
  have e12 : K2.Y * (a * b * 1) = T4 := by dsimp only [T4]; rw [K2.mul_one]
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  calc
    (T5 + -T4 + (-T4 + T3)) + (-T6 + T2 + (T5 + -T4)) + (T6 + -T5 + (-T5 + T1))
      = T1 + T2 + T3 + (-T4 + -T4 + -T4) + (T5 + -T5) + (T5 + -T5) + (T6 + -T6) := by ac_rfl
    _ = T1 + T2 + T3 + (-T4 + -T4 + -T4) := by
        simp only [K2.add_neg_cancel, K2.add_zero]

private theorem norm_ne_zero {x : L3} (hx : x ≠ 0) : norm x ≠ 0 := by
  intro hn
  by_cases hw : x.w = 0
  · unfold norm at hn
    rw [hw] at hn
    simp only [K2.mul_zero, K2.add_zero, K2.sub_eq_add_neg] at hn
    have hneg0 : -(0 : K2) = 0 := K2.ext FpM.neg_zero FpM.neg_zero
    rw [hneg0, K2.add_zero] at hn
    by_cases hv : x.v = 0
    · rw [hv] at hn
      simp only [K2.mul_zero, K2.add_zero] at hn
      rcases K2.mul_eq_zero_iff.mp hn with hu2 | hu
      · rcases K2.mul_eq_zero_iff.mp hu2 with hu | hu
        · exact hx (ext hu hv hw)
        · exact hx (ext hu hv hw)
      · exact hx (ext hu hv hw)
    · have hcube : (-x.u * K2.inv x.v) * (-x.u * K2.inv x.v) * (-x.u * K2.inv x.v) = K2.Y := by
        have hYvvv : x.u * x.u * x.u = -(K2.Y * (x.v * x.v * x.v)) := by
          calc x.u * x.u * x.u
            _ = x.u * x.u * x.u + 0 := (K2.add_zero _).symm
            _ = x.u * x.u * x.u + (K2.Y * (x.v * x.v * x.v) + -(K2.Y * (x.v * x.v * x.v))) := by
                rw [K2.add_neg_cancel]
            _ = (x.u * x.u * x.u + K2.Y * (x.v * x.v * x.v)) + -(K2.Y * (x.v * x.v * x.v)) :=
                (K2.add_assoc _ _ _).symm
            _ = 0 + -(K2.Y * (x.v * x.v * x.v)) := by rw [hn]
            _ = -(K2.Y * (x.v * x.v * x.v)) := K2.zero_add _
        have hneg3 : (-x.u) * (-x.u) * (-x.u) = -(x.u * x.u * x.u) := by
          have h1 : (-x.u) * (-x.u) = x.u * x.u := by rw [K2.neg_mul, K2.mul_neg, K2.neg_neg]
          rw [h1, K2.mul_neg]
        have hinv := K2.mul_inv_cancel hv
        calc (-x.u * K2.inv x.v) * (-x.u * K2.inv x.v) * (-x.u * K2.inv x.v)
          _ = ((-x.u) * (-x.u) * (-x.u)) * (K2.inv x.v * K2.inv x.v * K2.inv x.v) := by ac_rfl
          _ = (-(x.u * x.u * x.u)) * (K2.inv x.v * K2.inv x.v * K2.inv x.v) := by rw [hneg3]
          _ = K2.Y * (x.v * x.v * x.v) * (K2.inv x.v * K2.inv x.v * K2.inv x.v) := by
              rw [hYvvv, K2.neg_neg]
          _ = K2.Y * ((x.v * K2.inv x.v) * (x.v * K2.inv x.v) * (x.v * K2.inv x.v)) := by ac_rfl
          _ = K2.Y * (1 * 1 * 1) := by rw [hinv]
          _ = K2.Y := by rw [K2.one_mul, K2.one_mul, K2.mul_one]
      exact K2.no_cube_Y (-x.u * K2.inv x.v) hcube
  · have hscale : ∀ (s : K2) (z : L3), norm (scale s z) = s * s * s * norm z := by
      intro s z
      unfold norm scale; dsimp only
      simp only [K2.mul_add, K2.sub_eq_add_neg, K2.mul_neg]
      have p1 : (s * z.u) * (s * z.u) * (s * z.u) = s * s * s * (z.u * z.u * z.u) := by ac_rfl
      have p2 : K2.Y * ((s * z.v) * (s * z.v) * (s * z.v)) =
          s * s * s * (K2.Y * (z.v * z.v * z.v)) := by ac_rfl
      have p3 : K2.Y * K2.Y * ((s * z.w) * (s * z.w) * (s * z.w)) =
          s * s * s * (K2.Y * K2.Y * (z.w * z.w * z.w)) := by ac_rfl
      have p4 : K2.Y * ((s * z.u) * (s * z.v) * (s * z.w)) =
          s * s * s * (K2.Y * (z.u * z.v * z.w)) := by ac_rfl
      rw [p1, p2, p3, p4]
    let iw := K2.inv x.w
    let a := iw * x.u
    let b := iw * x.v
    have hmonic : scale iw x = ⟨a, b, 1⟩ := ext rfl rfl (K2.inv_mul_cancel hw)
    have hnorm0 : norm ⟨a, b, 1⟩ = 0 := by
      rw [← hmonic, hscale, hn, K2.mul_zero]
    let r1 := b * b - a
    let r0 := a * b - K2.Y
    have hid := norm_monic_eq a b
    dsimp only at hid
    rw [hnorm0] at hid
    by_cases hr1 : r1 = 0
    · have hr1' : b * b - a = 0 := hr1
      have haEq : a = b * b := by
        calc a
          _ = a + 0 := (K2.add_zero _).symm
          _ = a + (b * b - a) := by rw [hr1']
          _ = b * b := k2_ring_cancel a (b * b)
      have hsq : (b * b * b - K2.Y) * (b * b * b - K2.Y) = 0 := by
        have hzero : r0 * r0 = 0 := by
          rw [hr1'] at hid
          dsimp only [r0]; rw [K2.sub_eq_add_neg]
          simpa only [K2.mul_zero, K2.sub_eq_add_neg, K2.add_zero,
            show -(0 : K2) = 0 from K2.ext FpM.neg_zero FpM.neg_zero] using hid
        have hr0Eq : r0 = b * b * b - K2.Y := by dsimp only [r0]; rw [haEq]
        rw [← hr0Eq]; exact hzero
      have hcube : b * b * b = K2.Y := by
        rcases K2.mul_eq_zero_iff.mp hsq with h0 | h0
        · calc b * b * b
            _ = K2.Y + (b * b * b - K2.Y) := (k2_ring_cancel K2.Y _).symm
            _ = K2.Y + 0 := by rw [h0]
            _ = K2.Y := K2.add_zero _
        · calc b * b * b
            _ = K2.Y + (b * b * b - K2.Y) := (k2_ring_cancel K2.Y _).symm
            _ = K2.Y + 0 := by rw [h0]
            _ = K2.Y := K2.add_zero _
      exact K2.no_cube_Y b hcube
    · let α := -r0 * K2.inv r1
      have hlin : r1 * α + r0 = 0 := by
        calc r1 * (-r0 * K2.inv r1) + r0
          _ = -r0 * (r1 * K2.inv r1) + r0 := by ac_rfl
          _ = -r0 * 1 + r0 := by rw [K2.mul_inv_cancel hr1]
          _ = -r0 + r0 := by rw [K2.mul_one]
          _ = 0 := K2.neg_add_cancel _
      have hquadMul : r1 * r1 * (α * α + b * α + a) = r0 * r0 - b * r0 * r1 + a * r1 * r1 := by
        have h1 : r1 * α = -r0 := by
          calc r1 * α
            _ = r1 * α + 0 := (K2.add_zero _).symm
            _ = r1 * α + (r0 + -r0) := by rw [K2.add_neg_cancel]
            _ = (r1 * α + r0) + -r0 := (K2.add_assoc _ _ _).symm
            _ = 0 + -r0 := by rw [hlin]
            _ = -r0 := K2.zero_add _
        calc r1 * r1 * (α * α + b * α + a)
          _ = (r1 * α) * (r1 * α) + b * (r1 * α) * r1 + a * r1 * r1 := by
              simp only [K2.mul_add]; ac_rfl
          _ = (-r0) * (-r0) + b * (-r0) * r1 + a * r1 * r1 := by rw [h1]
          _ = r0 * r0 + -(b * r0 * r1) + a * r1 * r1 := by
              rw [K2.neg_mul, K2.mul_neg, K2.neg_neg, K2.mul_neg, K2.neg_mul]
          _ = r0 * r0 - b * r0 * r1 + a * r1 * r1 := by rw [K2.sub_eq_add_neg]
      rw [hid] at hquadMul
      have hquad0 : α * α + b * α + a = 0 := by
        rcases K2.mul_eq_zero_iff.mp hquadMul with hrr | hq
        · rcases K2.mul_eq_zero_iff.mp hrr with h | h
          · exact False.elim (hr1 h)
          · exact False.elim (hr1 h)
        · exact hq
      have hcubEq : α * α * α - K2.Y = (α - b) * (α * α + b * α + a) + (r1 * α + r0) := by
        have hcubic_id : ∀ (u v w : K2),
            u * u * u - K2.Y =
              (u - w) * (u * u + w * u + v) + ((w * w - v) * u + (v * w - K2.Y)) := by
          intro u v w
          simp only [K2.add_mul, K2.mul_add, K2.sub_eq_add_neg, K2.neg_mul]
          have hrearr : ∀ (C1 C2 C3 C4 C5 C6 : K2),
              C1 + C6 = (((C1 + -C2) + (C2 + -C4)) + (C3 + -C5)) + ((C4 + -C3) + (C5 + C6)) :=
            fun C1 C2 C3 C4 C5 C6 => by
              have h1 : (((C1 + -C2) + (C2 + -C4)) + (C3 + -C5)) + ((C4 + -C3) + (C5 + C6)) =
                  (C1 + C6) + ((-C2 + C2) + (C3 + -C3) + (-C4 + C4) + (-C5 + C5)) := by
                ac_rfl
              rw [h1]; simp only [K2.neg_add_cancel, K2.add_neg_cancel, K2.add_zero]
          rw [show u * u * u = u * (u * u) from K2.mul_assoc u u u,
            show u * (w * u) = w * (u * u) by ac_rfl,
            show u * v = v * u from K2.mul_comm u v,
            show w * (w * u) = w * w * u from (K2.mul_assoc w w u).symm,
            show v * w = w * v from K2.mul_comm v w]
          exact hrearr (u * (u * u)) (w * (u * u)) (v * u) (w * w * u) (w * v) (-K2.Y)
        exact hcubic_id α a b
      rw [hquad0, K2.mul_zero, hlin, K2.add_zero] at hcubEq
      have hcube : α * α * α = K2.Y := by
        calc α * α * α
          _ = K2.Y + (α * α * α - K2.Y) := (k2_ring_cancel K2.Y _).symm
          _ = K2.Y + 0 := by rw [hcubEq]
          _ = K2.Y := K2.add_zero _
      exact K2.no_cube_Y α hcube

private theorem mul_eq_zero_iff {x y : L3} : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      have hn := norm_ne_zero hx
      have hinvL : scale (K2.inv (norm x)) (adj x) * x = 1 := by
        rw [mul_comm]
        have hs : x * scale (K2.inv (norm x)) (adj x) = scale (K2.inv (norm x)) (x * adj x) := by
          apply ext
          · change
              x.u * (K2.inv (norm x) * (adj x).u) +
              K2.Y * (x.v * (K2.inv (norm x) * (adj x).w) + x.w * (K2.inv (norm x) * (adj x).v)) =
              K2.inv (norm x) * (x.u * (adj x).u + K2.Y * (x.v * (adj x).w + x.w * (adj x).v))
            simp only [K2.mul_add]; ac_rfl
          · change
              x.u * (K2.inv (norm x) * (adj x).v) +
              x.v * (K2.inv (norm x) * (adj x).u) +
              K2.Y * (x.w * (K2.inv (norm x) * (adj x).w)) =
              K2.inv (norm x) * (x.u * (adj x).v + x.v * (adj x).u + K2.Y * (x.w * (adj x).w))
            simp only [K2.mul_add]; ac_rfl
          · change
              x.u * (K2.inv (norm x) * (adj x).w) +
              x.v * (K2.inv (norm x) * (adj x).v) +
              x.w * (K2.inv (norm x) * (adj x).u) =
              K2.inv (norm x) * (x.u * (adj x).w + x.v * (adj x).v + x.w * (adj x).u)
            simp only [K2.mul_add]; ac_rfl
        rw [hs, mul_adj]
        exact ext (K2.inv_mul_cancel hn) (K2.mul_zero _) (K2.mul_zero _)
      calc y
        _ = 1 * y := (one_mul y).symm
        _ = (scale (K2.inv (norm x)) (adj x) * x) * y := by rw [hinvL]
        _ = scale (K2.inv (norm x)) (adj x) * (x * y) := mul_assoc _ _ _
        _ = scale (K2.inv (norm x)) (adj x) * 0 := by rw [h]
        _ = 0 := mul_zero _
  · rintro (rfl | rfl)
    · exact zero_mul _
    · exact mul_zero _

end L3

/-! ## Bridge `Fp6 ≃ L3` and Full Commutative Ring Laws -/

private def toL3 (a : Fp6) : L3 :=
  ⟨⟨FpM.ofGL a.c0, FpM.ofGL a.c3⟩,
   ⟨FpM.ofGL a.c1, FpM.ofGL a.c4⟩,
   ⟨FpM.ofGL a.c2, FpM.ofGL a.c5⟩⟩

private theorem ext_of_toL3 {a b : Fp6} (ha : a.Canonical) (hb : b.Canonical)
    (h : toL3 a = toL3 b) : a = b := by
  have hu := congrArg L3.u h
  have hv := congrArg L3.v h
  have hw := congrArg L3.w h
  exact ext_of_toNat ha hb
    (congrArg (fun x => x.a.val) hu)
    (congrArg (fun x => x.a.val) hv)
    (congrArg (fun x => x.a.val) hw)
    (congrArg (fun x => x.b.val) hu)
    (congrArg (fun x => x.b.val) hv)
    (congrArg (fun x => x.b.val) hw)

private theorem toL3_zero : toL3 zero = 0 := by
  apply L3.ext <;> exact K2.ext (FpM.ext rfl) (FpM.ext rfl)

private theorem toL3_one : toL3 one = 1 := by
  apply L3.ext <;> exact K2.ext (FpM.ext rfl) (FpM.ext rfl)

private theorem toL3_add (a b : Fp6) : toL3 (add a b) = toL3 a + toL3 b := by
  apply L3.ext <;> exact K2.ext
    (FpM.ext (Goldilocks.toNat_add _ _))
    (FpM.ext (Goldilocks.toNat_add _ _))

private theorem toL3_mul (a b : Fp6) : toL3 (mul a b) = toL3 a * toL3 b := by
  have hm_add_l : ∀ x y : Nat, Nat.add (x % modulus) y % modulus = Nat.add x y % modulus := fun x y => Nat.mod_add_mod x modulus y
  have hm_add_r : ∀ x y : Nat, Nat.add x (y % modulus) % modulus = Nat.add x y % modulus := fun x y => Nat.add_mod_mod x y modulus
  have hm_mul_l : ∀ x y : Nat, Nat.mul (x % modulus) y % modulus = Nat.mul x y % modulus := fun x y => Nat.mod_mul_mod x y modulus
  have hm_mul_r : ∀ x y : Nat, Nat.mul x (y % modulus) % modulus = Nat.mul x y % modulus := fun x y => Nat.mul_mod_mod x y modulus
  have hm_mod : ∀ x : Nat, x % modulus % modulus = x % modulus := fun x => Nat.mod_mod x modulus
  have hm_zero_mul : ∀ x : Nat, Nat.mul 0 x = 0 := Nat.zero_mul
  have hm_one_mul : ∀ x : Nat, Nat.mul 1 x = x := Nat.one_mul
  have hm_add_zero : ∀ x : Nat, Nat.add x 0 = x := Nat.add_zero
  have hm_zero_add : ∀ x : Nat, Nat.add 0 x = x := Nat.zero_add
  have hm_mul_add : ∀ x y z : Nat, Nat.mul x (Nat.add y z) = Nat.add (Nat.mul x y) (Nat.mul x z) := Nat.mul_add
  have h7 : K2.seven.val = 7 := by decide
  have hm_v0 : FpM.val 0 = 0 := rfl
  have hm_v1 : FpM.val 1 = 1 := rfl
  have hm_eq : ∀ x y : Nat, x = y → x % modulus = y % modulus := fun _ _ h => h ▸ rfl
  apply L3.ext
  · apply K2.ext
    · apply FpM.ext
      change (mul a b).c0.toNat = ((toL3 a * toL3 b).u.a.val)
      rw [toNat_mul_c0]
      dsimp only [toL3, L3.mul, K2.mul, K2.add, K2.Y, FpM.mul, FpM.add, FpM.ofGL, FpM.ofNat,
        HMul.hMul, Mul.mul, HAdd.hAdd, Add.add]
      rw [h7]
      simp only [hm_v0, hm_v1, hm_zero_mul, Nat.zero_mod, hm_zero_add, hm_one_mul,
        hm_add_l, hm_add_r, hm_mul_r, hm_mod]
      apply hm_eq; simp only [Nat.add_eq, Nat.mul_eq, Nat.mul_add]; omega
    · apply FpM.ext
      change (mul a b).c3.toNat = ((toL3 a * toL3 b).u.b.val)
      rw [toNat_mul_c3]
      dsimp only [toL3, L3.mul, K2.mul, K2.add, K2.Y, FpM.mul, FpM.add, FpM.ofGL, FpM.ofNat,
        HMul.hMul, Mul.mul, HAdd.hAdd, Add.add]
      rw [h7]
      simp only [hm_v0, hm_v1, hm_zero_mul, Nat.zero_mod, hm_zero_add, hm_one_mul,
        hm_add_l, hm_add_r, hm_mul_r, hm_mod]
      apply hm_eq; simp only [Nat.add_eq, Nat.mul_eq, Nat.mul_add]; omega
  · apply K2.ext
    · apply FpM.ext
      change (mul a b).c1.toNat = ((toL3 a * toL3 b).v.a.val)
      rw [toNat_mul_c1]
      dsimp only [toL3, L3.mul, K2.mul, K2.add, K2.Y, FpM.mul, FpM.add, FpM.ofGL, FpM.ofNat,
        HMul.hMul, Mul.mul, HAdd.hAdd, Add.add]
      rw [h7]
      simp only [hm_v0, hm_v1, hm_zero_mul, Nat.zero_mod, hm_zero_add, hm_one_mul,
        hm_add_l, hm_add_r, hm_mul_r, hm_mod]
      apply hm_eq; simp only [Nat.add_eq, Nat.mul_eq, Nat.mul_add]; omega
    · apply FpM.ext
      change (mul a b).c4.toNat = ((toL3 a * toL3 b).v.b.val)
      rw [toNat_mul_c4]
      dsimp only [toL3, L3.mul, K2.mul, K2.add, K2.Y, FpM.mul, FpM.add, FpM.ofGL, FpM.ofNat,
        HMul.hMul, Mul.mul, HAdd.hAdd, Add.add]
      rw [h7]
      simp only [hm_v0, hm_v1, hm_zero_mul, Nat.zero_mod, hm_zero_add, hm_one_mul,
        hm_add_l, hm_add_r, hm_mul_r, hm_mod]
      apply hm_eq; simp only [Nat.add_eq, Nat.mul_eq]; omega
  · apply K2.ext
    · apply FpM.ext
      change (mul a b).c2.toNat = ((toL3 a * toL3 b).w.a.val)
      rw [toNat_mul_c2]
      dsimp only [toL3, L3.mul, K2.mul, K2.add, K2.Y, FpM.mul, FpM.add, FpM.ofGL, FpM.ofNat,
        HMul.hMul, Mul.mul, HAdd.hAdd, Add.add]
      rw [h7]
      simp only [hm_add_l, hm_add_r, hm_mul_r]
      apply hm_eq; simp only [Nat.add_eq, Nat.mul_eq, Nat.mul_add]; omega
    · apply FpM.ext
      change (mul a b).c5.toNat = ((toL3 a * toL3 b).w.b.val)
      rw [toNat_mul_c5]
      dsimp only [toL3, L3.mul, K2.mul, K2.add, K2.Y, FpM.mul, FpM.add, FpM.ofGL, FpM.ofNat,
        HMul.hMul, Mul.mul, HAdd.hAdd, Add.add]
      simp only [hm_add_l, hm_add_r]
      apply hm_eq; simp only [Nat.add_eq, Nat.mul_eq]; omega

theorem mul_comm (a b : Fp6) : mul a b = mul b a :=
  ext_of_toL3 (canonical_mul _ _) (canonical_mul _ _) (by
    rw [toL3_mul, toL3_mul, L3.mul_comm])

theorem mul_assoc (a b c : Fp6) : mul (mul a b) c = mul a (mul b c) :=
  ext_of_toL3 (canonical_mul _ _) (canonical_mul _ _) (by
    rw [toL3_mul, toL3_mul, toL3_mul, toL3_mul, L3.mul_assoc])

private instance : Std.Associative (α := Fp6) Fp6.mul := ⟨Fp6.mul_assoc⟩
private instance : Std.Commutative (α := Fp6) Fp6.mul := ⟨Fp6.mul_comm⟩
private instance : Std.Associative (α := Fp6) Fp6.add := ⟨Fp6.add_assoc⟩
private instance : Std.Commutative (α := Fp6) Fp6.add := ⟨Fp6.add_comm⟩

theorem zero_mul (a : Fp6) : mul zero a = zero :=
  ext_of_toL3 (canonical_mul _ _) canonical_zero (by
    rw [toL3_mul, toL3_zero, L3.zero_mul])

theorem mul_zero (a : Fp6) : mul a zero = zero := by rw [mul_comm, zero_mul]

theorem one_mul (a : Fp6) : mul one a = canonicalize a :=
  ext_of_toL3 (canonical_mul _ _) (canonical_canonicalize a) (by
    rw [toL3_mul, toL3_one, L3.one_mul]
    apply L3.ext <;> exact K2.ext
      (FpM.ext (Goldilocks.toNat_canonicalize _).symm)
      (FpM.ext (Goldilocks.toNat_canonicalize _).symm))

theorem mul_one (a : Fp6) : mul a one = canonicalize a := by rw [mul_comm, one_mul]

theorem mul_add (a b c : Fp6) : mul a (add b c) = add (mul a b) (mul a c) :=
  ext_of_toL3 (canonical_mul _ _) (canonical_add _ _) (by
    rw [toL3_mul, toL3_add, toL3_add, toL3_mul, toL3_mul, L3.mul_add])

theorem add_mul (a b c : Fp6) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_neg (a b : Fp6) : mul a (neg b) = neg (mul a b) := by
  have h : add (mul a b) (mul a (neg b)) = zero := by
    rw [← mul_add, add_neg_cancel, mul_zero]
  calc mul a (neg b)
    _ = canonicalize (mul a (neg b)) := (canonicalize_of_canonical (canonical_mul _ _)).symm
    _ = add zero (mul a (neg b)) := (zero_add _).symm
    _ = add (add (neg (mul a b)) (mul a b)) (mul a (neg b)) := by
        rw [add_comm (neg _), add_neg_cancel]
    _ = add (neg (mul a b)) (add (mul a b) (mul a (neg b))) := add_assoc _ _ _
    _ = add (neg (mul a b)) zero := by rw [h]
    _ = canonicalize (neg (mul a b)) := add_zero _
    _ = neg (mul a b) := canonicalize_of_canonical (canonical_neg _)

theorem neg_mul (a b : Fp6) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : Fp6) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, mul_add, mul_neg]

theorem sub_mul (a b c : Fp6) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem ofBase_mul (s : Goldilocks) (b : Fp6) : mul (ofBase s) b = mulBase s b := by
  apply ext_of_toNat (canonical_mul _ _) (canonical_mulBase _ _)
  · rw [toNat_mul_c0]; unfold ofBase mulBase; dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul]
    simp only [Goldilocks.toNat_zero, Nat.zero_mul, Nat.add_zero]; try rw [Nat.mul_zero, Nat.add_zero]
  · rw [toNat_mul_c1]; unfold ofBase mulBase; dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul]
    simp only [Goldilocks.toNat_zero, Nat.zero_mul, Nat.add_zero]; try rw [Nat.mul_zero, Nat.add_zero]
  · rw [toNat_mul_c2]; unfold ofBase mulBase; dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul]
    simp only [Goldilocks.toNat_zero, Nat.zero_mul, Nat.add_zero]; try rw [Nat.mul_zero, Nat.add_zero]
  · rw [toNat_mul_c3]; unfold ofBase mulBase; dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul]
    simp only [Goldilocks.toNat_zero, Nat.zero_mul, Nat.add_zero]; try rw [Nat.mul_zero, Nat.add_zero]
  · rw [toNat_mul_c4]; unfold ofBase mulBase; dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul]
    simp only [Goldilocks.toNat_zero, Nat.zero_mul, Nat.add_zero]; try rw [Nat.mul_zero, Nat.add_zero]
  · rw [toNat_mul_c5]; unfold ofBase mulBase; dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul]
    simp only [Goldilocks.toNat_zero, Nat.zero_mul, Nat.add_zero]; try rw [Nat.mul_zero, Nat.add_zero]

theorem mulBase_mul (s : Goldilocks) (a b : Fp6) :
    mul (mulBase s a) b = mulBase s (mul a b) := by
  rw [← ofBase_mul, ← ofBase_mul, mul_assoc]

theorem mulByW_eq_mul_ofBase (a : Fp6) : mulByW a = mul (ofBase W) a := by
  rw [ofBase_mul, mulByW_eq_mulBase]

theorem mul_eq_zero_iff (a b : Fp6) : ¬ (mul a b).IsNonZero ↔ ¬ a.IsNonZero ∨ ¬ b.IsNonZero := by
  have hzero_iff : ∀ x : Fp6, ¬ x.IsNonZero ↔ toL3 x = 0 := by
    intro x
    constructor
    · intro h
      unfold IsNonZero at h
      have h0 : x.c0.toNat = 0 := Decidable.of_not_not fun hn => h (Or.inl hn)
      have h1 : x.c1.toNat = 0 := Decidable.of_not_not fun hn => h (Or.inr (Or.inl hn))
      have h2 : x.c2.toNat = 0 := Decidable.of_not_not fun hn => h (Or.inr (Or.inr (Or.inl hn)))
      have h3 : x.c3.toNat = 0 := Decidable.of_not_not fun hn => h (Or.inr (Or.inr (Or.inr (Or.inl hn))))
      have h4 : x.c4.toNat = 0 := Decidable.of_not_not fun hn => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn)))))
      have h5 : x.c5.toNat = 0 := Decidable.of_not_not fun hn => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hn)))))
      exact L3.ext (K2.ext (FpM.ext h0) (FpM.ext h3))
        (K2.ext (FpM.ext h1) (FpM.ext h4))
        (K2.ext (FpM.ext h2) (FpM.ext h5))
    · intro h hnz
      have hu := congrArg L3.u h
      have hv := congrArg L3.v h
      have hw := congrArg L3.w h
      rcases hnz with h0 | h1 | h2 | h3 | h4 | h5
      · exact h0 (congrArg (fun k => k.a.val) hu)
      · exact h1 (congrArg (fun k => k.a.val) hv)
      · exact h2 (congrArg (fun k => k.a.val) hw)
      · exact h3 (congrArg (fun k => k.b.val) hu)
      · exact h4 (congrArg (fun k => k.b.val) hv)
      · exact h5 (congrArg (fun k => k.b.val) hw)
  rw [hzero_iff (mul a b), hzero_iff a, hzero_iff b, toL3_mul, L3.mul_eq_zero_iff]

theorem mul_eq_zero_iff_eq {a b : Fp6} (ha : a.Canonical) (hb : b.Canonical) :
    mul a b = zero ↔ a = zero ∨ b = zero := by
  have hz : ∀ x : Fp6, x.Canonical → (x = zero ↔ ¬ x.IsNonZero) := fun x hx => by
    constructor
    · rintro rfl hnz; rcases hnz with h | h | h | h | h | h <;> exact h rfl
    · intro hnz
      unfold IsNonZero at hnz
      exact ext_of_toNat hx canonical_zero
        (Decidable.of_not_not fun hn => hnz (Or.inl hn))
        (Decidable.of_not_not fun hn => hnz (Or.inr (Or.inl hn)))
        (Decidable.of_not_not fun hn => hnz (Or.inr (Or.inr (Or.inl hn))))
        (Decidable.of_not_not fun hn => hnz (Or.inr (Or.inr (Or.inr (Or.inl hn)))))
        (Decidable.of_not_not fun hn => hnz (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn))))))
        (Decidable.of_not_not fun hn => hnz (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hn))))))
  rw [hz (mul a b) (canonical_mul a b), hz a ha, hz b hb]
  exact mul_eq_zero_iff a b

/-! ## Certified 6th Root `ζ = 7^((p - 1) / 6)`, Frobenius Endomorphism & Inverse -/

/-- Certified identity `7^((p - 1) / 6) mod p = ζ = 0xfffffffe00000002`. -/
theorem zeta6_eq_pow : 7 ^ ((modulus - 1) / 6) % modulus = Z1.toNat := by
  rw [z1_toNat]
  exact pow_mod_eq_of_cert modulus 7 ((modulus - 1) / 6) 18446744065119617026
    [(2, 49), (10, 8022122801911579307), (10, 10276868313419320864),
     (10, 1362657970957379548), (10, 12545318111885672966), (10, 438903447396483212),
     (10, 458110968676413213), (10, 7964267603545906836), (8, 2957134717709447844),
     (0, 10977358340789161543), (0, 15462695660743809749), (0, 3596945015050375886),
     (0, 12370230134295797906), (0, 11895029263313522992), (0, 18158513693262872577),
     (0, 18446744065119617026)] (by decide) rfl

/-- Irreducibility witness facts: `7` is neither a square nor a cube in `𝔽_p`. -/
theorem seven_non_square (r : Nat) : r ^ 2 % modulus ≠ 7 := FpM.seven_non_square_nat r
theorem seven_non_cube (r : Nat) : r ^ 3 % modulus ≠ 7 := FpM.seven_non_cube_nat r

private theorem z_mul_table :
    Goldilocks.mul Z1 Z1 = Z2 ∧ Goldilocks.mul Z1 Z2 = Z3 ∧ Goldilocks.mul Z1 Z3 = Z4 ∧
    Goldilocks.mul Z1 Z4 = Z5 ∧ Goldilocks.mul Z1 Z5 = Goldilocks.one ∧
    Goldilocks.mul Z2 Z2 = Z4 ∧ Goldilocks.mul Z2 Z3 = Z5 ∧ Goldilocks.mul Z2 Z4 = Goldilocks.one ∧
    Goldilocks.mul Z2 Z5 = Z1 ∧ Goldilocks.mul Z3 Z3 = Goldilocks.one ∧
    Goldilocks.mul Z3 Z4 = Z1 ∧ Goldilocks.mul Z3 Z5 = Z2 ∧
    Goldilocks.mul Z4 Z4 = Z2 ∧ Goldilocks.mul Z4 Z5 = Z3 ∧
    Goldilocks.mul Z5 Z5 = Z4 := by
  have chk : ∀ x y z : Goldilocks, z.Canonical → (x.toNat * y.toNat) % modulus = z.toNat →
      Goldilocks.mul x y = z := fun x y z hz heq =>
    eq_of_toNat_eq (Goldilocks.canonical_mul x y) hz ((Goldilocks.toNat_mul x y).trans heq)
  have hcan1 : Z1.Canonical := by unfold Z1 Goldilocks.Canonical; decide
  have hcan2 : Z2.Canonical := by unfold Z2 Goldilocks.Canonical; decide
  have hcan3 : Z3.Canonical := by unfold Z3 Goldilocks.Canonical; decide
  have hcan4 : Z4.Canonical := by unfold Z4 Goldilocks.Canonical; decide
  have hcan5 : Z5.Canonical := by unfold Z5 Goldilocks.Canonical; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact chk _ _ _ hcan2 (by rw [z1_toNat, z2_toNat]; decide)
  · exact chk _ _ _ hcan3 (by rw [z1_toNat, z2_toNat, z3_toNat]; decide)
  · exact chk _ _ _ hcan4 (by rw [z1_toNat, z3_toNat, z4_toNat]; decide)
  · exact chk _ _ _ hcan5 (by rw [z1_toNat, z4_toNat, z5_toNat]; decide)
  · exact chk _ _ _ Goldilocks.canonical_one (by rw [z1_toNat, z5_toNat, Goldilocks.toNat_one]; decide)
  · exact chk _ _ _ hcan4 (by rw [z2_toNat, z4_toNat]; decide)
  · exact chk _ _ _ hcan5 (by rw [z2_toNat, z3_toNat, z5_toNat]; decide)
  · exact chk _ _ _ Goldilocks.canonical_one (by rw [z2_toNat, z4_toNat, Goldilocks.toNat_one]; decide)
  · exact chk _ _ _ hcan1 (by rw [z2_toNat, z5_toNat, z1_toNat]; decide)
  · exact chk _ _ _ Goldilocks.canonical_one (by rw [z3_toNat, Goldilocks.toNat_one]; decide)
  · exact chk _ _ _ hcan1 (by rw [z3_toNat, z4_toNat, z1_toNat]; decide)
  · exact chk _ _ _ hcan2 (by rw [z3_toNat, z5_toNat, z2_toNat]; decide)
  · exact chk _ _ _ hcan2 (by rw [z4_toNat, z2_toNat]; decide)
  · exact chk _ _ _ hcan3 (by rw [z4_toNat, z5_toNat, z3_toNat]; decide)
  · exact chk _ _ _ hcan4 (by rw [z5_toNat, z4_toNat]; decide)

private theorem mul_z3_eq_neg (x : Goldilocks) : Goldilocks.mul x Z3 = Goldilocks.neg x := by
  apply eq_of_toNat_eq (Goldilocks.canonical_mul _ _) (Goldilocks.canonical_neg _)
  rw [Goldilocks.toNat_mul, z3_toNat, Goldilocks.toNat_neg]
  have hx := Goldilocks.toNat_lt x
  have hp : 1 < modulus := by dsimp only [modulus, goldilocksMod]; decide
  rw [show (18446744069414584320 : Nat) = modulus - 1 from rfl]
  generalize x.toNat = a at hx ⊢
  generalize modulus = p at hp hx ⊢
  by_cases ha : a = 0
  · subst ha; simp only [Nat.zero_mul, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
  · have hsum : (a * (p - 1) + a) % p = 0 := by
      rw [← Nat.mul_succ, show (p - 1).succ = p by omega, Nat.mul_mod_left]
    have hlt1 : a * (p - 1) % p < p := Nat.mod_lt _ (by omega)
    rw [Nat.add_mod, Nat.mod_eq_of_lt hx] at hsum
    have hsum_eq : a * (p - 1) % p + a = p := by
      by_cases hs : a * (p - 1) % p + a < p
      · rw [Nat.mod_eq_of_lt hs] at hsum; omega
      · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hs),
          Nat.mod_eq_of_lt (by omega : a * (p - 1) % p + a - p < p)] at hsum; omega
    rw [Nat.mod_eq_of_lt (by omega : p - a < p)]; omega

theorem frobenius_add (a b : Fp6) : frobenius (add a b) = add (frobenius a) (frobenius b) := by
  apply ext_of_toNat (canonical_frobenius _) (canonical_add _ _)
  · unfold frobenius add; dsimp only
    rw [Goldilocks.toNat_canonicalize, Goldilocks.toNat_add, Goldilocks.toNat_add,
      Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize]
  all_goals
    unfold frobenius add; dsimp only
    rw [Goldilocks.toNat_mul, Goldilocks.toNat_add, Goldilocks.toNat_add,
      Goldilocks.toNat_mul, Goldilocks.toNat_mul]
    simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_mul_mod]
    rw [Nat.add_mul]

theorem frobenius_ofBase (x : Goldilocks) : frobenius (ofBase x) = ofBase x := by
  unfold frobenius ofBase; dsimp only
  simp only [canonicalize_of_canonical_gl (Goldilocks.canonical_canonicalize x),
    Goldilocks.zero_mul]

theorem frobenius2_eq (a : Fp6) : frobenius2 a = frobenius (frobenius a) := by
  obtain ⟨h11, _, _, _, _, h22, _, _, _, h33, _, _, h44, _, h55⟩ := z_mul_table
  unfold frobenius2 frobenius; dsimp only
  rw [canonicalize_of_canonical_gl (Goldilocks.canonical_canonicalize _),
    Goldilocks.mul_assoc, h11, Goldilocks.mul_assoc, h22,
    Goldilocks.mul_assoc, h33, Goldilocks.mul_one,
    Goldilocks.mul_assoc, h44, Goldilocks.mul_assoc, h55]

theorem frobenius3_eq (a : Fp6) : frobenius3 a = frobenius (frobenius2 a) := by
  have gl_neg_can : ∀ x : Goldilocks, x.canonicalize.neg = x.neg := fun x =>
    eq_of_toNat_eq (Goldilocks.canonical_neg _) (Goldilocks.canonical_neg _)
      (by rw [Goldilocks.toNat_neg, Goldilocks.toNat_neg, Goldilocks.toNat_canonicalize])
  obtain ⟨_, h12, _, _, _, _, _, h24, _, _, _, _, _, h45, _⟩ := z_mul_table
  unfold frobenius3 frobenius2 frobenius; dsimp only
  simp only [canonicalize_of_canonical_gl (Goldilocks.canonical_canonicalize _),
    Goldilocks.mul_assoc, Goldilocks.mul_comm Z2 Z1, h12,
    Goldilocks.mul_comm Z4 Z2, h24, h45,
    Goldilocks.mul_one, mul_z3_eq_neg, gl_neg_can]

theorem frobenius_pow6 (a : Fp6) :
    frobenius (frobenius (frobenius (frobenius (frobenius (frobenius a))))) = canonicalize a := by
  have gl_neg_neg : ∀ x : Goldilocks, x.neg.neg = x.canonicalize := fun x => by
    apply eq_of_toNat_eq (Goldilocks.canonical_neg _) (Goldilocks.canonical_canonicalize _)
    rw [Goldilocks.toNat_neg, Goldilocks.toNat_neg, Goldilocks.toNat_canonicalize]
    have hx := Goldilocks.toNat_lt x
    have hp : 0 < modulus := by dsimp only [modulus, goldilocksMod]; decide
    generalize x.toNat = v at hx ⊢
    generalize modulus = p at hp hx ⊢
    by_cases hv : v = 0
    · subst hv; simp only [Nat.sub_zero, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega : p - v < p),
        show p - (p - v) = v by omega, Nat.mod_eq_of_lt hx]
  rw [← frobenius2_eq a, ← frobenius3_eq a, ← frobenius2_eq (frobenius3 a), ← frobenius3_eq (frobenius3 a)]
  unfold frobenius3 canonicalize; dsimp only
  rw [canonicalize_of_canonical_gl (Goldilocks.canonical_canonicalize _),
    canonicalize_of_canonical_gl (Goldilocks.canonical_canonicalize _),
    canonicalize_of_canonical_gl (Goldilocks.canonical_canonicalize _),
    gl_neg_neg, gl_neg_neg, gl_neg_neg]

theorem frobenius_pow6_of_canonical {a : Fp6} (ha : a.Canonical) :
    frobenius (frobenius (frobenius (frobenius (frobenius (frobenius a))))) = a := by
  rw [frobenius_pow6, canonicalize_of_canonical ha]

theorem frobeniusN_zero (a : Fp6) : frobeniusN 0 a = canonicalize a := rfl

theorem frobeniusN_succ (k : Nat) (a : Fp6) :
    frobeniusN (k + 1) a = frobenius (frobeniusN k a) := by
  unfold frobeniusN
  have hm : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
  rw [hm]
  have hlt : k % 6 < 6 := Nat.mod_lt k (by decide)
  have hcases : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hcases with h | h | h | h | h | h <;> rw [h]
  · change frobenius a = frobenius (canonicalize a)
    unfold frobenius canonicalize; dsimp only
    simp only [canonicalize_of_canonical_gl (Goldilocks.canonical_canonicalize _),
      Goldilocks.mul_comm _ Z1, Goldilocks.mul_comm _ Z2, Goldilocks.mul_comm _ Z3,
      Goldilocks.mul_comm _ Z4, Goldilocks.mul_comm _ Z5]
    apply ext_of_toNat (by
      exact ⟨Goldilocks.canonical_canonicalize _, Goldilocks.canonical_mul _ _,
        Goldilocks.canonical_mul _ _, Goldilocks.canonical_mul _ _,
        Goldilocks.canonical_mul _ _, Goldilocks.canonical_mul _ _⟩)
      (by
      exact ⟨Goldilocks.canonical_canonicalize _, Goldilocks.canonical_mul _ _,
        Goldilocks.canonical_mul _ _, Goldilocks.canonical_mul _ _,
        Goldilocks.canonical_mul _ _, Goldilocks.canonical_mul _ _⟩)
    all_goals simp only [Goldilocks.toNat_mul, Goldilocks.toNat_canonicalize]
  · exact frobenius2_eq a
  · exact frobenius3_eq a
  · rfl
  · exact frobenius2_eq (frobenius3 a)
  · rw [show (5 + 1) % 6 = 0 from rfl]
    change canonicalize a = frobenius (frobenius2 (frobenius3 a))
    rw [frobenius2_eq, frobenius3_eq, frobenius2_eq, frobenius_pow6]

private theorem mul_z_pair (x y zx zy z : Goldilocks) (hz : Goldilocks.mul zx zy = z) :
    (Goldilocks.mul x zx).toNat * (Goldilocks.mul y zy).toNat % modulus =
      (x.toNat * y.toNat * z.toNat) % modulus := by
  rw [Goldilocks.toNat_mul, Goldilocks.toNat_mul, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod,
    ← Nat.mul_mod, ← hz, Goldilocks.toNat_mul, Nat.mul_mod (x.toNat * y.toNat), Nat.mod_mod,
    ← Nat.mul_mod]
  congr 1
  rw [Nat.mul_assoc x.toNat zx.toNat (y.toNat * zy.toNat),
    Nat.mul_left_comm zx.toNat y.toNat zy.toNat, ← Nat.mul_assoc x.toNat y.toNat]

theorem frobenius_mul (a b : Fp6) :
    frobenius (mul a b) = mul (frobenius a) (frobenius b) := by
  obtain ⟨h11, h12, h13, h14, h15, h22, h23, h24, h25, h33, h34, h35, h44, h45, h55⟩ := z_mul_table
  have hz : ∀ (x y : Goldilocks) (zx zy : Goldilocks),
      (x.toNat * zx.toNat % modulus) * (y.toNat * zy.toNat % modulus) % modulus =
      (x.toNat * y.toNat * (Goldilocks.mul zx zy).toNat) % modulus := fun x y zx zy => by
    rw [← Goldilocks.toNat_mul, ← Goldilocks.toNat_mul]
    exact mul_z_pair x y zx zy (Goldilocks.mul zx zy) rfl
  have mod_add_congr : ∀ {x y u v : Nat},
      x % modulus = u % modulus → y % modulus = v % modulus →
      (x + y) % modulus = (u + v) % modulus := fun h1 h2 => by
    rw [Nat.add_mod, h1, h2, ← Nat.add_mod]
  have mod_mul7_congr : ∀ {x u : Nat},
      x % modulus = u % modulus → (7 * x) % modulus = (7 * u) % modulus := fun h => by
    rw [Nat.mul_mod 7, h, ← Nat.mul_mod 7]
  have mod_mul_z_one : ∀ (x y : Nat) (zx zy : Goldilocks),
      Goldilocks.mul zx zy = Goldilocks.one →
      (x * y) % modulus = ((x * zx.toNat % modulus) * (y * zy.toNat % modulus)) % modulus := by
    intro x y zx zy h
    have hzx : (zx.toNat * zy.toNat) % modulus = 1 := by
      have hm := congrArg Goldilocks.toNat h
      rwa [Goldilocks.toNat_mul, Goldilocks.toNat_one] at hm
    symm
    calc ((x * zx.toNat % modulus) * (y * zy.toNat % modulus)) % modulus
      _ = ((x * zx.toNat) * (y * zy.toNat)) % modulus := by
          simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
      _ = ((x * y) * (zx.toNat * zy.toNat)) % modulus := by congr 1; ac_rfl
      _ = ((x * y) * ((zx.toNat * zy.toNat) % modulus)) % modulus := by
          simp only [Nat.mul_mod_mod]
      _ = (x * y) % modulus := by rw [hzx, Nat.mul_one]
  have mod_mul_z : ∀ (x y : Nat) (zx zy zout : Goldilocks),
      Goldilocks.mul zx zy = zout →
      (x * y * zout.toNat) % modulus = ((x * zx.toNat % modulus) * (y * zy.toNat % modulus)) % modulus := by
    intro x y zx zy zout h
    have hzx : (zx.toNat * zy.toNat) % modulus = zout.toNat := by
      have hm := congrArg Goldilocks.toNat h
      rwa [Goldilocks.toNat_mul] at hm
    symm
    calc ((x * zx.toNat % modulus) * (y * zy.toNat % modulus)) % modulus
      _ = ((x * zx.toNat) * (y * zy.toNat)) % modulus := by
          simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
      _ = ((x * y) * (zx.toNat * zy.toNat)) % modulus := by congr 1; ac_rfl
      _ = ((x * y) * ((zx.toNat * zy.toNat) % modulus)) % modulus := by
          simp only [Nat.mul_mod_mod]
      _ = (x * y * zout.toNat) % modulus := by rw [hzx]
  have mod_mul_z_left : ∀ (x y : Nat) (z : Goldilocks),
      (x * y * z.toNat) % modulus = (x * (y * z.toNat % modulus)) % modulus := by
    intro x y z
    rw [Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
  have mod_mul_z_right : ∀ (x y : Nat) (z : Goldilocks),
      (x * y * z.toNat) % modulus = ((x * z.toNat % modulus) * y) % modulus := by
    intro x y z
    rw [Nat.mul_mod _ y, Nat.mod_mod, ← Nat.mul_mod, show x * z.toNat * y = x * y * z.toNat by ac_rfl]
  have mod_sum_mul_z : ∀ (s : Nat) (z : Goldilocks),
      (s % modulus * z.toNat) % modulus = (s * z.toNat) % modulus := by
    intro s z; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  apply ext_of_toNat (canonical_frobenius _) (canonical_mul _ _)
  · unfold frobenius; dsimp only
    rw [Goldilocks.toNat_canonicalize, toNat_mul_c0, toNat_mul_c0]
    simp only [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul]
    apply mod_add_congr rfl
    apply mod_mul7_congr
    refine mod_add_congr (mod_add_congr (mod_add_congr (mod_add_congr ?_ ?_) ?_) ?_) ?_
    · exact mod_mul_z_one _ _ Z1 Z5 h15
    · exact mod_mul_z_one _ _ Z2 Z4 h24
    · exact mod_mul_z_one _ _ Z3 Z3 h33
    · exact mod_mul_z_one _ _ Z4 Z2 (by rw [Goldilocks.mul_comm, h24])
    · exact mod_mul_z_one _ _ Z5 Z1 (by rw [Goldilocks.mul_comm, h15])
  · unfold frobenius; dsimp only
    rw [Goldilocks.toNat_mul, toNat_mul_c1, toNat_mul_c1]
    simp only [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul]
    rw [mod_sum_mul_z, show (a.c0.toNat * b.c1.toNat + a.c1.toNat * b.c0.toNat +
        7 * (a.c2.toNat * b.c5.toNat + a.c3.toNat * b.c4.toNat + a.c4.toNat * b.c3.toNat + a.c5.toNat * b.c2.toNat)) * Z1.toNat =
        (a.c0.toNat * b.c1.toNat * Z1.toNat + a.c1.toNat * b.c0.toNat * Z1.toNat) +
        7 * (a.c2.toNat * b.c5.toNat * Z1.toNat + a.c3.toNat * b.c4.toNat * Z1.toNat +
             a.c4.toNat * b.c3.toNat * Z1.toNat + a.c5.toNat * b.c2.toNat * Z1.toNat) by
      simp only [Nat.add_mul, Nat.mul_assoc]]
    refine mod_add_congr (mod_add_congr (mod_mul_z_left _ _ Z1) (mod_mul_z_right _ _ Z1)) (mod_mul7_congr ?_)
    exact mod_add_congr (mod_add_congr (mod_add_congr
      (mod_mul_z _ _ Z2 Z5 Z1 h25)
      (mod_mul_z _ _ Z3 Z4 Z1 h34))
      (mod_mul_z _ _ Z4 Z3 Z1 (by rw [Goldilocks.mul_comm, h34])))
      (mod_mul_z _ _ Z5 Z2 Z1 (by rw [Goldilocks.mul_comm, h25]))
  · unfold frobenius; dsimp only
    rw [Goldilocks.toNat_mul, toNat_mul_c2, toNat_mul_c2]
    simp only [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul]
    rw [mod_sum_mul_z, show (a.c0.toNat * b.c2.toNat + a.c1.toNat * b.c1.toNat + a.c2.toNat * b.c0.toNat +
        7 * (a.c3.toNat * b.c5.toNat + a.c4.toNat * b.c4.toNat + a.c5.toNat * b.c3.toNat)) * Z2.toNat =
        (a.c0.toNat * b.c2.toNat * Z2.toNat + a.c1.toNat * b.c1.toNat * Z2.toNat + a.c2.toNat * b.c0.toNat * Z2.toNat) +
        7 * (a.c3.toNat * b.c5.toNat * Z2.toNat + a.c4.toNat * b.c4.toNat * Z2.toNat + a.c5.toNat * b.c3.toNat * Z2.toNat) by
      simp only [Nat.add_mul, Nat.mul_assoc]]
    refine mod_add_congr (mod_add_congr (mod_add_congr
      (mod_mul_z_left _ _ Z2) (mod_mul_z _ _ Z1 Z1 Z2 h11)) (mod_mul_z_right _ _ Z2)) (mod_mul7_congr ?_)
    exact mod_add_congr (mod_add_congr
      (mod_mul_z _ _ Z3 Z5 Z2 h35)
      (mod_mul_z _ _ Z4 Z4 Z2 h44))
      (mod_mul_z _ _ Z5 Z3 Z2 (by rw [Goldilocks.mul_comm, h35]))
  · unfold frobenius; dsimp only
    rw [Goldilocks.toNat_mul, toNat_mul_c3, toNat_mul_c3]
    simp only [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul]
    rw [mod_sum_mul_z, show (a.c0.toNat * b.c3.toNat + a.c1.toNat * b.c2.toNat + a.c2.toNat * b.c1.toNat + a.c3.toNat * b.c0.toNat +
        7 * (a.c4.toNat * b.c5.toNat + a.c5.toNat * b.c4.toNat)) * Z3.toNat =
        (a.c0.toNat * b.c3.toNat * Z3.toNat + a.c1.toNat * b.c2.toNat * Z3.toNat +
         a.c2.toNat * b.c1.toNat * Z3.toNat + a.c3.toNat * b.c0.toNat * Z3.toNat) +
        7 * (a.c4.toNat * b.c5.toNat * Z3.toNat + a.c5.toNat * b.c4.toNat * Z3.toNat) by
      simp only [Nat.add_mul, Nat.mul_assoc]]
    refine mod_add_congr (mod_add_congr (mod_add_congr (mod_add_congr
      (mod_mul_z_left _ _ Z3) (mod_mul_z _ _ Z1 Z2 Z3 h12))
      (mod_mul_z _ _ Z2 Z1 Z3 (by rw [Goldilocks.mul_comm, h12]))) (mod_mul_z_right _ _ Z3)) (mod_mul7_congr ?_)
    exact mod_add_congr
      (mod_mul_z _ _ Z4 Z5 Z3 h45)
      (mod_mul_z _ _ Z5 Z4 Z3 (by rw [Goldilocks.mul_comm, h45]))
  · unfold frobenius; dsimp only
    rw [Goldilocks.toNat_mul, toNat_mul_c4, toNat_mul_c4]
    simp only [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul]
    rw [mod_sum_mul_z, show (a.c0.toNat * b.c4.toNat + a.c1.toNat * b.c3.toNat + a.c2.toNat * b.c2.toNat +
        a.c3.toNat * b.c1.toNat + a.c4.toNat * b.c0.toNat + 7 * (a.c5.toNat * b.c5.toNat)) * Z4.toNat =
        (a.c0.toNat * b.c4.toNat * Z4.toNat + a.c1.toNat * b.c3.toNat * Z4.toNat +
         a.c2.toNat * b.c2.toNat * Z4.toNat + a.c3.toNat * b.c1.toNat * Z4.toNat +
         a.c4.toNat * b.c0.toNat * Z4.toNat) + 7 * (a.c5.toNat * b.c5.toNat * Z4.toNat) by
      simp only [Nat.add_mul, Nat.mul_assoc]]
    refine mod_add_congr (mod_add_congr (mod_add_congr (mod_add_congr (mod_add_congr
      (mod_mul_z_left _ _ Z4) (mod_mul_z _ _ Z1 Z3 Z4 h13)) (mod_mul_z _ _ Z2 Z2 Z4 h22))
      (mod_mul_z _ _ Z3 Z1 Z4 (by rw [Goldilocks.mul_comm, h13]))) (mod_mul_z_right _ _ Z4))
      (mod_mul7_congr (mod_mul_z _ _ Z5 Z5 Z4 h55))
  · unfold frobenius; dsimp only
    rw [Goldilocks.toNat_mul, toNat_mul_c5, toNat_mul_c5]
    simp only [Goldilocks.toNat_canonicalize, Goldilocks.toNat_mul]
    rw [mod_sum_mul_z, show (a.c0.toNat * b.c5.toNat + a.c1.toNat * b.c4.toNat + a.c2.toNat * b.c3.toNat +
        a.c3.toNat * b.c2.toNat + a.c4.toNat * b.c1.toNat + a.c5.toNat * b.c0.toNat) * Z5.toNat =
        a.c0.toNat * b.c5.toNat * Z5.toNat + a.c1.toNat * b.c4.toNat * Z5.toNat +
        a.c2.toNat * b.c3.toNat * Z5.toNat + a.c3.toNat * b.c2.toNat * Z5.toNat +
        a.c4.toNat * b.c1.toNat * Z5.toNat + a.c5.toNat * b.c0.toNat * Z5.toNat by
      simp only [Nat.add_mul]]
    exact mod_add_congr (mod_add_congr (mod_add_congr (mod_add_congr (mod_add_congr
      (mod_mul_z_left _ _ Z5) (mod_mul_z _ _ Z1 Z4 Z5 h14)) (mod_mul_z _ _ Z2 Z3 Z5 h23))
      (mod_mul_z _ _ Z3 Z2 Z5 (by rw [Goldilocks.mul_comm, h23])))
      (mod_mul_z _ _ Z4 Z1 Z5 (by rw [Goldilocks.mul_comm, h14])))
      (mod_mul_z_right _ _ Z5)

theorem frobeniusN_add (k : Nat) (a b : Fp6) :
    frobeniusN k (add a b) = add (frobeniusN k a) (frobeniusN k b) := by
  induction k with
  | zero =>
    rw [frobeniusN_zero, frobeniusN_zero, frobeniusN_zero,
      canonicalize_of_canonical (canonical_add a b)]
    apply ext_of_toNat (canonical_add _ _) (canonical_add _ _)
    all_goals unfold add canonicalize; dsimp only; simp only [Goldilocks.toNat_add, Goldilocks.toNat_canonicalize]
  | succ k ih =>
    rw [frobeniusN_succ, frobeniusN_succ, frobeniusN_succ, ih, frobenius_add]

theorem frobeniusN_mul (k : Nat) (a b : Fp6) :
    frobeniusN k (mul a b) = mul (frobeniusN k a) (frobeniusN k b) := by
  induction k with
  | zero =>
    rw [frobeniusN_zero, frobeniusN_zero, frobeniusN_zero,
      canonicalize_of_canonical (canonical_mul a b), mul_canonicalize_left, mul_canonicalize_right]
  | succ k ih =>
    rw [frobeniusN_succ, frobeniusN_succ, frobeniusN_succ, ih, frobenius_mul]

theorem frobeniusN_ofBase (k : Nat) (x : Goldilocks) :
    frobeniusN k (ofBase x) = ofBase x := by
  induction k with
  | zero => exact canonicalize_of_canonical (canonical_ofBase x)
  | succ k ih => rw [frobeniusN_succ, ih, frobenius_ofBase]

private theorem frobenius_isNonZero {a : Fp6} (ha : a.IsNonZero) : (frobenius a).IsNonZero := by
  unfold frobenius IsNonZero; dsimp only
  have h0 : (Goldilocks.mul a.c1 Z1).toNat = 0 → a.c1.toNat = 0 := fun h =>
    (Goldilocks.mul_eq_zero_iff a.c1 Z1).mp h |>.resolve_right (by rw [z1_toNat]; decide)
  have h2 : (Goldilocks.mul a.c2 Z2).toNat = 0 → a.c2.toNat = 0 := fun h =>
    (Goldilocks.mul_eq_zero_iff a.c2 Z2).mp h |>.resolve_right (by rw [z2_toNat]; decide)
  have h3 : (Goldilocks.mul a.c3 Z3).toNat = 0 → a.c3.toNat = 0 := fun h =>
    (Goldilocks.mul_eq_zero_iff a.c3 Z3).mp h |>.resolve_right (by rw [z3_toNat]; decide)
  have h4 : (Goldilocks.mul a.c4 Z4).toNat = 0 → a.c4.toNat = 0 := fun h =>
    (Goldilocks.mul_eq_zero_iff a.c4 Z4).mp h |>.resolve_right (by rw [z4_toNat]; decide)
  have h5 : (Goldilocks.mul a.c5 Z5).toNat = 0 → a.c5.toNat = 0 := fun h =>
    (Goldilocks.mul_eq_zero_iff a.c5 Z5).mp h |>.resolve_right (by rw [z5_toNat]; decide)
  rcases ha with hc | hc | hc | hc | hc | hc
  · exact Or.inl (by rwa [Goldilocks.toNat_canonicalize])
  · exact Or.inr (Or.inl fun hz => hc (h0 hz))
  · exact Or.inr (Or.inr (Or.inl fun hz => hc (h2 hz)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl fun hz => hc (h3 hz))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun hz => hc (h4 hz)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun hz => hc (h5 hz)))))

private theorem mul_frobenius3_odd_zero (a : Fp6) :
    (mul a (frobenius3 a)).c1 = Goldilocks.zero ∧
    (mul a (frobenius3 a)).c3 = Goldilocks.zero ∧
    (mul a (frobenius3 a)).c5 = Goldilocks.zero := by
  have hcancel : ∀ x y : Nat, x < modulus → y < modulus →
      (x * (modulus - y) + y * x) % modulus = 0 := by
    intro x y _ hy
    have h1 : x * (modulus - y) + y * x = x * modulus := by
      rw [Nat.mul_comm y x, ← Nat.mul_add, show (modulus - y) + y = modulus by omega]
    rw [h1, Nat.mul_mod_left]
  have hneg_mod : ∀ (x y : Nat), (x * ((modulus - y) % modulus)) % modulus = (x * (modulus - y)) % modulus :=
    fun x y => by rw [Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod]
  have hm7 : ∀ a b : Nat, (a + 7 * b) % modulus = (a % modulus + (7 * (b % modulus)) % modulus) % modulus := by
    intro a b
    calc (a + 7 * b) % modulus
      _ = (a % modulus + (7 * b) % modulus) % modulus := Nat.add_mod a (7 * b) modulus
      _ = (a % modulus + (7 * (b % modulus)) % modulus) % modulus := by rw [Nat.mul_mod_mod]
  have hsum_mod1 : ∀ x1 x2 x3 x4 x5 x6 : Nat,
      (x1 + x2 + 7 * (x3 + x4 + x5 + x6)) % modulus =
      ((x1 + x2) % modulus + 7 * (((x3 + x6) % modulus + (x5 + x4) % modulus) % modulus) % modulus) % modulus := by
    intro x1 x2 x3 x4 x5 x6
    rw [hm7, show x3 + x4 + x5 + x6 = (x3 + x6) + (x5 + x4) by omega, Nat.add_mod (x3 + x6)]
  have hsum_mod3 : ∀ x1 x2 x3 x4 x5 x6 : Nat,
      (x1 + x2 + x3 + x4 + 7 * (x5 + x6)) % modulus =
      (((x1 + x4) % modulus + (x3 + x2) % modulus) % modulus + 7 * ((x5 + x6) % modulus) % modulus) % modulus := by
    intro x1 x2 x3 x4 x5 x6
    rw [hm7, show x1 + x2 + x3 + x4 = (x1 + x4) + (x3 + x2) by omega, Nat.add_mod (x1 + x4)]
  have hsum_mod5 : ∀ x1 x2 x3 x4 x5 x6 : Nat,
      (x1 + x2 + x3 + x4 + x5 + x6) % modulus =
      (((x1 + x6) % modulus + (x3 + x4) % modulus) % modulus + (x5 + x2) % modulus) % modulus := by
    intro x1 x2 x3 x4 x5 x6
    rw [show x1 + x2 + x3 + x4 + x5 + x6 = ((x1 + x6) + (x3 + x4)) + (x5 + x2) by omega]
    simp only [Nat.mod_add_mod, Nat.add_mod_mod]
  refine ⟨?_, ?_, ?_⟩
  · apply eq_of_toNat_eq (canonical_mul a _).2.1 Goldilocks.canonical_zero
    rw [toNat_mul_c1, Goldilocks.toNat_zero]
    unfold frobenius3; dsimp only
    simp only [Goldilocks.toNat_canonicalize, Goldilocks.toNat_neg]
    have hcancel' : ∀ x y : Nat, x < modulus → y < modulus →
        (x * ((modulus - y) % modulus) + y * x) % modulus = 0 := fun x y hx hy => by
      rw [Nat.add_mod, hneg_mod, ← Nat.add_mod]; exact hcancel x y hx hy
    rw [hsum_mod1, hcancel' _ _ (toNat_lt _) (toNat_lt _),
      hcancel' _ _ (toNat_lt _) (toNat_lt _),
      hcancel' _ _ (toNat_lt _) (toNat_lt _)]
    decide
  · apply eq_of_toNat_eq (canonical_mul a _).2.2.2.1 Goldilocks.canonical_zero
    rw [toNat_mul_c3, Goldilocks.toNat_zero]
    unfold frobenius3; dsimp only
    simp only [Goldilocks.toNat_canonicalize, Goldilocks.toNat_neg]
    have hcancel' : ∀ x y : Nat, x < modulus → y < modulus →
        (x * ((modulus - y) % modulus) + y * x) % modulus = 0 := fun x y hx hy => by
      rw [Nat.add_mod, hneg_mod, ← Nat.add_mod]; exact hcancel x y hx hy
    rw [hsum_mod3, hcancel' _ _ (toNat_lt _) (toNat_lt _),
      hcancel' _ _ (toNat_lt _) (toNat_lt _),
      hcancel' _ _ (toNat_lt _) (toNat_lt _)]
    decide
  · apply eq_of_toNat_eq (canonical_mul a _).2.2.2.2.2 Goldilocks.canonical_zero
    rw [toNat_mul_c5, Goldilocks.toNat_zero]
    unfold frobenius3; dsimp only
    simp only [Goldilocks.toNat_canonicalize, Goldilocks.toNat_neg]
    have hcancel' : ∀ x y : Nat, x < modulus → y < modulus →
        (x * ((modulus - y) % modulus) + y * x) % modulus = 0 := fun x y hx hy => by
      rw [Nat.add_mod, hneg_mod, ← Nat.add_mod]; exact hcancel x y hx hy
    rw [hsum_mod5, hcancel' _ _ (toNat_lt _) (toNat_lt _),
      hcancel' _ _ (toNat_lt _) (toNat_lt _),
      hcancel' _ _ (toNat_lt _) (toNat_lt _)]
    decide

/-- `a · φ(a) · φ²(a) · φ³(a) · φ⁴(a) · φ⁵(a) = ofBase (norm a)` (all 5 higher limbs vanish). -/
theorem mul_frobeniusChain_eq_ofBase (a : Fp6) :
    mul a (frobeniusChain a) = ofBase (norm a) := by
  have hprod : mul a (frobeniusChain a) =
      let t0 := mul a (frobenius3 a)
      mul t0 (mul (frobenius t0) (frobenius (frobenius t0))) := by
    unfold frobeniusChain
    dsimp only
    rw [← mul_assoc, ← mul_assoc]
  -- For any `t` with odd limbs 0, `t · φ(t) · φ²(t)` is fixed by `φ` and `φ³`, hence in `𝔽_p`.
  have hneg_fix : ∀ c : Goldilocks, (modulus - c.toNat) % modulus = c.toNat → c.toNat = 0 := by
    intro c hc
    have hlt := Goldilocks.toNat_lt c
    have hodd : modulus % 2 = 1 := by decide
    generalize c.toNat = v at hlt hc
    generalize modulus = p at hodd hlt hc
    by_cases hv : v = 0
    · exact hv
    · rw [Nat.mod_eq_of_lt (by omega : p - v < p)] at hc; omega
  have hfixed : ∀ x : Fp6, x.Canonical → frobenius x = x → frobenius3 x = x →
      x = ofBase x.c0 := by
    intro x hx hf1 hf3
    have h1 : x.c1.toNat = 0 := by
      have hc := congrArg (fun y => y.c1.toNat) hf3
      unfold frobenius3 at hc; dsimp only at hc
      rw [Goldilocks.toNat_neg] at hc; exact hneg_fix x.c1 hc
    have h3 : x.c3.toNat = 0 := by
      have hc := congrArg (fun y => y.c3.toNat) hf3
      unfold frobenius3 at hc; dsimp only at hc
      rw [Goldilocks.toNat_neg] at hc; exact hneg_fix x.c3 hc
    have h5 : x.c5.toNat = 0 := by
      have hc := congrArg (fun y => y.c5.toNat) hf3
      unfold frobenius3 at hc; dsimp only at hc
      rw [Goldilocks.toNat_neg] at hc; exact hneg_fix x.c5 hc
    have hnz : ∀ (c z : Goldilocks), c.toNat * z.toNat % modulus = c.toNat →
        z.toNat ≠ 1 → c.toNat = 0 := by
      intro c z hcz hz1
      by_cases hc0 : c.toNat = 0
      · exact hc0
      · exfalso
        have h1 : (c.toNat * (z.toNat + modulus - 1)) % modulus = 0 := by
          have hclt := Goldilocks.toNat_lt c
          have hzlt := Goldilocks.toNat_lt z
          have hp : 0 < modulus := by dsimp only [modulus, goldilocksMod]; decide
          have hsplit : c.toNat * (z.toNat + modulus - 1) + c.toNat =
              c.toNat * z.toNat + c.toNat * modulus := by
            rw [← Nat.mul_succ, show (z.toNat + modulus - 1).succ = z.toNat + modulus by omega,
              Nat.mul_add]
          have hmod_eq : (c.toNat * (z.toNat + modulus - 1) + c.toNat) % modulus = c.toNat := by
            rw [hsplit, Nat.add_mul_mod_self_right, hcz]
          have hlt_lhs : c.toNat * (z.toNat + modulus - 1) % modulus < modulus :=
            Nat.mod_lt _ hp
          rw [Nat.add_mod, Nat.mod_eq_of_lt hclt] at hmod_eq
          generalize c.toNat * (z.toNat + modulus - 1) % modulus = r at hmod_eq hlt_lhs
          generalize c.toNat = cv at hmod_eq hclt
          generalize modulus = p at hmod_eq hlt_lhs hclt hp
          by_cases hsum : r + cv < p
          · rw [Nat.mod_eq_of_lt hsum] at hmod_eq; omega
          · have hsub : r + cv - p < p := by omega
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at hmod_eq; omega
        rcases mul_mod_eq_zero_of_primRoot goldilocks_primRoot h1 with hc' | hz'
        · rw [Nat.mod_eq_of_lt (Goldilocks.toNat_lt c)] at hc'; exact hc0 hc'
        · have hzlt := Goldilocks.toNat_lt z
          have hp : 1 < modulus := by dsimp only [modulus, goldilocksMod]; decide
          generalize z.toNat = zv at hzlt hz1 hz'
          generalize modulus = p at hp hzlt hz'
          by_cases hz0 : zv = 0
          · subst hz0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : p - 1 < p)] at hz'; omega
          · rw [show zv + p - 1 = p + (zv - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega : zv - 1 < p)] at hz'; omega
    have h2 : x.c2.toNat = 0 := by
      have hc := congrArg (fun y => y.c2.toNat) hf1
      unfold frobenius at hc; dsimp only at hc
      rw [Goldilocks.toNat_mul] at hc
      exact hnz x.c2 Z2 hc (by rw [z2_toNat]; decide)
    have h4 : x.c4.toNat = 0 := by
      have hc := congrArg (fun y => y.c4.toNat) hf1
      unfold frobenius at hc; dsimp only at hc
      rw [Goldilocks.toNat_mul] at hc
      exact hnz x.c4 Z4 hc (by rw [z4_toNat]; decide)
    exact ext_of_toNat hx (canonical_ofBase x.c0)
      (Goldilocks.toNat_canonicalize x.c0).symm h1 h2 h3 h4 h5
  have hfix3 : ∀ z : Fp6, z.Canonical →
      z.c1 = Goldilocks.zero → z.c3 = Goldilocks.zero → z.c5 = Goldilocks.zero → frobenius3 z = z := by
    intro z hz h1 h3 h5
    exact ext_of_toNat (canonical_frobenius3 z) hz
      (by unfold frobenius3; dsimp only; exact Goldilocks.toNat_canonicalize _)
      (by unfold frobenius3; dsimp only; rw [Goldilocks.toNat_neg, h1, Goldilocks.toNat_zero, Nat.sub_zero, Nat.mod_self])
      (by unfold frobenius3; dsimp only; exact Goldilocks.toNat_canonicalize _)
      (by unfold frobenius3; dsimp only; rw [Goldilocks.toNat_neg, h3, Goldilocks.toNat_zero, Nat.sub_zero, Nat.mod_self])
      (by unfold frobenius3; dsimp only; exact Goldilocks.toNat_canonicalize _)
      (by unfold frobenius3; dsimp only; rw [Goldilocks.toNat_neg, h5, Goldilocks.toNat_zero, Nat.sub_zero, Nat.mod_self])
  have hcomm13 : ∀ z : Fp6, frobenius3 (frobenius z) = frobenius (frobenius3 z) := fun z => by
    rw [frobenius3_eq, frobenius2_eq, frobenius3_eq, frobenius2_eq]
  have hstep : ∀ z : Fp6, frobenius3 z = z →
      let Q := mul z (mul (frobenius z) (frobenius (frobenius z)))
      frobenius3 Q = Q ∧ frobenius Q = Q := by
    intro z hz3
    dsimp only
    constructor
    · change frobeniusN 3 (mul z (mul (frobenius z) (frobenius (frobenius z)))) = _
      rw [frobeniusN_mul, frobeniusN_mul,
        show frobeniusN 3 z = frobenius3 z from rfl,
        show frobeniusN 3 (frobenius z) = frobenius (frobenius3 z) from hcomm13 z,
        show frobeniusN 3 (frobenius (frobenius z)) = frobenius (frobenius (frobenius3 z)) by
          change frobenius3 (frobenius (frobenius z)) = _; rw [hcomm13, hcomm13],
        hz3]
    · have hf3z : frobenius (frobenius (frobenius z)) = z := by
        rw [← frobenius2_eq z, ← frobenius3_eq z, hz3]
      rw [frobenius_mul, frobenius_mul, hf3z,
        mul_comm (frobenius (frobenius z)) z, ← mul_assoc,
        mul_comm (frobenius z) z, mul_assoc]
  have ht0_f3 : frobenius3 (mul a (frobenius3 a)) = mul a (frobenius3 a) := by
    obtain ⟨h1, h3, h5⟩ := mul_frobenius3_odd_zero a
    exact hfix3 _ (canonical_mul a _) h1 h3 h5
  obtain ⟨hQ_f3, hQ_f1⟩ := hstep (mul a (frobenius3 a)) ht0_f3
  have hOfBase := hfixed (mul a (frobeniusChain a)) (canonical_mul _ _)
    (by rw [hprod]; exact hQ_f1)
    (by rw [hprod]; exact hQ_f3)
  have hc0 : (mul a (frobeniusChain a)).c0 = norm a := rfl
  rw [hc0] at hOfBase
  exact hOfBase

theorem frobeniusChain_eq (a : Fp6) :
    frobeniusChain a =
      mul (mul (frobenius a) (frobenius2 a))
        (mul (frobenius3 a) (mul (frobeniusN 4 a) (frobeniusN 5 a))) := by
  have hrearr : ∀ x1 x2 x3 x4 x5 : Fp6,
      mul x3 (mul (mul x1 x4) (mul x2 x5)) = mul (mul x1 x2) (mul x3 (mul x4 x5)) :=
    fun x1 x2 x3 x4 x5 => by ac_rfl
  unfold frobeniusChain
  dsimp only
  have h4 : frobeniusN 4 a = frobenius (frobenius3 a) := rfl
  have h5 : frobeniusN 5 a = frobenius (frobenius (frobenius3 a)) := frobenius2_eq (frobenius3 a)
  rw [h4, h5, frobenius_mul, frobenius_mul, frobenius2_eq]
  exact hrearr (frobenius a) (frobenius (frobenius a)) (frobenius3 a)
    (frobenius (frobenius3 a)) (frobenius (frobenius (frobenius3 a)))

theorem norm_mul (a b : Fp6) : norm (mul a b) = Goldilocks.mul (norm a) (norm b) := by
  have hf3m : frobenius3 (mul a b) = mul (frobenius3 a) (frobenius3 b) := by
    rw [frobenius3_eq, frobenius2_eq, frobenius_mul, frobenius_mul, frobenius_mul,
      ← frobenius2_eq a, ← frobenius3_eq a, ← frobenius2_eq b, ← frobenius3_eq b]
  have hm4 : ∀ x y z w : Fp6, mul (mul x y) (mul z w) = mul (mul x z) (mul y w) := fun x y z w => by
    rw [mul_assoc x y (mul z w), ← mul_assoc y z w, mul_comm y z, mul_assoc z y w,
      ← mul_assoc x z (mul y w)]
  have hm10 : ∀ x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : Fp6,
      mul (mul x0 y0) (mul (mul (mul x1 y1) (mul x3 y3)) (mul (mul x2 y2) (mul x4 y4))) =
      mul (mul x0 (mul (mul x1 x3) (mul x2 x4))) (mul y0 (mul (mul y1 y3) (mul y2 y4))) :=
    fun x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 => by
      rw [hm4 x1 y1 x3 y3, hm4 x2 y2 x4 y4, hm4 (mul x1 x3) (mul y1 y3) (mul x2 x4) (mul y2 y4),
        hm4 x0 y0]
  have hcm : frobeniusChain (mul a b) = mul (frobeniusChain a) (frobeniusChain b) := by
    unfold frobeniusChain; dsimp only
    rw [hf3m]
    simp only [frobenius_mul]
    exact hm10 (frobenius3 a) (frobenius a) (frobenius (frobenius a)) (frobenius (frobenius3 a))
      (frobenius (frobenius (frobenius3 a))) (frobenius3 b) (frobenius b) (frobenius (frobenius b))
      (frobenius (frobenius3 b)) (frobenius (frobenius (frobenius3 b)))
  have h1 : ofBase (norm (mul a b)) = ofBase (Goldilocks.mul (norm a) (norm b)) := by
    rw [← mul_frobeniusChain_eq_ofBase (mul a b), hcm]
    calc mul (mul a b) (mul (frobeniusChain a) (frobeniusChain b))
      _ = mul (mul a (frobeniusChain a)) (mul b (frobeniusChain b)) := hm4 _ _ _ _
      _ = mul (ofBase (norm a)) (ofBase (norm b)) := by
          rw [mul_frobeniusChain_eq_ofBase, mul_frobeniusChain_eq_ofBase]
      _ = mulBase (norm a) (ofBase (norm b)) := ofBase_mul _ _
      _ = ofBase (Goldilocks.mul (norm a) (norm b)) := by
          apply ext_of_toNat (canonical_mulBase _ _) (canonical_ofBase _)
          · unfold mulBase ofBase; dsimp only
            rw [Goldilocks.toNat_mul, Goldilocks.toNat_canonicalize, Goldilocks.toNat_canonicalize,
              ← Goldilocks.toNat_mul]
          all_goals unfold mulBase ofBase; dsimp only; rw [Goldilocks.mul_zero]
  have hc0 := congrArg Fp6.c0 h1
  unfold ofBase at hc0; dsimp only at hc0
  rwa [canonicalize_of_canonical_gl (canonical_norm _),
    canonicalize_of_canonical_gl (Goldilocks.canonical_mul _ _)] at hc0

theorem norm_one : norm one = Goldilocks.one := by
  have hf1 : frobenius one = one := frobenius_ofBase Goldilocks.one
  have hf3 : frobenius3 one = one := by rw [frobenius3_eq, frobenius2_eq, hf1, hf1, hf1]
  have hc : frobeniusChain one = one := by
    unfold frobeniusChain; dsimp only
    simp only [hf3, hf1, one_mul, canonicalize_of_canonical canonical_one]
  have h := mul_frobeniusChain_eq_ofBase one
  rw [hc, one_mul, canonicalize_of_canonical canonical_one] at h
  have hc0 := congrArg Fp6.c0 h
  unfold ofBase one at hc0; dsimp only at hc0
  exact (canonicalize_of_canonical_gl (canonical_norm one)).symm.trans hc0.symm

/-- **Nonzero `Fp6` elements have nonzero norm in `𝔽_p`.** -/
theorem norm_ne_zero {a : Fp6} (ha : a.IsNonZero) : (norm a).toNat ≠ 0 := by
  have hnz3 : (frobenius3 a).IsNonZero := by
    rw [frobenius3_eq, frobenius2_eq]
    exact frobenius_isNonZero (frobenius_isNonZero (frobenius_isNonZero ha))
  have hm : ∀ x y : Fp6, x.IsNonZero → y.IsNonZero → (mul x y).IsNonZero := fun x y hx hy =>
    Classical.byContradiction fun hz => by
      rcases (mul_eq_zero_iff x y).mp hz with hx0 | hy0
      · exact hx0 hx
      · exact hy0 hy
  have ht0 : (mul a (frobenius3 a)).IsNonZero := hm a _ ha hnz3
  have ht1 : (frobenius (mul a (frobenius3 a))).IsNonZero := frobenius_isNonZero ht0
  have ht2 : (frobenius (frobenius (mul a (frobenius3 a)))).IsNonZero := frobenius_isNonZero ht1
  have hchain : (frobeniusChain a).IsNonZero := hm _ _ hnz3 (hm _ _ ht1 ht2)
  have hprod : (mul a (frobeniusChain a)).IsNonZero := hm _ _ ha hchain
  rw [mul_frobeniusChain_eq_ofBase] at hprod
  intro h0
  rcases hprod with h | h | h | h | h | h
  · unfold ofBase at h; dsimp only at h; rw [Goldilocks.toNat_canonicalize] at h; exact h h0
  · exact h rfl
  · exact h rfl
  · exact h rfl
  · exact h rfl
  · exact h rfl

/-- **`Fp6` multiplicative inverse cancellation**: `a * inv a = 1` for every nonzero `a : Fp6`. -/
theorem mul_inv_cancel {a : Fp6} (ha : a.IsNonZero) : mul a (inv a) = one := by
  have hnormNe := norm_ne_zero ha
  have hinvEq : inv a = mulBase (Goldilocks.inv (norm a)) (frobeniusChain a) := rfl
  rw [hinvEq, mul_comm, mulBase_mul, mul_comm (frobeniusChain a) a,
    mul_frobeniusChain_eq_ofBase a]
  apply ext_of_toNat (canonical_mulBase _ _) canonical_one
  · unfold mulBase ofBase one; dsimp only
    rw [Goldilocks.toNat_mul, Goldilocks.toNat_canonicalize, ← Goldilocks.toNat_mul,
      Goldilocks.inv_mul_cancel hnormNe]
  all_goals unfold mulBase ofBase one; dsimp only; rw [Goldilocks.mul_zero]

theorem inv_mul_cancel {a : Fp6} (ha : a.IsNonZero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv_cancel ha]

theorem inv_zero : inv zero = zero := by
  have hinvEq : inv zero = mulBase (Goldilocks.inv (norm zero)) (frobeniusChain zero) := rfl
  have hf0 : frobenius zero = zero := by
    apply ext_of_toNat (canonical_frobenius zero) canonical_zero
    · unfold frobenius zero; dsimp only; rw [Goldilocks.toNat_canonicalize]
    all_goals unfold frobenius zero; dsimp only; rw [Goldilocks.zero_mul]
  have hf30 : frobenius3 zero = zero := by rw [frobenius3_eq, frobenius2_eq, hf0, hf0, hf0]
  have hc0 : frobeniusChain zero = zero := by
    unfold frobeniusChain; dsimp only; simp only [hf30, zero_mul]
  rw [hinvEq, hc0]
  apply ext_of_toNat (canonical_mulBase _ _) canonical_zero
  all_goals unfold mulBase zero; dsimp only; rw [Goldilocks.mul_zero]

/-! ## Exponentiation Laws -/

private def powSpec (a : Fp6) : Nat → Fp6
  | 0 => one
  | e + 1 => mul (powSpec a e) a

private theorem powSpec_add (a : Fp6) : ∀ e1 e2 : Nat,
    powSpec a (e1 + e2) = mul (powSpec a e1) (powSpec a e2)
  | e1, 0 => by
    unfold powSpec
    rw [Nat.add_zero, mul_one, canonicalize_of_canonical]
    cases e1 with
    | zero => exact canonical_one
    | succ e => exact canonical_mul _ _
  | e1, e2 + 1 => by
    rw [Nat.add_succ, powSpec, powSpec, powSpec_add a e1 e2, mul_assoc]

theorem pow_zero (a : Fp6) : pow a 0 = one := by
  unfold pow; rw [powLoop.eq_1]

private theorem powSpec_mul_self (a : Fp6) (k : Nat) :
    powSpec (mul a a) k = powSpec a (2 * k) := by
  induction k with
  | zero => exact Eq.refl one
  | succ k ih =>
    have h1 : powSpec (mul a a) (k + 1) = mul (powSpec (mul a a) k) (mul a a) := Eq.refl _
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, ih, h2, powSpec.eq_2, powSpec.eq_2, mul_assoc]

private theorem powSpec_sqr (base : Fp6) (k : Nat) :
    powSpec (sqr base) k = powSpec base (2 * k) := by
  rw [sqr_eq_mul]; exact powSpec_mul_self base k

private theorem powSpec_succ_left (base : Fp6) (k : Nat) :
    powSpec base (1 + k) = mul base (powSpec base k) := by
  rw [powSpec_add, powSpec.eq_2, powSpec.eq_1, one_mul, mul_canonicalize_left]

private theorem powLoop_step_zero (acc base : Fp6) (hacc : acc.Canonical) :
    powLoop acc base 0 = mul acc (powSpec base 0) := by
  rw [powLoop.eq_1]
  change acc = mul acc one
  rw [mul_one, canonicalize_of_canonical hacc]

private theorem powLoop_step_succ (acc base : Fp6) (e : Nat) :
    powLoop acc base (e + 1) =
      powLoop (if (e + 1) % 2 = 1 then mul acc base else acc) (sqr base) ((e + 1) / 2) := by
  rw [powLoop.eq_2]

private theorem powLoop_eq_canonical (e : Nat) : ∀ (acc base : Fp6), acc.Canonical →
    powLoop acc base e = mul acc (powSpec base e) := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro acc base hacc
    cases e with
    | zero => exact powLoop_step_zero acc base hacc
    | succ e =>
      rw [powLoop_step_succ]
      have hlt : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by decide)
      by_cases hodd : (e + 1) % 2 = 1
      · rw [ite_eq_left hodd, ih ((e + 1) / 2) hlt (mul acc base) (sqr base) (canonical_mul acc base),
          powSpec_sqr, mul_assoc]
        have heq : e + 1 = 1 + 2 * ((e + 1) / 2) := by omega
        exact congrArg (mul acc) ((powSpec_succ_left base _).symm.trans (congrArg (powSpec base) heq.symm))
      · rw [ite_eq_right hodd, ih ((e + 1) / 2) hlt acc (sqr base) hacc, powSpec_sqr]
        have heq : 2 * ((e + 1) / 2) = e + 1 := by omega
        exact congrArg (mul acc) (congrArg (powSpec base) heq)

theorem pow_one (a : Fp6) : pow a 1 = canonicalize a := by
  unfold pow
  rw [powLoop_eq_canonical 1 one a canonical_one]
  show mul one (mul one a) = canonicalize a
  rw [one_mul a, mul_canonicalize_right, one_mul]

theorem pow_add (a : Fp6) (e1 e2 : Nat) : pow a (e1 + e2) = mul (pow a e1) (pow a e2) := by
  unfold pow
  rw [powLoop_eq_canonical (e1 + e2) one a canonical_one,
    powLoop_eq_canonical e1 one a canonical_one,
    powLoop_eq_canonical e2 one a canonical_one,
    one_mul, one_mul, one_mul, powSpec_add, mul_canonicalize_left, mul_canonicalize_right,
    canonicalize_of_canonical (canonical_mul _ _)]

theorem pow_succ (a : Fp6) (e : Nat) : pow a (e + 1) = mul (pow a e) a := by
  rw [pow_add, pow_one, mul_canonicalize_right]

/-! ## Axiom Fences -/

/--
info: 'IxMP.Field.Fp6.zeta6_eq_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Fp6.zeta6_eq_pow
/--
info: 'IxMP.Field.Fp6.seven_non_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Fp6.seven_non_square
/--
info: 'IxMP.Field.Fp6.seven_non_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Fp6.seven_non_cube
/--
info: 'IxMP.Field.Fp6.mul_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Fp6.mul_comm
/--
info: 'IxMP.Field.Fp6.mul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Fp6.mul_assoc
/--
info: 'IxMP.Field.Fp6.sqr_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Fp6.sqr_eq_mul
/--
info: 'IxMP.Field.Fp6.frobenius_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Fp6.frobenius_add
/--
info: 'IxMP.Field.Fp6.frobenius_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Fp6.frobenius_mul
/--
info: 'IxMP.Field.Fp6.frobenius_pow6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Fp6.frobenius_pow6
/--
info: 'IxMP.Field.Fp6.norm_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Fp6.norm_ne_zero
/--
info: 'IxMP.Field.Fp6.mul_inv_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Fp6.mul_inv_cancel
/--
info: 'IxMP.Field.Fp6.inv_mul_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Fp6.inv_mul_cancel
/--
info: 'IxMP.Field.Fp6.inv_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Fp6.inv_zero
/--
info: 'IxMP.Field.Fp6.mul_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Fp6.mul_eq_zero_iff
/--
info: 'IxMP.Field.Fp6.pow_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Fp6.pow_add

end Fp6
end IxMP.Field
