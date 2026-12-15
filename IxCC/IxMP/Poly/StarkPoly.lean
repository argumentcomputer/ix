import IxMP.Field.Goldilocks
import IxMP.Field.Fp5

/-!
# Certified Goldilocks & `Fp5` STARK Polynomials, Batch Inversion & FRI (`IxMP.Poly.StarkPoly`)

Verified polynomial evaluation, polynomial algebra, `O(n)` Montgomery batch inversion, and radix-2
FRI folding over the Goldilocks field `𝔽_p` (`p = 2^64 - 2^32 + 1`) and its quintic extension
`Fp5 = 𝔽_p[X]/(X^5 - 3)`:

- **Polynomial evaluation & algebra**:
  * `evalHorner`: little-endian Horner evaluation `c_0 + x*(c_1 + ...)` over `Goldilocks`.
  * `evalMixedHorner`: DEEP-ALI out-of-domain evaluation of a `Goldilocks` polynomial at `α ∈ Fp5`.
  * `evalHornerFp5`: Horner evaluation over `Fp5`.
  * `polyAdd`, `polyScale`, `polyMul`: polynomial ring operations over `List Goldilocks`.
  * `evalPolySpec`, `evalPolyDirect`: mathematical `Nat`-mod-`p` polynomial specs.
- **`O(n)` Montgomery batch inversion** (1 inversion + at most `3n` multiplications, zero-safe):
  * `batchInv` over `Goldilocks` and `batchInvFp5` over `Fp5`.
- **Radix-2 FRI folding (`GF(p^5)`)**:
  * `inv2Goldilocks`: canonical `2⁻¹ mod p = 0x7fffffff80000001`.
  * `friFoldPair`, `friFoldLayer`: degree-halving `(f(x), f(-x), (2x)⁻¹, α) ↦ f_even + α·f_odd`.
-/

set_option autoImplicit false

namespace IxMP.Poly.StarkPoly

open IxMP.Field

/-! ## Polynomial Evaluation & Algebra -/

/-- Little-endian Horner evaluation `c_0 + x·(c_1 + x·(…))` over `Goldilocks`. -/
def evalHorner : List Goldilocks → Goldilocks → Goldilocks
  | [], _ => Goldilocks.zero
  | c :: rest, x => Goldilocks.add c (Goldilocks.mul x (evalHorner rest x))

/-- Out-of-domain (DEEP-ALI) Horner evaluation of a `Goldilocks` polynomial at `x ∈ Fp5`. -/
def evalMixedHorner : List Goldilocks → Fp5 → Fp5
  | [], _ => Fp5.zero
  | c :: rest, x => Fp5.add (Fp5.ofBase c) (Fp5.mul x (evalMixedHorner rest x))

/-- Little-endian Horner evaluation over `Fp5`. -/
def evalHornerFp5 : List Fp5 → Fp5 → Fp5
  | [], _ => Fp5.zero
  | c :: rest, x => Fp5.add c (Fp5.mul x (evalHornerFp5 rest x))

/-- Coefficient-wise polynomial addition over `Goldilocks`. -/
def polyAdd : List Goldilocks → List Goldilocks → List Goldilocks
  | [], bs => bs.map Goldilocks.canonicalize
  | as, [] => as.map Goldilocks.canonicalize
  | a :: as, b :: bs => Goldilocks.add a b :: polyAdd as bs

/-- Scalar multiplication of a `Goldilocks` polynomial. -/
def polyScale (s : Goldilocks) (a : List Goldilocks) : List Goldilocks :=
  a.map (Goldilocks.mul s)

/-- Schoolbook polynomial multiplication over `Goldilocks` (little-endian coefficients). -/
def polyMul : List Goldilocks → List Goldilocks → List Goldilocks
  | [], _ => []
  | c :: cs, b => polyAdd (polyScale c b) (Goldilocks.zero :: polyMul cs b)

/-! ## Mathematical `Nat`-mod-`p` Polynomial Specifications -/

/-- Mathematical Horner evaluation modulo `Goldilocks.modulus`. -/
def evalPolySpec : List Nat → Nat → Nat
  | [], _ => 0
  | c :: rest, x => (c + x * evalPolySpec rest x) % Goldilocks.modulus

/-- Direct power-series sum `∑_{i} c_i · x^i (mod p)` starting at exponent `k`. -/
def evalPolySumFrom (x : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | k, c :: rest => (c * x ^ k + evalPolySumFrom x (k + 1) rest) % Goldilocks.modulus

/-- Direct power-series evaluation `∑_{i} c_i · x^i (mod p)`. -/
def evalPolyDirect (cs : List Nat) (x : Nat) : Nat :=
  evalPolySumFrom x 0 cs

/-! ## `O(n)` Montgomery Batch Inversion (`Goldilocks` & `Fp5`) -/

/-- Decide whether a `Goldilocks` element is zero modulo `p`. -/
@[inline] def isZeroGL (x : Goldilocks) : Bool :=
  x.canonicalize.val == 0

/-- Decide whether an `Fp5` element is zero modulo `p`. -/
@[inline] def isZeroFp5 (x : Fp5) : Bool :=
  isZeroGL x.c0 && isZeroGL x.c1 && isZeroGL x.c2 && isZeroGL x.c3 && isZeroGL x.c4

/-- One-pass-down, one-pass-up `O(n)` Montgomery batch inversion helper over `Goldilocks`.
Performs exactly ONE `Goldilocks.inv` call at the base case `[]`, skipping zeros without
poisoning the running prefix product `acc`. -/
def batchInvAux (acc : Goldilocks) : List Goldilocks → List Goldilocks × Goldilocks
  | [] => ([], Goldilocks.inv acc)
  | x :: rest =>
    if isZeroGL x then
      let (invs, invAcc) := batchInvAux acc rest
      (Goldilocks.zero :: invs, invAcc)
    else
      let acc' := Goldilocks.mul acc x
      let (invs, invAcc') := batchInvAux acc' rest
      let invX := Goldilocks.mul invAcc' acc
      let invAcc := Goldilocks.mul invAcc' x
      (invX :: invs, invAcc)

/-- `O(n)` Montgomery batch inversion over `Goldilocks` (1 inversion + at most `3n` muls).
Maps `0 ↦ 0` and every nonzero `x ↦ x⁻¹`. -/
def batchInv (xs : List Goldilocks) : List Goldilocks :=
  (batchInvAux Goldilocks.one xs).1

/-- One-pass-down, one-pass-up `O(n)` Montgomery batch inversion helper over `Fp5`.
Performs exactly ONE `Fp5.inv` call at the base case `[]`, skipping zeros without poisoning the
running prefix product `acc`. -/
def batchInvFp5Aux (acc : Fp5) : List Fp5 → List Fp5 × Fp5
  | [] => ([], Fp5.inv acc)
  | x :: rest =>
    if isZeroFp5 x then
      let (invs, invAcc) := batchInvFp5Aux acc rest
      (Fp5.zero :: invs, invAcc)
    else
      let acc' := Fp5.mul acc x
      let (invs, invAcc') := batchInvFp5Aux acc' rest
      let invX := Fp5.mul invAcc' acc
      let invAcc := Fp5.mul invAcc' x
      (invX :: invs, invAcc)

/-- `O(n)` Montgomery batch inversion over `Fp5` (1 inversion + at most `3n` muls).
Maps `0 ↦ 0` and every nonzero `x ↦ x⁻¹`. -/
def batchInvFp5 (xs : List Fp5) : List Fp5 :=
  (batchInvFp5Aux Fp5.one xs).1

/-! ## Radix-2 FRI Folding (`GF(p^5)`) -/

/-- Canonical multiplicative inverse of `2` in Goldilocks: `(p + 1) / 2 = 0x7fffffff80000001`. -/
@[inline] def inv2Goldilocks : Goldilocks := ⟨0x7fffffff80000001⟩

/-- Radix-2 FRI fold of a coset pair `(f(x), f(-x))` with precomputed `(2x)⁻¹` and challenge `α`:
computes `even = (f(x) + f(-x)) / 2`, `odd = (f(x) - f(-x)) / (2x)`, returning `even + α · odd`. -/
@[inline] def friFoldPair (fx fnegx inv2x alpha : Fp5) : Fp5 :=
  let even := Fp5.mulBase inv2Goldilocks (Fp5.add fx fnegx)
  let odd := Fp5.mul (Fp5.sub fx fnegx) inv2x
  Fp5.add even (Fp5.mul alpha odd)

/-- Apply `friFoldPair` across a layer of `(f(x), f(-x), (2x)⁻¹)` triples at challenge `α`. -/
def friFoldLayer (pairs : List (Fp5 × Fp5 × Fp5)) (alpha : Fp5) : List Fp5 :=
  pairs.map fun (fx, fnegx, inv2x) => friFoldPair fx fnegx inv2x alpha

end IxMP.Poly.StarkPoly
