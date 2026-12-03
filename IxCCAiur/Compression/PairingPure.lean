import Ix.Compile.CircuitContract
import IxCCAiur.Compression.KzgWire
import IxCCAiur.Compression.KzgPackedPure

/-! # Single-Source Pure Annotated Lean 4 Optimal Ate `PairingCheck` Verifier (BN254 & BLS12-381)

Pure total Lean 4 specification (ONLY `import Ix.Compile.CircuitContract` and
`import IxCCAiur.Compression.KzgWire`; ZERO `MultiStark`, `Aiur`, `IxCC`, or Mathlib
imports, zero forbidden constructs) eliminating `tools/gnark`'s unverified Go
`PairingCheck` gadget (`sw_bn254.PairingCheck` & `sw_bls12381.PairingCheck`) via a
single-source optimal Ate pairing verifier parameterized by `PairingParams`:

1. **Tower Extension Fields ($\mathbb{F}_{q^2}, \mathbb{F}_{q^6}, \mathbb{F}_{q^{12}}$)**:
   - Reuses `KzgWire`'s non-native `Fq` arithmetic (`fqAddMod`, `fqSubMod`,
     and Tier-2 `checked def` guesses `fqMulMod`, `fqInvMod`) plus `Limb4` (`4×80b` for
     BN254) and `Limb5` (`5×80b` for BLS12-381) canonical limb codecs.
   - Branchless `fqNeg` (`fqSubMod q 0 a`) and tail-position short-circuiting predicates
     eliminate join-point chains and `Obj` heap boxing (`memory = 0` across every tower
     & pairing chip).
   - `Fp2` ($\mathbb{F}_q[u]/(u^2 + 1)$ on both BN254 and BLS12-381): `add`, `sub`,
     `neg`, `mul` (Karatsuba), `sqr`, `conj`, `mulByFq`, `mulByNonResidue` ($\xi = 9+u$
     on BN254, $\xi = 1+u$ on BLS12-381), `inv`, `eq`, `isZero`, `isOne`.
   - `Fp6` ($\mathbb{F}_{q^2}[v]/(v^3 - \xi)$): `add`, `sub`, `neg`, `mul`, `sqr`,
     `mulByNonResidue` ($v \cdot a$), `mulByFp2`, sparse `mulBy01` / `mulBy1`, `inv`,
     and Frobenius endomorphisms $\pi_q, \pi_{q^2}, \pi_{q^3}$.
   - `Fp12` ($\mathbb{F}_{q^6}[w]/(w^2 - v)$): `add`, `sub`, `neg`, `mul`, complex `sqr`,
     `conj` (exact $q^6$-Frobenius / unitary inverse), general `inv` via `Fp6`, sparse
     line multiplications `mulBy034` (D-type twist BN254) and `mulBy014` (M-type twist
     BLS12-381), binary `pow`, and exact Frobenius maps $\pi_q, \pi_{q^2}, \pi_{q^3}$.
2. **2-Pairing Optimal Ate Miller Loop (`millerLoop2`, `millerLoop2Binary`, `millerLoop2Prepared`)**:
   - Inversion-free homogeneous projective `G2` line steps (`g2DoubleStep`, `g2AddStep`),
     matching `ark-bn254 0.5.0` and `ark-bls12-381 0.5.0` bit-for-bit on every `Fp12`
     coordinate.
   - **BN254**: Optimal Ate loop over `6x + 2 = 29793968203157093288` (D-type twist
     $E': y^2 = x^3 + 3/(9+u)$) plus the two Frobenius adjustment lines
     $\ell_{[6x+2]Q, \pi(Q)}(P)$ and $\ell_{[6x+2]Q + \pi(Q), -\pi^2(Q)}(P)$.
   - **BLS12-381**: Optimal Ate loop over $|x| = \text{0xd201000000010000}$ (M-type twist
     $E': y^2 = x^3 + 4(1+u)$) with negative-seed conjugation (`fp12Conj`) and exact
     prime-order `G1` subgroup membership check $[x^2]P = -\psi(P)$ (Bowe 2019/814,
     rejecting every cofactor torsion point on $E(\mathbb{F}_q)$!).
   - Clean infinity handling (`inf = 1 → (0,0)`, `inf = 0 → (x,y) ≠ (0,0) ∧ onCurve`,
     skipping line evaluation when $P_i = \mathcal{O}$ or $Q_i = \mathcal{O}$).
3. **Sound Residue-Witnessed Final Exponentiation Check (`verifyFinalExpWitness`)**:
   - Proves $f^{(q^{12}-1)/r} = 1$ with **zero inversions** using a single prover witness
     $c \in \mathbb{F}_{q^{12}}^*$ via the unitary identity $f^{q^6 - 1} = c^\lambda$:
     - **BN254** ($\lambda = 6x + 2 + q - q^2 + q^3$, $r \mid \lambda$,
       $\gcd(\lambda, (q^6+1)/r) = 1$, $\gcd(r, q^6-1) = 1$): checks $f \neq 0$, $c \neq 0$,
       and $\bar{f} \cdot c^{q^2} = f \cdot c^{6x+2} \cdot c^q \cdot c^{q^3}$.
     - **BLS12-381** ($\lambda = q - x = q + |x|$, $r \mid \lambda$,
       $\gcd(\lambda, (q^6+1)/r) = 1$, $\gcd(r, q^6-1) = 1$): checks $f \neq 0$, $c \neq 0$,
       and $\bar{f} = f \cdot c^q \cdot c^{|x|}$ (and $\bar{f} \cdot c^x = f \cdot c^q$
       for positive-seed BLS12 curves).
   - **Soundness**: Raising $f^{q^6-1} = c^\lambda$ to $E = (q^{12}-1)/r$ yields
     $(f^E)^{q^6-1} = (c^{q^{12}-1})^{\lambda/r} = 1$; since $(f^E)^r = 1$ and
     $\gcd(q^6 - 1, r) = 1$, this forces $f^E = 1$.
   - **Completeness**: For any $f \in \mathbb{F}_{q^{12}}^*$ with $f^E = 1$,
     $f_1 = \bar{f} \cdot f^{-1}$ has order dividing $M = (q^6+1)/r$; since
     $\gcd(\lambda, M) = 1$ on BOTH BN254 and BLS12-381, $c = f_1^{\lambda^{-1} \bmod M}$
     always exists and satisfies $\bar{f} = f \cdot c^\lambda$.
   - Also provides the fixed $d = 3$ residue-table verifier `verifyFinalExpTableBN254`
     (since $\gcd(\lambda_{\mathrm{BN}}/r, (q^{12}-1)/r) = 3$, with compile-time table
     $w_k = \zeta_{27}^k \in \mathbb{F}_{q^6}^*$ satisfying $w_k^{(q^{12}-1)/r} = 1$;
     whereas on BLS12-381 $\gcd((q-x)/r, (q^{12}-1)/r) = 1 - x = 3 \cdot 5044125407647214251$
     divides $q^6 - 1$, making the unitary / $\mathbb{F}_{q^6}^*$-scaling form both
     complete and sound for all valid pairings).
4. **Live-Exportable Entrypoints (`plonk_export`, `private_outputs: 0`)**:
   - `entryFp12MulBN254`, `entryFp12MulBLS12381` (fast-compile $\mathbb{F}_{q^{12}}$ mul,
     inv, and Frobenius smoke entrypoints with **0 ROM / 0 memory**),
   - `entryPairingCheckBN254`, `entryPairingCheckBLS12381Toy` (toy `< 2^56` single-limb
     2-pairing verifiers on small pairing-friendly BN (`q = 103, r = 97, x = 1`) and
     BLS12 (`q = 727, r = 241, x = 4, h₁ = 3`) curves),
   - `entryPairingCheckBLS12381`, `entryTerminalPairingBLS12381`, and
     `verifyTerminalBLS12381Bound` / `verifyTerminalBLS12381Filecoin` (production **real
     381-bit** BLS12-381 `7 × 55`-bit `< 2^56` limb-arithmetic optimal Ate 2-pairing +
     Bowe `[x^2]P = -ψ(P)` prime-order `G1` subgroup check + residue-witnessed final exp
     over `bls12381PairingParams` with Filecoin `challenge_19` `G2` anchors, directly bound
     to `KzgPackedPure` narrow-stage accumulators and the normalized root claim digest).
-/

set_option autoImplicit false

open scoped Ix.Circuit
open KzgWire

namespace PairingPure

/-! ## Section 1: Monomorphic Unboxed Tower & Pairing ADTs (`ShapeInfer`-Unboxed, 0 ROM) -/

/-- Element of $\mathbb{F}_{q^2} = \mathbb{F}_q[u]/(u^2 + 1)$ (`c0 + c1 * u`). -/
structure Fp2 where
  c0 : Nat
  c1 : Nat
  deriving BEq, DecidableEq, Repr

/-- Element of $\mathbb{F}_{q^6} = \mathbb{F}_{q^2}[v]/(v^3 - \xi)$ (`c0 + c1 * v + c2 * v^2`). -/
structure Fp6 where
  c0 : Fp2
  c1 : Fp2
  c2 : Fp2
  deriving BEq, DecidableEq, Repr

/-- Element of $\mathbb{F}_{q^{12}} = \mathbb{F}_{q^6}[w]/(w^2 - v)$ (`c0 + c1 * w`). -/
structure Fp12 where
  c0 : Fp6
  c1 : Fp6
  deriving BEq, DecidableEq, Repr

/-- Jacobian projective `G1` point `(x : y : z)` representing `(x/z², y/z³)` (`z = 0` is `O`)
for inversion-free BLS12 prime-order subgroup checks (`[x²]P = -ψ(P)`). -/
structure G1Jac where
  x : Nat
  y : Nat
  z : Nat
  deriving BEq, DecidableEq, Repr

/-- Canonical affine `G2` point over $\mathbb{F}_{q^2}$ on the sextic twist $E'$. -/
structure G2Point where
  x : Fp2
  y : Fp2
  isInf : Nat
  deriving BEq, DecidableEq, Repr

/-- Homogeneous projective `G2` accumulator `(x : y : z)` for inversion-free Miller loops. -/
structure G2Proj where
  x : Fp2
  y : Fp2
  z : Fp2
  deriving BEq, DecidableEq, Repr

/-- Sparse line evaluation coefficients `(c0, c1, c2)` matching `ark-ec` `EllCoeff`. -/
structure EllCoeff where
  c0 : Fp2
  c1 : Fp2
  c2 : Fp2
  deriving BEq, DecidableEq, Repr

/-- Monomorphic output of `g2DoubleStep` / `g2AddStep` (zero `Prod` boxing). -/
structure EllStep where
  next : G2Proj
  coeff : EllCoeff
  deriving BEq, DecidableEq, Repr

/-- Monomorphic single-pair Miller step output (zero `Prod` boxing). -/
structure SingleMillerOut where
  f : Fp12
  t : G2Proj
  deriving BEq, DecidableEq, Repr

/-- Monomorphic joint 2-pairing Miller loop state. -/
structure MillerState where
  f : Fp12
  t0 : G2Proj
  t1 : G2Proj
  deriving BEq, DecidableEq, Repr

/-- Monomorphic result of decoding one canonical `Fq` coordinate from limbs. -/
structure DecodeFqResult where
  ok : Nat
  val : Nat
  deriving BEq, DecidableEq, Repr

/-- Monomorphic result of decoding a canonical affine `G1` point from limb words. -/
structure DecodeG1Result where
  ok : Nat
  point : G1Point
  deriving BEq, DecidableEq, Repr

/-- Monomorphic list of optimal Ate loop digits (`0`: skip, `1`: `+Q`, `2`: `-Q`). -/
inductive BitList where
  | nil
  | cons (digit : Nat) (tail : BitList)
  deriving BEq, DecidableEq, Repr

/-- Monomorphic list of precomputed `G2` line evaluations. -/
inductive EllCoeffList where
  | nil
  | cons (head : EllCoeff) (tail : EllCoeffList)
  deriving BEq, DecidableEq, Repr

/-- Monomorphic cursor output for consuming one precomputed line coefficient. -/
structure LinePop where
  has : Nat
  coeff : EllCoeff
  rest : EllCoeffList
  deriving BEq, DecidableEq, Repr

/-- Monomorphic state for prepared-line Miller loop walk. -/
structure PrepMillerState where
  f : Fp12
  l0 : EllCoeffList
  l1 : EllCoeffList
  deriving BEq, DecidableEq, Repr

/-- Single-source 100% flat (non-recursive, zero-ROM) pairing curve & $\mathbb{F}_{q^{12}}$
tower descriptor covering production 254-bit BN254, production 381-bit BLS12-381, and
genuine `< 2^56` pairing-friendly BN (`q = 103, r = 97`) and BLS12 (`q = 727, r = 241`)
circuit curves. -/
structure PairingParams where
  curve : CurveParams
  isBn : Nat
  isNegSeed : Nat
  xi0 : Nat
  twoInv : Nat
  bTwist : Fp2
  g2Gen : G2Point
  twistMulByQX : Fp2
  twistMulByQY : Fp2
  g1EndoBeta : Nat
  loopExp : Nat
  loopBits : Nat
  loopTopPow2 : Nat
  frob6C1_1 : Fp2
  frob6C2_1 : Fp2
  frob6C1_2 : Fp2
  frob6C2_2 : Fp2
  frob6C1_3 : Fp2
  frob6C2_3 : Fp2
  frob12C1_1 : Fp2
  frob12C1_2 : Fp2
  frob12C1_3 : Fp2
  topLimbBound : Nat
  deriving BEq, DecidableEq, Repr

/-! ## Section 2: Branchless `Fq` Negation & Zero-Join-Point Monus Predicates -/

/-- Branchless non-native `Fq` negation `(-a) mod q = (q - a) % q` for canonical `a < q`
(identical to `KzgWire.fqNegMod`, zero `if` join points in callers!). -/
@[circuit_noinline]
def fqNeg (q a : Nat) : Nat :=
  fqSubMod q 0 a

/-- Branchless `Nat` symmetric monus distance `|a - b|`: equals `0` iff `a = b`. -/
@[circuit_inline]
def natAbsDiff (a b : Nat) : Nat :=
  (a - b) + (b - a)

/-- Branchless `Nat` strict upper-bound excess `(a + 1) - bound`: equals `0` iff `a < bound`. -/
@[circuit_inline]
def natLtErr (a bound : Nat) : Nat :=
  (a + 1) - bound

/-! ## Section 3: Tower Extension Field $\mathbb{F}_{q^2}$ (`u² + 1 = 0`) -/

@[circuit_inline]
def fp2Zero : Fp2 := { c0 := 0, c1 := 0 }

@[circuit_inline]
def fp2One : Fp2 := { c0 := 1, c1 := 0 }

@[circuit_inline]
def fp2Sum (a : Fp2) : Nat :=
  a.c0 + a.c1

@[circuit_noinline]
def fp2Diff (a b : Fp2) : Nat :=
  natAbsDiff a.c0 b.c0 + natAbsDiff a.c1 b.c1

@[circuit_noinline]
def fp2CanonErr (q : Nat) (a : Fp2) : Nat :=
  natLtErr a.c0 q + natLtErr a.c1 q

@[circuit_inline]
def fp2IsZero (a : Fp2) : Bool :=
  fp2Sum a == 0

@[circuit_inline]
def fp2IsOne (a : Fp2) : Bool :=
  natAbsDiff a.c0 1 + a.c1 == 0

@[circuit_inline]
def fp2Eq (a b : Fp2) : Bool :=
  fp2Diff a b == 0

@[circuit_inline]
def fp2Canonical (q : Nat) (a : Fp2) : Bool :=
  fp2CanonErr q a == 0

@[circuit_noinline]
def fp2Add (q : Nat) (a b : Fp2) : Fp2 :=
  { c0 := fqAddMod q a.c0 b.c0, c1 := fqAddMod q a.c1 b.c1 }

@[circuit_noinline]
def fp2Sub (q : Nat) (a b : Fp2) : Fp2 :=
  { c0 := fqSubMod q a.c0 b.c0, c1 := fqSubMod q a.c1 b.c1 }

@[circuit_noinline]
def fp2Neg (q : Nat) (a : Fp2) : Fp2 :=
  { c0 := fqNeg q a.c0, c1 := fqNeg q a.c1 }

@[circuit_noinline]
def fp2Conj (q : Nat) (a : Fp2) : Fp2 :=
  { c0 := a.c0, c1 := fqNeg q a.c1 }

@[circuit_inline]
def fp2Double (q : Nat) (a : Fp2) : Fp2 :=
  fp2Add q a a

@[circuit_inline]
def fp2Triple (q : Nat) (a : Fp2) : Fp2 :=
  fp2Add q (fp2Add q a a) a

@[circuit_noinline]
def fp2MulByFq (q : Nat) (a : Fp2) (s : Nat) : Fp2 :=
  { c0 := fqMulMod q a.c0 s, c1 := fqMulMod q a.c1 s }

/-- Karatsuba multiplication in $\mathbb{F}_{q^2} = \mathbb{F}_q[u]/(u^2 + 1)$ (3 `fqMulMod`s). -/
@[circuit_noinline]
def fp2Mul (q : Nat) (a b : Fp2) : Fp2 :=
  let v0 := fqMulMod q a.c0 b.c0
  let v1 := fqMulMod q a.c1 b.c1
  let s0 := fqAddMod q a.c0 a.c1
  let s1 := fqAddMod q b.c0 b.c1
  let p01 := fqMulMod q s0 s1
  let c0 := fqSubMod q v0 v1
  let c1 := fqSubMod q (fqSubMod q p01 v0) v1
  { c0, c1 }

/-- Complex squaring in $\mathbb{F}_{q^2} = \mathbb{F}_q[u]/(u^2 + 1)$ (2 `fqMulMod`s). -/
@[circuit_noinline]
def fp2Sqr (q : Nat) (a : Fp2) : Fp2 :=
  let ab := fqMulMod q a.c0 a.c1
  let sum := fqAddMod q a.c0 a.c1
  let diff := fqSubMod q a.c0 a.c1
  let c0 := fqMulMod q sum diff
  let c1 := fqAddMod q ab ab
  { c0, c1 }

/-- Multiply by cubic/quadratic non-residue $\xi = \xi_0 + u \in \mathbb{F}_{q^2}$:
`(a0 + a1*u) * (xi0 + u) = (a0*xi0 - a1) + (a0 + a1*xi0)*u`. -/
@[circuit_noinline]
def fp2MulByNonResidue (q xi0 : Nat) (a : Fp2) : Fp2 :=
  let t0 := fqMulMod q a.c0 xi0
  let t1 := fqMulMod q a.c1 xi0
  { c0 := fqSubMod q t0 a.c1, c1 := fqAddMod q a.c0 t1 }

/-- Multiplicative inverse in $\mathbb{F}_{q^2}$ (`0⁻¹ = 0`) using `KzgWire.fqInvMod` guess. -/
@[circuit_noinline]
def fp2Inv (q : Nat) (a : Fp2) : Fp2 :=
  let n0 := fqMulMod q a.c0 a.c0
  let n1 := fqMulMod q a.c1 a.c1
  let norm := fqAddMod q n0 n1
  let invNorm := fqInvMod q norm
  { c0 := fqMulMod q a.c0 invNorm, c1 := fqNeg q (fqMulMod q a.c1 invNorm) }

/-! ## Section 4: Tower Extension Field $\mathbb{F}_{q^6}$ (`v³ = ξ`) -/

@[circuit_inline]
def fp6Zero : Fp6 := { c0 := fp2Zero, c1 := fp2Zero, c2 := fp2Zero }

@[circuit_inline]
def fp6One : Fp6 := { c0 := fp2One, c1 := fp2Zero, c2 := fp2Zero }

@[circuit_noinline]
def fp6Sum (a : Fp6) : Nat :=
  fp2Sum a.c0 + fp2Sum a.c1 + fp2Sum a.c2

@[circuit_noinline]
def fp6Diff (a b : Fp6) : Nat :=
  fp2Diff a.c0 b.c0 + fp2Diff a.c1 b.c1 + fp2Diff a.c2 b.c2

@[circuit_noinline]
def fp6CanonErr (q : Nat) (a : Fp6) : Nat :=
  fp2CanonErr q a.c0 + fp2CanonErr q a.c1 + fp2CanonErr q a.c2

@[circuit_inline]
def fp6IsZero (a : Fp6) : Bool :=
  fp6Sum a == 0

@[circuit_inline]
def fp6IsOne (a : Fp6) : Bool :=
  natAbsDiff a.c0.c0 1 + a.c0.c1 + fp2Sum a.c1 + fp2Sum a.c2 == 0

@[circuit_inline]
def fp6Eq (a b : Fp6) : Bool :=
  fp6Diff a b == 0

@[circuit_inline]
def fp6Canonical (q : Nat) (a : Fp6) : Bool :=
  fp6CanonErr q a == 0

@[circuit_noinline]
def fp6Add (q : Nat) (a b : Fp6) : Fp6 :=
  { c0 := fp2Add q a.c0 b.c0, c1 := fp2Add q a.c1 b.c1, c2 := fp2Add q a.c2 b.c2 }

@[circuit_noinline]
def fp6Sub (q : Nat) (a b : Fp6) : Fp6 :=
  { c0 := fp2Sub q a.c0 b.c0, c1 := fp2Sub q a.c1 b.c1, c2 := fp2Sub q a.c2 b.c2 }

@[circuit_noinline]
def fp6Neg (q : Nat) (a : Fp6) : Fp6 :=
  { c0 := fp2Neg q a.c0, c1 := fp2Neg q a.c1, c2 := fp2Neg q a.c2 }

/-- Multiply an $\mathbb{F}_{q^6}$ element by the non-residue $v$:
`(c0 + c1*v + c2*v^2) * v = (xi*c2) + c0*v + c1*v^2`. -/
@[circuit_noinline]
def fp6MulByNonResidue (q xi0 : Nat) (a : Fp6) : Fp6 :=
  { c0 := fp2MulByNonResidue q xi0 a.c2, c1 := a.c0, c2 := a.c1 }

/-- Scalar multiplication of $\mathbb{F}_{q^6}$ by an $\mathbb{F}_{q^2}$ element. -/
@[circuit_noinline]
def fp6MulByFp2 (q : Nat) (a : Fp6) (s : Fp2) : Fp6 :=
  { c0 := fp2Mul q a.c0 s, c1 := fp2Mul q a.c1 s, c2 := fp2Mul q a.c2 s }

/-- Karatsuba multiplication in $\mathbb{F}_{q^6} = \mathbb{F}_{q^2}[v]/(v^3 - \xi)$ (6 `fp2Mul`s). -/
@[circuit_noinline]
def fp6Mul (q xi0 : Nat) (a b : Fp6) : Fp6 :=
  let v0 := fp2Mul q a.c0 b.c0
  let v1 := fp2Mul q a.c1 b.c1
  let v2 := fp2Mul q a.c2 b.c2
  let t12 := fp2Sub q (fp2Sub q (fp2Mul q (fp2Add q a.c1 a.c2) (fp2Add q b.c1 b.c2)) v1) v2
  let c0 := fp2Add q v0 (fp2MulByNonResidue q xi0 t12)
  let t01 := fp2Sub q (fp2Sub q (fp2Mul q (fp2Add q a.c0 a.c1) (fp2Add q b.c0 b.c1)) v0) v1
  let c1 := fp2Add q t01 (fp2MulByNonResidue q xi0 v2)
  let t02 := fp2Sub q (fp2Sub q (fp2Mul q (fp2Add q a.c0 a.c2) (fp2Add q b.c0 b.c2)) v0) v2
  let c2 := fp2Add q t02 v1
  { c0, c1, c2 }

/-- Squaring in $\mathbb{F}_{q^6}$ (CH-SQR2: 3 `fp2Sqr` + 2 `fp2Mul`). -/
@[circuit_noinline]
def fp6Sqr (q xi0 : Nat) (a : Fp6) : Fp6 :=
  let s0 := fp2Sqr q a.c0
  let ab := fp2Mul q a.c0 a.c1
  let s1 := fp2Add q ab ab
  let s2 := fp2Sqr q (fp2Add q (fp2Sub q a.c0 a.c1) a.c2)
  let bc := fp2Mul q a.c1 a.c2
  let s3 := fp2Add q bc bc
  let s4 := fp2Sqr q a.c2
  let c0 := fp2Add q s0 (fp2MulByNonResidue q xi0 s3)
  let c1 := fp2Add q s1 (fp2MulByNonResidue q xi0 s4)
  let c2 := fp2Sub q (fp2Sub q (fp2Add q (fp2Add q s1 s2) s3) s0) s4
  { c0, c1, c2 }

/-- Sparse multiplication in $\mathbb{F}_{q^6}$ by `(b0 + b1*v + 0*v^2)` (`ark-ff` `mul_by_01`). -/
@[circuit_noinline]
def fp6MulBy01 (q xi0 : Nat) (a : Fp6) (b0 b1 : Fp2) : Fp6 :=
  let aa := fp2Mul q a.c0 b0
  let bb := fp2Mul q a.c1 b1
  let t1 := fp2Add q (fp2MulByNonResidue q xi0 (fp2Sub q (fp2Mul q b1 (fp2Add q a.c1 a.c2)) bb)) aa
  let t3 := fp2Add q (fp2Sub q (fp2Mul q b0 (fp2Add q a.c0 a.c2)) aa) bb
  let t2 := fp2Sub q (fp2Sub q (fp2Mul q (fp2Add q b0 b1) (fp2Add q a.c0 a.c1)) aa) bb
  { c0 := t1, c1 := t2, c2 := t3 }

/-- Sparse multiplication in $\mathbb{F}_{q^6}$ by `(0 + b1*v + 0*v^2)` (`ark-ff` `mul_by_1`). -/
@[circuit_noinline]
def fp6MulBy1 (q xi0 : Nat) (a : Fp6) (b1 : Fp2) : Fp6 :=
  { c0 := fp2MulByNonResidue q xi0 (fp2Mul q a.c2 b1)
    c1 := fp2Mul q a.c0 b1
    c2 := fp2Mul q a.c1 b1 }

/-- Multiplicative inverse in $\mathbb{F}_{q^6}$ (`0⁻¹ = 0`). -/
@[circuit_noinline]
def fp6Inv (q xi0 : Nat) (a : Fp6) : Fp6 :=
  let c0 := fp2Sub q (fp2Sqr q a.c0) (fp2MulByNonResidue q xi0 (fp2Mul q a.c1 a.c2))
  let c1 := fp2Sub q (fp2MulByNonResidue q xi0 (fp2Sqr q a.c2)) (fp2Mul q a.c0 a.c1)
  let c2 := fp2Sub q (fp2Sqr q a.c1) (fp2Mul q a.c0 a.c2)
  let t := fp2Add q (fp2Mul q a.c0 c0)
    (fp2MulByNonResidue q xi0 (fp2Add q (fp2Mul q a.c2 c1) (fp2Mul q a.c1 c2)))
  let invT := fp2Inv q t
  { c0 := fp2Mul q c0 invT, c1 := fp2Mul q c1 invT, c2 := fp2Mul q c2 invT }

/-- Odd-power Frobenius map (`π_q` or `π_{q^3}`) in $\mathbb{F}_{q^6}$ (branchless!). -/
@[circuit_noinline]
def fp6FrobOdd (q : Nat) (k1 k2 : Fp2) (a : Fp6) : Fp6 :=
  { c0 := fp2Conj q a.c0
    c1 := fp2Mul q (fp2Conj q a.c1) k1
    c2 := fp2Mul q (fp2Conj q a.c2) k2 }

/-- Even-power Frobenius map (`π_{q^2}`) in $\mathbb{F}_{q^6}$ (branchless!). -/
@[circuit_noinline]
def fp6FrobEven (q : Nat) (k1 k2 : Fp2) (a : Fp6) : Fp6 :=
  { c0 := a.c0
    c1 := fp2Mul q a.c1 k1
    c2 := fp2Mul q a.c2 k2 }

@[circuit_inline]
def fp6Frob1 (p : PairingParams) (a : Fp6) : Fp6 :=
  fp6FrobOdd p.curve.fqMod p.frob6C1_1 p.frob6C2_1 a

@[circuit_inline]
def fp6Frob2 (p : PairingParams) (a : Fp6) : Fp6 :=
  fp6FrobEven p.curve.fqMod p.frob6C1_2 p.frob6C2_2 a

@[circuit_inline]
def fp6Frob3 (p : PairingParams) (a : Fp6) : Fp6 :=
  fp6FrobOdd p.curve.fqMod p.frob6C1_3 p.frob6C2_3 a

/-! ## Section 5: Tower Extension Field $\mathbb{F}_{q^{12}}$ (`w² = v`) -/

@[circuit_inline]
def fp12Zero : Fp12 := { c0 := fp6Zero, c1 := fp6Zero }

@[circuit_inline]
def fp12One : Fp12 := { c0 := fp6One, c1 := fp6Zero }

@[circuit_noinline]
def fp12Sum (a : Fp12) : Nat :=
  fp6Sum a.c0 + fp6Sum a.c1

@[circuit_noinline]
def fp12Diff (a b : Fp12) : Nat :=
  fp6Diff a.c0 b.c0 + fp6Diff a.c1 b.c1

@[circuit_noinline]
def fp12CanonErr (q : Nat) (a : Fp12) : Nat :=
  fp6CanonErr q a.c0 + fp6CanonErr q a.c1

@[circuit_inline]
def fp12IsZero (a : Fp12) : Bool :=
  fp12Sum a == 0

@[circuit_inline]
def fp12IsOne (a : Fp12) : Bool :=
  natAbsDiff a.c0.c0.c0 1 + a.c0.c0.c1 + fp2Sum a.c0.c1 + fp2Sum a.c0.c2 + fp6Sum a.c1 == 0

@[circuit_inline]
def fp12Eq (a b : Fp12) : Bool :=
  fp12Diff a b == 0

@[circuit_inline]
def fp12Canonical (q : Nat) (a : Fp12) : Bool :=
  fp12CanonErr q a == 0

/-- Embed an $\mathbb{F}_{q^6}$ element into $\mathbb{F}_{q^{12}}$ (`c0 = s, c1 = 0`). -/
@[circuit_inline]
def fp12OfFp6 (s : Fp6) : Fp12 :=
  { c0 := s, c1 := fp6Zero }

@[circuit_noinline]
def fp12Add (q : Nat) (a b : Fp12) : Fp12 :=
  { c0 := fp6Add q a.c0 b.c0, c1 := fp6Add q a.c1 b.c1 }

@[circuit_noinline]
def fp12Sub (q : Nat) (a b : Fp12) : Fp12 :=
  { c0 := fp6Sub q a.c0 b.c0, c1 := fp6Sub q a.c1 b.c1 }

@[circuit_noinline]
def fp12Neg (q : Nat) (a : Fp12) : Fp12 :=
  { c0 := fp6Neg q a.c0, c1 := fp6Neg q a.c1 }

/-- Conjugation $\overline{c_0 + c_1 w} = c_0 - c_1 w = a^{q^6}$ (exact unitary inverse). -/
@[circuit_noinline]
def fp12Conj (q : Nat) (a : Fp12) : Fp12 :=
  { c0 := a.c0, c1 := fp6Neg q a.c1 }

/-- Karatsuba multiplication in $\mathbb{F}_{q^{12}} = \mathbb{F}_{q^6}[w]/(w^2 - v)$ (3 `fp6Mul`s). -/
@[circuit_noinline]
def fp12Mul (q xi0 : Nat) (a b : Fp12) : Fp12 :=
  let v0 := fp6Mul q xi0 a.c0 b.c0
  let v1 := fp6Mul q xi0 a.c1 b.c1
  let c0 := fp6Add q v0 (fp6MulByNonResidue q xi0 v1)
  let c1 := fp6Sub q (fp6Sub q (fp6Mul q xi0 (fp6Add q a.c0 a.c1) (fp6Add q b.c0 b.c1)) v0) v1
  { c0, c1 }

/-- Complex squaring in $\mathbb{F}_{q^{12}}$ (2 `fp6Mul`s instead of 3). -/
@[circuit_noinline]
def fp12Sqr (q xi0 : Nat) (a : Fp12) : Fp12 :=
  let ab := fp6Mul q xi0 a.c0 a.c1
  let s0 := fp6Add q a.c0 a.c1
  let s1 := fp6Add q a.c0 (fp6MulByNonResidue q xi0 a.c1)
  let prod := fp6Mul q xi0 s0 s1
  let c0 := fp6Sub q (fp6Sub q prod ab) (fp6MulByNonResidue q xi0 ab)
  let c1 := fp6Add q ab ab
  { c0, c1 }

/-- General multiplicative inverse in $\mathbb{F}_{q^{12}}$ (`0⁻¹ = 0`) via $\mathbb{F}_{q^6}$ norm. -/
@[circuit_noinline]
def fp12Inv (q xi0 : Nat) (a : Fp12) : Fp12 :=
  let norm := fp6Sub q (fp6Sqr q xi0 a.c0) (fp6MulByNonResidue q xi0 (fp6Sqr q xi0 a.c1))
  let invNorm := fp6Inv q xi0 norm
  { c0 := fp6Mul q xi0 a.c0 invNorm, c1 := fp6Neg q (fp6Mul q xi0 a.c1 invNorm) }

/-- Sparse D-type twist line multiplication in $\mathbb{F}_{q^{12}}$ (`ark-ff` `mul_by_034`). -/
@[circuit_noinline]
def fp12MulBy034 (q xi0 : Nat) (f : Fp12) (c0 c3 c4 : Fp2) : Fp12 :=
  let a := fp6MulByFp2 q f.c0 c0
  let b := fp6MulBy01 q xi0 f.c1 c3 c4
  let e := fp6MulBy01 q xi0 (fp6Add q f.c0 f.c1) (fp2Add q c0 c3) c4
  let resC1 := fp6Sub q e (fp6Add q a b)
  let resC0 := fp6Add q (fp6MulByNonResidue q xi0 b) a
  { c0 := resC0, c1 := resC1 }

/-- Sparse M-type twist line multiplication in $\mathbb{F}_{q^{12}}$ (`ark-ff` `mul_by_014`). -/
@[circuit_noinline]
def fp12MulBy014 (q xi0 : Nat) (f : Fp12) (c0 c1 c4 : Fp2) : Fp12 :=
  let aa := fp6MulBy01 q xi0 f.c0 c0 c1
  let bb := fp6MulBy1 q xi0 f.c1 c4
  let o := fp2Add q c1 c4
  let e := fp6MulBy01 q xi0 (fp6Add q f.c0 f.c1) c0 o
  let resC1 := fp6Sub q (fp6Sub q e aa) bb
  let resC0 := fp6Add q (fp6MulByNonResidue q xi0 bb) aa
  { c0 := resC0, c1 := resC1 }

/-- Odd-power Frobenius (`π_q` or `π_{q^3}`) in $\mathbb{F}_{q^{12}}$ (100% branchless). -/
@[circuit_noinline]
def fp12FrobOdd (q : Nat) (k1 k2 w1 : Fp2) (a : Fp12) : Fp12 :=
  { c0 := fp6FrobOdd q k1 k2 a.c0
    c1 := fp6MulByFp2 q (fp6FrobOdd q k1 k2 a.c1) w1 }

/-- Even-power Frobenius (`π_{q^2}`) in $\mathbb{F}_{q^{12}}$ (100% branchless). -/
@[circuit_noinline]
def fp12FrobEven (q : Nat) (k1 k2 w1 : Fp2) (a : Fp12) : Fp12 :=
  { c0 := fp6FrobEven q k1 k2 a.c0
    c1 := fp6MulByFp2 q (fp6FrobEven q k1 k2 a.c1) w1 }

@[circuit_inline]
def fp12Frob1 (p : PairingParams) (a : Fp12) : Fp12 :=
  fp12FrobOdd p.curve.fqMod p.frob6C1_1 p.frob6C2_1 p.frob12C1_1 a

@[circuit_inline]
def fp12Frob2 (p : PairingParams) (a : Fp12) : Fp12 :=
  fp12FrobEven p.curve.fqMod p.frob6C1_2 p.frob6C2_2 p.frob12C1_2 a

@[circuit_inline]
def fp12Frob3 (p : PairingParams) (a : Fp12) : Fp12 :=
  fp12FrobOdd p.curve.fqMod p.frob6C1_3 p.frob6C2_3 p.frob12C1_3 a

/-- Conditional multiply helper avoiding join-point chains inside `fp12PowFuel`. -/
@[circuit_noinline]
def fp12CondMul (q xi0 bit : Nat) (acc base : Fp12) : Fp12 :=
  match bit with
  | 0 => acc
  | _ => fp12Mul q xi0 acc base

/-- Structural countdown binary exponentiation `acc * base^exp` in $\mathbb{F}_{q^{12}}$. -/
@[circuit_noinline]
def fp12PowFuel (q xi0 : Nat) : Nat → Fp12 → Nat → Fp12 → Fp12
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    match exp with
    | 0 => acc
    | _ =>
      let nextAcc := fp12CondMul q xi0 (exp % 2) acc base
      fp12PowFuel q xi0 fuel (fp12Sqr q xi0 base) (exp / 2) nextAcc
termination_by structural fuel => fuel

/-- Binary exponentiation `base^exp` in $\mathbb{F}_{q^{12}}$ bounded by `bits` bits. -/
@[circuit_inline]
def fp12Pow (q xi0 bits : Nat) (base : Fp12) (exp : Nat) : Fp12 :=
  fp12PowFuel q xi0 bits base exp fp12One

/-! ## Section 6: `G1` Validation, Inversion-Free BLS12 Subgroup Check & Affine Limb Codecs -/

@[circuit_inline]
def g1JacInf : G1Jac :=
  { x := 1, y := 1, z := 0 }

/-- Branchless inversion-free Jacobian `G1` doubling `2R` on $E: y^2 = x^3 + b$
(`a = 0`, EFD `dbl-2009-l`): naturally preserves infinity (`R.z = 0 → z3 = 0`) and
handles 2-torsion (`R.y = 0 → z3 = 0`) with **zero `if` branches / zero join points**! -/
@[circuit_noinline]
def g1JacDouble (q : Nat) (R : G1Jac) : G1Jac :=
  let a := fqMulMod q R.x R.x
  let b := fqMulMod q R.y R.y
  let c := fqMulMod q b b
  let xb := fqAddMod q R.x b
  let d0 := fqSubMod q (fqSubMod q (fqMulMod q xb xb) a) c
  let d := fqAddMod q d0 d0
  let e := fqAddMod q (fqAddMod q a a) a
  let f := fqMulMod q e e
  let d2 := fqAddMod q d d
  let x3 := fqSubMod q f d2
  let c2 := fqAddMod q c c
  let c4 := fqAddMod q c2 c2
  let c8 := fqAddMod q c4 c4
  let y3 := fqSubMod q (fqMulMod q e (fqSubMod q d x3)) c8
  let yz := fqMulMod q R.y R.z
  let z3 := fqAddMod q yz yz
  { x := x3, y := y3, z := z3 }

/-- Complete inversion-free Jacobian `G1` addition `R1 + R2` on $E: y^2 = x^3 + b$. -/
@[circuit_noinline]
def g1JacAdd (q : Nat) (R1 R2 : G1Jac) : G1Jac :=
  if R1.z == 0 then R2
  else if R2.z == 0 then R1
  else
    let z1z1 := fqMulMod q R1.z R1.z
    let z2z2 := fqMulMod q R2.z R2.z
    let u1 := fqMulMod q R1.x z2z2
    let u2 := fqMulMod q R2.x z1z1
    let s1 := fqMulMod q R1.y (fqMulMod q R2.z z2z2)
    let s2 := fqMulMod q R2.y (fqMulMod q R1.z z1z1)
    let h := fqSubMod q u2 u1
    let r := fqSubMod q s2 s1
    if h == 0 then
      if r == 0 then g1JacDouble q R1 else g1JacInf
    else
      let hh := fqMulMod q h h
      let hhh := fqMulMod q h hh
      let v := fqMulMod q u1 hh
      let x3 := fqSubMod q (fqSubMod q (fqMulMod q r r) hhh) (fqAddMod q v v)
      let y3 := fqSubMod q (fqMulMod q r (fqSubMod q v x3)) (fqMulMod q s1 hhh)
      let z3 := fqMulMod q (fqMulMod q R1.z R2.z) h
      { x := x3, y := y3, z := z3 }

/-- Structural countdown MSB-to-LSB inversion-free Jacobian scalar multiplication `[k]base`
starting from `acc = base` (leading `1` bit) with `fuel = bits - 1`, `bitMask = topPow2 / 2`. -/
@[circuit_noinline]
def g1JacScalarMulMsb (q k : Nat) : Nat → Nat → G1Jac → G1Jac → G1Jac
  | 0, _, _, acc => acc
  | fuel + 1, bitMask, base, acc =>
    let dbl := g1JacDouble q acc
    let bit := (k / bitMask) % 2
    if bit == 1 then
      g1JacScalarMulMsb q k fuel (bitMask / 2) base (g1JacAdd q dbl base)
    else
      g1JacScalarMulMsb q k fuel (bitMask / 2) base dbl
termination_by structural fuel => fuel

/-- Prime-order `G1` subgroup membership check (100% inversion-free!):
* BN curves (`isBn = 1`, cofactor $h_1 = 1$): every on-curve point is already in $G_1$.
* BLS12 curves (`isBn = 0`, cofactor $h_1 = (x-1)^2/3 > 1$): verifies
  $[x^2]P = -\psi(P)$ in Jacobian coordinates ($Z \neq 0$, $X \equiv \beta x Z^2$,
  $Y \equiv (-y) Z^3 \pmod q$), which implies $[x^4 - x^2 + 1]P = [r]P = \mathcal{O}$
  (Bowe 2019/814) with zero field inversions. -/
@[circuit_noinline]
def g1InSubgroup (p : PairingParams) (P : G1Point) : Bool :=
  if P.isInf == 1 then true
  else if p.isBn == 1 then true
  else
    let q := p.curve.fqMod
    let pJac : G1Jac := { x := P.x, y := P.y, z := 1 }
    let xP := g1JacScalarMulMsb q p.loopExp (p.loopBits - 1) (p.loopTopPow2 / 2) pJac pJac
    let x2P := g1JacScalarMulMsb q p.loopExp (p.loopBits - 1) (p.loopTopPow2 / 2) xP xP
    if x2P.z == 0 then false
    else
      let z2 := fqMulMod q x2P.z x2P.z
      let z3 := fqMulMod q z2 x2P.z
      let psiX := fqMulMod q (fqMulMod q p.g1EndoBeta P.x) z2
      let negY := fqMulMod q (fqNeg q P.y) z3
      natAbsDiff x2P.x psiX + natAbsDiff x2P.y negY == 0

/-- Full `G1` point validation (branchless monus predicates, minimal join points):
1. `isInf ∈ {0, 1}`,
2. `isInf = 1 → (x = 0 ∧ y = 0)`,
3. `isInf = 0 → (x, y) ≠ (0, 0) ∧ x < q ∧ y < q ∧ y² ≡ x³ + b (mod q) ∧ P ∈ G1`. -/
@[circuit_noinline]
def g1Validate (p : PairingParams) (P : G1Point) : Bool :=
  let q := p.curve.fqMod
  if P.isInf == 1 then
    P.x + P.y == 0
  else if P.isInf == 0 then
    if natLtErr P.x q + natLtErr P.y q == 0 then
      if P.x + P.y == 0 then false
      else
        let y2 := fqMulMod q P.y P.y
        let x3 := fqMulMod q (fqMulMod q P.x P.x) P.x
        let rhs := fqAddMod q x3 (p.curve.curveB % q)
        if y2 == rhs then g1InSubgroup p P else false
    else false
  else false

/-- Zero-join-point canonical 4-limb `Fq` decoder under `(radix, topBound, q)`. -/
@[circuit_noinline]
def decodeLimb4Canonical (r topBound q : Nat) (v : Limb4) : DecodeFqResult :=
  let err := natLtErr v.l0 r + natLtErr v.l1 r + natLtErr v.l2 r + natLtErr v.l3 topBound
  if err == 0 then
    let val := v.l0 + r * (v.l1 + r * (v.l2 + r * v.l3))
    if val < q then { ok := 1, val } else { ok := 0, val := 0 }
  else { ok := 0, val := 0 }

/-- Zero-join-point canonical 5-limb `Fq` decoder under `(radix, topBound, q)`. -/
@[circuit_noinline]
def decodeLimb5Canonical (r topBound q : Nat) (v : Limb5) : DecodeFqResult :=
  let err :=
    natLtErr v.l0 r + natLtErr v.l1 r + natLtErr v.l2 r + natLtErr v.l3 r + natLtErr v.l4 topBound
  if err == 0 then
    let val := v.l0 + r * (v.l1 + r * (v.l2 + r * (v.l3 + r * v.l4)))
    if val < q then { ok := 1, val } else { ok := 0, val := 0 }
  else { ok := 0, val := 0 }

/-- Strictly decode & validate a 9-word BN254 `AffineG1BN254` point (canonical limbs,
strict infinity rule, on-curve check, and subgroup check; flat monus error sum). -/
@[circuit_noinline]
def decodeAffineG1BN254 (p : PairingParams) (pt : AffineG1BN254) : DecodeG1Result :=
  let r := p.curve.limbRadix
  let tb := p.topLimbBound
  let limbErr :=
    natLtErr pt.x.l0 r + natLtErr pt.x.l1 r + natLtErr pt.x.l2 r + natLtErr pt.x.l3 tb +
    natLtErr pt.y.l0 r + natLtErr pt.y.l1 r + natLtErr pt.y.l2 r + natLtErr pt.y.l3 tb
  if limbErr == 0 then
    let vx := pt.x.l0 + r * (pt.x.l1 + r * (pt.x.l2 + r * pt.x.l3))
    let vy := pt.y.l0 + r * (pt.y.l1 + r * (pt.y.l2 + r * pt.y.l3))
    let g : G1Point := { x := vx, y := vy, isInf := pt.isInf }
    if g1Validate p g then { ok := 1, point := g }
    else { ok := 0, point := g1Inf }
  else { ok := 0, point := g1Inf }

/-- Strictly decode & validate an 11-word BLS12-381 `AffineG1BLS12381` point (canonical limbs,
strict infinity rule, on-curve check, and BLS12 prime-order subgroup check; flat monus error sum). -/
@[circuit_noinline]
def decodeAffineG1BLS12381 (p : PairingParams) (pt : AffineG1BLS12381) : DecodeG1Result :=
  let r := p.curve.limbRadix
  let tb := p.topLimbBound
  let limbErr :=
    natLtErr pt.x.l0 r + natLtErr pt.x.l1 r + natLtErr pt.x.l2 r + natLtErr pt.x.l3 r + natLtErr pt.x.l4 tb +
    natLtErr pt.y.l0 r + natLtErr pt.y.l1 r + natLtErr pt.y.l2 r + natLtErr pt.y.l3 r + natLtErr pt.y.l4 tb
  if limbErr == 0 then
    let vx := pt.x.l0 + r * (pt.x.l1 + r * (pt.x.l2 + r * (pt.x.l3 + r * pt.x.l4)))
    let vy := pt.y.l0 + r * (pt.y.l1 + r * (pt.y.l2 + r * (pt.y.l3 + r * pt.y.l4)))
    let g : G1Point := { x := vx, y := vy, isInf := pt.isInf }
    if g1Validate p g then { ok := 1, point := g }
    else { ok := 0, point := g1Inf }
  else { ok := 0, point := g1Inf }

/-! ## Section 7: 2-Pairing Optimal Ate Miller Loop (`G2` Projective Lines & `millerLoop2`) -/

/-- Canonical `G2` point at infinity. -/
@[circuit_inline]
def g2Inf : G2Point :=
  { x := fp2Zero, y := fp2Zero, isInf := 1 }

/-- Affine negation `-Q = (x, -y)` in `G2`. -/
@[circuit_noinline]
def g2Neg (q : Nat) (Q : G2Point) : G2Point :=
  if Q.isInf == 1 then g2Inf
  else { x := Q.x, y := fp2Neg q Q.y, isInf := 0 }

/-- Check if an affine `G2` point lies on the twist curve $E': y^2 = x^3 + b'$. -/
@[circuit_noinline]
def g2OnTwist (p : PairingParams) (Q : G2Point) : Bool :=
  let q := p.curve.fqMod
  if Q.isInf == 1 then
    if fp2IsZero Q.x then fp2IsZero Q.y else false
  else if Q.isInf == 0 then
    if fp2Canonical q Q.x then
      if fp2Canonical q Q.y then
        let y2 := fp2Sqr q Q.y
        let x3 := fp2Mul q (fp2Sqr q Q.x) Q.x
        let rhs := fp2Add q x3 p.bTwist
        fp2Eq y2 rhs
      else false
    else false
  else false

/-- Complete affine `G2` point doubling `2Q` on $E': y^2 = x^3 + b'$. -/
@[circuit_noinline]
def g2DoubleAffine (q : Nat) (Q : G2Point) : G2Point :=
  if Q.isInf == 1 then g2Inf
  else if fp2IsZero Q.y then g2Inf
  else
    let num := fp2Triple q (fp2Sqr q Q.x)
    let den := fp2Double q Q.y
    let lam := fp2Mul q num (fp2Inv q den)
    let x3 := fp2Sub q (fp2Sub q (fp2Sqr q lam) Q.x) Q.x
    let y3 := fp2Sub q (fp2Mul q lam (fp2Sub q Q.x x3)) Q.y
    { x := x3, y := y3, isInf := 0 }

/-- Complete affine `G2` point addition `P + Q` on $E': y^2 = x^3 + b'$. -/
@[circuit_noinline]
def g2AddAffine (q : Nat) (P Q : G2Point) : G2Point :=
  if P.isInf == 1 then Q
  else if Q.isInf == 1 then P
  else if fp2Eq P.x Q.x then
    if fp2Eq P.y Q.y then g2DoubleAffine q P
    else g2Inf
  else
    let num := fp2Sub q Q.y P.y
    let den := fp2Sub q Q.x P.x
    let lam := fp2Mul q num (fp2Inv q den)
    let x3 := fp2Sub q (fp2Sub q (fp2Sqr q lam) P.x) Q.x
    let y3 := fp2Sub q (fp2Mul q lam (fp2Sub q P.x x3)) P.y
    { x := x3, y := y3, isInf := 0 }

/-- Structural countdown scalar multiplication in `G2` (for fixture construction & tests). -/
@[circuit_noinline]
def g2ScalarMulFuel (q : Nat) : Nat → Nat → G2Point → G2Point → G2Point
  | 0, _, _, acc => acc
  | fuel + 1, k, cur, acc =>
    match k with
    | 0 => acc
    | _ =>
      let nextAcc := if k % 2 == 1 then g2AddAffine q acc cur else acc
      g2ScalarMulFuel q fuel (k / 2) (g2DoubleAffine q cur) nextAcc
termination_by structural fuel => fuel

@[circuit_inline]
def g2ScalarMul (q k : Nat) (Q : G2Point) : G2Point :=
  g2ScalarMulFuel q 256 k Q g2Inf

/-- Untwist-Frobenius-twist endomorphism $\pi(Q) = (\bar{x} \cdot \xi^{(q-1)/3}, \bar{y} \cdot \xi^{(q-1)/2})$
on BN curves (`ark-ec` `mul_by_char`). -/
@[circuit_noinline]
def g2MulByChar (q : Nat) (twistQX twistQY : Fp2) (Q : G2Point) : G2Point :=
  if Q.isInf == 1 then g2Inf
  else
    { x := fp2Mul q (fp2Conj q Q.x) twistQX
      y := fp2Mul q (fp2Conj q Q.y) twistQY
      isInf := 0 }

/-- Inversion-free homogeneous projective `G2` tangent-line doubling step (`ark-ec` `double_in_place`). -/
@[circuit_noinline]
def g2DoubleStep (q twoInv isBn : Nat) (bTwist : Fp2) (R : G2Proj) : EllStep :=
  let a := fp2MulByFq q (fp2Mul q R.x R.y) twoInv
  let b := fp2Sqr q R.y
  let c := fp2Sqr q R.z
  let e := fp2Mul q bTwist (fp2Triple q c)
  let f := fp2Triple q e
  let g := fp2MulByFq q (fp2Add q b f) twoInv
  let h := fp2Sub q (fp2Sqr q (fp2Add q R.y R.z)) (fp2Add q b c)
  let i := fp2Sub q e b
  let j := fp2Sqr q R.x
  let e2 := fp2Sqr q e
  let nx := fp2Mul q a (fp2Sub q b f)
  let ny := fp2Sub q (fp2Sqr q g) (fp2Triple q e2)
  let nz := fp2Mul q b h
  let j3 := fp2Triple q j
  let negH := fp2Neg q h
  if isBn == 1 then
    { next := { x := nx, y := ny, z := nz }, coeff := { c0 := negH, c1 := j3, c2 := i } }
  else
    { next := { x := nx, y := ny, z := nz }, coeff := { c0 := i, c1 := j3, c2 := negH } }

/-- Inversion-free homogeneous projective `G2` chord-line addition step (`ark-ec` `add_in_place`). -/
@[circuit_noinline]
def g2AddStep (q isBn : Nat) (R : G2Proj) (Q : G2Point) : EllStep :=
  let theta := fp2Sub q R.y (fp2Mul q Q.y R.z)
  let lam := fp2Sub q R.x (fp2Mul q Q.x R.z)
  let c := fp2Sqr q theta
  let d := fp2Sqr q lam
  let e := fp2Mul q lam d
  let f := fp2Mul q R.z c
  let g := fp2Mul q R.x d
  let h := fp2Sub q (fp2Add q e f) (fp2Double q g)
  let nx := fp2Mul q lam h
  let ny := fp2Sub q (fp2Mul q theta (fp2Sub q g h)) (fp2Mul q e R.y)
  let nz := fp2Mul q R.z e
  let j := fp2Sub q (fp2Mul q theta Q.x) (fp2Mul q lam Q.y)
  let negTheta := fp2Neg q theta
  if isBn == 1 then
    { next := { x := nx, y := ny, z := nz }, coeff := { c0 := lam, c1 := negTheta, c2 := j } }
  else
    { next := { x := nx, y := ny, z := nz }, coeff := { c0 := j, c1 := negTheta, c2 := lam } }

/-- Evaluate a sparse line `coeff` at affine `G1` point `P` and multiply into `f ∈ Fp12`.
Skips multiplication (returns `f` unchanged) whenever `P = O`. -/
@[circuit_noinline]
def evalLine (q xi0 isBn : Nat) (f : Fp12) (coeff : EllCoeff) (P : G1Point) : Fp12 :=
  if P.isInf == 1 then f
  else if isBn == 1 then
    let c0 := fp2MulByFq q coeff.c0 P.y
    let c1 := fp2MulByFq q coeff.c1 P.x
    fp12MulBy034 q xi0 f c0 c1 coeff.c2
  else
    let c1 := fp2MulByFq q coeff.c1 P.x
    let c2 := fp2MulByFq q coeff.c2 P.y
    fp12MulBy014 q xi0 f coeff.c0 c1 c2

/-- Monomorphic single-pair double-and-evaluate step (zero `Prod` boxing, zero join points). -/
@[circuit_noinline]
def doubleAndEval (q xi0 twoInv isBn qIsInf : Nat) (bTwist : Fp2)
    (P : G1Point) (T : G2Proj) (f : Fp12) : SingleMillerOut :=
  if P.isInf == 0 then
    if qIsInf == 0 then
      let s := g2DoubleStep q twoInv isBn bTwist T
      { f := evalLine q xi0 isBn f s.coeff P, t := s.next }
    else { f, t := T }
  else { f, t := T }

/-- Monomorphic single-pair add-and-evaluate step (zero `Prod` boxing, zero join points). -/
@[circuit_noinline]
def addAndEval (q xi0 isBn : Nat) (P : G1Point) (Q : G2Point)
    (T : G2Proj) (f : Fp12) : SingleMillerOut :=
  if P.isInf == 0 then
    if Q.isInf == 0 then
      let s := g2AddStep q isBn T Q
      { f := evalLine q xi0 isBn f s.coeff P, t := s.next }
    else { f, t := T }
  else { f, t := T }

/-- Apply the two BN Frobenius adjustment lines $\ell_{T, \pi(Q)}(P)$ and
$\ell_{T + \pi(Q), -\pi^2(Q)}(P)$ for one pair `(P, Q)` (no-op if either is `O`). -/
@[circuit_noinline]
def applyBnFrobLines (q xi0 : Nat) (twistQX twistQY : Fp2)
    (f : Fp12) (T : G2Proj) (P : G1Point) (Q : G2Point) : Fp12 :=
  if P.isInf == 0 then
    if Q.isInf == 0 then
      let q1 := g2MulByChar q twistQX twistQY Q
      let q2 := g2Neg q (g2MulByChar q twistQX twistQY q1)
      let s1 := g2AddStep q 1 T q1
      let f1 := evalLine q xi0 1 f s1.coeff P
      let s2 := g2AddStep q 1 s1.next q2
      evalLine q xi0 1 f1 s2.coeff P
    else f
  else f

/-- Main Miller-loop structural fold over signed NAF/binary `BitList` (`0`: skip, `1`: `+Q`, `2`: `-Q`).
Uses `1^2 = 1` on the first iteration so zero `isFirst` branch/join point is needed. -/
@[circuit_noinline]
def millerLoop2Walk (p : PairingParams) (digits : BitList)
    (P0 P1 : G1Point) (Q0 negQ0 Q1 negQ1 : G2Point) (st : MillerState) : MillerState :=
  match digits with
  | .nil => st
  | .cons digit rest =>
    let q := p.curve.fqMod
    let xi0 := p.xi0
    let f0 := fp12Sqr q xi0 st.f
    let o0 := doubleAndEval q xi0 p.twoInv p.isBn Q0.isInf p.bTwist P0 st.t0 f0
    let o1 := doubleAndEval q xi0 p.twoInv p.isBn Q1.isInf p.bTwist P1 st.t1 o0.f
    if digit == 1 then
      let a0 := addAndEval q xi0 p.isBn P0 Q0 o0.t o1.f
      let a1 := addAndEval q xi0 p.isBn P1 Q1 o1.t a0.f
      millerLoop2Walk p rest P0 P1 Q0 negQ0 Q1 negQ1 { f := a1.f, t0 := a0.t, t1 := a1.t }
    else if digit == 2 then
      let a0 := addAndEval q xi0 p.isBn P0 negQ0 o0.t o1.f
      let a1 := addAndEval q xi0 p.isBn P1 negQ1 o1.t a0.f
      millerLoop2Walk p rest P0 P1 Q0 negQ0 Q1 negQ1 { f := a1.f, t0 := a0.t, t1 := a1.t }
    else
      millerLoop2Walk p rest P0 P1 Q0 negQ0 Q1 negQ1 { f := o1.f, t0 := o0.t, t1 := o1.t }
termination_by structural digits

/-- Apply BN Frobenius adjustment lines for both pairs (helper keeping `millerLoop2Finalize` tail-clean). -/
@[circuit_noinline]
def millerLoop2FinishBn (p : PairingParams) (P0 P1 : G1Point) (Q0 Q1 : G2Point)
    (t0 t1 : G2Proj) (f : Fp12) : Fp12 :=
  if p.isBn == 1 then
    let q := p.curve.fqMod
    let xi0 := p.xi0
    let f2 := applyBnFrobLines q xi0 p.twistMulByQX p.twistMulByQY f t0 P0 Q0
    applyBnFrobLines q xi0 p.twistMulByQX p.twistMulByQY f2 t1 P1 Q1
  else f

/-- Finalize a Miller loop state: apply negative-seed conjugation and (on BN curves)
the two Frobenius adjustment lines for each active pair (0 join points). -/
@[circuit_noinline]
def millerLoop2Finalize (p : PairingParams)
    (P0 P1 : G1Point) (Q0 Q1 : G2Point) (st : MillerState) : Fp12 :=
  if p.isNegSeed == 1 then
    millerLoop2FinishBn p P0 P1 Q0 Q1 st.t0 st.t1 (fp12Conj p.curve.fqMod st.f)
  else
    millerLoop2FinishBn p P0 P1 Q0 Q1 st.t0 st.t1 st.f

/-- **Joint 2-Pairing Optimal Ate Miller Loop (`millerLoop2`)** over arbitrary signed NAF
or binary `digits : BitList` (matching `ark-bn254 0.5.0` and `ark-bls12-381 0.5.0` bit-for-bit). -/
@[circuit_noinline]
def millerLoop2 (p : PairingParams) (digits : BitList)
    (P0 : G1Point) (Q0 : G2Point) (P1 : G1Point) (Q1 : G2Point) : Fp12 :=
  let q := p.curve.fqMod
  let t0Init : G2Proj := { x := Q0.x, y := Q0.y, z := fp2One }
  let t1Init : G2Proj := { x := Q1.x, y := Q1.y, z := fp2One }
  let negQ0 := g2Neg q Q0
  let negQ1 := g2Neg q Q1
  let st := millerLoop2Walk p digits P0 P1 Q0 negQ0 Q1 negQ1
    { f := fp12One, t0 := t0Init, t1 := t1Init }
  millerLoop2Finalize p P0 P1 Q0 Q1 st

/-- 100% heap-free (zero-ROM, zero-join-point) MSB-to-LSB binary optimal Ate Miller-loop walk
(starting at mask `bitMask = loopTopPow2 / 2` for `loopBits - 1` steps). -/
@[circuit_noinline]
def millerLoop2BinaryWalk (p : PairingParams) : Nat → Nat →
    G1Point → G1Point → G2Point → G2Point → MillerState → MillerState
  | 0, _, _, _, _, _, st => st
  | fuel + 1, bitMask, P0, P1, Q0, Q1, st =>
    let q := p.curve.fqMod
    let xi0 := p.xi0
    let f0 := fp12Sqr q xi0 st.f
    let o0 := doubleAndEval q xi0 p.twoInv p.isBn Q0.isInf p.bTwist P0 st.t0 f0
    let o1 := doubleAndEval q xi0 p.twoInv p.isBn Q1.isInf p.bTwist P1 st.t1 o0.f
    let bit := (p.loopExp / bitMask) % 2
    if bit == 1 then
      let a0 := addAndEval q xi0 p.isBn P0 Q0 o0.t o1.f
      let a1 := addAndEval q xi0 p.isBn P1 Q1 o1.t a0.f
      millerLoop2BinaryWalk p fuel (bitMask / 2) P0 P1 Q0 Q1 { f := a1.f, t0 := a0.t, t1 := a1.t }
    else
      millerLoop2BinaryWalk p fuel (bitMask / 2) P0 P1 Q0 Q1 { f := o1.f, t0 := o0.t, t1 := o1.t }
termination_by structural fuel => fuel

/-- **Heap-Free (0-ROM) Joint 2-Pairing Binary Optimal Ate Miller Loop (`millerLoop2Binary`)**:
walks the binary bits of `p.loopExp` directly (identical to `millerLoop2` for all binary-loop
curves: `bls12381PairingParams`, `bn254CircuitPairingParams`, `bls12381CircuitPairingParams`,
and mathematically equivalent modulo final exp for `bn254PairingParams`). -/
@[circuit_noinline]
def millerLoop2Binary (p : PairingParams)
    (P0 : G1Point) (Q0 : G2Point) (P1 : G1Point) (Q1 : G2Point) : Fp12 :=
  let t0Init : G2Proj := { x := Q0.x, y := Q0.y, z := fp2One }
  let t1Init : G2Proj := { x := Q1.x, y := Q1.y, z := fp2One }
  let st := millerLoop2BinaryWalk p (p.loopBits - 1) (p.loopTopPow2 / 2)
    P0 P1 Q0 Q1 { f := fp12One, t0 := t0Init, t1 := t1Init }
  millerLoop2Finalize p P0 P1 Q0 Q1 st

/-! ### Precomputed-Line `G2` Anchor Variant (`precomputeG2Lines` & `millerLoop2Prepared`) -/

@[circuit_noinline]
def precomputeG2Walk (p : PairingParams) (digits : BitList) (Q negQ : G2Point) (R : G2Proj) :
    EllCoeffList :=
  let q := p.curve.fqMod
  match digits with
  | .nil =>
    if p.isBn == 1 then
      let q1 := g2MulByChar q p.twistMulByQX p.twistMulByQY Q
      let q2 := g2Neg q (g2MulByChar q p.twistMulByQX p.twistMulByQY q1)
      let s1 := g2AddStep q 1 R q1
      let s2 := g2AddStep q 1 s1.next q2
      .cons s1.coeff (.cons s2.coeff .nil)
    else .nil
  | .cons digit rest =>
    let sd := g2DoubleStep q p.twoInv p.isBn p.bTwist R
    if digit == 1 then
      let sa := g2AddStep q p.isBn sd.next Q
      .cons sd.coeff (.cons sa.coeff (precomputeG2Walk p rest Q negQ sa.next))
    else if digit == 2 then
      let sa := g2AddStep q p.isBn sd.next negQ
      .cons sd.coeff (.cons sa.coeff (precomputeG2Walk p rest Q negQ sa.next))
    else
      .cons sd.coeff (precomputeG2Walk p rest Q negQ sd.next)
termination_by structural digits

/-- Precompute all Miller-loop + BN Frobenius line coefficients for a fixed `G2` anchor `Q`. -/
@[circuit_noinline]
def precomputeG2Lines (p : PairingParams) (digits : BitList) (Q : G2Point) : EllCoeffList :=
  if Q.isInf == 1 then .nil
  else
    let init : G2Proj := { x := Q.x, y := Q.y, z := fp2One }
    precomputeG2Walk p digits Q (g2Neg p.curve.fqMod Q) init

@[circuit_inline]
def popLine (ls : EllCoeffList) : LinePop :=
  match ls with
  | .nil => { has := 0, coeff := { c0 := fp2Zero, c1 := fp2Zero, c2 := fp2Zero }, rest := .nil }
  | .cons c rest => { has := 1, coeff := c, rest }

@[circuit_inline]
def evalPoppedLine (q xi0 isBn : Nat) (f : Fp12) (lp : LinePop) (P : G1Point) : Fp12 :=
  if lp.has == 1 then evalLine q xi0 isBn f lp.coeff P else f

@[circuit_noinline]
def millerLoop2PreparedWalk (p : PairingParams) (digits : BitList)
    (P0 P1 : G1Point) (st : PrepMillerState) : PrepMillerState :=
  match digits with
  | .nil => st
  | .cons digit rest =>
    let q := p.curve.fqMod
    let xi0 := p.xi0
    let f0 := fp12Sqr q xi0 st.f
    let p0d := popLine st.l0
    let p1d := popLine st.l1
    let f1 := evalPoppedLine q xi0 p.isBn f0 p0d P0
    let f2 := evalPoppedLine q xi0 p.isBn f1 p1d P1
    if digit == 1 || digit == 2 then
      let p0a := popLine p0d.rest
      let p1a := popLine p1d.rest
      let f3 := evalPoppedLine q xi0 p.isBn f2 p0a P0
      let f4 := evalPoppedLine q xi0 p.isBn f3 p1a P1
      millerLoop2PreparedWalk p rest P0 P1 { f := f4, l0 := p0a.rest, l1 := p1a.rest }
    else
      millerLoop2PreparedWalk p rest P0 P1 { f := f2, l0 := p0d.rest, l1 := p1d.rest }
termination_by structural digits

/-- 2-pairing Miller loop over static precomputed `G2` line tables (exact match with `millerLoop2`). -/
@[circuit_noinline]
def millerLoop2Prepared (p : PairingParams) (digits : BitList)
    (P0 : G1Point) (lines0 : EllCoeffList) (P1 : G1Point) (lines1 : EllCoeffList) : Fp12 :=
  let q := p.curve.fqMod
  let xi0 := p.xi0
  let st := millerLoop2PreparedWalk p digits P0 P1 { f := fp12One, l0 := lines0, l1 := lines1 }
  let f1 := if p.isNegSeed == 1 then fp12Conj q st.f else st.f
  if p.isBn == 1 then
    let p0a := popLine st.l0
    let p0b := popLine p0a.rest
    let p1a := popLine st.l1
    let p1b := popLine p1a.rest
    let f2 := evalPoppedLine q xi0 1 f1 p0a P0
    let f3 := evalPoppedLine q xi0 1 f2 p0b P0
    let f4 := evalPoppedLine q xi0 1 f3 p1a P1
    evalPoppedLine q xi0 1 f4 p1b P1
  else f1

/-! ## Section 8: Sound Residue-Witnessed Final Exponentiation Check -/

/-- **Sound Residue-Witnessed Final Exponentiation Verifier (`verifyFinalExpWitness`)**:
Proves $f^{(q^{12}-1)/r} = 1$ using a single prover-supplied witness $c \in \mathbb{F}_{q^{12}}^*$
with **zero field inversions** and **zero join points**:
1. Checks canonical `c` (`fp12Canonical`), `f ≠ 0`, and `c ≠ 0`.
2. Computes `cLoop = c^{loopExp}` and `cFrob1 = π_q(c)`, `fConj = conj(f) = f^{q^6}`.
3. **BN (`isBn = 1`, $\lambda = 6x + 2 + q - q^2 + q^3$)**:
   checks `conj(f) * c^{q^2} == f * c^{6x+2} * c^q * c^{q^3}`.
4. **BLS12 (`isBn = 0`, $\lambda = q - x$)**:
   - if `isNegSeed = 1` ($x < 0$, e.g. BLS12-381): checks `conj(f) == f * c^q * c^{|x|}`,
   - if `isNegSeed = 0` ($x > 0$, e.g. small BLS12): checks `conj(f) * c^{|x|} == f * c^q`. -/
@[circuit_noinline]
def verifyFinalExpWitness (p : PairingParams) (f c : Fp12) : Nat :=
  let q := p.curve.fqMod
  let xi0 := p.xi0
  if fp12IsZero f then 0
  else if fp12Canonical q c then
    if fp12IsZero c then 0
    else
      let fConj := fp12Conj q f
      let cLoop := fp12Pow q xi0 p.loopBits c p.loopExp
      let cFrob1 := fp12Frob1 p c
      if p.isBn == 1 then
        let cFrob2 := fp12Frob2 p c
        let cFrob3 := fp12Frob3 p c
        let lhs := fp12Mul q xi0 fConj cFrob2
        let rhs := fp12Mul q xi0 f (fp12Mul q xi0 cLoop (fp12Mul q xi0 cFrob1 cFrob3))
        if fp12Eq lhs rhs then 1 else 0
      else if p.isNegSeed == 1 then
        let rhs := fp12Mul q xi0 f (fp12Mul q xi0 cFrob1 cLoop)
        if fp12Eq fConj rhs then 1 else 0
      else
        let lhs := fp12Mul q xi0 fConj cLoop
        let rhs := fp12Mul q xi0 f cFrob1
        if fp12Eq lhs rhs then 1 else 0
  else 0

/-- **Novakovic-Eagen / Onuki-Aoki $\mathbb{F}_{q^6}^*$-Scaled Final Exponentiation Check**:
Proves $f^{(q^{12}-1)/r} = 1$ using `(c : Fp12, s : Fp6)` with $c \neq 0$, $s \in \mathbb{F}_{q^6}^*$,
checking $f \cdot s = c^\lambda$. -/
@[circuit_noinline]
def verifyFinalExpWitnessFp6 (p : PairingParams) (f c : Fp12) (s : Fp6) : Nat :=
  let q := p.curve.fqMod
  let xi0 := p.xi0
  if fp12IsZero f then 0
  else if fp12Canonical q c then
    if fp12IsZero c then 0
    else if fp6Canonical q s then
      if fp6IsZero s then 0
      else
        let fs := fp12Mul q xi0 f (fp12OfFp6 s)
        let cLoop := fp12Pow q xi0 p.loopBits c p.loopExp
        let cFrob1 := fp12Frob1 p c
        if p.isBn == 1 then
          let cFrob2 := fp12Frob2 p c
          let cFrob3 := fp12Frob3 p c
          let lhs := fp12Mul q xi0 fs cFrob2
          let rhs := fp12Mul q xi0 cLoop (fp12Mul q xi0 cFrob1 cFrob3)
          if fp12Eq lhs rhs then 1 else 0
        else if p.isNegSeed == 1 then
          let rhs := fp12Mul q xi0 cFrob1 cLoop
          if fp12Eq fs rhs then 1 else 0
        else
          let lhs := fp12Mul q xi0 fs cLoop
          if fp12Eq lhs cFrob1 then 1 else 0
    else 0
  else 0

/-- Core checked 2-pairing verifier over signed/binary `digits`. Returns `1` iff valid. -/
@[circuit_noinline]
def verifyPairingCheck (p : PairingParams) (digits : BitList) (P0 : G1Point) (Q0 : G2Point)
    (P1 : G1Point) (Q1 : G2Point) (c : Fp12) : Nat :=
  if g1Validate p P0 then
    if g1Validate p P1 then
      let f := millerLoop2 p digits P0 Q0 P1 Q1
      verifyFinalExpWitness p f c
    else 0
  else 0

/-! ## Section 9: Single-Source Curve Parameters (Real BN254, Real BLS12-381 & Circuit Curves) -/

/-- Exact BN254 optimal Ate loop NAF digits (MSB-to-LSB after leading `1`, matching
`ark-bn254` `ATE_LOOP_COUNT.iter().rev().skip(1)`, encoding `1 → 1`, `-1 → 2`, `0 → 0`). -/
def bn254AteLoopDigits : BitList :=
  .cons 1 (.cons 0 (.cons 1 (.cons 0 (.cons 0 (.cons 0 (.cons 2 (.cons 0
  (.cons 2 (.cons 0 (.cons 0 (.cons 0 (.cons 2 (.cons 0 (.cons 1 (.cons 0
  (.cons 2 (.cons 0 (.cons 0 (.cons 2 (.cons 0 (.cons 0 (.cons 0 (.cons 0
  (.cons 0 (.cons 1 (.cons 0 (.cons 0 (.cons 2 (.cons 0 (.cons 1 (.cons 0
  (.cons 0 (.cons 2 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 2 (.cons 0
  (.cons 1 (.cons 0 (.cons 0 (.cons 0 (.cons 2 (.cons 0 (.cons 2 (.cons 0
  (.cons 0 (.cons 1 (.cons 0 (.cons 0 (.cons 0 (.cons 2 (.cons 0 (.cons 0
  (.cons 2 (.cons 0 (.cons 1 (.cons 0 (.cons 1 (.cons 0 (.cons 0 (.cons 0 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- Exact BLS12-381 optimal Ate loop binary digits of `|x| = 0xd201000000010000`
(63 bits MSB-to-LSB after leading `1`, matching `ark-bls12-381` `BitIteratorBE::new(X).skip(1)`). -/
def bls12381AteLoopDigits : BitList :=
  .cons 1 (.cons 0 (.cons 1 (.cons 0 (.cons 0 (.cons 1 (.cons 0
  (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 1
  (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
  (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
  (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
  (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 1
  (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
  (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- **Production 254-bit BN254 `PairingParams`** (`ark-bn254 0.5.0` exact tower & twist):
* `q = bn254Fp`, `r = bn254Fr`, `x = 4965661367192848881`, `6x + 2 = 29793968203157093288`,
* D-type sextic twist $\xi = 9 + u$, $E': y^2 = x^3 + 3/(9+u)$,
* `4×80b` affine-u80 limbs (`80, 80, 80, 14` bits, `topLimbBound = 16384`), 18 words per pair. -/
def bn254PairingParams : PairingParams :=
  { curve := bn254CurveParams
    isBn := 1
    isNegSeed := 0
    xi0 := 9
    twoInv := 10944121435919637611123202872628637544348155578648911831344518947322613104292
    bTwist :=
      { c0 := 19485874751759354771024239261021720505790618469301721065564631296452457478373
        c1 := 266929791119991161246907387137283842545076965332900288569378510910307636690 }
    g2Gen :=
      { x :=
          { c0 := 10857046999023057135944570762232829481370756359578518086990519993285655852781
            c1 := 11559732032986387107991004021392285783925812861821192530917403151452391805634 }
        y :=
          { c0 := 8495653923123431417604973247489272438418190587263600148770280649306958101930
            c1 := 4082367875863433681332203403145435568316851327593401208105741076214120093531 }
        isInf := 0 }
    twistMulByQX :=
      { c0 := 21575463638280843010398324269430826099269044274347216827212613867836435027261
        c1 := 10307601595873709700152284273816112264069230130616436755625194854815875713954 }
    twistMulByQY :=
      { c0 := 2821565182194536844548159561693502659359617185244120367078079554186484126554
        c1 := 3505843767911556378687030309984248845540243509899259641013678093033130930403 }
    g1EndoBeta := 0
    loopExp := 29793968203157093288
    loopBits := 65
    loopTopPow2 := 18446744073709551616 -- 2^64
    frob6C1_1 :=
      { c0 := 21575463638280843010398324269430826099269044274347216827212613867836435027261
        c1 := 10307601595873709700152284273816112264069230130616436755625194854815875713954 }
    frob6C2_1 :=
      { c0 := 2581911344467009335267311115468803099551665605076196740867805258568234346338
        c1 := 19937756971775647987995932169929341994314640652964949448313374472400716661030 }
    frob6C1_2 :=
      { c0 := 21888242871839275220042445260109153167277707414472061641714758635765020556616
        c1 := 0 }
    frob6C2_2 :=
      { c0 := 2203960485148121921418603742825762020974279258880205651966
        c1 := 0 }
    frob6C1_3 :=
      { c0 := 3772000881919853776433695186713858239009073593817195771773381919316419345261
        c1 := 2236595495967245188281701248203181795121068902605861227855261137820944008926 }
    frob6C2_3 :=
      { c0 := 5324479202449903542726783395506214481928257762400643279780343368557297135718
        c1 := 16208900380737693084919495127334387981393726419856888799917914180988844123039 }
    frob12C1_1 :=
      { c0 := 8376118865763821496583973867626364092589906065868298776909617916018768340080
        c1 := 16469823323077808223889137241176536799009286646108169935659301613961712198316 }
    frob12C1_2 :=
      { c0 := 21888242871839275220042445260109153167277707414472061641714758635765020556617
        c1 := 0 }
    frob12C1_3 :=
      { c0 := 11697423496358154304825782922584725312912383441159505038794027105778954184319
        c1 := 303847389135065887422783454877609941456349188919719272345083954437860409601 }
    topLimbBound := 16384 }

/-- Compile-time fixed `d = 3` BN254 residue table `w_k = ζ₂₇^k ∈ Fp6*` (`k ∈ {0, 1, 2}`):
since `gcd(λ_BN / r, (q^12 - 1)/r) = 3` and every `w_k` has order dividing `27 | (q^12 - 1)/r`
and lies in `Fp6*`, every `w_k` strictly satisfies `w_k^((q^12 - 1)/r) = 1`. -/
def bn254ResidueW0 : Fp6 := fp6One

def bn254ResidueW1 : Fp6 :=
  { c0 := fp2Zero
    c1 :=
      { c0 := 9483667112135124394372960210728142145589475128897916459350428495526310884707
        c1 := 4534159768373982659291990808346042891252278737770656686799127720849666919525 }
    c2 := fp2Zero }

def bn254ResidueW2 : Fp6 :=
  { c0 := fp2Zero
    c1 := fp2Zero
    c2 :=
      { c0 := 19980927575007324824158303482676250543132869272873419411837481938595769097674
        c1 := 1296461116503196556365099397830741391777269588311624000352671663269058798238 } }

/-- Fixed-table (`d = 3`) BN254 final exponentiation witness verifier:
checks `wIdx < 3`, `f ≠ 0`, `c ≠ 0`, and `f * w[wIdx] * c^{q^2} == c^{6x+2} * c^q * c^{q^3}`. -/
@[circuit_noinline]
def verifyFinalExpTableBN254 (f c : Fp12) (wIdx : Nat) : Nat :=
  if wIdx == 0 then verifyFinalExpWitnessFp6 bn254PairingParams f c bn254ResidueW0
  else if wIdx == 1 then verifyFinalExpWitnessFp6 bn254PairingParams f c bn254ResidueW1
  else if wIdx == 2 then verifyFinalExpWitnessFp6 bn254PairingParams f c bn254ResidueW2
  else 0

/-- **Production 381-bit BLS12-381 `PairingParams`** (`ark-bls12-381 0.5.0` exact tower & twist):
* `q = bls12381Fp`, `r = bls12381Fr`, `x = -0xd201000000010000` (`isNegSeed = 1`),
* M-type sextic twist $\xi = 1 + u$, $E': y^2 = x^3 + 4(1+u)$,
* GLV endomorphism $\beta$ for prime-order `G1` subgroup check $[x^2]P = -\psi(P)$,
* `5×80b` affine-u80 limbs (`80, 80, 80, 80, 61` bits, `topLimbBound = 2^61`), 22 words per pair. -/
def bls12381PairingParams : PairingParams :=
  { curve := bls12381CurveParams
    isBn := 0
    isNegSeed := 1
    xi0 := 1
    twoInv := 2001204777610833696708894912867952078278441409969503942666029068062015825245418932221343814564507832018947136279894
    bTwist := { c0 := 4, c1 := 4 }
    g2Gen :=
      { x :=
          { c0 := 352701069587466618187139116011060144890029952792775240219908644239793785735715026873347600343865175952761926303160
            c1 := 3059144344244213709971259814753781636986470325476647558659373206291635324768958432433509563104347017837885763365758 }
        y :=
          { c0 := 1985150602287291935568054521177171638300868978215655730859378665066344726373823718423869104263333984641494340347905
            c1 := 927553665492332455747201965776037880757740193453592970025027978793976877002675564980949289727957565575433344219582 }
        isInf := 0 }
    twistMulByQX :=
      { c0 := 0
        c1 := 4002409555221667392624310435006688643935503118305586438271171395842971157480381377015405980053539358417135540939436 }
    twistMulByQY :=
      { c0 := 1028732146235106349975324479215795277384839936929757896155643118032610843298655225875571310552543014690878354869257
        c1 := 1028732146235106349975324479215795277384839936929757896155643118032610843298655225875571310552543014690878354869257 }
    g1EndoBeta := 793479390729215512621379701633421447060886740281060493010456487427281649075476305620758731620350
    loopExp := 15132376222941642752
    loopBits := 64
    loopTopPow2 := 9223372036854775808 -- 2^63
    frob6C1_1 :=
      { c0 := 0
        c1 := 4002409555221667392624310435006688643935503118305586438271171395842971157480381377015405980053539358417135540939436 }
    frob6C2_1 :=
      { c0 := 4002409555221667392624310435006688643935503118305586438271171395842971157480381377015405980053539358417135540939437
        c1 := 0 }
    frob6C1_2 :=
      { c0 := 793479390729215512621379701633421447060886740281060493010456487427281649075476305620758731620350
        c1 := 0 }
    frob6C2_2 :=
      { c0 := 4002409555221667392624310435006688643935503118305586438271171395842971157480381377015405980053539358417135540939436
        c1 := 0 }
    frob6C1_3 := { c0 := 0, c1 := 1 }
    frob6C2_3 :=
      { c0 := 4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559786
        c1 := 0 }
    frob12C1_1 :=
      { c0 := 3850754370037169011952147076051364057158807420970682438676050522613628423219637725072182697113062777891589506424760
        c1 := 151655185184498381465642749684540099398075398968325446656007613510403227271200139370504932015952886146304766135027 }
    frob12C1_2 :=
      { c0 := 793479390729215512621379701633421447060886740281060493010456487427281649075476305620758731620351
        c1 := 0 }
    frob12C1_3 :=
      { c0 := 2973677408986561043442465346520108879172042883009249989176415018091420807192182638567116318576472649347015917690530
        c1 := 1028732146235106349975324479215795277384839936929757896155643118032610843298655225875571310552543014690878354869257 }
    topLimbBound := 2305843009213693952 } -- 2^61

/-- **Genuine `< 2^56` BN Circuit Pairing Curve (`x = 1, q = 103, r = 97`)**:
* Exact BN family curve $E(\mathbb{F}_{103}): y^2 = x^3 + 5$, prime order $r = 97$ ($h_1 = 1$),
* Exact D-type sextic twist $\xi = 2 + u$, $E': y^2 = x^3 + 5/(2+u) = x^3 + (2 + 102u)$,
* `6x + 2 = 8 = 0b1000` (3 loop iterations + 2 Frobenius adjustment lines), `q² = 10609 ≪ 2^56`,
* Preserves the exact 4-limb (18-word) BN254 terminal affine ABI layout for live `ixcc-aiur --field bn254` + `plonk_export`! -/
@[circuit_inline]
def bn254CircuitPairingParams : PairingParams :=
  { curve :=
      { frMod := 97
        fqMod := 103
        maxLog := 5
        twoAdicGenMax := 5
        curveB := 5
        gx := 2
        gy := 61
        fqLimbCount := 4
        limbRadix := 16
        g1ByteLen := 2
        affineWords := 18 }
    isBn := 1
    isNegSeed := 0
    xi0 := 2
    twoInv := 52
    bTwist := { c0 := 2, c1 := 102 }
    g2Gen := { x := { c0 := 85, c1 := 44 }, y := { c0 := 15, c1 := 59 }, isInf := 0 }
    twistMulByQX := { c0 := 63, c1 := 1 }
    twistMulByQY := { c0 := 12, c1 := 24 }
    g1EndoBeta := 0
    loopExp := 8
    loopBits := 4
    loopTopPow2 := 8
    frob6C1_1 := { c0 := 63, c1 := 1 }
    frob6C2_1 := { c0 := 54, c1 := 23 }
    frob6C1_2 := { c0 := 56, c1 := 0 }
    frob6C2_2 := { c0 := 46, c1 := 0 }
    frob6C1_3 := { c0 := 26, c1 := 56 }
    frob6C2_3 := { c0 := 12, c1 := 28 }
    frob12C1_1 := { c0 := 36, c1 := 93 }
    frob12C1_2 := { c0 := 57, c1 := 0 }
    frob12C1_3 := { c0 := 95, c1 := 48 }
    topLimbBound := 16 }

/-- **Genuine `< 2^56` BLS12 Circuit Pairing Curve (`x = 4, q = 727, r = 241, h₁ = 3`)**:
* Exact BLS12 family curve $E(\mathbb{F}_{727}): y^2 = x^3 + 7$, order $723 = 3 \cdot 241$
  (real non-trivial cofactor $h_1 = 3$ exercising the exact $[x^2]P = -\psi(P)$ subgroup check!),
* Exact M-type sextic twist $\xi = 13 + u$, $E': y^2 = x^3 + 7(13+u) = x^3 + (91 + 7u)$,
* `|x| = 4 = 0b100`, `q² = 528529 ≪ 2^56`,
* Preserves the exact 5-limb (22-word) BLS12-381 terminal affine ABI layout for live `ixcc-aiur --field bls12-381` + `plonk_export --bls12-381`! -/
@[circuit_inline]
def bls12381CircuitPairingParams : PairingParams :=
  { curve :=
      { frMod := 241
        fqMod := 727
        maxLog := 4
        twoAdicGenMax := 7
        curveB := 7
        gx := 45
        gy := 316
        fqLimbCount := 5
        limbRadix := 16
        g1ByteLen := 2
        affineWords := 22 }
    isBn := 0
    isNegSeed := 0
    xi0 := 13
    twoInv := 364
    bTwist := { c0 := 91, c1 := 7 }
    g2Gen := { x := { c0 := 704, c1 := 284 }, y := { c0 := 653, c1 := 5 }, isInf := 0 }
    twistMulByQX := { c0 := 287, c1 := 434 }
    twistMulByQY := { c0 := 580, c1 := 270 }
    g1EndoBeta := 281
    loopExp := 4
    loopBits := 3
    loopTopPow2 := 4
    frob6C1_1 := { c0 := 287, c1 := 434 }
    frob6C2_1 := { c0 := 155, c1 := 482 }
    frob6C1_2 := { c0 := 281, c1 := 0 }
    frob6C2_2 := { c0 := 445, c1 := 0 }
    frob6C1_3 := { c0 := 677, c1 := 545 }
    frob6C2_3 := { c0 := 637, c1 := 25 }
    frob12C1_1 := { c0 := 241, c1 := 19 }
    frob12C1_2 := { c0 := 282, c1 := 0 }
    frob12C1_3 := { c0 := 351, c1 := 269 }
    topLimbBound := 16 }

/-! ## Section 10: Production 18-Word BN254 & 22-Word BLS12-381 `PairingCheck` APIs -/

/-- **Production BN254 18-Word Affine `PairingCheck`** accepting `AffinePairBN254`
(two 9-word `4×80b` affine `G1` points), two fixed `G2` anchors `(Q0, Q1)`, and
residue witness `c ∈ Fp12*`. -/
@[circuit_noinline]
def pairingCheckAffineBN254 (p : PairingParams) (digits : BitList) (pair : AffinePairBN254)
    (Q0 Q1 : G2Point) (c : Fp12) : Nat :=
  let d0 := decodeAffineG1BN254 p pair.a
  if d0.ok == 1 then
    let d1 := decodeAffineG1BN254 p pair.b
    if d1.ok == 1 then
      let f := millerLoop2 p digits d0.point Q0 d1.point Q1
      verifyFinalExpWitness p f c
    else 0
  else 0

/-- **Zero-ROM BN254 18-Word Affine `PairingCheck`** using `millerLoop2Binary` (0 heap allocs). -/
@[circuit_noinline]
def pairingCheckAffineBinaryBN254 (p : PairingParams) (pair : AffinePairBN254)
    (Q0 Q1 : G2Point) (c : Fp12) : Nat :=
  let d0 := decodeAffineG1BN254 p pair.a
  if d0.ok == 1 then
    let d1 := decodeAffineG1BN254 p pair.b
    if d1.ok == 1 then
      let f := millerLoop2Binary p d0.point Q0 d1.point Q1
      verifyFinalExpWitness p f c
    else 0
  else 0

/-- **Production BN254 18-Word Affine `PairingCheck` (Fixed `d = 3` Residue Table)**:
verifies $f \cdot w_{\text{wIdx}} \cdot c^{q^2} = c^{6x+2} \cdot c^q \cdot c^{q^3}$
against the compile-time 3-entry table `w[0..2] ⊂ Fp6*`. -/
@[circuit_noinline]
def pairingCheckAffineTableBN254 (pair : AffinePairBN254)
    (Q0 Q1 : G2Point) (c : Fp12) (wIdx : Nat) : Nat :=
  let p := bn254PairingParams
  let d0 := decodeAffineG1BN254 p pair.a
  if d0.ok == 1 then
    let d1 := decodeAffineG1BN254 p pair.b
    if d1.ok == 1 then
      let f := millerLoop2 p bn254AteLoopDigits d0.point Q0 d1.point Q1
      verifyFinalExpTableBN254 f c wIdx
    else 0
  else 0

/-- **Production BLS12-381 22-Word Affine `PairingCheck`** accepting `AffinePairBLS12381`
(two 11-word `5×80b` affine `G1` points), two fixed `G2` anchors `(Q0, Q1)`, and
residue witness `c ∈ Fp12*`. Enforces canonical `5×80b` limb bounds, strict infinity
encoding, curve equation, prime-order `G1` subgroup membership $[x^2]P = -\psi(P)$,
optimal Ate Miller loop, and residue-witnessed final exponentiation. -/
@[circuit_noinline]
def pairingCheckAffineBLS12381 (p : PairingParams) (pair : AffinePairBLS12381)
    (Q0 Q1 : G2Point) (c : Fp12) : Nat :=
  let d0 := decodeAffineG1BLS12381 p pair.a
  if d0.ok == 1 then
    let d1 := decodeAffineG1BLS12381 p pair.b
    if d1.ok == 1 then
      let f := millerLoop2Binary p d0.point Q0 d1.point Q1
      verifyFinalExpWitness p f c
    else 0
  else 0

/-! ## Section 11: Live-Exportable Self-Contained Benchmark Entrypoints (`plonk_export`, `outputs = 0`) -/

/-- Construct an `Fp12` element from 12 flat `Nat` coordinates. -/
@[circuit_inline]
def mkFp12 (c000 c001 c010 c011 c020 c021 c100 c101 c110 c111 c120 c121 : Nat) : Fp12 :=
  { c0 := { c0 := { c0 := c000, c1 := c001 }, c1 := { c0 := c010, c1 := c011 }, c2 := { c0 := c020, c1 := c021 } }
    c1 := { c0 := { c0 := c100, c1 := c101 }, c1 := { c0 := c110, c1 := c111 }, c2 := { c0 := c120, c1 := c121 } } }

/-- Shared zero-ROM $\mathbb{F}_{q^{12}}$ arithmetic smoke kernel exercising `Fp2`, `Fp6`,
`Fp12` multiplication, general inversion (triggering `KzgWire.fqMulMod` & `fqInvMod`
guesses), and Frobenius endomorphism consistency $\pi_{q^3} = \pi_q \circ \pi_{q^2}$. -/
@[circuit_noinline]
def runFp12MulSmoke (p : PairingParams) (a0 a1 b0 b1 : Nat) : Nat :=
  let q := p.curve.fqMod
  let xi0 := p.xi0
  let argsErr := natLtErr a0 q + natLtErr a1 q + natLtErr b0 q + natLtErr b1 q
  if argsErr == 0 then
    let elA := mkFp12 a0 a1 1 2 3 4 5 6 7 8 9 10
    let elB := mkFp12 b0 b1 2 1 4 3 6 5 8 7 10 9
    if fp12Sum elB == 0 then 0
    else
      let prod := fp12Mul q xi0 elA elB
      let invB := fp12Inv q xi0 elB
      let back := fp12Mul q xi0 prod invB
      let frobA := fp12Frob3 p elA
      let frobB := fp12Frob1 p (fp12Frob2 p elA)
      if fp12Diff back elA + fp12Diff frobA frobB == 0 then 1 else 0
  else 0

/-- **Entrypoint 1 (`entryFp12MulBN254`)**: fast-compile zero-ROM BN254-field $\mathbb{F}_{q^{12}}$
mul + inv + Frobenius smoke entrypoint for live `ixcc-aiur --field bn254 --assert-ok` →
`plonk_export` (`private_outputs: 0`). Valid witness: `(2, 3, 5, 7) → 1`. -/
def entryFp12MulBN254 (a0 a1 b0 b1 : Nat) : Nat :=
  runFp12MulSmoke bn254CircuitPairingParams a0 a1 b0 b1

/-- **Entrypoint 2 (`entryFp12MulBLS12381`)**: fast-compile zero-ROM BLS12-381-field $\mathbb{F}_{q^{12}}$
mul + inv + Frobenius smoke entrypoint for live `ixcc-aiur --field bls12-381 --assert-ok` →
`plonk_export --bls12-381` (`private_outputs: 0`). Valid witness: `(2, 3, 5, 7) → 1`. -/
def entryFp12MulBLS12381 (a0 a1 b0 b1 : Nat) : Nat :=
  runFp12MulSmoke bls12381CircuitPairingParams a0 a1 b0 b1

/-- Static fixed `G2` anchor `Q0 = [51]G2` for `entryPairingCheckBN254` (non-trivial anchor). -/
@[circuit_inline]
def staticBnAnchorQ0 : G2Point :=
  { x := { c0 := 81, c1 := 25 }, y := { c0 := 85, c1 := 38 }, isInf := 0 }

/-- Static fixed `G2` anchor `Q1 = G2` for `entryPairingCheckBN254`. -/
@[circuit_inline]
def staticBnAnchorQ1 : G2Point :=
  bn254CircuitPairingParams.g2Gen

/-- Static fixed `G2` anchor `Q0 = [161]G2` for `entryPairingCheckBLS12381` (non-trivial anchor). -/
@[circuit_inline]
def staticBlsAnchorQ0 : G2Point :=
  { x := { c0 := 536, c1 := 586 }, y := { c0 := 674, c1 := 599 }, isInf := 0 }

/-- Static fixed `G2` anchor `Q1 = G2` for `entryPairingCheckBLS12381`. -/
@[circuit_inline]
def staticBlsAnchorQ1 : G2Point :=
  bls12381CircuitPairingParams.g2Gen

/-- **Entrypoint 3 (`entryPairingCheckBN254`)**: full self-contained zero-ROM BN 2-pairing
optimal Ate + residue-witnessed final exponentiation verifier taking **18 affine-limb words**
`(aX0..aX3, aY0..aY3, aInf, bX0..bX3, bY0..bY3, bInf)` + 12 `Fp12` witness coordinates
against static `G2` anchors `(staticBnAnchorQ0, staticBnAnchorQ1)`.
Compiles live through `ixcc-aiur --typed --inline-fuse --field-lower --enable-guesses
--field bn254 --entry-name PairingCheck::verify_bn254 --assert-ok` → `plonk_export` (`outputs = 0`)! -/
def entryPairingCheckBN254
    (aX0 aX1 aX2 aX3 aY0 aY1 aY2 aY3 aInf : Nat)
    (bX0 bX1 bX2 bX3 bY0 bY1 bY2 bY3 bInf : Nat)
    (c000 c001 c010 c011 c020 c021 c100 c101 c110 c111 c120 c121 : Nat) : Nat :=
  let pair : AffinePairBN254 :=
    { a := { x := { l0 := aX0, l1 := aX1, l2 := aX2, l3 := aX3 }
             y := { l0 := aY0, l1 := aY1, l2 := aY2, l3 := aY3 }
             isInf := aInf }
      b := { x := { l0 := bX0, l1 := bX1, l2 := bX2, l3 := bX3 }
             y := { l0 := bY0, l1 := bY1, l2 := bY2, l3 := bY3 }
             isInf := bInf } }
  let c := mkFp12 c000 c001 c010 c011 c020 c021 c100 c101 c110 c111 c120 c121
  pairingCheckAffineBinaryBN254 bn254CircuitPairingParams pair staticBnAnchorQ0 staticBnAnchorQ1 c

/-- **Legacy Small-Curve Benchmark (`entryPairingCheckBLS12381Toy`)**: `< 2^56` small-curve
BLS12 (`q = 727, r = 241, h₁ = 3`) 2-pairing optimal Ate + prime-order `G1` subgroup check +
residue-witnessed final exp smoke benchmark. Production real 381-bit BLS12-381 export lives in
`entryPairingCheckBLS12381` and `entryTerminalPairingBLS12381` below. -/
def entryPairingCheckBLS12381Toy
    (aX0 aX1 aX2 aX3 aX4 aY0 aY1 aY2 aY3 aY4 aInf : Nat)
    (bX0 bX1 bX2 bX3 bX4 bY0 bY1 bY2 bY3 bY4 bInf : Nat)
    (c000 c001 c010 c011 c020 c021 c100 c101 c110 c111 c120 c121 : Nat) : Nat :=
  let pair : AffinePairBLS12381 :=
    { a := { x := { l0 := aX0, l1 := aX1, l2 := aX2, l3 := aX3, l4 := aX4 }
             y := { l0 := aY0, l1 := aY1, l2 := aY2, l3 := aY3, l4 := aY4 }
             isInf := aInf }
      b := { x := { l0 := bX0, l1 := bX1, l2 := bX2, l3 := bX3, l4 := bX4 }
             y := { l0 := bY0, l1 := bY1, l2 := bY2, l3 := bY3, l4 := bY4 }
             isInf := bInf } }
  let c := mkFp12 c000 c001 c010 c011 c020 c021 c100 c101 c110 c111 c120 c121
  let p := { bls12381CircuitPairingParams with isBn := 0 }
  pairingCheckAffineBLS12381 p pair staticBlsAnchorQ0 staticBlsAnchorQ1 c

/-! ## Section 11b: Production Real 381-Bit BLS12-381 `7×55`-Bit (`< 2^56`) Terminal Pairing Export

Replaces the toy `q = 727, r = 241` circuit curve for `entryPairingCheckBLS12381` with the
**production 381-bit BLS12-381 curve (`bls12381PairingParams`)** represented in `7 × 55`-bit
non-native `Fq` limbs (`radix55 = 2^55`, `7 × 55 = 385 ≥ 381` bits, top limb `< 2^51`), so that
**every literal and every intermediate `Nat` value stays strictly `< 2^56`** (`TypedLower.natLimit`):
- Limb addition/subtraction: `(2^55 - 1) + (2^55 - 1) + 1 = 2^56 - 1 < 2^56`.
- Limb multiplication (`mul55`): splits each 55-bit limb as `x0 + 2^27 * x1` (`x0 < 2^27, x1 < 2^28`);
  every partial product is `≤ (2^28 - 1)^2 < 2^56`.
- Modular reduction (`fq7MulDivMod`): Tier-2 `@[circuit_guess]` checked by `fq7MulDivModCheck` using
  100% `< 2^56` `7×55`-bit schoolbook multiplication (`fq7MulFull`) and canonicality bounds, with
  kernel-checked zero-`sorry` soundness & completeness proofs (`fq7MulDivMod_sound`, `fq7MulDivMod_complete`).
- 64-bit BLS12-381 seed `|x| = 0xd201000000010000` is split into two `< 2^32` halves
  `bls12381XHi = 0xd2010000` and `bls12381XLo = 0x00010000` for Bowe's prime-order `G1` subgroup
  check `[x^2]P = -ψ(P)`, the 2-pairing optimal Ate Miller loop, and residue-witnessed final exp
  `conj(f) == f * c^q * c^{|x|}`.
- Pinned to the authenticated Filecoin `challenge_19` G2 SRS anchors (`bls12381G2GenL7`,
  `filecoinTauG2L7`) and bound directly to `KzgPackedPure`'s narrow-stage commitment `(A, B)`,
  `IXAUKG01` policy digest, narrow key digest, `stage ≥ 2`, and normalized root claim digest. -/

/-- `2^55` radix for 7-limb 381-bit BLS12-381 `Fq` (`2 * (2^55 - 1) + 1 = 2^56 - 1 < 2^56`). -/
@[circuit_inline]
def radix55 : Nat := 36028797018963968

/-- Low half radix `2^27` for `< 2^56` `mul55` operand split (`x = x0 + 2^27 * x1`). -/
@[circuit_inline]
def radix27 : Nat := 134217728

/-- High half bound `2^28` for `< 2^56` `mul55` operand split (`(2^28 - 1)^2 < 2^56`). -/
@[circuit_inline]
def radix28 : Nat := 268435456

/-- Exclusive upper bound `2^51` on the top (`l6`) 55-bit limb of canonical 381-bit `Fq`. -/
@[circuit_inline]
def bls12381Top55Bound : Nat := 2251799813685248

/-- Top 32 bits (`0xd2010000`) of BLS12-381 seed magnitude `|x| = 0xd201000000010000`. -/
@[circuit_inline]
def bls12381XHi : Nat := 3523280896

/-- Low 32 bits (`0x00010000`) of BLS12-381 seed magnitude `|x| = 0xd201000000010000`. -/
@[circuit_inline]
def bls12381XLo : Nat := 65536

/-- Exclusive upper bound `2^32` for canonical `u32` words. -/
@[circuit_inline]
def u32BoundL7 : Nat := 4294967296

/-- Flat unboxed `7 × 55`-bit representation of a 381-bit BLS12-381 `Fq` element (`l0 + 2^55*l1 + ...`). -/
structure FqLimb7 where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat
  l5 : Nat
  l6 : Nat
  deriving BEq, DecidableEq, Repr

/-- Flat unboxed `8 × 55`-bit intermediate result of scaling `FqLimb7` by one 55-bit limb. -/
structure FqLimb8 where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat
  l5 : Nat
  l6 : Nat
  l7 : Nat
  deriving BEq, DecidableEq, Repr

/-- Flat unboxed `14 × 55`-bit (`770`-bit) full product of two `FqLimb7` values. -/
structure FqLimb14 where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat
  l5 : Nat
  l6 : Nat
  l7 : Nat
  l8 : Nat
  l9 : Nat
  l10 : Nat
  l11 : Nat
  l12 : Nat
  l13 : Nat
  deriving BEq, DecidableEq, Repr

structure AddCarry55Out where
  lo : Nat
  carry : Nat
  deriving BEq, DecidableEq, Repr

structure SubBorrow55Out where
  lo : Nat
  borrow : Nat
  deriving BEq, DecidableEq, Repr

structure Mul55Out where
  lo : Nat
  hi : Nat
  deriving BEq, DecidableEq, Repr

structure Fq7AddOut where
  val : FqLimb7
  carry : Nat
  deriving BEq, DecidableEq, Repr

structure Fq7SubOut where
  val : FqLimb7
  borrow : Nat
  deriving BEq, DecidableEq, Repr

/-- Division-free quotient-remainder witness pair in `7 × 55`-bit limbs for `fq7MulDivMod`. -/
structure Fq7QuotRem where
  q : FqLimb7
  r : FqLimb7
  deriving BEq, DecidableEq, Repr

/-- 381-bit `Fp2` element (`c0 + c1*u`) in `7 × 55`-bit limbs. -/
structure Fp2L7 where
  c0 : FqLimb7
  c1 : FqLimb7
  deriving BEq, DecidableEq, Repr

/-- 381-bit `Fp6` element (`c0 + c1*v + c2*v^2`) in `7 × 55`-bit limbs. -/
structure Fp6L7 where
  c0 : Fp2L7
  c1 : Fp2L7
  c2 : Fp2L7
  deriving BEq, DecidableEq, Repr

/-- 381-bit `Fp12` element (`c0 + c1*w`) in `7 × 55`-bit limbs. -/
structure Fp12L7 where
  c0 : Fp6L7
  c1 : Fp6L7
  deriving BEq, DecidableEq, Repr

/-- Monomorphic accumulator pair `(acc, base)` for fixed-width LSB-to-MSB `Fp12L7` exponentiation. -/
structure Fp12L7PowState where
  acc : Fp12L7
  base : Fp12L7
  deriving BEq, DecidableEq, Repr

/-- Canonical 381-bit affine `G1` point in `7 × 55`-bit limbs (`7 + 7 + 1 = 15` `< 2^55` words). -/
structure G1PointL7 where
  x : FqLimb7
  y : FqLimb7
  isInf : Nat
  deriving BEq, DecidableEq, Repr

/-- Jacobian projective 381-bit `G1` point in `7 × 55`-bit limbs for Bowe `[x^2]P = -ψ(P)`. -/
structure G1JacL7 where
  x : FqLimb7
  y : FqLimb7
  z : FqLimb7
  deriving BEq, DecidableEq, Repr

/-- Canonical 381-bit affine `G2` point in `7 × 55`-bit limbs. -/
structure G2PointL7 where
  x : Fp2L7
  y : Fp2L7
  isInf : Nat
  deriving BEq, DecidableEq, Repr

/-- Homogeneous projective 381-bit `G2` point in `7 × 55`-bit limbs. -/
structure G2ProjL7 where
  x : Fp2L7
  y : Fp2L7
  z : Fp2L7
  deriving BEq, DecidableEq, Repr

/-- Sparse M-type twist line evaluation coefficients in `7 × 55`-bit limbs. -/
structure EllCoeffL7 where
  c0 : Fp2L7
  c1 : Fp2L7
  c2 : Fp2L7
  deriving BEq, DecidableEq, Repr

/-- Output of `g2DoubleStepL7` / `g2AddStepL7`. -/
structure EllStepL7 where
  next : G2ProjL7
  coeff : EllCoeffL7
  deriving BEq, DecidableEq, Repr

/-- Single-pair Miller step output in `7 × 55`-bit limbs. -/
structure SingleMillerOutL7 where
  f : Fp12L7
  t : G2ProjL7
  deriving BEq, DecidableEq, Repr

/-- Joint 2-pairing Miller loop state in `7 × 55`-bit limbs. -/
structure MillerStateL7 where
  f : Fp12L7
  t0 : G2ProjL7
  t1 : G2ProjL7
  deriving BEq, DecidableEq, Repr

/-- Pair of 381-bit affine `G1` points `(A, B)` in `7 × 55`-bit limbs (`30` `< 2^55` words total). -/
structure AffinePairBLS12381L7 where
  a : G1PointL7
  b : G1PointL7
  deriving BEq, DecidableEq, Repr

/-! ### 11b.1 Precomputed Real 381-Bit BLS12-381 & Filecoin `challenge_19` Constants (`< 2^55`) -/

@[circuit_inline]
def fq7Zero : FqLimb7 :=
  { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, l6 := 0 }

@[circuit_inline]
def fq7One : FqLimb7 :=
  { l0 := 1, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, l6 := 0 }

@[circuit_inline]
def fq7Four : FqLimb7 :=
  { l0 := 4, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, l6 := 0 }

/-- Exact 381-bit BLS12-381 base field prime `bls12381Fp` in `7 × 55`-bit limbs. -/
@[circuit_inline]
def bls12381Fp7 : FqLimb7 :=
  { l0 := 35747322042231467, l1 := 36025922209447795, l2 := 1084959616957103
    l3 := 7925923977987733, l4 := 16551456537884751, l5 := 23443114579904617
    l6 := 1829881462546425 }

/-- Exact `2⁻¹ mod bls12381Fp` in `7 × 55`-bit limbs (`bls12381PairingParams.twoInv`). -/
@[circuit_inline]
def bls12381TwoInv7 : FqLimb7 :=
  { l0 := 35888059530597718, l1 := 36027359614205881, l2 := 18556878317960535
    l3 := 21977360498475850, l4 := 26290126778424359, l5 := 29735955799434292
    l6 := 914940731273212 }

/-- Exact GLV endomorphism cube root `β ∈ Fq` (`bls12381PairingParams.g1EndoBeta`) in `7 × 55`-bit limbs. -/
@[circuit_inline]
def bls12381EndoBeta7 : FqLimb7 :=
  { l0 := 562949953355774, l1 := 13553422473102428, l2 := 31415118892071007
    l3 := 22654059864235337, l4 := 30651204406894710, l5 := 13070338751470
    l6 := 0 }

/-- Exact M-type sextic twist constant `b' = 4(1 + u)` for BLS12-381 in `7 × 55`-bit limbs. -/
@[circuit_inline]
def bls12381BTwistL7 : Fp2L7 :=
  { c0 := fq7Four, c1 := fq7Four }

/-- Exact IETF/EIP-2537 BLS12-381 `G1` generator in `7 × 55`-bit limbs. -/
@[circuit_inline]
def bls12381G1GenL7 : G1PointL7 :=
  { x := { l0 := 16589478066046651, l1 := 22658679592837110, l2 := 35004527604248919
           l3 := 16789302793630161, l4 := 7530538873701625, l5 := 32234187716135413
           l6 := 1684953952445941 }
    y := { l0 := 11860609209853921, l1 := 4091579406338073, l2 := 12578493816062195
           l3 := 13088963032438982, l4 := 24961455755233629, l5 := 8501508834176643
           l6 := 612415636564648 }
    isInf := 0 }

/-- Exact IETF/EIP-2537 BLS12-381 `G2` generator (`bls12381PairingParams.g2Gen`) in `7 × 55`-bit limbs. -/
@[circuit_inline]
def bls12381G2GenL7 : G2PointL7 :=
  { x :=
      { c0 := { l0 := 95420233661880, l1 := 1773856045391785, l2 := 5044075188989616
                l3 := 23082975677810779, l4 := 22805092780977487, l5 := 23121359448368568
                l6 := 161253150172098 }
        c1 := { l0 := 12522360964131710, l1 := 27624298323292107, l2 := 31369054948478259
                l3 := 20553930357265165, l4 := 32921944760061193, l5 := 30416570139545860
                l6 := 1398625365433447 } }
    y :=
      { c0 := { l0 := 5440959206139905, l1 := 5515662923731907, l2 := 10491004233861355
                l3 := 28691331721860307, l4 := 27955817036233384, l5 := 18631882631076677
                l6 := 907600843284315 }
        c1 := { l0 := 11548582681213374, l1 := 7404909498155861, l2 := 12768329608264924
                l3 := 12731371725497493, l4 := 11463081752430568, l5 := 7184576637437304
                l6 := 424072857758157 } }
    isInf := 0 }

/-- Exact Filecoin Phase 1 `challenge_19` `τ·G2` SRS anchor (`filecoin.rs::FILECOIN_TAU_G2`)
in `7 × 55`-bit limbs. -/
@[circuit_inline]
def filecoinTauG2L7 : G2PointL7 :=
  { x :=
      { c0 := { l0 := 12760420030746689, l1 := 26193221259415151, l2 := 10939832225211711
                l3 := 21443016221814219, l4 := 17489302914233842, l5 := 28552349374297296
                l6 := 354801326836161 }
        c1 := { l0 := 19117982326699425, l1 := 25450338874661983, l2 := 23467459440642854
                l3 := 25507136787877091, l4 := 166708407813114, l5 := 23853349658456232
                l6 := 1222675123729614 } }
    y :=
      { c0 := { l0 := 362230808937501, l1 := 5996854522344289, l2 := 29473399366342670
                l3 := 11915309220997445, l4 := 13574025901600694, l5 := 13395455444533011
                l6 := 303149535220685 }
        c1 := { l0 := 15101954301668966, l1 := 20276451336812048, l2 := 11679381901356298
                l3 := 35550394043625823, l4 := 7938596856678137, l5 := 4967145094860230
                l6 := 1799825316633073 } }
    isInf := 0 }

/-- Exact `bls12381PairingParams.frob6C1_1` in `7 × 55`-bit limbs. -/
@[circuit_inline]
def bls12381Frob6C1_1L7 : Fp2L7 :=
  { c0 := fq7Zero
    c1 := { l0 := 35184372088875692, l1 := 22472499736345367, l2 := 5698637743850064
            l3 := 21300661132716363, l4 := 21929049149954008, l5 := 23430044241153146
            l6 := 1829881462546425 } }

/-- Exact `bls12381PairingParams.frob6C2_1` in `7 × 55`-bit limbs. -/
@[circuit_inline]
def bls12381Frob6C2_1L7 : Fp2L7 :=
  { c0 := { l0 := 35184372088875693, l1 := 22472499736345367, l2 := 5698637743850064
            l3 := 21300661132716363, l4 := 21929049149954008, l5 := 23430044241153146
            l6 := 1829881462546425 }
    c1 := fq7Zero }

/-- Exact `bls12381PairingParams.frob12C1_1` in `7 × 55`-bit limbs. -/
@[circuit_inline]
def bls12381Frob12C1_1L7 : Fp2L7 :=
  { c0 := { l0 := 2099988056465336, l1 := 20964146866715418, l2 := 26479447919286778
            l3 := 28687334188327454, l4 := 18245231482781651, l5 := 21665078698214405
            l6 := 1760545476751041 }
    c1 := { l0 := 33647333985766131, l1 := 15061775342732377, l2 := 10634308716634293
            l3 := 15267386808624246, l4 := 34335022074067067, l5 := 1778035881690211
            l6 := 69335985795384 } }

/-! ### 11b.2 Specification Codecs (`FqLimb7 ↔ Nat`, `Fp{2,6,12}L7 ↔ Fp{2,6,12}`, `G{1,2}L7 ↔ G{1,2}`) -/

/-- Kept out of line so `ixcc-aiur --front-noinline` does not fold `ofFqLimb7 bls12381Fp7`
(inside the `fq7MulDivMod` guess body) into a 381-bit literal, which typed lowering refuses. -/
@[circuit_noinline]
def ofFqLimb7 (a : FqLimb7) : Nat :=
  a.l0 + radix55 * (a.l1 + radix55 * (a.l2 + radix55 * (a.l3 + radix55 *
    (a.l4 + radix55 * (a.l5 + radix55 * a.l6)))))

def toFqLimb7 (v : Nat) : FqLimb7 :=
  let q1 := v / radix55
  let q2 := q1 / radix55
  let q3 := q2 / radix55
  let q4 := q3 / radix55
  let q5 := q4 / radix55
  let q6 := q5 / radix55
  { l0 := v % radix55
    l1 := q1 % radix55
    l2 := q2 % radix55
    l3 := q3 % radix55
    l4 := q4 % radix55
    l5 := q5 % radix55
    l6 := q6 % radix55 }

def ofFqLimb8 (a : FqLimb8) : Nat :=
  a.l0 + radix55 * (a.l1 + radix55 * (a.l2 + radix55 * (a.l3 + radix55 *
    (a.l4 + radix55 * (a.l5 + radix55 * (a.l6 + radix55 * a.l7))))))

def ofFqLimb14 (a : FqLimb14) : Nat :=
  a.l0 + radix55 * (a.l1 + radix55 * (a.l2 + radix55 * (a.l3 + radix55 *
    (a.l4 + radix55 * (a.l5 + radix55 * (a.l6 + radix55 * (a.l7 + radix55 *
    (a.l8 + radix55 * (a.l9 + radix55 * (a.l10 + radix55 * (a.l11 + radix55 *
    (a.l12 + radix55 * a.l13))))))))))))

def ofFp2L7 (a : Fp2L7) : Fp2 :=
  { c0 := ofFqLimb7 a.c0, c1 := ofFqLimb7 a.c1 }

def toFp2L7 (a : Fp2) : Fp2L7 :=
  { c0 := toFqLimb7 a.c0, c1 := toFqLimb7 a.c1 }

def ofFp6L7 (a : Fp6L7) : Fp6 :=
  { c0 := ofFp2L7 a.c0, c1 := ofFp2L7 a.c1, c2 := ofFp2L7 a.c2 }

def toFp6L7 (a : Fp6) : Fp6L7 :=
  { c0 := toFp2L7 a.c0, c1 := toFp2L7 a.c1, c2 := toFp2L7 a.c2 }

def ofFp12L7 (a : Fp12L7) : Fp12 :=
  { c0 := ofFp6L7 a.c0, c1 := ofFp6L7 a.c1 }

def toFp12L7 (a : Fp12) : Fp12L7 :=
  { c0 := toFp6L7 a.c0, c1 := toFp6L7 a.c1 }

def ofG1L7 (P : G1PointL7) : G1Point :=
  { x := ofFqLimb7 P.x, y := ofFqLimb7 P.y, isInf := P.isInf }

def toG1L7 (P : G1Point) : G1PointL7 :=
  { x := toFqLimb7 P.x, y := toFqLimb7 P.y, isInf := P.isInf }

def ofG1JacL7 (R : G1JacL7) : G1Jac :=
  { x := ofFqLimb7 R.x, y := ofFqLimb7 R.y, z := ofFqLimb7 R.z }

def ofG2L7 (Q : G2PointL7) : G2Point :=
  { x := ofFp2L7 Q.x, y := ofFp2L7 Q.y, isInf := Q.isInf }

def toG2L7 (Q : G2Point) : G2PointL7 :=
  { x := toFp2L7 Q.x, y := toFp2L7 Q.y, isInf := Q.isInf }

def ofG2ProjL7 (R : G2ProjL7) : G2Proj :=
  { x := ofFp2L7 R.x, y := ofFp2L7 R.y, z := ofFp2L7 R.z }

def ofEllCoeffL7 (c : EllCoeffL7) : EllCoeff :=
  { c0 := ofFp2L7 c.c0, c1 := ofFp2L7 c.c1, c2 := ofFp2L7 c.c2 }

/-! ### 11b.3 Core `< 2^56` `FqLimb7` Arithmetic & Tier-2 `@[circuit_guess]` `fq7MulDivMod` -/

/-- Check all 7 limbs of `a` satisfy `l0..l5 < 2^55` and `l6 < 2^51` (100% `< 2^56`, zero multi-limb sums). -/
@[circuit_noinline]
def fq7LimbsBounded (a : FqLimb7) : Bool :=
  if a.l0 < radix55 then
    if a.l1 < radix55 then
      if a.l2 < radix55 then
        if a.l3 < radix55 then
          if a.l4 < radix55 then
            if a.l5 < radix55 then
              if a.l6 < bls12381Top55Bound then true else false
            else false
          else false
        else false
      else false
    else false
  else false

/-- Strict lexicographic `<` on `7 × 55`-bit limbs (MSB `l6` down to LSB `l0`). -/
@[circuit_noinline]
def fq7Lt (a b : FqLimb7) : Bool :=
  if a.l6 < b.l6 then true
  else if b.l6 < a.l6 then false
  else if a.l5 < b.l5 then true
  else if b.l5 < a.l5 then false
  else if a.l4 < b.l4 then true
  else if b.l4 < a.l4 then false
  else if a.l3 < b.l3 then true
  else if b.l3 < a.l3 then false
  else if a.l2 < b.l2 then true
  else if b.l2 < a.l2 then false
  else if a.l1 < b.l1 then true
  else if b.l1 < a.l1 then false
  else if a.l0 < b.l0 then true else false

/-- Canonical 381-bit BLS12-381 `Fq` check: `l0..l5 < 2^55`, `l6 < 2^51`, and `ofFqLimb7 a < bls12381Fp`. -/
@[circuit_noinline]
def fq7Canonical (a : FqLimb7) : Bool :=
  if fq7LimbsBounded a then fq7Lt a bls12381Fp7 else false

/-- Branch-clean zero check on `FqLimb7` (avoids summing 7 `< 2^55` limbs above `2^56`). -/
@[circuit_noinline]
def fq7IsZero (a : FqLimb7) : Bool :=
  if a.l0 == 0 then
    if a.l1 == 0 then
      if a.l2 == 0 then
        if a.l3 == 0 then
          if a.l4 == 0 then
            if a.l5 == 0 then a.l6 == 0 else false
          else false
        else false
      else false
    else false
  else false

/-- Exact structural equality on `FqLimb7` (avoids summing 7 `< 2^55` diffs above `2^56`). -/
@[circuit_noinline]
def fq7Eq (a b : FqLimb7) : Bool :=
  if a.l0 == b.l0 then
    if a.l1 == b.l1 then
      if a.l2 == b.l2 then
        if a.l3 == b.l3 then
          if a.l4 == b.l4 then
            if a.l5 == b.l5 then a.l6 == b.l6 else false
          else false
        else false
      else false
    else false
  else false

/-- Exact structural equality on `FqLimb14`. -/
@[circuit_noinline]
def fq14Eq (a b : FqLimb14) : Bool :=
  if a.l0 == b.l0 then
    if a.l1 == b.l1 then
      if a.l2 == b.l2 then
        if a.l3 == b.l3 then
          if a.l4 == b.l4 then
            if a.l5 == b.l5 then
              if a.l6 == b.l6 then
                if a.l7 == b.l7 then
                  if a.l8 == b.l8 then
                    if a.l9 == b.l9 then
                      if a.l10 == b.l10 then
                        if a.l11 == b.l11 then
                          if a.l12 == b.l12 then a.l13 == b.l13 else false
                        else false
                      else false
                    else false
                  else false
                else false
              else false
            else false
          else false
        else false
      else false
    else false
  else false

/-- Single 55-bit add-with-carry: for `x, y < 2^55, cin ≤ 1`, `s ≤ 2^56 - 1 < 2^56`.
Branch-free (`s % 2^55`, `s / 2^55`): with an `if` here, every carry in a chain duplicated
the rest of the chain after inlining, so the 14-limb `fq7Add14` lowered to about 2^14 code
paths and `ixcc-aiur` ran out of memory. -/
@[circuit_inline]
def addCarry55 (x y cin : Nat) : AddCarry55Out :=
  let s := x + y + cin
  { lo := s % radix55, carry := s / radix55 }

/-- Single 55-bit sub-with-borrow: for `x, y < 2^55, bin ≤ 1`, `x + 2^55 ≤ 2^56 - 1 < 2^56`.
Branch-free for the same reason as `addCarry55`: `t = x + 2^55 - (y + bin)`, so
`borrow = 1 - t / 2^55` and `lo = t % 2^55`. -/
@[circuit_inline]
def subBorrow55 (x y bin : Nat) : SubBorrow55Out :=
  let t := x + radix55 - (y + bin)
  { lo := t % radix55, borrow := 1 - t / radix55 }

/-- Raw 7-limb addition with carry out. -/
@[circuit_noinline]
def fq7AddRaw (a b : FqLimb7) : Fq7AddOut :=
  let c0 := addCarry55 a.l0 b.l0 0
  let c1 := addCarry55 a.l1 b.l1 c0.carry
  let c2 := addCarry55 a.l2 b.l2 c1.carry
  let c3 := addCarry55 a.l3 b.l3 c2.carry
  let c4 := addCarry55 a.l4 b.l4 c3.carry
  let c5 := addCarry55 a.l5 b.l5 c4.carry
  let c6 := addCarry55 a.l6 b.l6 c5.carry
  { val := { l0 := c0.lo, l1 := c1.lo, l2 := c2.lo, l3 := c3.lo
             l4 := c4.lo, l5 := c5.lo, l6 := c6.lo }
    carry := c6.carry }

/-- Raw 7-limb subtraction with borrow out. -/
@[circuit_noinline]
def fq7SubRaw (a b : FqLimb7) : Fq7SubOut :=
  let c0 := subBorrow55 a.l0 b.l0 0
  let c1 := subBorrow55 a.l1 b.l1 c0.borrow
  let c2 := subBorrow55 a.l2 b.l2 c1.borrow
  let c3 := subBorrow55 a.l3 b.l3 c2.borrow
  let c4 := subBorrow55 a.l4 b.l4 c3.borrow
  let c5 := subBorrow55 a.l5 b.l5 c4.borrow
  let c6 := subBorrow55 a.l6 b.l6 c5.borrow
  { val := { l0 := c0.lo, l1 := c1.lo, l2 := c2.lo, l3 := c3.lo
             l4 := c4.lo, l5 := c5.lo, l6 := c6.lo }
    borrow := c6.borrow }

/-- Exact 381-bit modular addition `(a + b) mod bls12381Fp` in `7 × 55`-bit limbs (`< 2^56`). -/
@[circuit_noinline]
def fq7Add (a b : FqLimb7) : FqLimb7 :=
  let raw := fq7AddRaw a b
  if fq7Lt raw.val bls12381Fp7 then raw.val
  else (fq7SubRaw raw.val bls12381Fp7).val

/-- Exact 381-bit modular subtraction `(a - b) mod bls12381Fp` in `7 × 55`-bit limbs (`< 2^56`). -/
@[circuit_noinline]
def fq7Sub (a b : FqLimb7) : FqLimb7 :=
  if fq7Lt a b then
    let ap := fq7AddRaw a bls12381Fp7
    (fq7SubRaw ap.val b).val
  else
    (fq7SubRaw a b).val

/-- Exact 381-bit modular negation `(-a) mod bls12381Fp` in `7 × 55`-bit limbs (`< 2^56`). -/
@[circuit_noinline]
def fq7Neg (a : FqLimb7) : FqLimb7 :=
  if fq7IsZero a then fq7Zero
  else (fq7SubRaw bls12381Fp7 a).val

/-- Exact `55 × 55 → 110`-bit product `(lo, hi)` using ONLY `< 2^56` arithmetic:
splits `x = x0 + 2^27 * x1`, `y = y0 + 2^27 * y1` with `x0, y0 < 2^27` and `x1, y1 < 2^28`,
so every product is `≤ (2^28 - 1)^2 < 2^56`, `lo < 2^55`, and `hi ≤ 2^55 - 2`. -/
@[circuit_noinline]
def mul55 (x y : Nat) : Mul55Out :=
  let x0 := x % radix27
  let x1 := x / radix27
  let y0 := y % radix27
  let y1 := y / radix27
  let p00 := x0 * y0
  let p01 := x0 * y1
  let p10 := x1 * y0
  let p11 := x1 * y1
  let mid := (p00 / radix27) + (p01 % radix28) + (p10 % radix28) + radix27 * (p11 % 2)
  let lo := (p00 % radix27) + radix27 * (mid % radix28)
  let hi := (p11 / 2) + (p01 / radix28) + (p10 / radix28) + (mid / radix28)
  { lo, hi }

/-- Exact 7-limb × 1-limb product `a * s` producing 8 `< 2^55` limbs (100% `< 2^56`). -/
@[circuit_noinline]
def fq7Scale (a : FqLimb7) (s : Nat) : FqLimb8 :=
  let m0 := mul55 a.l0 s
  let m1 := mul55 a.l1 s
  let m2 := mul55 a.l2 s
  let m3 := mul55 a.l3 s
  let m4 := mul55 a.l4 s
  let m5 := mul55 a.l5 s
  let m6 := mul55 a.l6 s
  let c1 := addCarry55 m1.lo m0.hi 0
  let c2 := addCarry55 m2.lo m1.hi c1.carry
  let c3 := addCarry55 m3.lo m2.hi c2.carry
  let c4 := addCarry55 m4.lo m3.hi c3.carry
  let c5 := addCarry55 m5.lo m4.hi c4.carry
  let c6 := addCarry55 m6.lo m5.hi c5.carry
  { l0 := m0.lo, l1 := c1.lo, l2 := c2.lo, l3 := c3.lo
    l4 := c4.lo, l5 := c5.lo, l6 := c6.lo, l7 := m6.hi + c6.carry }

@[circuit_inline]
def fq8At0 (x : FqLimb8) : FqLimb14 :=
  { l0 := x.l0, l1 := x.l1, l2 := x.l2, l3 := x.l3, l4 := x.l4, l5 := x.l5, l6 := x.l6, l7 := x.l7
    l8 := 0, l9 := 0, l10 := 0, l11 := 0, l12 := 0, l13 := 0 }

@[circuit_inline]
def fq8At1 (x : FqLimb8) : FqLimb14 :=
  { l0 := 0, l1 := x.l0, l2 := x.l1, l3 := x.l2, l4 := x.l3, l5 := x.l4, l6 := x.l5, l7 := x.l6
    l8 := x.l7, l9 := 0, l10 := 0, l11 := 0, l12 := 0, l13 := 0 }

@[circuit_inline]
def fq8At2 (x : FqLimb8) : FqLimb14 :=
  { l0 := 0, l1 := 0, l2 := x.l0, l3 := x.l1, l4 := x.l2, l5 := x.l3, l6 := x.l4, l7 := x.l5
    l8 := x.l6, l9 := x.l7, l10 := 0, l11 := 0, l12 := 0, l13 := 0 }

@[circuit_inline]
def fq8At3 (x : FqLimb8) : FqLimb14 :=
  { l0 := 0, l1 := 0, l2 := 0, l3 := x.l0, l4 := x.l1, l5 := x.l2, l6 := x.l3, l7 := x.l4
    l8 := x.l5, l9 := x.l6, l10 := x.l7, l11 := 0, l12 := 0, l13 := 0 }

@[circuit_inline]
def fq8At4 (x : FqLimb8) : FqLimb14 :=
  { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := x.l0, l5 := x.l1, l6 := x.l2, l7 := x.l3
    l8 := x.l4, l9 := x.l5, l10 := x.l6, l11 := x.l7, l12 := 0, l13 := 0 }

@[circuit_inline]
def fq8At5 (x : FqLimb8) : FqLimb14 :=
  { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := x.l0, l6 := x.l1, l7 := x.l2
    l8 := x.l3, l9 := x.l4, l10 := x.l5, l11 := x.l6, l12 := x.l7, l13 := 0 }

@[circuit_inline]
def fq8At6 (x : FqLimb8) : FqLimb14 :=
  { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, l6 := x.l0, l7 := x.l1
    l8 := x.l2, l9 := x.l3, l10 := x.l4, l11 := x.l5, l12 := x.l6, l13 := x.l7 }

@[circuit_inline]
def fq7Extend14 (x : FqLimb7) : FqLimb14 :=
  { l0 := x.l0, l1 := x.l1, l2 := x.l2, l3 := x.l3, l4 := x.l4, l5 := x.l5, l6 := x.l6
    l7 := 0, l8 := 0, l9 := 0, l10 := 0, l11 := 0, l12 := 0, l13 := 0 }

/-- 14-limb ripple-carry addition (`< 2^56`, exact whenever sum `< 2^770`). -/
@[circuit_noinline]
def fq7Add14 (x y : FqLimb14) : FqLimb14 :=
  let c0 := addCarry55 x.l0 y.l0 0
  let c1 := addCarry55 x.l1 y.l1 c0.carry
  let c2 := addCarry55 x.l2 y.l2 c1.carry
  let c3 := addCarry55 x.l3 y.l3 c2.carry
  let c4 := addCarry55 x.l4 y.l4 c3.carry
  let c5 := addCarry55 x.l5 y.l5 c4.carry
  let c6 := addCarry55 x.l6 y.l6 c5.carry
  let c7 := addCarry55 x.l7 y.l7 c6.carry
  let c8 := addCarry55 x.l8 y.l8 c7.carry
  let c9 := addCarry55 x.l9 y.l9 c8.carry
  let c10 := addCarry55 x.l10 y.l10 c9.carry
  let c11 := addCarry55 x.l11 y.l11 c10.carry
  let c12 := addCarry55 x.l12 y.l12 c11.carry
  let c13 := addCarry55 x.l13 y.l13 c12.carry
  { l0 := c0.lo, l1 := c1.lo, l2 := c2.lo, l3 := c3.lo, l4 := c4.lo, l5 := c5.lo, l6 := c6.lo
    l7 := c7.lo, l8 := c8.lo, l9 := c9.lo, l10 := c10.lo, l11 := c11.lo, l12 := c12.lo, l13 := c13.lo }

/-- Exact 100% `< 2^56` `7×55`-bit schoolbook product `a * b` in `14 × 55`-bit limbs. -/
@[circuit_noinline]
def fq7MulFull (a b : FqLimb7) : FqLimb14 :=
  fq7Add14 (fq7Add14 (fq7Add14 (fq7Add14 (fq7Add14 (fq7Add14
    (fq8At0 (fq7Scale a b.l0))
    (fq8At1 (fq7Scale a b.l1)))
    (fq8At2 (fq7Scale a b.l2)))
    (fq8At3 (fq7Scale a b.l3)))
    (fq8At4 (fq7Scale a b.l4)))
    (fq8At5 (fq7Scale a b.l5)))
    (fq8At6 (fq7Scale a b.l6))

/-- **Tier-2 `@[circuit_guess]` 381-bit `FqLimb7` Modular Multiplication Witness (`fq7MulDivMod`)**:
computes `{ q := (a * b) / bls12381Fp, r := (a * b) % bls12381Fp }` in `7 × 55`-bit limbs for
canonical inputs (and `(0, 0)` otherwise). Replaced during circuit compilation by a prover witness
verified via the 100% `< 2^56` division-free checker `fq7MulDivModCheck`. -/
@[circuit_noinline]
def fq7MulDivMod (a b : FqLimb7) : Fq7QuotRem :=
  if fq7Canonical a then
    if fq7Canonical b then
      -- The modulus is rebuilt from its limbs: a 381-bit literal (>= 2^56) cannot be lowered.
      let prod := ofFqLimb7 a * ofFqLimb7 b
      let p := ofFqLimb7 bls12381Fp7
      { q := toFqLimb7 (prod / p), r := toFqLimb7 (prod % p) }
    else { q := fq7Zero, r := fq7Zero }
  else { q := fq7Zero, r := fq7Zero }

/-- 100% `< 2^56` division-free checker for `fq7MulDivMod`: verifies canonical `qr.q, qr.r < bls12381Fp`
and exact `14 × 55`-bit identity `a * b == qr.q * bls12381Fp + qr.r`. -/
@[circuit_noinline]
def fq7MulDivModCheck (a b : FqLimb7) (qr : Fq7QuotRem) : Bool :=
  if fq7Canonical a then
    if fq7Canonical b then
      if fq7Canonical qr.q then
        if fq7Canonical qr.r then
          let lhs := fq7MulFull a b
          let rhs := fq7Add14 (fq7MulFull qr.q bls12381Fp7) (fq7Extend14 qr.r)
          fq14Eq lhs rhs
        else false
      else false
    else if fq7Eq qr.q fq7Zero then fq7Eq qr.r fq7Zero else false
  else if fq7Eq qr.q fq7Zero then fq7Eq qr.r fq7Zero else false

/-! #### Core-Lean Soundness & Completeness Proofs for `fq7MulDivMod` (Zero Mathlib, Zero `sorry`) -/

private theorem ofFqLimb7_bls12381Fp7 : ofFqLimb7 bls12381Fp7 = bls12381Fp := by decide

private theorem bls12381Fp_pos : 0 < bls12381Fp := by decide

private theorem bls12381Fp_lt_pow7 : bls12381Fp < radix55 ^ 7 := by decide

private theorem bls12381Fp_sq_add_lt_pow14 :
    bls12381Fp * bls12381Fp + bls12381Fp < radix55 ^ 14 := by decide

private theorem fq7Canonical_bls12381Fp7_limbs :
    bls12381Fp7.l0 < radix55 ∧ bls12381Fp7.l1 < radix55 ∧ bls12381Fp7.l2 < radix55 ∧
    bls12381Fp7.l3 < radix55 ∧ bls12381Fp7.l4 < radix55 ∧ bls12381Fp7.l5 < radix55 ∧
    bls12381Fp7.l6 < bls12381Top55Bound := by decide

/-! The proofs from here to `fq7MulDivMod_complete` avoid `omega` and `generalize`.
`ixcc-aiur --enable-guesses` reads the whole proof closure of the `fq7MulDivMod` guess, and
`omega` certificates plus `generalize` motives had made that closure about 15.6M expression
nodes when fully expanded (versus about 0.6M for `KzgWire.fqMulDivMod`); its front end ran
out of memory. Each step below is a short rewrite or a small helper lemma. -/

private theorem limb_step_inj {R a b x y : Nat} (ha : a < R) (hb : b < R)
    (h : a + R * x = b + R * y) : a = b ∧ x = y := by
  have hR : 0 < R := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have hmod : (a + R * x) % R = (b + R * y) % R := congrArg (· % R) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  rw [hmod] at h
  exact ⟨hmod, Nat.eq_of_mul_eq_mul_left hR (Nat.add_left_cancel h)⟩

/-- Four Horner limbs at once (kept as its own declaration so every proof record stays within
IxCC's consumer budget: expression depth 256, at most 4,096 shared subterms). -/
private theorem horner4_inj {R a0 a1 a2 a3 b0 b1 b2 b3 x y : Nat}
    (ha0 : a0 < R) (ha1 : a1 < R) (ha2 : a2 < R) (ha3 : a3 < R)
    (hb0 : b0 < R) (hb1 : b1 < R) (hb2 : b2 < R) (hb3 : b3 < R)
    (h : a0 + R * (a1 + R * (a2 + R * (a3 + R * x))) =
      b0 + R * (b1 + R * (b2 + R * (b3 + R * y)))) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ x = y :=
  have s0 := limb_step_inj ha0 hb0 h
  have s1 := limb_step_inj ha1 hb1 s0.2
  have s2 := limb_step_inj ha2 hb2 s1.2
  have s3 := limb_step_inj ha3 hb3 s2.2
  ⟨s0.1, s1.1, s2.1, s3.1, s3.2⟩

theorem ofFqLimb7_inj {a b : FqLimb7}
    (ha0 : a.l0 < radix55) (ha1 : a.l1 < radix55) (ha2 : a.l2 < radix55)
    (ha3 : a.l3 < radix55) (ha4 : a.l4 < radix55) (ha5 : a.l5 < radix55)
    (hb0 : b.l0 < radix55) (hb1 : b.l1 < radix55) (hb2 : b.l2 < radix55)
    (hb3 : b.l3 < radix55) (hb4 : b.l4 < radix55) (hb5 : b.l5 < radix55)
    (h : ofFqLimb7 a = ofFqLimb7 b) : a = b := by
  cases a; cases b
  unfold ofFqLimb7 at h
  dsimp only at ha0 ha1 ha2 ha3 ha4 ha5 hb0 hb1 hb2 hb3 hb4 hb5 h
  have c0 := horner4_inj ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 h
  have c1 := limb_step_inj ha4 hb4 c0.2.2.2.2
  have c2 := limb_step_inj ha5 hb5 c1.2
  rw [FqLimb7.mk.injEq]
  exact ⟨c0.1, c0.2.1, c0.2.2.1, c0.2.2.2.1, c1.1, c2.1, c2.2⟩

private structure Fq14Bounded (x : FqLimb14) : Prop where
  b0 : x.l0 < radix55
  b1 : x.l1 < radix55
  b2 : x.l2 < radix55
  b3 : x.l3 < radix55
  b4 : x.l4 < radix55
  b5 : x.l5 < radix55
  b6 : x.l6 < radix55
  b7 : x.l7 < radix55
  b8 : x.l8 < radix55
  b9 : x.l9 < radix55
  b10 : x.l10 < radix55
  b11 : x.l11 < radix55
  b12 : x.l12 < radix55
  b13 : x.l13 < radix55

private theorem ofFqLimb14_inj {a b : FqLimb14}
    (ha : Fq14Bounded a) (hb : Fq14Bounded b)
    (h : ofFqLimb14 a = ofFqLimb14 b) : a = b := by
  cases a; cases b
  unfold ofFqLimb14 at h
  dsimp only at h
  have c0 := horner4_inj ha.b0 ha.b1 ha.b2 ha.b3 hb.b0 hb.b1 hb.b2 hb.b3 h
  have c1 := horner4_inj ha.b4 ha.b5 ha.b6 ha.b7 hb.b4 hb.b5 hb.b6 hb.b7 c0.2.2.2.2
  have c2 := horner4_inj ha.b8 ha.b9 ha.b10 ha.b11 hb.b8 hb.b9 hb.b10 hb.b11 c1.2.2.2.2
  have c3 := limb_step_inj ha.b12 hb.b12 c2.2.2.2.2
  rw [FqLimb14.mk.injEq]
  exact ⟨c0.1, c0.2.1, c0.2.2.1, c0.2.2.2.1, c1.1, c1.2.1, c1.2.2.1, c1.2.2.2.1,
    c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1, c3.1, c3.2⟩

theorem fq7Eq_iff (a b : FqLimb7) : fq7Eq a b = true ↔ a = b := by
  cases a; cases b
  unfold fq7Eq
  simp only [beq_iff_eq, FqLimb7.mk.injEq]
  constructor
  · intro h
    repeat (split at h <;> try contradiction)
    simp_all
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp

private theorem ite_beq_true {a b : Nat} {r : Bool} {P : Prop} (hr : r = true ↔ P) :
    (if (a == b) = true then r else false) = true ↔ (a = b ∧ P) := by
  by_cases h : a = b
  · simp only [h, beq_self_eq_true, ↓reduceIte, hr, true_and]
  · have hf : (a == b) = false := by simp only [beq_eq_false_iff_ne]; exact h
    simp only [hf, Bool.false_eq_true, ↓reduceIte, h, false_and]

private theorem fq14Eq_iff (a b : FqLimb14) : fq14Eq a b = true ↔ a = b := by
  cases a; cases b
  unfold fq14Eq
  rw [FqLimb14.mk.injEq]
  exact ite_beq_true (ite_beq_true (ite_beq_true (ite_beq_true (ite_beq_true (ite_beq_true
    (ite_beq_true (ite_beq_true (ite_beq_true (ite_beq_true (ite_beq_true (ite_beq_true
    (ite_beq_true beq_iff_eq))))))))))))

theorem fq7LimbsBounded_iff (a : FqLimb7) :
    fq7LimbsBounded a = true ↔
      a.l0 < radix55 ∧ a.l1 < radix55 ∧ a.l2 < radix55 ∧ a.l3 < radix55 ∧
      a.l4 < radix55 ∧ a.l5 < radix55 ∧ a.l6 < bls12381Top55Bound := by
  unfold fq7LimbsBounded
  constructor
  · intro h
    repeat (split at h <;> try contradiction)
    exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩
    simp [h0, h1, h2, h3, h4, h5, h6]

private theorem limb_step_eq_iff {R a b x y : Nat} (ha : a < R) (hb : b < R) :
    (a + R * x = b + R * y) ↔ (a = b ∧ x = y) :=
  ⟨limb_step_inj ha hb, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

/-- `a0 + R * x < R * (x + 1)` for a digit `a0 < R`. -/
private theorem digit_add_lt_succ {R a0 x : Nat} (ha : a0 < R) : a0 + R * x < R * (x + 1) := by
  rw [Nat.mul_succ, Nat.add_comm (R * x) R]
  exact Nat.add_lt_add_right ha (R * x)

/-- `a0 + R * x < R * y ≤ b0 + R * y` whenever `x < y`. -/
private theorem horner_lt_of_lt {R a0 b0 x y : Nat} (ha : a0 < R) (h : x < y) :
    a0 + R * x < b0 + R * y :=
  Nat.lt_of_lt_of_le (digit_add_lt_succ ha)
    (Nat.le_trans (Nat.mul_le_mul_left R h) (Nat.le_add_left (R * y) b0))

private theorem horner_lt_step {R a0 b0 ar br : Nat} (ha : a0 < R) (hb : b0 < R) :
    (a0 + R * ar < b0 + R * br) ↔ (ar < br ∨ (ar = br ∧ a0 < b0)) := by
  constructor
  · intro h
    by_cases hlt : ar < br
    · exact Or.inl hlt
    · by_cases hgt : br < ar
      · exact absurd h (Nat.lt_asymm (horner_lt_of_lt hb hgt))
      · have heq : ar = br := Nat.le_antisymm (Nat.le_of_not_lt hgt) (Nat.le_of_not_lt hlt)
        subst heq
        exact Or.inr ⟨rfl, Nat.lt_of_add_lt_add_right h⟩
  · intro h
    rcases h with hlt | ⟨heq, h0⟩
    · exact horner_lt_of_lt ha hlt
    · subst heq; exact Nat.add_lt_add_right h0 _

private theorem lex_step {a b : Nat} {r : Bool} {P : Prop}
    (hr : r = true ↔ P) :
    (if a < b then true else if b < a then false else r) = true ↔ (a < b ∨ (a = b ∧ P)) := by
  by_cases h1 : a < b
  · simp [h1]
  · by_cases h2 : b < a
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, false_iff]
      rintro (h | ⟨h, _⟩)
      · exact h.elim
      · subst h; exact Nat.lt_irrefl _ h2
    · have heq : a = b := Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h1)
      subst heq
      simp [hr]

private theorem lex_cons {R a0 b0 ar br : Nat} {P : Prop}
    (ha : a0 < R) (hb : b0 < R) :
    (a0 + R * ar < b0 + R * br ∨ (a0 + R * ar = b0 + R * br ∧ P)) ↔
    (ar < br ∨ (ar = br ∧ (a0 < b0 ∨ (a0 = b0 ∧ P)))) := by
  rw [horner_lt_step ha hb, limb_step_eq_iff ha hb]
  constructor
  · rintro ((h | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · exact Or.inr ⟨h2, Or.inr ⟨h1, h3⟩⟩
  · rintro (h | ⟨h1, (h2 | ⟨h2, h3⟩)⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr ⟨⟨h2, h1⟩, h3⟩

theorem fq7Lt_iff_ofFqLimb7 {a b : FqLimb7}
    (ha0 : a.l0 < radix55) (ha1 : a.l1 < radix55) (ha2 : a.l2 < radix55)
    (ha3 : a.l3 < radix55) (ha4 : a.l4 < radix55) (ha5 : a.l5 < radix55)
    (hb0 : b.l0 < radix55) (hb1 : b.l1 < radix55) (hb2 : b.l2 < radix55)
    (hb3 : b.l3 < radix55) (hb4 : b.l4 < radix55) (hb5 : b.l5 < radix55) :
    fq7Lt a b = true ↔ ofFqLimb7 a < ofFqLimb7 b := by
  unfold fq7Lt ofFqLimb7
  rw [horner_lt_step ha0 hb0, lex_cons ha1 hb1, lex_cons ha2 hb2,
      lex_cons ha3 hb3, lex_cons ha4 hb4, lex_cons ha5 hb5]
  exact lex_step (lex_step (lex_step (lex_step (lex_step (lex_step
    (by by_cases h : a.l0 < b.l0 <;> simp [h]))))))

theorem fq7Canonical_iff (a : FqLimb7) :
    fq7Canonical a = true ↔
      a.l0 < radix55 ∧ a.l1 < radix55 ∧ a.l2 < radix55 ∧ a.l3 < radix55 ∧
      a.l4 < radix55 ∧ a.l5 < radix55 ∧ a.l6 < bls12381Top55Bound ∧
      ofFqLimb7 a < bls12381Fp := by
  unfold fq7Canonical
  by_cases hb : fq7LimbsBounded a = true
  · simp only [hb, ↓reduceIte]
    have hbl := (fq7LimbsBounded_iff a).mp hb
    have hfp := fq7Canonical_bls12381Fp7_limbs
    rw [fq7Lt_iff_ofFqLimb7 hbl.1 hbl.2.1 hbl.2.2.1 hbl.2.2.2.1 hbl.2.2.2.2.1 hbl.2.2.2.2.2.1
      hfp.1 hfp.2.1 hfp.2.2.1 hfp.2.2.2.1 hfp.2.2.2.2.1 hfp.2.2.2.2.2.1, ofFqLimb7_bls12381Fp7]
    exact ⟨fun hlt => ⟨hbl.1, hbl.2.1, hbl.2.2.1, hbl.2.2.2.1, hbl.2.2.2.2.1, hbl.2.2.2.2.2.1,
      hbl.2.2.2.2.2.2, hlt⟩, fun h => h.2.2.2.2.2.2.2⟩
  · have hbf : fq7LimbsBounded a = false := by cases h : fq7LimbsBounded a <;> simp_all
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h; cases h
    · intro h
      have := (fq7LimbsBounded_iff a).mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
      rw [this] at hbf; cases hbf

theorem ofFqLimb7_toFqLimb7 {v : Nat} (hv : v < radix55 ^ 7) :
    ofFqLimb7 (toFqLimb7 v) = v := by
  unfold ofFqLimb7 toFqLimb7
  dsimp only
  have hq6 : v / radix55 / radix55 / radix55 / radix55 / radix55 / radix55 < radix55 := by
    have hdiv : v / radix55 / radix55 / radix55 / radix55 / radix55 / radix55 = v / radix55 ^ 6 := by
      simp only [Nat.div_div_eq_div_mul]
      have : radix55 * radix55 * radix55 * radix55 * radix55 * radix55 = radix55 ^ 6 := by decide
      rw [this]
    rw [hdiv]
    have hpow : radix55 ^ 7 = radix55 ^ 6 * radix55 := by decide
    rw [hpow] at hv
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)
  rw [Nat.mod_eq_of_lt hq6]
  have hstep : ∀ n : Nat, n % radix55 + radix55 * (n / radix55) = n := fun n => by
    rw [Nat.add_comm]; exact Nat.div_add_mod n radix55
  rw [hstep, hstep, hstep, hstep, hstep, hstep]

theorem fq7Canonical_toFqLimb7 {v : Nat} (hv : v < bls12381Fp) :
    fq7Canonical (toFqLimb7 v) = true := by
  rw [fq7Canonical_iff]
  have hR : 0 < radix55 := by decide
  have hv7 : v < radix55 ^ 7 := Nat.lt_trans hv bls12381Fp_lt_pow7
  have htop : (toFqLimb7 v).l6 < bls12381Top55Bound := by
    unfold toFqLimb7; dsimp only
    have hdiv : v / radix55 / radix55 / radix55 / radix55 / radix55 / radix55 = v / radix55 ^ 6 := by
      simp only [Nat.div_div_eq_div_mul]
      have : radix55 * radix55 * radix55 * radix55 * radix55 * radix55 = radix55 ^ 6 := by decide
      rw [this]
    have hlt : v < bls12381Top55Bound * radix55 ^ 6 := Nat.lt_trans hv (by decide)
    have hq : v / radix55 ^ 6 < bls12381Top55Bound := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
    rw [hdiv]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hq
  refine ⟨Nat.mod_lt _ hR, Nat.mod_lt _ hR, Nat.mod_lt _ hR, Nat.mod_lt _ hR,
    Nat.mod_lt _ hR, Nat.mod_lt _ hR, htop, ?_⟩
  rw [ofFqLimb7_toFqLimb7 hv7]
  exact hv

private theorem add3_lt_double {x y c R : Nat} (hx : x < R) (hy : y < R) (hc : c ≤ 1) :
    x + y + c < R + R := by
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left hc (x + y)) ?_
  rw [Nat.add_assoc]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hx (y + 1)) (Nat.add_le_add_left hy R)

private theorem addCarry55_spec {x y cin : Nat} (hx : x < radix55) (hy : y < radix55) (hc : cin ≤ 1) :
    (addCarry55 x y cin).lo < radix55 ∧ (addCarry55 x y cin).carry ≤ 1 ∧
    (addCarry55 x y cin).lo + radix55 * (addCarry55 x y cin).carry = x + y + cin := by
  unfold addCarry55
  dsimp only
  exact ⟨Nat.mod_lt _ (by decide), Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_two]; exact add3_lt_double hx hy hc)), Nat.mod_add_div _ _⟩

private theorem radix27_mul_radix28 : radix27 * radix28 = radix55 := by decide

private theorem radix55_pred_sq_lt : (radix55 - 1) * (radix55 - 1) < radix55 * (radix55 - 1) := by
  decide

/-- `a + B * b < B * C` for digits `a < B`, `b < C`. -/
private theorem digits_lt_mul {a b B C : Nat} (ha : a < B) (hb : b < C) : a + B * b < B * C :=
  Nat.lt_of_lt_of_le (digit_add_lt_succ ha) (Nat.mul_le_mul_left B hb)

/-- `(x0 + R x1)(y0 + R y1)` expanded. -/
private theorem mul_split (R x0 x1 y0 y1 : Nat) :
    (x0 + R * x1) * (y0 + R * y1) =
      x0 * y0 + R * (x0 * y1) + R * (x1 * y0) + R * R * (x1 * y1) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm x0 R y1, Nat.mul_assoc R x1 y0,
    Nat.mul_assoc R x1 (R * y1), Nat.mul_left_comm x1 R y1, ← Nat.mul_assoc R R (x1 * y1),
    ← Nat.add_assoc]

/-- The linear identity behind `mul55`, over the digits of its four partial products
(`p00 = a00 + 2^27 b00`, `p01 = a01 + 2^28 b01`, `p10 = a10 + 2^28 b10`,
`p11 = a11 + 2 b11`) and of `mid = m0 + 2^28 m1`. -/
private theorem mul55_alg {a00 b00 a01 b01 a10 b10 a11 b11 m0 m1 : Nat}
    (hm : m0 + radix28 * m1 = b00 + a01 + a10 + radix27 * a11) :
    a00 + radix27 * m0 + radix55 * (b11 + b01 + b10 + m1) =
      (a00 + radix27 * b00) + radix27 * (a01 + radix28 * b01) +
      radix27 * (a10 + radix28 * b10) + radix27 * radix27 * (a11 + 2 * b11) := by
  have h2 : radix27 * radix27 * 2 = radix55 := by decide
  have hRR : radix27 * radix28 = radix55 := radix27_mul_radix28
  -- `2^27 m0 + 2^55 m1 = 2^27 (m0 + 2^28 m1)`, then distribute every product.
  have hmid : radix27 * m0 + radix55 * m1 =
      radix27 * b00 + radix27 * a01 + radix27 * a10 + radix27 * radix27 * a11 := by
    rw [← hRR, Nat.mul_assoc, ← Nat.mul_add, hm, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      Nat.mul_assoc]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
    ← Nat.mul_assoc radix27 radix28 b01, ← Nat.mul_assoc radix27 radix28 b10,
    hRR, ← Nat.mul_assoc (radix27 * radix27) 2 b11, h2]
  have e : a00 + radix27 * m0 + (radix55 * b11 + radix55 * b01 + radix55 * b10 + radix55 * m1) =
      a00 + (radix27 * m0 + radix55 * m1) + radix55 * b01 + radix55 * b10 + radix55 * b11 := by
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  rw [e, hmid]
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem mul55_core (x0 x1 y0 y1 : Nat)
    (hX : x0 + radix27 * x1 < radix55) (hY : y0 + radix27 * y1 < radix55) :
    let p00 := x0 * y0
    let p01 := x0 * y1
    let p10 := x1 * y0
    let p11 := x1 * y1
    let mid := (p00 / radix27) + (p01 % radix28) + (p10 % radix28) + radix27 * (p11 % 2)
    let lo := (p00 % radix27) + radix27 * (mid % radix28)
    let hi := (p11 / 2) + (p01 / radix28) + (p10 / radix28) + (mid / radix28)
    lo < radix55 ∧ hi + 1 < radix55 ∧
      lo + radix55 * hi = (x0 + radix27 * x1) * (y0 + radix27 * y1) := by
  intro p00 p01 p10 p11 mid lo hi
  have heq : lo + radix55 * hi = (x0 + radix27 * x1) * (y0 + radix27 * y1) := by
    have h := mul55_alg (a00 := p00 % radix27) (b00 := p00 / radix27) (a01 := p01 % radix28)
      (b01 := p01 / radix28) (a10 := p10 % radix28) (b10 := p10 / radix28) (a11 := p11 % 2)
      (b11 := p11 / 2) (m0 := mid % radix28) (m1 := mid / radix28) (Nat.mod_add_div mid radix28)
    rw [Nat.mod_add_div p00 radix27, Nat.mod_add_div p01 radix28, Nat.mod_add_div p10 radix28,
      Nat.mod_add_div p11 2] at h
    rw [mul_split]
    exact h
  have hlo : lo < radix55 := by
    have h := digits_lt_mul (Nat.mod_lt p00 (by decide : 0 < radix27))
      (Nat.mod_lt mid (by decide : 0 < radix28))
    rw [radix27_mul_radix28] at h
    exact h
  have hXY : (x0 + radix27 * x1) * (y0 + radix27 * y1) < radix55 * (radix55 - 1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_pred_of_lt hX) (Nat.le_pred_of_lt hY))
      radix55_pred_sq_lt
  have h1 : radix55 * hi < radix55 * (radix55 - 1) := by
    rw [← heq] at hXY
    exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hXY
  exact ⟨hlo, Nat.lt_sub_iff_add_lt.mp (Nat.lt_of_mul_lt_mul_left h1), heq⟩

private theorem mul55_spec {x y : Nat} (hx : x < radix55) (hy : y < radix55) :
    (mul55 x y).lo < radix55 ∧ (mul55 x y).hi + 1 < radix55 ∧
    (mul55 x y).lo + radix55 * (mul55 x y).hi = x * y := by
  have hX : x % radix27 + radix27 * (x / radix27) < radix55 := by
    rw [Nat.mod_add_div]; exact hx
  have hY : y % radix27 + radix27 * (y / radix27) < radix55 := by
    rw [Nat.mod_add_div]; exact hy
  have h := mul55_core (x % radix27) (x / radix27) (y % radix27) (y / radix27) hX hY
  dsimp only at h
  rw [Nat.mod_add_div x radix27, Nat.mod_add_div y radix27] at h
  unfold mul55
  exact h

/-- Top limb of `fq7Scale`: `hi + carry < 2^55`. -/
private theorem add_carry_lt {h c R : Nat} (hh : h + 1 < R) (hc : c ≤ 1) : h + c < R :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left hc h) hh

/-- Top step of the `fq7Scale` Horner chain. -/
private theorem scale_top {R lo c mlo mhi prevHi cin P : Nat}
    (hadd : lo + R * c = mlo + prevHi + cin) (hmul : mlo + R * mhi = P) :
    lo + R * (mhi + c) = P + prevHi + cin := by
  rw [Nat.mul_add, ← hmul]
  have e : lo + (R * mhi + R * c) = (lo + R * c) + R * mhi := by
    simp only [Nat.add_assoc, Nat.add_comm]
  rw [e, hadd]
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Bottom step of the `fq7Scale` Horner chain (no incoming carry). -/
private theorem scale_bottom {R T A0 A1 s mlo mhi : Nat}
    (h1 : T = A1 * s + mhi + 0) (hm : mlo + R * mhi = A0 * s) :
    mlo + R * T = (A0 + R * A1) * s := by
  rw [h1, Nat.add_zero, Nat.mul_add, Nat.add_mul, ← hm, Nat.mul_assoc R A1 s]
  simp only [Nat.add_assoc, Nat.add_comm]

private theorem horner_scale_step {R lo c mlo mhi prevHi cin a s S A : Nat}
    (hadd : lo + R * c = mlo + prevHi + cin)
    (hmul : mlo + R * mhi = a * s)
    (hrest : S = A * s + mhi + c) :
    lo + R * S = (a + R * A) * s + prevHi + cin := by
  rw [hrest, Nat.mul_add, Nat.mul_add, Nat.add_mul, ← hmul, Nat.mul_assoc R A s]
  have e : lo + (R * (A * s) + R * mhi + R * c) = (lo + R * c) + R * mhi + R * (A * s) := by
    simp only [Nat.add_assoc, Nat.add_comm]
  rw [e, hadd]
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private structure Fq8Bounded (x : FqLimb8) : Prop where
  b0 : x.l0 < radix55
  b1 : x.l1 < radix55
  b2 : x.l2 < radix55
  b3 : x.l3 < radix55
  b4 : x.l4 < radix55
  b5 : x.l5 < radix55
  b6 : x.l6 < radix55
  b7 : x.l7 < radix55

private theorem fq8Bounded_mk {l0 l1 l2 l3 l4 l5 l6 l7 : Nat} (h0 : l0 < radix55) (h1 : l1 < radix55)
    (h2 : l2 < radix55) (h3 : l3 < radix55) (h4 : l4 < radix55) (h5 : l5 < radix55)
    (h6 : l6 < radix55) (h7 : l7 < radix55) :
    Fq8Bounded { l0 := l0, l1 := l1, l2 := l2, l3 := l3, l4 := l4, l5 := l5, l6 := l6, l7 := l7 } :=
  ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private theorem fq7Scale_spec {a : FqLimb7} {s : Nat}
    (ha0 : a.l0 < radix55) (ha1 : a.l1 < radix55) (ha2 : a.l2 < radix55) (ha3 : a.l3 < radix55)
    (ha4 : a.l4 < radix55) (ha5 : a.l5 < radix55) (ha6 : a.l6 < radix55) (hs : s < radix55) :
    Fq8Bounded (fq7Scale a s) ∧ ofFqLimb8 (fq7Scale a s) = ofFqLimb7 a * s := by
  unfold fq7Scale ofFqLimb8 ofFqLimb7
  dsimp only
  have m0 := mul55_spec ha0 hs
  have m1 := mul55_spec ha1 hs
  have m2 := mul55_spec ha2 hs
  have m3 := mul55_spec ha3 hs
  have m4 := mul55_spec ha4 hs
  have m5 := mul55_spec ha5 hs
  have m6 := mul55_spec ha6 hs
  have c1 := addCarry55_spec m1.1 (Nat.lt_of_succ_lt m0.2.1) (Nat.zero_le 1)
  have c2 := addCarry55_spec m2.1 (Nat.lt_of_succ_lt m1.2.1) c1.2.1
  have c3 := addCarry55_spec m3.1 (Nat.lt_of_succ_lt m2.2.1) c2.2.1
  have c4 := addCarry55_spec m4.1 (Nat.lt_of_succ_lt m3.2.1) c3.2.1
  have c5 := addCarry55_spec m5.1 (Nat.lt_of_succ_lt m4.2.1) c4.2.1
  have c6 := addCarry55_spec m6.1 (Nat.lt_of_succ_lt m5.2.1) c5.2.1
  have h6 := scale_top c6.2.2 m6.2.2
  have h5 := horner_scale_step c5.2.2 m5.2.2 h6
  have h4 := horner_scale_step c4.2.2 m4.2.2 h5
  have h3 := horner_scale_step c3.2.2 m3.2.2 h4
  have h2 := horner_scale_step c2.2.2 m2.2.2 h3
  have h1 := horner_scale_step c1.2.2 m1.2.2 h2
  refine ⟨fq8Bounded_mk m0.1 c1.1 c2.1 c3.1 c4.1 c5.1 c6.1 (add_carry_lt m6.2.1 c6.2.1), ?_⟩
  exact scale_bottom h1 m0.2.2

private theorem horner_carry_step {R lo c a b cin S X Y : Nat}
    (hstep : lo + R * c = a + b + cin)
    (hrest : S = X + Y + c) :
    lo + R * S = (a + R * X) + (b + R * Y) + cin := by
  rw [hrest, Nat.mul_add, Nat.mul_add]
  have e : lo + (R * X + R * Y + R * c) = (lo + R * c) + R * X + R * Y := by
    simp only [Nat.add_assoc, Nat.add_comm]
  rw [e, hstep]
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- One level of the Horner "pull the top carry out" identity. -/
private theorem horner_pull_step (R a B c k : Nat) :
    a + R * (B + R ^ k * c) = (a + R * B) + R ^ (k + 1) * c := by
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ', ← Nat.add_assoc]

private theorem horner14_pull (R a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 c : Nat) :
    a0 + R * (a1 + R * (a2 + R * (a3 + R * (a4 + R * (a5 + R * (a6 + R * (a7 + R *
    (a8 + R * (a9 + R * (a10 + R * (a11 + R * (a12 + R * (a13 + R * c))))))))))))) =
    (a0 + R * (a1 + R * (a2 + R * (a3 + R * (a4 + R * (a5 + R * (a6 + R * (a7 + R *
    (a8 + R * (a9 + R * (a10 + R * (a11 + R * (a12 + R * a13))))))))))))) + R ^ 14 * c := by
  have h1 : a13 + R * c = a13 + R ^ 1 * c := by rw [Nat.pow_one]
  rw [h1, horner_pull_step R a12, horner_pull_step R a11, horner_pull_step R a10,
    horner_pull_step R a9, horner_pull_step R a8, horner_pull_step R a7, horner_pull_step R a6,
    horner_pull_step R a5, horner_pull_step R a4, horner_pull_step R a3, horner_pull_step R a2,
    horner_pull_step R a1, horner_pull_step R a0]

/-- A Horner value plus `2^770 * c` that stays below `2^770` has `c = 0`. -/
private theorem carry_zero_of_lt {H S c : Nat} (h : H + radix55 ^ 14 * c = S)
    (hs : S < radix55 ^ 14) : H = S := by
  cases c with
  | zero => rw [Nat.mul_zero, Nat.add_zero] at h; exact h
  | succ k =>
    rw [Nat.mul_succ] at h
    have hge : radix55 ^ 14 ≤ S := by
      rw [← h]
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    exact absurd hs (Nat.not_lt.mpr hge)

private theorem fq14Bounded_mk {l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 : Nat}
    (h0 : l0 < radix55) (h1 : l1 < radix55) (h2 : l2 < radix55) (h3 : l3 < radix55)
    (h4 : l4 < radix55) (h5 : l5 < radix55) (h6 : l6 < radix55) (h7 : l7 < radix55)
    (h8 : l8 < radix55) (h9 : l9 < radix55) (h10 : l10 < radix55) (h11 : l11 < radix55)
    (h12 : l12 < radix55) (h13 : l13 < radix55) :
    Fq14Bounded (FqLimb14.mk l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13) :=
  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

private theorem fq7Add14_spec {x y : FqLimb14}
    (hx : Fq14Bounded x) (hy : Fq14Bounded y)
    (hsum : ofFqLimb14 x + ofFqLimb14 y < radix55 ^ 14) :
    Fq14Bounded (fq7Add14 x y) ∧ ofFqLimb14 (fq7Add14 x y) = ofFqLimb14 x + ofFqLimb14 y := by
  unfold fq7Add14 ofFqLimb14
  unfold ofFqLimb14 at hsum
  dsimp only
  have k0 := addCarry55_spec hx.b0 hy.b0 (Nat.zero_le 1)
  have k1 := addCarry55_spec hx.b1 hy.b1 k0.2.1
  have k2 := addCarry55_spec hx.b2 hy.b2 k1.2.1
  have k3 := addCarry55_spec hx.b3 hy.b3 k2.2.1
  have k4 := addCarry55_spec hx.b4 hy.b4 k3.2.1
  have k5 := addCarry55_spec hx.b5 hy.b5 k4.2.1
  have k6 := addCarry55_spec hx.b6 hy.b6 k5.2.1
  have k7 := addCarry55_spec hx.b7 hy.b7 k6.2.1
  have k8 := addCarry55_spec hx.b8 hy.b8 k7.2.1
  have k9 := addCarry55_spec hx.b9 hy.b9 k8.2.1
  have k10 := addCarry55_spec hx.b10 hy.b10 k9.2.1
  have k11 := addCarry55_spec hx.b11 hy.b11 k10.2.1
  have k12 := addCarry55_spec hx.b12 hy.b12 k11.2.1
  have k13 := addCarry55_spec hx.b13 hy.b13 k12.2.1
  have h12 := horner_carry_step k12.2.2 k13.2.2
  have h11 := horner_carry_step k11.2.2 h12
  have h10 := horner_carry_step k10.2.2 h11
  have h9 := horner_carry_step k9.2.2 h10
  have h8 := horner_carry_step k8.2.2 h9
  have h7 := horner_carry_step k7.2.2 h8
  have h6 := horner_carry_step k6.2.2 h7
  have h5 := horner_carry_step k5.2.2 h6
  have h4 := horner_carry_step k4.2.2 h5
  have h3 := horner_carry_step k3.2.2 h4
  have h2 := horner_carry_step k2.2.2 h3
  have h1 := horner_carry_step k1.2.2 h2
  have h0 := horner_carry_step k0.2.2 h1
  rw [horner14_pull, Nat.add_zero] at h0
  refine ⟨fq14Bounded_mk k0.1 k1.1 k2.1 k3.1 k4.1 k5.1 k6.1 k7.1 k8.1 k9.1 k10.1 k11.1 k12.1
    k13.1, ?_⟩
  exact carry_zero_of_lt h0 hsum

private theorem ofFqLimb14_fq8At0 (x : FqLimb8) : ofFqLimb14 (fq8At0 x) = ofFqLimb8 x := by
  unfold ofFqLimb14 fq8At0 ofFqLimb8; simp

private theorem ofFqLimb14_fq8At1 (x : FqLimb8) : ofFqLimb14 (fq8At1 x) = radix55 * ofFqLimb8 x := by
  unfold ofFqLimb14 fq8At1 ofFqLimb8; simp

private theorem ofFqLimb14_fq8At2 (x : FqLimb8) :
    ofFqLimb14 (fq8At2 x) = radix55 * (radix55 * ofFqLimb8 x) := by
  unfold ofFqLimb14 fq8At2 ofFqLimb8; simp

private theorem ofFqLimb14_fq8At3 (x : FqLimb8) :
    ofFqLimb14 (fq8At3 x) = radix55 * (radix55 * (radix55 * ofFqLimb8 x)) := by
  unfold ofFqLimb14 fq8At3 ofFqLimb8; simp

private theorem ofFqLimb14_fq8At4 (x : FqLimb8) :
    ofFqLimb14 (fq8At4 x) = radix55 * (radix55 * (radix55 * (radix55 * ofFqLimb8 x))) := by
  unfold ofFqLimb14 fq8At4 ofFqLimb8; simp

private theorem ofFqLimb14_fq8At5 (x : FqLimb8) :
    ofFqLimb14 (fq8At5 x) =
      radix55 * (radix55 * (radix55 * (radix55 * (radix55 * ofFqLimb8 x)))) := by
  unfold ofFqLimb14 fq8At5 ofFqLimb8; simp

private theorem ofFqLimb14_fq8At6 (x : FqLimb8) :
    ofFqLimb14 (fq8At6 x) =
      radix55 * (radix55 * (radix55 * (radix55 * (radix55 * (radix55 * ofFqLimb8 x))))) := by
  unfold ofFqLimb14 fq8At6 ofFqLimb8; simp

private theorem ofFqLimb14_fq7Extend14 (x : FqLimb7) :
    ofFqLimb14 (fq7Extend14 x) = ofFqLimb7 x := by
  unfold ofFqLimb14 fq7Extend14 ofFqLimb7; simp

private theorem add_le_add7 (a0 a1 a2 a3 a4 a5 a6 : Nat) :
    (a0 + a1 ≤ a0 + a1 + a2 + a3 + a4 + a5 + a6) ∧
    (a0 + a1 + a2 ≤ a0 + a1 + a2 + a3 + a4 + a5 + a6) ∧
    (a0 + a1 + a2 + a3 ≤ a0 + a1 + a2 + a3 + a4 + a5 + a6) ∧
    (a0 + a1 + a2 + a3 + a4 ≤ a0 + a1 + a2 + a3 + a4 + a5 + a6) ∧
    (a0 + a1 + a2 + a3 + a4 + a5 ≤ a0 + a1 + a2 + a3 + a4 + a5 + a6) :=
  have h5 : a0 + a1 + a2 + a3 + a4 + a5 ≤ a0 + a1 + a2 + a3 + a4 + a5 + a6 := Nat.le_add_right _ _
  have h4 := Nat.le_trans (Nat.le_add_right (a0 + a1 + a2 + a3 + a4) a5) h5
  have h3 := Nat.le_trans (Nat.le_add_right (a0 + a1 + a2 + a3) a4) h4
  have h2 := Nat.le_trans (Nat.le_add_right (a0 + a1 + a2) a3) h3
  have h1 := Nat.le_trans (Nat.le_add_right (a0 + a1) a2) h2
  ⟨h1, h2, h3, h4, h5⟩

private theorem fq7Add14_chain7 {s0 s1 s2 s3 s4 s5 s6 : FqLimb14}
    (h0 : Fq14Bounded s0) (h1 : Fq14Bounded s1) (h2 : Fq14Bounded s2) (h3 : Fq14Bounded s3)
    (h4 : Fq14Bounded s4) (h5 : Fq14Bounded s5) (h6 : Fq14Bounded s6)
    (hlim : ofFqLimb14 s0 + ofFqLimb14 s1 + ofFqLimb14 s2 + ofFqLimb14 s3 +
            ofFqLimb14 s4 + ofFqLimb14 s5 + ofFqLimb14 s6 < radix55 ^ 14) :
    Fq14Bounded (fq7Add14 (fq7Add14 (fq7Add14 (fq7Add14 (fq7Add14 (fq7Add14 s0 s1) s2) s3) s4) s5) s6) ∧
    ofFqLimb14 (fq7Add14 (fq7Add14 (fq7Add14 (fq7Add14 (fq7Add14 (fq7Add14 s0 s1) s2) s3) s4) s5) s6) =
      ofFqLimb14 s0 + ofFqLimb14 s1 + ofFqLimb14 s2 + ofFqLimb14 s3 +
      ofFqLimb14 s4 + ofFqLimb14 s5 + ofFqLimb14 s6 := by
  have ⟨hle1, hle2, hle3, hle4, hle5⟩ := add_le_add7
    (ofFqLimb14 s0) (ofFqLimb14 s1) (ofFqLimb14 s2) (ofFqLimb14 s3)
    (ofFqLimb14 s4) (ofFqLimb14 s5) (ofFqLimb14 s6)
  obtain ⟨hu1, eu1⟩ := fq7Add14_spec h0 h1 (Nat.lt_of_le_of_lt hle1 hlim)
  obtain ⟨hu2, eu2⟩ := fq7Add14_spec hu1 h2 (by rw [eu1]; exact Nat.lt_of_le_of_lt hle2 hlim)
  obtain ⟨hu3, eu3⟩ := fq7Add14_spec hu2 h3 (by rw [eu2, eu1]; exact Nat.lt_of_le_of_lt hle3 hlim)
  obtain ⟨hu4, eu4⟩ := fq7Add14_spec hu3 h4 (by rw [eu3, eu2, eu1]; exact Nat.lt_of_le_of_lt hle4 hlim)
  obtain ⟨hu5, eu5⟩ := fq7Add14_spec hu4 h5 (by rw [eu4, eu3, eu2, eu1]; exact Nat.lt_of_le_of_lt hle5 hlim)
  obtain ⟨hu6, eu6⟩ := fq7Add14_spec hu5 h6 (by rw [eu5, eu4, eu3, eu2, eu1]; exact hlim)
  exact ⟨hu6, by rw [eu6, eu5, eu4, eu3, eu2, eu1]⟩

private theorem zero_lt_radix55 : 0 < radix55 := by decide

private theorem fq8At0_bounded {x : FqLimb8} (h : Fq8Bounded x) : Fq14Bounded (fq8At0 x) :=
  ⟨h.b0, h.b1, h.b2, h.b3, h.b4, h.b5, h.b6, h.b7,
   zero_lt_radix55, zero_lt_radix55, zero_lt_radix55, zero_lt_radix55, zero_lt_radix55, zero_lt_radix55⟩

private theorem fq8At1_bounded {x : FqLimb8} (h : Fq8Bounded x) : Fq14Bounded (fq8At1 x) :=
  ⟨zero_lt_radix55, h.b0, h.b1, h.b2, h.b3, h.b4, h.b5, h.b6, h.b7,
   zero_lt_radix55, zero_lt_radix55, zero_lt_radix55, zero_lt_radix55, zero_lt_radix55⟩

private theorem fq8At2_bounded {x : FqLimb8} (h : Fq8Bounded x) : Fq14Bounded (fq8At2 x) :=
  ⟨zero_lt_radix55, zero_lt_radix55, h.b0, h.b1, h.b2, h.b3, h.b4, h.b5, h.b6, h.b7,
   zero_lt_radix55, zero_lt_radix55, zero_lt_radix55, zero_lt_radix55⟩

private theorem fq8At3_bounded {x : FqLimb8} (h : Fq8Bounded x) : Fq14Bounded (fq8At3 x) :=
  ⟨zero_lt_radix55, zero_lt_radix55, zero_lt_radix55, h.b0, h.b1, h.b2, h.b3, h.b4, h.b5, h.b6, h.b7,
   zero_lt_radix55, zero_lt_radix55, zero_lt_radix55⟩

private theorem fq8At4_bounded {x : FqLimb8} (h : Fq8Bounded x) : Fq14Bounded (fq8At4 x) :=
  ⟨zero_lt_radix55, zero_lt_radix55, zero_lt_radix55, zero_lt_radix55, h.b0, h.b1, h.b2, h.b3, h.b4, h.b5, h.b6, h.b7,
   zero_lt_radix55, zero_lt_radix55⟩

private theorem fq8At5_bounded {x : FqLimb8} (h : Fq8Bounded x) : Fq14Bounded (fq8At5 x) :=
  ⟨zero_lt_radix55, zero_lt_radix55, zero_lt_radix55, zero_lt_radix55, zero_lt_radix55, h.b0, h.b1, h.b2, h.b3, h.b4, h.b5, h.b6, h.b7,
   zero_lt_radix55⟩

private theorem fq8At6_bounded {x : FqLimb8} (h : Fq8Bounded x) : Fq14Bounded (fq8At6 x) :=
  ⟨zero_lt_radix55, zero_lt_radix55, zero_lt_radix55, zero_lt_radix55, zero_lt_radix55, zero_lt_radix55,
   h.b0, h.b1, h.b2, h.b3, h.b4, h.b5, h.b6, h.b7⟩

private theorem fq7MulFull_spec {a b : FqLimb7}
    (ha0 : a.l0 < radix55) (ha1 : a.l1 < radix55) (ha2 : a.l2 < radix55) (ha3 : a.l3 < radix55)
    (ha4 : a.l4 < radix55) (ha5 : a.l5 < radix55) (ha6 : a.l6 < radix55)
    (hb0 : b.l0 < radix55) (hb1 : b.l1 < radix55) (hb2 : b.l2 < radix55) (hb3 : b.l3 < radix55)
    (hb4 : b.l4 < radix55) (hb5 : b.l5 < radix55) (hb6 : b.l6 < radix55)
    (hprod : ofFqLimb7 a * ofFqLimb7 b < radix55 ^ 14) :
    Fq14Bounded (fq7MulFull a b) ∧ ofFqLimb14 (fq7MulFull a b) = ofFqLimb7 a * ofFqLimb7 b := by
  obtain ⟨h0, e0⟩ := fq7Scale_spec ha0 ha1 ha2 ha3 ha4 ha5 ha6 hb0
  obtain ⟨h1, e1⟩ := fq7Scale_spec ha0 ha1 ha2 ha3 ha4 ha5 ha6 hb1
  obtain ⟨h2, e2⟩ := fq7Scale_spec ha0 ha1 ha2 ha3 ha4 ha5 ha6 hb2
  obtain ⟨h3, e3⟩ := fq7Scale_spec ha0 ha1 ha2 ha3 ha4 ha5 ha6 hb3
  obtain ⟨h4, e4⟩ := fq7Scale_spec ha0 ha1 ha2 ha3 ha4 ha5 ha6 hb4
  obtain ⟨h5, e5⟩ := fq7Scale_spec ha0 ha1 ha2 ha3 ha4 ha5 ha6 hb5
  obtain ⟨h6, e6⟩ := fq7Scale_spec ha0 ha1 ha2 ha3 ha4 ha5 ha6 hb6
  have hs0 : ofFqLimb14 (fq8At0 (fq7Scale a b.l0)) = ofFqLimb7 a * b.l0 := by rw [ofFqLimb14_fq8At0, e0]
  have hs1 : ofFqLimb14 (fq8At1 (fq7Scale a b.l1)) = radix55 * (ofFqLimb7 a * b.l1) := by rw [ofFqLimb14_fq8At1, e1]
  have hs2 : ofFqLimb14 (fq8At2 (fq7Scale a b.l2)) = radix55 * (radix55 * (ofFqLimb7 a * b.l2)) := by rw [ofFqLimb14_fq8At2, e2]
  have hs3 : ofFqLimb14 (fq8At3 (fq7Scale a b.l3)) = radix55 * (radix55 * (radix55 * (ofFqLimb7 a * b.l3))) := by rw [ofFqLimb14_fq8At3, e3]
  have hs4 : ofFqLimb14 (fq8At4 (fq7Scale a b.l4)) = radix55 * (radix55 * (radix55 * (radix55 * (ofFqLimb7 a * b.l4)))) := by rw [ofFqLimb14_fq8At4, e4]
  have hs5 : ofFqLimb14 (fq8At5 (fq7Scale a b.l5)) = radix55 * (radix55 * (radix55 * (radix55 * (radix55 * (ofFqLimb7 a * b.l5))))) := by rw [ofFqLimb14_fq8At5, e5]
  have hs6 : ofFqLimb14 (fq8At6 (fq7Scale a b.l6)) = radix55 * (radix55 * (radix55 * (radix55 * (radix55 * (radix55 * (ofFqLimb7 a * b.l6)))))) := by rw [ofFqLimb14_fq8At6, e6]
  have htot : ofFqLimb14 (fq8At0 (fq7Scale a b.l0)) + ofFqLimb14 (fq8At1 (fq7Scale a b.l1)) +
      ofFqLimb14 (fq8At2 (fq7Scale a b.l2)) + ofFqLimb14 (fq8At3 (fq7Scale a b.l3)) +
      ofFqLimb14 (fq8At4 (fq7Scale a b.l4)) + ofFqLimb14 (fq8At5 (fq7Scale a b.l5)) +
      ofFqLimb14 (fq8At6 (fq7Scale a b.l6)) = ofFqLimb7 a * ofFqLimb7 b := by
    rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6]
    generalize ofFqLimb7 a = A
    have hstep : ∀ (x y : Nat), A * (x + radix55 * y) = A * x + radix55 * (A * y) := fun x y => by
      rw [Nat.mul_add, Nat.mul_left_comm]
    unfold ofFqLimb7
    rw [hstep, hstep, hstep, hstep, hstep, hstep]
    simp only [Nat.mul_add, Nat.add_assoc]
  have hlim : ofFqLimb14 (fq8At0 (fq7Scale a b.l0)) + ofFqLimb14 (fq8At1 (fq7Scale a b.l1)) +
      ofFqLimb14 (fq8At2 (fq7Scale a b.l2)) + ofFqLimb14 (fq8At3 (fq7Scale a b.l3)) +
      ofFqLimb14 (fq8At4 (fq7Scale a b.l4)) + ofFqLimb14 (fq8At5 (fq7Scale a b.l5)) +
      ofFqLimb14 (fq8At6 (fq7Scale a b.l6)) < radix55 ^ 14 := by
    rw [htot]; exact hprod
  have ⟨hb, heq⟩ := fq7Add14_chain7 (fq8At0_bounded h0) (fq8At1_bounded h1) (fq8At2_bounded h2)
    (fq8At3_bounded h3) (fq8At4_bounded h4) (fq8At5_bounded h5) (fq8At6_bounded h6) hlim
  exact ⟨hb, by rw [← htot]; exact heq⟩

/-- Kernel-checked uniqueness/soundness of `fq7MulDivMod` across all `a b : FqLimb7` (zero `sorry`). -/
theorem fq7MulDivMod_sound (a b : FqLimb7) (qr : Fq7QuotRem)
    (h : fq7MulDivModCheck a b qr = true) :
    qr = fq7MulDivMod a b := by
  cases qr with
  | mk q r =>
    unfold fq7MulDivModCheck at h
    unfold fq7MulDivMod
    simp only [ofFqLimb7_bls12381Fp7]
    by_cases ha : fq7Canonical a = true
    · simp only [ha, ↓reduceIte] at h ⊢
      by_cases hb : fq7Canonical b = true
      · simp only [hb, ↓reduceIte] at h ⊢
        by_cases hq : fq7Canonical q = true
        · simp only [hq, ↓reduceIte] at h
          by_cases hr : fq7Canonical r = true
          · simp only [hr, ↓reduceIte] at h
            have hEq14 : fq7MulFull a b = fq7Add14 (fq7MulFull q bls12381Fp7) (fq7Extend14 r) :=
              (fq14Eq_iff _ _).mp h
            have haC := (fq7Canonical_iff a).mp ha
            have hbC := (fq7Canonical_iff b).mp hb
            have hqC := (fq7Canonical_iff q).mp hq
            have hrC := (fq7Canonical_iff r).mp hr
            have hfp := fq7Canonical_bls12381Fp7_limbs
            have hTopLt : bls12381Top55Bound < radix55 := by decide
            have hR : 0 < radix55 := by decide
            have hABlt : ofFqLimb7 a * ofFqLimb7 b < radix55 ^ 14 :=
              Nat.lt_trans (Nat.mul_lt_mul'' haC.2.2.2.2.2.2.2 hbC.2.2.2.2.2.2.2)
                (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bls12381Fp_sq_add_lt_pow14)
            have hQPlt : ofFqLimb7 q * ofFqLimb7 bls12381Fp7 < radix55 ^ 14 := by
              rw [ofFqLimb7_bls12381Fp7]
              exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hqC.2.2.2.2.2.2.2 bls12381Fp_pos)
                (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bls12381Fp_sq_add_lt_pow14)
            have hLhs := fq7MulFull_spec haC.1 haC.2.1 haC.2.2.1 haC.2.2.2.1 haC.2.2.2.2.1
              haC.2.2.2.2.2.1 (Nat.lt_trans haC.2.2.2.2.2.2.1 hTopLt)
              hbC.1 hbC.2.1 hbC.2.2.1 hbC.2.2.2.1 hbC.2.2.2.2.1
              hbC.2.2.2.2.2.1 (Nat.lt_trans hbC.2.2.2.2.2.2.1 hTopLt) hABlt
            have hQP := fq7MulFull_spec hqC.1 hqC.2.1 hqC.2.2.1 hqC.2.2.2.1 hqC.2.2.2.2.1
              hqC.2.2.2.2.2.1 (Nat.lt_trans hqC.2.2.2.2.2.2.1 hTopLt)
              hfp.1 hfp.2.1 hfp.2.2.1 hfp.2.2.2.1 hfp.2.2.2.2.1
              hfp.2.2.2.2.2.1 (Nat.lt_trans hfp.2.2.2.2.2.2 hTopLt) hQPlt
            have hRhsSum : ofFqLimb14 (fq7MulFull q bls12381Fp7) + ofFqLimb14 (fq7Extend14 r) <
                radix55 ^ 14 := by
              rw [hQP.2, ofFqLimb7_bls12381Fp7, ofFqLimb14_fq7Extend14]
              exact Nat.lt_trans
                (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right hqC.2.2.2.2.2.2.2 bls12381Fp_pos)
                  hrC.2.2.2.2.2.2.2)
                bls12381Fp_sq_add_lt_pow14
            have hrB : Fq14Bounded (fq7Extend14 r) :=
              ⟨hrC.1, hrC.2.1, hrC.2.2.1, hrC.2.2.2.1, hrC.2.2.2.2.1, hrC.2.2.2.2.2.1,
               Nat.lt_trans hrC.2.2.2.2.2.2.1 hTopLt, hR, hR, hR, hR, hR, hR, hR⟩
            have hRhs := fq7Add14_spec hQP.1 hrB hRhsSum
            have hNatEq : ofFqLimb7 a * ofFqLimb7 b =
                ofFqLimb7 q * bls12381Fp + ofFqLimb7 r := by
              have hc := congrArg ofFqLimb14 hEq14
              rw [hLhs.2, hRhs.2, hQP.2, ofFqLimb7_bls12381Fp7, ofFqLimb14_fq7Extend14] at hc
              exact hc
            have hqVal : (ofFqLimb7 a * ofFqLimb7 b) / bls12381Fp = ofFqLimb7 q := by
              rw [hNatEq, Nat.mul_comm (ofFqLimb7 q) bls12381Fp,
                Nat.mul_add_div bls12381Fp_pos, Nat.div_eq_of_lt hrC.2.2.2.2.2.2.2, Nat.add_zero]
            have hrVal : (ofFqLimb7 a * ofFqLimb7 b) % bls12381Fp = ofFqLimb7 r := by
              rw [hNatEq, Nat.mul_comm (ofFqLimb7 q) bls12381Fp,
                Nat.mul_add_mod, Nat.mod_eq_of_lt hrC.2.2.2.2.2.2.2]
            have hqCanT := (fq7Canonical_iff _).mp
              (fq7Canonical_toFqLimb7 (v := (ofFqLimb7 a * ofFqLimb7 b) / bls12381Fp)
                (by rw [hqVal]; exact hqC.2.2.2.2.2.2.2))
            have hrCanT := (fq7Canonical_iff _).mp
              (fq7Canonical_toFqLimb7 (v := (ofFqLimb7 a * ofFqLimb7 b) % bls12381Fp)
                (by rw [hrVal]; exact hrC.2.2.2.2.2.2.2))
            have hqEq : q = toFqLimb7 ((ofFqLimb7 a * ofFqLimb7 b) / bls12381Fp) :=
              ofFqLimb7_inj hqC.1 hqC.2.1 hqC.2.2.1 hqC.2.2.2.1 hqC.2.2.2.2.1 hqC.2.2.2.2.2.1
                hqCanT.1 hqCanT.2.1 hqCanT.2.2.1 hqCanT.2.2.2.1 hqCanT.2.2.2.2.1 hqCanT.2.2.2.2.2.1
                (by rw [ofFqLimb7_toFqLimb7 (Nat.lt_trans (by rw [hqVal]; exact hqC.2.2.2.2.2.2.2) bls12381Fp_lt_pow7), hqVal])
            have hrEq : r = toFqLimb7 ((ofFqLimb7 a * ofFqLimb7 b) % bls12381Fp) :=
              ofFqLimb7_inj hrC.1 hrC.2.1 hrC.2.2.1 hrC.2.2.2.1 hrC.2.2.2.2.1 hrC.2.2.2.2.2.1
                hrCanT.1 hrCanT.2.1 hrCanT.2.2.1 hrCanT.2.2.2.1 hrCanT.2.2.2.2.1 hrCanT.2.2.2.2.2.1
                (by rw [ofFqLimb7_toFqLimb7 (Nat.lt_trans (by rw [hrVal]; exact hrC.2.2.2.2.2.2.2) bls12381Fp_lt_pow7), hrVal])
            rw [hqEq, hrEq]
          · have hrf : fq7Canonical r = false := by cases h' : fq7Canonical r <;> simp_all
            simp only [hrf, Bool.false_eq_true, ↓reduceIte] at h
        · have hqf : fq7Canonical q = false := by cases h' : fq7Canonical q <;> simp_all
          simp only [hqf, Bool.false_eq_true, ↓reduceIte] at h
      · have hbf : fq7Canonical b = false := by cases h' : fq7Canonical b <;> simp_all
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hq0 : fq7Eq q fq7Zero = true
        · simp only [hq0, ↓reduceIte] at h
          rw [(fq7Eq_iff _ _).mp hq0, (fq7Eq_iff _ _).mp h]
        · have hq0f : fq7Eq q fq7Zero = false := by cases h' : fq7Eq q fq7Zero <;> simp_all
          simp only [hq0f, Bool.false_eq_true, ↓reduceIte] at h
    · have haf : fq7Canonical a = false := by cases h' : fq7Canonical a <;> simp_all
      simp only [haf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hq0 : fq7Eq q fq7Zero = true
      · simp only [hq0, ↓reduceIte] at h
        rw [(fq7Eq_iff _ _).mp hq0, (fq7Eq_iff _ _).mp h]
      · have hq0f : fq7Eq q fq7Zero = false := by cases h' : fq7Eq q fq7Zero <;> simp_all
        simp only [hq0f, Bool.false_eq_true, ↓reduceIte] at h

/-- Kernel-checked completeness of `fq7MulDivMod` across all `a b : FqLimb7` (zero `sorry`). -/
theorem fq7MulDivMod_complete (a b : FqLimb7) :
    fq7MulDivModCheck a b (fq7MulDivMod a b) = true := by
  unfold fq7MulDivModCheck fq7MulDivMod
  simp only [ofFqLimb7_bls12381Fp7]
  by_cases ha : fq7Canonical a = true
  · simp only [ha, ↓reduceIte]
    by_cases hb : fq7Canonical b = true
    · simp only [hb, ↓reduceIte]
      have haC := (fq7Canonical_iff a).mp ha
      have hbC := (fq7Canonical_iff b).mp hb
      have hProdLt : ofFqLimb7 a * ofFqLimb7 b < bls12381Fp * bls12381Fp :=
        Nat.mul_lt_mul'' haC.2.2.2.2.2.2.2 hbC.2.2.2.2.2.2.2
      have hqLt : (ofFqLimb7 a * ofFqLimb7 b) / bls12381Fp < bls12381Fp := Nat.div_lt_of_lt_mul hProdLt
      have hrLt : (ofFqLimb7 a * ofFqLimb7 b) % bls12381Fp < bls12381Fp := Nat.mod_lt _ bls12381Fp_pos
      have hqCan := fq7Canonical_toFqLimb7 hqLt
      have hrCan := fq7Canonical_toFqLimb7 hrLt
      simp only [hqCan, hrCan, ↓reduceIte]
      rw [fq14Eq_iff]
      have hqC := (fq7Canonical_iff _).mp hqCan
      have hrC := (fq7Canonical_iff _).mp hrCan
      have hfp := fq7Canonical_bls12381Fp7_limbs
      have hTopLt : bls12381Top55Bound < radix55 := by decide
      have hR : 0 < radix55 := by decide
      have hABlt : ofFqLimb7 a * ofFqLimb7 b < radix55 ^ 14 :=
        Nat.lt_trans hProdLt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bls12381Fp_sq_add_lt_pow14)
      have hQPlt : ofFqLimb7 (toFqLimb7 ((ofFqLimb7 a * ofFqLimb7 b) / bls12381Fp)) * ofFqLimb7 bls12381Fp7 < radix55 ^ 14 := by
        rw [ofFqLimb7_bls12381Fp7]
        exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hqC.2.2.2.2.2.2.2 bls12381Fp_pos)
          (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bls12381Fp_sq_add_lt_pow14)
      have hLhs := fq7MulFull_spec haC.1 haC.2.1 haC.2.2.1 haC.2.2.2.1 haC.2.2.2.2.1
        haC.2.2.2.2.2.1 (Nat.lt_trans haC.2.2.2.2.2.2.1 hTopLt)
        hbC.1 hbC.2.1 hbC.2.2.1 hbC.2.2.2.1 hbC.2.2.2.2.1
        hbC.2.2.2.2.2.1 (Nat.lt_trans hbC.2.2.2.2.2.2.1 hTopLt) hABlt
      have hQP := fq7MulFull_spec hqC.1 hqC.2.1 hqC.2.2.1 hqC.2.2.2.1 hqC.2.2.2.2.1
        hqC.2.2.2.2.2.1 (Nat.lt_trans hqC.2.2.2.2.2.2.1 hTopLt)
        hfp.1 hfp.2.1 hfp.2.2.1 hfp.2.2.2.1 hfp.2.2.2.2.1
        hfp.2.2.2.2.2.1 (Nat.lt_trans hfp.2.2.2.2.2.2 hTopLt) hQPlt
      have hRhsSum : ofFqLimb14 (fq7MulFull (toFqLimb7 ((ofFqLimb7 a * ofFqLimb7 b) / bls12381Fp)) bls12381Fp7) +
          ofFqLimb14 (fq7Extend14 (toFqLimb7 ((ofFqLimb7 a * ofFqLimb7 b) % bls12381Fp))) < radix55 ^ 14 := by
        rw [hQP.2, ofFqLimb7_bls12381Fp7, ofFqLimb14_fq7Extend14]
        exact Nat.lt_trans
          (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right hqC.2.2.2.2.2.2.2 bls12381Fp_pos)
            hrC.2.2.2.2.2.2.2)
          bls12381Fp_sq_add_lt_pow14
      have hrB : Fq14Bounded (fq7Extend14 (toFqLimb7 ((ofFqLimb7 a * ofFqLimb7 b) % bls12381Fp))) :=
        ⟨hrC.1, hrC.2.1, hrC.2.2.1, hrC.2.2.2.1, hrC.2.2.2.2.1, hrC.2.2.2.2.2.1,
         Nat.lt_trans hrC.2.2.2.2.2.2.1 hTopLt, hR, hR, hR, hR, hR, hR, hR⟩
      have hRhs := fq7Add14_spec hQP.1 hrB hRhsSum
      apply ofFqLimb14_inj hLhs.1 hRhs.1
      rw [hLhs.2, hRhs.2, hQP.2, ofFqLimb7_bls12381Fp7, ofFqLimb14_fq7Extend14,
          ofFqLimb7_toFqLimb7 (Nat.lt_trans hqLt bls12381Fp_lt_pow7),
          ofFqLimb7_toFqLimb7 (Nat.lt_trans hrLt bls12381Fp_lt_pow7)]
      have hdm := Nat.div_add_mod (ofFqLimb7 a * ofFqLimb7 b) bls12381Fp
      rw [Nat.mul_comm] at hdm
      exact hdm.symm
    · have hbf : fq7Canonical b = false := by cases h' : fq7Canonical b <;> simp_all
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      decide
  · have haf : fq7Canonical a = false := by cases h' : fq7Canonical a <;> simp_all
    simp only [haf, Bool.false_eq_true, ↓reduceIte]
    decide

attribute [circuit_guess fq7MulDivModCheck fq7MulDivMod_sound fq7MulDivMod_complete] fq7MulDivMod

/-- Exact 381-bit modular multiplication `(a * b) mod bls12381Fp` via Tier-2 `fq7MulDivMod` guess. -/
@[circuit_inline]
def fq7Mul (a b : FqLimb7) : FqLimb7 :=
  (fq7MulDivMod a b).r

/-! ### 11b.4 Real 381-Bit Tower Field (`Fp2L7`, `Fp6L7`, `Fp12L7`, `xi = 1 + u`, 100% `< 2^56`) -/

@[circuit_inline]
def fp2L7Zero : Fp2L7 := { c0 := fq7Zero, c1 := fq7Zero }

@[circuit_inline]
def fp2L7One : Fp2L7 := { c0 := fq7One, c1 := fq7Zero }

@[circuit_noinline]
def fp2L7Canonical (a : Fp2L7) : Bool :=
  if fq7Canonical a.c0 then fq7Canonical a.c1 else false

@[circuit_noinline]
def fp2L7IsZero (a : Fp2L7) : Bool :=
  if fq7IsZero a.c0 then fq7IsZero a.c1 else false

@[circuit_noinline]
def fp2L7Eq (a b : Fp2L7) : Bool :=
  if fq7Eq a.c0 b.c0 then fq7Eq a.c1 b.c1 else false

@[circuit_noinline]
def fp2L7Add (a b : Fp2L7) : Fp2L7 :=
  { c0 := fq7Add a.c0 b.c0, c1 := fq7Add a.c1 b.c1 }

@[circuit_noinline]
def fp2L7Sub (a b : Fp2L7) : Fp2L7 :=
  { c0 := fq7Sub a.c0 b.c0, c1 := fq7Sub a.c1 b.c1 }

@[circuit_noinline]
def fp2L7Neg (a : Fp2L7) : Fp2L7 :=
  { c0 := fq7Neg a.c0, c1 := fq7Neg a.c1 }

@[circuit_noinline]
def fp2L7Conj (a : Fp2L7) : Fp2L7 :=
  { c0 := a.c0, c1 := fq7Neg a.c1 }

@[circuit_inline]
def fp2L7Double (a : Fp2L7) : Fp2L7 :=
  fp2L7Add a a

@[circuit_inline]
def fp2L7Triple (a : Fp2L7) : Fp2L7 :=
  fp2L7Add (fp2L7Add a a) a

@[circuit_noinline]
def fp2L7MulByFq (a : Fp2L7) (s : FqLimb7) : Fp2L7 :=
  { c0 := fq7Mul a.c0 s, c1 := fq7Mul a.c1 s }

@[circuit_noinline]
def fp2L7Mul (a b : Fp2L7) : Fp2L7 :=
  let v0 := fq7Mul a.c0 b.c0
  let v1 := fq7Mul a.c1 b.c1
  let s0 := fq7Add a.c0 a.c1
  let s1 := fq7Add b.c0 b.c1
  let p01 := fq7Mul s0 s1
  let c0 := fq7Sub v0 v1
  let c1 := fq7Sub (fq7Sub p01 v0) v1
  { c0, c1 }

@[circuit_noinline]
def fp2L7Sqr (a : Fp2L7) : Fp2L7 :=
  let ab := fq7Mul a.c0 a.c1
  let sum := fq7Add a.c0 a.c1
  let diff := fq7Sub a.c0 a.c1
  let c0 := fq7Mul sum diff
  let c1 := fq7Add ab ab
  { c0, c1 }

/-- Multiply by BLS12-381 non-residue `ξ = 1 + u`: `(a0 + a1*u)*(1 + u) = (a0 - a1) + (a0 + a1)*u`. -/
@[circuit_noinline]
def fp2L7MulByNonResidue (a : Fp2L7) : Fp2L7 :=
  { c0 := fq7Sub a.c0 a.c1, c1 := fq7Add a.c0 a.c1 }

@[circuit_inline]
def fp6L7Zero : Fp6L7 := { c0 := fp2L7Zero, c1 := fp2L7Zero, c2 := fp2L7Zero }

@[circuit_inline]
def fp6L7One : Fp6L7 := { c0 := fp2L7One, c1 := fp2L7Zero, c2 := fp2L7Zero }

@[circuit_noinline]
def fp6L7Canonical (a : Fp6L7) : Bool :=
  if fp2L7Canonical a.c0 then
    if fp2L7Canonical a.c1 then fp2L7Canonical a.c2 else false
  else false

@[circuit_noinline]
def fp6L7IsZero (a : Fp6L7) : Bool :=
  if fp2L7IsZero a.c0 then
    if fp2L7IsZero a.c1 then fp2L7IsZero a.c2 else false
  else false

@[circuit_noinline]
def fp6L7Eq (a b : Fp6L7) : Bool :=
  if fp2L7Eq a.c0 b.c0 then
    if fp2L7Eq a.c1 b.c1 then fp2L7Eq a.c2 b.c2 else false
  else false

@[circuit_noinline]
def fp6L7Add (a b : Fp6L7) : Fp6L7 :=
  { c0 := fp2L7Add a.c0 b.c0, c1 := fp2L7Add a.c1 b.c1, c2 := fp2L7Add a.c2 b.c2 }

@[circuit_noinline]
def fp6L7Sub (a b : Fp6L7) : Fp6L7 :=
  { c0 := fp2L7Sub a.c0 b.c0, c1 := fp2L7Sub a.c1 b.c1, c2 := fp2L7Sub a.c2 b.c2 }

@[circuit_noinline]
def fp6L7Neg (a : Fp6L7) : Fp6L7 :=
  { c0 := fp2L7Neg a.c0, c1 := fp2L7Neg a.c1, c2 := fp2L7Neg a.c2 }

@[circuit_noinline]
def fp6L7MulByNonResidue (a : Fp6L7) : Fp6L7 :=
  { c0 := fp2L7MulByNonResidue a.c2, c1 := a.c0, c2 := a.c1 }

@[circuit_noinline]
def fp6L7MulByFp2 (a : Fp6L7) (s : Fp2L7) : Fp6L7 :=
  { c0 := fp2L7Mul a.c0 s, c1 := fp2L7Mul a.c1 s, c2 := fp2L7Mul a.c2 s }

@[circuit_noinline]
def fp6L7Mul (a b : Fp6L7) : Fp6L7 :=
  let v0 := fp2L7Mul a.c0 b.c0
  let v1 := fp2L7Mul a.c1 b.c1
  let v2 := fp2L7Mul a.c2 b.c2
  let t12 := fp2L7Sub (fp2L7Sub (fp2L7Mul (fp2L7Add a.c1 a.c2) (fp2L7Add b.c1 b.c2)) v1) v2
  let c0 := fp2L7Add v0 (fp2L7MulByNonResidue t12)
  let t01 := fp2L7Sub (fp2L7Sub (fp2L7Mul (fp2L7Add a.c0 a.c1) (fp2L7Add b.c0 b.c1)) v0) v1
  let c1 := fp2L7Add t01 (fp2L7MulByNonResidue v2)
  let t02 := fp2L7Sub (fp2L7Sub (fp2L7Mul (fp2L7Add a.c0 a.c2) (fp2L7Add b.c0 b.c2)) v0) v2
  let c2 := fp2L7Add t02 v1
  { c0, c1, c2 }

@[circuit_noinline]
def fp6L7MulBy01 (a : Fp6L7) (b0 b1 : Fp2L7) : Fp6L7 :=
  let aa := fp2L7Mul a.c0 b0
  let bb := fp2L7Mul a.c1 b1
  let t1 := fp2L7Add (fp2L7MulByNonResidue (fp2L7Sub (fp2L7Mul b1 (fp2L7Add a.c1 a.c2)) bb)) aa
  let t3 := fp2L7Add (fp2L7Sub (fp2L7Mul b0 (fp2L7Add a.c0 a.c2)) aa) bb
  let t2 := fp2L7Sub (fp2L7Sub (fp2L7Mul (fp2L7Add b0 b1) (fp2L7Add a.c0 a.c1)) aa) bb
  { c0 := t1, c1 := t2, c2 := t3 }

@[circuit_noinline]
def fp6L7MulBy1 (a : Fp6L7) (b1 : Fp2L7) : Fp6L7 :=
  { c0 := fp2L7MulByNonResidue (fp2L7Mul a.c2 b1)
    c1 := fp2L7Mul a.c0 b1
    c2 := fp2L7Mul a.c1 b1 }

@[circuit_noinline]
def fp6L7Frob1 (a : Fp6L7) : Fp6L7 :=
  { c0 := fp2L7Conj a.c0
    c1 := fp2L7Mul (fp2L7Conj a.c1) bls12381Frob6C1_1L7
    c2 := fp2L7Mul (fp2L7Conj a.c2) bls12381Frob6C2_1L7 }

@[circuit_inline]
def fp12L7Zero : Fp12L7 := { c0 := fp6L7Zero, c1 := fp6L7Zero }

@[circuit_inline]
def fp12L7One : Fp12L7 := { c0 := fp6L7One, c1 := fp6L7Zero }

@[circuit_noinline]
def fp12L7Canonical (a : Fp12L7) : Bool :=
  if fp6L7Canonical a.c0 then fp6L7Canonical a.c1 else false

@[circuit_noinline]
def fp12L7IsZero (a : Fp12L7) : Bool :=
  if fp6L7IsZero a.c0 then fp6L7IsZero a.c1 else false

@[circuit_noinline]
def fp12L7Eq (a b : Fp12L7) : Bool :=
  if fp6L7Eq a.c0 b.c0 then fp6L7Eq a.c1 b.c1 else false

@[circuit_noinline]
def fp12L7Conj (a : Fp12L7) : Fp12L7 :=
  { c0 := a.c0, c1 := fp6L7Neg a.c1 }

@[circuit_noinline]
def fp12L7Mul (a b : Fp12L7) : Fp12L7 :=
  let v0 := fp6L7Mul a.c0 b.c0
  let v1 := fp6L7Mul a.c1 b.c1
  let c0 := fp6L7Add v0 (fp6L7MulByNonResidue v1)
  let c1 := fp6L7Sub (fp6L7Sub (fp6L7Mul (fp6L7Add a.c0 a.c1) (fp6L7Add b.c0 b.c1)) v0) v1
  { c0, c1 }

@[circuit_noinline]
def fp12L7Sqr (a : Fp12L7) : Fp12L7 :=
  let ab := fp6L7Mul a.c0 a.c1
  let s0 := fp6L7Add a.c0 a.c1
  let s1 := fp6L7Add a.c0 (fp6L7MulByNonResidue a.c1)
  let prod := fp6L7Mul s0 s1
  let c0 := fp6L7Sub (fp6L7Sub prod ab) (fp6L7MulByNonResidue ab)
  let c1 := fp6L7Add ab ab
  { c0, c1 }

@[circuit_noinline]
def fp12L7MulBy014 (f : Fp12L7) (c0 c1 c4 : Fp2L7) : Fp12L7 :=
  let aa := fp6L7MulBy01 f.c0 c0 c1
  let bb := fp6L7MulBy1 f.c1 c4
  let o := fp2L7Add c1 c4
  let e := fp6L7MulBy01 (fp6L7Add f.c0 f.c1) c0 o
  let resC1 := fp6L7Sub (fp6L7Sub e aa) bb
  let resC0 := fp6L7Add (fp6L7MulByNonResidue bb) aa
  { c0 := resC0, c1 := resC1 }

@[circuit_noinline]
def fp12L7Frob1 (a : Fp12L7) : Fp12L7 :=
  { c0 := fp6L7Frob1 a.c0
    c1 := fp6L7MulByFp2 (fp6L7Frob1 a.c1) bls12381Frob12C1_1L7 }

@[circuit_noinline]
def fp12L7CondMul (bit : Nat) (acc base : Fp12L7) : Fp12L7 :=
  match bit with
  | 0 => acc
  | _ => fp12L7Mul acc base

/-- Fixed-width LSB-to-MSB binary exponentiation step (no early exit, so `base` advances by `2^fuel`). -/
@[circuit_noinline]
def fp12L7PowFixed : Nat → Nat → Fp12L7PowState → Fp12L7PowState
  | 0, _, st => st
  | fuel + 1, exp, st =>
    let nextAcc := fp12L7CondMul (exp % 2) st.acc st.base
    fp12L7PowFixed fuel (exp / 2) { acc := nextAcc, base := fp12L7Sqr st.base }
termination_by structural fuel => fuel

/-- Exact 64-bit exponentiation `c^|x|` (`|x| = 0xd201000000010000`) in `Fp12L7` using two `< 2^32` halves. -/
@[circuit_noinline]
def fp12L7PowX (c : Fp12L7) : Fp12L7 :=
  let lo := fp12L7PowFixed 32 bls12381XLo { acc := fp12L7One, base := c }
  (fp12L7PowFixed 32 bls12381XHi lo).acc

/-! ### 11b.5 Real 381-Bit Bowe `[x^2]P = -ψ(P)` Subgroup Check & `G1` Validation (`7 × 55`-bit) -/

@[circuit_inline]
def g1PointL7Inf : G1PointL7 :=
  { x := fq7Zero, y := fq7Zero, isInf := 1 }

@[circuit_inline]
def g1JacL7Inf : G1JacL7 :=
  { x := fq7One, y := fq7One, z := fq7Zero }

@[circuit_noinline]
def g1JacL7Double (R : G1JacL7) : G1JacL7 :=
  let a := fq7Mul R.x R.x
  let b := fq7Mul R.y R.y
  let c := fq7Mul b b
  let xb := fq7Add R.x b
  let d0 := fq7Sub (fq7Sub (fq7Mul xb xb) a) c
  let d := fq7Add d0 d0
  let e := fq7Add (fq7Add a a) a
  let f := fq7Mul e e
  let d2 := fq7Add d d
  let x3 := fq7Sub f d2
  let c2 := fq7Add c c
  let c4 := fq7Add c2 c2
  let c8 := fq7Add c4 c4
  let y3 := fq7Sub (fq7Mul e (fq7Sub d x3)) c8
  let yz := fq7Mul R.y R.z
  let z3 := fq7Add yz yz
  { x := x3, y := y3, z := z3 }

@[circuit_noinline]
def g1JacL7Add (R1 R2 : G1JacL7) : G1JacL7 :=
  if fq7IsZero R1.z then R2
  else if fq7IsZero R2.z then R1
  else
    let z1z1 := fq7Mul R1.z R1.z
    let z2z2 := fq7Mul R2.z R2.z
    let u1 := fq7Mul R1.x z2z2
    let u2 := fq7Mul R2.x z1z1
    let s1 := fq7Mul R1.y (fq7Mul R2.z z2z2)
    let s2 := fq7Mul R2.y (fq7Mul R1.z z1z1)
    let h := fq7Sub u2 u1
    let r := fq7Sub s2 s1
    if fq7IsZero h then
      if fq7IsZero r then g1JacL7Double R1 else g1JacL7Inf
    else
      let hh := fq7Mul h h
      let hhh := fq7Mul h hh
      let v := fq7Mul u1 hh
      let x3 := fq7Sub (fq7Sub (fq7Mul r r) hhh) (fq7Add v v)
      let y3 := fq7Sub (fq7Mul r (fq7Sub v x3)) (fq7Mul s1 hhh)
      let z3 := fq7Mul (fq7Mul R1.z R2.z) h
      { x := x3, y := y3, z := z3 }

@[circuit_noinline]
def g1JacL7ScalarMulMsb (k : Nat) : Nat → Nat → G1JacL7 → G1JacL7 → G1JacL7
  | 0, _, _, acc => acc
  | fuel + 1, bitMask, base, acc =>
    let dbl := g1JacL7Double acc
    let bit := (k / bitMask) % 2
    if bit == 1 then
      g1JacL7ScalarMulMsb k fuel (bitMask / 2) base (g1JacL7Add dbl base)
    else
      g1JacL7ScalarMulMsb k fuel (bitMask / 2) base dbl
termination_by structural fuel => fuel

/-- Inversion-free `[|x|]base` in `G1JacL7` split across `bls12381XHi` (31 steps) + `bls12381XLo` (32 steps). -/
@[circuit_noinline]
def g1JacL7ScalarMulX (base : G1JacL7) : G1JacL7 :=
  let hi := g1JacL7ScalarMulMsb bls12381XHi 31 1073741824 base base
  g1JacL7ScalarMulMsb bls12381XLo 32 2147483648 base hi

/-- Real 381-bit Bowe 2019/814 prime-order `G1` subgroup membership check `[x^2]P = -ψ(P)` in `7 × 55`-bit limbs. -/
@[circuit_noinline]
def g1InSubgroupL7 (P : G1PointL7) : Bool :=
  if P.isInf == 1 then true
  else
    let pJac : G1JacL7 := { x := P.x, y := P.y, z := fq7One }
    let xP := g1JacL7ScalarMulX pJac
    let x2P := g1JacL7ScalarMulX xP
    if fq7IsZero x2P.z then false
    else
      let z2 := fq7Mul x2P.z x2P.z
      let z3 := fq7Mul z2 x2P.z
      let psiX := fq7Mul (fq7Mul bls12381EndoBeta7 P.x) z2
      let negY := fq7Mul (fq7Neg P.y) z3
      if fq7Eq x2P.x psiX then fq7Eq x2P.y negY else false

/-- Full real 381-bit `G1` validation in `7 × 55`-bit limbs: strict infinity, canonical `Fq`,
on-curve `y^2 = x^3 + 4 (mod bls12381Fp)`, and Bowe `[x^2]P = -ψ(P)` prime-order subgroup check. -/
@[circuit_noinline]
def g1ValidateL7 (P : G1PointL7) : Bool :=
  if P.isInf == 1 then
    if fq7IsZero P.x then fq7IsZero P.y else false
  else if P.isInf == 0 then
    if fq7Canonical P.x then
      if fq7Canonical P.y then
        if fq7IsZero P.x then
          if fq7IsZero P.y then false
          else
            let y2 := fq7Mul P.y P.y
            let x3 := fq7Mul (fq7Mul P.x P.x) P.x
            let rhs := fq7Add x3 fq7Four
            if fq7Eq y2 rhs then g1InSubgroupL7 P else false
        else
          let y2 := fq7Mul P.y P.y
          let x3 := fq7Mul (fq7Mul P.x P.x) P.x
          let rhs := fq7Add x3 fq7Four
          if fq7Eq y2 rhs then g1InSubgroupL7 P else false
      else false
    else false
  else false

/-! ### 11b.6 Real 381-Bit Optimal Ate Miller Loop & Final Exponentiation (`7 × 55`-bit) -/

@[circuit_noinline]
def g2DoubleStepL7 (R : G2ProjL7) : EllStepL7 :=
  let a := fp2L7MulByFq (fp2L7Mul R.x R.y) bls12381TwoInv7
  let b := fp2L7Sqr R.y
  let c := fp2L7Sqr R.z
  let e := fp2L7Mul bls12381BTwistL7 (fp2L7Triple c)
  let f := fp2L7Triple e
  let g := fp2L7MulByFq (fp2L7Add b f) bls12381TwoInv7
  let h := fp2L7Sub (fp2L7Sqr (fp2L7Add R.y R.z)) (fp2L7Add b c)
  let i := fp2L7Sub e b
  let j := fp2L7Sqr R.x
  let e2 := fp2L7Sqr e
  let nx := fp2L7Mul a (fp2L7Sub b f)
  let ny := fp2L7Sub (fp2L7Sqr g) (fp2L7Triple e2)
  let nz := fp2L7Mul b h
  let j3 := fp2L7Triple j
  let negH := fp2L7Neg h
  { next := { x := nx, y := ny, z := nz }, coeff := { c0 := i, c1 := j3, c2 := negH } }

@[circuit_noinline]
def g2AddStepL7 (R : G2ProjL7) (Q : G2PointL7) : EllStepL7 :=
  let theta := fp2L7Sub R.y (fp2L7Mul Q.y R.z)
  let lam := fp2L7Sub R.x (fp2L7Mul Q.x R.z)
  let c := fp2L7Sqr theta
  let d := fp2L7Sqr lam
  let e := fp2L7Mul lam d
  let f := fp2L7Mul R.z c
  let g := fp2L7Mul R.x d
  let h := fp2L7Sub (fp2L7Add e f) (fp2L7Double g)
  let nx := fp2L7Mul lam h
  let ny := fp2L7Sub (fp2L7Mul theta (fp2L7Sub g h)) (fp2L7Mul e R.y)
  let nz := fp2L7Mul R.z e
  let j := fp2L7Sub (fp2L7Mul theta Q.x) (fp2L7Mul lam Q.y)
  let negTheta := fp2L7Neg theta
  { next := { x := nx, y := ny, z := nz }, coeff := { c0 := j, c1 := negTheta, c2 := lam } }

@[circuit_noinline]
def evalLineL7 (f : Fp12L7) (coeff : EllCoeffL7) (P : G1PointL7) : Fp12L7 :=
  if P.isInf == 1 then f
  else
    let c1 := fp2L7MulByFq coeff.c1 P.x
    let c2 := fp2L7MulByFq coeff.c2 P.y
    fp12L7MulBy014 f coeff.c0 c1 c2

@[circuit_noinline]
def doubleAndEvalL7 (qIsInf : Nat) (P : G1PointL7) (T : G2ProjL7) (f : Fp12L7) : SingleMillerOutL7 :=
  if P.isInf == 0 then
    if qIsInf == 0 then
      let s := g2DoubleStepL7 T
      { f := evalLineL7 f s.coeff P, t := s.next }
    else { f, t := T }
  else { f, t := T }

@[circuit_noinline]
def addAndEvalL7 (P : G1PointL7) (Q : G2PointL7) (T : G2ProjL7) (f : Fp12L7) : SingleMillerOutL7 :=
  if P.isInf == 0 then
    if Q.isInf == 0 then
      let s := g2AddStepL7 T Q
      { f := evalLineL7 f s.coeff P, t := s.next }
    else { f, t := T }
  else { f, t := T }

@[circuit_noinline]
def millerLoop2L7Walk (k : Nat) : Nat → Nat →
    G1PointL7 → G1PointL7 → G2PointL7 → G2PointL7 → MillerStateL7 → MillerStateL7
  | 0, _, _, _, _, _, st => st
  | fuel + 1, bitMask, P0, P1, Q0, Q1, st =>
    let f0 := fp12L7Sqr st.f
    let o0 := doubleAndEvalL7 Q0.isInf P0 st.t0 f0
    let o1 := doubleAndEvalL7 Q1.isInf P1 st.t1 o0.f
    let bit := (k / bitMask) % 2
    if bit == 1 then
      let a0 := addAndEvalL7 P0 Q0 o0.t o1.f
      let a1 := addAndEvalL7 P1 Q1 o1.t a0.f
      millerLoop2L7Walk k fuel (bitMask / 2) P0 P1 Q0 Q1 { f := a1.f, t0 := a0.t, t1 := a1.t }
    else
      millerLoop2L7Walk k fuel (bitMask / 2) P0 P1 Q0 Q1 { f := o1.f, t0 := o0.t, t1 := o1.t }
termination_by structural fuel => fuel

/-- Real 381-bit optimal Ate 2-pairing Miller loop over `|x| = 0xd201000000010000` in `7 × 55`-bit limbs
(100% `< 2^56`, zero ROM, bit-for-bit equal to `millerLoop2Binary bls12381PairingParams`). -/
@[circuit_noinline]
def millerLoop2L7 (P0 : G1PointL7) (Q0 : G2PointL7) (P1 : G1PointL7) (Q1 : G2PointL7) : Fp12L7 :=
  let t0Init : G2ProjL7 := { x := Q0.x, y := Q0.y, z := fp2L7One }
  let t1Init : G2ProjL7 := { x := Q1.x, y := Q1.y, z := fp2L7One }
  let stHi := millerLoop2L7Walk bls12381XHi 31 1073741824 P0 P1 Q0 Q1
    { f := fp12L7One, t0 := t0Init, t1 := t1Init }
  let stLo := millerLoop2L7Walk bls12381XLo 32 2147483648 P0 P1 Q0 Q1 stHi
  fp12L7Conj stLo.f

/-- Real 381-bit residue-witnessed final exponentiation check (`conj(f) == f * c^q * c^{|x|}`)
in `7 × 55`-bit limbs (100% `< 2^56`, zero inversions). -/
@[circuit_noinline]
def verifyFinalExpWitnessL7 (f c : Fp12L7) : Nat :=
  if fp12L7IsZero f then 0
  else if fp12L7Canonical c then
    if fp12L7IsZero c then 0
    else
      let fConj := fp12L7Conj f
      let cLoop := fp12L7PowX c
      let cFrob1 := fp12L7Frob1 c
      let rhs := fp12L7Mul f (fp12L7Mul cFrob1 cLoop)
      if fp12L7Eq fConj rhs then 1 else 0
  else 0

/-- **Production Real 381-Bit BLS12-381 `7 × 55`-Bit 2-Pairing Verifier (`pairingCheckBLS12381L7`)**:
enforces `7 × 55`-bit canonicality (`< bls12381Fp`), strict infinity, curve equation `y^2 = x^3 + 4`,
Bowe `[x^2]P = -ψ(P)` prime-order `G1` subgroup membership on BOTH points, full 381-bit optimal Ate
Miller loop, and residue-witnessed final exponentiation. -/
@[circuit_noinline]
def pairingCheckBLS12381L7 (pair : AffinePairBLS12381L7) (Q0 Q1 : G2PointL7) (c : Fp12L7) : Nat :=
  if g1ValidateL7 pair.a then
    if g1ValidateL7 pair.b then
      let f := millerLoop2L7 pair.a Q0 pair.b Q1
      verifyFinalExpWitnessL7 f c
    else 0
  else 0

/-! ### 11b.7 Production Real 381-Bit Entrypoints & `KzgPackedPure` Terminal Binding -/

/-- **Entrypoint 4 (`entryPairingCheckBLS12381`)**: production real 381-bit `bls12381PairingParams`
(`7 × 55`-bit `< 2^56` non-native `Fq` limbs, Bowe `[x^2]P = -ψ(P)` prime-order `G1` subgroup check,
residue-witnessed final exp) pinned to the authenticated Filecoin `challenge_19` G2 SRS anchors
`(bls12381G2GenL7, filecoinTauG2L7)`. Zero ROM, `outputs = 0` (`assertOk`). -/
def entryPairingCheckBLS12381 (pair : AffinePairBLS12381L7) (c : Fp12L7) : Nat :=
  pairingCheckBLS12381L7 pair bls12381G2GenL7 filecoinTauG2L7 c

/-- Exact 32-byte ASCII domain tag `"ix/aiur/kzg/terminal-pairing/v1\0"` binding the terminal
pairing check to `IXAUKG01` policy digest, normalized root claim digest, narrow key digest, stage,
and folded narrow-stage commitment `(A, B)`. -/
def terminalPairingDomainBytes : ByteList :=
  .cons 105 (.cons 120 (.cons 47 (.cons 97 (.cons 105 (.cons 117 (.cons 114 (.cons 47
  (.cons 107 (.cons 122 (.cons 103 (.cons 47 (.cons 116 (.cons 101 (.cons 114 (.cons 109
  (.cons 105 (.cons 110 (.cons 97 (.cons 108 (.cons 45 (.cons 112 (.cons 97 (.cons 105
  (.cons 114 (.cons 105 (.cons 110 (.cons 103 (.cons 47 (.cons 118 (.cons 49 (.cons 0 .nil)))))))))))))))))))))))))))))))

/-- Canonical 49-byte LE serialization of `FqLimb7` (7 bytes per 55-bit limb, all divisions `< 2^55`). -/
def fq7ToLeBytes (a : FqLimb7) : ByteList :=
  byteAppend (natToLeBytes 7 a.l0)
    (byteAppend (natToLeBytes 7 a.l1)
    (byteAppend (natToLeBytes 7 a.l2)
    (byteAppend (natToLeBytes 7 a.l3)
    (byteAppend (natToLeBytes 7 a.l4)
    (byteAppend (natToLeBytes 7 a.l5) (natToLeBytes 7 a.l6))))))

/-- Canonical 99-byte serialization of `G1PointL7` (`x (49B) || y (49B) || isInf (1B)`). -/
def g1PointL7ToBytes (P : G1PointL7) : ByteList :=
  byteAppend (fq7ToLeBytes P.x) (byteAppend (fq7ToLeBytes P.y) (.cons P.isInf .nil))

/-- Exact BLAKE3 binding digest tying `IXAUKG01` `policyDigest`, normalized `rootClaimDigest`,
`narrowKeyDigest`, `stage`, and narrow-stage deferred pairing commitment `(pair.a, pair.b)`. -/
def terminalClaimBindingDigest
    (policyDigest rootClaimDigest narrowKeyDigest : DigestWords)
    (stage : Nat) (pair : AffinePairBLS12381L7) : DigestWords :=
  let payload :=
    byteAppend terminalPairingDomainBytes
      (byteAppend (digestWordsToBytes policyDigest)
      (byteAppend (digestWordsToBytes rootClaimDigest)
      (byteAppend (digestWordsToBytes narrowKeyDigest)
      (byteAppend (natToLeBytes 4 stage)
      (byteAppend (g1PointL7ToBytes pair.a) (g1PointL7ToBytes pair.b))))))
  blake3HashWords payload

/-- Zero check on `DigestWords` (used to reject degenerate all-zero policy/key digests).
Out of line, like `digestCanonicalL7` and `digestEqL7` below: the terminal entry tests these
in `if` conditions, and an inlined branching test there duplicates the rest of the entry
once per path, which multiplies the lowered code size. -/
@[circuit_noinline]
def digestWordsIsZero (d : DigestWords) : Bool :=
  if d.d0 == 0 then
    if d.d1 == 0 then
      if d.d2 == 0 then
        if d.d3 == 0 then
          if d.d4 == 0 then
            if d.d5 == 0 then
              if d.d6 == 0 then d.d7 == 0 else false
            else false
          else false
        else false
      else false
    else false
  else false

/-- `KzgWire.digestWordsCanonical`, kept out of line (see `digestWordsIsZero`). -/
@[circuit_noinline]
def digestCanonicalL7 (d : DigestWords) : Nat := digestWordsCanonical d

/-- `KzgWire.digestWordsEq`, kept out of line (see `digestWordsIsZero`). -/
@[circuit_noinline]
def digestEqL7 (a b : DigestWords) : Nat := digestWordsEq a b

/-- **Entrypoint 5 (`entryTerminalPairingBLS12381`)**: full real 381-bit BLS12-381 terminal
PLONK-SCS export (`outputs = 0`, 100% `< 2^56`) binding:
1. Terminal `stage` (`2 ≤ stage < 2^32`),
2. Canonical non-zero `IXAUKG01` `policyDigest` and narrow-stage `IXAUSK02` `narrowKeyDigest`,
3. Canonical normalized `rootClaimDigest` (from `KzgPackedPure.statementFromLimbs`),
4. Exact BLAKE3 binding tag `expectedBinding == terminalClaimBindingDigest(...)`, and
5. Real 381-bit `7 × 55`-bit Filecoin-anchored `entryPairingCheckBLS12381` (Bowe `[x^2]P = -ψ(P)`
   subgroup check + optimal Ate Miller loop + residue-witnessed final exponentiation)! -/
def entryTerminalPairingBLS12381
    (policyDigest rootClaimDigest narrowKeyDigest expectedBinding : DigestWords)
    (stage : Nat) (pair : AffinePairBLS12381L7) (c : Fp12L7) : Nat :=
  if 2 ≤ stage then
    if stage < u32BoundL7 then
      if digestCanonicalL7 policyDigest == 1 then
        if digestCanonicalL7 rootClaimDigest == 1 then
          if digestCanonicalL7 narrowKeyDigest == 1 then
            if digestCanonicalL7 expectedBinding == 1 then
              if digestWordsIsZero policyDigest then 0
              else if digestWordsIsZero narrowKeyDigest then 0
              else
                let tag := terminalClaimBindingDigest policyDigest rootClaimDigest
                  narrowKeyDigest stage pair
                if digestEqL7 tag expectedBinding == 1 then
                  entryPairingCheckBLS12381 pair c
                else 0
            else 0
          else 0
        else 0
      else 0
    else 0
  else 0

/-- **Flat-ABI Entrypoint (`entryTerminalPairingBLS12381Flat`)**: `entryTerminalPairingBLS12381`
with its 147 arguments flattened to `Nat` words for `ixcc-aiur` / `plonk_export`, in declaration
order: `policyDigest`, `rootClaimDigest`, `narrowKeyDigest`, `expectedBinding` (8 `u32` words each),
`stage`, `A.x`, `A.y` (7 limbs each), `A.isInf`, `B.x`, `B.y`, `B.isInf`, then the 12 `Fp12` residue
coordinates of `c` (7 limbs each, `c0.c0.c0, c0.c0.c1, c0.c1.c0, ..., c1.c2.c1`). -/
def entryTerminalPairingBLS12381Flat
    (p0 p1 p2 p3 p4 p5 p6 p7 r0 r1 r2 r3 r4 r5 r6 r7 : Nat)
    (k0 k1 k2 k3 k4 k5 k6 k7 e0 e1 e2 e3 e4 e5 e6 e7 : Nat) (stage : Nat)
    (ax0 ax1 ax2 ax3 ax4 ax5 ax6 ay0 ay1 ay2 ay3 ay4 ay5 ay6 aInf : Nat)
    (bx0 bx1 bx2 bx3 bx4 bx5 bx6 bY0 bY1 bY2 bY3 bY4 bY5 bY6 bInf : Nat)
    (c0_0 c0_1 c0_2 c0_3 c0_4 c0_5 c0_6 : Nat)
    (c1_0 c1_1 c1_2 c1_3 c1_4 c1_5 c1_6 : Nat)
    (c2_0 c2_1 c2_2 c2_3 c2_4 c2_5 c2_6 : Nat)
    (c3_0 c3_1 c3_2 c3_3 c3_4 c3_5 c3_6 : Nat)
    (c4_0 c4_1 c4_2 c4_3 c4_4 c4_5 c4_6 : Nat)
    (c5_0 c5_1 c5_2 c5_3 c5_4 c5_5 c5_6 : Nat)
    (c6_0 c6_1 c6_2 c6_3 c6_4 c6_5 c6_6 : Nat)
    (c7_0 c7_1 c7_2 c7_3 c7_4 c7_5 c7_6 : Nat)
    (c8_0 c8_1 c8_2 c8_3 c8_4 c8_5 c8_6 : Nat)
    (c9_0 c9_1 c9_2 c9_3 c9_4 c9_5 c9_6 : Nat)
    (c10_0 c10_1 c10_2 c10_3 c10_4 c10_5 c10_6 : Nat)
    (c11_0 c11_1 c11_2 c11_3 c11_4 c11_5 c11_6 : Nat) : Nat :=
  let policyDigest : DigestWords := { d0 := p0, d1 := p1, d2 := p2, d3 := p3, d4 := p4, d5 := p5, d6 := p6, d7 := p7 }
  let rootClaimDigest : DigestWords := { d0 := r0, d1 := r1, d2 := r2, d3 := r3, d4 := r4, d5 := r5, d6 := r6, d7 := r7 }
  let narrowKeyDigest : DigestWords := { d0 := k0, d1 := k1, d2 := k2, d3 := k3, d4 := k4, d5 := k5, d6 := k6, d7 := k7 }
  let expectedBinding : DigestWords := { d0 := e0, d1 := e1, d2 := e2, d3 := e3, d4 := e4, d5 := e5, d6 := e6, d7 := e7 }
  let pair : AffinePairBLS12381L7 :=
    { a := { x := { l0 := ax0, l1 := ax1, l2 := ax2, l3 := ax3, l4 := ax4, l5 := ax5, l6 := ax6 }, y := { l0 := ay0, l1 := ay1, l2 := ay2, l3 := ay3, l4 := ay4, l5 := ay5, l6 := ay6 }, isInf := aInf }
      b := { x := { l0 := bx0, l1 := bx1, l2 := bx2, l3 := bx3, l4 := bx4, l5 := bx5, l6 := bx6 }, y := { l0 := bY0, l1 := bY1, l2 := bY2, l3 := bY3, l4 := bY4, l5 := bY5, l6 := bY6 }, isInf := bInf } }
  let f0 : FqLimb7 := { l0 := c0_0, l1 := c0_1, l2 := c0_2, l3 := c0_3, l4 := c0_4, l5 := c0_5, l6 := c0_6 }
  let f1 : FqLimb7 := { l0 := c1_0, l1 := c1_1, l2 := c1_2, l3 := c1_3, l4 := c1_4, l5 := c1_5, l6 := c1_6 }
  let f2 : FqLimb7 := { l0 := c2_0, l1 := c2_1, l2 := c2_2, l3 := c2_3, l4 := c2_4, l5 := c2_5, l6 := c2_6 }
  let f3 : FqLimb7 := { l0 := c3_0, l1 := c3_1, l2 := c3_2, l3 := c3_3, l4 := c3_4, l5 := c3_5, l6 := c3_6 }
  let f4 : FqLimb7 := { l0 := c4_0, l1 := c4_1, l2 := c4_2, l3 := c4_3, l4 := c4_4, l5 := c4_5, l6 := c4_6 }
  let f5 : FqLimb7 := { l0 := c5_0, l1 := c5_1, l2 := c5_2, l3 := c5_3, l4 := c5_4, l5 := c5_5, l6 := c5_6 }
  let f6 : FqLimb7 := { l0 := c6_0, l1 := c6_1, l2 := c6_2, l3 := c6_3, l4 := c6_4, l5 := c6_5, l6 := c6_6 }
  let f7 : FqLimb7 := { l0 := c7_0, l1 := c7_1, l2 := c7_2, l3 := c7_3, l4 := c7_4, l5 := c7_5, l6 := c7_6 }
  let f8 : FqLimb7 := { l0 := c8_0, l1 := c8_1, l2 := c8_2, l3 := c8_3, l4 := c8_4, l5 := c8_5, l6 := c8_6 }
  let f9 : FqLimb7 := { l0 := c9_0, l1 := c9_1, l2 := c9_2, l3 := c9_3, l4 := c9_4, l5 := c9_5, l6 := c9_6 }
  let f10 : FqLimb7 := { l0 := c10_0, l1 := c10_1, l2 := c10_2, l3 := c10_3, l4 := c10_4, l5 := c10_5, l6 := c10_6 }
  let f11 : FqLimb7 := { l0 := c11_0, l1 := c11_1, l2 := c11_2, l3 := c11_3, l4 := c11_4, l5 := c11_5, l6 := c11_6 }
  let c : Fp12L7 :=
    { c0 := { c0 := { c0 := f0, c1 := f1 }, c1 := { c0 := f2, c1 := f3 }, c2 := { c0 := f4, c1 := f5 } }
      c1 := { c0 := { c0 := f6, c1 := f7 }, c1 := { c0 := f8, c1 := f9 }, c2 := { c0 := f10, c1 := f11 } } }
  entryTerminalPairingBLS12381 policyDigest rootClaimDigest narrowKeyDigest expectedBinding stage pair c

/-- **Flat-ABI Pairing Entrypoint (`entryPairingCheckBLS12381Flat`)**: `entryPairingCheckBLS12381`
with its 114 arguments flattened to `Nat` words (the last 114 words of
`entryTerminalPairingBLS12381Flat`): `A.x`, `A.y` (7 limbs each), `A.isInf`, `B.x`, `B.y`,
`B.isInf`, then the 12 `Fp12` residue coordinates of `c` (7 limbs each). This is the terminal
circuit without the BLAKE3 claim binding, used to measure the pairing on its own. -/
def entryPairingCheckBLS12381Flat
    (ax0 ax1 ax2 ax3 ax4 ax5 ax6 ay0 ay1 ay2 ay3 ay4 ay5 ay6 aInf : Nat)
    (bx0 bx1 bx2 bx3 bx4 bx5 bx6 bY0 bY1 bY2 bY3 bY4 bY5 bY6 bInf : Nat)
    (c0_0 c0_1 c0_2 c0_3 c0_4 c0_5 c0_6 : Nat)
    (c1_0 c1_1 c1_2 c1_3 c1_4 c1_5 c1_6 : Nat)
    (c2_0 c2_1 c2_2 c2_3 c2_4 c2_5 c2_6 : Nat)
    (c3_0 c3_1 c3_2 c3_3 c3_4 c3_5 c3_6 : Nat)
    (c4_0 c4_1 c4_2 c4_3 c4_4 c4_5 c4_6 : Nat)
    (c5_0 c5_1 c5_2 c5_3 c5_4 c5_5 c5_6 : Nat)
    (c6_0 c6_1 c6_2 c6_3 c6_4 c6_5 c6_6 : Nat)
    (c7_0 c7_1 c7_2 c7_3 c7_4 c7_5 c7_6 : Nat)
    (c8_0 c8_1 c8_2 c8_3 c8_4 c8_5 c8_6 : Nat)
    (c9_0 c9_1 c9_2 c9_3 c9_4 c9_5 c9_6 : Nat)
    (c10_0 c10_1 c10_2 c10_3 c10_4 c10_5 c10_6 : Nat)
    (c11_0 c11_1 c11_2 c11_3 c11_4 c11_5 c11_6 : Nat) : Nat :=
  let pair : AffinePairBLS12381L7 :=
    { a := { x := { l0 := ax0, l1 := ax1, l2 := ax2, l3 := ax3, l4 := ax4, l5 := ax5, l6 := ax6 }, y := { l0 := ay0, l1 := ay1, l2 := ay2, l3 := ay3, l4 := ay4, l5 := ay5, l6 := ay6 }, isInf := aInf }
      b := { x := { l0 := bx0, l1 := bx1, l2 := bx2, l3 := bx3, l4 := bx4, l5 := bx5, l6 := bx6 }, y := { l0 := bY0, l1 := bY1, l2 := bY2, l3 := bY3, l4 := bY4, l5 := bY5, l6 := bY6 }, isInf := bInf } }
  let f0 : FqLimb7 := { l0 := c0_0, l1 := c0_1, l2 := c0_2, l3 := c0_3, l4 := c0_4, l5 := c0_5, l6 := c0_6 }
  let f1 : FqLimb7 := { l0 := c1_0, l1 := c1_1, l2 := c1_2, l3 := c1_3, l4 := c1_4, l5 := c1_5, l6 := c1_6 }
  let f2 : FqLimb7 := { l0 := c2_0, l1 := c2_1, l2 := c2_2, l3 := c2_3, l4 := c2_4, l5 := c2_5, l6 := c2_6 }
  let f3 : FqLimb7 := { l0 := c3_0, l1 := c3_1, l2 := c3_2, l3 := c3_3, l4 := c3_4, l5 := c3_5, l6 := c3_6 }
  let f4 : FqLimb7 := { l0 := c4_0, l1 := c4_1, l2 := c4_2, l3 := c4_3, l4 := c4_4, l5 := c4_5, l6 := c4_6 }
  let f5 : FqLimb7 := { l0 := c5_0, l1 := c5_1, l2 := c5_2, l3 := c5_3, l4 := c5_4, l5 := c5_5, l6 := c5_6 }
  let f6 : FqLimb7 := { l0 := c6_0, l1 := c6_1, l2 := c6_2, l3 := c6_3, l4 := c6_4, l5 := c6_5, l6 := c6_6 }
  let f7 : FqLimb7 := { l0 := c7_0, l1 := c7_1, l2 := c7_2, l3 := c7_3, l4 := c7_4, l5 := c7_5, l6 := c7_6 }
  let f8 : FqLimb7 := { l0 := c8_0, l1 := c8_1, l2 := c8_2, l3 := c8_3, l4 := c8_4, l5 := c8_5, l6 := c8_6 }
  let f9 : FqLimb7 := { l0 := c9_0, l1 := c9_1, l2 := c9_2, l3 := c9_3, l4 := c9_4, l5 := c9_5, l6 := c9_6 }
  let f10 : FqLimb7 := { l0 := c10_0, l1 := c10_1, l2 := c10_2, l3 := c10_3, l4 := c10_4, l5 := c10_5, l6 := c10_6 }
  let f11 : FqLimb7 := { l0 := c11_0, l1 := c11_1, l2 := c11_2, l3 := c11_3, l4 := c11_4, l5 := c11_5, l6 := c11_6 }
  let c : Fp12L7 :=
    { c0 := { c0 := { c0 := f0, c1 := f1 }, c1 := { c0 := f2, c1 := f3 }, c2 := { c0 := f4, c1 := f5 } }
      c1 := { c0 := { c0 := f6, c1 := f7 }, c1 := { c0 := f8, c1 := f9 }, c2 := { c0 := f10, c1 := f11 } } }
  entryPairingCheckBLS12381 pair c

/-- **End-to-End Bound Narrow-to-Terminal BLS12-381 Verifier (`verifyTerminalBLS12381Bound`)**:
directly composes `KzgPackedPure.verifyAccumulatorV1 bls12381CurveParams` (verifying the normalized
root claim digest `(statementLow, statementHigh)`, `IXAUKG01` policy digest & anchors, `stage ≥ 2`,
`keyDigest == policy.bnDigest`, `IXAUCL01` narrow claims, `IXAUSP01` narrow packed-SHPLONK proof,
and folded narrow commitment pair `(acc.a, acc.b)`) with the real 381-bit `7 × 55`-bit
`pairingCheckBLS12381L7`! -/
def verifyTerminalBLS12381Bound
    (cfg : KzgPackedPure.FinalConfig) (key : PackedKey)
    (statementLow statementHigh : Nat)
    (policyBytes claimsBytes proofBytes : ByteList)
    (Q0 Q1 : G2PointL7) (c : Fp12L7) : Nat :=
  let acc := KzgPackedPure.verifyAccumulatorV1 bls12381CurveParams cfg key
    statementLow statementHigh policyBytes claimsBytes proofBytes
  if acc.ok == 1 then
    let pairL7 : AffinePairBLS12381L7 := { a := toG1L7 acc.a, b := toG1L7 acc.b }
    pairingCheckBLS12381L7 pairL7 Q0 Q1 c
  else 0

/-- Filecoin `challenge_19`-anchored specialization of `verifyTerminalBLS12381Bound`. -/
def verifyTerminalBLS12381Filecoin
    (cfg : KzgPackedPure.FinalConfig) (key : PackedKey)
    (statementLow statementHigh : Nat)
    (policyBytes claimsBytes proofBytes : ByteList)
    (c : Fp12L7) : Nat :=
  verifyTerminalBLS12381Bound cfg key statementLow statementHigh
    policyBytes claimsBytes proofBytes bls12381G2GenL7 filecoinTauG2L7 c

/-! ### 11b.8 Native-`Fr` PLONK-SCS Merged-Final-Exp BLS12-381 Parity Specification

Exact pure-Lean mathematical counterpart of the direct native-`Fr` 381-bit BLS12-381
terminal pairing PLONK-SCS circuit (`crates/proof-compression/src/aiur_backend/plonk/native/bls12_381_pairing/`),
which brings the real 381-bit BLS12-381 pairing verification circuit from `4.42e9` wires
down to `2,060,096` wires / `1,777,510` gates / domain `2^21` (`128×` below Filecoin
`challenge_19`'s `2^28 - 2` SRS cap):
- Public inputs: two canonical 128-bit LE halves `(bindingLo, bindingHi)` of
  `terminalClaimBindingDigest policyDigest rootClaimDigest narrowKeyDigest stage pair`
  (matching `IxPlonkVerifier.sol` and `KzgPackedPure.statementFromLimbs`).
- Merged Hilbert-90 `Fp6*`-scaled final exponentiation equation
  `f * s * d^q * d^{|x|} == 1` (`d ∈ Fp12`, `s ∈ Fp6`), which unconditionally enforces
  `f ≠ 0`, `d ≠ 0`, `s ≠ 0`, and `f^{(q^12 - 1)/r} = 1` with zero field inversions and is
  invariant under normalized `G2` line scaling by any `u ∈ Fp6*`! -/

/-- Merged Hilbert-90 `Fp6*`-scaled BLS12-381 final exponentiation check:
checks canonical `d ∈ Fp12`, canonical `s ∈ Fp6`, and `f * s * d^q * d^{|x|} == 1`.
Unlike `verifyFinalExpWitnessFp6`, `f ≠ 0`, `d ≠ 0`, and `s ≠ 0` are implied
automatically by the unit equation `= 1`. -/
def verifyFinalExpMergedBLS12381 (f d : Fp12) (s : Fp6) : Nat :=
  let q := bls12381Fp
  if fp12Canonical q d then
    if fp6Canonical q s then
      let fs := fp12Mul q 1 f (fp12OfFp6 s)
      let dFrob1 := fp12Frob1 bls12381PairingParams d
      let dPowX := fp12Pow q 1 bls12381PairingParams.loopBits d bls12381PairingParams.loopExp
      let lhs := fp12Mul q 1 fs (fp12Mul q 1 dFrob1 dPowX)
      if fp12Eq lhs fp12One then 1 else 0
    else 0
  else 0

/-- Exact pure-Lean parity entrypoint matching the direct native-`Fr` `2^21`-domain
BLS12-381 terminal pairing PLONK-SCS circuit:
1. Unpacks the 2 public inputs `(bindingLo, bindingHi)` (`< 2^128`) into a 32-byte
   `DigestWords` via `KzgPackedPure.statementFromLimbs` (exact `IxPlonkVerifier.sol` layout);
2. Enforces `2 ≤ stage < 2^32`, canonical non-zero `policyDigest` & `narrowKeyDigest`,
   canonical `rootClaimDigest`, and exact 330-byte BLAKE3 binding tag match;
3. Validates both `A` and `B` via `g1ValidateL7` (canonical `< q`, canonical infinity,
   `y^2 = x^3 + 4`, and Bowe `[x^2]P = -ψ(P)` prime-order subgroup membership);
4. Verifies `f * s * d^q * d^{|x|} == 1` against the Filecoin `challenge_19` `G2` anchors
   `(bls12381G2Gen, filecoinTauG2)`. -/
def entryTerminalPairingMergedBLS12381
    (policyDigest rootClaimDigest narrowKeyDigest : DigestWords)
    (bindingLo bindingHi stage : Nat)
    (pair : AffinePairBLS12381L7) (d : Fp12) (s : Fp6) : Nat :=
  let stmt := KzgPackedPure.statementFromLimbs bindingLo bindingHi
  if stmt.1 == 1 then
    if 2 ≤ stage then
      if stage < u32BoundL7 then
        if digestCanonicalL7 policyDigest == 1 then
          if digestCanonicalL7 rootClaimDigest == 1 then
            if digestCanonicalL7 narrowKeyDigest == 1 then
              if digestWordsIsZero policyDigest then 0
              else if digestWordsIsZero narrowKeyDigest then 0
              else
                let tag := terminalClaimBindingDigest policyDigest rootClaimDigest
                  narrowKeyDigest stage pair
                if digestEqL7 tag stmt.2 == 1 then
                  if g1ValidateL7 pair.a then
                    if g1ValidateL7 pair.b then
                      let f := millerLoop2Binary bls12381PairingParams
                        (ofG1L7 pair.a) bls12381PairingParams.g2Gen
                        (ofG1L7 pair.b) (ofG2L7 filecoinTauG2L7)
                      verifyFinalExpMergedBLS12381 f d s
                    else 0
                  else 0
                else 0
            else 0
          else 0
        else 0
      else 0
    else 0
  else 0

/-! ## Section 12: Cryptographic Ground-Truth `#guard` Suite (`ark-bn254` & `ark-bls12-381`) -/

section PairingTests

/-! ### 1. Tower Field Algebraic & Frobenius Identities on Real BN254 & Real BLS12-381 -/

private def sampleA : Fp12 := mkFp12 2 3 5 7 11 13 17 19 23 29 31 37
private def sampleB : Fp12 := mkFp12 41 43 47 53 59 61 67 71 73 79 83 89
private def sampleC : Fp12 := mkFp12 97 101 103 107 109 113 127 131 137 139 149 151

private def checkTowerLaws (p : PairingParams) : Bool :=
  let q := p.curve.fqMod
  let xi0 := p.xi0
  let u : Fp2 := { c0 := 11 % q, c1 := 17 % q }
  let v : Fp2 := { c0 := 23 % q, c1 := 29 % q }
  let w : Fp2 := { c0 := 31 % q, c1 := 37 % q }
  let ok2 :=
    (fqNeg q 0 == 0) &&
    (fqNeg q (11 % q) == fqNegMod q (11 % q)) &&
    (fp2Mul q u (fp2Inv q u) == fp2One) &&
    (fp2Sqr q u == fp2Mul q u u) &&
    (fp2Mul q (fp2Mul q u v) w == fp2Mul q u (fp2Mul q v w)) &&
    (fp2Mul q u (fp2Add q v w) == fp2Add q (fp2Mul q u v) (fp2Mul q u w)) &&
    (fp2Conj q (fp2Mul q u v) == fp2Mul q (fp2Conj q u) (fp2Conj q v)) &&
    (fp2MulByNonResidue q xi0 u == fp2Mul q u { c0 := xi0, c1 := 1 }) &&
    (fp2Add q u (fp2Neg q u) == fp2Zero) &&
    (fp2Sub q (fp2Add q u v) v == u)
  let f6a : Fp6 := { c0 := u, c1 := v, c2 := w }
  let f6b : Fp6 := { c0 := v, c1 := w, c2 := u }
  let ok6 :=
    (fp6Mul q xi0 f6a (fp6Inv q xi0 f6a) == fp6One) &&
    (fp6Sqr q xi0 f6a == fp6Mul q xi0 f6a f6a) &&
    (fp6MulBy01 q xi0 f6a u v == fp6Mul q xi0 f6a { c0 := u, c1 := v, c2 := fp2Zero }) &&
    (fp6MulBy1 q xi0 f6a v == fp6Mul q xi0 f6a { c0 := fp2Zero, c1 := v, c2 := fp2Zero }) &&
    (fp6Frob3 p f6a == fp6Frob1 p (fp6Frob2 p f6a)) &&
    (fp6Frob2 p (fp6Frob2 p (fp6Frob2 p f6a)) == f6a) &&
    (fp6Frob1 p (fp6Mul q xi0 f6a f6b) == fp6Mul q xi0 (fp6Frob1 p f6a) (fp6Frob1 p f6b))
  let a : Fp12 := { c0 := f6a, c1 := f6b }
  let b : Fp12 := { c0 := f6b, c1 := { c0 := w, c1 := u, c2 := v } }
  let c : Fp12 := { c0 := { c0 := v, c1 := u, c2 := w }, c1 := f6a }
  let ok12 :=
    (fp12Mul q xi0 a (fp12Inv q xi0 a) == fp12One) &&
    (fp12Sqr q xi0 a == fp12Mul q xi0 a a) &&
    (fp12Mul q xi0 (fp12Mul q xi0 a b) c == fp12Mul q xi0 a (fp12Mul q xi0 b c)) &&
    (fp12MulBy034 q xi0 a u v w ==
      fp12Mul q xi0 a { c0 := { c0 := u, c1 := fp2Zero, c2 := fp2Zero }
                        c1 := { c0 := v, c1 := w, c2 := fp2Zero } }) &&
    (fp12MulBy014 q xi0 a u v w ==
      fp12Mul q xi0 a { c0 := { c0 := u, c1 := v, c2 := fp2Zero }
                        c1 := { c0 := fp2Zero, c1 := w, c2 := fp2Zero } }) &&
    (fp12Frob3 p a == fp12Frob1 p (fp12Frob2 p a)) &&
    (fp12Frob3 p (fp12Frob3 p a) == fp12Conj q a) &&
    (fp12Frob1 p (fp12Mul q xi0 a b) == fp12Mul q xi0 (fp12Frob1 p a) (fp12Frob1 p b)) &&
    (fp12Frob2 p (fp12Mul q xi0 a b) == fp12Mul q xi0 (fp12Frob2 p a) (fp12Frob2 p b)) &&
    (fp12Frob3 p (fp12Mul q xi0 a b) == fp12Mul q xi0 (fp12Frob3 p a) (fp12Frob3 p b))
  ok2 && ok6 && ok12

#guard checkTowerLaws bn254PairingParams == true
#guard checkTowerLaws bls12381PairingParams == true
#guard checkTowerLaws bn254CircuitPairingParams == true
#guard checkTowerLaws bls12381CircuitPairingParams == true
#guard fp12Mul bn254Fp 9 sampleA (fp12Inv bn254Fp 9 sampleA) == fp12One
#guard fp12Mul bls12381Fp 1 sampleA (fp12Inv bls12381Fp 1 sampleA) == fp12One
#guard fp12Mul bn254Fp 9 (fp12Mul bn254Fp 9 sampleA sampleB) sampleC ==
  fp12Mul bn254Fp 9 sampleA (fp12Mul bn254Fp 9 sampleB sampleC)
#guard fp12Mul bls12381Fp 1 (fp12Mul bls12381Fp 1 sampleA sampleB) sampleC ==
  fp12Mul bls12381Fp 1 sampleA (fp12Mul bls12381Fp 1 sampleB sampleC)

/-! ### 2. `G2` Curve & Twist Generator Checks -/

#guard g2OnTwist bn254PairingParams bn254PairingParams.g2Gen == true
#guard g2OnTwist bls12381PairingParams bls12381PairingParams.g2Gen == true
#guard g2OnTwist bn254CircuitPairingParams bn254CircuitPairingParams.g2Gen == true
#guard g2OnTwist bls12381CircuitPairingParams bls12381CircuitPairingParams.g2Gen == true
#guard g2OnTwist bn254CircuitPairingParams staticBnAnchorQ0 == true
#guard g2OnTwist bls12381CircuitPairingParams staticBlsAnchorQ0 == true
#guard g2ScalarMul bn254CircuitPairingParams.curve.fqMod 51 bn254CircuitPairingParams.g2Gen == staticBnAnchorQ0
#guard g2ScalarMul bls12381CircuitPairingParams.curve.fqMod 161 bls12381CircuitPairingParams.g2Gen == staticBlsAnchorQ0

/-! ### 3. Bit-for-Bit Ground-Truth Match Against `ark-bn254 0.5.0` & `ark-bls12-381 0.5.0` -/

-- Exact `ark_bn254::Bn254::multi_miller_loop([G1], [G2])`
private def arkBn254MlGen : Fp12 :=
  mkFp12
    7839923261617885508987657002451344696432320114614434307852847339179413313131
    12717477091189878191750757105631642814394974815225599372235521871186456047185
    4495351289242968368489443409990120909266958997534941096233383580904652570968
    18260482371840806269258274155140294304605237478103224910052874688449597450291
    1279265302254125767302656014297491966433341127593655239766626748952970630698
    1388121835306334572356808027484473543889687237652069077660202994440235528548
    19852083908929483692825705709699891513888357475021762293723964644225448489959
    19585424606244653125874350451545466165975231973942042158315113677433890127948
    16200718250890395597511978989568765255542844217061356566590841434924851848883
    18471953788557918301135801699439586176981449163871144189161405096649508064561
    17475922307275585000629274569182183704942867998604624902575839562555121108505
    4598062826746979912844329033999650324061844598778337136104700815112494089718

-- Exact `ark_bn254::Bn254::multi_miller_loop([[a]G1, [-ab]G1], [[b]G2, G2])` for a=1234567, b=7654321
private def arkBn254Ml2AB : Fp12 :=
  mkFp12
    13011790729169000921356995020691422957809294107035965878354371218287864965588
    2464191529122886218022644276866030511819461270255594974477580909586629281592
    20766251611241228557909011221283276921083073294049008140211607075570497084117
    21622336817639062215021356864325938594151384656854759546913193861148945747977
    7639558478705952302848357076329159430614375807658231237569363280634781311455
    21511954418440141920859178870561024852961983059985252996879868508480825837891
    5397729440214513521354035985045714425483225714560008334044732576824945435987
    12100446126570364023741986818779259429636597008695738820848857048056431233399
    2011945281265293985832837235165589864263310705298971149013730652901768183206
    11938557297285554719318586762393329562014618930415337757428697081427217070104
    10470449120674282905483200525667426530779123541965902904716227275958988329508
    21487748889676100425302429786814939667591434404276969233251064620320991570657

-- Exact `ark_bls12_381::Bls12_381::multi_miller_loop([G1], [G2])`
private def arkBls12381MlGen : Fp12 :=
  mkFp12
    2082832974237641092700420664926212012601923689321750436277964672672466536406068201391665791157739850107688972746723
    2188998168044730298369128305152617103558675018239082824861291130746754380139617137865114204136019107138471213476851
    2392336401811501404745774377129891330347374745753842119062499171206650384830277273345589160779190732386820480773659
    2633045349740707708071811800161088362676323126630562725433977227413906176602622446132729452955879868723530145381966
    220748764745913447756616354453889028747773582571363238211358562489175229758597385143868154838763104895463695242885
    631781936522367680475545670092627650330243772619608713241745327312228585305293682680521772395066786082446537943839
    1331696699251905410180704770706671086342918940957143356409587882796411629070773603814760989432089851060345349778181
    2344596306628961987025484248373516032661659559588734882325833675660660388259339056457447637116879751070682700499607
    2546534044808734448228467327151204779936667041736650915457913919208182951668421256585932861753262399523238937574278
    3471751334380596922231014636298395844847003886219426491236805320479630385655533623159962318932856265232738790198772
    1685173958410217589186006011054297327645795762812958662649817251938118499431747451147745368068631578852635242391711
    3388308247563799343103555425754048897856489204905093664441072753245169907800054576324061510606358470377904354636815

-- Exact `ark_bls12_381::Bls12_381::multi_miller_loop([[a]G1, [-ab]G1], [[b]G2, G2])` for a=1234567, b=7654321
private def arkBls12381Ml2AB : Fp12 :=
  mkFp12
    3240874310197804661911881611856171828737523996001107340249008394403599079390624360024392942667914903813032583678680
    767719734504837337685143852793198846690800458782674640160031530312037404886223433818824873104481160994228073143306
    2306801583521121377353115672633618682792559459632228637895939710281803558975264906215477500222729139366417273635749
    3332789149802894814896205640760883791983551745837109789901967916604339038243721999045139208171608069826923424229282
    1706017205894272967369630961771660449087984762997653141371910062687326667612917511106334568937718646733070211457484
    1982173703992353757213746515588772851521843071686504922176285816554747983322124247563899653024509760546630189674076
    3229676240603466418074292950971145191821818040713760568166292860684346094129883148631810773506215650963100201429432
    2569764863540091907893020644989563315993844794738484579235339047411050205122506991694375453967457755115110629254323
    3735989603264660242346882341169617184918792761270899918217724640687413578127068235229031009273470748641289110842667
    1171948799101660371934563614067579173960554279021907115442480305792591432391512940472243642306106735647243032394850
    3883407939533057262996686181109535215543135849380059822412761025212508824638253277445311632262607212953900486341698
    288503280625559951875639127825804886045384735389802327636928763255458087668818852727991576490977107304639275419733

private def bnP0AB : G1Point :=
  { x := 5260701971153217998271766165282167317134796743668792602672522694732953126276
    y := 4825124334084439482326934656042154820606002828296494717134849704227696847413
    isInf := 0 }

private def bnQ0AB : G2Point :=
  { x :=
      { c0 := 5429662431327998444524588871484129577439597916341682256162312263537367199432
        c1 := 14034149922221847126241739062830657115173472053134873970260331559661301757434 }
    y :=
      { c0 := 11911708527650426885517571179201187924477332847263552419101105598668477148127
        c1 := 3985162613871310317199713205349226866242092849337398109472157537461646360812 }
    isInf := 0 }

private def bnP1AB : G1Point :=
  { x := 13674220374567792143136402119478748262690646710992366809721271156164470463267
    y := 20357313559113068286415407371972093874122923974059081924707495126153644403733
    isInf := 0 }

private def bnWitnessAB : Fp12 :=
  mkFp12
    7534611045590187447265218351901945461120367592195345704804327961142673434088
    7589055145679365930177747479740493796170100365322492171008990593176573198307
    15079757237246443898405663596661290970263925709198725336199248124275784986492
    18245842547683789768712170021077860143382974546371200708705302925721031289770
    10291614857819399494505401614238469463005062944134071862600728151207611537926
    21573807755089562509790919089494074035354711325140612772852069462536957367772
    854712967294453013731602126282833974428788737121784942745610669655863962445
    9894638458863197386370287393859758061735656448614358899554770050324946930809
    16885232252528456825695767921313218660428936683414102264811435056431917086019
    20360205924195180141740445726852348246270979786482466514394002411207497107448
    7005678217175330466246602651789304708042632397855511600263617117235088026939
    7206113703784450550951731739311410945747294947488764621002330967529172360157

private def bnWitnessTableAB : Fp12 :=
  mkFp12
    8927440168791993930361383509263706368870377684182110211004975909473321755039
    21297791915146303488393865693428065102380603783211904146756706887218431511355
    1790836443471683928375166478474245847534431133230603490815010055630430322595
    17139588382432213857522077743972380257359133883133603353284068903636988422620
    2916934058682611689669416965303785959030110053136662892697105357112205975958
    18269564769175984780234723115147510880656315348309690713728458682248333998749
    7182332527721818069848297932603412171736398527585599649883099649925611116095
    4808781746819489924395150270521122689834817127591608930782260856797221274131
    21711081020534888986770223442272037342090168105857681590258398821227257788118
    8777960327047371525230909632339052293018201009706991415641603571050241979611
    9382862105902724635256696659225261212930517542745323323948162554722558279996
    7293577595589497095411403128587724623952832047943322935889817677724190414216

private def blsP0AB : G1Point :=
  { x := 2692774828344496329302857221881558456687930215547239128764741076961478364983749016898548084741404528993590529237160
    y := 2854663322886649950013803173936538691128363050644696522278545158974587049233023478599735149127378986005097616945785
    isInf := 0 }

private def blsQ0AB : G2Point :=
  { x :=
      { c0 := 1588758840457702647441544296423502352517059201809668935726930959596905950184177688786328175660997440522432299509575
        c1 := 3626570105011496832388020516310481832319472981702556244580781261171801470593791037600355307349809757620153298776413 }
    y :=
      { c0 := 2294474814859042078686954785842783817132638451169326232465977890331827607786150957678454922054692092236713538320186
        c1 := 1528365689840967917276980822189838434517896578947369795205042368120826027515006566675140536824444769116400480884404 }
    isInf := 0 }

private def blsP1AB : G1Point :=
  { x := 2848498605988143773024694891718208784622800276456225343988983382642180643397710894359745881963663669498255765859380
    y := 85779643834639491078973317682294919305596982012268692605377528220784239722338445648458201196126334659634363154411
    isInf := 0 }

private def blsWitnessAB : Fp12 :=
  mkFp12
    3049559761788789418548182105209632547604157781987897996917127743891168182613329492953313660325892234348253490572562
    3420053536932637721195216898121079144349828989518170964181329483767335734855774954805315819543487674055473006131789
    1457509975769951769818105949583701270628665561891251656714059440394098403595477950184917595710908103903373081312213
    3095273247690663996461819008658766448051301024510443806555300660272059818962903038083050115496088222026577078822542
    2597844484521450539565810950066931919111057628523463955276314360134698266829710622787471651226213819815096498908141
    2365987699060640212217204558270412961828839807313915152093945563979043510974077663900302900796385336760570046516256
    3301352808411318628738138398942664023142434995662656300077782745043131854023293749916739767290175075567255744915416
    1763744445189527145540613789560888918622146516727711563133086297881407577230815112348268536055771500170391284818398
    516526377051990387810121652354453801246353420205922811361949944430996872667552109388930308757757554523054734470529
    1856631131630901777053212197470635229336372961663936537449262179324733061917219768256865832424766638733688113960389
    3712234709775805943396211087507280264457638837711330057393112028255160677950543129810900279552218374578777298354911
    3054157647056317057646674317235530894972045333335164354520846283484458953275111673859361700326105844832064956120524

-- Bit-for-bit match against `ark-bn254 0.5.0`
#guard millerLoop2 bn254PairingParams bn254AteLoopDigits
  (g1Gen bn254CurveParams) bn254PairingParams.g2Gen g1Inf bn254PairingParams.g2Gen == arkBn254MlGen
#guard millerLoop2 bn254PairingParams bn254AteLoopDigits
  bnP0AB bnQ0AB bnP1AB bn254PairingParams.g2Gen == arkBn254Ml2AB
#guard millerLoop2Prepared bn254PairingParams bn254AteLoopDigits
  bnP0AB (precomputeG2Lines bn254PairingParams bn254AteLoopDigits bnQ0AB)
  bnP1AB (precomputeG2Lines bn254PairingParams bn254AteLoopDigits bn254PairingParams.g2Gen) == arkBn254Ml2AB

-- Bit-for-bit match against `ark-bls12-381 0.5.0` (both `BitList`, zero-ROM binary, and prepared lines!)
#guard millerLoop2 bls12381PairingParams bls12381AteLoopDigits
  (g1Gen bls12381CurveParams) bls12381PairingParams.g2Gen g1Inf bls12381PairingParams.g2Gen == arkBls12381MlGen
#guard millerLoop2 bls12381PairingParams bls12381AteLoopDigits
  blsP0AB blsQ0AB blsP1AB bls12381PairingParams.g2Gen == arkBls12381Ml2AB
#guard millerLoop2Binary bls12381PairingParams
  blsP0AB blsQ0AB blsP1AB bls12381PairingParams.g2Gen == arkBls12381Ml2AB
#guard millerLoop2Prepared bls12381PairingParams bls12381AteLoopDigits
  blsP0AB (precomputeG2Lines bls12381PairingParams bls12381AteLoopDigits blsQ0AB)
  blsP1AB (precomputeG2Lines bls12381PairingParams bls12381AteLoopDigits bls12381PairingParams.g2Gen) == arkBls12381Ml2AB

-- Verify every entry in BN254 `w[0..2]` is a genuine `r`-th power (`w[k]^27 == 1`, `27 | (q^12-1)/r`)
#guard ((bn254Fp ^ 12 - 1) / bn254Fr) % 27 == 0
#guard fp12Pow bn254Fp 9 6 (fp12OfFp6 bn254ResidueW0) 27 == fp12One
#guard fp12Pow bn254Fp 9 6 (fp12OfFp6 bn254ResidueW1) 27 == fp12One
#guard fp12Pow bn254Fp 9 6 (fp12OfFp6 bn254ResidueW2) 27 == fp12One
#guard fp12Pow bn254Fp 9 6 (fp12OfFp6 bn254ResidueW1) 9 != fp12One
#guard fp12Mul bn254Fp 9 (fp12OfFp6 bn254ResidueW1) (fp12OfFp6 bn254ResidueW1) == fp12OfFp6 bn254ResidueW2

/-! ### 4. Real BN254 & Real BLS12-381 Full Pairing Checks (18 & 22 Affine-u80 Words) -/

private def bnPair11 : AffinePairBN254 :=
  encodeAffinePairBN254 radix80 (g1Gen bn254CurveParams) (g1Neg bn254CurveParams (g1Gen bn254CurveParams))
private def bnPairAB : AffinePairBN254 :=
  encodeAffinePairBN254 radix80 bnP0AB bnP1AB
private def bnPairOO : AffinePairBN254 :=
  encodeAffinePairBN254 radix80 g1Inf g1Inf

#guard pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits bnPair11
  bn254PairingParams.g2Gen bn254PairingParams.g2Gen fp12One == 1
#guard pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits bnPairAB
  bnQ0AB bn254PairingParams.g2Gen bnWitnessAB == 1
#guard pairingCheckAffineTableBN254 bnPairAB
  bnQ0AB bn254PairingParams.g2Gen bnWitnessTableAB 1 == 1
#guard pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits bnPairOO
  bn254PairingParams.g2Gen bn254PairingParams.g2Gen fp12One == 1

private def blsPair11 : AffinePairBLS12381 :=
  encodeAffinePairBLS12381 radix80 (g1Gen bls12381CurveParams) (g1Neg bls12381CurveParams (g1Gen bls12381CurveParams))
private def blsPairAB : AffinePairBLS12381 :=
  encodeAffinePairBLS12381 radix80 blsP0AB blsP1AB
private def blsPairOO : AffinePairBLS12381 :=
  encodeAffinePairBLS12381 radix80 g1Inf g1Inf

#guard pairingCheckAffineBLS12381 bls12381PairingParams blsPair11
  bls12381PairingParams.g2Gen bls12381PairingParams.g2Gen fp12One == 1
#guard pairingCheckAffineBLS12381 bls12381PairingParams blsPairAB
  blsQ0AB bls12381PairingParams.g2Gen blsWitnessAB == 1
#guard pairingCheckAffineBLS12381 bls12381PairingParams blsPairOO
  bls12381PairingParams.g2Gen bls12381PairingParams.g2Gen fp12One == 1

/-! ### 5. Comprehensive Negative Controls Rejected on BOTH Real BN254 & Real BLS12-381 -/

-- BN254 negative controls:
#guard
  let badPair := encodeAffinePairBN254 radix80 (g1Gen bn254CurveParams)
    (g1Neg bn254CurveParams (g1Double bn254CurveParams (g1Gen bn254CurveParams)))
  pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits badPair
    bn254PairingParams.g2Gen bn254PairingParams.g2Gen fp12One == 0
#guard
  let singleInf := encodeAffinePairBN254 radix80 (g1Gen bn254CurveParams) g1Inf
  pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits singleInf
    bn254PairingParams.g2Gen bn254PairingParams.g2Gen fp12One == 0
#guard
  let offCurve : AffinePairBN254 :=
    { bnPairAB with a := { bnPairAB.a with y := { bnPairAB.a.y with l0 := bnPairAB.a.y.l0 + 1 } } }
  pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits offCurve
    bnQ0AB bn254PairingParams.g2Gen bnWitnessAB == 0
#guard
  let badLimb0 : AffinePairBN254 :=
    { bnPairAB with a := { bnPairAB.a with x := { bnPairAB.a.x with l0 := radix80 } } }
  let badTop : AffinePairBN254 :=
    { bnPairAB with a := { bnPairAB.a with x := { bnPairAB.a.x with l3 := 16384 } } }
  let modX : AffinePairBN254 :=
    { bnPairAB with a := { bnPairAB.a with x := toLimb4 bn254Fp } }
  pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits badLimb0 bnQ0AB bn254PairingParams.g2Gen bnWitnessAB == 0 &&
  pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits badTop bnQ0AB bn254PairingParams.g2Gen bnWitnessAB == 0 &&
  pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits modX bnQ0AB bn254PairingParams.g2Gen bnWitnessAB == 0
#guard
  let badC : Fp12 :=
    { bnWitnessAB with c0 := { bnWitnessAB.c0 with c0 := { bnWitnessAB.c0.c0 with c0 := bnWitnessAB.c0.c0.c0 + 1 } } }
  let nonCanonC : Fp12 :=
    { bnWitnessAB with c0 := { bnWitnessAB.c0 with c0 := { bnWitnessAB.c0.c0 with c0 := bn254Fp } } }
  pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits bnPairAB bnQ0AB bn254PairingParams.g2Gen badC == 0 &&
  pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits bnPairAB bnQ0AB bn254PairingParams.g2Gen fp12Zero == 0 &&
  pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits bnPairAB bnQ0AB bn254PairingParams.g2Gen nonCanonC == 0
#guard
  pairingCheckAffineTableBN254 bnPairAB bnQ0AB bn254PairingParams.g2Gen bnWitnessTableAB 0 == 0 &&
  pairingCheckAffineTableBN254 bnPairAB bnQ0AB bn254PairingParams.g2Gen bnWitnessTableAB 2 == 0 &&
  pairingCheckAffineTableBN254 bnPairAB bnQ0AB bn254PairingParams.g2Gen bnWitnessTableAB 3 == 0
#guard
  let infFlag2 : AffinePairBN254 := { bnPairOO with a := { bnPairOO.a with isInf := 2 } }
  let infNonZero : AffinePairBN254 := { bnPairAB with a := { bnPairAB.a with isInf := 1 } }
  let finiteZero : AffinePairBN254 := { bnPairOO with a := { bnPairOO.a with isInf := 0 } }
  pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits infFlag2 bn254PairingParams.g2Gen bn254PairingParams.g2Gen fp12One == 0 &&
  pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits infNonZero bnQ0AB bn254PairingParams.g2Gen bnWitnessAB == 0 &&
  pairingCheckAffineBN254 bn254PairingParams bn254AteLoopDigits finiteZero bn254PairingParams.g2Gen bn254PairingParams.g2Gen fp12One == 0

-- BLS12-381 negative controls:
#guard
  let badPair := encodeAffinePairBLS12381 radix80 (g1Gen bls12381CurveParams)
    (g1Neg bls12381CurveParams (g1Double bls12381CurveParams (g1Gen bls12381CurveParams)))
  pairingCheckAffineBLS12381 bls12381PairingParams badPair
    bls12381PairingParams.g2Gen bls12381PairingParams.g2Gen fp12One == 0
#guard
  let offCurve : AffinePairBLS12381 :=
    { blsPairAB with a := { blsPairAB.a with y := { blsPairAB.a.y with l0 := blsPairAB.a.y.l0 + 1 } } }
  pairingCheckAffineBLS12381 bls12381PairingParams offCurve
    blsQ0AB bls12381PairingParams.g2Gen blsWitnessAB == 0
#guard
  let badLimb0 : AffinePairBLS12381 :=
    { blsPairAB with a := { blsPairAB.a with x := { blsPairAB.a.x with l0 := radix80 } } }
  let badTop : AffinePairBLS12381 :=
    { blsPairAB with a := { blsPairAB.a with x := { blsPairAB.a.x with l4 := 2305843009213693952 } } }
  let modX : AffinePairBLS12381 :=
    { blsPairAB with a := { blsPairAB.a with x := toLimb5 bls12381Fp } }
  pairingCheckAffineBLS12381 bls12381PairingParams badLimb0 blsQ0AB bls12381PairingParams.g2Gen blsWitnessAB == 0 &&
  pairingCheckAffineBLS12381 bls12381PairingParams badTop blsQ0AB bls12381PairingParams.g2Gen blsWitnessAB == 0 &&
  pairingCheckAffineBLS12381 bls12381PairingParams modX blsQ0AB bls12381PairingParams.g2Gen blsWitnessAB == 0
#guard
  let badC : Fp12 :=
    { blsWitnessAB with c1 := { blsWitnessAB.c1 with c2 := { blsWitnessAB.c1.c2 with c1 := blsWitnessAB.c1.c2.c1 + 1 } } }
  let nonCanonC : Fp12 :=
    { blsWitnessAB with c0 := { blsWitnessAB.c0 with c0 := { blsWitnessAB.c0.c0 with c0 := bls12381Fp } } }
  pairingCheckAffineBLS12381 bls12381PairingParams blsPairAB blsQ0AB bls12381PairingParams.g2Gen badC == 0 &&
  pairingCheckAffineBLS12381 bls12381PairingParams blsPairAB blsQ0AB bls12381PairingParams.g2Gen fp12Zero == 0 &&
  pairingCheckAffineBLS12381 bls12381PairingParams blsPairAB blsQ0AB bls12381PairingParams.g2Gen nonCanonC == 0
#guard
  let infFlag2 : AffinePairBLS12381 := { blsPairOO with a := { blsPairOO.a with isInf := 2 } }
  let infNonZero : AffinePairBLS12381 := { blsPairAB with a := { blsPairAB.a with isInf := 1 } }
  let finiteZero : AffinePairBLS12381 := { blsPairOO with a := { blsPairOO.a with isInf := 0 } }
  pairingCheckAffineBLS12381 bls12381PairingParams infFlag2 bls12381PairingParams.g2Gen bls12381PairingParams.g2Gen fp12One == 0 &&
  pairingCheckAffineBLS12381 bls12381PairingParams infNonZero blsQ0AB bls12381PairingParams.g2Gen blsWitnessAB == 0 &&
  pairingCheckAffineBLS12381 bls12381PairingParams finiteZero bls12381PairingParams.g2Gen bls12381PairingParams.g2Gen fp12One == 0

-- Real BLS12-381 torsion point ON curve y² = x³ + 4 OUTSIDE prime-order G1 subgroup!
private def blsTorsionPoint : G1Point :=
  { x := 4
    y := 1630892974828014537729259858097113969650871260980656934049590190201941782487224876496582135785777461178964897591404
    isInf := 0 }

#guard g1OnCurve bls12381CurveParams blsTorsionPoint == true
#guard g1InSubgroup bls12381PairingParams blsTorsionPoint == false
#guard g1InSubgroup bls12381PairingParams (g1Gen bls12381CurveParams) == true
#guard g1InSubgroup bls12381PairingParams blsP0AB == true
#guard
  let torsionPair := encodeAffinePairBLS12381 radix80 blsTorsionPoint (g1Neg bls12381CurveParams blsTorsionPoint)
  pairingCheckAffineBLS12381 bls12381PairingParams torsionPair
    bls12381PairingParams.g2Gen bls12381PairingParams.g2Gen fp12One == 0

/-! ### 6. Live-Exportable Benchmark Entrypoint `#guard`s (Positive + Negative Controls) -/

#guard entryFp12MulBN254 2 3 5 7 == 1
#guard entryFp12MulBN254 103 3 5 7 == 0
#guard entryFp12MulBLS12381 2 3 5 7 == 1
#guard entryFp12MulBLS12381 727 3 5 7 == 0

#guard entryPairingCheckBN254
  9 3 0 0  2 0 0 0  0
  6 4 0 0  2 1 0 0  0
  50 44 39 60 6 14 98 91 71 49 41 64 == 1
#guard entryPairingCheckBN254
  9 3 0 0  2 0 0 0  0
  6 4 0 0  2 1 0 0  0
  51 44 39 60 6 14 98 91 71 49 41 64 == 0
#guard entryPairingCheckBN254
  9 3 0 0  3 0 0 0  0
  6 4 0 0  2 1 0 0  0
  50 44 39 60 6 14 98 91 71 49 41 64 == 0
#guard entryPairingCheckBN254
  16 3 0 0  2 0 0 0  0
  6 4 0 0  2 1 0 0  0
  50 44 39 60 6 14 98 91 71 49 41 64 == 0
#guard entryPairingCheckBN254
  0 0 0 0  0 0 0 0  1
  0 0 0 0  0 0 0 0  1
  1 0 0 0 0 0 0 0 0 0 0 0 == 1
#guard entryPairingCheckBN254
  0 0 0 0  0 0 0 0  2
  0 0 0 0  0 0 0 0  1
  1 0 0 0 0 0 0 0 0 0 0 0 == 0

#guard entryPairingCheckBLS12381Toy
  1 6 1 0 0  15 11 2 0 0  0
  8 10 1 0 0  14 8 0 0 0  0
  667 411 405 246 357 40 413 516 211 624 429 697 == 1
#guard entryPairingCheckBLS12381Toy
  1 6 1 0 0  15 11 2 0 0  0
  8 10 1 0 0  14 8 0 0 0  0
  668 411 405 246 357 40 413 516 211 624 429 697 == 0
#guard entryPairingCheckBLS12381Toy
  1 6 1 0 0  14 11 2 0 0  0
  8 10 1 0 0  14 8 0 0 0  0
  667 411 405 246 357 40 413 516 211 624 429 697 == 0
#guard entryPairingCheckBLS12381Toy
  16 6 1 0 0  15 11 2 0 0  0
  8 10 1 0 0  14 8 0 0 0  0
  667 411 405 246 357 40 413 516 211 624 429 697 == 0
#guard g1OnCurve bls12381CircuitPairingParams.curve { x := 1, y := 673, isInf := 0 } == true
#guard g1InSubgroup bls12381CircuitPairingParams { x := 1, y := 673, isInf := 0 } == false
#guard entryPairingCheckBLS12381Toy
  1 0 0 0 0  1 10 2 0 0  0
  1 0 0 0 0  6 3 0 0 0  0
  1 0 0 0 0 0 0 0 0 0 0 0 == 0
#guard entryPairingCheckBLS12381Toy
  0 0 0 0 0  0 0 0 0 0  1
  0 0 0 0 0  0 0 0 0 0  1
  1 0 0 0 0 0 0 0 0 0 0 0 == 1

/-! ### 7. Production Real 381-Bit BLS12-381 `7 × 55`-Bit (`< 2^56`) `#guard` Suite -/

-- Exact constant correspondence with `bls12381PairingParams` & Filecoin `challenge_19`
#guard ofFqLimb7 bls12381Fp7 == bls12381Fp
#guard ofFqLimb7 bls12381TwoInv7 == bls12381PairingParams.twoInv
#guard ofFqLimb7 bls12381EndoBeta7 == bls12381PairingParams.g1EndoBeta
#guard ofG1L7 bls12381G1GenL7 == g1Gen bls12381CurveParams
#guard ofG2L7 bls12381G2GenL7 == bls12381PairingParams.g2Gen
#guard ofFp2L7 bls12381Frob6C1_1L7 == bls12381PairingParams.frob6C1_1
#guard ofFp2L7 bls12381Frob6C2_1L7 == bls12381PairingParams.frob6C2_1
#guard ofFp2L7 bls12381Frob12C1_1L7 == bls12381PairingParams.frob12C1_1
#guard bls12381XHi * 4294967296 + bls12381XLo == bls12381PairingParams.loopExp
#guard g2OnTwist bls12381PairingParams (ofG2L7 filecoinTauG2L7) == true

-- Tier-2 `fq7MulDivModCheck` positive & tampered negative controls
#guard
  let a := bls12381G1GenL7.x
  let b := bls12381G1GenL7.y
  let qr := fq7MulDivMod a b
  fq7MulDivModCheck a b qr == true &&
  ofFqLimb7 qr.r == (bls12381G1X * bls12381G1Y) % bls12381Fp &&
  fq7MulDivModCheck a b { qr with r := { qr.r with l0 := qr.r.l0 + 1 } } == false

-- Bit-for-bit match of `7 × 55`-bit `millerLoop2L7` against `ark-bls12-381 0.5.0`!
#guard ofFp12L7 (millerLoop2L7 (toG1L7 blsP0AB) (toG2L7 blsQ0AB) (toG1L7 blsP1AB) bls12381G2GenL7) ==
  arkBls12381Ml2AB

-- Real 381-bit `pairingCheckBLS12381L7` positive controls (`blsPair11`, `blsPairAB`, `blsPairOO`)
#guard
  let pair11 : AffinePairBLS12381L7 :=
    { a := bls12381G1GenL7, b := toG1L7 (g1Neg bls12381CurveParams (g1Gen bls12381CurveParams)) }
  pairingCheckBLS12381L7 pair11 bls12381G2GenL7 bls12381G2GenL7 fp12L7One == 1
#guard
  let pairAB : AffinePairBLS12381L7 := { a := toG1L7 blsP0AB, b := toG1L7 blsP1AB }
  pairingCheckBLS12381L7 pairAB (toG2L7 blsQ0AB) bls12381G2GenL7 (toFp12L7 blsWitnessAB) == 1
#guard
  let pairOO : AffinePairBLS12381L7 := { a := g1PointL7Inf, b := g1PointL7Inf }
  pairingCheckBLS12381L7 pairOO bls12381G2GenL7 bls12381G2GenL7 fp12L7One == 1

-- Real 381-bit `pairingCheckBLS12381L7` negative controls (torsion `(4, y)` & `(0, 2)`, bad witness,
-- off-curve, non-canonical limb, malformed infinity)
#guard g1ValidateL7 bls12381G1GenL7 == true
#guard g1ValidateL7 (toG1L7 blsTorsionPoint) == false
#guard g1ValidateL7 { x := fq7Zero, y := { l0 := 2, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, l6 := 0 }, isInf := 0 } == false
#guard
  let torA := toG1L7 blsTorsionPoint
  let torB := toG1L7 (g1Neg bls12381CurveParams blsTorsionPoint)
  pairingCheckBLS12381L7 { a := torA, b := torB } bls12381G2GenL7 bls12381G2GenL7 fp12L7One == 0
#guard
  let pairAB : AffinePairBLS12381L7 := { a := toG1L7 blsP0AB, b := toG1L7 blsP1AB }
  let wAB := toFp12L7 blsWitnessAB
  let badW := { wAB with c0 := { wAB.c0 with c0 := { wAB.c0.c0 with c0 := { wAB.c0.c0.c0 with l0 := wAB.c0.c0.c0.l0 + 1 } } } }
  let offCurve : AffinePairBLS12381L7 :=
    { pairAB with a := { pairAB.a with y := { pairAB.a.y with l0 := pairAB.a.y.l0 + 1 } } }
  let nonCanon : AffinePairBLS12381L7 :=
    { pairAB with a := { pairAB.a with x := bls12381Fp7 } }
  let badLimb : AffinePairBLS12381L7 :=
    { pairAB with a := { pairAB.a with x := { pairAB.a.x with l0 := radix55 } } }
  let infFlag2 : AffinePairBLS12381L7 :=
    { a := { g1PointL7Inf with isInf := 2 }, b := g1PointL7Inf }
  pairingCheckBLS12381L7 pairAB (toG2L7 blsQ0AB) bls12381G2GenL7 badW == 0 &&
  pairingCheckBLS12381L7 offCurve (toG2L7 blsQ0AB) bls12381G2GenL7 wAB == 0 &&
  pairingCheckBLS12381L7 nonCanon (toG2L7 blsQ0AB) bls12381G2GenL7 wAB == 0 &&
  pairingCheckBLS12381L7 badLimb (toG2L7 blsQ0AB) bls12381G2GenL7 wAB == 0 &&
  pairingCheckBLS12381L7 infFlag2 bls12381G2GenL7 bls12381G2GenL7 fp12L7One == 0

-- Real 381-bit Filecoin-anchored `entryPairingCheckBLS12381` & bound `entryTerminalPairingBLS12381`
#guard entryPairingCheckBLS12381 { a := g1PointL7Inf, b := g1PointL7Inf } fp12L7One == 1
#guard
  let torA := toG1L7 blsTorsionPoint
  let torB := toG1L7 (g1Neg bls12381CurveParams blsTorsionPoint)
  entryPairingCheckBLS12381 { a := torA, b := torB } fp12L7One == 0
#guard
  let polDig : DigestWords := { d0 := 1, d1 := 2, d2 := 3, d3 := 4, d4 := 5, d5 := 6, d6 := 7, d7 := 8 }
  let rootDig : DigestWords := { d0 := 11, d1 := 22, d2 := 33, d3 := 44, d4 := 55, d5 := 66, d6 := 77, d7 := 88 }
  let keyDig : DigestWords := { d0 := 9, d1 := 10, d2 := 11, d3 := 12, d4 := 13, d5 := 14, d6 := 15, d7 := 16 }
  let pairOO : AffinePairBLS12381L7 := { a := g1PointL7Inf, b := g1PointL7Inf }
  let tag := terminalClaimBindingDigest polDig rootDig keyDig 2 pairOO
  let badRoot : DigestWords := { rootDig with d0 := rootDig.d0 + 1 }
  let badPol : DigestWords := { polDig with d0 := polDig.d0 + 1 }
  let zeroDig : DigestWords := { d0 := 0, d1 := 0, d2 := 0, d3 := 0, d4 := 0, d5 := 0, d6 := 0, d7 := 0 }
  entryTerminalPairingBLS12381 polDig rootDig keyDig tag 2 pairOO fp12L7One == 1 &&
  entryTerminalPairingBLS12381 polDig badRoot keyDig tag 2 pairOO fp12L7One == 0 &&
  entryTerminalPairingBLS12381 badPol rootDig keyDig tag 2 pairOO fp12L7One == 0 &&
  entryTerminalPairingBLS12381 polDig rootDig keyDig tag 1 pairOO fp12L7One == 0 &&
  entryTerminalPairingBLS12381 zeroDig rootDig keyDig (terminalClaimBindingDigest zeroDig rootDig keyDig 2 pairOO) 2 pairOO fp12L7One == 0

-- Real 381-bit terminal vector (`bls12_381_terminal_args`): `nat-add-comm` claim digest as the root,
-- accumulator `(A, B) = ([s] tau_F G1, -[s] G1)` under the Filecoin `challenge_19` anchors, arkworks
-- residue witness. Accepted as given; a one-word change to the root digest is rejected.
#guard entryTerminalPairingBLS12381Flat
    648528372 4093266526 2919908661 1090452115 1272613977 185243497 4158759756 1307068070
    2071426674 1884628550 760717033 3156619298 3360097963 3074478894 861932665 1668759107
    1381941343 912778242 3470554101 1433730373 2065011424 2832539409 1557977234 3509010968
    1087052293 3173323713 2268430473 972831981 2346041408 3598580903 2305910912 227940085 2
    4723949982046261 26389186136336841 22955272957228828 22576668396035382 3295141326912528
    27088287905603990 1626172343349748 34382561886139656 35118616544203344 22421831432215121
    715316485293993 3544016585857323 4747914519987390 549602399075547 0 31166152418316071
    24656158665645344 23862960266364986 4961791289559304 28513888841515496 10732077016656831
    646140636328684 5925942936473066 28547250980141282 14787245535183835 26421227826033703
    16951673667089376 35601599504673550 866473536916383 0 30241870206953459 20911176682300593
    31974793896184537 7169244387030379 18565281794696597 1293675757405020 997911016200219
    8166707122789356 13338899287514774 17208109689609746 23754124550082930 734222561229937
    6696526574841481 638239852923207 11967918744928580 28849062461347930 11025283849284305
    25572646105815191 7003667151087234 5159538147032177 1787190366663853 30303401009803205
    24224656151487751 34147712519544446 35600605674628487 35510628220301613 25546940576721077
    1674943181367303 31658673271037848 5723275100948652 31634512474107082 21381451252079155
    24039968394056477 4534408860157868 1799281140261727 9944681363306693 27505225836858928
    31890208072007662 28563187693232210 11029790983053839 20298343059056757 875466104465316
    9886713871335771 35008877280784470 4111208400032388 15197336424128849 22653283019723159
    3335452104532828 913503015204506 7333644762394812 18232133211007570 10646658936958380
    9193448602786830 5328723098002990 9065439155559154 1566716448340299 23590361809256363
    19461747460203915 35600650035393833 19531414008432640 26304004910254996 12335438504241751
    943061112266638 18316823042247343 32275944783082484 26779690145117689 10597500759406819
    32093288930624174 797926132788144 1166260857859419 1596489130225761 7145774252413232
    30877820215255195 35309339324508614 5600216891472911 9908449249536584 466893669566603
    26016547168003852 1689005490223322 34576509019106579 919619344143704 14877767745808777
    23465015822610897 1697865807784285
    == 1
#guard entryTerminalPairingBLS12381Flat
    648528372 4093266526 2919908661 1090452115 1272613977 185243497 4158759756 1307068070
    2071426675 1884628550 760717033 3156619298 3360097963 3074478894 861932665 1668759107
    1381941343 912778242 3470554101 1433730373 2065011424 2832539409 1557977234 3509010968
    1087052293 3173323713 2268430473 972831981 2346041408 3598580903 2305910912 227940085 2
    4723949982046261 26389186136336841 22955272957228828 22576668396035382 3295141326912528
    27088287905603990 1626172343349748 34382561886139656 35118616544203344 22421831432215121
    715316485293993 3544016585857323 4747914519987390 549602399075547 0 31166152418316071
    24656158665645344 23862960266364986 4961791289559304 28513888841515496 10732077016656831
    646140636328684 5925942936473066 28547250980141282 14787245535183835 26421227826033703
    16951673667089376 35601599504673550 866473536916383 0 30241870206953459 20911176682300593
    31974793896184537 7169244387030379 18565281794696597 1293675757405020 997911016200219
    8166707122789356 13338899287514774 17208109689609746 23754124550082930 734222561229937
    6696526574841481 638239852923207 11967918744928580 28849062461347930 11025283849284305
    25572646105815191 7003667151087234 5159538147032177 1787190366663853 30303401009803205
    24224656151487751 34147712519544446 35600605674628487 35510628220301613 25546940576721077
    1674943181367303 31658673271037848 5723275100948652 31634512474107082 21381451252079155
    24039968394056477 4534408860157868 1799281140261727 9944681363306693 27505225836858928
    31890208072007662 28563187693232210 11029790983053839 20298343059056757 875466104465316
    9886713871335771 35008877280784470 4111208400032388 15197336424128849 22653283019723159
    3335452104532828 913503015204506 7333644762394812 18232133211007570 10646658936958380
    9193448602786830 5328723098002990 9065439155559154 1566716448340299 23590361809256363
    19461747460203915 35600650035393833 19531414008432640 26304004910254996 12335438504241751
    943061112266638 18316823042247343 32275944783082484 26779690145117689 10597500759406819
    32093288930624174 797926132788144 1166260857859419 1596489130225761 7145774252413232
    30877820215255195 35309339324508614 5600216891472911 9908449249536584 466893669566603
    26016547168003852 1689005490223322 34576509019106579 919619344143704 14877767745808777
    23465015822610897 1697865807784285
    == 0

-- The same vector through the pairing-only flat entry.
#guard entryPairingCheckBLS12381Flat
    4723949982046261 26389186136336841 22955272957228828 22576668396035382 3295141326912528
    27088287905603990 1626172343349748 34382561886139656 35118616544203344 22421831432215121
    715316485293993 3544016585857323 4747914519987390 549602399075547 0 31166152418316071
    24656158665645344 23862960266364986 4961791289559304 28513888841515496 10732077016656831
    646140636328684 5925942936473066 28547250980141282 14787245535183835 26421227826033703
    16951673667089376 35601599504673550 866473536916383 0 30241870206953459 20911176682300593
    31974793896184537 7169244387030379 18565281794696597 1293675757405020 997911016200219
    8166707122789356 13338899287514774 17208109689609746 23754124550082930 734222561229937
    6696526574841481 638239852923207 11967918744928580 28849062461347930 11025283849284305
    25572646105815191 7003667151087234 5159538147032177 1787190366663853 30303401009803205
    24224656151487751 34147712519544446 35600605674628487 35510628220301613 25546940576721077
    1674943181367303 31658673271037848 5723275100948652 31634512474107082 21381451252079155
    24039968394056477 4534408860157868 1799281140261727 9944681363306693 27505225836858928
    31890208072007662 28563187693232210 11029790983053839 20298343059056757 875466104465316
    9886713871335771 35008877280784470 4111208400032388 15197336424128849 22653283019723159
    3335452104532828 913503015204506 7333644762394812 18232133211007570 10646658936958380
    9193448602786830 5328723098002990 9065439155559154 1566716448340299 23590361809256363
    19461747460203915 35600650035393833 19531414008432640 26304004910254996 12335438504241751
    943061112266638 18316823042247343 32275944783082484 26779690145117689 10597500759406819
    32093288930624174 797926132788144 1166260857859419 1596489130225761 7145774252413232
    30877820215255195 35309339324508614 5600216891472911 9908449249536584 466893669566603
    26016547168003852 1689005490223322 34576509019106579 919619344143704 14877767745808777
    23465015822610897 1697865807784285
    == 1

-- Parity `#guard`s for `verifyFinalExpMergedBLS12381` & `entryTerminalPairingMergedBLS12381`
-- (positive `(O, O)` control + negative controls: zero `d`, zero `s`, mutated public binding,
-- mutated root claim, stage < 2, torsion `(0, 2)` and `(4, y)`).
#guard verifyFinalExpMergedBLS12381 fp12One fp12One fp6One == 1
#guard verifyFinalExpMergedBLS12381 fp12One fp12Zero fp6One == 0
#guard verifyFinalExpMergedBLS12381 fp12One fp12One fp6Zero == 0
#guard verifyFinalExpMergedBLS12381 fp12Zero fp12One fp6One == 0
#guard
  let polDig : DigestWords := { d0 := 1, d1 := 2, d2 := 3, d3 := 4, d4 := 5, d5 := 6, d6 := 7, d7 := 8 }
  let rootDig : DigestWords := { d0 := 11, d1 := 22, d2 := 33, d3 := 44, d4 := 55, d5 := 66, d6 := 77, d7 := 88 }
  let keyDig : DigestWords := { d0 := 9, d1 := 10, d2 := 11, d3 := 12, d4 := 13, d5 := 14, d6 := 15, d7 := 16 }
  let pairOO : AffinePairBLS12381L7 := { a := g1PointL7Inf, b := g1PointL7Inf }
  let tag := terminalClaimBindingDigest polDig rootDig keyDig 2 pairOO
  let lo := tag.d0 + 4294967296 * (tag.d1 + 4294967296 * (tag.d2 + 4294967296 * tag.d3))
  let hi := tag.d4 + 4294967296 * (tag.d5 + 4294967296 * (tag.d6 + 4294967296 * tag.d7))
  let badRoot : DigestWords := { rootDig with d0 := rootDig.d0 + 1 }
  let tor02 : G1PointL7 := { x := fq7Zero, y := { l0 := 2, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0, l6 := 0 }, isInf := 0 }
  let tor4 : G1PointL7 := toG1L7 blsTorsionPoint
  let tor4Neg : G1PointL7 := toG1L7 (g1Neg bls12381CurveParams blsTorsionPoint)
  let torTag02 := terminalClaimBindingDigest polDig rootDig keyDig 2 { a := tor02, b := g1PointL7Inf }
  let torLo02 := torTag02.d0 + 4294967296 * (torTag02.d1 + 4294967296 * (torTag02.d2 + 4294967296 * torTag02.d3))
  let torHi02 := torTag02.d4 + 4294967296 * (torTag02.d5 + 4294967296 * (torTag02.d6 + 4294967296 * torTag02.d7))
  let torTag4 := terminalClaimBindingDigest polDig rootDig keyDig 2 { a := tor4, b := tor4Neg }
  let torLo4 := torTag4.d0 + 4294967296 * (torTag4.d1 + 4294967296 * (torTag4.d2 + 4294967296 * torTag4.d3))
  let torHi4 := torTag4.d4 + 4294967296 * (torTag4.d5 + 4294967296 * (torTag4.d6 + 4294967296 * torTag4.d7))
  entryTerminalPairingMergedBLS12381 polDig rootDig keyDig lo hi 2 pairOO fp12One fp6One == 1 &&
  entryTerminalPairingMergedBLS12381 polDig rootDig keyDig (lo + 1) hi 2 pairOO fp12One fp6One == 0 &&
  entryTerminalPairingMergedBLS12381 polDig badRoot keyDig lo hi 2 pairOO fp12One fp6One == 0 &&
  entryTerminalPairingMergedBLS12381 polDig rootDig keyDig lo hi 1 pairOO fp12One fp6One == 0 &&
  entryTerminalPairingMergedBLS12381 polDig rootDig keyDig torLo02 torHi02 2 { a := tor02, b := g1PointL7Inf } fp12One fp6One == 0 &&
  entryTerminalPairingMergedBLS12381 polDig rootDig keyDig torLo4 torHi4 2 { a := tor4, b := tor4Neg } fp12One fp6One == 0

end PairingTests

end PairingPure
