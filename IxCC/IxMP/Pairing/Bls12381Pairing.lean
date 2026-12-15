import IxMP.Field.Bls12381Fq12
import IxMP.Curve.Bls12381G1

/-!
# Certified BLS12-381 Optimal Ate Pairing (`IxMP.Pairing.Bls12381Pairing`)

Implements the complete BLS12-381 optimal Ate pairing `e : G1 × G2 → G_T` directly over
`IxMP.Field.Bls12381Fq12` (`Fq6`, `Fq12`, `mulBy014`, `conj`, `inv`) and
`IxMP.Curve.Bls12381G1` (`G1Proj`, `G2Proj`, `g1Generator`, `g2Generator`):
- Frobenius endomorphisms `Fq2.frobP`, `Fq6.frobP{,2,3}`, and `Fq12.frobP{,2,3}` derived
  algebraically from `ξ^((p - 1)/6) ∈ Fq2`.
- Homogeneous projective M-type twist Miller-loop tangent/chord line evaluations (`doubleLine`,
  `addLine`) over the Hamming-weight-6 negative seed `x = -0xd201000000010000`.
- Complete final exponentiation `finalExp` (easy part `f^((p⁶ - 1)(p² + 1))` plus
  Hayashida-Hayasaka-Teruya 2020 cyclotomic hard part) and `pairing P Q`.
-/

set_option autoImplicit false

namespace IxMP.Field.Bls12381

open IxMP.Fixed

/-! ## Frobenius Constants and Endomorphisms on `Fq2`, `Fq6`, `Fq12` -/

/-- `(p - 1) / 6` (379 bits) for computing the fundamental Frobenius constant `ξ^((p - 1)/6)`. -/
def fqPMinus1Div6 : U384 :=
  ⟨0x49aa7ffffffff1c7, 0x051caaaa72e35555, 0xe688231ad3c82906,
   0xe613e1eb7deb831f, 0x0c849bf3b5e1f223, 0x045582fc5eeaa66f⟩

/-- Binary square-and-multiply loop in `Fq2` over a public `U384` exponent. -/
def fq2PowConstLoop (base acc : Fq2) (exp : U384) : Nat → Fq2
  | 0 => acc
  | n + 1 =>
    let sq := Fq2.sqr acc
    let next := if u384Bit exp n then Fq2.mul sq base else sq
    fq2PowConstLoop base next exp n

/-- Fundamental `Fq12` Frobenius constant `ξ^((p - 1)/6) ∈ Fq2`. -/
def frob12C1_1 : Fq2 := fq2PowConstLoop Fq2.xi Fq2.one fqPMinus1Div6 379

/-- `Fq6` `p`-Frobenius constant `ξ^((p - 1)/3) = (ξ^((p - 1)/6))²`. -/
def frob6C1_1 : Fq2 := Fq2.sqr frob12C1_1

/-- `Fq6` `p`-Frobenius constant `ξ^(2(p - 1)/3) = (ξ^((p - 1)/3))²`. -/
def frob6C2_1 : Fq2 := Fq2.sqr frob6C1_1

/-- `Fq6` `p²`-Frobenius constant `ξ^((p² - 1)/3) = conj(ξ^((p - 1)/3)) · ξ^((p - 1)/3)`. -/
def frob6C1_2 : Fq2 := Fq2.mul (Fq2.conj frob6C1_1) frob6C1_1

/-- `Fq6` `p²`-Frobenius constant `ξ^(2(p² - 1)/3)`. -/
def frob6C2_2 : Fq2 := Fq2.mul (Fq2.conj frob6C2_1) frob6C2_1

/-- `Fq6` `p³`-Frobenius constant `ξ^((p³ - 1)/3) = u`. -/
def frob6C1_3 : Fq2 := Fq2.mul (Fq2.conj frob6C1_2) frob6C1_1

/-- `Fq6` `p³`-Frobenius constant `ξ^(2(p³ - 1)/3) = -1`. -/
def frob6C2_3 : Fq2 := Fq2.mul (Fq2.conj frob6C2_2) frob6C2_1

/-- `Fq12` `p²`-Frobenius constant `ξ^((p² - 1)/6)`. -/
def frob12C1_2 : Fq2 := Fq2.mul (Fq2.conj frob12C1_1) frob12C1_1

/-- `Fq12` `p³`-Frobenius constant `ξ^((p³ - 1)/6)`. -/
def frob12C1_3 : Fq2 := Fq2.mul (Fq2.conj frob12C1_2) frob12C1_1

/-- `p`-Frobenius endomorphism on `Fq2` (`u^p = -u` since `p ≡ 3 (mod 4)`). -/
@[inline] def Fq2.frobP (a : Fq2) : Fq2 := Fq2.conj a

/-- Scalar multiplication of an `Fq6` element by an `Fq2` element. -/
@[inline] def Fq6.mulByFq2 (a : Fq6) (s : Fq2) : Fq6 :=
  ⟨Fq2.mul a.c0 s, Fq2.mul a.c1 s, Fq2.mul a.c2 s⟩

/-- `p`-Frobenius endomorphism `a ↦ a^p` on `Fq6`. -/
def Fq6.frobP (a : Fq6) : Fq6 :=
  ⟨Fq2.frobP a.c0, Fq2.mul (Fq2.frobP a.c1) frob6C1_1, Fq2.mul (Fq2.frobP a.c2) frob6C2_1⟩

/-- `p²`-Frobenius endomorphism `a ↦ a^(p²)` on `Fq6`. -/
def Fq6.frobP2 (a : Fq6) : Fq6 :=
  ⟨a.c0, Fq2.mul a.c1 frob6C1_2, Fq2.mul a.c2 frob6C2_2⟩

/-- `p³`-Frobenius endomorphism `a ↦ a^(p³)` on `Fq6`. -/
def Fq6.frobP3 (a : Fq6) : Fq6 :=
  ⟨Fq2.frobP a.c0, Fq2.mul (Fq2.frobP a.c1) frob6C1_3, Fq2.mul (Fq2.frobP a.c2) frob6C2_3⟩

/-- `p`-Frobenius endomorphism `a ↦ a^p` on `Fq12`. -/
def Fq12.frobP (a : Fq12) : Fq12 :=
  ⟨Fq6.frobP a.c0, Fq6.mulByFq2 (Fq6.frobP a.c1) frob12C1_1⟩

/-- `p²`-Frobenius endomorphism `a ↦ a^(p²)` on `Fq12`. -/
def Fq12.frobP2 (a : Fq12) : Fq12 :=
  ⟨Fq6.frobP2 a.c0, Fq6.mulByFq2 (Fq6.frobP2 a.c1) frob12C1_2⟩

/-- `p³`-Frobenius endomorphism `a ↦ a^(p³)` on `Fq12`. -/
def Fq12.frobP3 (a : Fq12) : Fq12 :=
  ⟨Fq6.frobP3 a.c0, Fq6.mulByFq2 (Fq6.frobP3 a.c1) frob12C1_3⟩

end IxMP.Field.Bls12381

namespace IxMP.Pairing.Bls12381

open IxMP.Fixed
open IxMP.Field.Bls12381
open IxMP.Curve.Bls12381

/-! ## BLS12-381 Pairing Parameters and Affine Conversions -/

/-- Magnitude `|x|` of the negative BLS12-381 seed `x = -0xd201000000010000` (64 bits, HW 6). -/
def blsX : UInt64 := 0xd201000000010000

/-- `2⁻¹ mod p = (p + 1) / 2` in Montgomery `Fq` form. -/
def fqTwoInv : U384 :=
  Fq.toMont
    ⟨0xdcff7fffffffd556, 0x0f55ffff58a9ffff, 0xb39869507b587b12,
     0xb23ba5c279c2895f, 0x258dd3db21a5d66b, 0x0d0088f51cbff34d⟩

/-- Extract bit `i` (`0 ≤ i < 64`) of a `UInt64` word as a `Bool`. -/
@[inline] def u64Bit (w : UInt64) (i : Nat) : Bool :=
  ((w >>> UInt64.ofNat i) &&& 1) == 1

/-- Scale an `Fq2` element by an `Fq` scalar. -/
@[inline] def fq2MulByFq (a : Fq2) (s : U384) : Fq2 :=
  ⟨Fq.mul a.c0 s, Fq.mul a.c1 s⟩

/-- Double an `Fq2` element (`2·a`). -/
@[inline] def fq2Double (a : Fq2) : Fq2 := Fq2.add a a

/-- Triple an `Fq2` element (`3·a`). -/
@[inline] def fq2Triple (a : Fq2) : Fq2 := Fq2.add (Fq2.add a a) a

/-- Convert a homogeneous projective `G1` point to affine `(x/z, y/z)`, or `none` if `z = 0`. -/
def g1ToAffine (P : G1Proj) : Option (U384 × U384) :=
  if P.z == Fq.zero then none
  else
    let zInv := Fq.inv P.z
    some (Fq.mul P.x zInv, Fq.mul P.y zInv)

/-- Convert a homogeneous projective `G2` point to affine `(x/z, y/z)`, or `none` if `z = 0`. -/
def g2ToAffine (Q : G2Proj) : Option (Fq2 × Fq2) :=
  if Q.z == Fq2.zero then none
  else
    let zInv := Fq2.inv Q.z
    some (Fq2.mul Q.x zInv, Fq2.mul Q.y zInv)

/-! ## Projective M-Type Twist Miller-Loop Line Functions -/

/-- Homogeneous projective `G2` doubling and tangent-line evaluation at affine `P = (xP, yP)`.
Returns `(2T, c0, c1, c4)` representing the sparse `Fq12` line `(c0 + c1·v) + (c4·v)·w`
for the M-type sextic twist `E'(Fq2): y² = x³ + 4(1 + u)`. -/
def doubleLine (T : G2Proj) (xP yP : U384) : G2Proj × Fq2 × Fq2 × Fq2 :=
  let a := fq2MulByFq (Fq2.mul T.x T.y) fqTwoInv
  let b := Fq2.sqr T.y
  let c := Fq2.sqr T.z
  let e := Fq2.mul b4G2 (fq2Triple c)
  let f := fq2Triple e
  let g := fq2MulByFq (Fq2.add b f) fqTwoInv
  let h := Fq2.sub (Fq2.sqr (Fq2.add T.y T.z)) (Fq2.add b c)
  let i := Fq2.sub e b
  let j := Fq2.sqr T.x
  let e2 := Fq2.sqr e
  let nx := Fq2.mul a (Fq2.sub b f)
  let ny := Fq2.sub (Fq2.sqr g) (fq2Triple e2)
  let nz := Fq2.mul b h
  let c0 := i
  let c1 := fq2MulByFq (fq2Triple j) xP
  let c4 := fq2MulByFq (Fq2.neg h) yP
  (⟨nx, ny, nz⟩, c0, c1, c4)

/-- Homogeneous projective `G2` mixed addition `T + Q` and chord-line evaluation at affine
`P = (xP, yP)`. Returns `(T + Q, c0, c1, c4)` for `Fq12.mulBy014`. -/
def addLine (T : G2Proj) (qx qy : Fq2) (xP yP : U384) : G2Proj × Fq2 × Fq2 × Fq2 :=
  let theta := Fq2.sub T.y (Fq2.mul qy T.z)
  let lam := Fq2.sub T.x (Fq2.mul qx T.z)
  let c := Fq2.sqr theta
  let d := Fq2.sqr lam
  let e := Fq2.mul lam d
  let f := Fq2.mul T.z c
  let g := Fq2.mul T.x d
  let h := Fq2.sub (Fq2.add e f) (fq2Double g)
  let nx := Fq2.mul lam h
  let ny := Fq2.sub (Fq2.mul theta (Fq2.sub g h)) (Fq2.mul e T.y)
  let nz := Fq2.mul T.z e
  let j := Fq2.sub (Fq2.mul theta qx) (Fq2.mul lam qy)
  let c0 := j
  let c1 := fq2MulByFq (Fq2.neg theta) xP
  let c4 := fq2MulByFq lam yP
  (⟨nx, ny, nz⟩, c0, c1, c4)

/-- Recursive Miller loop over bits `n - 1` down to `0` of `blsX`. -/
def millerLoopStep (xP yP : U384) (qx qy : Fq2) (T : G2Proj) (f : Fq12) : Nat → Fq12
  | 0 => f
  | n + 1 =>
    let f := Fq12.sqr f
    let (T, c0, c1, c4) := doubleLine T xP yP
    let f := Fq12.mulBy014 f c0 c1 c4
    if u64Bit blsX n then
      let (T, a0, a1, a4) := addLine T qx qy xP yP
      let f := Fq12.mulBy014 f a0 a1 a4
      millerLoopStep xP yP qx qy T f n
    else
      millerLoopStep xP yP qx qy T f n

/-- Optimal Ate Miller loop on affine inputs `(xP, yP) ∈ G1`, `(qx, qy) ∈ G2`, including
final conjugation for the negative BLS12-381 seed `x < 0`. -/
def millerLoopAffine (xP yP : U384) (qx qy : Fq2) : Fq12 :=
  Fq12.conj (millerLoopStep xP yP qx qy ⟨qx, qy, Fq2.one⟩ Fq12.one 63)

/-- Optimal Ate Miller loop on projective points, returning `Fq12.one` if either is `O`. -/
def millerLoop (P : G1Proj) (Q : G2Proj) : Fq12 :=
  match g1ToAffine P, g2ToAffine Q with
  | some (xP, yP), some (qx, qy) => millerLoopAffine xP yP qx qy
  | _, _ => Fq12.one

/-! ## Final Exponentiation and Complete Optimal Ate Pairing -/

/-- Binary square-and-multiply loop for `a^|x|` over bits `n - 1` down to `0` of `blsX`. -/
def powAbsXLoop (base acc : Fq12) : Nat → Fq12
  | 0 => acc
  | n + 1 =>
    let sq := Fq12.sqr acc
    let next := if u64Bit blsX n then Fq12.mul sq base else sq
    powAbsXLoop base next n

/-- Compute `a^|x|` in `Fq12` where `|x| = 0xd201000000010000` (64 bits, MSB bit 63 = 1). -/
def powAbsX (a : Fq12) : Fq12 :=
  powAbsXLoop a a 63

/-- Compute `a^x` for `a ∈ G_Φ6(Fq12)` where `x = -|x| < 0` (`inv = conj` in `G_Φ6`). -/
def expByX (a : Fq12) : Fq12 :=
  Fq12.conj (powAbsX a)

/-- Easy part of the BLS12-381 final exponentiation: `f ↦ f^((p⁶ - 1)(p² + 1)) ∈ G_Φ6(Fq12)`. -/
def easyFinalExp (f : Fq12) : Fq12 :=
  let f1 := Fq12.mul (Fq12.conj f) (Fq12.inv f)
  Fq12.mul (Fq12.frobP2 f1) f1

/-- Hard part of the BLS12-381 final exponentiation (Hayashida-Hayasaka-Teruya 2020):
raises `m ∈ G_Φ6(Fq12)` to `3 · (p⁴ - p² + 1) / r` (`gcd(3, r) = 1`). -/
def hardFinalExp (m : Fq12) : Fq12 :=
  let y0 := Fq12.sqr m
  let y1 := Fq12.mul (expByX m) (Fq12.conj m)
  let y2 := expByX y1
  let y1 := Fq12.mul (Fq12.conj y1) y2
  let y2 := expByX y1
  let y1 := Fq12.mul (Fq12.frobP y1) y2
  let r3 := Fq12.mul m y0
  let y0 := expByX y1
  let y2 := expByX y0
  let y0 := Fq12.frobP2 y1
  let y1 := Fq12.mul (Fq12.mul (Fq12.conj y1) y2) y0
  Fq12.mul r3 y1

/-- Complete BLS12-381 final exponentiation mapping `Fq12*` into the order-`r` subgroup `G_T`. -/
def finalExp (f : Fq12) : Fq12 :=
  hardFinalExp (easyFinalExp f)

/-- Complete BLS12-381 optimal Ate pairing `e : G1 × G2 → G_T`, returning `Fq12.one` when
either input point is the point at infinity. -/
def pairing (P : G1Proj) (Q : G2Proj) : Fq12 :=
  match g1ToAffine P, g2ToAffine Q with
  | some (xP, yP), some (qx, qy) => finalExp (millerLoopAffine xP yP qx qy)
  | _, _ => Fq12.one

end IxMP.Pairing.Bls12381
