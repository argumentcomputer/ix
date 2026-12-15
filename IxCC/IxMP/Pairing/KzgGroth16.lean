import IxMP.Pairing.Bls12381Pairing

/-!
# Certified KZG10 Polynomial Commitments and Groth16 zk-SNARK Verifier (`IxMP.Pairing.KzgGroth16`)

Implements BLS12-381 scalar-field arithmetic (`Fr = ℤ_r`), polynomial evaluation and linear
synthetic division (`polyDivLinear`), the KZG10 polynomial commitment scheme (setup, commit,
single/batch opening, 2-pairing and single-final-exponentiation verification), and the
Groth16 zk-SNARK verifier plus a complete multi-gate (`x³ + x² + 5 = out`) blinded demo
setup and prover over `IxMP.Pairing.Bls12381Pairing`.
-/

set_option autoImplicit false

namespace IxMP.Pairing.Bls12381

open IxMP.Fixed
open IxMP.Field.Bls12381
open IxMP.Curve.Bls12381

/-! ## BLS12-381 Scalar Field `Fr = ℤ_r` and Polynomials -/

/-- BLS12-381 prime subgroup order `r` (255-bit prime). -/
def bls12381OrderR : Nat :=
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- Reduce a natural number into canonical `Fr` form (`< r`). -/
@[inline] def frFromNat (a : Nat) : Nat :=
  a % bls12381OrderR

/-- Convert a scalar (reduced mod `r`) to a `U256` for `G1Proj.scalarMul` / `G2Proj.scalarMul`. -/
@[inline] def frToU256 (a : Nat) : U256 :=
  U256.ofNat (a % bls12381OrderR)

/-- Scalar addition `(a + b) mod r`. -/
@[inline] def frAdd (a b : Nat) : Nat :=
  (a + b) % bls12381OrderR

/-- Scalar subtraction `(a - b) mod r`. -/
@[inline] def frSub (a b : Nat) : Nat :=
  (a % bls12381OrderR + bls12381OrderR - b % bls12381OrderR) % bls12381OrderR

/-- Scalar negation `(-a) mod r`. -/
@[inline] def frNeg (a : Nat) : Nat :=
  frSub 0 a

/-- Scalar multiplication `(a * b) mod r`. -/
@[inline] def frMul (a b : Nat) : Nat :=
  (a * b) % bls12381OrderR

/-- Fuel-bounded binary square-and-multiply in `Fr`. -/
def frPowLoop (base acc exp : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 =>
    let next := if exp % 2 == 1 then frMul acc base else acc
    frPowLoop (frMul base base) next (exp / 2) n

/-- Scalar exponentiation `a^e mod r` for `e < 2^256`. -/
def frPow (a e : Nat) : Nat :=
  frPowLoop (a % bls12381OrderR) 1 e 256

/-- Scalar inversion `a^(r - 2) mod r` via Fermat's Little Theorem (`frInv 0 = 0`). -/
def frInv (a : Nat) : Nat :=
  frPow a (bls12381OrderR - 2)

/-- Horner evaluation of a little-endian polynomial `c₀ + c₁ X + … + c_d X^d` at `x` in `Fr`. -/
def polyEval : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, x => frAdd c (frMul x (polyEval cs x))

/-- Linear synthetic division by `(X - z)` in `Fr`, returning `(q, p(z))` such that
`p(X) = q(X) · (X - z) + p(z)` in `Fr[X]`. -/
def polyDivLinearAux : List Nat → Nat → List Nat × Nat
  | [], _ => ([], 0)
  | [c], _ => ([], frFromNat c)
  | c :: c' :: cs, z =>
    let (q', y') := polyDivLinearAux (c' :: cs) z
    (y' :: q', frAdd c (frMul z y'))

/-- Quotient polynomial `q(X) = (p(X) - p(z)) / (X - z)` in `Fr[X]`. -/
def polyDivLinear (poly : List Nat) (z : Nat) : List Nat :=
  (polyDivLinearAux poly z).1

/-! ## KZG10 Polynomial Commitment Scheme over BLS12-381 -/

/-- Structured Reference String (SRS) for KZG10 commitments up to degree `g1Powers.size - 1`. -/
structure KzgSrs where
  g1Powers : Array G1Proj
  g2Gen : G2Proj
  g2Tau : G2Proj
  deriving Repr, DecidableEq, BEq

/-- Build the array `[G₁, [τ]G₁, …, [τ^d]G₁]` iteratively. -/
def kzgSetupLoop (tauU : U256) (cur : G1Proj) (acc : Array G1Proj) : Nat → Array G1Proj
  | 0 => acc.push cur
  | n + 1 =>
    let next := G1Proj.scalarMul tauU cur
    kzgSetupLoop tauU next (acc.push cur) n

/-- Deterministic KZG10 trusted setup from secret `tau` up to degree `maxDegree`. -/
def kzgSetup (tau : Nat) (maxDegree : Nat) : KzgSrs :=
  let tauU := frToU256 tau
  { g1Powers := kzgSetupLoop tauU g1Generator #[] maxDegree
    g2Gen := g2Generator
    g2Tau := G2Proj.scalarMul tauU g2Generator }

/-- Accumulate `∑ cᵢ · powers[i]` over a little-endian polynomial coefficient list. -/
def kzgCommitLoop (powers : Array G1Proj) (acc : G1Proj) (idx : Nat) : List Nat → G1Proj
  | [] => acc
  | c :: cs =>
    let term :=
      if h : idx < powers.size then
        G1Proj.scalarMul (frToU256 c) powers[idx]
      else
        G1Proj.zero
    kzgCommitLoop powers (G1Proj.add acc term) (idx + 1) cs

/-- Commit to a polynomial `p(X) = ∑ cᵢ Xⁱ` as `C = [p(τ)]G₁`. -/
def kzgCommit (srs : KzgSrs) (poly : List Nat) : G1Proj :=
  kzgCommitLoop srs.g1Powers G1Proj.zero 0 poly

/-- Open a polynomial `p(X)` at point `z`, returning `(y = p(z), π = [q(τ)]G₁)`. -/
def kzgOpen (srs : KzgSrs) (poly : List Nat) (z : Nat) : Nat × G1Proj :=
  (polyEval poly z, kzgCommit srs (polyDivLinear poly z))

/-- Left-hand pairing `e(C - [y]G₁, G₂)` of the KZG10 verification equation. -/
def kzgVerifyLhs (srs : KzgSrs) (comm : G1Proj) (y : Nat) : Fq12 :=
  let lhsG1 := G1Proj.add comm (G1Proj.neg (G1Proj.scalarMul (frToU256 y) g1Generator))
  pairing lhsG1 srs.g2Gen

/-- Right-hand pairing `e(π, [τ]G₂ - [z]G₂)` of the KZG10 verification equation. -/
def kzgVerifyRhs (srs : KzgSrs) (z : Nat) (proof : G1Proj) : Fq12 :=
  let rhsG2 := G2Proj.add srs.g2Tau (G2Proj.neg (G2Proj.scalarMul (frToU256 z) srs.g2Gen))
  pairing proof rhsG2

/-- Verify a KZG10 opening `(comm, z, y, proof)`:
`e(C - [y]G₁, G₂) == e(π, [τ]G₂ - [z]G₂)`. -/
def kzgVerify (srs : KzgSrs) (comm : G1Proj) (z y : Nat) (proof : G1Proj) : Bool :=
  kzgVerifyLhs srs comm y == kzgVerifyRhs srs z proof

/-- Equivalent single-final-exponentiation KZG10 verification:
`finalExp (millerLoop (C - [y]G₁) G₂ · millerLoop (-π) ([τ]G₂ - [z]G₂)) == 1`. -/
def kzgVerifyMultiPairing (srs : KzgSrs) (comm : G1Proj) (z y : Nat) (proof : G1Proj) : Bool :=
  let lhsG1 := G1Proj.add comm (G1Proj.neg (G1Proj.scalarMul (frToU256 y) g1Generator))
  let rhsG2 := G2Proj.add srs.g2Tau (G2Proj.neg (G2Proj.scalarMul (frToU256 z) srs.g2Gen))
  let m := Fq12.mul (millerLoop lhsG1 srs.g2Gen) (millerLoop (G1Proj.neg proof) rhsG2)
  finalExp m == Fq12.one

/-- Single KZG10 opening claim `(comm, z, y, proof)` for batched multi-point verification. -/
structure KzgClaim where
  comm : G1Proj
  z : Nat
  y : Nat
  proof : G1Proj
  deriving Repr, DecidableEq, BEq

/-- Accumulate random linear combinations `(∑ γⁱ (Cᵢ - [yᵢ]G₁ + [zᵢ]πᵢ), ∑ γⁱ πᵢ)`. -/
def kzgBatchAccum (gamma gammaPow : Nat) (accL accR : G1Proj) : List KzgClaim → G1Proj × G1Proj
  | [] => (accL, accR)
  | cl :: rest =>
    let cmY := G1Proj.add cl.comm (G1Proj.neg (G1Proj.scalarMul (frToU256 cl.y) g1Generator))
    let zPi := G1Proj.scalarMul (frToU256 cl.z) cl.proof
    let termL := G1Proj.scalarMul (frToU256 gammaPow) (G1Proj.add cmY zPi)
    let termR := G1Proj.scalarMul (frToU256 gammaPow) cl.proof
    kzgBatchAccum gamma (frMul gammaPow gamma)
      (G1Proj.add accL termL) (G1Proj.add accR termR) rest

/-- Random-linear-combination KZG10 batch verifier over arbitrary distinct evaluation points
using only two pairings: `e(∑ γⁱ (Cᵢ - [yᵢ]G₁ + [zᵢ]πᵢ), G₂) == e(∑ γⁱ πᵢ, [τ]G₂)`. -/
def kzgBatchVerify (srs : KzgSrs) (gamma : Nat) (claims : List KzgClaim) : Bool :=
  let (accL, accR) := kzgBatchAccum gamma 1 G1Proj.zero G1Proj.zero claims
  pairing accL srs.g2Gen == pairing accR srs.g2Tau

/-! ## Groth16 zk-SNARK Verifier and Demo Prover over BLS12-381 -/

/-- Groth16 verifying key over BLS12-381. -/
structure Groth16Vk where
  alphaG1 : G1Proj
  betaG2 : G2Proj
  gammaG2 : G2Proj
  deltaG2 : G2Proj
  ic : Array G1Proj
  deriving Repr, DecidableEq, BEq

/-- Groth16 zero-knowledge proof `(A ∈ G₁, B ∈ G₂, C ∈ G₁)`. -/
structure Groth16Proof where
  a : G1Proj
  b : G2Proj
  c : G1Proj
  deriving Repr, DecidableEq, BEq

/-- Check that every element of `xs` from `idx` onward (for `fuel` steps) is `< bls12381OrderR`. -/
def allLtRLoop (xs : Array Nat) : Nat → Nat → Bool
  | _, 0 => true
  | idx, fuel + 1 =>
    if h : idx < xs.size then
      if xs[idx] < bls12381OrderR then
        allLtRLoop xs (idx + 1) fuel
      else
        false
    else
      true

/-- Check that every public scalar input is canonical (`< bls12381OrderR`). -/
def allLtR (xs : Array Nat) : Bool :=
  allLtRLoop xs 0 xs.size

/-- Accumulate `vk_x = acc + ∑ pubInputs[i] · ic[i + 1]`. -/
def groth16AccumIc (ic : Array G1Proj) (pubInputs : Array Nat) (acc : G1Proj) :
    Nat → Nat → G1Proj
  | _, 0 => acc
  | idx, fuel + 1 =>
    let term :=
      if h1 : idx < pubInputs.size then
        if h2 : idx + 1 < ic.size then
          G1Proj.scalarMul (frToU256 pubInputs[idx]) ic[idx + 1]
        else
          G1Proj.zero
      else
        G1Proj.zero
    groth16AccumIc ic pubInputs (G1Proj.add acc term) (idx + 1) fuel

/-- Compute the linear combination `vk_x = ic[0] + ∑ pubInputs[i] · ic[i + 1]`. -/
def groth16ComputeVkX (vk : Groth16Vk) (pubInputs : Array Nat) : G1Proj :=
  let base := if h : 0 < vk.ic.size then vk.ic[0] else G1Proj.zero
  groth16AccumIc vk.ic pubInputs base 0 pubInputs.size

/-- Verify a Groth16 proof against verifying key `vk` and public scalar inputs `pubInputs`:
1. Enforces `pubInputs.size + 1 == vk.ic.size` and every input `< r`.
2. Computes `vk_x = ic[0] + ∑ pubInputs[i] · ic[i + 1]`.
3. Checks `e(A, B) == e(α, β) · e(vk_x, γ) · e(C, δ)`. -/
def groth16Verify (vk : Groth16Vk) (pubInputs : Array Nat) (proof : Groth16Proof) : Bool :=
  if pubInputs.size + 1 != vk.ic.size then
    false
  else if !allLtR pubInputs then
    false
  else
    let vkX := groth16ComputeVkX vk pubInputs
    let lhs := pairing proof.a proof.b
    let rhs := Fq12.mul
      (Fq12.mul (pairing vk.alphaG1 vk.betaG2) (pairing vkX vk.gammaG2))
      (pairing proof.c vk.deltaG2)
    lhs == rhs

/-- Equivalent single-final-exponentiation Groth16 verifier checking
`finalExp (millerLoop A B · millerLoop (-α) β · millerLoop (-vk_x) γ · millerLoop (-C) δ) == 1`. -/
def groth16VerifyMultiPairing (vk : Groth16Vk) (pubInputs : Array Nat)
    (proof : Groth16Proof) : Bool :=
  if pubInputs.size + 1 != vk.ic.size then
    false
  else if !allLtR pubInputs then
    false
  else
    let vkX := groth16ComputeVkX vk pubInputs
    let m0 := Fq12.mul (millerLoop proof.a proof.b) (millerLoop (G1Proj.neg vk.alphaG1) vk.betaG2)
    let m1 := Fq12.mul (millerLoop (G1Proj.neg vkX) vk.gammaG2)
      (millerLoop (G1Proj.neg proof.c) vk.deltaG2)
    finalExp (Fq12.mul m0 m1) == Fq12.one

/-- Toxic-waste trapdoor for the 2-constraint QAP demo circuit `x³ + x² + 5 = out`. -/
structure Groth16DemoTrapdoor where
  alpha : Nat
  beta : Nat
  gamma : Nat
  delta : Nat
  tau : Nat
  deriving Repr, DecidableEq, BEq

/-- Construct the Groth16 verifying key for the 2-constraint QAP circuit
`Gate 1: x · x = y`, `Gate 2: y · (x + 1) = out - 5` (`x³ + x² + 5 = out`,
vanishing polynomial `t(X) = (X - 1)(X - 2)`). -/
def groth16SetupDemo (td : Groth16DemoTrapdoor) : Groth16Vk :=
  let gInv := frInv td.gamma
  let tm1 := frSub td.tau 1
  -- Public wire 0 (const 1): u0 = 0, v0 = τ - 1, w0 = -5(τ - 1)
  let ic0 := frMul (frMul (frSub td.alpha 5) tm1) gInv
  -- Public wire 1 (out): u1 = 0, v1 = 0, w1 = τ - 1
  let ic1 := frMul tm1 gInv
  { alphaG1 := G1Proj.scalarMul (frToU256 td.alpha) g1Generator
    betaG2 := G2Proj.scalarMul (frToU256 td.beta) g2Generator
    gammaG2 := G2Proj.scalarMul (frToU256 td.gamma) g2Generator
    deltaG2 := G2Proj.scalarMul (frToU256 td.delta) g2Generator
    ic := #[G1Proj.scalarMul (frToU256 ic0) g1Generator,
            G1Proj.scalarMul (frToU256 ic1) g1Generator] }

/-- Construct a blinded Groth16 proof `(A, B, C)` for the 2-constraint QAP circuit
`x³ + x² + 5 = out` with private witness `x` (`y = x²`, non-zero quotient `h = y - x`)
and random zero-knowledge blinding scalars `rBlind`, `sBlind`. -/
def groth16ProveDemo (td : Groth16DemoTrapdoor) (x rBlind sBlind : Nat) :
    Nat × Groth16Proof :=
  let y := frMul x x
  let out := frAdd (frAdd (frMul y x) y) 5
  let tm1 := frSub td.tau 1
  let twoMT := frSub 2 td.tau
  let tm2 := frSub td.tau 2
  let dInv := frInv td.delta
  -- Wire evaluations at τ
  let aWit := frAdd (frMul x twoMT) (frMul y tm1)
  let bWit := frAdd x tm1
  -- Quotient h(X) = y - x, t(τ) = (τ - 1)(τ - 2)
  let h := frSub y x
  let ht := frMul h (frMul tm1 tm2)
  -- Private wire Lagrange combinations l2, l3
  let l2 := frMul (frAdd (frMul td.beta twoMT) td.alpha) dInv
  let l3 := frMul (frAdd (frMul td.beta tm1) twoMT) dInv
  let lSum := frAdd (frMul x l2) (frMul y l3)
  -- Blinded proof exponents
  let aExp := frAdd (frAdd td.alpha aWit) (frMul rBlind td.delta)
  let bExp := frAdd (frAdd td.beta bWit) (frMul sBlind td.delta)
  let blindC := frSub
    (frAdd (frMul sBlind aExp) (frMul rBlind bExp))
    (frMul (frMul rBlind sBlind) td.delta)
  let cExp := frAdd (frAdd lSum (frMul ht dInv)) blindC
  (out,
   { a := G1Proj.scalarMul (frToU256 aExp) g1Generator
     b := G2Proj.scalarMul (frToU256 bExp) g2Generator
     c := G1Proj.scalarMul (frToU256 cExp) g1Generator })

end IxMP.Pairing.Bls12381
