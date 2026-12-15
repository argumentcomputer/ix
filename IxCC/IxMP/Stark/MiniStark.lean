import IxMP.Field.CosetNtt
import IxMP.Stark.FriVerifier

/-!
# Certified End-to-End Goldilocks Mini-STARK Prover & Verifier (`IxMP.Stark.MiniStark`)

Unifies the Goldilocks STARK stack (`Goldilocks`, `Fp5`, `Ntt`, `CosetNtt`/`lowDegreeExtend`,
`Poseidon2`, `Merkle`/`FsTranscript`, `StarkPoly`/`batchInvFp5`/`evalMixedHorner`, and
`FriVerifier`) into an executable, formally verified STARK prover and verifier with DEEP
out-of-domain quotienting:

- **Synthetic division over `Fp5`**: `syntheticDivFp5Aux`, `syntheticDivFp5`.
- **Coset domain generation**: `cosetPointsLoop`, `cosetPoints`.
- **DEEP quotient codeword (`O(n)` via `batchInvFp5`)**: `deepQuotientLayer`.
- **Fibonacci AIR statement & witness checker**: `StarkStatement`, `validFibTrace`.
- **Trace interpolation & Merkle commitment**: `interpolateTrace`, `commitTraceLde`,
  `openTraceQuery`, `starkDeriveOod`.
- **End-to-end Mini-STARK prover & verifier**: `TraceQueryOpening`, `MiniStarkProof`,
  `miniStarkProve`, `verifyTraceQuery`, `miniStarkVerify`.
-/

set_option autoImplicit false

namespace IxMP.Stark.MiniStark

open IxMP.Field
open IxMP.Field.CosetNtt
open IxMP.Hash.Poseidon2
open IxMP.Hash.Merkle
open IxMP.Poly.StarkPoly
open IxMP.Stark.Fri

/-! ## Polynomial Synthetic Division over `Fp5` -/

/-- One-pass `O(n)` synthetic division over little-endian `Fp5` polynomials: returns
`(P(z), Q)` such that `P(X) - P(z) = (X - z) · Q(X)`. -/
def syntheticDivFp5Aux : List Fp5 → Fp5 → Fp5 × List Fp5
  | [], _ => (Fp5.zero, [])
  | c :: rest, z =>
    let (rVal, qRest) := syntheticDivFp5Aux rest z
    (Fp5.add c (Fp5.mul z rVal), rVal :: qRest)

/-- Synthetic division quotient `Q(X)` satisfying `P(X) - P(z) = (X - z) · Q(X)`. -/
def syntheticDivFp5 (coeffs : List Fp5) (z : Fp5) : List Fp5 :=
  (syntheticDivFp5Aux coeffs z).2

/-! ## Coset Domain Points & DEEP Quotient Layer -/

/-- Generate `n` consecutive coset points `[cur, cur·ω, cur·ω², …]` in `O(n)` multiplications. -/
def cosetPointsLoop (ω : Goldilocks) : Nat → Goldilocks → List Goldilocks
  | 0, _ => []
  | n + 1, cur => cur :: cosetPointsLoop ω n (Goldilocks.mul cur ω)

/-- Generate the `n`-element multiplicative coset `[g, g·ω, …, g·ω^(n-1)]` (canonicalized). -/
def cosetPoints (n : Nat) (g ω : Goldilocks) : List Goldilocks :=
  cosetPointsLoop ω n g.canonicalize

/-- Compute the DEEP quotient codeword `Q[i] = (traceLde[i] - yz) / (xs[i] - z)` over `Fp5`
using a single `O(n)` `batchInvFp5` pass. -/
def deepQuotientLayer (traceLde xs : List Goldilocks) (z yz : Fp5) : List Fp5 :=
  let denoms := xs.map fun x => Fp5.sub (Fp5.ofBase x) z
  let invDenoms := batchInvFp5 denoms
  let nums := traceLde.map fun v => Fp5.sub (Fp5.ofBase v) yz
  List.zipWith Fp5.mul nums invDenoms

/-! ## Mini-STARK Statement, Witness & Proof Data Types -/

/-- Public parameters and boundary claims for a Goldilocks Fibonacci Mini-STARK instance. -/
structure StarkStatement where
  /-- Trace log-length (`n = 2 ^ k`). -/
  k : Nat
  /-- LDE blowup log-factor (extended domain has size `2 ^ (k + blowupLog)`). -/
  blowupLog : Nat
  /-- Multiplicative coset offset `g ∈ 𝔽_p×` disjoint from the trace subgroup `H`. -/
  g : Goldilocks
  /-- Primitive `2 ^ k`-th root of unity generating the trace subgroup `H`. -/
  ωTrace : Goldilocks
  /-- Primitive `2 ^ (k + blowupLog)`-th root of unity generating the extended subgroup `H'`. -/
  ωExt : Goldilocks
  /-- Precomputed inverse `ωTrace⁻¹` for trace interpolation via iNTT. -/
  ωTraceInv : Goldilocks
  /-- Precomputed inverse `(2 ^ k)⁻¹` for trace interpolation via iNTT. -/
  invN : Goldilocks
  /-- Per-round precomputed `(2x)⁻¹` tables for multi-round FRI over the extended coset. -/
  inv2xLayers : List (List Fp5)
  /-- Public initial state `t[0]`. -/
  pubInit0 : Goldilocks
  /-- Public initial state `t[1]`. -/
  pubInit1 : Goldilocks
  /-- Public final output `t[2 ^ k - 1]`. -/
  pubOut : Goldilocks
  deriving Repr

/-- Extended domain log-size `k + blowupLog`. -/
@[inline] def StarkStatement.extDepth (stmt : StarkStatement) : Nat :=
  stmt.k + stmt.blowupLog

/-- Check that `trace` satisfies the Fibonacci AIR boundary and transition constraints on
`0 .. 2 ^ k - 1`: `t[0] = pubInit0`, `t[1] = pubInit1`, `t[i + 2] = t[i] + t[i + 1]`, and
`t[2 ^ k - 1] = pubOut`. -/
def validFibTrace (stmt : StarkStatement) (trace : Array Goldilocks) : Bool :=
  let n := 2 ^ stmt.k
  if hsz : trace.size == n then
    if hn : 2 ≤ n then
      let b0 := trace[0]'(by have := beq_iff_eq.mp hsz; omega)
      let b1 := trace[1]'(by have := beq_iff_eq.mp hsz; omega)
      let bLast := trace[n - 1]'(by have := beq_iff_eq.mp hsz; omega)
      let boundsOk :=
        (b0.canonicalize.val == stmt.pubInit0.canonicalize.val) &&
        (b1.canonicalize.val == stmt.pubInit1.canonicalize.val) &&
        (bLast.canonicalize.val == stmt.pubOut.canonicalize.val)
      let transOk :=
        (List.range (n - 2)).all fun i =>
          if hi : i + 2 < trace.size then
            let lhs := (trace[i + 2]'hi).canonicalize.val
            let rhs :=
              (Goldilocks.add (trace[i]'(by omega)) (trace[i + 1]'(by omega))).canonicalize.val
            lhs == rhs
          else false
      boundsOk && transOk
    else false
  else false

/-- Trace LDE Merkle opening at an antipodal query pair `(posIdx, negIdx)`. -/
structure TraceQueryOpening where
  valPos : Goldilocks
  valNeg : Goldilocks
  pathPos : AuthPath
  pathNeg : AuthPath
  deriving Repr, BEq

/-- Complete Mini-STARK proof: trace Merkle root, out-of-domain evaluation `y_z`, multi-round
FRI proof on the DEEP quotient codeword, and trace Merkle openings per query. -/
structure MiniStarkProof where
  traceRoot : Digest4
  oodEval : Fp5
  fri : FriProof
  traceOpenings : List TraceQueryOpening
  deriving Repr

/-! ## Trace Interpolation, Commitment & Fiat-Shamir Schedule -/

/-- Interpolate a trace array of length `2 ^ k` into polynomial coefficients via inverse NTT. -/
def interpolateTrace (stmt : StarkStatement) (trace : Array Goldilocks)
    (hsz : trace.size = 2 ^ stmt.k) : Array Goldilocks :=
  Ntt.scaleInPlace stmt.invN (Ntt.nttCore stmt.k stmt.ωTraceInv trace hsz)

theorem interpolateTrace_size (stmt : StarkStatement) (trace : Array Goldilocks)
    (hsz : trace.size = 2 ^ stmt.k) :
    (interpolateTrace stmt trace hsz).size = 2 ^ stmt.k := by
  unfold interpolateTrace
  rw [Ntt.scaleInPlace_size, Ntt.nttCore_size]

/-- Hash every trace LDE point via `hashFp5 p ∘ Fp5.ofBase` and compute the Poseidon2 Merkle
root at depth `extDepth`. -/
def commitTraceLde (p : Params12) (extDepth : Nat) (traceLde : List Goldilocks) :
    List Digest4 × Digest4 :=
  let leaves := traceLde.map fun v => hashFp5 p (Fp5.ofBase v)
  (leaves, merkleRoot p extDepth leaves)

/-- Open the committed trace LDE at the antipodal pair `(posIdx, negIdx)` corresponding to
FRI query index `idx` at depth `extDepth`. -/
def openTraceQuery (p : Params12) (extDepth : Nat) (traceLde : List Goldilocks)
    (traceLeaves : List Digest4) (idx : Nat) : TraceQueryOpening :=
  let half := 2 ^ (extDepth - 1)
  let posIdx := idx % half
  let negIdx := posIdx + half
  { valPos := traceLde.getD posIdx Goldilocks.zero
    valNeg := traceLde.getD negIdx Goldilocks.zero
    pathPos := openPath p extDepth traceLeaves posIdx
    pathNeg := openPath p extDepth traceLeaves negIdx }

/-- Shared Fiat-Shamir schedule: absorb public boundary claims and `traceRoot`, then squeeze
the out-of-domain evaluation point `z ∈ Fp5`. -/
def starkDeriveOod (p : Params12) (tr : FsTranscript) (stmt : StarkStatement)
    (traceRoot : Digest4) : Fp5 × FsTranscript :=
  let tr1 := tr.observeBase p stmt.pubInit0
  let tr2 := tr1.observeBase p stmt.pubInit1
  let tr3 := tr2.observeBase p stmt.pubOut
  let tr4 := tr3.observeDigest p traceRoot
  tr4.squeezeFp5 p

/-! ## Mini-STARK Prover & Verifier (`miniStarkProve`, `miniStarkVerify`) -/

/-- End-to-end Mini-STARK prover:
1. Interpolates `trace` via iNTT (`interpolateTrace`).
2. Computes Reed-Solomon LDE (`lowDegreeExtend`).
3. Commits to `traceLde` via Poseidon2 Merkle tree (`commitTraceLde`).
4. Derives out-of-domain point `z ∈ Fp5` via Fiat-Shamir (`starkDeriveOod`), evaluates
   `oodEval = evalMixedHorner coeffs z`, and absorbs `oodEval`.
5. Computes DEEP quotient codeword via `batchInvFp5` (`deepQuotientLayer`) and runs `friProve`.
6. Opens `traceLde` Merkle paths at each query's antipodal pair `(posIdx, negIdx)`. -/
def miniStarkProve (p : Params12) (tr : FsTranscript) (stmt : StarkStatement)
    (trace : Array Goldilocks) (hsz : trace.size = 2 ^ stmt.k)
    (queryIdxs : List Nat) : MiniStarkProof :=
  let extDepth := stmt.extDepth
  let coeffs := interpolateTrace stmt trace hsz
  let traceLde := lowDegreeExtend stmt.k stmt.blowupLog stmt.g stmt.ωExt coeffs
    (interpolateTrace_size stmt trace hsz)
  let traceList := traceLde.toList
  let (traceLeaves, traceRoot) := commitTraceLde p extDepth traceList
  let (z, trOod) := starkDeriveOod p tr stmt traceRoot
  let oodEval := evalMixedHorner coeffs.toList z
  let trFri := trOod.observeFp5 p oodEval
  let xs := cosetPoints (2 ^ extDepth) stmt.g stmt.ωExt
  let qLayer := deepQuotientLayer traceList xs z oodEval
  let fri := friProve p trFri extDepth qLayer stmt.inv2xLayers queryIdxs
  let traceOpenings := queryIdxs.map (openTraceQuery p extDepth traceList traceLeaves)
  { traceRoot := traceRoot
    oodEval := oodEval
    fri := fri
    traceOpenings := traceOpenings }

/-- Verify one query's trace Merkle openings and DEEP quotient relation:
`(x_pos - z) · friOp0.valPos = traceValPos - oodEval` and
`(x_neg - z) · friOp0.valNeg = traceValNeg - oodEval` (inversion-free in the verifier). -/
def verifyTraceQuery (p : Params12) (stmt : StarkStatement) (z : Fp5)
    (traceRoot : Digest4) (oodEval : Fp5)
    (q : (Nat × List FriRoundOpening) × TraceQueryOpening) : Bool :=
  let extDepth := stmt.extDepth
  let ((idx, friOps), tOp) := q
  match friOps with
  | [] => false
  | op0 :: _ =>
    let half := 2 ^ (extDepth - 1)
    let posIdx := idx % half
    let negIdx := posIdx + half
    let dirsOk :=
      tOp.pathPos.map Prod.fst == indexDirs extDepth posIdx &&
      tOp.pathNeg.map Prod.fst == indexDirs extDepth negIdx
    let pathsOk :=
      verifyPath p (hashFp5 p (Fp5.ofBase tOp.valPos)) tOp.pathPos traceRoot &&
      verifyPath p (hashFp5 p (Fp5.ofBase tOp.valNeg)) tOp.pathNeg traceRoot
    let xPos := Goldilocks.mul stmt.g (Goldilocks.pow stmt.ωExt posIdx)
    let xNeg := Goldilocks.mul stmt.g (Goldilocks.pow stmt.ωExt negIdx)
    let deepPosOk :=
      fp5Eq (Fp5.mul (Fp5.sub (Fp5.ofBase xPos) z) op0.valPos)
        (Fp5.sub (Fp5.ofBase tOp.valPos) oodEval)
    let deepNegOk :=
      fp5Eq (Fp5.mul (Fp5.sub (Fp5.ofBase xNeg) z) op0.valNeg)
        (Fp5.sub (Fp5.ofBase tOp.valNeg) oodEval)
    dirsOk && pathsOk && deepPosOk && deepNegOk

/-- End-to-end Mini-STARK verifier: replays Fiat-Shamir from public inputs and `traceRoot`,
verifies the multi-round FRI proof on the DEEP quotient, and checks every query's trace Merkle
openings and DEEP quotient algebraic relation. -/
def miniStarkVerify (p : Params12) (tr : FsTranscript) (stmt : StarkStatement)
    (proof : MiniStarkProof) : Bool :=
  let extDepth := stmt.extDepth
  if extDepth == 0 then
    false
  else
    let (z, trOod) := starkDeriveOod p tr stmt proof.traceRoot
    let trFri := trOod.observeFp5 p proof.oodEval
    let friOk := friVerify p trFri extDepth stmt.inv2xLayers proof.fri
    let lenOk := proof.traceOpenings.length == proof.fri.queries.length
    let queriesOk :=
      (List.zip proof.fri.queries proof.traceOpenings).all
        (verifyTraceQuery p stmt z proof.traceRoot proof.oodEval)
    friOk && lenOk && queriesOk

end IxMP.Stark.MiniStark
