import IxMP.Stark.FriVerifierProof
import IxMP.Field.Ntt

/-!
# Certified Multi-Round Poseidon2 FRI Prover & Verifier Tests (`IxCCTests.IxMP.FriVerifierTests`)

Compile-time `#guard` end-to-end tests for `IxMP.Stark.Fri`:
- Depth-1, depth-2, and depth-3 (8-point) FRI prove + verify on real Goldilocks cosets
  `g · H_{2^d}` with real `(2x)⁻¹` tables from `batchInvFp5`, including algebraic check that
  folding a degree-2 `Fp5` polynomial over 3 rounds lands on `c0 + α_0 · c1 + α_1 · c2`.
- Negative soundness tests: tampered `valPos`, tampered `valNeg`, tampered `finalVal`, tampered
  `root`, tampered `pathPos`, and wrong root count all rejected (`friVerify = false`).
- `#guard_msgs in #print axioms` fences for `friDeriveChallenges_eq_commit`,
  `friProve_verify_true`, and `friVerifyQuery_round_binding`.
-/

set_option autoImplicit false

open IxMP.Field
open IxMP.Field.Ntt
open IxMP.Hash.Poseidon2
open IxMP.Hash.Merkle
open IxMP.Poly.StarkPoly
open IxMP.Stark.Fri

namespace IxCCTests.IxMP.FriVerifierTests

private def p : Params12 := defaultParams12

private def cosetPoints (g ω : Goldilocks) (n : Nat) : List Goldilocks :=
  (List.range n).map fun i => Goldilocks.mul g (Goldilocks.pow ω i)

private def mkInv2xLayer (g ω : Goldilocks) (half : Nat) : List Fp5 :=
  let xs := cosetPoints g ω half
  batchInvFp5 (xs.map fun x => Fp5.ofBase (Goldilocks.mul ⟨2⟩ x))

private def mkInv2xTower (g ω : Goldilocks) : Nat → List (List Fp5)
  | 0 => []
  | depth + 1 =>
    mkInv2xLayer g ω (2 ^ depth) :: mkInv2xTower (Goldilocks.sqr g) (Goldilocks.sqr ω) depth

private def polyCoeffs : List Fp5 :=
  [ ⟨⟨11⟩, ⟨22⟩, ⟨33⟩, ⟨44⟩, ⟨55⟩⟩
  , ⟨⟨7⟩, ⟨13⟩, ⟨19⟩, ⟨29⟩, ⟨37⟩⟩
  , ⟨⟨101⟩, ⟨202⟩, ⟨303⟩, ⟨404⟩, ⟨505⟩⟩
  ]

private def evalOnCoset (coeffs : List Fp5) (g ω : Goldilocks) (n : Nat) : List Fp5 :=
  (cosetPoints g ω n).map fun x => evalHornerFp5 coeffs (Fp5.ofBase x)

/-! ## End-to-End Depth-1, Depth-2, Depth-3 FRI Prover & Verifier Tests -/

private def checkFriRoundTrip (depth : Nat) (coeffs : List Fp5) : Bool :=
  let g : Goldilocks := ⟨7⟩
  let ω := rootOfUnity depth
  let layer := evalOnCoset coeffs g ω (2 ^ depth)
  let inv2xLayers := mkInv2xTower g ω depth
  let qIdxs := List.range (2 ^ depth)
  let proof := friProve p FsTranscript.init depth layer inv2xLayers qIdxs
  friVerify p FsTranscript.init depth inv2xLayers proof

#guard checkFriRoundTrip 1 (polyCoeffs.take 2)
#guard checkFriRoundTrip 2 polyCoeffs
#guard checkFriRoundTrip 3 polyCoeffs

-- Verify that 3-round FRI folding of degree-2 `c0 + c1*x + c2*x^2` on `7 * H_8` lands on the
-- exact algebraic constant `c0 + α_0 * c1 + α_1 * c2`.
#guard
  let g : Goldilocks := ⟨7⟩
  let ω := rootOfUnity 3
  let layer := evalOnCoset polyCoeffs g ω 8
  let inv2xLayers := mkInv2xTower g ω 3
  let proof := friProve p FsTranscript.init 3 layer inv2xLayers [0, 3, 5, 7]
  let (alphas, _) := friDeriveChallenges p FsTranscript.init proof.roots
  let a0 := alphas.getD 0 Fp5.zero
  let a1 := alphas.getD 1 Fp5.zero
  let c0 := polyCoeffs.getD 0 Fp5.zero
  let c1 := polyCoeffs.getD 1 Fp5.zero
  let c2 := polyCoeffs.getD 2 Fp5.zero
  let expected := Fp5.add (Fp5.add c0 (Fp5.mul a0 c1)) (Fp5.mul a1 c2)
  friVerify p FsTranscript.init 3 inv2xLayers proof &&
  fp5Eq proof.finalVal expected

/-! ## Negative Tampering Rejection Tests -/

private def tamperFp5 (v : Fp5) : Fp5 :=
  Fp5.add v Fp5.one

private def tamperDigest (d : Digest4) : Digest4 :=
  { d with d0 := Goldilocks.add d.d0 Goldilocks.one }

private def tamperFirstOpening (f : FriRoundOpening → FriRoundOpening) (proof : FriProof) :
    FriProof :=
  match proof.queries with
  | (idx, op :: restOps) :: restQ => { proof with queries := (idx, f op :: restOps) :: restQ }
  | _ => proof

private def tamperPath (path : AuthPath) : AuthPath :=
  match path with
  | (b, d) :: rest => (b, tamperDigest d) :: rest
  | [] => []

#guard
  let g : Goldilocks := ⟨7⟩
  let ω := rootOfUnity 3
  let layer := evalOnCoset polyCoeffs g ω 8
  let inv2xLayers := mkInv2xTower g ω 3
  let proof := friProve p FsTranscript.init 3 layer inv2xLayers [2, 5]
  let badValPos := tamperFirstOpening (fun op => { op with valPos := tamperFp5 op.valPos }) proof
  let badValNeg := tamperFirstOpening (fun op => { op with valNeg := tamperFp5 op.valNeg }) proof
  let badPathPos :=
    tamperFirstOpening (fun op => { op with pathPos := tamperPath op.pathPos }) proof
  let badFinal := { proof with finalVal := tamperFp5 proof.finalVal }
  let badRoot :=
    match proof.roots with
    | r :: rs => { proof with roots := tamperDigest r :: rs }
    | [] => proof
  let badRootCount := { proof with roots := proof.roots.tail }
  friVerify p FsTranscript.init 3 inv2xLayers proof &&
  !friVerify p FsTranscript.init 3 inv2xLayers badValPos &&
  !friVerify p FsTranscript.init 3 inv2xLayers badValNeg &&
  !friVerify p FsTranscript.init 3 inv2xLayers badPathPos &&
  !friVerify p FsTranscript.init 3 inv2xLayers badFinal &&
  !friVerify p FsTranscript.init 3 inv2xLayers badRoot &&
  !friVerify p FsTranscript.init 3 inv2xLayers badRootCount

/-! ## Axiom Fences -/

/--
info: 'IxMP.Stark.Fri.friDeriveChallenges_eq_commit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Stark.Fri.friDeriveChallenges_eq_commit

/--
info: 'IxMP.Stark.Fri.friProve_verify_true' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Stark.Fri.friProve_verify_true

/--
info: 'IxMP.Stark.Fri.friVerifyQuery_round_binding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Stark.Fri.friVerifyQuery_round_binding

end IxCCTests.IxMP.FriVerifierTests
