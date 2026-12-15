import IxMP.Stark.MiniStarkProof

/-!
# End-to-End Tests & Axiom Fences for Goldilocks Mini-STARK (`IxCCTests.IxMP.MiniStarkTests`)

Executes a full Goldilocks Fibonacci STARK (`k = 2`, 4-step Fibonacci trace `[1, 1, 2, 3]`,
`blowupLog = 1`, 8-point Reed-Solomon LDE on coset `7 · H_8`, Poseidon2 Merkle commitment,
Fiat-Shamir OOD challenge `z ∈ Fp5`, `batchInvFp5` DEEP quotient, 3-round FRI proof, and
end-to-end verification), verifies exact DEEP synthetic-division degree reduction and 6 negative
tampering attacks, and fences all main theorems to strictly standard Lean axioms.
-/

set_option autoImplicit false

namespace IxCCTests.IxMP.MiniStarkTests

open IxMP.Field
open IxMP.Field.CosetNtt
open IxMP.Hash.Poseidon2
open IxMP.Hash.Merkle
open IxMP.Poly.StarkPoly
open IxMP.Stark.Fri
open IxMP.Stark.MiniStark

private def mkInv2xLayer (pts : List Goldilocks) : List Fp5 :=
  batchInvFp5 (pts.map fun x => Fp5.ofBase (Goldilocks.mul ⟨2⟩ x))

private def fibTrace : Array Goldilocks :=
  #[⟨1⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩]

private def fibStmt : StarkStatement :=
  let g : Goldilocks := ⟨7⟩
  let ωTrace := Ntt.rootOfUnity 2
  let ωExt := Ntt.rootOfUnity 3
  let ωTraceInv := Goldilocks.inv ωTrace
  let invN := Goldilocks.inv ⟨4⟩
  let g2 := Goldilocks.mul g g
  let g4 := Goldilocks.mul g2 g2
  let ω2 := Goldilocks.mul ωExt ωExt
  let pts0 := cosetPoints 4 g ωExt
  let pts1 := cosetPoints 2 g2 ω2
  let pts2 := [g4]
  { k := 2
    blowupLog := 1
    g := g
    ωTrace := ωTrace
    ωExt := ωExt
    ωTraceInv := ωTraceInv
    invN := invN
    inv2xLayers := [mkInv2xLayer pts0, mkInv2xLayer pts1, mkInv2xLayer pts2]
    pubInit0 := ⟨1⟩
    pubInit1 := ⟨1⟩
    pubOut := ⟨3⟩ }

private def fibProof : MiniStarkProof :=
  miniStarkProve defaultParams12 FsTranscript.init fibStmt fibTrace rfl [0, 1, 2, 3, 4, 5, 6, 7]

/-! ## Positive End-to-End Fibonacci STARK & Algebraic DEEP Checks -/

#guard validFibTrace fibStmt fibTrace == true

#guard
  let coeffs := interpolateTrace fibStmt fibTrace rfl
  let checks := [0, 1, 2, 3].map fun i =>
    let eval := evalHorner coeffs.toList (Goldilocks.pow fibStmt.ωTrace i)
    eval.canonicalize.val == (fibTrace.toList.getD i Goldilocks.zero).canonicalize.val
  checks.all id

#guard miniStarkVerify defaultParams12 FsTranscript.init fibStmt fibProof == true

/- Verify both the exact DEEP synthetic-division codeword identity on all 8 coset points
and that 3-round FRI folding of the degree-2 DEEP quotient lands on `q0 + α_0·q1 + α_1·q2`. -/
#guard
  let p := defaultParams12
  let coeffs := interpolateTrace fibStmt fibTrace rfl
  let traceLde := lowDegreeExtend fibStmt.k fibStmt.blowupLog fibStmt.g fibStmt.ωExt coeffs
    (interpolateTrace_size fibStmt fibTrace rfl)
  let (_, traceRoot) := commitTraceLde p fibStmt.extDepth traceLde.toList
  let (z, trOod) := starkDeriveOod p FsTranscript.init fibStmt traceRoot
  let yz := evalMixedHorner coeffs.toList z
  let xs := cosetPoints 8 fibStmt.g fibStmt.ωExt
  let qLayer := deepQuotientLayer traceLde.toList xs z yz
  let qPoly := syntheticDivFp5 (coeffs.toList.map Fp5.ofBase) z
  let codewordOk := (List.range 8).all fun j =>
    let xj := Fp5.ofBase (xs.getD j Goldilocks.zero)
    fp5Eq (evalHornerFp5 qPoly xj) (qLayer.getD j Fp5.zero)
  let trFri := trOod.observeFp5 p yz
  let (alphas, _) := friDeriveChallenges p trFri fibProof.fri.roots
  let a0 := alphas.getD 0 Fp5.zero
  let a1 := alphas.getD 1 Fp5.zero
  let q0 := qPoly.getD 0 Fp5.zero
  let q1 := qPoly.getD 1 Fp5.zero
  let q2 := qPoly.getD 2 Fp5.zero
  let expectedFinal := Fp5.add (Fp5.add q0 (Fp5.mul a0 q1)) (Fp5.mul a1 q2)
  codewordOk && fp5Eq fibProof.fri.finalVal expectedFinal

/-! ## Negative Tampering Soundness Tests -/

#guard
  let p := defaultParams12
  let tr := FsTranscript.init
  let badOodEval :=
    { fibProof with oodEval := Fp5.add fibProof.oodEval Fp5.one }
  let badTraceValPos :=
    match fibProof.traceOpenings with
    | op0 :: rest =>
      { fibProof with
        traceOpenings := { op0 with valPos := Goldilocks.add op0.valPos Goldilocks.one } :: rest }
    | [] => fibProof
  let badTraceValNeg :=
    match fibProof.traceOpenings with
    | op0 :: rest =>
      { fibProof with
        traceOpenings := { op0 with valNeg := Goldilocks.add op0.valNeg Goldilocks.one } :: rest }
    | [] => fibProof
  let badPubStmt := { fibStmt with pubOut := ⟨4⟩ }
  let badTraceRoot :=
    { fibProof with
      traceRoot := { fibProof.traceRoot with d0 := Goldilocks.add fibProof.traceRoot.d0 ⟨1⟩ } }
  let badTraceOpeningsCount :=
    { fibProof with traceOpenings := fibProof.traceOpenings.tail }
  !miniStarkVerify p tr fibStmt badOodEval &&
  !miniStarkVerify p tr fibStmt badTraceValPos &&
  !miniStarkVerify p tr fibStmt badTraceValNeg &&
  !miniStarkVerify p tr badPubStmt fibProof &&
  !miniStarkVerify p tr fibStmt badTraceRoot &&
  !miniStarkVerify p tr fibStmt badTraceOpeningsCount

/-! ## Axiom Fences -/

/--
info: 'IxMP.Stark.MiniStark.syntheticDivFp5_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Stark.MiniStark.syntheticDivFp5_spec

/--
info: 'IxMP.Stark.MiniStark.deepQuotientLayer_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Stark.MiniStark.deepQuotientLayer_spec

/--
info: 'IxMP.Stark.MiniStark.deepQuotientLayer_eq_evalSyntheticDiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Stark.MiniStark.deepQuotientLayer_eq_evalSyntheticDiv

/--
info: 'IxMP.Stark.MiniStark.miniStarkProve_verify_true' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxMP.Stark.MiniStark.miniStarkProve_verify_true

/--
info: 'IxMP.Stark.MiniStark.miniStarkVerify_trace_binding' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Stark.MiniStark.miniStarkVerify_trace_binding

end IxCCTests.IxMP.MiniStarkTests
