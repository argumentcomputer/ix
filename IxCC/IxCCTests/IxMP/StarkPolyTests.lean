import IxMP.Poly.StarkPolyProof

/-!
# Certified STARK Polynomial, Batch Inversion & FRI Folding Tests (`IxCCTests.IxMP.StarkPolyTests`)

Compile-time `#guard` tests covering `evalHorner`, `polyAdd`, `polyScale`, `polyMul`,
`evalMixedHorner`, `batchInv` (with zeros & non-canonical inputs), `batchInvFp5`, and radix-2
FRI degree-halving folds over `Fp5`, plus `#guard_msgs in #print axioms` fences.
-/

set_option autoImplicit false

open IxMP.Field
open IxMP.Poly.StarkPoly

namespace IxCCTests.IxMP.StarkPolyTests

private def glP : Nat := Goldilocks.modulus
private def u64Max : UInt64 := 0 - 1
private def isCanGL (x : Goldilocks) : Bool := x.val.toNat < glP
private def isCanFp5 (a : Fp5) : Bool :=
  isCanGL a.c0 && isCanGL a.c1 && isCanGL a.c2 && isCanGL a.c3 && isCanGL a.c4

/-! ## Polynomial Evaluation & Ring Operations -/

private def polyA : List Goldilocks := [⟨3⟩, ⟨7⟩, ⟨0xFFFFFFFF⟩, ⟨Goldilocks.MOD_U64 - 1⟩, ⟨42⟩]
private def polyB : List Goldilocks := [⟨11⟩, ⟨0⟩, ⟨0x123456789ABCDEF0⟩, ⟨Goldilocks.MOD_U64 + 5⟩]
private def evalPts : List Goldilocks :=
  [Goldilocks.zero, Goldilocks.one, ⟨2⟩, ⟨7⟩, ⟨0xFFFFFFFF⟩, ⟨Goldilocks.MOD_U64 - 1⟩, ⟨u64Max⟩]

#guard evalPts.all fun x =>
  let v := evalHorner polyA x
  isCanGL v && v.toNat == evalPolyDirect (polyA.map Goldilocks.toNat) x.toNat

#guard evalPts.all fun x =>
  evalHorner (polyAdd polyA polyB) x == Goldilocks.add (evalHorner polyA x) (evalHorner polyB x) &&
  evalHorner (polyScale ⟨13⟩ polyA) x == Goldilocks.mul ⟨13⟩ (evalHorner polyA x) &&
  evalHorner (polyMul polyA polyB) x == Goldilocks.mul (evalHorner polyA x) (evalHorner polyB x)

#guard evalPts.all fun x =>
  evalMixedHorner polyA (Fp5.ofBase x) == Fp5.ofBase (evalHorner polyA x)

private def alphaFp5 : Fp5 :=
  ⟨⟨0x12345678⟩, ⟨0x9ABCDEF0⟩, ⟨42⟩, ⟨0xCAFEBABE⟩, ⟨7⟩⟩

#guard
  let v := evalMixedHorner polyA alphaFp5
  isCanFp5 v && v == evalHornerFp5 (polyA.map Fp5.ofBase) alphaFp5

/-! ## `O(n)` Montgomery Batch Inversion (`Goldilocks` & `Fp5`) -/

private def glBatch : List Goldilocks :=
  [ ⟨7⟩
  , Goldilocks.zero
  , ⟨42⟩
  , ⟨Goldilocks.MOD_U64⟩      -- non-canonical zero
  , ⟨Goldilocks.MOD_U64 - 1⟩
  , ⟨0x123456789ABCDEF0⟩
  , ⟨u64Max⟩
  , Goldilocks.one
  , ⟨Goldilocks.MOD_U64 + 1⟩  -- non-canonical 1
  ]

#guard (batchInv []).length == 0
#guard batchInv [Goldilocks.zero, ⟨Goldilocks.MOD_U64⟩] == [Goldilocks.zero, Goldilocks.zero]

#guard
  let invs := batchInv glBatch
  invs.length == glBatch.length &&
  invs.all isCanGL &&
  (glBatch.zip invs).all fun (x, y) =>
    if x.toNat == 0 then y == Goldilocks.zero
    else Goldilocks.mul x y == Goldilocks.one

private def fp5Batch : List Fp5 :=
  [ alphaFp5
  , Fp5.zero
  , Fp5.one
  , Fp5.ofBase ⟨42⟩
  , ⟨⟨Goldilocks.MOD_U64⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩⟩
  , ⟨⟨3⟩, ⟨5⟩, ⟨7⟩, ⟨11⟩, ⟨13⟩⟩
  , ⟨⟨0xFFFFFFFF⟩, ⟨Goldilocks.MOD_U64 - 1⟩, ⟨u64Max⟩, ⟨1⟩, ⟨2⟩⟩
  ]

#guard (batchInvFp5 []).length == 0
#guard batchInvFp5 [Fp5.zero] == [Fp5.zero]

#guard
  let invs := batchInvFp5 fp5Batch
  invs.length == fp5Batch.length &&
  invs.all isCanFp5 &&
  (fp5Batch.zip invs).all fun (x, y) =>
    if isZeroFp5 x then y == Fp5.zero
    else Fp5.mul x y == Fp5.one

/-! ## Radix-2 FRI Folding on Concrete Polynomials over `Fp5` -/

#guard (Goldilocks.mul ⟨2⟩ inv2Goldilocks).toNat == 1

-- Concrete degree-5 polynomial `f(X) = f_even(X²) + X · f_odd(X²)` folded at cosets `(x, -x)`
-- using `batchInvFp5` to compute `(2x)⁻¹` in one batch.
private def fe0 : Fp5 := ⟨⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩⟩
private def fe1 : Fp5 := ⟨⟨7⟩, ⟨11⟩, ⟨13⟩, ⟨17⟩, ⟨19⟩⟩
private def fe2 : Fp5 := ⟨⟨23⟩, ⟨29⟩, ⟨31⟩, ⟨37⟩, ⟨41⟩⟩
private def fo0 : Fp5 := ⟨⟨2⟩, ⟨3⟩, ⟨5⟩, ⟨7⟩, ⟨11⟩⟩
private def fo1 : Fp5 := ⟨⟨13⟩, ⟨17⟩, ⟨19⟩, ⟨23⟩, ⟨29⟩⟩
private def fo2 : Fp5 := ⟨⟨31⟩, ⟨37⟩, ⟨41⟩, ⟨43⟩, ⟨47⟩⟩
private def fEven : List Fp5 := [fe0, fe1, fe2]
private def fOdd : List Fp5 := [fo0, fo1, fo2]
private def fFull : List Fp5 := [fe0, fo0, fe1, fo1, fe2, fo2]

private def cosetPts : List Fp5 :=
  [ Fp5.ofBase ⟨7⟩
  , Fp5.ofBase ⟨0x123456789ABCDEF0⟩
  , ⟨⟨10⟩, ⟨20⟩, ⟨30⟩, ⟨40⟩, ⟨50⟩⟩
  , alphaFp5
  ]

#guard
  let twoXs := cosetPts.map fun x => Fp5.mul (Fp5.ofBase ⟨2⟩) x
  let inv2Xs := batchInvFp5 twoXs
  let pairs := (cosetPts.zip inv2Xs).map fun (x, inv2x) =>
    (evalHornerFp5 fFull x, evalHornerFp5 fFull (Fp5.neg x), inv2x)
  let folded := friFoldLayer pairs alphaFp5
  let expected := cosetPts.map fun x =>
    let x2 := Fp5.sqr x
    Fp5.add (evalHornerFp5 fEven x2) (Fp5.mul alphaFp5 (evalHornerFp5 fOdd x2))
  folded.all isCanFp5 && folded == expected

/-! ## Axiom Fences -/

/-- info: 'IxMP.Poly.StarkPoly.evalHorner_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Poly.StarkPoly.evalHorner_mul

/-- info: 'IxMP.Poly.StarkPoly.batchInv_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Poly.StarkPoly.batchInv_spec

/-- info: 'IxMP.Poly.StarkPoly.batchInvFp5_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Poly.StarkPoly.batchInvFp5_spec

/-- info: 'IxMP.Poly.StarkPoly.friFoldPair_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Poly.StarkPoly.friFoldPair_correct

end IxCCTests.IxMP.StarkPolyTests
