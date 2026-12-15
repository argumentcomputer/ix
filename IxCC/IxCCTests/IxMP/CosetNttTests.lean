import IxMP.Field.CosetNttProof

/-!
# Certified Coset-NTT, LDE & FRI-on-Coset Tests (`IxCCTests.IxMP.CosetNttTests`)

Compile-time `#guard` tests and axiom fences for `IxMP.Field.CosetNtt` and
`IxMP.Field.CosetNttProof`:

- `cosetNtt` vs `evalHorner` on coset `g = 7` (Goldilocks generator) for sizes `4, 8, 16`.
- `cosetIntt (cosetNtt a) = a.map canonicalize` round-trips for sizes `4, 8, 16` (including
  non-canonical inputs).
- 4× Reed-Solomon LDE (`blowupLog = 2`, degree `< 4` → 16-point codeword agreeing with
  `evalHorner` at all 16 coset points).
- End-to-end `friFoldPair` on real `cosetNtt` antipodal pairs matching
  `evalHornerFp5 (polyFold coeffs alpha) (x_j²)` across all antipodal pairs.
- `#guard_msgs in #print axioms` fences on `cosetNtt_eq_evalHorner`, `cosetIntt_cosetNtt`,
  `lde_eq_evalHorner`, and `friFold_on_coset`.
-/

set_option autoImplicit false

open IxMP.Field
open IxMP.Field.CosetNtt
open IxMP.Poly.StarkPoly

namespace IxCCTests.IxMP.CosetNttTests

private def glGen : Goldilocks := ⟨7⟩
private def glGenInv : Goldilocks := Goldilocks.inv glGen
private def pMinus1 : Goldilocks := ⟨Goldilocks.MOD_U64 - 1⟩
private def u64Max : UInt64 := 0 - 1

private def sampleCoeff (seed i : Nat) : Goldilocks :=
  match (seed + i) % 7 with
  | 0 => Goldilocks.zero
  | 1 => Goldilocks.one
  | 2 => pMinus1
  | 3 => ⟨Goldilocks.MOD_U64⟩
  | 4 => ⟨u64Max⟩
  | 5 => ⟨UInt64.ofNat (0x123456789ABCDEF * (i + 1) + seed)⟩
  | _ => ⟨UInt64.ofNat (i * i + 29 * seed + 5)⟩

private def mkPoly (k seed : Nat) : Array Goldilocks :=
  Array.ofFn (n := 2 ^ k) fun i => sampleCoeff seed i.val

private theorem mkPoly_size (k seed : Nat) : (mkPoly k seed).size = 2 ^ k := by
  unfold mkPoly
  exact Array.size_ofFn

/-! ## `cosetNtt` vs `evalHorner` on Coset `g = 7` (Sizes `4, 8, 16`) -/

private def checkCosetNttVsHorner (k seed : Nat) : Bool :=
  let a := mkPoly k seed
  let ω := Ntt.rootOfUnity k
  let evals := cosetNtt k glGen ω a (mkPoly_size k seed)
  let expected := Array.ofFn (n := 2 ^ k) fun j =>
    evalHorner a.toList (Goldilocks.mul glGen (powGL ω j.val))
  evals == expected

#guard checkCosetNttVsHorner 2 0
#guard checkCosetNttVsHorner 2 3
#guard checkCosetNttVsHorner 3 1
#guard checkCosetNttVsHorner 3 7
#guard checkCosetNttVsHorner 4 2
#guard checkCosetNttVsHorner 4 11

/-! ## `cosetIntt (cosetNtt a)` Round-Trip (Sizes `4, 8, 16`) -/

private def checkCosetRoundTrip (k seed : Nat) : Bool :=
  let a := mkPoly k seed
  let ω := Ntt.rootOfUnity k
  let ωInv := Goldilocks.inv ω
  let invN := Goldilocks.inv (Goldilocks.ofNat (2 ^ k))
  let evals := cosetNtt k glGen ω a (mkPoly_size k seed)
  let recov := cosetIntt k glGenInv ωInv invN evals (cosetNtt_size k glGen ω a (mkPoly_size k seed))
  recov == a.map Goldilocks.canonicalize

#guard checkCosetRoundTrip 2 0
#guard checkCosetRoundTrip 2 5
#guard checkCosetRoundTrip 3 1
#guard checkCosetRoundTrip 3 9
#guard checkCosetRoundTrip 4 4
#guard checkCosetRoundTrip 4 13

/-! ## 4× Reed-Solomon Low-Degree Extension (`blowupLog = 2`: Degree `< 4` → 16 Points) -/

private def checkLde4x (seed : Nat) : Bool :=
  let coeffs := mkPoly 2 seed
  let ωExt := Ntt.rootOfUnity 4
  let codeword := lowDegreeExtend 2 2 glGen ωExt coeffs (mkPoly_size 2 seed)
  let expected := Array.ofFn (n := 16) fun j =>
    evalHorner coeffs.toList (Goldilocks.mul glGen (powGL ωExt j.val))
  codeword.size == 16 && codeword == expected

#guard checkLde4x 0
#guard checkLde4x 4
#guard checkLde4x 17

#guard
  let coeffs : Array Goldilocks := #[⟨3⟩, ⟨11⟩, ⟨42⟩, pMinus1]
  let ωExt := Ntt.rootOfUnity 4
  let codeword := lowDegreeExtend 2 2 glGen ωExt coeffs rfl
  let expected := Array.ofFn (n := 16) fun j =>
    evalHorner coeffs.toList (Goldilocks.mul glGen (powGL ωExt j.val))
  codeword == expected

/-! ## End-to-End `friFoldPair` on Real `cosetNtt` Antipodal Pairs -/

private def checkFriFoldOnCoset (k seed : Nat) (alpha : Fp5) : Bool :=
  let coeffs := mkPoly k seed
  let ω := Ntt.rootOfUnity k
  let evals := cosetNtt k glGen ω coeffs (mkPoly_size k seed)
  let half := 2 ^ (k - 1)
  let foldedPoly := polyFold coeffs.toList alpha
  let xs : List Goldilocks := (List.range half).map fun j =>
    Goldilocks.mul glGen (powGL ω j)
  let inv2xs : List Goldilocks := batchInv (xs.map fun x => Goldilocks.mul ⟨2⟩ x)
  let checks := (List.range half).map fun j =>
    let xj := Goldilocks.mul glGen (powGL ω j)
    let fx := Fp5.ofBase (evals[j]?.getD Goldilocks.zero)
    let fnegx := Fp5.ofBase (evals[j + half]?.getD Goldilocks.zero)
    let inv2x := Fp5.ofBase (inv2xs[j]?.getD Goldilocks.zero)
    let got := friFoldPair fx fnegx inv2x alpha
    let want := evalHornerFp5 foldedPoly (Fp5.ofBase (Goldilocks.mul xj xj))
    got == want
  checks.all id

private def testAlpha : Fp5 := ⟨⟨11⟩, ⟨22⟩, ⟨33⟩, ⟨44⟩, ⟨55⟩⟩
private def testAlpha2 : Fp5 := ⟨pMinus1, ⟨7⟩, ⟨0x123456789⟩, ⟨99⟩, Goldilocks.one⟩

#guard checkFriFoldOnCoset 2 1 testAlpha
#guard checkFriFoldOnCoset 3 5 testAlpha
#guard checkFriFoldOnCoset 4 9 testAlpha
#guard checkFriFoldOnCoset 4 3 testAlpha2

/-! ## Axiom Fences -/

/--
info: 'IxMP.Field.CosetNtt.cosetNtt_eq_evalHorner' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.CosetNtt.cosetNtt_eq_evalHorner

/--
info: 'IxMP.Field.CosetNtt.cosetIntt_cosetNtt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.CosetNtt.cosetIntt_cosetNtt

/--
info: 'IxMP.Field.CosetNtt.lde_eq_evalHorner' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.CosetNtt.lde_eq_evalHorner

/--
info: 'IxMP.Field.CosetNtt.friFold_on_coset' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.CosetNtt.friFold_on_coset

end IxCCTests.IxMP.CosetNttTests
