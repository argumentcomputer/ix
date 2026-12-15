import IxMP.Hash.MerkleProof

/-!
# Certified Poseidon2 Merkle Tree & Fiat-Shamir Transcript Tests (`IxCCTests.IxMP.MerkleTests`)

Compile-time `#guard` tests for `IxMP.Hash.Merkle`:
- Depth-0, 1, 2, 3, 4 Poseidon2 Merkle trees (`openPath` + `verifyPath = true` for every leaf).
- Negative tampering checks (tampered leaf, tampered sibling, flipped direction bit, wrong root).
- Fiat-Shamir duplex sponge transcript (`observeDigest`, `observeBase`, `observeFp5`,
  `squeezeBase`, `squeezeFp5`) determinism, domain sensitivity, canonicality on non-canonical
  inputs, and exact `Nat`-mod-`p` spec agreement.
- `#guard_msgs in #print axioms` fences for `openPath_computeRoot`, `computeRoot_binding`,
  `merkle_leaf_binding`, `FsTranscript.squeezeFp5_canonical`, and `FsTranscript.observeFp5_toSpec`.
-/

set_option autoImplicit false

open IxMP.Field
open IxMP.Hash.Poseidon2
open IxMP.Hash.Merkle

namespace IxCCTests.IxMP.MerkleTests

private def glP : Nat := Goldilocks.modulus
private def p : Params12 := defaultParams12

private def isCanonicalDigest (d : Digest4) : Bool :=
  d.d0.val.toNat < glP && d.d1.val.toNat < glP &&
  d.d2.val.toNat < glP && d.d3.val.toNat < glP

private def isCanonicalFp5 (x : Fp5) : Bool :=
  x.c0.val.toNat < glP && x.c1.val.toNat < glP &&
  x.c2.val.toNat < glP && x.c3.val.toNat < glP && x.c4.val.toNat < glP

private def mkLeaf (i : Nat) : Digest4 :=
  ⟨Goldilocks.ofNat (101 * i + 1),
   Goldilocks.ofNat (257 * i + 7),
   Goldilocks.ofNat (65537 * i + 19),
   Goldilocks.ofNat (i * i + 42)⟩

private def mkLeaves (depth : Nat) : List Digest4 :=
  (List.range (2 ^ depth)).map mkLeaf

private def tamperDigest (d : Digest4) : Digest4 :=
  { d with d0 := Goldilocks.add d.d0 Goldilocks.one }

/-! ## Depth 0..4 Merkle Tree Opening & Verification -/

private def checkAllLeaves (depth : Nat) : Bool :=
  let leaves := mkLeaves depth
  let root := merkleRoot p depth leaves
  isCanonicalDigest root &&
  (List.range (2 ^ depth)).all fun idx =>
    let leaf := leaves.getD idx zeroDigest
    let path := openPath p depth leaves idx
    path.length == depth &&
    verifyPath p leaf path root &&
    !verifyPath p (tamperDigest leaf) path root &&
    !verifyPath p leaf path (tamperDigest root)

#guard checkAllLeaves 0
#guard checkAllLeaves 1
#guard checkAllLeaves 2
#guard checkAllLeaves 3
#guard checkAllLeaves 4

/-! ## Tampered Sibling & Flipped Direction-Bit Rejections -/

private def replaceAt {α : Type} (xs : List α) (k : Nat) (v : α) : List α :=
  match xs, k with
  | [], _ => []
  | _ :: rest, 0 => v :: rest
  | x :: rest, k + 1 => x :: replaceAt rest k v

private def checkPathTamper (depth idx : Nat) : Bool :=
  let leaves := mkLeaves depth
  let root := merkleRoot p depth leaves
  let leaf := leaves.getD idx zeroDigest
  let path := openPath p depth leaves idx
  (List.range depth).all fun lvl =>
    let step := path.getD lvl (false, zeroDigest)
    let badSib := replaceAt path lvl (step.1, tamperDigest step.2)
    let badDir := replaceAt path lvl (!step.1, step.2)
    !verifyPath p leaf badSib root &&
    !verifyPath p leaf badDir root

#guard checkPathTamper 1 0
#guard checkPathTamper 2 1
#guard checkPathTamper 3 5
#guard checkPathTamper 4 11

/-! ## Fiat-Shamir Duplex Sponge Transcript Tests -/

private def dA : Digest4 := mkLeaf 3
private def dB : Digest4 := mkLeaf 4
private def nonCanFp5 : Fp5 :=
  ⟨⟨Goldilocks.MOD_U64⟩, ⟨0 - 1⟩, ⟨Goldilocks.MOD_U64 - 1⟩, Goldilocks.one, Goldilocks.zero⟩

#guard
  let tr0 := FsTranscript.init
  let tr1 := tr0.observeDigest p dA
  let tr2 := tr1.observeBase p ⟨42⟩
  let tr3 := tr2.observeFp5 p nonCanFp5
  let (c1, tr4) := tr3.squeezeFp5 p
  let (c2, tr5) := tr4.squeezeFp5 p
  let (b1, tr6) := tr5.squeezeBase p
  -- Determinism
  let tr3' := ((FsTranscript.init.observeDigest p dA).observeBase p ⟨42⟩).observeFp5 p nonCanFp5
  let (c1', _) := tr3'.squeezeFp5 p
  -- Domain sensitivity
  let trAlt := ((FsTranscript.init.observeDigest p dB).observeBase p ⟨42⟩).observeFp5 p nonCanFp5
  let (cAlt, _) := trAlt.squeezeFp5 p
  isCanonicalFp5 c1 &&
  isCanonicalFp5 c2 &&
  b1.val.toNat < glP &&
  tr6.state.s0.val.toNat < glP &&
  c1 == c1' &&
  c1 != c2 &&
  c1 != cAlt

#guard
  let tr1 := FsTranscript.init.observeDigest p dA
  let tr2 := tr1.observeBase p ⟨Goldilocks.MOD_U64 + 7⟩
  let tr3 := tr2.observeFp5 p nonCanFp5
  let (c1, tr4) := tr3.squeezeFp5 p
  let sp1 := observeDigestSpec p.toSpec FsTranscriptSpec.init dA.toSpec
  let sp2 := observeBaseSpec p.toSpec sp1 (⟨Goldilocks.MOD_U64 + 7⟩ : Goldilocks).toNat
  let sp3 := observeFp5Spec p.toSpec sp2 nonCanFp5.toTuple
  let (sc1, sp4) := squeezeFp5Spec p.toSpec sp3
  tr1.toSpec == sp1 &&
  tr2.toSpec == sp2 &&
  tr3.toSpec == sp3 &&
  c1.toTuple == sc1 &&
  tr4.toSpec == sp4

/-! ## Axiom Fences -/

/-- info: 'IxMP.Hash.Merkle.openPath_computeRoot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Hash.Merkle.openPath_computeRoot

/-- info: 'IxMP.Hash.Merkle.computeRoot_binding' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Hash.Merkle.computeRoot_binding

/-- info: 'IxMP.Hash.Merkle.merkle_leaf_binding' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxMP.Hash.Merkle.merkle_leaf_binding

/--
info: 'IxMP.Hash.Merkle.FsTranscript.squeezeFp5_canonical' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Hash.Merkle.FsTranscript.squeezeFp5_canonical

/--
info: 'IxMP.Hash.Merkle.FsTranscript.observeFp5_toSpec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Hash.Merkle.FsTranscript.observeFp5_toSpec

end IxCCTests.IxMP.MerkleTests
