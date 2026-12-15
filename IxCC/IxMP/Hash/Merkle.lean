import IxMP.Hash.Poseidon2
import IxMP.Field.Fp5

/-!
# Certified Poseidon2-Goldilocks Merkle Tree & Fiat-Shamir Transcript (`IxMP.Hash.Merkle`)

STARK commitment, opening, verification, and Fiat-Shamir duplex sponge transcript over
`IxMP.Hash.Poseidon2` (`Digest4`, `State12`, `Params12`), `IxMP.Field.Goldilocks`, and
`IxMP.Field.Fp5`:

- Binary Poseidon2 Merkle tree (`pairLayer`, `merkleRoot`, `AuthPath`, `stepHash`, `computeRoot`,
  `verifyPath`, `openPath`) using `compress2to1` and structural recursion on tree depth.
- Poseidon2 Fiat-Shamir duplex sponge transcript (`FsTranscript`) with domain-separated
  absorption (`observeDigest`, `observeBase`, `observeFp5`) and challenge squeezing
  (`squeezeBase`, `squeezeFp5`) plus mathematical `Nat`-mod-`p` specs.
- Soundness, completeness, cryptographic binding reduction, and transcript canonicality/spec
  proofs live in `IxMP.Hash.MerkleProof`.
-/

set_option autoImplicit false

namespace IxMP.Hash.Merkle

open IxMP.Field
open IxMP.Hash.Poseidon2

/-! ## Binary Poseidon2 Merkle Tree over `Digest4` -/

/-- All-zero 4-lane digest. -/
@[inline] def zeroDigest : Digest4 :=
  ⟨Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

/-- Hash adjacent pairs `(l, r)` in a Merkle layer via `compress2to1`. -/
def pairLayer (p : Params12) : List Digest4 → List Digest4
  | l :: r :: rest => compress2to1 p l r :: pairLayer p rest
  | _ => []

/-- Fold a power-of-2 Merkle layer upward for `depth` levels. -/
def merkleRootAux (p : Params12) : Nat → List Digest4 → Digest4
  | 0, d :: _ => d
  | 0, [] => zeroDigest
  | depth + 1, layer => merkleRootAux p depth (pairLayer p layer)

/-- Compute the Poseidon2 Merkle root of `2 ^ depth` leaves. -/
def merkleRoot (p : Params12) (depth : Nat) (leaves : List Digest4) : Digest4 :=
  merkleRootAux p depth leaves

/-- Authentication path from leaf to root: each entry `(isRight, sibling)` records whether
the running node is the right child (`true`) or left child (`false`) of its parent. -/
abbrev AuthPath := List (Bool × Digest4)

/-- Single upward Merkle step combining `cur` with its sibling according to `step.1`. -/
@[inline] def stepHash (p : Params12) (cur : Digest4) (step : Bool × Digest4) : Digest4 :=
  if step.1 then compress2to1 p step.2 cur else compress2to1 p cur step.2

/-- Recompute the Merkle root from a leaf and its authentication path. -/
def computeRoot (p : Params12) (leaf : Digest4) : AuthPath → Digest4
  | [] => leaf
  | step :: rest => computeRoot p (stepHash p leaf step) rest

/-- Lane-wise `BEq` comparison of two `Digest4` commitments. -/
@[inline] def digest4Eq (a b : Digest4) : Bool :=
  a.d0.val == b.d0.val && a.d1.val == b.d1.val && a.d2.val == b.d2.val && a.d3.val == b.d3.val

/-- Verify a Merkle authentication path against an expected root. -/
def verifyPath (p : Params12) (leaf : Digest4) (path : AuthPath) (root : Digest4) : Bool :=
  digest4Eq (computeRoot p leaf path) root

/-- Construct the `depth`-step authentication path for leaf index `idx < 2 ^ depth`. -/
def openPath (p : Params12) : Nat → List Digest4 → Nat → AuthPath
  | 0, _, _ => []
  | depth + 1, layer, idx =>
    let isRight := idx % 2 == 1
    let sibIdx := if isRight then idx - 1 else idx + 1
    let sib := layer.getD sibIdx zeroDigest
    (isRight, sib) :: openPath p depth (pairLayer p layer) (idx / 2)

/-! ## Poseidon2 Fiat-Shamir Duplex Sponge Transcript (`FsTranscript`) -/

/-- Fiat-Shamir duplex sponge transcript state backed by a Poseidon2 width-12 `State12`. -/
structure FsTranscript where
  state : State12
  deriving DecidableEq, Repr, BEq

namespace FsTranscript

/-- Initial all-zero Fiat-Shamir transcript. -/
@[inline] def init : FsTranscript :=
  ⟨State12.zero⟩

/-- Absorb a 4-lane `Digest4` into rate lanes `s0..s3` and permute. -/
def observeDigest (p : Params12) (tr : FsTranscript) (d : Digest4) : FsTranscript :=
  let s := tr.state
  let st : State12 :=
    { s with
      s0 := Goldilocks.add s.s0 d.d0
      s1 := Goldilocks.add s.s1 d.d1
      s2 := Goldilocks.add s.s2 d.d2
      s3 := Goldilocks.add s.s3 d.d3 }
  ⟨permute p st⟩

/-- Absorb a single base-field `Goldilocks` element into lane `s0` and permute. -/
def observeBase (p : Params12) (tr : FsTranscript) (x : Goldilocks) : FsTranscript :=
  let s := tr.state
  let st : State12 := { s with s0 := Goldilocks.add s.s0 x }
  ⟨permute p st⟩

/-- Absorb a quintic extension `Fp5` element into rate lanes `s0..s4` and permute. -/
def observeFp5 (p : Params12) (tr : FsTranscript) (x : Fp5) : FsTranscript :=
  let s := tr.state
  let st : State12 :=
    { s with
      s0 := Goldilocks.add s.s0 x.c0
      s1 := Goldilocks.add s.s1 x.c1
      s2 := Goldilocks.add s.s2 x.c2
      s3 := Goldilocks.add s.s3 x.c3
      s4 := Goldilocks.add s.s4 x.c4 }
  ⟨permute p st⟩

/-- Squeeze a base-field challenge from lane `s0` and advance the state via `permute`. -/
def squeezeBase (p : Params12) (tr : FsTranscript) : Goldilocks × FsTranscript :=
  (tr.state.s0, ⟨permute p tr.state⟩)

/-- Squeeze a quintic `Fp5` STARK/FRI challenge from lanes `s0..s4` and advance via `permute`. -/
def squeezeFp5 (p : Params12) (tr : FsTranscript) : Fp5 × FsTranscript :=
  let s := tr.state
  (⟨s.s0, s.s1, s.s2, s.s3, s.s4⟩, ⟨permute p s⟩)

end FsTranscript

/-! ## Mathematical `Nat`-mod-`p` Transcript Specifications -/

/-- Mathematical `Nat`-mod-`p` Fiat-Shamir transcript state. -/
structure FsTranscriptSpec where
  state : State12Spec
  deriving DecidableEq, Repr, BEq

/-- Project an `FsTranscript` to its mathematical `Nat`-mod-`p` state. -/
def FsTranscript.toSpec (tr : FsTranscript) : FsTranscriptSpec :=
  ⟨tr.state.toSpec⟩

/-- Initial mathematical all-zero transcript. -/
def FsTranscriptSpec.init : FsTranscriptSpec :=
  ⟨State12Spec.zero⟩

/-- Mathematical spec for `FsTranscript.observeDigest`. -/
def observeDigestSpec (p : Params12Spec) (tr : FsTranscriptSpec) (d : Digest4Spec) :
    FsTranscriptSpec :=
  let q := Goldilocks.modulus
  let s := tr.state
  let st : State12Spec :=
    { s with
      s0 := (s.s0 + d.d0) % q
      s1 := (s.s1 + d.d1) % q
      s2 := (s.s2 + d.d2) % q
      s3 := (s.s3 + d.d3) % q }
  ⟨permuteSpec p st⟩

/-- Mathematical spec for `FsTranscript.observeBase`. -/
def observeBaseSpec (p : Params12Spec) (tr : FsTranscriptSpec) (x : Nat) : FsTranscriptSpec :=
  let q := Goldilocks.modulus
  let s := tr.state
  let st : State12Spec := { s with s0 := (s.s0 + x) % q }
  ⟨permuteSpec p st⟩

/-- Mathematical spec for `FsTranscript.observeFp5`. -/
def observeFp5Spec (p : Params12Spec) (tr : FsTranscriptSpec)
    (x : Nat × Nat × Nat × Nat × Nat) : FsTranscriptSpec :=
  let q := Goldilocks.modulus
  let s := tr.state
  let (x0, x1, x2, x3, x4) := x
  let st : State12Spec :=
    { s with
      s0 := (s.s0 + x0) % q
      s1 := (s.s1 + x1) % q
      s2 := (s.s2 + x2) % q
      s3 := (s.s3 + x3) % q
      s4 := (s.s4 + x4) % q }
  ⟨permuteSpec p st⟩

/-- Mathematical spec for `FsTranscript.squeezeBase`. -/
def squeezeBaseSpec (p : Params12Spec) (tr : FsTranscriptSpec) : Nat × FsTranscriptSpec :=
  (tr.state.s0, ⟨permuteSpec p tr.state⟩)

/-- Mathematical spec for `FsTranscript.squeezeFp5`. -/
def squeezeFp5Spec (p : Params12Spec) (tr : FsTranscriptSpec) :
    (Nat × Nat × Nat × Nat × Nat) × FsTranscriptSpec :=
  let s := tr.state
  ((s.s0, s.s1, s.s2, s.s3, s.s4), ⟨permuteSpec p s⟩)

end IxMP.Hash.Merkle
