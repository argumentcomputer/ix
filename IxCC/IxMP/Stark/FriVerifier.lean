import IxMP.Hash.Merkle
import IxMP.Poly.StarkPoly

/-!
# Certified Multi-Round Poseidon2 + Goldilocks/Fp5 FRI Prover & Verifier (`IxMP.Stark.FriVerifier`)

Complete multi-round FRI commit, query-opening, and verification protocol combining:
- `IxMP.Hash.Poseidon2` (`compress2to1`, `Params12`, `Digest4`),
- `IxMP.Hash.Merkle` (`merkleRoot`, `openPath`, `verifyPath`, `FsTranscript`),
- `IxMP.Poly.StarkPoly` (`friFoldPair`).

Formal completeness, challenge-replay determinism, canonicality, and cryptographic binding
reductions live in `IxMP.Stark.FriVerifierProof`.
-/

set_option autoImplicit false

namespace IxMP.Stark.Fri

open IxMP.Field
open IxMP.Hash.Poseidon2
open IxMP.Hash.Merkle
open IxMP.Poly.StarkPoly

/-! ## Leaf Hashing, Equality & Pairwise Folding -/

/-- Hash a single `Fp5` evaluation into a canonical `Digest4` via one Poseidon2 `compress2to1`. -/
@[inline] def hashFp5 (p : Params12) (v : Fp5) : Digest4 :=
  compress2to1 p
    ⟨v.c0, v.c1, v.c2, v.c3⟩
    ⟨v.c4, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩

/-- Lane-wise `BEq` comparison of two `Fp5` elements. -/
@[inline] def fp5Eq (a b : Fp5) : Bool :=
  a.c0.val == b.c0.val && a.c1.val == b.c1.val && a.c2.val == b.c2.val &&
  a.c3.val == b.c3.val && a.c4.val == b.c4.val

/-- Fold aligned `(left, right, inv2x)` lists via `friFoldPair` at challenge `alpha`. -/
def foldTriples : List Fp5 → List Fp5 → List Fp5 → Fp5 → List Fp5
  | x :: xs, y :: ys, inv :: invs, alpha =>
    friFoldPair x y inv alpha :: foldTriples xs ys invs alpha
  | _, _, _, _ => []

/-- Fold a `2 * half`-element FRI layer by pairing antipodal entries `(layer[i], layer[i + half])`
with precomputed `inv2xs[i]` at challenge `alpha`. -/
def foldLayerWithInv (layer : List Fp5) (inv2xs : List Fp5) (alpha : Fp5) : List Fp5 :=
  let half := layer.length / 2
  foldTriples (layer.take half) (layer.drop half) inv2xs alpha

/-- Expected Merkle direction bits (`true` = right child) for leaf `idx` in a depth-`d` tree. -/
def indexDirs : Nat → Nat → List Bool
  | 0, _ => []
  | depth + 1, idx => (idx % 2 == 1) :: indexDirs depth (idx / 2)

/-! ## Proof Data Structures -/

/-- Single FRI round query opening for an antipodal pair `(posIdx, negIdx)`. -/
structure FriRoundOpening where
  valPos : Fp5
  valNeg : Fp5
  pathPos : AuthPath
  pathNeg : AuthPath
  deriving DecidableEq, Repr, BEq

/-- Prover's committed state for one FRI round. -/
structure FriCommitLayer where
  root : Digest4
  layer : List Fp5
  leaves : List Digest4
  alpha : Fp5
  inv2xs : List Fp5
  deriving DecidableEq, Repr, BEq

/-- Complete multi-round FRI proof: committed roots, final constant, and query openings. -/
structure FriProof where
  roots : List Digest4
  finalVal : Fp5
  queries : List (Nat × List FriRoundOpening)
  deriving DecidableEq, Repr, BEq

/-! ## Multi-Round FRI Prover (`friCommit`, `friOpenQuery`, `friProve`) -/

/-- Multi-round FRI commit phase: for `depth` rounds (`d = depth, ..., 1`), hash `layer` into
Merkle leaves, commit `root`, absorb `root` into `tr`, squeeze challenge `alpha`, and fold
`layer` using the round's `inv2xs` table. Returns `(commitLayers, finalVal, finalTr)`. -/
def friCommit (p : Params12) (tr : FsTranscript) :
    Nat → List Fp5 → List (List Fp5) → List FriCommitLayer × Fp5 × FsTranscript
  | 0, layer, _ => ([], layer.headD Fp5.zero, tr)
  | depth + 1, layer, inv2xLayers =>
    let leaves := layer.map (hashFp5 p)
    let root := merkleRoot p (depth + 1) leaves
    let tr1 := tr.observeDigest p root
    let (alpha, tr2) := tr1.squeezeFp5 p
    let inv2xs := inv2xLayers.headD []
    let nextLayer := foldLayerWithInv layer inv2xs alpha
    let (rest, finalVal, finalTr) := friCommit p tr2 depth nextLayer inv2xLayers.tail
    let entry : FriCommitLayer :=
      { root := root, layer := layer, leaves := leaves, alpha := alpha, inv2xs := inv2xs }
    (entry :: rest, finalVal, finalTr)

/-- Open query index `idx` across all `depth` committed FRI rounds. At round `d + 1`
(`half = 2 ^ d`), opens `(posIdx = idx % half, negIdx = posIdx + half)` and recurses with
`posIdx` at round `d`. -/
def friOpenQuery (p : Params12) : Nat → List FriCommitLayer → Nat → List FriRoundOpening
  | 0, _, _ => []
  | depth + 1, c :: rest, idx =>
    let half := 2 ^ depth
    let posIdx := idx % half
    let negIdx := posIdx + half
    let valPos := c.layer.getD posIdx Fp5.zero
    let valNeg := c.layer.getD negIdx Fp5.zero
    let pathPos := openPath p (depth + 1) c.leaves posIdx
    let pathNeg := openPath p (depth + 1) c.leaves negIdx
    { valPos := valPos, valNeg := valNeg, pathPos := pathPos, pathNeg := pathNeg } ::
      friOpenQuery p depth rest posIdx
  | _ + 1, [], _ => []

/-- Full multi-round FRI prover: runs `friCommit` and opens every query in `queryIdxs`. -/
def friProve (p : Params12) (tr : FsTranscript) (depth : Nat) (layer : List Fp5)
    (inv2xLayers : List (List Fp5)) (queryIdxs : List Nat) : FriProof :=
  let (commits, finalVal, _) := friCommit p tr depth layer inv2xLayers
  { roots := commits.map FriCommitLayer.root
    finalVal := finalVal
    queries := queryIdxs.map fun idx => (idx, friOpenQuery p depth commits idx) }

/-! ## Multi-Round FRI Verifier (`friDeriveChallenges`, `friVerifyQuery`, `friVerify`) -/

/-- Replay Fiat-Shamir `observeDigest` + `squeezeFp5` for each committed FRI root. -/
def friDeriveChallenges (p : Params12) (tr : FsTranscript) :
    List Digest4 → List Fp5 × FsTranscript
  | [] => ([], tr)
  | root :: rest =>
    let tr1 := tr.observeDigest p root
    let (alpha, tr2) := tr1.squeezeFp5 p
    let (alphas, finalTr) := friDeriveChallenges p tr2 rest
    (alpha :: alphas, finalTr)

/-- Recursive query verifier carrying an optional `expectedVal` from the previous round's fold. -/
def friVerifyQueryAux (p : Params12) :
    Nat → List Digest4 → List Fp5 → List (List Fp5) → Fp5 → Option Fp5 → Nat →
      List FriRoundOpening → Bool
  | 0, [], [], _, finalVal, expectedVal, _, [] =>
    match expectedVal with
    | none => true
    | some exp => fp5Eq exp finalVal
  | depth + 1, root :: roots, alpha :: alphas, inv2xLayers, finalVal, expectedVal, idx,
      op :: openings =>
    let half := 2 ^ depth
    let posIdx := idx % half
    let negIdx := posIdx + half
    let dirsOk :=
      op.pathPos.map Prod.fst == indexDirs (depth + 1) posIdx &&
      op.pathNeg.map Prod.fst == indexDirs (depth + 1) negIdx
    let pathsOk :=
      verifyPath p (hashFp5 p op.valPos) op.pathPos root &&
      verifyPath p (hashFp5 p op.valNeg) op.pathNeg root
    let expOk :=
      match expectedVal with
      | none => true
      | some exp => if idx < half then fp5Eq op.valPos exp else fp5Eq op.valNeg exp
    let inv2x := (inv2xLayers.headD []).getD posIdx Fp5.zero
    let nextVal := friFoldPair op.valPos op.valNeg inv2x alpha
    dirsOk && pathsOk && expOk &&
      friVerifyQueryAux p depth roots alphas inv2xLayers.tail finalVal (some nextVal) posIdx
        openings
  | _, _, _, _, _, _, _, _ => false

/-- Verify a single FRI query across all `depth` rounds. -/
def friVerifyQuery (p : Params12) (depth : Nat) (roots : List Digest4) (alphas : List Fp5)
    (inv2xLayers : List (List Fp5)) (finalVal : Fp5) (idx : Nat)
    (openings : List FriRoundOpening) : Bool :=
  friVerifyQueryAux p depth roots alphas inv2xLayers finalVal none idx openings

/-- Full multi-round FRI verifier: checks root count, replays Fiat-Shamir challenges, and
verifies every query index and multi-round opening. -/
def friVerify (p : Params12) (tr : FsTranscript) (depth : Nat)
    (inv2xLayers : List (List Fp5)) (proof : FriProof) : Bool :=
  if proof.roots.length != depth then false
  else
    let (alphas, _) := friDeriveChallenges p tr proof.roots
    proof.queries.all fun (idx, openings) =>
      idx < 2 ^ depth &&
      friVerifyQuery p depth proof.roots alphas inv2xLayers proof.finalVal idx openings

end IxMP.Stark.Fri
