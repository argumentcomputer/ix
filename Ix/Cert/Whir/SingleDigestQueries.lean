import Ix.Cert.Whir.SingleDigestFootprint

/-! # The single-digest calls of input and folding-round openings

The recorded computations perform short-circuiting verification in batch
and round order. Rows and indices are derived from the specific transcript
of the accepting shard. This file records only the Merkle calls. The
challenger that produces that transcript has its own query obligations.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 (Goldilocks GoldilocksExt5 Digest64 prunedMmcs)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Cryptix.CertiFRI.Oracle.MerkleRO (allM run_allM)
open Cryptix.Merkle.Blake2b8Way (Salt64)
open Direct.Openings (Rows Claims)
open private Direct.hasher from Ix.Cert.Whir.SingleDigestDirect

/-- One instrumented implementation with a checked interpretation at every oracle. -/
structure Reading (T P : Type) where
  job : Digest64 → Array Dimensions → Array Nat → Rows T → P → Job Bool
  check : Oracle → Digest64 → Array Dimensions → Array Nat → Rows T → P → Bool
  run : ∀ G root dims indices rows proof,
    (job root dims indices rows proof).run G = check G root dims indices rows proof
  bounded : ∀ H root dims indices rows proof,
    (calls H (job root dims indices rows proof)).length ≤ budget dims indices

variable {T P : Type}

def Reading.mmcs (r : Reading T P) (H : Oracle) : Mmcs T Digest64 where
  MultiProof := P
  verifyMultiBatch := r.check H

def transparent (encode : Array T → ByteArray) : Reading T Direct.TransparentPath where
  job := prunedJob .v7MerkleLeaf .v7MerkleCompress encode
  check H := (prunedMmcs (Direct.hasher (whir H) .v7MerkleLeaf .v7MerkleCompress encode)).verifyMultiBatch
  run H _ _ _ _ _ := run_pruned _ _ _ _ _ _ _ _ H
  bounded H _ _ _ _ _ := (pruned_footprint _ _ _ _ _ _ _ _ H).2.1

def salted (encode : Array (T ⊕ Salt64) → ByteArray) : Reading T Direct.HiddenPath where
  job := hidingJob .v7ZkMerkleLeaf .v7ZkMerkleCompress encode
  check H :=
    (hidingMmcs (prunedMmcs
      (Direct.hasher (whir H) .v7ZkMerkleLeaf .v7ZkMerkleCompress encode))).verifyMultiBatch
  run H _ _ _ _ _ := run_hiding _ _ _ _ _ _ _ _ H
  bounded H _ _ _ _ _ := (hiding_footprint _ _ _ _ _ _ _ _ H).2.1

def inputJob (r : Reading Goldilocks P) (p : FriParams) (shape : ClaimShape)
    (commits : Array Digest64) (openings : Array (BatchOpening Goldilocks P))
    (indices : Array Nat) : Job Bool :=
  let n := logMaxHeight p.logBlowup shape
  allM ((List.range shape.length).map fun b =>
    match commits[b]?, openings[b]? with
    | some root, some op =>
      let dims := batchDims p.logBlowup (shape.getD b [])
      r.job root dims
        (Array.ofFn (n := p.numQueries) fun t =>
          indices.getD t.val 0 >>> (n - Merkle.maxLogHeight dims.toList))
        op.openedValues op.openingProof
    | _, _ => .pure false)

theorem run_inputs (r : Reading Goldilocks P) (p : FriParams) (shape : ClaimShape)
    (commits : Array Digest64) (openings : Array (BatchOpening Goldilocks P))
    (indices : Array Nat) (H : Oracle) :
    (inputJob r p shape commits openings indices).run H =
      inputChecks (r.mmcs H) p shape commits openings indices := by
  unfold inputJob inputChecks
  rw [run_allM, List.all_map]
  apply congrArg (List.all _)
  funext i
  simp only [Function.comp_apply, Reading.mmcs]
  cases commits[i]? <;> cases ho : openings[i]? <;>
    first | rfl | (erw [ho]; first | rfl | exact r.run _ _ _ _ _ _)

def foldJob (r : Reading GoldilocksExt5 P) (q n : Nat) (arities : List Nat)
    (commits : Array Digest64) (steps : Array (CommitPhaseStep GoldilocksExt5 P))
    (indices : Array Nat) (rows : Array (List (Array GoldilocksExt5))) : Job Bool :=
  allM ((List.range arities.length).map fun i =>
    match commits[i]?, steps[i]? with
    | some root, some op =>
      let offset := cumLogArity arities (i+1)
      r.job root #[⟨2 ^ arities.getD i 1, n - offset⟩]
        (Array.ofFn (n := q) fun t => indices.getD t.val 0 >>> offset)
        (Array.ofFn (n := q) fun t => #[(rows.getD t.val []).getD i #[]])
        op.openingProof
    | _, _ => .pure false)

theorem run_folds (r : Reading GoldilocksExt5 P) (q n : Nat) (arities : List Nat)
    (commits : Array Digest64) (steps : Array (CommitPhaseStep GoldilocksExt5 P))
    (indices : Array Nat) (rows : Array (List (Array GoldilocksExt5))) (H : Oracle) :
    (foldJob r q n arities commits steps indices rows).run H =
      commitChecksMulti (r.mmcs H) q n arities commits steps indices rows := by
  unfold foldJob commitChecksMulti
  rw [run_allM, List.all_map]
  apply congrArg (List.all _)
  funext i
  simp only [Function.comp_apply, Reading.mmcs]
  cases commits[i]? <;> cases ho : steps[i]? <;>
    first | rfl | (erw [ho]; first | rfl | exact r.run _ _ _ _ _ _)

private def guarded (before : Bool) (inputs : Job Bool) (queries : Bool)
    (rounds : Job Bool) : Job Bool :=
  if before then inputs.bind fun passed =>
    if passed && queries then rounds else .pure false
  else .pure false

private theorem run_guarded (before : Bool) (inputs : Job Bool) (queries : Bool)
    (rounds : Job Bool) (H : Oracle) :
    (guarded before inputs queries rounds).run H =
      (before && inputs.run H && queries && rounds.run H) := by
  cases before <;> simp only [guarded, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
    Bool.true_and, OracleComp.run_bind, OracleComp.run_pure]
  cases inputs.run H <;> cases queries <;> rfl

/-- The hash-dependent portion of verifyWithTensorMulti, with the same
short circuit on a failed proof-of-work, range, input or fold check. -/
def openingJob (input : Reading Goldilocks P) (fri : Reading GoldilocksExt5 P) (p : FriParams)
    (claims : Claims) (proof : FriProof Goldilocks GoldilocksExt5 Digest64 P P)
    (ch : TensorChallenges GoldilocksExt5) : Job Bool :=
  let shape := claimShape claims
  let arities := scheduleOfShape p shape
  let n := logMaxHeight p.logBlowup shape
  let levels := Array.ofFn (n := arities.length + 1) fun r =>
    levelOpenings p.logBlowup shape n (cumLogArity arities r.val)
  let results := Array.ofFn (n := p.numQueries) fun t =>
    checkQueryTensorMulti (F := Goldilocks) p shape arities (fun r => levels.getD r [])
      (claimPoints claims) (claimValues claims) proof ch t.val (ch.indices.getD t.val 0)
  guarded
    (ch.powOk && ch.indices.size == p.numQueries &&
      (List.range p.numQueries).all (fun t => decide (ch.indices.getD t 0 < 2 ^ n)))
    (inputJob input p shape (claims.map (·.commitment)) proof.inputOpenings ch.indices)
    (results.all (·.ok))
    (foldJob fri p.numQueries n arities proof.commitPhaseCommits
      proof.commitPhaseOpenings ch.indices (results.map (·.rows)))

theorem run_opening (input : Reading Goldilocks P) (fri : Reading GoldilocksExt5 P)
    (p : FriParams) (claims : Claims) (proof : FriProof Goldilocks GoldilocksExt5 Digest64 P P)
    (ch : TensorChallenges GoldilocksExt5) (H : Oracle) :
    (openingJob input fri p claims proof ch).run H =
      verifyWithTensorMulti (input.mmcs H) (fri.mmcs H) p (claimShape claims)
        (scheduleOfShape p (claimShape claims)) (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) proof ch := by
  simp only [openingJob, run_guarded, run_inputs, run_folds, verifyWithTensorMulti]
  rfl

private theorem all_calls {A : Type} (H : Oracle) (xs : List A)
    (step : A → Job Bool) (cost : A → Nat)
    (bound : ∀ x, (calls H (step x)).length ≤ cost x) :
    (calls H (allM (xs.map step))).length ≤ (xs.map cost).sum := by
  induction xs with
  | nil => simp [allM, calls]
  | cons x xs ih =>
    rw [List.map_cons, allM, calls_bind, List.length_append, List.map_cons, List.sum_cons]
    apply Nat.add_le_add (bound x)
    cases (step x).run H with
    | false => simp [calls]
    | true => exact ih

def inputCost (p : FriParams) (shape : ClaimShape) : Nat :=
  ((List.range shape.length).map fun b =>
    let dims := batchDims p.logBlowup (shape.getD b [])
    2 * (p.numQueries * (3 * Merkle.maxLogHeight dims.toList + 1))).sum

theorem input_cost (r : Reading Goldilocks P) (p : FriParams) (shape : ClaimShape)
    (commits : Array Digest64) (openings : Array (BatchOpening Goldilocks P))
    (indices : Array Nat) (H : Oracle) :
    (calls H (inputJob r p shape commits openings indices)).length ≤ inputCost p shape := by
  unfold inputJob inputCost
  refine all_calls _ _ _ _ ?_
  intro b
  cases commits[b]? <;> cases openings[b]? <;> try exact Nat.zero_le _
  apply le_trans (r.bounded _ _ _ _ _ _)
  simp only [budget, Array.size_ofFn, le_refl]

def foldCost (q n : Nat) (arities : List Nat) : Nat :=
  ((List.range arities.length).map fun i =>
    2 * (q * (3 * (n - cumLogArity arities (i+1)) + 1))).sum

theorem fold_cost (r : Reading GoldilocksExt5 P) (q n : Nat) (arities : List Nat)
    (commits : Array Digest64) (steps : Array (CommitPhaseStep GoldilocksExt5 P))
    (indices : Array Nat) (rows : Array (List (Array GoldilocksExt5))) (H : Oracle) :
    (calls H (foldJob r q n arities commits steps indices rows)).length ≤ foldCost q n arities := by
  unfold foldJob foldCost
  refine all_calls _ _ _ _ ?_
  intro i
  cases commits[i]? <;> cases steps[i]? <;> try exact Nat.zero_le _
  apply le_trans (r.bounded _ _ _ _ _ _)
  simp [budget, Merkle.maxLogHeight]

private theorem guarded_cost (H : Oracle) (before : Bool) (inputs : Job Bool)
    (queries : Bool) (rounds : Job Bool) :
    (calls H (guarded before inputs queries rounds)).length ≤
      (calls H inputs).length + (calls H rounds).length := by
  unfold guarded
  split
  · rw [calls_bind, List.length_append]
    apply Nat.add_le_add_left
    split <;> simp [calls]
  · exact Nat.zero_le _

def openingCost (p : FriParams) (claims : Claims) : Nat :=
  inputCost p (claimShape claims) +
    foldCost p.numQueries (logMaxHeight p.logBlowup (claimShape claims))
      (scheduleOfShape p (claimShape claims))

/-- The transcript selects all indices. Agreement on just the recorded
matrix openings preserves the opening result for those challenges. -/
theorem opening_footprint (input : Reading Goldilocks P) (fri : Reading GoldilocksExt5 P)
    (p : FriParams) (claims : Claims) (proof : FriProof Goldilocks GoldilocksExt5 Digest64 P P)
    (ch : TensorChallenges GoldilocksExt5) (H : Oracle) :
    let log := calls H (openingJob input fri p claims proof ch)
    Covers H (fun G =>
      verifyWithTensorMulti (input.mmcs G) (fri.mmcs G) p (claimShape claims)
        (scheduleOfShape p (claimShape claims)) (claims.map (·.commitment))
        (claimPoints claims) (claimValues claims) proof ch) log ∧
    log.length ≤ openingCost p claims := by
  refine ⟨covers H _ (run_opening input fri p claims proof ch), ?_⟩
  unfold openingJob openingCost
  exact (guarded_cost _ _ _ _ _).trans
    (Nat.add_le_add (input_cost _ _ _ _ _ _ _) (fold_cost _ _ _ _ _ _ _ _ _))

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.run_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_inputs

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.run_folds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_folds

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.run_opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_opening

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.opening_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms opening_footprint

end Footprint
end Ix.Cert.Whir.SingleDigest
