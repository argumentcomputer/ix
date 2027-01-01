import Ix.Cert.Whir.SingleDigestQueries

/-! # Replay of multi-arity FRI from the caller's challenger state

The checked computation follows the same order as transcriptFromTensorMulti.
The tensor schedule, every commit-phase challenge and proof-of-work check,
and the sampled query indices are derived before the MMCS operations.
Repeated calls remain in the log and are charged each time.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.P3 (Goldilocks GoldilocksExt5 Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Direct.Openings (Claims)

/-- A sampler with certified oracle computations and per-draw budgets.
Observations update the pending bytes without issuing any query. -/
structure Sampling (S : Type) where
  chal : Oracle → Challenger S Goldilocks GoldilocksExt5 Digest64
  observe : S → Observation Goldilocks GoldilocksExt5 Digest64 → S
  observeAll : S → List (Observation Goldilocks GoldilocksExt5 Digest64) → S
  ext : S → Job (GoldilocksExt5 × S)
  bits : S → Nat → Job (Nat × S)
  witness : S → Nat → Goldilocks → Job (Bool × S)
  extBudget : Nat
  observe_eq : ∀ H s o, (chal H).observe s o = observe s o
  observeAll_eq : ∀ H s xs, (chal H).observeAll s xs = observeAll s xs
  run_ext : ∀ s H, (ext s).run H = (chal H).sampleExt s
  run_bits : ∀ s n H, (bits s n).run H = (chal H).sampleBits s n
  run_witness : ∀ s n x H, (witness s n x).run H = (chal H).checkWitness s n x
  bound_ext : ∀ s, (ext s).QueryBound extBudget
  bound_bits : ∀ s n, (bits s n).QueryBound 2
  bound_witness : ∀ s n x, (witness s n x).QueryBound 2

variable {S P : Type} (C : Sampling S)

def manyExtJob : Nat → S → Job (List GoldilocksExt5 × S)
  | 0, s => .pure ([], s)
  | k+1, s => (C.ext s).bind fun p =>
    (manyExtJob k p.2).bind fun q => .pure (p.1 :: q.1, q.2)

theorem run_manyExt (k : Nat) (s : S) (H : Oracle) :
    (manyExtJob C k s).run H = sampleExtMany (C.chal H) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [manyExtJob, OracleComp.run_bind, OracleComp.run_pure,
      C.run_ext, ih, sampleExtMany]

theorem bound_manyExt (k : Nat) (s : S) :
    (manyExtJob C k s).QueryBound (k * C.extBudget) := by
  induction k generalizing s with
  | zero => exact OracleComp.queryBound_pure _ _
  | succ k ih =>
    rw [manyExtJob]
    exact ((C.bound_ext s).bind fun p =>
      (ih p.2).bind (m := 0) fun _ => OracleComp.queryBound_pure _ _).mono
        (by rw [Nat.succ_mul]; omega)

def indicesJob (bits : Nat) : Nat → S → Job (List Nat)
  | 0, _ => .pure []
  | k+1, s => (C.bits s bits).bind fun p =>
    (indicesJob bits k p.2).bind fun xs => .pure (p.1 :: xs)

theorem run_indices (bits k : Nat) (s : S) (H : Oracle) :
    (indicesJob C bits k s).run H = (C.chal H).sampleIndices bits k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [indicesJob, OracleComp.run_bind, OracleComp.run_pure,
      C.run_bits, ih, Challenger.sampleIndices]

theorem bound_indices (bits k : Nat) (s : S) :
    (indicesJob C bits k s).QueryBound (k * 2) := by
  induction k generalizing s with
  | zero => exact OracleComp.queryBound_pure _ _
  | succ k ih =>
    rw [indicesJob]
    exact ((C.bound_bits s bits).bind fun p =>
      (ih p.2).bind (m := 0) fun _ => OracleComp.queryBound_pure _ _).mono (by omega)

def scheduleJob (s : S) (width groups : Nat) : Job (TensorSchedule GoldilocksExt5 × S) :=
  (manyExtJob C (tensorNumChallenges width) s).bind fun col =>
    (manyExtJob C (tensorNumChallenges groups) col.2).bind fun op =>
      .pure (⟨col.1.toArray, op.1.toArray, tensorWeights col.1.toArray width,
        tensorWeights op.1.toArray groups⟩, op.2)

theorem run_schedule (s : S) (width groups : Nat) (H : Oracle) :
    (scheduleJob C s width groups).run H = TensorSchedule.sample (C.chal H) s width groups := by
  simp only [scheduleJob, OracleComp.run_bind, OracleComp.run_pure, run_manyExt,
    TensorSchedule.sample]

theorem bound_schedule (s : S) (width groups : Nat) :
    (scheduleJob C s width groups).QueryBound
      ((tensorNumChallenges width + tensorNumChallenges groups) * C.extBudget) := by
  rw [scheduleJob, Nat.add_mul]
  exact (bound_manyExt C _ s).bind fun col =>
    (bound_manyExt C _ col.2).bind (m := 0) fun _ => OracleComp.queryBound_pure _ _

def commitJob (bits : Nat) (commits : Array Digest64) (wits : Array Goldilocks) :
    Nat → S → Job (Array GoldilocksExt5 × Bool × S)
  | 0, s => .pure (#[], true, s)
  | i+1, s =>
    (commitJob bits commits wits i s).bind fun prev =>
      let next := C.observe prev.2.2 (.digest (commits.getD i default))
      (C.witness next bits (wits.getD i 0)).bind fun pow =>
        (C.ext pow.2).bind fun beta =>
          .pure (prev.1.push beta.1, prev.2.1 && pow.1, beta.2)

theorem run_commit (bits : Nat) (commits : Array Digest64) (wits : Array Goldilocks)
    (rounds : Nat) (s : S) (H : Oracle) :
    (commitJob C bits commits wits rounds s).run H =
      commitPhase (C.chal H) bits commits wits rounds s := by
  induction rounds with
  | zero => rfl
  | succ i ih =>
    simp only [commitJob, OracleComp.run_bind, OracleComp.run_pure, ih, C.observe_eq,
      C.run_witness, C.run_ext, commitPhase]

theorem bound_commit (bits : Nat) (commits : Array Digest64) (wits : Array Goldilocks)
    (rounds : Nat) (s : S) :
    (commitJob C bits commits wits rounds s).QueryBound (rounds * (2 + C.extBudget)) := by
  induction rounds with
  | zero => exact OracleComp.queryBound_pure _ _
  | succ i ih =>
    rw [commitJob, Nat.succ_mul]
    exact ih.bind fun prev =>
      (C.bound_witness _ _ _).bind fun pow =>
        (C.bound_ext _).bind (m := 0) fun _ => OracleComp.queryBound_pure _ _

def transcriptJob (s : S) (p : FriParams) (shape : ClaimShape) (arities : List Nat)
    (values : Array GoldilocksExt5) (proof : FriProof Goldilocks GoldilocksExt5 Digest64 P P) :
    Job (TensorChallenges GoldilocksExt5) :=
  let before := C.observeAll s (values.toList.map .ext)
  (scheduleJob C before (maxWidth shape) (maxOpeningsPerHeight p.logBlowup shape)).bind fun sched =>
    (commitJob C p.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses
      arities.length sched.2).bind fun commit =>
      let last := C.observeAll commit.2.2 (finalMessageMulti arities proof.finalPoly)
      (C.witness last p.queryPowBits proof.queryPowWitness).bind fun pow =>
        (indicesJob C (logMaxHeight p.logBlowup shape) p.numQueries pow.2).bind fun indices =>
          .pure ⟨sched.1, commit.1, commit.2.1 && pow.1, indices.toArray⟩

theorem run_transcript (s : S) (p : FriParams) (shape : ClaimShape) (arities : List Nat)
    (values : Array GoldilocksExt5) (proof : FriProof Goldilocks GoldilocksExt5 Digest64 P P)
    (H : Oracle) :
    (transcriptJob C s p shape arities values proof).run H =
      transcriptFromTensorMulti (C.chal H) s p shape arities values proof := by
  simp only [transcriptJob, transcriptFromTensorMulti, transcriptTailTensorMulti,
    OracleComp.run_bind, OracleComp.run_pure, run_schedule, run_commit, C.observeAll_eq,
    C.run_witness, run_indices]

def transcriptCost (p : FriParams) (shape : ClaimShape) (arities : List Nat) : Nat :=
  (tensorNumChallenges (maxWidth shape) +
    tensorNumChallenges (maxOpeningsPerHeight p.logBlowup shape)) * C.extBudget +
    (arities.length * (2 + C.extBudget) + (2 + p.numQueries * 2))

theorem bound_transcript (s : S) (p : FriParams) (shape : ClaimShape) (arities : List Nat)
    (values : Array GoldilocksExt5) (proof : FriProof Goldilocks GoldilocksExt5 Digest64 P P) :
    (transcriptJob C s p shape arities values proof).QueryBound (transcriptCost C p shape arities) := by
  unfold transcriptJob transcriptCost
  exact (bound_schedule C _ _ _).bind fun sched =>
    (bound_commit C _ _ _ _ _).bind fun commit =>
      (C.bound_witness _ _ _).bind fun pow =>
        (bound_indices C _ _ _).bind (m := 0) fun _ => OracleComp.queryBound_pure _ _

/-- The same prechecks as verifyClaimsFromTensorMultiArity precede the
first oracle operation. The computed transcript selects the opening indices. -/
def claimsJob (input : Reading Goldilocks P) (fri : Reading GoldilocksExt5 P)
    (s : S) (p : FriParams) (claims : Claims)
    (proof : FriProof Goldilocks GoldilocksExt5 Digest64 P P) : Job Bool :=
  let shape := claimShape claims
  let arities := scheduleOfShape p shape
  if widthsUniform claims &&
      shapeOkMultiArity arities p shape (claims.map (·.commitment)) (claimPoints claims)
        (claimValues claims) proof then
    (transcriptJob C s p shape arities (claimValues claims) proof).bind
      (openingJob input fri p claims proof)
  else .pure false

private theorem run_if (H : Oracle) (a b : Bool) (c : Job Bool) :
    (if a && b then c else OracleComp.pure false).run H = (a && (b && c.run H)) := by
  cases a <;> cases b <;> rfl

theorem run_claims (input : Reading Goldilocks P) (fri : Reading GoldilocksExt5 P)
    (s : S) (p : FriParams) (claims : Claims)
    (proof : FriProof Goldilocks GoldilocksExt5 Digest64 P P) (H : Oracle) :
    (claimsJob C input fri s p claims proof).run H =
      verifyClaimsFromTensorMultiArity (input.mmcs H) (fri.mmcs H) (C.chal H) s p claims proof := by
  simp only [claimsJob, run_if, OracleComp.run_bind, run_transcript, run_opening,
    verifyClaimsFromTensorMultiArity, verifyFromTensorMultiArity, verifyFromTensorWithSchedule]
  rfl

def claimsCost (p : FriParams) (claims : Claims) : Nat :=
  transcriptCost C p (claimShape claims) (scheduleOfShape p (claimShape claims)) +
    openingCost p claims

theorem claims_footprint (input : Reading Goldilocks P) (fri : Reading GoldilocksExt5 P)
    (s : S) (p : FriParams) (claims : Claims)
    (proof : FriProof Goldilocks GoldilocksExt5 Digest64 P P) (H : Oracle) :
    let log := calls H (claimsJob C input fri s p claims proof)
    Covers H (fun G =>
      verifyClaimsFromTensorMultiArity (input.mmcs G) (fri.mmcs G) (C.chal G) s p claims proof) log ∧
    log.length ≤ claimsCost C p claims := by
  refine ⟨covers _ _ (run_claims C input fri s p claims proof), ?_⟩
  unfold claimsJob
  dsimp only
  split
  · rw [calls_bind, List.length_append]
    exact Nat.add_le_add (length_le (bound_transcript C _ _ _ _ _ _))
      (opening_footprint _ _ _ _ _ _ _).2
  · exact Nat.zero_le _

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.run_transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_transcript

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.bound_transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_transcript

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.run_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_claims

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.claims_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms claims_footprint

end Footprint
end Ix.Cert.Whir.SingleDigest
