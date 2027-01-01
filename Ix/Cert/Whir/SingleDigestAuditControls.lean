import Ix.Cert.Whir.SingleDigestAudit

/-! # Concrete proof-of-work controls for the direct verifier

At the accepted v7 settings, each commit round observes a digest and
draws an extension challenge. Its zero-bit witness contributes no bytes
and consumes no sample. The final witness still costs two calls when
the sampler is healthy. These facts concern the transcript computation.
The envelope and proof decoders retain their canonicality checks.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.P3 (Goldilocks GoldilocksExt5 Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Ix.Cert.MultiStark.V7PureVerifierSound (meetsCdhz25FloorFri_cases)
open _root_.MultiStark.V7.PureVerifierV7

private theorem zero_job (s : State) (w : Goldilocks) :
    Batch.sampling.witness s 0 w = .pure (stateOk s, s) := by
  change checkWitnessJob s 0 w = _
  cases ok : stateOk s <;> simp [checkWitnessJob, ok]

/-- Omitting every zero-bit witness leaves the entire oracle computation
unchanged, including the first failed-state flag and all later draws. -/
theorem commit_zero (commits : Array Digest64) (wits : Array Goldilocks)
    (rounds : Nat) (s : State) :
    commitJob Batch.sampling 0 commits wits rounds s =
      commitJob Batch.sampling 0 commits #[] rounds s := by
  induction rounds with
  | zero => rfl
  | succ i ih => simp only [commitJob, ih, zero_job]

theorem bound_commit_zero (commits : Array Digest64) (wits : Array Goldilocks)
    (rounds : Nat) (s : State) :
    (commitJob Batch.sampling 0 commits wits rounds s).QueryBound (rounds * extBudget) := by
  induction rounds with
  | zero => exact OracleComp.queryBound_pure _ _
  | succ i ih =>
    rw [commitJob, Nat.succ_mul]
    apply ih.bind
    intro prev
    simp only [zero_job]
    exact (bound_sampleExt _).bind (m := 0) fun _ => OracleComp.queryBound_pure _ _

variable {P : Type} {p : FriParams}

/-- This is equality of computations before supplying the oracle. It
therefore preserves the complete sequence of later index draws, including
any reuse of buffered words from the 28-bit check. -/
theorem transcript_zero (floor : meetsCdhz25FloorFri 0 p = true)
    (s : State) (shape : ClaimShape) (arities : List Nat) (values : Array GoldilocksExt5)
    (proof : FriProof Goldilocks GoldilocksExt5 Digest64 P P) :
    transcriptJob Batch.sampling s p shape arities values proof =
    transcriptJob Batch.sampling s p shape arities values
      { proof with commitPowWitnesses := #[] } := by
  simp only [transcriptJob, (meetsCdhz25FloorFri_cases floor).1, commit_zero]

theorem floor_witnesses (floor : meetsCdhz25FloorFri 0 p = true)
    (s : State) (w : Goldilocks) (H : Oracle) (ok : stateOk s = true) :
    (Direct.challenger H).checkWitness s p.commitPowBits w = (true, s) ∧
    calls H (Batch.sampling.witness s p.commitPowBits w) = [] ∧
    (calls H (Batch.sampling.witness s p.queryPowBits w)).length = 2 ∧
    Buffered ((Direct.challenger H).checkWitness s p.queryPowBits w).2 7 := by
  obtain ⟨zero, last, _⟩ := meetsCdhz25FloorFri_cases floor
  rw [zero, last]
  exact ⟨(zero_difficulty s w H ok).1, (zero_difficulty s w H ok).2,
    positive_difficulty_buffered s 28 w H ok (by decide)⟩

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.commit_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms commit_zero

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.bound_commit_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_commit_zero

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.transcript_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transcript_zero

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.floor_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms floor_witnesses

end Footprint
end Ix.Cert.Whir.SingleDigest
