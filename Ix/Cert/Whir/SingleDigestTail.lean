import Ix.Cert.Whir.SingleDigestAuditControls

/-! # Exact counter usage at the end of a direct v7 transcript

The verifier checks the final witness and samples indices from the
same stream of eight-word counter blocks. Keep the remaining cache
visible, including when the requested index width is zero.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint.Tail

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.P3 (Goldilocks GoldilocksExt5 Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Batch (sampling)
open Ix.Cert.MultiStark.V7PureVerifierSound (meetsCdhz25FloorFri_cases)
open _root_.MultiStark.V7.PureVerifierV7 (meetsCdhz25FloorFri)

/-- Track the state that `sampleIndices` discards after its last draw. -/
def afterDraws (H : Oracle) (width : Nat) : Nat → State → State
  | 0, s => s
  | k+1, s => afterDraws H width k ((Direct.challenger H).sampleBits s width).2

/-- Cached words are spent before any fresh block is queried. -/
theorem buffered_indices (s : State) (width k n : Nat) (H : Oracle) (buf : Buffered s n) :
    let q := (calls H (indicesJob sampling width k s)).length
    q = (k - n + 7) / 8 ∧ Buffered (afterDraws H width k s) (n + 8 * q - k) := by
  induction k generalizing n s with
  | zero =>
    simp only [indicesJob, calls, List.length_nil, afterDraws, Nat.zero_sub, Nat.mul_zero,
      Nat.add_zero, Nat.sub_zero]
    exact ⟨trivial, buf⟩
  | succ k ih =>
    obtain ⟨q, next⟩ := buffered_step s width n H buf
    obtain ⟨rest, done⟩ := ih _ _ next
    have bits : sampling.bits s width = sampleBitsJob s width := rfl
    simp only [indicesJob, bits, calls_bind, calls, List.append_nil, List.length_append,
      run_sampleBits, afterDraws]
    constructor
    · split at q <;> omega
    · convert done using 1
      split at q <;> omega

def tailJob (s : State) (difficulty : Nat) (witness : Goldilocks) (width count : Nat) :
    Job (Bool × List Nat) :=
  (checkWitnessJob s difficulty witness).bind fun pow =>
    (indicesJob sampling width count pow.2).bind fun indices => .pure (pow.1, indices)

theorem run_tail (s : State) (difficulty : Nat) (witness : Goldilocks) (width count : Nat)
    (H : Oracle) :
    (tailJob s difficulty witness width count).run H =
      let pow := (Direct.challenger H).checkWitness s difficulty witness
      (pow.1, (Direct.challenger H).sampleIndices width count pow.2) := by
  simp only [tailJob, OracleComp.run_bind, OracleComp.run_pure, run_checkWitness, run_indices]
  rfl

/-- One witness word and the subsequent indices share the same fresh
squeeze. The call log includes one additional absorb for the witness. -/
theorem exact_tail (s : State) (difficulty : Nat) (witness : Goldilocks) (width count : Nat)
    (H : Oracle) (ok : stateOk s = true) (nz : difficulty ≠ 0) :
    let log := calls H (tailJob s difficulty witness width count)
    let pow := (Direct.challenger H).checkWitness s difficulty witness
    let blocks := (count + 8) / 8
    log.length = 1 + blocks ∧
    Buffered (afterDraws H width count pow.2) (8 * blocks - (count + 1)) := by
  obtain ⟨charge, buf⟩ := positive_difficulty_buffered s difficulty witness H ok nz
  obtain ⟨rest, left⟩ := buffered_indices _ width count 7 H buf
  simp only [tailJob, calls_bind, calls, List.append_nil, List.length_append, charge,
    run_checkWitness]
  constructor
  · omega
  · convert left using 1
    omega

/-- Every supported profile with a healthy pre-witness state shares the
first fresh block between grinding and indexing. These are exact counts
at three parameter values. The accepted floor also permits other values. -/
theorem v7_tail_controls (s : State) (witness : Goldilocks) (width : Nat) (H : Oracle)
    (ok : stateOk s = true) :
    let pow := (Direct.challenger H).checkWitness s 28 witness
    let check := fun count blocks left =>
      (calls H (tailJob s 28 witness width count)).length = 1 + blocks ∧
      Buffered (afterDraws H width count pow.2) left
    check 187 24 4 ∧ check 142 18 1 ∧ check 136 18 7 :=
  ⟨exact_tail s 28 witness width 187 H ok (by decide),
   exact_tail s 28 witness width 142 H ok (by decide),
   exact_tail s 28 witness width 136 H ok (by decide)⟩

private theorem failed_indices (s : State) (width count : Nat) (H : Oracle)
    (bad : stateOk s = false) : calls H (indicesJob sampling width count s) = [] := by
  induction count with
  | zero => rfl
  | succ k ih =>
    have bits : sampling.bits s width = sampleBitsJob s width := rfl
    have fail := failed_state s width 0 H bad
    simp only [indicesJob, bits, calls_bind, calls, run_sampleBits, fail.2.1,
      fail.2.2.2.2.1, ih, List.append_nil]

theorem failed_tail (s : State) (difficulty : Nat) (witness : Goldilocks) (width count : Nat)
    (H : Oracle) (bad : stateOk s = false) :
    calls H (tailJob s difficulty witness width count) = [] := by
  have fail := failed_state s difficulty witness H bad
  simp only [tailJob, calls_bind, calls, run_checkWitness, fail.2.2.1, fail.2.2.2.2.2,
    failed_indices s width count H bad, List.append_nil]

variable {P : Type} (s : State) (p : FriParams) (shape : ClaimShape) (arities : List Nat)
    (values : Array GoldilocksExt5) (proof : FriProof Goldilocks GoldilocksExt5 Digest64 P P)

/-- The live challenger after the final polynomial has been observed. -/
def prefixJob : Job State :=
  let before := observeAll s (values.toList.map .ext)
  (scheduleJob sampling before (maxWidth shape) (maxOpeningsPerHeight p.logBlowup shape)).bind
    fun sched =>
      (commitJob sampling p.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses
        arities.length sched.2).bind fun commit =>
          .pure (observeAll commit.2.2 (finalMessageMulti arities proof.finalPoly))

theorem calls_transcript (H : Oracle) :
    let start := prefixJob s p shape arities values proof
    let tail := tailJob (start.run H) p.queryPowBits proof.queryPowWitness
      (logMaxHeight p.logBlowup shape) p.numQueries
    calls H (transcriptJob sampling s p shape arities values proof) =
      calls H start ++ calls H tail := by
  have obs : sampling.observeAll = observeAll := rfl
  have wit : sampling.witness = checkWitnessJob := rfl
  simp only [transcriptJob, prefixJob, tailJob, obs, wit, calls_bind, calls,
    OracleComp.run_bind, OracleComp.run_pure, List.append_nil, List.append_assoc]

theorem powOk_state (H : Oracle)
    (ok : (transcriptFromTensorMulti (Direct.challenger H) s p shape arities values proof).powOk =
      true) :
    stateOk ((prefixJob s p shape arities values proof).run H) = true := by
  have obs : sampling.observeAll = observeAll := rfl
  have wit : sampling.witness = checkWitnessJob := rfl
  have run : (transcriptJob sampling s p shape arities values proof).run H =
      transcriptFromTensorMulti (Direct.challenger H) s p shape arities values proof :=
    run_transcript sampling s p shape arities values proof H
  rw [← run] at ok
  simp only [transcriptJob, obs, wit, OracleComp.run_bind, OracleComp.run_pure, run_checkWitness,
    Bool.and_eq_true] at ok
  have pass : ((Direct.challenger H).checkWitness
      ((prefixJob s p shape arities values proof).run H) p.queryPowBits proof.queryPowWitness).1 =
        true := by
    simp only [prefixJob, OracleComp.run_bind, OracleComp.run_pure]
    exact ok.2
  cases h : stateOk ((prefixJob s p shape arities values proof).run H) with
  | true => rfl
  | false =>
    rw [(failed_state _ p.queryPowBits proof.queryPowWitness H h).2.2.1] at pass
    contradiction

/-- One charge for the witness absorb and one per fresh eight-word block.
There are no absorb or squeeze charges for the zero-bit commit witnesses. -/
def cost : Nat :=
  (tensorNumChallenges (maxWidth shape) +
    tensorNumChallenges (maxOpeningsPerHeight p.logBlowup shape)) * extBudget +
    arities.length * extBudget + (1 + (p.numQueries + 8) / 8)

theorem transcript_footprint (H : Oracle) (floor : meetsCdhz25FloorFri 0 p = true) :
    let log := calls H (transcriptJob sampling s p shape arities values proof)
    Covers H (fun G => transcriptFromTensorMulti (Direct.challenger G) s p shape arities values proof)
      log ∧ log.length ≤ cost p shape arities := by
  refine ⟨covers H _ (run_transcript sampling s p shape arities values proof), ?_⟩
  obtain ⟨zero, last, _⟩ := meetsCdhz25FloorFri_cases floor
  have nz : p.queryPowBits ≠ 0 := by omega
  rw [calls_transcript, List.length_append]
  unfold cost
  apply Nat.add_le_add
  · apply length_le
    unfold prefixJob
    rw [zero]
    exact (bound_schedule sampling _ _ _).bind fun sched =>
      (bound_commit_zero _ _ _ _).bind (m := 0) fun _ => OracleComp.queryBound_pure _ _
  · cases h : stateOk ((prefixJob s p shape arities values proof).run H) with
    | true => exact (exact_tail _ _ _ _ _ H h nz).1.le
    | false =>
      rw [failed_tail _ _ _ _ _ H h]
      exact Nat.zero_le _

/-- Extract the exact terminal charge and the leftover words on a
successful transcript, from its own computed pre-witness state. -/
theorem transcript_tail_exact (H : Oracle) (floor : meetsCdhz25FloorFri 0 p = true)
    (ok : (transcriptFromTensorMulti (Direct.challenger H) s p shape arities values proof).powOk =
      true) :
    let start := prefixJob s p shape arities values proof
    let pow := (Direct.challenger H).checkWitness (start.run H) p.queryPowBits proof.queryPowWitness
    let blocks := (p.numQueries + 8) / 8
    (calls H (transcriptJob sampling s p shape arities values proof)).length =
      (calls H start).length + (1 + blocks) ∧
    Buffered (afterDraws H (logMaxHeight p.logBlowup shape) p.numQueries pow.2)
      (8 * blocks - (p.numQueries + 1)) := by
  have last := (meetsCdhz25FloorFri_cases floor).2.1
  have nz : p.queryPowBits ≠ 0 := by omega
  have healthy := powOk_state s p shape arities values proof H ok
  have exactCount := exact_tail _ _ proof.queryPowWitness (logMaxHeight p.logBlowup shape)
    p.numQueries H healthy nz
  simp only [calls_transcript, List.length_append, exactCount.1]
  exact ⟨trivial, exactCount.2⟩

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Tail.buffered_indices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buffered_indices

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Tail.run_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_tail

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Tail.exact_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_tail

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Tail.v7_tail_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v7_tail_controls

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Tail.failed_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms failed_tail

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Tail.calls_transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms calls_transcript

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Tail.powOk_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms powOk_state

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Tail.transcript_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transcript_footprint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Tail.transcript_tail_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transcript_tail_exact

end Ix.Cert.Whir.SingleDigest.Footprint.Tail
