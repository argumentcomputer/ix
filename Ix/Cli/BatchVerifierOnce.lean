import Ix.Cert.MultiStark.ConsumerChecks

/-! Decode the CLI batch only once. Keep CertiFRI's expected-message codec
in the data path so agreement needs no wire round-trip hypothesis. -/

namespace Ix.Cert.MultiStark.Pinned
open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Stark (Profile)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey decodeBatchPinned)

private def checkDecodedBatch (key : Key) (claims proof : ByteArray) : Bool :=
  match decodeBatchPinned proof with
  | none => false
  | some pb =>
    match key.toPinnedSystem, Wire.decodeClaims claims,
        Wire.decodeMessages (Wire.encodeMessages pb.batch.preamble.messages) with
    | some sys, some expected, some msgs => verifyBatchDecodedPinned key sys expected msgs pb
    | _, _, _ => false

private theorem checkDecodedBatch_eq {vk : ByteArray} {key : Key}
    (hk : decodeKey vk = some key) (claims proof : ByteArray) :
    checkDecodedBatch key claims proof = verifyBatchBytesPinned vk claims proof := by
  unfold checkDecodedBatch verifyBatchBytesPinned verifyBatchBytesPinnedWith
    proofMessagesBytes batchPolicyOk Profile.verifyBytesPinned Wire.pinnedBatchMessagesOf
  have hz : (aiurProfile key).zk = false := rfl
  have hp : (aiurProfile key).stage1Pinning = true := rfl
  simp only [hk, hz, hp, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases decodeBatchPinned proof with
  | none =>
    simp only [Option.map_none]
    cases Wire.decodeMessages ByteArray.empty <;> simp
  | some pb =>
    simp only [Option.map_some]
    cases key.toPinnedSystem with
    | none =>
      cases Wire.decodeClaims claims <;>
        cases Wire.decodeMessages (Wire.encodeMessages pb.batch.preamble.messages) <;> simp
    | some sys =>
      cases Wire.decodeClaims claims <;>
        cases Wire.decodeMessages (Wire.encodeMessages pb.batch.preamble.messages) <;>
        by_cases heq : sys.fri = (aiurProfile key).fri <;>
        simp [verifyBatchDecodedPinned, heq, Bool.and_assoc]

/-- The pinned branch is forced by the field hypotheses. The common verifier
already checks keyOk, so only the remaining key facts have to be recomputed. -/
def ixVerifyOnce (vk claims proof : ByteArray) : Bool :=
  if proof.size > MAX_PROOF_BYTES then false
  else
    match decodeKey vk with
    | none => false
    | some key => checkDecodedBatch key claims proof &&
        keyedBaseOk key && keyedPlainOk key && productionParamsOk key.params

theorem ixVerifyOnce_eq (vk claims proof : ByteArray) :
    ixVerifyOnce vk claims proof =
      (decide (proof.size ≤ MAX_PROOF_BYTES) && ixVerifyAccepts vk claims proof) := by
  by_cases h : proof.size > MAX_PROOF_BYTES
  · simp [ixVerifyOnce, h, Nat.not_le.mpr h]
  simp only [ixVerifyOnce, h, ↓reduceIte, decide_eq_true (Nat.le_of_not_gt h),
    Bool.true_and, ixVerifyAccepts]
  cases hk : decodeKey vk with
  | none => simp
  | some key =>
    simp only
    rw [checkDecodedBatch_eq hk]
    cases hkey : keyOk key with
    | false => simp [fieldHypothesesOk, hkey, verifyBatchBytesPinned,
        verifyBatchBytesPinnedWith, hk]
    | true =>
      rw [verifyBatchBytes_of_pinned hk (keyOk_checks hkey).1]
      simp [fieldHypothesesOk, hkey, Bool.and_assoc]

/-- info: 'Ix.Cert.MultiStark.Pinned.ixVerifyOnce_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ixVerifyOnce_eq
end Ix.Cert.MultiStark.Pinned
