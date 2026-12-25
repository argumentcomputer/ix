import Ix.Cert.MultiStark.PinnedVerifier
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedWeak

/-! # The pinned batch verifier without the quotient-domain bound (`Ix.Cert.MultiStark.PinnedWeak`)

`Pinned.verifyBatchBytesPinned` runs CertiFRI's `Profile.verifyBytesPinned`, whose shape check
bounds every active circuit's quotient domain: `k + log₂ quotientDegree ≤ maxLogDegree` for a trace
of `2^k` rows. The in-circuit verifier checks only `k + logBlowup ≤ 32`, so it accepts honest
proofs with traces too tall for the quotient-domain bound. CertiFRI's soundness and knowledge
soundness theorems hold, with the same bounds and conclusions, for `Profile.verifyBytesPinnedWeak`,
the verifier with `k ≤ maxLogDegree` in place of the quotient-domain bound
(`CryptixProofs.CertiFRI.P3.VerifyBytesPinnedWeak`).

`verifyBatchBytesPinnedQ qlog` is `Pinned.verifyBatchBytesPinnedWith` over CertiFRI's
`Profile.verifyBytesPinnedWith qlog`; `verifyBatchBytesPinned` is its instance at `quotientLog`
(`verifyBatchBytesPinned_eq_q`) and `verifyBatchBytesPinnedWeak` at `fun _ => 0`. Every input the
shipped verifier accepts, the weak verifier accepts (`verifyBatchBytesPinnedWeak_of_strong`).
-/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.Pinned

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- `verifyBatchBytesPinnedWith` with the shape check `shapeOkWith qlog`. -/
def verifyBatchBytesPinnedQ (qlog : Circuit Goldilocks → Nat)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  match decodeKey vkBytes with
  | none => false
  | some key =>
    keyOk key && batchPolicyOk key messagesBytes proofBytes
      && (aiurProfile key).verifyBytesPinnedWith qlog vkBytes claimsBytes messagesBytes proofBytes

/-- **The pinned batch verifier without the quotient-domain bound**, at the messages the proof
carries. -/
def verifyBatchBytesPinnedWeak (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  verifyBatchBytesPinnedQ (fun _ => 0) vkBytes claimsBytes (proofMessagesBytes proofBytes)
    proofBytes

theorem verifyBatchBytesPinned_eq_q (vkBytes claimsBytes proofBytes : ByteArray) :
    verifyBatchBytesPinned vkBytes claimsBytes proofBytes =
      verifyBatchBytesPinnedQ quotientLog vkBytes claimsBytes (proofMessagesBytes proofBytes)
        proofBytes :=
  rfl

/-- **Every input the shipped verifier accepts, the weak verifier accepts.** -/
theorem verifyBatchBytesPinnedWeak_of_strong {vkBytes claimsBytes proofBytes : ByteArray}
    (h : verifyBatchBytesPinned vkBytes claimsBytes proofBytes = true) :
    verifyBatchBytesPinnedWeak vkBytes claimsBytes proofBytes = true := by
  unfold verifyBatchBytesPinned verifyBatchBytesPinnedWith at h
  unfold verifyBatchBytesPinnedWeak verifyBatchBytesPinnedQ
  cases hk : decodeKey vkBytes with
  | none => simp [hk] at h
  | some key =>
    simp only [hk, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, Profile.verifyBytesPinnedWeak_of_verifyBytesPinned h.2⟩

/-- `verifyBatchBytesPinnedWith_of` for `verifyBatchBytesPinnedQ qlog`: the decoded objects, Ix's
checks, and CertiFRI's pinned STARK verifier with the shape check `shapeOkWith qlog`. -/
theorem verifyBatchBytesPinnedQ_of {qlog : Circuit Goldilocks → Nat}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} {expected : Array (Array Goldilocks)}
    {msgs : Array (Stark.BatchMessage Goldilocks)} {pb : PinnedBatch}
    (hk : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hs : key.toPinnedSystem = some sys) (hc : Wire.decodeClaims claimsBytes = some expected)
    (hm : Wire.decodeMessages messagesBytes = some msgs)
    (hb : decodeBatchPinned proofBytes = some pb)
    (hbatch : (messagesOk key pb.batch.preamble.headers.size msgs
      && batchRowsOk key pb.batch.preamble && powWitnessesOk key.params pb.batch) = true)
    (hpre : (aiurProfile key).pinnedPreambleChecks sys pb.batch = true)
    (hv : (aiurProfile key).verifyBatchPinnedWith qlog (P3.v6BatchInit key) sys pb = true)
    (hcl : batchClaims pb.batch = expected) (hml : pb.batch.preamble.messages = msgs)
    (hst : (aiurProfile key).statementAdmitted sys expected msgs = true) :
    verifyBatchBytesPinnedQ qlog vkBytes claimsBytes messagesBytes proofBytes = true := by
  have hpin : key.params.stage1Pinning = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.1.1.1
  have hfri : sys.fri = (aiurProfile key).fri := by
    have hb' : Pinned.pinnedBuild key = some sys := by simpa [Key.toPinnedSystem, hpin] using hs
    exact buildSystem_fri hb'
  have hpol : batchPolicyOk key messagesBytes proofBytes = true := by
    simpa [batchPolicyOk, hm, hb] using hbatch
  have hbytes : (aiurProfile key).verifyBytesPinnedWith qlog vkBytes claimsBytes messagesBytes
      proofBytes = true := by
    have hzk : (aiurProfile key).zk = false := rfl
    have hp : (aiurProfile key).stage1Pinning = true := rfl
    unfold Profile.verifyBytesPinnedWith
    simp only [hzk, hp, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hk, hs,
      hfri, ne_eq, not_true_eq_false, hc, hm, hb, hpre, hv, carriesStatement, hcl, hml,
      decide_true, Bool.and_self, hst]
  simp [verifyBatchBytesPinnedQ, hk, hkey, hpol, hbytes]

end Ix.Cert.MultiStark.Pinned
