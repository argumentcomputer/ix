import IxCCAiur.Compression.WireBridge.RecursionEntry
import IxCCAiur.Compression.AggregateSpec

/-! # The aggregator's child verification against the recursion entry (`WireBridge.AggrChildEntry`)

The deployed aggregator verifies a child with `Aggregation::aggr_load_sys` (the child's system
bytes hash to the IxVM or the aggregator's own key digest) and `Aggregation::aggr_verify_child`
(decode the claims, `verify_batch_at`), mirrored by `RecursionEntryPure.aggrVerifyChildBytes`.
`AggregatePure.verifyChildDigestWithFloor` instead calls `verifyRootBytesWithFloor` at the
compress-wrap statement digest of the child's key and claims bytes, a digest the deployed
aggregator does not compute. That digest is computed from the same bytes, so the extra check
always passes:

* `aggrVerifyChildBytes_eq_entry`: the child check is the recursion entry at the expected key
  digest and the packed digest of the claims bytes.
* `aggrVerifyChildBytes_of_verifyChildDigest`: whenever `AggregatePure`'s child check accepts,
  the deployed child check's mirror accepts the same bytes.
* `verifyBatchBytesPinned_of_aggrChild`: an accepting child check gives CertiFRI's pinned verifier
  through `verifyBatchBytesPinned_of_checks`, and the child's key bytes hash to the pinned digest.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec RecursionEntryPure AggregatePure
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- The expected key digest of a child of kind `kind`. -/
def childVkDigest (kind : Nat) (ixvmVkDigest selfVkDigest : Digest32Words) : Digest32Words :=
  if kind == 0 then ixvmVkDigest else selfVkDigest

theorem aggrVerifyChildBytes_eq_entry (kind : Nat) (ixvmVkDigest selfVkDigest : Digest32Words)
    (kb cb pb : ByteList) :
    aggrVerifyChildBytes kind ixvmVkDigest selfVkDigest kb cb pb =
      verifyMultiStarkProofPure (childVkDigest kind ixvmVkDigest selfVkDigest)
        (packDigest (blake3HashBytes cb)) kb cb pb := by
  unfold aggrVerifyChildBytes verifyMultiStarkProofPure verifyMultiStarkProofWithFloor childVkDigest
  simp only [digestWordsEqNat_self, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]

/-- An accepting child check is an accepting root run at the statement digest of the child's
bytes, with the reserved words zero. -/
theorem aggrVerifyChildBytes_mirrorAccepts {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words}
    {kb cb pb : ByteList} (hacc : aggrVerifyChildBytes kind ixvmVkDigest selfVkDigest kb cb pb = 1) :
    packDigest (blake3HashBytes kb) = childVkDigest kind ixvmVkDigest selfVkDigest ∧
    verifyRootBytesWithFloor 1 0 0 0 0 0 0 0 0
      (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
      (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
      (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
      (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb = 1 := by
  rw [aggrVerifyChildBytes_eq_entry] at hacc
  exact ⟨(verifyMultiStarkProofWithFloor_eq_one_iff.1 hacc).1, recursionEntry_mirrorAccepts hacc⟩

/-- **`AggregatePure`'s child check implies the deployed one.** If
`verifyChildDigestWithFloor 1 kind ap allowedDigest w` accepts, then
`aggrVerifyChildBytes kind ap.ixvmVkDigest ap.selfVkDigest` accepts the child's bytes. -/
theorem aggrVerifyChildBytes_of_verifyChildDigest {kind : Nat} {ap : AllowedParams}
    {allowedDigest : Digest32Words} {w : ChildProofWitness}
    (hok : (verifyChildDigestWithFloor 1 kind ap allowedDigest w).ok = 1) :
    aggrVerifyChildBytes kind ap.ixvmVkDigest ap.selfVkDigest w.vkBytes w.claimsBytes
      w.proofBytes = 1 := by
  have hpin := (AggregateSpec.verifyChildDigest_sound hok).vk_pin
  have hvc : (verifyChildBatchWithFloor 1 w).ok ≠ 0 := by
    intro hvc
    unfold verifyChildDigestWithFloor at hok
    simp only [hvc, beq_self_eq_true, ↓reduceIte] at hok
    split at hok <;> simp at hok
  have hroot : verifyMultiStarkProofWithFloor 1 (packDigest (blake3HashBytes w.vkBytes))
      (packDigest (blake3HashBytes w.claimsBytes)) w.vkBytes w.claimsBytes w.proofBytes = 1 := by
    refine (verifyMultiStarkProofWithFloor_zero_or_one 1 _ _
      w.vkBytes w.claimsBytes w.proofBytes).resolve_left ?_
    intro h0
    apply hvc
    unfold verifyChildBatchWithFloor
    simp only [verifyRootBytesWithFloor_stmt_eq_entry, h0, beq_self_eq_true, ↓reduceIte]
  rw [aggrVerifyChildBytes_eq_entry]
  have hexp : childVkDigest kind ap.ixvmVkDigest ap.selfVkDigest =
      packDigest (blake3HashBytes w.vkBytes) := by
    rw [hpin]
    unfold childVkDigest
    by_cases hk : kind = 0
    · simp [hk]
    · simp [hk, beq_false_of_ne hk]
  rw [hexp]
  exact hroot

/-- **A child the aggregator's mirror accepts passes CertiFRI's pinned verifier.** An accepting
`aggrVerifyChildBytes` on `ofBytes` of `kb`, `cb`, `pb`, under the hypotheses of
`verifyBatchBytesPinned_of_checks`, gives `Pinned.verifyBatchBytesPinned kb cb pb = true`, and
the child's key bytes hash to the expected key digest. -/
theorem verifyBatchBytesPinned_of_aggrChild
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : aggrVerifyChildBytes kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hc : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      BatchChecks k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) =
        childVkDigest kind ixvmVkDigest selfVkDigest := by
  rw [aggrVerifyChildBytes_eq_entry] at hacc
  obtain ⟨hpinned, hs, -⟩ := verifyBatchBytesPinned_of_recursionEntry hacc hk hkey hunseg hwt hcov hK hc
  exact ⟨hpinned, hs⟩

end WireBridge
