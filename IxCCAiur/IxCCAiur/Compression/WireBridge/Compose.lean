import IxCCAiur.Compression.WireBridge.Decoders
import IxCCAiur.Compression.WireBridge.Canonical
import IxCCAiur.Compression.WireBridge.RowBudget

/-! # The bridged parts of the pinned verifier, from the bytes (`WireBridge.Compose`)

What the root verifier's acceptance gives about CertiFRI's pinned byte verifier
(`Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned`), for a key with stage-1 pinning that
passes `Pinned.keyOk`:

* the batch decodes under `decodeBatchPinned`, related field by field to the mirror's batch
  (`WireBridge.Batch`), with no side condition: `BatchCanonical` holds of every accepted batch
  (`WireBridge.Canonical`);
* the claims decode under `Wire.decodeClaims` to the mirror's claims (`WireBridge.Claims`);
* the decoded preamble passes CertiFRI's row budgets at the bounds of the key's Aiur profile,
  `Admissible.rowBudgetOk`, the second conjunct of `Profile.pinnedPreambleChecks`
  (`WireBridge.RowBudget`).
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- **Decoding and row budgets from the root verifier's acceptance**: if
`verifyRootBytesWithFloor 1` accepts the bytes of `kb`, `cb`, `pb`, CertiFRI's `decodeKey` accepts
`kb` as a key `k` with the pinning flag that passes `Pinned.keyOk`, then CertiFRI decodes the claims
to the mirror's, decodes the pinned batch to the mirror's, and the decoded preamble is within the
row budgets of `k`'s Aiur profile. -/
theorem verifyRootBytesWithFloor_pinned_decode_rowBudget
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true) :
    (∃ cs, Wire.decodeClaims cb = some cs ∧
        ClaimsRel (readClaims (ofBytes cb.data.toList)).val cs.toList) ∧
      ∃ a S, decodeBatchPinned pb = some a ∧ k.toPinnedSystem = some S ∧
        PinnedBatchRel (readBatchProof 1 (ofBytes pb.data.toList)).val a ∧
        Stark.Admissible.rowBudgetOk S (Ix.Cert.MultiStark.Pinned.aiurProfile k).bounds
          a.batch.preamble = true := by
  obtain ⟨hpin, -, S, hps, hbs, -, -, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  have hadm : Ix.Cert.MultiStark.Pinned.keyAdmissionOk k = true := by
    simp only [Ix.Cert.MultiStark.Pinned.keyOk, Bool.and_eq_true] at hkey
    exact hkey.1.1.2
  obtain ⟨hrel, hcl, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a, ha, hrelB⟩ := hpb hpin hcan
  refine ⟨hcl, a, S, ha, hps, hrelB, ?_⟩
  have hvb : (verifyBatchWithFloor 1 (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof (readSystem (ofBytes kb.data.toList)).val.params.pinning
        (ofBytes pb.data.toList)).val).ok ≠ 0 := by
    intro hz
    apply absurd hacc
    simp [verifyRootBytesWithFloor, hz]
  rw [hp1] at hvb
  obtain ⟨hrows, hbud, hlog⟩ := verifyBatch_rowChecks hvb
  exact rowBudgetOk_bridge hrel hps hbs hadm hp1 hrelB.1.1 hrows hbud hlog

end WireBridge
