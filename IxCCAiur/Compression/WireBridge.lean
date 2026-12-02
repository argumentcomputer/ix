import IxCCAiur.Compression.CompressWrapPure
import IxCCAiur.Compression.WireBridge.Key
import IxCCAiur.Compression.WireBridge.Batch
import IxCCAiur.Compression.WireBridge.Differences

/-! # The mirror's wire decoders against CertiFRI's (`WireBridge`)

`CompressWrapPure.verifyRootBytesWithFloor` decodes its three inputs with `StarkWire.readSystem`,
`readClaims` and `readBatchProof`; the pinned verifier `Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned`
(which `Ix.Cert.MultiStark.verifyBatchBytes` runs on every key with the stage-1 pinning flag)
decodes the same byte strings with CertiFRI's `decodeKey`, `Wire.decodeClaims` and
`decodeBatchPinned`. `verifyRootBytesWithFloor_decoders` connects the two at the decoders:
whatever the mirror accepts, under a key `decodeKey` accepts,

* the mirror's key is CertiFRI's key field by field (`SysKeyRel`, `WireBridge.Key`);
* CertiFRI decodes the claims, to the mirror's values (`ClaimsRel`, `WireBridge.Claims`);
* under the key's pinning flag, CertiFRI decodes the batch (pinned or not), to the mirror's
  values (`PinnedBatchRel`, `BatchRel`, `WireBridge.Batch`), provided the mirror's batch meets
  `BatchCanonical`: the four fields the mirror decodes more permissively hold their CertiFRI form.

`WireBridge.Differences` shows that neither hypothesis is vacuous at the level of the decoders.

The byte strings are related by `ofBytes`: the mirror reads `ofBytes b.data.toList` where the
verifier reads the `ByteArray` `b`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open CertiFri.P3 CertiFri.P3.Wire

theorem readSystem_ok01 (s : ByteList) : (readSystem s).ok = 0 ∨ (readSystem s).ok = 1 := by
  simp only [readSystem]
  repeat' split
  all_goals first | exact Or.inl rfl | exact Or.inr rfl

theorem readBatchProof_ok01 (pinning : Nat) (s : ByteList) :
    (readBatchProof pinning s).ok = 0 ∨ (readBatchProof pinning s).ok = 1 := by
  simp only [readBatchProof]
  repeat' split
  all_goals first | exact Or.inl rfl | exact Or.inr rfl

theorem readClaimsN_ok01 : ∀ (s : ByteList) (n : Nat),
    (readClaimsN s n).ok = 0 ∨ (readClaimsN s n).ok = 1
  | _, 0 => Or.inr rfl
  | s, n + 1 => by
    simp only [readClaimsN]
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · exact readClaimsN_ok01 _ n

theorem readClaims_ok01 (s : ByteList) : (readClaims s).ok = 0 ∨ (readClaims s).ok = 1 := by
  simp only [readClaims]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · split
      · exact readClaimsN_ok01 _ _
      · exact Or.inl rfl

/-- **Decoder agreement of the compress-wrap verifier**: whenever the mirror's root verifier
accepts the bytes of `kb`, `cb`, `pb` and CertiFRI's `decodeKey` accepts `kb` as `k`, the mirror's
key is `k`, CertiFRI decodes the claims `cb` to the mirror's claims, and, when the mirror's batch
meets `BatchCanonical`, CertiFRI decodes `pb` under `k`'s pinning flag to the mirror's batch. -/
theorem verifyRootBytesWithFloor_decoders
    {ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) :
    SysKeyRel (readSystem (ofBytes kb.data.toList)).val k ∧
      (∃ cs, Wire.decodeClaims cb = some cs ∧
        ClaimsRel (readClaims (ofBytes cb.data.toList)).val cs.toList) ∧
      (k.params.stage1Pinning = true →
        BatchCanonical (readBatchProof 1 (ofBytes pb.data.toList)).val →
        ∃ a, decodeBatchPinned pb = some a ∧
          PinnedBatchRel (readBatchProof 1 (ofBytes pb.data.toList)).val a) ∧
      (k.params.stage1Pinning = false →
        BatchCanonical (readBatchProof 0 (ofBytes pb.data.toList)).val →
        ∃ a, decodeBatch pb = some a ∧
          BatchRel (readBatchProof 0 (ofBytes pb.data.toList)).val a) := by
  unfold verifyRootBytesWithFloor at hacc
  split at hacc
  · simp at hacc
  simp only at hacc
  split at hacc
  · simp at hacc
  split at hacc
  · simp at hacc
  rename_i hsys
  have hsys1 : (readSystem (ofBytes kb.data.toList)).ok = 1 :=
    (readSystem_ok01 _).resolve_left (by simpa using hsys)
  split at hacc
  · simp at hacc
  rename_i hcl
  have hcl1 : (readClaims (ofBytes cb.data.toList)).ok = 1 :=
    (readClaims_ok01 _).resolve_left (by simpa using hcl)
  split at hacc
  · simp at hacc
  rename_i hba
  have hba1 : (readBatchProof (readSystem (ofBytes kb.data.toList)).val.params.pinning
      (ofBytes pb.data.toList)).ok = 1 :=
    (readBatchProof_ok01 _ _).resolve_left (by simpa using hba)
  have hrel := readSystem_decodeKey kb hk hsys1
  have hpin : (readSystem (ofBytes kb.data.toList)).val.params.pinning =
      if k.params.stage1Pinning then 1 else 0 := hrel.1.2.2.2.2.2.2.2
  refine ⟨hrel, readClaims_decodeClaims cb hcl1, ?_, ?_⟩
  · intro hp hC
    simp only [hpin, hp, ↓reduceIte] at hba1
    exact readBatchProof_decodeBatchPinned pb hba1 hC
  · intro hp hC
    simp only [hpin, hp, Bool.false_eq_true, ↓reduceIte] at hba1
    obtain ⟨a, ha, hr, _⟩ := readBatchProof_decodeBatch pb hba1 hC
    exact ⟨a, ha, hr⟩

/-- info: 'WireBridge.verifyRootBytesWithFloor_decoders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRootBytesWithFloor_decoders

/-- info: 'WireBridge.readSystem_accepts_short_big_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms readSystem_accepts_short_big_const

/-- info: 'WireBridge.pinnedBatch_rejects_active_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedBatch_rejects_active_two

end WireBridge
