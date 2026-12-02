import IxCCAiur.Compression.WireBridge.Decoders
import IxCCAiur.Compression.WireBridge.Differences
import IxCCAiur.Compression.WireBridge.ClaimsBound
import IxCCAiur.Compression.WireBridge.Compose
import IxCCAiur.Compression.WireBridge.ComposePolicy

/-! # The mirror's verifier against CertiFRI's (`WireBridge`)

`CompressWrapPure.verifyRootBytesWithFloor` decodes its three inputs with `StarkWire.readSystem`,
`readClaims` and `readBatchProof`; the pinned verifier `Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned`
(which `Ix.Cert.MultiStark.verifyBatchBytes` runs on every key with the stage-1 pinning flag)
decodes the same byte strings with CertiFRI's `decodeKey`, `Wire.decodeClaims` and
`decodeBatchPinned`. The byte strings are related by `ofBytes`: the mirror reads
`ofBytes b.data.toList` where the verifier reads the `ByteArray` `b`.

What the root verifier's acceptance gives about the pinned verifier, under a key `decodeKey`
accepts:

* the decoders agree (`verifyRootBytesWithFloor_decoders`, `WireBridge.Decoders`): the mirror's
  key is CertiFRI's key field by field, CertiFRI decodes the claims to the mirror's, and, for a
  batch that meets `BatchCanonical`, the batch to the mirror's;
* every accepted batch meets `BatchCanonical` (`verifyRootBytesWithFloor_canonical`,
  `WireBridge.Canonical`);
* for a key that passes `Pinned.keyOk`, the decoded preamble is within the row budgets of the
  key's Aiur profile (`verifyRootBytesWithFloor_pinned_decode_rowBudget`, `WireBridge.Compose`),
  and the decoded batch passes Ix's message policy and weighted-row bound
  (`verifyRootBytesWithFloor_pinned_policy`, `WireBridge.ComposePolicy`).

Where the two verifiers differ, a concrete input shows it and a runnable check covers it:

* `WireBridge.Differences`: a key and a batch the mirror's decoders accept and CertiFRI's reject;
* `WireBridge.ClaimsBound`: CertiFRI bounds the claims of a shard (`preambleClaimsOk`), the
  mirror does not (`preambleCoveredOk_two_claims`);
* `WireBridge.MessagePolicy`: past the last node the mirror reads the constant `0`, CertiFRI no
  node (`lookupWidth_differs`); `Pinned.keyOk` excludes such keys (`argsIn_of_keyOk`).
-/

set_option autoImplicit false

namespace WireBridge

/-- info: 'WireBridge.verifyRootBytesWithFloor_decoders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRootBytesWithFloor_decoders

/-- info: 'WireBridge.readSystem_accepts_short_big_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms readSystem_accepts_short_big_const

/-- info: 'WireBridge.pinnedBatch_rejects_active_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedBatch_rejects_active_two

/-- info: 'WireBridge.verifyRootBytesWithFloor_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRootBytesWithFloor_canonical

/-- info: 'WireBridge.verifyRootBytesWithFloor_pinned_decode_rowBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRootBytesWithFloor_pinned_decode_rowBudget

/-- info: 'WireBridge.verifyRootBytesWithFloor_pinned_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRootBytesWithFloor_pinned_policy

/-- info: 'WireBridge.preambleCoveredOk_two_claims' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms preambleCoveredOk_two_claims

/-- info: 'WireBridge.lookupWidth_differs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms lookupWidth_differs

end WireBridge
