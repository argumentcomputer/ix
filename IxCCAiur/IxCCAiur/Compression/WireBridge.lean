import IxCCAiur.Compression.WireBridge.Decoders
import IxCCAiur.Compression.WireBridge.Differences
import IxCCAiur.Compression.WireBridge.ClaimsBound
import IxCCAiur.Compression.WireBridge.Compose
import IxCCAiur.Compression.WireBridge.ComposePolicy
import IxCCAiur.Compression.WireBridge.MmcsExt3
import IxCCAiur.Compression.WireBridge.FriFold
import IxCCAiur.Compression.WireBridge.Transcript
import IxCCAiur.Compression.WireBridge.Pins
import IxCCAiur.Compression.WireBridge.FixedActive
import IxCCAiur.Compression.WireBridge.Accumulator
import IxCCAiur.Compression.WireBridge.ShapeChecks
import IxCCAiur.Compression.WireBridge.OodLoop
import IxCCAiur.Compression.WireBridge.AcceptBatch
import IxCCAiur.Compression.WireBridge.PcsBridge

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

The MMCS openings (`WireBridge.MmcsPath`, `MmcsHash`, `MmcsOpening`, `MmcsExt3`): whatever the
mirror's `mmcsVerifyMulti` accepts, CertiFRI's certified check `Merkle.verifyOpenings` accepts with
some paths under the pinned verifier's hasher (`mmcsVerifyMulti_verifyOpenings`), so the mirror's
openings are bound to their commitment (`mmcsVerifyMulti_binding`); rows of cubic-extension
elements reduce to their base coordinates (`verifyOpenings_ext3`).

The FRI folds (`WireBridge.FriFold`): on canonical values the mirror's `friFold2`, `friFold4`,
`friFold8` are CertiFRI's `foldRow` and `foldRowMulti` at `domainPoint`, and a query's fold loop
`verifyQueryMulti` ends on `foldChainMulti` (`verifyQueryMulti_foldChainMulti`), checked against the
final polynomial by Horner's rule at the same point (`evalFinalPoly_eq_horner`,
`xFinal_eq_domainPoint`). The mirror folds by `2`, `4` or `8` only (`mirrorArity4Ok_eq`) and has no
check that a constant final polynomial's last reduced opening is zero (`mirrorConstFinalOk_eq`,
`certiFriConstOk_eq`).

Where the two verifiers differ, a concrete input shows it and a runnable check covers it:

* `WireBridge.Differences`: a key and a batch the mirror's decoders accept and CertiFRI's reject;
* `WireBridge.ClaimsBound`: CertiFRI bounds the claims of a shard (`preambleClaimsOk`), the
  mirror does not (`preambleCoveredOk_two_claims`);
* `WireBridge.MessagePolicy`: past the last node the mirror reads the constant `0`, CertiFRI no
  node (`lookupWidth_differs`); `Pinned.keyOk` excludes such keys (`argsIn_of_keyOk`).
* `WireBridge.MmcsOpening`: the mirror's MMCS check does not check row widths, and so cannot
  tell apart two splittings of one height's words among its matrices (`MPath_split`), which
  `Merkle.widthsMatch` does (`widthsMatch_split`); and its tree depth is its caller's `logMax`, not
  the tallest matrix (`leafHashAt_of_lt`; runnable check `depthOk`, `depthOk_iff`).

The out-of-domain checks (`WireBridge.OodEval`, `OodSel`, `OodAlg`, `OodLogup`, `OodCert`,
`OodGroups`, `Ood`, `OodLoop`): the mirror's constraint composition of a circuit is CertiFRI's fold
with `α` of the constraint values followed by the lookup constraint values
(`oodComposition_bridge`); the mirror adds one lookup at a time, CertiFRI one group at a time
(`logupConstraintValues_fold`), and the two last-row terms are the same element. So the mirror's
quotient identity gives CertiFRI's `circuitOk` (`circuitOk_bridge`), and an accepting `oodLoop`
gives `constraintsOk` (`constraintsOk_bridge`), for circuits whose operations read earlier nodes,
with a lookup group size at least `1` and a constraint degree at most `33`, up to which the
mirror's table of quotient chunks is CertiFRI's `nextPowerOfTwo` rule (`quotientDegreeOf_eq`).

The whole verifier (`WireBridge.Accept`, `AcceptCore`, `AcceptShard`, `AcceptBatch`):
`verifyBatchBytesPinned_of_obligations` concludes acceptance by `Pinned.verifyBatchBytesPinned`
from the root verifier's acceptance, under a key that `decodeKey` accepts and `Pinned.keyOk`
passes, given the claims bound `preambleClaimsOk`, the shape of the key's circuits, and
`BatchObligations`: the lengths of the challenger buffers, the sum of the residuals, and per shard
the alignment of the fixed rows (`PrepAligned`) and the conjuncts of `shardOkPinned` that read
the proof's shape and its opening proof (`shapeOk`, `zetaOk`, `pinningPointOk`, `tensorCapOk`, the
PCS check). The rest is proved: decoders, claims, batch policy and preamble checks
(`verifyBatchBytesPinned_of_root`), the transcript, the claimed values at `z₀`, the messages'
lookup sum, and per shard the header, the claims' lookup sum and the constraint checks
(`shardOkPinned_of_verifyShard`, `constraintsOk_of_verifyShard`).

The PCS check of a shard (`WireBridge.PcsBridge`): under `mirrorShapeOk` the profile folds by two
(`multiArity_eq_false`), so the check is `verifyClaimsFromTensor`, which is `widthsUniform`,
`Fri.shapeOk` and the checks of `verifyWithTensor` (`verifyClaimsFromTensor_of_parts`, `PcsRun`).
The conjuncts of `Fri.shapeOk` that read the parameters or the opening proof follow from the
mirror (`friShapeOk_of_mirror`, with the counts of `pcsFriVerify_counts`); those that read the
layout of the claims are the runnable check `claimsShapeOk`. `verifyBatchBytesPinned_of_checks`
is `verifyBatchBytesPinned_of_obligations` with `ShardChecks` (`shardMirrorShapeOk`,
`claimsShapeOk`, `PcsRun`) in place of the PCS obligation (`pcs_of_checks`).
-/

set_option autoImplicit false

namespace WireBridge

/-- info: 'WireBridge.verifyRootBytesWithFloor_decoders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRootBytesWithFloor_decoders

/-- info: 'WireBridge.readSystem_accepts_short_big_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms readSystem_accepts_short_big_const

/-- info: 'WireBridge.pinnedBatch_rejects_active_two' depends on axioms: [propext, Classical.choice] -/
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

/-- info: 'WireBridge.preambleCoveredOk_two_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms preambleCoveredOk_two_claims

/-- info: 'WireBridge.lookupWidth_differs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms lookupWidth_differs

/-! ### MMCS (`WireBridge.MmcsPath`, `MmcsHash`, `MmcsOpening`, `MmcsExt3`) -/

/-- info: 'WireBridge.v6MerkleCompress_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v6MerkleCompress_eq

/-- info: 'WireBridge.v6MerkleLeafHashChecked_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v6MerkleLeafHashChecked_eq

/-- info: 'WireBridge.mmcsVerifyMulti_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mmcsVerifyMulti_paths

/-- info: 'WireBridge.MPath_climb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MPath_climb

/-- info: 'WireBridge.mmcsVerifyMulti_verifyOpenings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mmcsVerifyMulti_verifyOpenings

/-- info: 'WireBridge.mmcsVerifyMulti_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mmcsVerifyMulti_binding

/-- info: 'WireBridge.verifyOpenings_ext3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyOpenings_ext3

/-- info: 'WireBridge.MPath_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MPath_split

/-- info: 'WireBridge.widthsMatch_split' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms widthsMatch_split

/-- info: 'WireBridge.leafHashAt_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leafHashAt_of_lt

/-- info: 'WireBridge.depthOk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms depthOk_iff

/-! ### FRI folding (`WireBridge.FriFold`) -/

/-- info: 'WireBridge.friFold2_eq_foldRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms friFold2_eq_foldRow

/-- info: 'WireBridge.friFold4_eq_foldRowMulti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms friFold4_eq_foldRowMulti

/-- info: 'WireBridge.friFold8_eq_foldRowMulti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms friFold8_eq_foldRowMulti

/-- info: 'WireBridge.evalFinalPoly_eq_horner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFinalPoly_eq_horner

/-- info: 'WireBridge.xFinal_eq_domainPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xFinal_eq_domainPoint

/-- info: 'WireBridge.verifyQueryMulti_foldChainMulti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyQueryMulti_foldChainMulti

/-- info: 'WireBridge.mirrorArity4Ok_eq' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms mirrorArity4Ok_eq

/-- info: 'WireBridge.readSystem_transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms readSystem_transcript

/-- info: 'WireBridge.pinnedFiatShamir_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedFiatShamir_bridge

/-- info: 'WireBridge.pinnedFiatShamir_of_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedFiatShamir_of_bytes

/-- info: 'WireBridge.shardFiatShamir_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shardFiatShamir_bridge

/-- info: 'WireBridge.pinsOk_bridge_preamble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinsOk_bridge_preamble

/-- info: 'WireBridge.pinningPointOk_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinningPointOk_bridge

/-- info: 'WireBridge.fixedActiveOk_of_verifyShards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedActiveOk_of_verifyShards

/-- info: 'WireBridge.claimsAcc_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms claimsAcc_bridge

/-- info: 'WireBridge.messagesAcc_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms messagesAcc_bridge

/-! ### Out-of-domain checks (`WireBridge.Ood*`) -/

/-- info: 'WireBridge.logupConstraintValues_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms logupConstraintValues_fold

/-- info: 'WireBridge.quotientDegreeOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quotientDegreeOf_eq

/-- info: 'WireBridge.oodComposition_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oodComposition_bridge

/-- info: 'WireBridge.circuitOk_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circuitOk_bridge

/-- info: 'WireBridge.constraintsOk_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constraintsOk_bridge

/-! ### The whole verifier (`WireBridge.Accept*`) -/

/-- info: 'WireBridge.verifyBatchBytesPinned_of_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinned_of_root

/-- info: 'WireBridge.constraintsOk_of_verifyShard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constraintsOk_of_verifyShard

/-- info: 'WireBridge.shardOkPinned_of_verifyShard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shardOkPinned_of_verifyShard

/-- info: 'WireBridge.verifyBatchPinned_of_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchPinned_of_root

/-- info: 'WireBridge.verifyBatchBytesPinned_of_obligations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinned_of_obligations

/-! ### The PCS check (`WireBridge.PcsBridge`) -/

/-- info: 'WireBridge.multiArity_eq_false' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms multiArity_eq_false

/-- info: 'WireBridge.verifyClaimsFromTensor_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyClaimsFromTensor_of_parts

/-- info: 'WireBridge.pcsFriVerify_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcsFriVerify_counts

/-- info: 'WireBridge.friShapeOk_of_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms friShapeOk_of_mirror

/-- info: 'WireBridge.pcs_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcs_of_checks

/-- info: 'WireBridge.verifyBatchBytesPinned_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinned_of_checks

end WireBridge
