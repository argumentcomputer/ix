import IxCCAiur.Compression.VerifierEntries

/-!
# Compilable aggregation range-leaf source

The two public arguments are the allowed-blob digest and output-claim digest. The
private streams are the allowed blob (3,0), shape (6,0), IxVM key (1,0), output
preimage (2,2), batch preamble (0,0) and local shard-proof vector (0,1).
-/

open scoped Ix.Circuit
open StarkWire AggregatePure

namespace AggrStreamEntry

@[circuit_inline] def rangeHint : ByteList → Bool
  | .cons b .nil => b == 10
  | _ => false

theorem rangeHint_iff (hint : ByteList) : rangeHint hint = true ↔ hint = .cons 10 .nil := by
  cases hint with
  | nil => decide
  | cons b tail =>
    cases tail with
    | nil => simp [rangeHint]
    | cons => simp [rangeHint]

/-- Shape 10 reads no child proof, preimage table or Merkle path table. -/
@[circuit_inline] def rangeWitness (allowed vk output preamble shards : ByteList) : AggrStepWitness :=
  { emptyStepWitness with
    allowedBytes := allowed
    shape := 10
    rangeVkBytes := vk
    outputBytes := output
    rangePreambleBytes := preamble
    rangeShardProofsBytes := shards }

@[circuit_inline] def rangeStreamsFit (allowed vk output preamble shards : ByteList) : Bool :=
  VerifierEntries.streamFits allowed VerifierEntries.streamLimit &&
    VerifierEntries.streamFits output VerifierEntries.streamLimit &&
    VerifierEntries.streamsFit vk preamble shards

/-- Only the range-leaf branch enters the compiled program. The key, output,
batch preamble, and every local proof pass the existing readers and verifier. -/
@[circuit_noinline] def verifyRangeLeaf (allowedDigest outClaimDigest : Digest32Words)
    (allowed hint vk output preamble shards : ByteList) : Nat :=
  if rangeHint hint && rangeStreamsFit allowed vk output preamble shards then
    let pa := parseAllowedBlob allowedDigest allowed
    if pa.ok == 0 then 0 else
      verifyShapeRangeLeaf 1 pa.val outClaimDigest (rangeWitness allowed vk output preamble shards)
  else 0


end AggrStreamEntry
