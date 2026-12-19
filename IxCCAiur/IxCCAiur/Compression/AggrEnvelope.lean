import IxCCAiur.Compression.VerifierEntries

/-!
# Single-stream private witness for a full aggregation step

Version 1 carries the shape and two selectors, 25 length-prefixed byte streams,
then a counted table of structural path choices. Lengths are little-endian UInt64
with the high three bytes zero. Path addresses are ordered by their 32 wire bytes.
-/

open scoped Ix.Circuit
open StarkWire AggregatePure

namespace AggrEnvelope

inductive Payload where
  | bad
  | ok (bytes rest : ByteList)

inductive Fields where
  | bad
  | ok (values : List ByteList) (rest : ByteList)

inductive Paths where
  | bad
  | ok (values : PathTable) (rest : ByteList)

/-- Reading a 40-bit length never constructs an out-of-range field intermediate. -/
@[circuit_noinline]
def readLength : ByteList → ParseNat
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons 0 (.cons 0 (.cons 0 rest))))))) =>
    if b0 < 256 && b1 < 256 && b2 < 256 && b3 < 256 && b4 < 256 then
      { ok := 1, val := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 + 4294967296 * b4, rest }
    else { ok := 0, val := 0, rest := .nil }
  | _ => { ok := 0, val := 0, rest := .nil }

@[circuit_noinline]
def takePayload : Nat → ByteList → Payload
  | 0, input => .ok .nil input
  | _ + 1, .nil => .bad
  | n + 1, .cons b input =>
    if b < 256 then
      match takePayload n input with
      | .ok bytes rest => .ok (.cons b bytes) rest
      | .bad => .bad
    else .bad
termination_by structural n => n

@[circuit_noinline]
def readPayload (input : ByteList) : Payload :=
  let len := readLength input
  if len.ok == 1 then takePayload len.val len.rest else .bad

@[circuit_noinline]
def readFields : Nat → ByteList → Fields
  | 0, input => .ok [] input
  | n + 1, input =>
    match readPayload input with
    | .bad => .bad
    | .ok head next =>
      match readFields n next with
      | .bad => .bad
      | .ok fields rest => .ok (head :: fields) rest
termination_by structural n => n

@[circuit_noinline]
def readPaths : Nat → OptAddr → ByteList → Paths
  | 0, _, input => .ok .nil input
  | n + 1, previous, input =>
    let candidate := readDigest input
    if candidate.ok != 1 then .bad
    else
      let ordered := match previous with
        | .none => true
        | .some a => aggrAddressOrder a candidate.val == 0
      if !ordered then .bad
      else
        match readPayload candidate.rest with
        | .bad | .ok .nil _ => .bad
        | .ok (.cons b bs) next =>
          match readPaths n (.some candidate.val) next with
          | .bad => .bad
          | .ok paths rest => .ok (.cons ⟨candidate.val, .cons b bs⟩ paths) rest
termination_by structural n => n

private def assemble (shape aux0 aux1 : Nat) (paths : PathTable) :
    List ByteList → Option AggrStepWitness
  | [allowed, key0, claims0, proof0, key1, claims1, proof1, output,
      pre0, pre1, extra0, extra1, extra2, subjL, subjR, subjOut, asmL, asmR, asmOut,
      axL, axR, axOut, rangeKey, rangePre, rangeProofs] =>
    some { allowedBytes := allowed, shape, auxKind0 := aux0, auxKind1 := aux1
           child0 := ⟨key0, claims0, proof0⟩, child1 := ⟨key1, claims1, proof1⟩
           outputBytes := output, child0Preimage := pre0, child1Preimage := pre1
           extraPreimage0 := extra0, extraPreimage1 := extra1, extraPreimage2 := extra2
           leftSubjTreeBytes := subjL, rightSubjTreeBytes := subjR, outSubjTreeBytes := subjOut
           leftAsmTreeBytes := asmL, rightAsmTreeBytes := asmR, outAsmTreeBytes := asmOut
           leftAxTreeBytes := axL, rightAxTreeBytes := axR, outAxTreeBytes := axOut
           structuralPaths := paths, rangeVkBytes := rangeKey, rangePreambleBytes := rangePre
           rangeShardProofsBytes := rangeProofs }
  | _ => none

@[circuit_noinline]
private def decodeBody : ByteList → Option AggrStepWitness
  | .cons 1 (.cons shape (.cons aux0 (.cons aux1 rest))) =>
    if shape ≥ 19 || aux0 ≥ 256 || aux1 ≥ 256 then none
    else
      match readFields 25 rest with
      | .bad => none
      | .ok fields pathData =>
        let count := readLength pathData
        if count.ok != 1 then none
        else
          match readPaths count.val .none count.rest with
          | .ok paths .nil => assemble shape aux0 aux1 paths fields
          | _ => none
  | _ => none

/-- The private stream and each length prefix fit in 40 bits. -/
@[circuit_noinline]
def decode (input : ByteList) : Option AggrStepWitness :=
  if VerifierEntries.streamFits input VerifierEntries.streamLimit then decodeBody input else none

/-- The private field order of the v1 record, independent of the selected aggregation shape. -/
def fieldsOf (w : AggrStepWitness) : List ByteList :=
  [w.allowedBytes, w.child0.vkBytes, w.child0.claimsBytes, w.child0.proofBytes,
   w.child1.vkBytes, w.child1.claimsBytes, w.child1.proofBytes, w.outputBytes,
   w.child0Preimage, w.child1Preimage, w.extraPreimage0, w.extraPreimage1, w.extraPreimage2,
   w.leftSubjTreeBytes, w.rightSubjTreeBytes, w.outSubjTreeBytes,
   w.leftAsmTreeBytes, w.rightAsmTreeBytes, w.outAsmTreeBytes,
   w.leftAxTreeBytes, w.rightAxTreeBytes, w.outAxTreeBytes,
   w.rangeVkBytes, w.rangePreambleBytes, w.rangeShardProofsBytes]

theorem decode_of_sections (w : AggrStepWitness) (input paths : ByteList)
    (cap : VerifierEntries.streamFits (.cons 1 (.cons w.shape (.cons w.auxKind0 (.cons w.auxKind1 input))))
      VerifierEntries.streamLimit = true)
    (shape : w.shape < 19) (aux0 : w.auxKind0 < 256) (aux1 : w.auxKind1 < 256)
    (fields : readFields 25 input = .ok (fieldsOf w) paths) (count : (readLength paths).ok = 1)
    (choices : readPaths (readLength paths).val .none (readLength paths).rest = .ok w.structuralPaths .nil) :
    decode (.cons 1 (.cons w.shape (.cons w.auxKind0 (.cons w.auxKind1 input)))) = some w := by
  simp [decode, cap, decodeBody, Nat.not_le_of_gt shape, Nat.not_le_of_gt aux0, Nat.not_le_of_gt aux1,
    fields, count, choices, fieldsOf, assemble]

@[circuit_noinline]
def verify (allowedDigest outClaimDigest : Digest32Words) (input : ByteList) : Nat :=
  match decode input with
  | none => 0
  | some w => VerifierEntries.verifyAggregation allowedDigest outClaimDigest w

theorem verify_accepts (a c : Digest32Words) (input : ByteList) :
    verify a c input = 1 ↔ ∃ w, decode input = some w ∧ VerifierEntries.aggrStreamsFit w = true ∧
      verifyAggregateStep a c w = 1 := by
  cases h : decode input with
  | none => simp [verify, h]
  | some w => simp [verify, h, VerifierEntries.verifyAggregation_accepts]

end AggrEnvelope
