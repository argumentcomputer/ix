import IxCCAiur.Compression.AggrEnvelopeSound

namespace IxCCAiur.Examples.AggrEnvelope

open StarkWire AggregatePure _root_.AggrEnvelope

private def one (n : Nat) : ByteList := .cons n .nil
private def addr (b : Nat) : DigestBytes :=
  { dummyDigestBytes with d0 := { dummyDigestBytes.d0 with b0 := b } }

private def choices (lo hi : Nat) : PathTable :=
  .cons ⟨addr lo, one 0⟩ (.cons ⟨addr hi, one 1⟩ .nil)

private def witness (shape : Nat) : AggrStepWitness :=
  { allowedBytes := one 1, shape, auxKind0 := 2, auxKind1 := 3
    child0 := ⟨one 4, one 5, one 6⟩, child1 := ⟨one 7, one 8, one 9⟩
    outputBytes := one 10, child0Preimage := one 11, child1Preimage := one 12
    extraPreimage0 := one 13, extraPreimage1 := one 14, extraPreimage2 := one 15
    leftSubjTreeBytes := one 16, rightSubjTreeBytes := one 17, outSubjTreeBytes := one 18
    leftAsmTreeBytes := one 19, rightAsmTreeBytes := one 20, outAsmTreeBytes := one 21
    leftAxTreeBytes := one 22, rightAxTreeBytes := one 23, outAxTreeBytes := one 24
    structuralPaths := choices 25 26
    rangeVkBytes := one 27, rangePreambleBytes := one 28, rangeShardProofsBytes := one 29 }

#guard (List.range 19).all fun shape => decode (encode (witness shape)) == some (witness shape)
#guard (decode (encode (witness 19))).isNone
#guard (decode (encode {(witness 1) with structuralPaths := choices 2 2})).isNone
#guard (decode (encode {(witness 1) with structuralPaths := choices 2 1})).isNone
#guard (decode (encode {(witness 1) with structuralPaths := .cons ⟨addr 3, .nil⟩ .nil})).isNone
#guard (decode (encode {(witness 1) with outAxTreeBytes := one 256})).isNone
#guard (decode (byteListAppend (encode (witness 1)) (one 0))).isNone
#guard (readLength (lengthOnto (2^40 - 1) .nil)).val == 2^40 - 1
#guard (readLength (lengthOnto (2^40) .nil)).ok == 0

end IxCCAiur.Examples.AggrEnvelope
