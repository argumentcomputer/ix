import IxCCAiur.Compression.AggrEnvelope

/-!
# Specialized Aggregation Pair-Merge Entry Sources

Provides dedicated single-shape entrypoints for the eight hot pair-merge shapes:
- **Flat canonical pair merges** (`verifyPairFlat`, shapes `2..5`): eliminates the 15 other shapes
  and all 8 unused witness streams (`extraPreimage0..2`, `structuralPaths`, `rangeVkBytes`,
  `rangePreambleBytes`, `rangeShardProofsBytes`).
- **Structural Merkle pair merges** (`verifyPairTree`, shapes `6..9`): eliminates the 15 other
  shapes, the three flat subject-tree streams (`left/right/outSubjTreeBytes`), and all range/extra
  streams, decoding only the v1 counted structural path table (`pathsBytes`).

Every entrypoint takes two public digests (`allowedDigest`, `outClaimDigest`) and pure `ByteList`
private streams, matching the exact ABI conventions of `AggrStreamEntry` and `AggrWrapEntry`.
-/

open scoped Ix.Circuit
open StarkWire AggregatePure

namespace AggrPairEntry

/-- Shape tag `2..5` for flat canonical pair merges indexed by `(leftKind, rightKind) ∈ {0, 1}²`. -/
@[circuit_inline] def pairFlatShape (leftKind rightKind : Nat) : Nat :=
  2 + 2 * leftKind + rightKind

/-- Shape tag `6..9` for structural Merkle pair merges indexed by `(leftKind, rightKind) ∈ {0, 1}²`. -/
@[circuit_inline] def pairTreeShape (leftKind rightKind : Nat) : Nat :=
  6 + 2 * leftKind + rightKind

@[circuit_inline] def kindOk (k : Nat) : Bool :=
  k == 0 || k == 1

@[circuit_inline] def hintIs (shape : Nat) : ByteList → Bool
  | .cons tag .nil => tag == shape
  | _ => false

theorem hintIs_iff (shape : Nat) (hint : ByteList) :
    hintIs shape hint = true ↔ hint = .cons shape .nil := by
  cases hint with
  | nil => simp [hintIs]
  | cons b tail =>
    cases tail with
    | nil => simp [hintIs]
    | cons => simp [hintIs]

/-- Streams required by `VerifierEntries.aggrStreamsFit` plus the allowed blob. -/
@[circuit_inline] def pairStreamsFit
    (allowed key0 claims0 proof0 key1 claims1 proof1 : ByteList) : Bool :=
  VerifierEntries.streamFits allowed VerifierEntries.streamLimit &&
    VerifierEntries.streamsFit key0 claims0 proof0 &&
    VerifierEntries.streamsFit key1 claims1 proof1

/-- Decode a v1 counted structural path table (`readLength` + strictly ordered `readPaths`)
with exact exhaustion and 40-bit stream length check. -/
@[circuit_noinline] def decodePaths (pathsBytes : ByteList) : Option PathTable :=
  if VerifierEntries.streamFits pathsBytes VerifierEntries.streamLimit then
    let count := AggrEnvelope.readLength pathsBytes
    if count.ok != 1 then none
    else
      match AggrEnvelope.readPaths count.val .none count.rest with
      | .ok paths .nil => some paths
      | _ => none
  else none

/-- Witness record for a flat canonical pair merge (shapes `2..5`). Unused extra, structural-path,
and range streams remain empty. -/
@[circuit_inline] def pairFlatWitness (leftKind rightKind : Nat)
    (allowed key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      subjL subjR subjOut asmL asmR asmOut axL axR axOut : ByteList) : AggrStepWitness :=
  { emptyStepWitness with
    allowedBytes := allowed
    shape := pairFlatShape leftKind rightKind
    child0 := { vkBytes := key0, claimsBytes := claims0, proofBytes := proof0 }
    child1 := { vkBytes := key1, claimsBytes := claims1, proofBytes := proof1 }
    child0Preimage := pre0
    child1Preimage := pre1
    outputBytes := output
    leftSubjTreeBytes := subjL
    rightSubjTreeBytes := subjR
    outSubjTreeBytes := subjOut
    leftAsmTreeBytes := asmL
    rightAsmTreeBytes := asmR
    outAsmTreeBytes := asmOut
    leftAxTreeBytes := axL
    rightAxTreeBytes := axR
    outAxTreeBytes := axOut }

/-- Witness record for a structural Merkle pair merge (shapes `6..9`). Unused flat subject-tree,
extra, and range streams remain empty. -/
@[circuit_inline] def pairTreeWitness (leftKind rightKind : Nat)
    (allowed key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      asmL asmR asmOut axL axR axOut : ByteList) (paths : PathTable) : AggrStepWitness :=
  { emptyStepWitness with
    allowedBytes := allowed
    shape := pairTreeShape leftKind rightKind
    child0 := { vkBytes := key0, claimsBytes := claims0, proofBytes := proof0 }
    child1 := { vkBytes := key1, claimsBytes := claims1, proofBytes := proof1 }
    child0Preimage := pre0
    child1Preimage := pre1
    outputBytes := output
    leftAsmTreeBytes := asmL
    rightAsmTreeBytes := asmR
    outAsmTreeBytes := asmOut
    leftAxTreeBytes := axL
    rightAxTreeBytes := axR
    outAxTreeBytes := axOut
    structuralPaths := paths }

/-- Specialized flat canonical pair merge verifier (shapes `2..5`, production security floor). -/
@[circuit_inline] def verifyPairFlat (leftKind rightKind : Nat)
    (ad od : Digest32Words)
    (allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      subjL subjR subjOut asmL asmR asmOut axL axR axOut : ByteList) : Nat :=
  if kindOk leftKind && kindOk rightKind &&
      hintIs (pairFlatShape leftKind rightKind) hint &&
      pairStreamsFit allowed key0 claims0 proof0 key1 claims1 proof1 then
    let pa := parseAllowedBlob ad allowed
    if pa.ok == 0 then 0 else
      verifyShapePairFlat 1 leftKind rightKind pa.val ad od
        (pairFlatWitness leftKind rightKind allowed key0 claims0 proof0 key1 claims1 proof1
          pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut)
  else 0

/-- Specialized structural Merkle pair merge verifier (shapes `6..9`, production security floor). -/
@[circuit_inline] def verifyPairTree (leftKind rightKind : Nat)
    (ad od : Digest32Words)
    (allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      asmL asmR asmOut axL axR axOut pathsBytes : ByteList) : Nat :=
  if kindOk leftKind && kindOk rightKind &&
      hintIs (pairTreeShape leftKind rightKind) hint &&
      pairStreamsFit allowed key0 claims0 proof0 key1 claims1 proof1 then
    match decodePaths pathsBytes with
    | none => 0
    | some paths =>
      let pa := parseAllowedBlob ad allowed
      if pa.ok == 0 then 0 else
        verifyShapePairStructural 1 leftKind rightKind pa.val ad od
          (pairTreeWitness leftKind rightKind allowed key0 claims0 proof0 key1 claims1 proof1
            pre0 pre1 output asmL asmR asmOut axL axR axOut paths)
  else 0

/-! ### Concrete Single-Shape Entrypoints (Shapes `2..9`) -/

@[circuit_noinline] def verifyPairFlatIxvmIxvm (ad od : Digest32Words)
    (allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      subjL subjR subjOut asmL asmR asmOut axL axR axOut : ByteList) : Nat :=
  verifyPairFlat 0 0 ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
    pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut

@[circuit_noinline] def verifyPairFlatIxvmAggr (ad od : Digest32Words)
    (allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      subjL subjR subjOut asmL asmR asmOut axL axR axOut : ByteList) : Nat :=
  verifyPairFlat 0 1 ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
    pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut

@[circuit_noinline] def verifyPairFlatAggrIxvm (ad od : Digest32Words)
    (allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      subjL subjR subjOut asmL asmR asmOut axL axR axOut : ByteList) : Nat :=
  verifyPairFlat 1 0 ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
    pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut

@[circuit_noinline] def verifyPairFlatAggrAggr (ad od : Digest32Words)
    (allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      subjL subjR subjOut asmL asmR asmOut axL axR axOut : ByteList) : Nat :=
  verifyPairFlat 1 1 ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
    pre0 pre1 output subjL subjR subjOut asmL asmR asmOut axL axR axOut

@[circuit_noinline] def verifyPairTreeIxvmIxvm (ad od : Digest32Words)
    (allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      asmL asmR asmOut axL axR axOut pathsBytes : ByteList) : Nat :=
  verifyPairTree 0 0 ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
    pre0 pre1 output asmL asmR asmOut axL axR axOut pathsBytes

@[circuit_noinline] def verifyPairTreeIxvmAggr (ad od : Digest32Words)
    (allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      asmL asmR asmOut axL axR axOut pathsBytes : ByteList) : Nat :=
  verifyPairTree 0 1 ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
    pre0 pre1 output asmL asmR asmOut axL axR axOut pathsBytes

@[circuit_noinline] def verifyPairTreeAggrIxvm (ad od : Digest32Words)
    (allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      asmL asmR asmOut axL axR axOut pathsBytes : ByteList) : Nat :=
  verifyPairTree 1 0 ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
    pre0 pre1 output asmL asmR asmOut axL axR axOut pathsBytes

@[circuit_noinline] def verifyPairTreeAggrAggr (ad od : Digest32Words)
    (allowed hint key0 claims0 proof0 key1 claims1 proof1 pre0 pre1 output
      asmL asmR asmOut axL axR axOut pathsBytes : ByteList) : Nat :=
  verifyPairTree 1 1 ad od allowed hint key0 claims0 proof0 key1 claims1 proof1
    pre0 pre1 output asmL asmR asmOut axL axR axOut pathsBytes

/-! ### Positive and Negative `#guard` Regression Controls -/

private def u64LenLE (n : Nat) : ByteList :=
  u64BytesOnto (u64BytesOfU32 n) .nil

private def mkTestAddr (b0 : Nat) : DigestBytes :=
  { d0 := { b0 := b0 % 256, b1 := 0, b2 := 0, b3 := 0, b4 := 0, b5 := 0, b6 := 0, b7 := 0 }
    d1 := u64Zero, d2 := u64Zero, d3 := u64Zero }

private def emptyPathsBytes : ByteList := u64LenLE 0

private def onePathBytes : ByteList :=
  byteListAppend (u64LenLE 1)
    (digestBytesOnto (mkTestAddr 3)
      (byteListAppend (u64LenLE 1) (.cons 1 .nil)))

private def twoSortedPathsBytes : ByteList :=
  byteListAppend (u64LenLE 2)
    (digestBytesOnto (mkTestAddr 1)
      (byteListAppend (u64LenLE 1)
        (.cons 1 (digestBytesOnto (mkTestAddr 2)
          (byteListAppend (u64LenLE 1) (.cons 1 .nil))))))

private def twoUnsortedPathsBytes : ByteList :=
  byteListAppend (u64LenLE 2)
    (digestBytesOnto (mkTestAddr 2)
      (byteListAppend (u64LenLE 1)
        (.cons 1 (digestBytesOnto (mkTestAddr 1)
          (byteListAppend (u64LenLE 1) (.cons 1 .nil))))))

-- Shape tag mapping and hint checks (positive and negative)
#guard pairFlatShape 0 0 == 2 && pairFlatShape 0 1 == 3 &&
       pairFlatShape 1 0 == 4 && pairFlatShape 1 1 == 5
#guard pairTreeShape 0 0 == 6 && pairTreeShape 0 1 == 7 &&
       pairTreeShape 1 0 == 8 && pairTreeShape 1 1 == 9
#guard hintIs 2 (.cons 2 .nil) == true
#guard hintIs 2 (.cons 3 .nil) == false
#guard hintIs 2 .nil == false
#guard hintIs 2 (.cons 2 (.cons 0 .nil)) == false
#guard hintIs 9 (.cons 9 .nil) == true
#guard hintIs 9 (.cons 5 .nil) == false

-- Structural path table decoding (positive and negative)
#guard (decodePaths emptyPathsBytes).isSome == true
#guard (decodePaths onePathBytes).isSome == true
#guard (decodePaths twoSortedPathsBytes).isSome == true
#guard (decodePaths twoUnsortedPathsBytes).isNone == true
#guard (decodePaths (byteListAppend emptyPathsBytes (.cons 0 .nil))).isNone == true
#guard (decodePaths .nil).isNone == true

-- Entrypoint rejection controls (wrong shape hint, bad allowed blob, unsorted paths)
private def zeroDigest32 : Digest32Words :=
  { w0 := 0, w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0 }

#guard verifyPairFlatIxvmIxvm zeroDigest32 zeroDigest32
  .nil (.cons 3 .nil) .nil .nil .nil .nil .nil .nil .nil .nil .nil
  .nil .nil .nil .nil .nil .nil .nil .nil .nil == 0
#guard verifyPairFlatAggrAggr zeroDigest32 zeroDigest32
  .nil (.cons 5 .nil) .nil .nil .nil .nil .nil .nil .nil .nil .nil
  .nil .nil .nil .nil .nil .nil .nil .nil .nil == 0
#guard verifyPairTreeIxvmIxvm zeroDigest32 zeroDigest32
  .nil (.cons 6 .nil) .nil .nil .nil .nil .nil .nil .nil .nil .nil
  .nil .nil .nil .nil .nil .nil twoUnsortedPathsBytes == 0
#guard verifyPairTreeAggrAggr zeroDigest32 zeroDigest32
  .nil (.cons 9 .nil) .nil .nil .nil .nil .nil .nil .nil .nil .nil
  .nil .nil .nil .nil .nil .nil emptyPathsBytes == 0

end AggrPairEntry
