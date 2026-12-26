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
with exact exhaustion. -/
@[circuit_noinline] def decodePaths (pathsBytes : ByteList) : Option PathTable :=
  let count := AggrEnvelope.readLength pathsBytes
  if count.ok != 1 then none
  else
    match AggrEnvelope.readPaths count.val .none count.rest with
    | .ok paths .nil => some paths
    | _ => none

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
      hintIs (pairFlatShape leftKind rightKind) hint then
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
      hintIs (pairTreeShape leftKind rightKind) hint then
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

end AggrPairEntry
