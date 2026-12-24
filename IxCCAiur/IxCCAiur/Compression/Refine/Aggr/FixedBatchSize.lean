import IxCCAiur.Compression.Refine.Aggr.FixedDispatch

/-! # The fixed batch reader's byte cursor and its canonical encoding

The consumed length is calculated independently by the source reader and
the mirror serializer. Here they agree as naturals, before the cursor is
cast to the field. An exact stream limit can therefore be checked on the
decoded batch before materializing its proof bytes.
-/

set_option autoImplicit false

namespace Refine.Aggr.FixedBatch

open StarkWire Refine.ProofDes

private theorem wordSize (x : U64Bytes) (t : ByteList) :
    byteListLen (u64BytesOnto x t) = 8 + byteListLen t := by
  simp only [u64BytesOnto, byteListLen]
  omega

private theorem countSize (n : Nat) (t : ByteList) :
    byteListLen (encodeCountOnto n t) = 8 + byteListLen t :=
  wordSize _ _

private theorem sizeU8VecBody (xs : NatList) (t : ByteList) :
    byteListLen (encodeU8VecBodyOnto xs t) =
      sumSz (fun _ => 1) (NatList.toL xs) + byteListLen t := by
  induction xs with
  | nil => simp [encodeU8VecBodyOnto, NatList.toL, sumSz]
  | cons x xs ih =>
    simp only [encodeU8VecBodyOnto, NatList.toL, byteListLen, ih, sumSz,
      List.map_cons, List.sum_cons] at *
    omega

private theorem sizeU8Vec (xs : NatList) (t : ByteList) :
    byteListLen (encodeU8VecOnto xs t) = szU8s xs + byteListLen t := by
  rw [encodeU8VecOnto, countSize, sizeU8VecBody, szU8s, Nat.add_assoc]

private theorem sizeDigestVecBody (xs : DigestBytesList) (t : ByteList) :
    byteListLen (encodeDigestVecBodyOnto xs t) =
      sumSz (fun _ => 32) (digestsL xs) + byteListLen t := by
  induction xs with
  | nil => simp [encodeDigestVecBodyOnto, digestsL, sumSz]
  | cons x xs ih =>
    simp only [encodeDigestVecBodyOnto, digestsL, digestBytesOnto, wordSize, ih, sumSz,
      List.map_cons, List.sum_cons] at *
    omega

private theorem sizeDigestVec (xs : DigestBytesList) (t : ByteList) :
    byteListLen (encodeDigestVecOnto xs t) = szDigests xs + byteListLen t := by
  rw [encodeDigestVecOnto, countSize, sizeDigestVecBody, szDigests, Nat.add_assoc]

private theorem sizeCapVecBody (xs : MerkleCapList) (t : ByteList) :
    byteListLen (encodeCapVecBodyOnto xs t) =
      sumSz (szDigests) (capsL xs) + byteListLen t := by
  induction xs with
  | nil => simp [encodeCapVecBodyOnto, capsL, sumSz]
  | cons x xs ih =>
    simp only [encodeCapVecBodyOnto, capsL, sizeDigestVec, ih, sumSz,
      List.map_cons, List.sum_cons] at *
    omega

private theorem sizeCapVec (xs : MerkleCapList) (t : ByteList) :
    byteListLen (encodeCapVecOnto xs t) = szCaps xs + byteListLen t := by
  rw [encodeCapVecOnto, countSize, sizeCapVecBody, szCaps, Nat.add_assoc]

private theorem sizeExtVecBody (xs : ExtGlList) (t : ByteList) :
    byteListLen (encodeExtVecBodyOnto xs t) =
      sumSz (fun _ => 24) (extsL xs) + byteListLen t := by
  induction xs with
  | nil => simp [encodeExtVecBodyOnto, extsL, sumSz]
  | cons x xs ih =>
    simp only [encodeExtVecBodyOnto, extsL, encodeExtGlOnto, wordSize, ih, sumSz,
      List.map_cons, List.sum_cons] at *
    omega

private theorem sizeExtVec (xs : ExtGlList) (t : ByteList) :
    byteListLen (encodeExtVecOnto xs t) = szExts xs + byteListLen t := by
  rw [encodeExtVecOnto, countSize, sizeExtVecBody, szExts, Nat.add_assoc]

private theorem sizeExtVecVecBody (xs : ExtGlListList) (t : ByteList) :
    byteListLen (encodeExtVecVecBodyOnto xs t) =
      sumSz (szExts) (extssL xs) + byteListLen t := by
  induction xs with
  | nil => simp [encodeExtVecVecBodyOnto, extssL, sumSz]
  | cons x xs ih =>
    simp only [encodeExtVecVecBodyOnto, extssL, sizeExtVec, ih, sumSz,
      List.map_cons, List.sum_cons] at *
    omega

private theorem sizeExtVecVec (xs : ExtGlListList) (t : ByteList) :
    byteListLen (encodeExtVecVecOnto xs t) = szExtss xs + byteListLen t := by
  rw [encodeExtVecVecOnto, countSize, sizeExtVecVecBody, szExtss, Nat.add_assoc]

private theorem sizeOpenedRoundBody (xs : OpenedRound) (t : ByteList) :
    byteListLen (encodeOpenedRoundBodyOnto xs t) =
      sumSz (szExtss) (roundL xs) + byteListLen t := by
  induction xs with
  | nil => simp [encodeOpenedRoundBodyOnto, roundL, sumSz]
  | cons x xs ih =>
    simp only [encodeOpenedRoundBodyOnto, roundL, sizeExtVecVec, ih, sumSz,
      List.map_cons, List.sum_cons] at *
    omega

private theorem sizeOpenedRound (xs : OpenedRound) (t : ByteList) :
    byteListLen (encodeOpenedRoundOnto xs t) = szRound xs + byteListLen t := by
  rw [encodeOpenedRoundOnto, countSize, sizeOpenedRoundBody, szRound, Nat.add_assoc]

private theorem sizeWordBody (xs : U64List) (t : ByteList) :
    byteListLen (u64ListOnto xs t) =
      sumSz (fun _ => 8) (U64List.toL xs) + byteListLen t := by
  induction xs with
  | nil => simp [u64ListOnto, U64List.toL, sumSz]
  | cons x xs ih =>
    simp only [u64ListOnto, U64List.toL, wordSize, ih, sumSz,
      List.map_cons, List.sum_cons] at *
    omega

private theorem sizeWord (xs : U64List) (t : ByteList) :
    byteListLen (encodeU64ListWithLenOnto xs t) = szWords xs + byteListLen t := by
  rw [encodeU64ListWithLenOnto, countSize, sizeWordBody, szWords, Nat.add_assoc]

private theorem sizeWordsBody (xs : U64ListList) (t : ByteList) :
    byteListLen (encodeClaimsBodyOnto xs t) =
      sumSz (szWords) (U64ListList.toL xs) + byteListLen t := by
  induction xs with
  | nil => simp [encodeClaimsBodyOnto, U64ListList.toL, sumSz]
  | cons x xs ih =>
    simp only [encodeClaimsBodyOnto, U64ListList.toL, sizeWord, ih, sumSz,
      List.map_cons, List.sum_cons] at *
    omega

private theorem sizeWords (xs : U64ListList) (t : ByteList) :
    byteListLen (encodeU64ListListOnto xs t) = szWordss xs + byteListLen t := by
  rw [encodeU64ListListOnto, countSize, sizeWordsBody, szWordss, Nat.add_assoc]

private theorem sizeU64List3Body (xs : U64List3) (t : ByteList) :
    byteListLen (encodeU64List3BodyOnto xs t) =
      sumSz (szWordss) (u64sssL xs) + byteListLen t := by
  induction xs with
  | nil => simp [encodeU64List3BodyOnto, u64sssL, sumSz]
  | cons x xs ih =>
    simp only [encodeU64List3BodyOnto, u64sssL, sizeWords, ih, sumSz,
      List.map_cons, List.sum_cons] at *
    omega

private theorem sizeU64List3 (xs : U64List3) (t : ByteList) :
    byteListLen (encodeU64List3Onto xs t) = szWords3 xs + byteListLen t := by
  rw [encodeU64List3Onto, countSize, sizeU64List3Body, szWords3, Nat.add_assoc]

private theorem sizeBatchOpeningsBody (xs : BatchMultiOpeningList) (t : ByteList) :
    byteListLen (encodeBatchOpeningsBodyOnto xs t) =
      sumSz (szOpening) (openingsL xs) + byteListLen t := by
  induction xs with
  | nil => simp [encodeBatchOpeningsBodyOnto, openingsL, sumSz]
  | cons x xs ih =>
    simp only [encodeBatchOpeningsBodyOnto, openingsL, szOpening, sizeU64List3, sizeDigestVec, ih, sumSz,
      List.map_cons, List.sum_cons] at *
    omega

private theorem sizeBatchOpenings (xs : BatchMultiOpeningList) (t : ByteList) :
    byteListLen (encodeBatchOpeningsOnto xs t) = szOpenings xs + byteListLen t := by
  rw [encodeBatchOpeningsOnto, countSize, sizeBatchOpeningsBody, szOpenings, Nat.add_assoc]

private theorem sizeCommitStepsBody (xs : CommitPhaseMultiStepList) (t : ByteList) :
    byteListLen (encodeCommitStepsBodyOnto xs t) =
      sumSz (szStep) (stepsL xs) + byteListLen t := by
  induction xs with
  | nil => simp [encodeCommitStepsBodyOnto, stepsL, sumSz]
  | cons x xs ih =>
    simp only [encodeCommitStepsBodyOnto, stepsL, szStep, byteListLen, sizeExtVecVec, sizeDigestVec, ih, sumSz,
      List.map_cons, List.sum_cons] at *
    omega

private theorem sizeCommitSteps (xs : CommitPhaseMultiStepList) (t : ByteList) :
    byteListLen (encodeCommitStepsOnto xs t) = szSteps xs + byteListLen t := by
  rw [encodeCommitStepsOnto, countSize, sizeCommitStepsBody, szSteps, Nat.add_assoc]

private theorem sizeFri (p : FriProof) (t : ByteList) :
    byteListLen (encodeFriProofOnto p t) = szFri p + byteListLen t := by
  rw [encodeFriProofOnto, sizeCapVec, sizeWord, sizeBatchOpenings, sizeCommitSteps,
    sizeExtVec, wordSize, szFri]
  omega

private theorem sizePrep (p : PreprocessedOpt) (t : ByteList) :
    byteListLen (encodePrepOptOnto p t) = szPrep p + byteListLen t := by
  cases p <;> simp [encodePrepOptOnto, szPrep, sizeOpenedRound, Nat.add_assoc]

private theorem sizeHeadersBody (xs : ShardHeaderList) (t : ByteList) :
    byteListLen (encodeHeadersBodyOnto xs t) =
      sumSz (szHeader) (headersL xs) + byteListLen t := by
  induction xs with
  | nil => simp [encodeHeadersBodyOnto, headersL, sumSz]
  | cons x xs ih =>
    simp only [encodeHeadersBodyOnto, headersL, szHeader, sizeU8Vec, sizeDigestVec, sizeWords, ih, sumSz,
      List.map_cons, List.sum_cons] at *
    omega

private theorem sizeMessagesBody (xs : BatchMessageList) (t : ByteList) :
    byteListLen (encodeMessagesBodyOnto xs t) =
      sumSz (szMessage) (messagesL xs) + byteListLen t := by
  induction xs with
  | nil => simp [encodeMessagesBodyOnto, messagesL, sumSz]
  | cons x xs ih =>
    simp only [encodeMessagesBodyOnto, messagesL, szMessage, sizeWord, wordSize, ih, sumSz,
      List.map_cons, List.sum_cons] at *
    omega

private theorem sizeShardProofsBody (xs : ShardProofList) (t : ByteList) :
    byteListLen (encodeShardProofsBodyOnto xs t) =
      sumSz (szProof) (proofsL xs) + byteListLen t := by
  induction xs with
  | nil => simp [encodeShardProofsBodyOnto, proofsL, sumSz]
  | cons x xs ih =>
    simp only [encodeShardProofsBodyOnto, proofsL, szProof, szCommitments, sizeU8Vec, sizeDigestVec, sizeExtVec,
      sizeFri, sizeOpenedRound, sizePrep, ih, sumSz,
      List.map_cons, List.sum_cons] at *
    omega

/-- The natural-valued length of a canonical fixed child proof. -/
theorem encoded_size (B : BatchProof) :
    byteListLen (encodeBatchProof 1 B) = szBatch 1 B := by
  simp only [encodeBatchProof, beq_self_eq_true, ↓reduceIte, countSize, sizeHeadersBody,
    sizeMessagesBody, sizeShardProofsBody, sizeOpenedRound, byteListLen, szBatch,
    szHeaders, szMessages, szProofs, szPinned]
  omega

theorem canonical_size {pb : ByteArray} {B : BatchProof}
    (enc : WireBridge.ofBytes pb.data.toList = encodeBatchProof 1 B) :
    pb.size = szBatch 1 B := by
  rw [← encoded_size, ← enc, WireBridge.byteListLen_ofBytes, Array.length_toList]
  rfl

/-- info: 'Refine.Aggr.FixedBatch.encoded_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encoded_size

/-- info: 'Refine.Aggr.FixedBatch.canonical_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonical_size

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)

/-- Recover the length field on the actual call. The final implication
recovers a natural length once the batch is in the stream domain. -/
theorem canonical_call {pb : ByteArray} {B : BatchProof} {s : Source F} {i : F}
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (enc : WireBridge.ofBytes pb.data.toList = encodeBatchProof 1 B)
    (ob : ObsFn s.world "FixedIxvmKey::verify_batch_at_fixed"
      [.field i, natV (szBatch 1 B), r] h (.field 1) h' cs) :
    ObsFn s.world "FixedIxvmKey::verify_batch_at_fixed"
      [.field i, .field (pb.size : F), r] h (.field 1) h' cs ∧
    (szBatch 1 B < 2 ^ 40 → (pb.size : F).val = szBatch 1 B) := by
  rw [canonical_size enc]
  refine ⟨ob, fun lt => ZMod.val_natCast_of_lt (lt_trans lt (by decide))⟩

/-- info: 'Refine.Aggr.FixedBatch.canonical_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonical_call

end Refine.Aggr.FixedBatch
