import IxCCAiur.Compression.WireBridge.Lists

/-! # The batch-proof decoders (`WireBridge.Batch`)

`StarkWire.readBatchProof` and CertiFRI's `Wire.decodeBatchPinned` / `Wire.decodeBatch` read the
same layout (multi-stark's `BatchProof` under bincode), field for field. They differ in four
places, where the mirror reads more permissively than CertiFRI:

1. an activation flag (`active` of a header or a shard proof) is any byte for the mirror and a
   `bool` (`0` or `1`) for CertiFRI;
2. the FRI proof-of-work witnesses (`commitPowWitnesses`, `queryPowWitness`) and
3. the opened base-field values of the input commitments (`inputOpenings[_].openedValues`) are
   any 8-byte words for the mirror and canonical Goldilocks elements (`< p`) for CertiFRI;
4. a present but empty round of fixed-trace openings (`Some(vec![])`) is accepted by the mirror
   and rejected by CertiFRI (`preprocessedRound`).

`BatchCanonical` collects exactly these four conditions on the mirror's decoded batch, and
`readBatchProof_decodeBatchPinned` proves that with them every batch the mirror accepts under
the pinning flag `1` is the batch CertiFRI decodes, related field by field (`PinnedBatchRel`);
`readBatchProof_decodeBatch` does the same without pinning. `WireBridge.Differences.pinnedBatch_rejects_active_two`
exhibits bytes the mirror accepts and CertiFRI rejects, so the side condition cannot be dropped
at the level of the decoders.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder

/-! ## Decoder plumbing -/

theorem bool_eq (bs : List UInt8) :
    bool bs =
      match u8 bs with
      | some (b, r) => if b = 0 then some (false, r) else if b = 1 then some (true, r) else none
      | none => none := by
  show Decoder.bind u8 _ bs = _
  unfold Decoder.bind
  cases u8 bs with
  | none => rfl
  | some p =>
    obtain ⟨b, r⟩ := p
    simp only
    split
    · rfl
    · split <;> rfl

/-! ## More lists of `StarkWire` -/

def batchOpeningListToList : BatchMultiOpeningList → List BatchMultiOpening
  | .nil => []
  | .cons x xs => x :: batchOpeningListToList xs

def commitStepListToList : CommitPhaseMultiStepList → List CommitPhaseMultiStep
  | .nil => []
  | .cons x xs => x :: commitStepListToList xs

def shardProofListToList : ShardProofList → List StarkWire.ShardProof
  | .nil => []
  | .cons x xs => x :: shardProofListToList xs

def shardHeaderListToList : ShardHeaderList → List StarkWire.ShardHeader
  | .nil => []
  | .cons x xs => x :: shardHeaderListToList xs

def batchMessageListToList : BatchMessageList → List StarkWire.BatchMessage
  | .nil => []
  | .cons x xs => x :: batchMessageListToList xs

/-! ## Relations -/

/-- An activation byte and a `bool`. -/
def BitRel (n : Nat) (b : Bool) : Prop := n = if b then 1 else 0

/-- Words and base-field elements, elementwise. -/
def WordsRel (l : U64List) (a : Array Goldilocks) : Prop := LRel U64Rel (u64ListToList l) a.toList

def Words2Rel (l : U64ListList) (a : Array (Array Goldilocks)) : Prop :=
  LRel WordsRel (u64ListListToList l) a.toList

def Words3Rel (l : U64List3) (a : Array (Array (Array Goldilocks))) : Prop :=
  LRel Words2Rel (u64List3ToList l) a.toList

/-- A Merkle cap of one root. -/
def CapRel (l : DigestBytesList) (d : Digest) : Prop := l = .cons (digestBytesOf d) .nil

/-- Sibling digests of a pruned multi-proof. -/
def PathsRel (l : DigestBytesList) (p : PrunedPaths Digest) : Prop :=
  LRel DigestRel (digestBytesListToList l) p.siblingHashes.toList

def OpeningRel (o : BatchMultiOpening) (a : BatchOpening Goldilocks (PrunedPaths Digest)) : Prop :=
  Words3Rel o.openedValues a.openedValues ∧ PathsRel o.openingProof a.openingProof

def StepRel (s : CommitPhaseMultiStep) (a : CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest)) :
    Prop :=
  s.logArity = a.logArity ∧ ExtListListRel s.siblingValues a.siblingValues ∧
    PathsRel s.openingProof a.openingProof

def FriRel (f : StarkWire.FriProof)
    (a : Cryptix.CertiFRI.FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest)
      (PrunedPaths Digest)) : Prop :=
  LRel CapRel (merkleCapListToList f.commitPhaseCommits) a.commitPhaseCommits.toList ∧
    WordsRel f.commitPowWitnesses a.commitPowWitnesses ∧
    LRel OpeningRel (batchOpeningListToList f.inputOpenings) a.inputOpenings.toList ∧
    LRel StepRel (commitStepListToList f.commitPhaseOpenings) a.commitPhaseOpenings.toList ∧
    ExtListRel f.finalPoly a.finalPoly ∧
    U64Rel f.queryPowWitness a.queryPowWitness

/-- The fixed-trace openings: absent is CertiFRI's empty round. -/
def PrepRel : PreprocessedOpt → Array (Array (Array GoldilocksExt3)) → Prop
  | .noPreprocessed, a => a = #[]
  | .somePreprocessed r, a => RoundRel r a

def ShardRel (p : StarkWire.ShardProof) (a : Wire.ShardProof) : Prop :=
  LRel BitRel (natListToList p.active) a.active.toList ∧
    CapRel p.commitments.stage1 a.stage1Commit ∧
    CapRel p.commitments.stage2 a.stage2Commit ∧
    CapRel p.commitments.quotient a.quotientCommit ∧
    ExtListRel p.intermediateAccs a.intermediateAccumulators ∧
    LRel Eq (natListToList p.logDegrees) a.logDegrees.toList ∧
    FriRel p.openingProof a.openingProof ∧
    RoundRel p.quotientOpened a.quotientOpened ∧
    PrepRel p.preprocessedOpened a.preprocessedOpened ∧
    RoundRel p.stage1Opened a.stage1Opened ∧
    RoundRel p.stage2Opened a.stage2Opened

def HeaderRel (h : StarkWire.ShardHeader) (a : Stark.ShardHeader Goldilocks Digest) : Prop :=
  LRel BitRel (natListToList h.active) a.active.toList ∧
    CapRel h.stage1 a.stage1Commit ∧
    LRel Eq (natListToList h.logDegrees) a.logDegrees.toList ∧
    Words2Rel h.claims a.claims

def MessageRel (m : StarkWire.BatchMessage) (a : Stark.BatchMessage Goldilocks) : Prop :=
  WordsRel m.args a.args ∧ U64Rel m.multiplicity a.multiplicity

/-- The batches of the two decoders, field by field. -/
def BatchRel (b : StarkWire.BatchProof) (a : Batch) : Prop :=
  LRel HeaderRel (shardHeaderListToList b.headers) a.preamble.headers.toList ∧
    LRel MessageRel (batchMessageListToList b.messages) a.preamble.messages.toList ∧
    LRel ShardRel (shardProofListToList b.proofs) a.proofs.toList

/-- The pinned batches of the two decoders: the batch and the claimed values at `z₀`. -/
def PinnedBatchRel (b : StarkWire.BatchProof) (a : PinnedBatch) : Prop :=
  BatchRel b a.batch ∧ RoundRel b.pinned a.pinned

/-! ## The conditions under which the mirror's batch is CertiFRI's -/

/-- Every activation byte is `0` or `1`. -/
def BitsOk (l : NatList) : Prop := ∀ e ∈ natListToList l, e < 2

/-- Every word is a canonical Goldilocks element. -/
def WordsOk (l : U64List) : Prop := ∀ e ∈ u64ListToList l, glLtPBytes e = 1

def Words2Ok (l : U64ListList) : Prop := ∀ e ∈ u64ListListToList l, WordsOk e

def Words3Ok (l : U64List3) : Prop := ∀ e ∈ u64List3ToList l, Words2Ok e

def OpeningOk (o : BatchMultiOpening) : Prop := Words3Ok o.openedValues

/-- Canonical proof-of-work witnesses and opened base-field values. -/
def FriOk (f : StarkWire.FriProof) : Prop :=
  WordsOk f.commitPowWitnesses ∧ (∀ o ∈ batchOpeningListToList f.inputOpenings, OpeningOk o) ∧
    glLtPBytes f.queryPowWitness = 1

/-- No present but empty round of fixed-trace openings. -/
def PrepOk : PreprocessedOpt → Prop
  | .somePreprocessed .nil => False
  | _ => True

def ShardOk (p : StarkWire.ShardProof) : Prop :=
  BitsOk p.active ∧ FriOk p.openingProof ∧ PrepOk p.preprocessedOpened

def HeaderOk (h : StarkWire.ShardHeader) : Prop := BitsOk h.active

/-- **The fields the mirror reads more permissively than CertiFRI** hold their CertiFRI form:
activation bytes are bits, proof-of-work witnesses and opened base-field values are canonical,
and no fixed-trace round is present but empty. -/
def BatchCanonical (b : StarkWire.BatchProof) : Prop :=
  (∀ h ∈ shardHeaderListToList b.headers, HeaderOk h) ∧
    ∀ p ∈ shardProofListToList b.proofs, ShardOk p

/-! ## Elements -/

theorem eb_felt : ElemBridge (fun s => (readU64LE s).ok) (fun s => (readU64LE s).val)
    (fun s => (readU64LE s).rest) felt (fun x => glLtPBytes x = 1) U64Rel := by
  intro bs h hC
  apply readU64LE_canonical_ofBytes
  simp only at h hC
  simp [h, hC]

theorem eb_ext3 : ElemBridge (fun s => (readExtGl s).ok) (fun s => (readExtGl s).val)
    (fun s => (readExtGl s).rest) ext3 (fun _ => True) ExtRel := by
  intro bs h _
  have he := readExtGl_ofBytes bs
  cases hx : ext3 bs with
  | none => simp only [hx] at he; exact absurd he h
  | some p =>
    obtain ⟨x, r⟩ := p
    rw [hx] at he
    exact ⟨x, r, rfl, he.2.1, he.2.2⟩

theorem eb_digest : ElemBridge (fun s => (readDigest s).ok) (fun s => (readDigest s).val)
    (fun s => (readDigest s).rest) digest (fun _ => True) DigestRel := by
  intro bs h _
  have he := readDigest_ofBytes bs
  cases hx : digest bs with
  | none => simp only [hx] at he; exact absurd he h
  | some p =>
    obtain ⟨d, r⟩ := p
    rw [hx] at he
    exact ⟨d, r, rfl, he.2.1, he.2.2⟩

theorem eb_u8 : ElemBridge (fun s => (readU8 s).ok) (fun s => (readU8 s).val)
    (fun s => (readU8 s).rest) u8 (fun _ => True) Eq := by
  intro bs h _
  simp only [readU8_ofBytes] at h ⊢
  cases hx : u8 bs with
  | none => simp [hx] at h
  | some p =>
    obtain ⟨n, r⟩ := p
    exact ⟨n, r, rfl, rfl, rfl⟩

theorem eb_bool : ElemBridge (fun s => (readU8 s).ok) (fun s => (readU8 s).val)
    (fun s => (readU8 s).rest) bool (fun n => n < 2) BitRel := by
  intro bs h hC
  simp only [readU8_ofBytes] at h hC ⊢
  rw [bool_eq]
  cases hx : u8 bs with
  | none => simp [hx] at h
  | some p =>
    obtain ⟨n, r⟩ := p
    rw [hx] at hC
    simp only at hC ⊢
    by_cases h0 : n = 0
    · exact ⟨false, r, by simp [h0], by simp [BitRel, h0], rfl⟩
    · have h1 : n = 1 := by omega
      exact ⟨true, r, by simp [h1], by simp [BitRel, h1], rfl⟩

/-! ## `n`-element readers -/

def nrU8 : NReader Nat NatList where
  elemOk s := (readU8 s).ok
  elemVal s := (readU8 s).val
  elemRest s := (readU8 s).rest
  ok s n := (readU8VecN s n).ok
  val s n := (readU8VecN s n).val
  rest s n := (readU8VecN s n).rest
  toList := natListToList
  ok_zero _ := by simp [readU8VecN]
  val_zero _ := by simp [readU8VecN, natListToList]
  rest_zero _ := by simp [readU8VecN]
  ok_bad s n h := by simp [readU8VecN, h]
  step s n h := by simp [readU8VecN, h, natListToList]

def nrU64 : NReader U64Bytes U64List where
  elemOk s := (readU64LE s).ok
  elemVal s := (readU64LE s).val
  elemRest s := (readU64LE s).rest
  ok s n := (readU64VecN s n).ok
  val s n := (readU64VecN s n).val
  rest s n := (readU64VecN s n).rest
  toList := u64ListToList
  ok_zero _ := by simp [readU64VecN]
  val_zero _ := by simp [readU64VecN, u64ListToList]
  rest_zero _ := by simp [readU64VecN]
  ok_bad s n h := by simp [readU64VecN, h]
  step s n h := by simp [readU64VecN, h, u64ListToList]

def nrU64Vec : NReader U64List U64ListList where
  elemOk s := (readU64Vec s).ok
  elemVal s := (readU64Vec s).val
  elemRest s := (readU64Vec s).rest
  ok s n := (readU64VecVecN s n).ok
  val s n := (readU64VecVecN s n).val
  rest s n := (readU64VecVecN s n).rest
  toList := u64ListListToList
  ok_zero _ := by simp [readU64VecVecN]
  val_zero _ := by simp [readU64VecVecN, u64ListListToList]
  rest_zero _ := by simp [readU64VecVecN]
  ok_bad s n h := by simp [readU64VecVecN, h]
  step s n h := by simp [readU64VecVecN, h, u64ListListToList]

def nrU64VecVec : NReader U64ListList U64List3 where
  elemOk s := (readU64VecVec s).ok
  elemVal s := (readU64VecVec s).val
  elemRest s := (readU64VecVec s).rest
  ok s n := (readU64VecVecVecN s n).ok
  val s n := (readU64VecVecVecN s n).val
  rest s n := (readU64VecVecVecN s n).rest
  toList := u64List3ToList
  ok_zero _ := by simp [readU64VecVecVecN]
  val_zero _ := by simp [readU64VecVecVecN, u64List3ToList]
  rest_zero _ := by simp [readU64VecVecVecN]
  ok_bad s n h := by simp [readU64VecVecVecN, h]
  step s n h := by simp [readU64VecVecVecN, h, u64List3ToList]

def nrExt : NReader ExtGl ExtGlList where
  elemOk s := (readExtGl s).ok
  elemVal s := (readExtGl s).val
  elemRest s := (readExtGl s).rest
  ok s n := (readExtVecN s n).ok
  val s n := (readExtVecN s n).val
  rest s n := (readExtVecN s n).rest
  toList := extGlListToList
  ok_zero _ := by simp [readExtVecN]
  val_zero _ := by simp [readExtVecN, extGlListToList]
  rest_zero _ := by simp [readExtVecN]
  ok_bad s n h := by simp [readExtVecN, h]
  step s n h := by simp [readExtVecN, h, extGlListToList]

def nrExtVec : NReader ExtGlList ExtGlListList where
  elemOk s := (readExtVec s).ok
  elemVal s := (readExtVec s).val
  elemRest s := (readExtVec s).rest
  ok s n := (readExtVecVecN s n).ok
  val s n := (readExtVecVecN s n).val
  rest s n := (readExtVecVecN s n).rest
  toList := extGlListListToList
  ok_zero _ := by simp [readExtVecVecN]
  val_zero _ := by simp [readExtVecVecN, extGlListListToList]
  rest_zero _ := by simp [readExtVecVecN]
  ok_bad s n h := by simp [readExtVecVecN, h]
  step s n h := by simp [readExtVecVecN, h, extGlListListToList]

def nrExtVecVec : NReader ExtGlListList OpenedRound where
  elemOk s := (readExtVecVec s).ok
  elemVal s := (readExtVecVec s).val
  elemRest s := (readExtVecVec s).rest
  ok s n := (readOpenedRoundN s n).ok
  val s n := (readOpenedRoundN s n).val
  rest s n := (readOpenedRoundN s n).rest
  toList := openedRoundToList
  ok_zero _ := by simp [readOpenedRoundN]
  val_zero _ := by simp [readOpenedRoundN, openedRoundToList]
  rest_zero _ := by simp [readOpenedRoundN]
  ok_bad s n h := by simp [readOpenedRoundN, h]
  step s n h := by simp [readOpenedRoundN, h, openedRoundToList]

def nrDigest : NReader DigestBytes DigestBytesList where
  elemOk s := (readDigest s).ok
  elemVal s := (readDigest s).val
  elemRest s := (readDigest s).rest
  ok s n := (readDigestVecN s n).ok
  val s n := (readDigestVecN s n).val
  rest s n := (readDigestVecN s n).rest
  toList := digestBytesListToList
  ok_zero _ := by simp [readDigestVecN]
  val_zero _ := by simp [readDigestVecN, digestBytesListToList]
  rest_zero _ := by simp [readDigestVecN]
  ok_bad s n h := by simp [readDigestVecN, h]
  step s n h := by simp [readDigestVecN, h, digestBytesListToList]

def nrCap : NReader DigestBytesList MerkleCapList where
  elemOk s := (readMerkleCap s).ok
  elemVal s := (readMerkleCap s).val
  elemRest s := (readMerkleCap s).rest
  ok s n := (readMerkleCapVecN s n).ok
  val s n := (readMerkleCapVecN s n).val
  rest s n := (readMerkleCapVecN s n).rest
  toList := merkleCapListToList
  ok_zero _ := by simp [readMerkleCapVecN]
  val_zero _ := by simp [readMerkleCapVecN, merkleCapListToList]
  rest_zero _ := by simp [readMerkleCapVecN]
  ok_bad s n h := by simp [readMerkleCapVecN, h]
  step s n h := by simp [readMerkleCapVecN, h, merkleCapListToList]

def nrOpening : NReader BatchMultiOpening BatchMultiOpeningList where
  elemOk s := (readBatchOpening s).ok
  elemVal s := (readBatchOpening s).val
  elemRest s := (readBatchOpening s).rest
  ok s n := (readBatchOpeningVecN s n).ok
  val s n := (readBatchOpeningVecN s n).val
  rest s n := (readBatchOpeningVecN s n).rest
  toList := batchOpeningListToList
  ok_zero _ := by simp [readBatchOpeningVecN]
  val_zero _ := by simp [readBatchOpeningVecN, batchOpeningListToList]
  rest_zero _ := by simp [readBatchOpeningVecN]
  ok_bad s n h := by simp [readBatchOpeningVecN, h]
  step s n h := by simp [readBatchOpeningVecN, h, batchOpeningListToList]

def nrStep : NReader CommitPhaseMultiStep CommitPhaseMultiStepList where
  elemOk s := (readCommitPhaseStep s).ok
  elemVal s := (readCommitPhaseStep s).val
  elemRest s := (readCommitPhaseStep s).rest
  ok s n := (readCommitPhaseStepVecN s n).ok
  val s n := (readCommitPhaseStepVecN s n).val
  rest s n := (readCommitPhaseStepVecN s n).rest
  toList := commitStepListToList
  ok_zero _ := by simp [readCommitPhaseStepVecN]
  val_zero _ := by simp [readCommitPhaseStepVecN, commitStepListToList]
  rest_zero _ := by simp [readCommitPhaseStepVecN]
  ok_bad s n h := by simp [readCommitPhaseStepVecN, h]
  step s n h := by simp [readCommitPhaseStepVecN, h, commitStepListToList]

def nrShard : NReader StarkWire.ShardProof ShardProofList where
  elemOk s := (readShardProof s).ok
  elemVal s := (readShardProof s).val
  elemRest s := (readShardProof s).rest
  ok s n := (readShardProofVecN s n).ok
  val s n := (readShardProofVecN s n).val
  rest s n := (readShardProofVecN s n).rest
  toList := shardProofListToList
  ok_zero _ := by simp [readShardProofVecN]
  val_zero _ := by simp [readShardProofVecN, shardProofListToList]
  rest_zero _ := by simp [readShardProofVecN]
  ok_bad s n h := by simp [readShardProofVecN, h]
  step s n h := by simp [readShardProofVecN, h, shardProofListToList]

def nrHeader : NReader StarkWire.ShardHeader ShardHeaderList where
  elemOk s := (readShardHeader s).ok
  elemVal s := (readShardHeader s).val
  elemRest s := (readShardHeader s).rest
  ok s n := (readShardHeaderVecN s n).ok
  val s n := (readShardHeaderVecN s n).val
  rest s n := (readShardHeaderVecN s n).rest
  toList := shardHeaderListToList
  ok_zero _ := by simp [readShardHeaderVecN]
  val_zero _ := by simp [readShardHeaderVecN, shardHeaderListToList]
  rest_zero _ := by simp [readShardHeaderVecN]
  ok_bad s n h := by simp [readShardHeaderVecN, h]
  step s n h := by simp [readShardHeaderVecN, h, shardHeaderListToList]

def nrMessage : NReader StarkWire.BatchMessage BatchMessageList where
  elemOk s := (readBatchMessage s).ok
  elemVal s := (readBatchMessage s).val
  elemRest s := (readBatchMessage s).rest
  ok s n := (readBatchMessageVecN s n).ok
  val s n := (readBatchMessageVecN s n).val
  rest s n := (readBatchMessageVecN s n).rest
  toList := batchMessageListToList
  ok_zero _ := by simp [readBatchMessageVecN]
  val_zero _ := by simp [readBatchMessageVecN, batchMessageListToList]
  rest_zero _ := by simp [readBatchMessageVecN]
  ok_bad s n h := by simp [readBatchMessageVecN, h]
  step s n h := by simp [readBatchMessageVecN, h, batchMessageListToList]

/-! ## Length-prefixed readers -/

theorem eb_bits : ElemBridge (fun s => (readU8Vec s).ok) (fun s => (readU8Vec s).val)
    (fun s => (readU8Vec s).rest) (vec bool) BitsOk
    (fun v xs => LRel BitRel (natListToList v) xs.toList) :=
  vec_elemBridge nrU8 eb_bool _ _ _ (fun s h => by simp [readU8Vec, h])
    (fun s h => by simp [readU8Vec, h, nrU8])

theorem eb_bytes : ElemBridge (fun s => (readU8Vec s).ok) (fun s => (readU8Vec s).val)
    (fun s => (readU8Vec s).rest) (vec u8) (fun v => ∀ e ∈ natListToList v, True)
    (fun v xs => LRel Eq (natListToList v) xs.toList) :=
  vec_elemBridge nrU8 eb_u8 _ _ _ (fun s h => by simp [readU8Vec, h])
    (fun s h => by simp [readU8Vec, h, nrU8])

theorem eb_words : ElemBridge (fun s => (readU64Vec s).ok) (fun s => (readU64Vec s).val)
    (fun s => (readU64Vec s).rest) (vec felt) WordsOk WordsRel :=
  vec_elemBridge nrU64 eb_felt _ _ _ (fun s h => by simp [readU64Vec, h])
    (fun s h => by simp [readU64Vec, h, nrU64])

theorem eb_words2 : ElemBridge (fun s => (readU64VecVec s).ok) (fun s => (readU64VecVec s).val)
    (fun s => (readU64VecVec s).rest) (vec (vec felt)) Words2Ok Words2Rel :=
  vec_elemBridge nrU64Vec eb_words _ _ _ (fun s h => by simp [readU64VecVec, h])
    (fun s h => by simp [readU64VecVec, h, nrU64Vec])

theorem eb_words3 : ElemBridge (fun s => (readU64VecVecVec s).ok)
    (fun s => (readU64VecVecVec s).val) (fun s => (readU64VecVecVec s).rest)
    (vec (vec (vec felt))) Words3Ok Words3Rel :=
  vec_elemBridge nrU64VecVec eb_words2 _ _ _ (fun s h => by simp [readU64VecVecVec, h])
    (fun s h => by simp [readU64VecVecVec, h, nrU64VecVec])

private theorem readExtVec_bad (s : ByteList) (h : (readCount s).ok = 0) :
    (readExtVec s).ok = 0 := by
  unfold readExtVec
  generalize readCount s = rn at h ⊢
  simp [h]

private theorem readExtVec_good (s : ByteList) (h : (readCount s).ok ≠ 0) :
    (readExtVec s).ok = nrExt.ok (readCount s).rest (readCount s).val ∧
    (readExtVec s).val = nrExt.val (readCount s).rest (readCount s).val ∧
    (readExtVec s).rest = nrExt.rest (readCount s).rest (readCount s).val := by
  unfold readExtVec
  generalize readCount s = rn at h ⊢
  simp [h, nrExt]

theorem eb_exts : ElemBridge (fun s => (readExtVec s).ok) (fun s => (readExtVec s).val)
    (fun s => (readExtVec s).rest) (vec ext3) (fun v => ∀ e ∈ extGlListToList v, True)
    ExtListRel := by
  have h1 : nrExt.elemOk = fun s => (readExtGl s).ok := by dsimp only [nrExt]
  have h2 : nrExt.elemVal = fun s => (readExtGl s).val := by dsimp only [nrExt]
  have h3 : nrExt.elemRest = fun s => (readExtGl s).rest := by dsimp only [nrExt]
  have hE : ElemBridge nrExt.elemOk nrExt.elemVal nrExt.elemRest ext3 (fun _ => True) ExtRel := by
    rw [h1, h2, h3]; exact eb_ext3
  have hRel : (fun v xs => LRel ExtRel (nrExt.toList v) xs.toList) = ExtListRel := rfl
  have hC : (fun v => ∀ e ∈ nrExt.toList v, True) = (fun v => ∀ e ∈ extGlListToList v, True) := rfl
  rw [← hRel, ← hC]
  exact vec_elemBridge nrExt hE
    (fun s => (readExtVec s).ok) (fun s => (readExtVec s).val) (fun s => (readExtVec s).rest)
    readExtVec_bad readExtVec_good

theorem eb_exts2 : ElemBridge (fun s => (readExtVecVec s).ok) (fun s => (readExtVecVec s).val)
    (fun s => (readExtVecVec s).rest) (vec (vec ext3))
    (fun v => ∀ e ∈ extGlListListToList v, ∀ e' ∈ extGlListToList e, True) ExtListListRel :=
  vec_elemBridge nrExtVec eb_exts _ _ _
    (fun s h => by simp only [readExtVecVec, h, beq_self_eq_true, ↓reduceIte])
    (fun s h => by
      simp only [readExtVecVec, beq_iff_eq, h, ↓reduceIte]
      exact ⟨rfl, rfl, rfl⟩)

theorem eb_round : ElemBridge (fun s => (readOpenedRound s).ok) (fun s => (readOpenedRound s).val)
    (fun s => (readOpenedRound s).rest) openedRound
    (fun v => ∀ e ∈ openedRoundToList v, ∀ e' ∈ extGlListListToList e,
      ∀ e'' ∈ extGlListToList e', True) RoundRel :=
  vec_elemBridge nrExtVecVec eb_exts2 _ _ _
    (fun s h => by simp only [readOpenedRound, h, beq_self_eq_true, ↓reduceIte])
    (fun s h => by
      simp only [readOpenedRound, beq_iff_eq, h, ↓reduceIte]
      exact ⟨rfl, rfl, rfl⟩)

theorem eb_digests : ElemBridge (fun s => (readDigestVec s).ok) (fun s => (readDigestVec s).val)
    (fun s => (readDigestVec s).rest) (vec digest)
    (fun v => ∀ e ∈ digestBytesListToList v, True)
    (fun v xs => LRel DigestRel (digestBytesListToList v) xs.toList) :=
  vec_elemBridge nrDigest eb_digest _ _ _ (fun s h => by simp [readDigestVec, h])
    (fun s h => by simp [readDigestVec, h, nrDigest])

theorem round_trivial (v : OpenedRound) :
    ∀ e ∈ openedRoundToList v, ∀ e' ∈ extGlListListToList e, ∀ e'' ∈ extGlListToList e', True :=
  fun _ _ _ _ _ _ => trivial

theorem eb_paths : ElemBridge (fun s => (readDigestVec s).ok) (fun s => (readDigestVec s).val)
    (fun s => (readDigestVec s).rest) prunedPaths (fun _ => True) PathsRel := by
  intro bs h _
  obtain ⟨xs, r, hp, hrel, hr⟩ := eb_digests bs h (fun _ _ => trivial)
  refine ⟨{ siblingHashes := xs }, r, ?_, hrel, hr⟩
  unfold prunedPaths
  rw [bind_apply_some hp]; rfl

/-! ## Records -/

theorem eb_cap : ElemBridge (fun s => (readMerkleCap s).ok) (fun s => (readMerkleCap s).val)
    (fun s => (readMerkleCap s).rest) cap1 (fun _ => True) CapRel := by
  intro bs h _
  simp only [readMerkleCap] at h ⊢
  by_cases hc : ((readCount (ofBytes bs)).ok == 0 || (readCount (ofBytes bs)).val != 1) = true
  · simp [hc, ↓reduceIte] at h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hc
    obtain ⟨r1, hu, hr1, _⟩ := readCount_ok_ofBytes (readCount_ok_ne hc.1)
    rw [hr1] at h ⊢
    by_cases hd : (readDigest (ofBytes r1)).ok = 0
    · simp [hd] at h
    · simp only [hd, beq_iff_eq, ↓reduceIte]
      obtain ⟨d, r, hp, hrel, hr⟩ := eb_digest r1 hd trivial
      refine ⟨d, r, ?_, by simp only [CapRel]; rw [show (readDigest (ofBytes r1)).val = _ from hrel], hr⟩
      unfold cap1
      rw [bind_apply_some hu, hc.2]
      exact hp

theorem eb_opening : ElemBridge (fun s => (readBatchOpening s).ok)
    (fun s => (readBatchOpening s).val) (fun s => (readBatchOpening s).rest) batchOpening
    OpeningOk OpeningRel := by
  intro bs h hC
  simp only [readBatchOpening] at h hC ⊢
  generalize hR0 : readU64VecVecVec (ofBytes bs) = R0 at h hC ⊢
  generalize hR1 : readDigestVec R0.rest = R1 at h hC ⊢
  split at h
  · exact absurd rfl h
  rename_i hc0
  split at h
  · exact absurd rfl h
  rename_i hc1
  simp only [hc0, hc1] at hC ⊢
  obtain ⟨v0, r0, hp0, hrel0, hr0⟩ :=
    eb_words3 bs (by simpa [hR0] using hc0) (by simp only [hR0]; exact hC)
  simp only [hR0] at hrel0 hr0
  rw [hr0] at hR1
  obtain ⟨v1, r1, hp1, hrel1, hr1⟩ := eb_paths r0 (by simpa [hR1] using hc1) trivial
  simp only [hR1] at hrel1 hr1
  refine ⟨{ openedValues := v0, openingProof := v1 }, r1, ?_, ⟨hrel0, hrel1⟩, hr1⟩
  unfold batchOpening
  rw [bind_apply_some hp0, bind_apply_some hp1]; rfl

theorem eb_step : ElemBridge (fun s => (readCommitPhaseStep s).ok)
    (fun s => (readCommitPhaseStep s).val) (fun s => (readCommitPhaseStep s).rest)
    commitPhaseStep (fun _ => True) StepRel := by
  intro bs h _
  simp only [readCommitPhaseStep] at h ⊢
  generalize hR0 : readU8 (ofBytes bs) = R0 at h ⊢
  generalize hR1 : readExtVecVec R0.rest = R1 at h ⊢
  generalize hR2 : readDigestVec R1.rest = R2 at h ⊢
  split at h
  · exact absurd rfl h
  rename_i hc0
  split at h
  · exact absurd rfl h
  rename_i hc1
  split at h
  · exact absurd rfl h
  rename_i hc2
  simp only [hc0, hc1, hc2]
  obtain ⟨v0, r0, hp0, hrel0, hr0⟩ := eb_u8 bs (by simpa [hR0] using hc0) trivial
  simp only [hR0] at hrel0 hr0
  rw [hr0] at hR1
  obtain ⟨v1, r1, hp1, hrel1, hr1⟩ :=
    eb_exts2 r0 (by simpa [hR1] using hc1) (fun _ _ _ _ => trivial)
  simp only [hR1] at hrel1 hr1
  rw [hr1] at hR2
  obtain ⟨v2, r2, hp2, hrel2, hr2⟩ := eb_paths r1 (by simpa [hR2] using hc2) trivial
  simp only [hR2] at hrel2 hr2
  refine ⟨{ logArity := v0, siblingValues := v1, openingProof := v2 }, r2, ?_,
    ⟨hrel0, hrel1, hrel2⟩, hr2⟩
  unfold commitPhaseStep
  rw [bind_apply_some hp0, bind_apply_some hp1, bind_apply_some hp2]; rfl

theorem eb_caps : ElemBridge (fun s => (readMerkleCapVec s).ok)
    (fun s => (readMerkleCapVec s).val) (fun s => (readMerkleCapVec s).rest) (vec cap1)
    (fun v => ∀ e ∈ merkleCapListToList v, True)
    (fun v xs => LRel CapRel (merkleCapListToList v) xs.toList) :=
  vec_elemBridge nrCap eb_cap _ _ _ (fun s h => by simp [readMerkleCapVec, h])
    (fun s h => by simp [readMerkleCapVec, h, nrCap])

theorem eb_openings : ElemBridge (fun s => (readBatchOpeningVec s).ok)
    (fun s => (readBatchOpeningVec s).val) (fun s => (readBatchOpeningVec s).rest)
    (vec batchOpening) (fun v => ∀ e ∈ batchOpeningListToList v, OpeningOk e)
    (fun v xs => LRel OpeningRel (batchOpeningListToList v) xs.toList) :=
  vec_elemBridge nrOpening eb_opening _ _ _ (fun s h => by simp [readBatchOpeningVec, h])
    (fun s h => by simp [readBatchOpeningVec, h, nrOpening])

theorem eb_steps : ElemBridge (fun s => (readCommitPhaseStepVec s).ok)
    (fun s => (readCommitPhaseStepVec s).val) (fun s => (readCommitPhaseStepVec s).rest)
    (vec commitPhaseStep) (fun v => ∀ e ∈ commitStepListToList v, True)
    (fun v xs => LRel StepRel (commitStepListToList v) xs.toList) :=
  vec_elemBridge nrStep eb_step _ _ _ (fun s h => by simp [readCommitPhaseStepVec, h])
    (fun s h => by simp [readCommitPhaseStepVec, h, nrStep])

theorem eb_fri : ElemBridge (fun s => (readFriProof s).ok) (fun s => (readFriProof s).val)
    (fun s => (readFriProof s).rest) friProof FriOk FriRel := by
  intro bs h hC
  simp only [readFriProof] at h hC ⊢
  generalize hR0 : readMerkleCapVec (ofBytes bs) = R0 at h hC ⊢
  generalize hR1 : readU64Vec R0.rest = R1 at h hC ⊢
  generalize hR2 : readBatchOpeningVec R1.rest = R2 at h hC ⊢
  generalize hR3 : readCommitPhaseStepVec R2.rest = R3 at h hC ⊢
  generalize hR4 : readExtVec R3.rest = R4 at h hC ⊢
  generalize hR5 : readU64LE R4.rest = R5 at h hC ⊢
  split at h
  · exact absurd rfl h
  rename_i hc0
  split at h
  · exact absurd rfl h
  rename_i hc1
  split at h
  · exact absurd rfl h
  rename_i hc2
  split at h
  · exact absurd rfl h
  rename_i hc3
  split at h
  · exact absurd rfl h
  rename_i hc4
  split at h
  · exact absurd rfl h
  rename_i hc5
  simp only [hc0, hc1, hc2, hc3, hc4, hc5, FriOk] at hC ⊢
  obtain ⟨hC1, hC2, hC3⟩ := hC
  obtain ⟨v0, r0, hp0, hrel0, hr0⟩ := eb_caps bs (by simpa [hR0] using hc0) (fun _ _ => trivial)
  simp only [hR0] at hrel0 hr0
  rw [hr0] at hR1
  obtain ⟨v1, r1, hp1, hrel1, hr1⟩ :=
    eb_words r0 (by simpa [hR1] using hc1) (by simp only [hR1]; exact hC1)
  simp only [hR1] at hrel1 hr1
  rw [hr1] at hR2
  obtain ⟨v2, r2, hp2, hrel2, hr2⟩ :=
    eb_openings r1 (by simpa [hR2] using hc2) (by simp only [hR2]; exact hC2)
  simp only [hR2] at hrel2 hr2
  rw [hr2] at hR3
  obtain ⟨v3, r3, hp3, hrel3, hr3⟩ := eb_steps r2 (by simpa [hR3] using hc3) (fun _ _ => trivial)
  simp only [hR3] at hrel3 hr3
  rw [hr3] at hR4
  obtain ⟨v4, r4, hp4, hrel4, hr4⟩ := eb_exts r3 (by simpa [hR4] using hc4) (fun _ _ => trivial)
  simp only [hR4] at hrel4 hr4
  rw [hr4] at hR5
  obtain ⟨v5, r5, hp5, hrel5, hr5⟩ :=
    eb_felt r4 (by simpa [hR5] using hc5) (by simp only [hR5]; exact hC3)
  simp only [hR5] at hrel5 hr5
  refine ⟨⟨v0, v1, v2, v3, v4, v5⟩, r5, ?_, ⟨hrel0, hrel1, hrel2, hrel3, hrel4, hrel5⟩, hr5⟩
  unfold friProof
  rw [bind_apply_some hp0, bind_apply_some hp1, bind_apply_some hp2, bind_apply_some hp3,
    bind_apply_some hp4, bind_apply_some hp5]; rfl

theorem option_eq {α : Type} (p : Decoder α) (bs : List UInt8) :
    option p bs =
      match u8 bs with
      | some (t, r) =>
        if t = 0 then some (none, r)
        else if t = 1 then (p r).map fun x => (some x.1, x.2)
        else none
      | none => none := by
  show Decoder.bind u8 _ bs = _
  unfold Decoder.bind
  cases u8 bs with
  | none => rfl
  | some q =>
    obtain ⟨t, r⟩ := q
    simp only
    split
    · rfl
    · split
      · show Decoder.bind p _ r = _
        unfold Decoder.bind
        cases p r <;> rfl
      · rfl

theorem readOpenedRound_ok01 (s : ByteList) :
    (readOpenedRound s).ok = 0 ∨ (readOpenedRound s).ok = 1 := by
  unfold readOpenedRound
  by_cases hc : (readCount s).ok = 0
  · simp [hc]
  · simp only [hc, beq_iff_eq, ↓reduceIte]; exact nrExtVecVec.ok01 _ _

theorem eb_prep : ElemBridge (fun s => (readPreprocessedOpt s).ok)
    (fun s => (readPreprocessedOpt s).val) (fun s => (readPreprocessedOpt s).rest)
    preprocessedRound PrepOk PrepRel := by
  intro bs h hC
  have hpr : ∀ (o : Option (Array (Array (Array GoldilocksExt3)))) (r : List UInt8),
      option openedRound bs = some (o, r) →
      preprocessedRound bs = (match o with
        | none => some (#[], r)
        | some x => if x.size = 0 then none else some (x, r)) := by
    intro o r ho
    unfold preprocessedRound
    rw [bind_apply_some ho]
    cases o with
    | none => rfl
    | some x => simp only; split <;> rfl
  have hu8 := readU8_ofBytes bs
  simp only [readPreprocessedOpt] at h hC ⊢
  cases hu : u8 bs with
  | none =>
    simp only [hu] at hu8
    simp [hu8] at h
  | some q =>
    obtain ⟨t, r1⟩ := q
    simp only [hu] at hu8
    rw [hu8] at h hC ⊢
    generalize hR : readOpenedRound (ofBytes r1) = R at h hC ⊢
    split at h
    · exact absurd rfl h
    rename_i hc0
    split at h
    · rename_i ht0
      simp only [hc0, ht0, ↓reduceIte] at hC ⊢
      have ht : t = 0 := beq_iff_eq.mp ht0
      subst ht
      have ho : option openedRound bs = some (none, r1) := by rw [option_eq, hu]; rfl
      exact ⟨#[], r1, by rw [hpr _ _ ho], rfl, rfl⟩
    rename_i ht0
    split at h
    · rename_i ht1
      simp only [hc0, ht0, ht1, ↓reduceIte] at hC ⊢
      have ht : t = 1 := beq_iff_eq.mp ht1
      subst ht
      obtain ⟨x, r, hp, hrel, hr⟩ := eb_round r1 (by simpa [hR] using h) (round_trivial _)
      simp only [hR] at hrel hr
      have ho : option openedRound bs = some (some x, r) := by
        rw [option_eq, hu]; simp [hp]
      have hne : x.size ≠ 0 := by
        intro hx
        have hlen := LRel.length_eq hrel
        rw [Array.size_eq_zero_iff.mp hx] at hlen
        revert hC
        cases hv : R.val with
        | nil => intro hC; exact hC
        | cons _ _ => intro _; rw [hv] at hlen; simp [openedRoundToList] at hlen
      exact ⟨x, r, by rw [hpr _ _ ho]; simp [hne], hrel, hr⟩
    · exact absurd rfl h

/-- The three one-root commitments of a shard proof are three `cap1` reads. -/
theorem readCommitments_caps {bs : List UInt8} (h : (readCommitments (ofBytes bs)).ok ≠ 0) :
    ∃ k0 s0 k1 s1 k2 s2, cap1 bs = some (k0, s0) ∧ cap1 s0 = some (k1, s1) ∧
      cap1 s1 = some (k2, s2) ∧ CapRel (readCommitments (ofBytes bs)).val.stage1 k0 ∧
      CapRel (readCommitments (ofBytes bs)).val.stage2 k1 ∧
      CapRel (readCommitments (ofBytes bs)).val.quotient k2 ∧
      (readCommitments (ofBytes bs)).rest = ofBytes s2 := by
  simp only [readCommitments] at h ⊢
  generalize hR0 : readMerkleCap (ofBytes bs) = R0 at h ⊢
  generalize hR1 : readMerkleCap R0.rest = R1 at h ⊢
  generalize hR2 : readMerkleCap R1.rest = R2 at h ⊢
  split at h
  · exact absurd rfl h
  rename_i hc0
  split at h
  · exact absurd rfl h
  rename_i hc1
  split at h
  · exact absurd rfl h
  rename_i hc2
  simp only [hc0, hc1, hc2]
  obtain ⟨k0, s0, hp0, hrel0, hr0⟩ := eb_cap bs (by simpa [hR0] using hc0) trivial
  simp only [hR0] at hrel0 hr0
  rw [hr0] at hR1
  obtain ⟨k1, s1, hp1, hrel1, hr1⟩ := eb_cap s0 (by simpa [hR1] using hc1) trivial
  simp only [hR1] at hrel1 hr1
  rw [hr1] at hR2
  obtain ⟨k2, s2, hp2, hrel2, hr2⟩ := eb_cap s1 (by simpa [hR2] using hc2) trivial
  simp only [hR2] at hrel2 hr2
  exact ⟨k0, s0, k1, s1, k2, s2, hp0, hp1, hp2, hrel0, hrel1, hrel2, hr2⟩

theorem eb_shard : ElemBridge (fun s => (readShardProof s).ok) (fun s => (readShardProof s).val)
    (fun s => (readShardProof s).rest) shardProof ShardOk ShardRel := by
  intro bs h hC
  simp only [readShardProof] at h hC ⊢
  generalize hRa : readU8Vec (ofBytes bs) = Ra at h hC ⊢
  generalize hRc : readCommitments Ra.rest = Rc at h hC ⊢
  generalize hR1 : readExtVec Rc.rest = R1 at h hC ⊢
  generalize hR2 : readU8Vec R1.rest = R2 at h hC ⊢
  generalize hR3 : readFriProof R2.rest = R3 at h hC ⊢
  generalize hR4 : readOpenedRound R3.rest = R4 at h hC ⊢
  generalize hR5 : readPreprocessedOpt R4.rest = R5 at h hC ⊢
  generalize hR6 : readOpenedRound R5.rest = R6 at h hC ⊢
  generalize hR7 : readOpenedRound R6.rest = R7 at h hC ⊢
  split at h
  · exact absurd rfl h
  rename_i hca
  split at h
  · exact absurd rfl h
  rename_i hcc
  split at h
  · exact absurd rfl h
  rename_i hc1
  split at h
  · exact absurd rfl h
  rename_i hc2
  split at h
  · exact absurd rfl h
  rename_i hc3
  split at h
  · exact absurd rfl h
  rename_i hc4
  split at h
  · exact absurd rfl h
  rename_i hc5
  split at h
  · exact absurd rfl h
  rename_i hc6
  split at h
  · exact absurd rfl h
  rename_i hc7
  simp only [hca, hcc, hc1, hc2, hc3, hc4, hc5, hc6, hc7, ShardOk] at hC ⊢
  obtain ⟨hCa, hCf, hCp⟩ := hC
  obtain ⟨va, ra, hpa, hrela, hra⟩ :=
    eb_bits bs (by simpa [hRa] using hca) (by simp only [hRa]; exact hCa)
  simp only [hRa] at hrela hra
  rw [hra] at hRc
  obtain ⟨k0, s0, k1, s1, k2, s2, hk0, hk1, hk2, hkr0, hkr1, hkr2, hks⟩ :=
    readCommitments_caps (bs := ra) (by simpa [hRc] using hcc)
  simp only [hRc] at hkr0 hkr1 hkr2 hks
  rw [hks] at hR1
  obtain ⟨v1, r1, hp1, hrel1, hr1⟩ := eb_exts s2 (by simpa [hR1] using hc1) (fun _ _ => trivial)
  simp only [hR1] at hrel1 hr1
  rw [hr1] at hR2
  obtain ⟨v2, r2, hp2, hrel2, hr2⟩ := eb_bytes r1 (by simpa [hR2] using hc2) (fun _ _ => trivial)
  simp only [hR2] at hrel2 hr2
  rw [hr2] at hR3
  obtain ⟨v3, r3, hp3, hrel3, hr3⟩ :=
    eb_fri r2 (by simpa [hR3] using hc3) (by simp only [hR3]; exact hCf)
  simp only [hR3] at hrel3 hr3
  rw [hr3] at hR4
  obtain ⟨v4, r4, hp4, hrel4, hr4⟩ := eb_round r3 (by simpa [hR4] using hc4) (round_trivial _)
  simp only [hR4] at hrel4 hr4
  rw [hr4] at hR5
  obtain ⟨v5, r5, hp5, hrel5, hr5⟩ :=
    eb_prep r4 (by simpa [hR5] using hc5) (by simp only [hR5]; exact hCp)
  simp only [hR5] at hrel5 hr5
  rw [hr5] at hR6
  obtain ⟨v6, r6, hp6, hrel6, hr6⟩ := eb_round r5 (by simpa [hR6] using hc6) (round_trivial _)
  simp only [hR6] at hrel6 hr6
  rw [hr6] at hR7
  obtain ⟨v7, r7, hp7, hrel7, hr7⟩ := eb_round r6 (by simpa [hR7] using hc7) (round_trivial _)
  simp only [hR7] at hrel7 hr7
  refine ⟨⟨va, k0, k1, k2, v1, v2, v4, v5, v6, v7, v3⟩, r7, ?_,
    ⟨hrela, hkr0, hkr1, hkr2, hrel1, hrel2, hrel3, hrel4, hrel5, hrel6, hrel7⟩, hr7⟩
  unfold shardProof
  rw [bind_apply_some hpa, bind_apply_some hk0, bind_apply_some hk1, bind_apply_some hk2,
    bind_apply_some hp1, bind_apply_some hp2, bind_apply_some hp3, bind_apply_some hp4,
    bind_apply_some hp5, bind_apply_some hp6, bind_apply_some hp7]; rfl

theorem u64ListAllLtP_iff : ∀ l : U64List, u64ListAllLtP l ≠ 0 → WordsOk l
  | .nil, _ => fun _ h => nomatch h
  | .cons x xs, h => by
    simp only [u64ListAllLtP] at h
    by_cases hx : glLtPBytes x = 1
    · simp only [hx, beq_self_eq_true, ↓reduceIte] at h
      intro e he
      simp only [u64ListToList, List.mem_cons] at he
      rcases he with rfl | he
      · exact hx
      · exact u64ListAllLtP_iff xs h e he
    · simp [hx, beq_iff_eq, ↓reduceIte] at h

theorem u64ListListAllLtP_iff : ∀ l : U64ListList, u64ListListAllLtP l ≠ 0 → Words2Ok l
  | .nil, _ => fun _ h => nomatch h
  | .cons x xs, h => by
    simp only [u64ListListAllLtP] at h
    by_cases hx : u64ListAllLtP x = 1
    · simp only [hx, beq_self_eq_true, ↓reduceIte] at h
      intro e he
      simp only [u64ListListToList, List.mem_cons] at he
      rcases he with rfl | he
      · exact u64ListAllLtP_iff _ (by rw [hx]; decide)
      · exact u64ListListAllLtP_iff xs h e he
    · simp [hx, beq_iff_eq, ↓reduceIte] at h

theorem eb_header : ElemBridge (fun s => (readShardHeader s).ok)
    (fun s => (readShardHeader s).val) (fun s => (readShardHeader s).rest) shardHeader
    HeaderOk HeaderRel := by
  intro bs h hC
  simp only [readShardHeader] at h hC ⊢
  generalize hR0 : readU8Vec (ofBytes bs) = R0 at h hC ⊢
  generalize hR1 : readMerkleCap R0.rest = R1 at h hC ⊢
  generalize hR2 : readU8Vec R1.rest = R2 at h hC ⊢
  generalize hR3 : readU64VecVec R2.rest = R3 at h hC ⊢
  split at h
  · exact absurd rfl h
  rename_i hc0
  split at h
  · exact absurd rfl h
  rename_i hc1
  split at h
  · exact absurd rfl h
  rename_i hc2
  split at h
  · exact absurd rfl h
  rename_i hc3
  split at h
  · exact absurd rfl h
  rename_i hc4
  simp only [hc0, hc1, hc2, hc3, hc4, HeaderOk] at hC ⊢
  obtain ⟨v0, r0, hp0, hrel0, hr0⟩ :=
    eb_bits bs (by simpa [hR0] using hc0) (by simp only [hR0]; exact hC)
  simp only [hR0] at hrel0 hr0
  rw [hr0] at hR1
  obtain ⟨v1, r1, hp1, hrel1, hr1⟩ := eb_cap r0 (by simpa [hR1] using hc1) trivial
  simp only [hR1] at hrel1 hr1
  rw [hr1] at hR2
  obtain ⟨v2, r2, hp2, hrel2, hr2⟩ := eb_bytes r1 (by simpa [hR2] using hc2) (fun _ _ => trivial)
  simp only [hR2] at hrel2 hr2
  rw [hr2] at hR3
  obtain ⟨v3, r3, hp3, hrel3, hr3⟩ := eb_words2 r2 (by simpa [hR3] using hc3)
    (by simp only [hR3]; exact u64ListListAllLtP_iff _ (by simpa using hc4))
  simp only [hR3] at hrel3 hr3
  refine ⟨{ active := v0, stage1Commit := v1, logDegrees := v2, claims := v3 }, r3, ?_,
    ⟨hrel0, hrel1, hrel2, hrel3⟩, hr3⟩
  unfold shardHeader
  rw [bind_apply_some hp0, bind_apply_some hp1, bind_apply_some hp2, bind_apply_some hp3]; rfl

theorem eb_message : ElemBridge (fun s => (readBatchMessage s).ok)
    (fun s => (readBatchMessage s).val) (fun s => (readBatchMessage s).rest) batchMessage
    (fun _ => True) MessageRel := by
  intro bs h _
  simp only [readBatchMessage] at h ⊢
  generalize hR0 : readU64Vec (ofBytes bs) = R0 at h ⊢
  generalize hR1 : readU64LE R0.rest = R1 at h ⊢
  split at h
  · exact absurd rfl h
  rename_i hc0
  split at h
  · exact absurd rfl h
  rename_i hc1
  simp only [hc0, hc1]
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc0
  obtain ⟨v0, r0, hp0, hrel0, hr0⟩ :=
    eb_words bs (by simpa [hR0] using hc0.1) (by simp only [hR0]; exact u64ListAllLtP_iff _ hc0.2)
  simp only [hR0] at hrel0 hr0
  rw [hr0] at hR1
  obtain ⟨v1, r1, hp1, hrel1, hr1⟩ := readU64LE_canonical_ofBytes (bs := r0) (by simpa [hR1] using hc1)
  simp only [hR1] at hrel1 hr1
  refine ⟨{ args := v0, multiplicity := v1 }, r1, ?_, ⟨hrel0, hrel1⟩, hr1⟩
  unfold batchMessage
  rw [bind_apply_some hp0, bind_apply_some hp1]; rfl

theorem eb_shards : ElemBridge (fun s => (readShardProofVec s).ok)
    (fun s => (readShardProofVec s).val) (fun s => (readShardProofVec s).rest)
    (vec shardProof) (fun v => ∀ e ∈ shardProofListToList v, ShardOk e)
    (fun v xs => LRel ShardRel (shardProofListToList v) xs.toList) :=
  vec_elemBridge nrShard eb_shard _ _ _ (fun s h => by simp [readShardProofVec, h])
    (fun s h => by simp [readShardProofVec, h, nrShard])

theorem eb_headers : ElemBridge (fun s => (readShardHeaderVec s).ok)
    (fun s => (readShardHeaderVec s).val) (fun s => (readShardHeaderVec s).rest)
    (vec shardHeader) (fun v => ∀ e ∈ shardHeaderListToList v, HeaderOk e)
    (fun v xs => LRel HeaderRel (shardHeaderListToList v) xs.toList) :=
  vec_elemBridge nrHeader eb_header _ _ _ (fun s h => by simp [readShardHeaderVec, h])
    (fun s h => by simp [readShardHeaderVec, h, nrHeader])

theorem eb_messages : ElemBridge (fun s => (readBatchMessageVec s).ok)
    (fun s => (readBatchMessageVec s).val) (fun s => (readBatchMessageVec s).rest)
    (vec batchMessage) (fun v => ∀ e ∈ batchMessageListToList v, True)
    (fun v xs => LRel MessageRel (batchMessageListToList v) xs.toList) :=
  vec_elemBridge nrMessage eb_message _ _ _ (fun s h => by simp [readBatchMessageVec, h])
    (fun s h => by simp [readBatchMessageVec, h, nrMessage])

/-! ## Batches -/

theorem readPinnedValues_ok01 (pinning : Nat) (s : ByteList) :
    (readPinnedValues pinning s).ok = 0 ∨ (readPinnedValues pinning s).ok = 1 := by
  unfold readPinnedValues
  split
  · exact readOpenedRound_ok01 s
  · exact Or.inr rfl

/-- The mirror's batch before its trailer is CertiFRI's `batch`; the trailer is the mirror's
`readPinnedValues` of the remaining bytes. -/
theorem readBatchProof_batch {pinning : Nat} {bs : List UInt8}
    (h : (readBatchProof pinning (ofBytes bs)).ok = 1)
    (hC : BatchCanonical (readBatchProof pinning (ofBytes bs)).val) :
    ∃ a r, batch bs = some (a, r) ∧ BatchRel (readBatchProof pinning (ofBytes bs)).val a ∧
      (readPinnedValues pinning (ofBytes r)).ok = 1 ∧
      (readPinnedValues pinning (ofBytes r)).rest = .nil ∧
      (readBatchProof pinning (ofBytes bs)).val.pinned =
        (readPinnedValues pinning (ofBytes r)).val := by
  simp only [readBatchProof] at h hC ⊢
  generalize hR0 : readShardHeaderVec (ofBytes bs) = R0 at h hC ⊢
  generalize hR1 : readBatchMessageVec R0.rest = R1 at h hC ⊢
  generalize hR2 : readShardProofVec R1.rest = R2 at h hC ⊢
  generalize hR3 : readPinnedValues pinning R2.rest = R3 at h hC ⊢
  split at h
  · simp at h
  rename_i hc0
  split at h
  · simp at h
  rename_i hc1
  split at h
  · simp at h
  rename_i hc2
  split at h
  · simp at h
  rename_i hc3
  split at h
  · simp at h
  rename_i hnil
  simp only [hc0, hc1, hc2, hc3, hnil, Bool.false_eq_true, ↓reduceIte] at hC ⊢
  obtain ⟨hCh, hCp⟩ := hC
  obtain ⟨v0, r0, hp0, hrel0, hr0⟩ :=
    eb_headers bs (by simpa [hR0] using hc0) (by simp only [hR0]; exact hCh)
  simp only [hR0] at hrel0 hr0
  rw [hr0] at hR1
  obtain ⟨v1, r1, hp1, hrel1, hr1⟩ :=
    eb_messages r0 (by simpa [hR1] using hc1) (fun _ _ => trivial)
  simp only [hR1] at hrel1 hr1
  rw [hr1] at hR2
  obtain ⟨v2, r2, hp2, hrel2, hr2⟩ :=
    eb_shards r1 (by simpa [hR2] using hc2) (by simp only [hR2]; exact hCp)
  simp only [hR2] at hrel2 hr2
  rw [hr2] at hR3
  have h3 : (readPinnedValues pinning (ofBytes r2)).ok = 1 :=
    (readPinnedValues_ok01 _ _).resolve_left (by rw [hR3]; simpa using hc3)
  refine ⟨{ preamble := { headers := v0, messages := v1 }, proofs := v2 }, r2, ?_,
    ⟨hrel0, hrel1, hrel2⟩, h3, by rw [hR3]; exact hnil, by rw [hR3]⟩
  unfold batch
  rw [bind_apply_some hp0, bind_apply_some hp1, bind_apply_some hp2]; rfl

/-- **Batch decoder agreement under pinning**: bytes `readBatchProof 1` accepts, whose decoded
batch meets `BatchCanonical`, are a pinned batch CertiFRI's `decodeBatchPinned` decodes, related
field by field. -/
theorem readBatchProof_decodeBatchPinned (b : ByteArray)
    (h : (readBatchProof 1 (ofBytes b.data.toList)).ok = 1)
    (hC : BatchCanonical (readBatchProof 1 (ofBytes b.data.toList)).val) :
    ∃ a, decodeBatchPinned b = some a ∧
      PinnedBatchRel (readBatchProof 1 (ofBytes b.data.toList)).val a := by
  generalize hbs : b.data.toList = bs at h hC ⊢
  obtain ⟨a, r, hb, hrel, hok, hrest, hpin⟩ := readBatchProof_batch h hC
  simp only [readPinnedValues, beq_self_eq_true, ↓reduceIte] at hok hrest hpin
  obtain ⟨x, r', hx, hxrel, hxr⟩ := eb_round r (by simp [hok]) (round_trivial _)
  simp only [hrest] at hxr
  have hr' : r' = [] := ofBytes_eq_nil hxr.symm
  subst hr'
  refine ⟨{ batch := a, pinned := x }, ?_, hrel, by rw [hpin]; exact hxrel⟩
  have : decodeBatchPinned b = runList pinnedBatch bs := by rw [← hbs]; rfl
  rw [this]
  unfold runList pinnedBatch
  have hx3 : vec (vec (vec ext3)) r = some (x, []) := hx
  rw [bind_apply_some hb, bind_apply_some hx3]; rfl

/-- **Batch decoder agreement without pinning**: bytes `readBatchProof 0` accepts, whose decoded
batch meets `BatchCanonical`, are a batch CertiFRI's `decodeBatch` decodes, related field by
field; the mirror reads no pinned values. -/
theorem readBatchProof_decodeBatch (b : ByteArray)
    (h : (readBatchProof 0 (ofBytes b.data.toList)).ok = 1)
    (hC : BatchCanonical (readBatchProof 0 (ofBytes b.data.toList)).val) :
    ∃ a, decodeBatch b = some a ∧ BatchRel (readBatchProof 0 (ofBytes b.data.toList)).val a ∧
      (readBatchProof 0 (ofBytes b.data.toList)).val.pinned = .nil := by
  generalize hbs : b.data.toList = bs at h hC ⊢
  obtain ⟨a, r, hb, hrel, _, hrest, hpin⟩ := readBatchProof_batch h hC
  simp only [readPinnedValues, Nat.zero_ne_one, beq_iff_eq, ↓reduceIte] at hrest hpin
  have hr : r = [] := ofBytes_eq_nil hrest
  subst hr
  refine ⟨a, ?_, hrel, hpin⟩
  have : decodeBatch b = runList batch bs := by rw [← hbs]; rfl
  rw [this]
  unfold runList
  rw [hb]

end WireBridge
