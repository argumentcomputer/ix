import IxCCAiur.Compression.Refine.Core

/-! # The batch-proof wire format: well-formedness and round trip (`Refine.Wire`)

The aggregator reads the proof bytes once, in `ProofDeserialize::read_batch`, and verifies the
parsed batch; its mirror is `StarkWire.readBatchProof pinning`. A child of an aggregation is
described by the batch it verified, so its proof bytes are the canonical encoding
`StarkWire.encodeBatchProof pinning` of that batch. This file states which batches the reader
accepts (`BatchProofOk pinning`, built from one `…Ok` predicate per reader: canonical field
elements, bytes below `256`, single-digest Merkle caps, counts below `2^32`) and proves the round
trip `readBatchProof_encode`: the reader returns every well-formed batch from its encoding, with
no bytes left. Each reader gets its own round-trip lemma (`read…_onto`), proved bottom-up; a
count is accepted only when it does not exceed the remaining bytes, which the length lemmas
(`len_…`, `mono_…`) supply. -/

set_option autoImplicit false

namespace Refine
open StarkWire

namespace Wire

@[simp] theorem byteListLen_nil : byteListLen .nil = 0 := rfl
@[simp] theorem byteListLen_cons (b : Nat) (r : ByteList) :
    byteListLen (.cons b r) = 1 + byteListLen r := rfl

@[simp] theorem byteListLen_u64BytesOnto (x : U64Bytes) (t : ByteList) :
    byteListLen (u64BytesOnto x t) = 8 + byteListLen t := by
  simp [u64BytesOnto]; omega

theorem readU64LE_onto {x : U64Bytes} (hx : U64Ok x) (t : ByteList) :
    readU64LE (u64BytesOnto x t) = { ok := 1, val := x, rest := t } := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  rcases x with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only at h0 h1 h2 h3 h4 h5 h6 h7
  have hsum : b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 +
      b4 / 256 + b5 / 256 + b6 / 256 + b7 / 256 = 0 :=
    (div256_sum8_eq_zero_iff _ _ _ _ _ _ _ _).mpr ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  simp [readU64LE, u64BytesOnto, hsum]

theorem u64Ok_ofU32 (n : Nat) : U64Ok (u64BytesOfU32 n) := by
  simp only [U64Ok, u64BytesOfU32, StarkWire.byteOf_eq]; omega

theorem readCount_onto {n : Nat} (hn : n < 2 ^ 32) {t : ByteList} (_hl : n ≤ byteListLen t) :
    readCount (encodeCountOnto n t) = { ok := 1, val := n, rest := t } := by
  simp only [readCount, encodeCountOnto, readU64LE_onto (u64Ok_ofU32 n)]
  have e : (u64BytesOfU32 n).b0 + 256 * (u64BytesOfU32 n).b1 + 65536 * (u64BytesOfU32 n).b2 +
      16777216 * (u64BytesOfU32 n).b3 = n := by simp only [u64BytesOfU32, StarkWire.byteOf_eq]; omega
  have z : (u64BytesOfU32 n).b4 + (u64BytesOfU32 n).b5 + (u64BytesOfU32 n).b6 +
      (u64BytesOfU32 n).b7 = 0 := rfl
  simp [e, z]

@[simp] theorem byteListLen_encodeCountOnto (n : Nat) (t : ByteList) :
    byteListLen (encodeCountOnto n t) = 8 + byteListLen t := by
  simp [encodeCountOnto]

theorem glPrime_eq : glPrime = 18446744069414584321 := rfl
theorem p_eq : p = 18446744069414584321 := rfl

theorem u64Ok_ofNat (n : Nat) : U64Ok (u64BytesOfNat n) := by
  simp only [U64Ok, u64BytesOfNat, StarkWire.byteOf_eq]; omega

theorem bytes4 (v : Nat) : v % 256 + 256 * (v / 256 % 256) + 65536 * (v / 256 / 256 % 256) +
    16777216 * (v / 256 / 256 / 256 % 256) = v % 4294967296 := by omega

theorem div4 (v : Nat) : v / 256 / 256 / 256 / 256 = v / 4294967296 := by
  simp only [Nat.div_div_eq_div_mul]

theorem glLtPBytes_ofNat {c : Nat} (hc : Canon c) : glLtPBytes (u64BytesOfNat c) = 1 := by
  unfold Canon at hc; rw [p_eq] at hc
  have e1 := bytes4 c
  have e2 := bytes4 (c / 4294967296)
  simp only [glLtPBytes, u64BytesOfNat, StarkWire.byteOf_eq, div4, beq_iff_eq]
  split
  · split
    · rfl
    · omega
  · rfl

theorem glValBytes_ofNat {c : Nat} (hc : Canon c) : glValBytes (u64BytesOfNat c) = c := by
  unfold Canon at hc; rw [p_eq] at hc
  simp only [glValBytes, u64BytesOfNat, StarkWire.byteOf_eq, glOfU32Pair, glAdd, glMul, glPrime_eq, div4, bytes4]
  have h1 : c / 4294967296 < 4294967296 := by omega
  rw [Nat.mod_eq_of_lt h1]
  have h2 : c / 4294967296 * 4294967296 < 18446744069414584321 := by omega
  rw [Nat.mod_eq_of_lt h2]
  have h3 : c % 4294967296 + c / 4294967296 * 4294967296 = c := by omega
  rw [h3, Nat.mod_eq_of_lt hc]

theorem readGlCanonical_onto {c : Nat} (hc : Canon c) (t : ByteList) :
    readGlCanonical (u64BytesOnto (u64BytesOfNat c) t) = { ok := 1, val := c, rest := t } := by
  simp [readGlCanonical, readU64LE_onto (u64Ok_ofNat c), glLtPBytes_ofNat hc,
    glValBytes_ofNat hc]


end Wire

/-! ## Well-formedness of the mirror's batch proofs -/

/-- The entries of a natural list are bytes. -/
def NatListBytes : NatList → Prop
  | .nil => True
  | .cons b r => b < 256 ∧ NatListBytes r

/-- A byte vector the reader accepts: bytes, fewer than `2^32` of them. -/
def U8VecOk (xs : NatList) : Prop := NatListBytes xs ∧ natListLen xs < 2 ^ 32

def U64ListAll : U64List → Prop
  | .nil => True
  | .cons x r => U64Ok x ∧ U64ListAll r

def U64VecOk (xs : U64List) : Prop := U64ListAll xs ∧ u64ListLen xs < 2 ^ 32

def U64ListListAll : U64ListList → Prop
  | .nil => True
  | .cons x r => U64VecOk x ∧ U64ListListAll r

def U64VecVecOk (xss : U64ListList) : Prop := U64ListListAll xss ∧ u64ListListLen xss < 2 ^ 32

def U64List3All : U64List3 → Prop
  | .nil => True
  | .cons x r => U64VecVecOk x ∧ U64List3All r

def U64VecVecVecOk (x : U64List3) : Prop := U64List3All x ∧ u64List3Len x < 2 ^ 32

def ExtListAll : ExtGlList → Prop
  | .nil => True
  | .cons x r => ExtOk x ∧ ExtListAll r

def ExtVecOk (xs : ExtGlList) : Prop := ExtListAll xs ∧ extGlListLen xs < 2 ^ 32

def ExtListListAll : ExtGlListList → Prop
  | .nil => True
  | .cons x r => ExtVecOk x ∧ ExtListListAll r

def ExtVecVecOk (x : ExtGlListList) : Prop := ExtListListAll x ∧ extGlListListLen x < 2 ^ 32

def OpenedRoundAll : OpenedRound → Prop
  | .nil => True
  | .cons x r => ExtVecVecOk x ∧ OpenedRoundAll r

def OpenedRoundOk (x : OpenedRound) : Prop := OpenedRoundAll x ∧ openedRoundLen x < 2 ^ 32

def DigestListAll : DigestBytesList → Prop
  | .nil => True
  | .cons x r => DigestOk x ∧ DigestListAll r

def DigestVecOk (x : DigestBytesList) : Prop := DigestListAll x ∧ digestBytesListLen x < 2 ^ 32

/-- A Merkle cap the proof reader accepts: exactly one digest. -/
def CapOk (c : DigestBytesList) : Prop := ∃ d, c = .cons d .nil ∧ DigestOk d

def CapListAll : MerkleCapList → Prop
  | .nil => True
  | .cons x r => CapOk x ∧ CapListAll r

def CapVecOk (x : MerkleCapList) : Prop := CapListAll x ∧ merkleCapListLen x < 2 ^ 32

def CommitmentsOk (c : Commitments) : Prop := CapOk c.stage1 ∧ CapOk c.stage2 ∧ CapOk c.quotient

def BatchOpeningOk (b : BatchMultiOpening) : Prop :=
  U64VecVecVecOk b.openedValues ∧ DigestVecOk b.openingProof

def BatchOpeningListAll : BatchMultiOpeningList → Prop
  | .nil => True
  | .cons x r => BatchOpeningOk x ∧ BatchOpeningListAll r

def BatchOpeningVecOk (x : BatchMultiOpeningList) : Prop :=
  BatchOpeningListAll x ∧ batchOpeningListLen x < 2 ^ 32

def CommitStepOk (s : CommitPhaseMultiStep) : Prop :=
  s.logArity < 256 ∧ ExtVecVecOk s.siblingValues ∧ DigestVecOk s.openingProof

def CommitStepListAll : CommitPhaseMultiStepList → Prop
  | .nil => True
  | .cons x r => CommitStepOk x ∧ CommitStepListAll r

def CommitStepVecOk (x : CommitPhaseMultiStepList) : Prop :=
  CommitStepListAll x ∧ commitStepListLen x < 2 ^ 32

def FriProofOk (f : FriProof) : Prop :=
  CapVecOk f.commitPhaseCommits ∧ U64VecOk f.commitPowWitnesses ∧
    BatchOpeningVecOk f.inputOpenings ∧ CommitStepVecOk f.commitPhaseOpenings ∧
    ExtVecOk f.finalPoly ∧ U64Ok f.queryPowWitness

def PrepOptOk : PreprocessedOpt → Prop
  | .noPreprocessed => True
  | .somePreprocessed r => OpenedRoundOk r

def ShardProofOk (q : ShardProof) : Prop :=
  U8VecOk q.active ∧ CommitmentsOk q.commitments ∧ ExtVecOk q.intermediateAccs ∧
    U8VecOk q.logDegrees ∧ FriProofOk q.openingProof ∧ OpenedRoundOk q.quotientOpened ∧
    PrepOptOk q.preprocessedOpened ∧ OpenedRoundOk q.stage1Opened ∧ OpenedRoundOk q.stage2Opened

def ShardProofListAll : ShardProofList → Prop
  | .nil => True
  | .cons x r => ShardProofOk x ∧ ShardProofListAll r

def ShardProofVecOk (x : ShardProofList) : Prop := ShardProofListAll x ∧ shardProofListLen x < 2 ^ 32

/-- A header the reader accepts: its claims are canonical field elements. -/
def ShardHeaderOk (s : ShardHeader) : Prop :=
  U8VecOk s.active ∧ CapOk s.stage1 ∧ U8VecOk s.logDegrees ∧ U64VecVecOk s.claims ∧
    u64ListListAllLtP s.claims = 1

def ShardHeaderListAll : ShardHeaderList → Prop
  | .nil => True
  | .cons x r => ShardHeaderOk x ∧ ShardHeaderListAll r

def ShardHeaderVecOk (x : ShardHeaderList) : Prop :=
  ShardHeaderListAll x ∧ shardHeaderListLen x < 2 ^ 32

/-- A message the reader accepts: canonical arguments and multiplicity. -/
def BatchMessageOk (m : BatchMessage) : Prop :=
  U64VecOk m.args ∧ u64ListAllLtP m.args = 1 ∧ U64Ok m.multiplicity ∧
    glLtPBytes m.multiplicity = 1

def BatchMessageListAll : BatchMessageList → Prop
  | .nil => True
  | .cons x r => BatchMessageOk x ∧ BatchMessageListAll r

def BatchMessageVecOk (x : BatchMessageList) : Prop :=
  BatchMessageListAll x ∧ batchMessageListLen x < 2 ^ 32

/-- **A well-formed batch proof** for a key with stage-1 pinning flag `pinning`: every part is
one `readBatchProof pinning` accepts, and the pinned values are empty without pinning. -/
def BatchProofOk (pinning : Nat) (b : BatchProof) : Prop :=
  ShardHeaderVecOk b.headers ∧ BatchMessageVecOk b.messages ∧ ShardProofVecOk b.proofs ∧
    (if pinning = 1 then OpenedRoundOk b.pinned else b.pinned = .nil)

namespace Wire

/-! ## Encoded lengths -/

theorem len_u8Body : ∀ (xs : NatList) (t : ByteList),
    natListLen xs + byteListLen t ≤ byteListLen (encodeU8VecBodyOnto xs t)
  | .nil, t => by simp [natListLen, encodeU8VecBodyOnto]
  | .cons _ r, t => by
    have := len_u8Body r t
    simp only [natListLen, encodeU8VecBodyOnto, byteListLen_cons]; omega

theorem len_u64Body : ∀ (xs : U64List) (t : ByteList),
    u64ListLen xs + byteListLen t ≤ byteListLen (u64ListOnto xs t)
  | .nil, t => by simp [u64ListLen, u64ListOnto]
  | .cons _ r, t => by
    have := len_u64Body r t
    simp only [u64ListLen, u64ListOnto, byteListLen_u64BytesOnto]; omega

theorem len_u64Vec (xs : U64List) (t : ByteList) :
    1 + byteListLen t ≤ byteListLen (encodeU64ListWithLenOnto xs t) := by
  have := len_u64Body xs t
  simp only [encodeU64ListWithLenOnto, byteListLen_encodeCountOnto]; omega

theorem len_u64VecVecBody : ∀ (xs : U64ListList) (t : ByteList),
    u64ListListLen xs + byteListLen t ≤ byteListLen (encodeClaimsBodyOnto xs t)
  | .nil, t => by simp [u64ListListLen, encodeClaimsBodyOnto]
  | .cons x r, t => by
    have := len_u64VecVecBody r t
    have := len_u64Vec x (encodeClaimsBodyOnto r t)
    simp only [u64ListListLen, encodeClaimsBodyOnto]; omega

theorem len_u64VecVec (xs : U64ListList) (t : ByteList) :
    1 + byteListLen t ≤ byteListLen (encodeU64ListListOnto xs t) := by
  have := len_u64VecVecBody xs t
  simp only [encodeU64ListListOnto, byteListLen_encodeCountOnto]; omega

theorem len_u64List3Body : ∀ (xs : U64List3) (t : ByteList),
    u64List3Len xs + byteListLen t ≤ byteListLen (encodeU64List3BodyOnto xs t)
  | .nil, t => by simp [u64List3Len, encodeU64List3BodyOnto]
  | .cons x r, t => by
    have := len_u64List3Body r t
    have := len_u64VecVec x (encodeU64List3BodyOnto r t)
    simp only [u64List3Len, encodeU64List3BodyOnto]; omega

theorem len_u64List3 (xs : U64List3) (t : ByteList) :
    1 + byteListLen t ≤ byteListLen (encodeU64List3Onto xs t) := by
  have := len_u64List3Body xs t
  simp only [encodeU64List3Onto, byteListLen_encodeCountOnto]; omega

theorem len_extBody : ∀ (xs : ExtGlList) (t : ByteList),
    extGlListLen xs + byteListLen t ≤ byteListLen (encodeExtVecBodyOnto xs t)
  | .nil, t => by simp [extGlListLen, encodeExtVecBodyOnto]
  | .cons _ r, t => by
    have := len_extBody r t
    simp only [extGlListLen, encodeExtVecBodyOnto, encodeExtGlOnto, byteListLen_u64BytesOnto]
    omega

theorem len_extVec (xs : ExtGlList) (t : ByteList) :
    1 + byteListLen t ≤ byteListLen (encodeExtVecOnto xs t) := by
  have := len_extBody xs t
  simp only [encodeExtVecOnto, byteListLen_encodeCountOnto]; omega

theorem len_extVecVecBody : ∀ (xs : ExtGlListList) (t : ByteList),
    extGlListListLen xs + byteListLen t ≤ byteListLen (encodeExtVecVecBodyOnto xs t)
  | .nil, t => by simp [extGlListListLen, encodeExtVecVecBodyOnto]
  | .cons x r, t => by
    have := len_extVecVecBody r t
    have := len_extVec x (encodeExtVecVecBodyOnto r t)
    simp only [extGlListListLen, encodeExtVecVecBodyOnto]; omega

theorem len_extVecVec (xs : ExtGlListList) (t : ByteList) :
    1 + byteListLen t ≤ byteListLen (encodeExtVecVecOnto xs t) := by
  have := len_extVecVecBody xs t
  simp only [encodeExtVecVecOnto, byteListLen_encodeCountOnto]; omega

theorem len_roundBody : ∀ (xs : OpenedRound) (t : ByteList),
    openedRoundLen xs + byteListLen t ≤ byteListLen (encodeOpenedRoundBodyOnto xs t)
  | .nil, t => by simp [openedRoundLen, encodeOpenedRoundBodyOnto]
  | .cons x r, t => by
    have := len_roundBody r t
    have := len_extVecVec x (encodeOpenedRoundBodyOnto r t)
    simp only [openedRoundLen, encodeOpenedRoundBodyOnto]; omega

theorem len_round (xs : OpenedRound) (t : ByteList) :
    1 + byteListLen t ≤ byteListLen (encodeOpenedRoundOnto xs t) := by
  have := len_roundBody xs t
  simp only [encodeOpenedRoundOnto, byteListLen_encodeCountOnto]; omega

theorem len_digestBody : ∀ (xs : DigestBytesList) (t : ByteList),
    digestBytesListLen xs + byteListLen t ≤ byteListLen (encodeDigestVecBodyOnto xs t)
  | .nil, t => by simp [digestBytesListLen, encodeDigestVecBodyOnto]
  | .cons _ r, t => by
    have := len_digestBody r t
    simp only [digestBytesListLen, encodeDigestVecBodyOnto, digestBytesOnto,
      byteListLen_u64BytesOnto]
    omega

theorem len_digestVec (xs : DigestBytesList) (t : ByteList) :
    1 + byteListLen t ≤ byteListLen (encodeDigestVecOnto xs t) := by
  have := len_digestBody xs t
  simp only [encodeDigestVecOnto, byteListLen_encodeCountOnto]; omega

theorem len_capBody : ∀ (xs : MerkleCapList) (t : ByteList),
    merkleCapListLen xs + byteListLen t ≤ byteListLen (encodeCapVecBodyOnto xs t)
  | .nil, t => by simp [merkleCapListLen, encodeCapVecBodyOnto]
  | .cons x r, t => by
    have := len_capBody r t
    have := len_digestVec x (encodeCapVecBodyOnto r t)
    simp only [merkleCapListLen, encodeCapVecBodyOnto]; omega

theorem len_batchOpeningsBody : ∀ (xs : BatchMultiOpeningList) (t : ByteList),
    batchOpeningListLen xs + byteListLen t ≤ byteListLen (encodeBatchOpeningsBodyOnto xs t)
  | .nil, t => by simp [batchOpeningListLen, encodeBatchOpeningsBodyOnto]
  | .cons x r, t => by
    have := len_batchOpeningsBody r t
    have := len_digestVec x.openingProof (encodeBatchOpeningsBodyOnto r t)
    have := len_u64List3 x.openedValues
      (encodeDigestVecOnto x.openingProof (encodeBatchOpeningsBodyOnto r t))
    simp only [batchOpeningListLen, encodeBatchOpeningsBodyOnto]; omega

theorem len_commitStepsBody : ∀ (xs : CommitPhaseMultiStepList) (t : ByteList),
    commitStepListLen xs + byteListLen t ≤ byteListLen (encodeCommitStepsBodyOnto xs t)
  | .nil, t => by simp [commitStepListLen, encodeCommitStepsBodyOnto]
  | .cons x r, t => by
    have := len_commitStepsBody r t
    have := len_digestVec x.openingProof (encodeCommitStepsBodyOnto r t)
    have := len_extVecVec x.siblingValues
      (encodeDigestVecOnto x.openingProof (encodeCommitStepsBodyOnto r t))
    simp only [commitStepListLen, encodeCommitStepsBodyOnto, byteListLen_cons]; omega

theorem len_u8Vec (xs : NatList) (t : ByteList) :
    1 + byteListLen t ≤ byteListLen (encodeU8VecOnto xs t) := by
  have := len_u8Body xs t
  simp only [encodeU8VecOnto, byteListLen_encodeCountOnto]; omega

theorem len_headersBody : ∀ (xs : ShardHeaderList) (t : ByteList),
    shardHeaderListLen xs + byteListLen t ≤ byteListLen (encodeHeadersBodyOnto xs t)
  | .nil, t => by simp [shardHeaderListLen, encodeHeadersBodyOnto]
  | .cons x r, t => by
    have := len_headersBody r t
    have := len_u64VecVec x.claims (encodeHeadersBodyOnto r t)
    have := len_u8Vec x.logDegrees (encodeU64ListListOnto x.claims (encodeHeadersBodyOnto r t))
    have := len_digestVec x.stage1 (encodeU8VecOnto x.logDegrees
      (encodeU64ListListOnto x.claims (encodeHeadersBodyOnto r t)))
    have := len_u8Vec x.active (encodeDigestVecOnto x.stage1 (encodeU8VecOnto x.logDegrees
      (encodeU64ListListOnto x.claims (encodeHeadersBodyOnto r t))))
    simp only [shardHeaderListLen, encodeHeadersBodyOnto]; omega

theorem len_messagesBody : ∀ (xs : BatchMessageList) (t : ByteList),
    batchMessageListLen xs + byteListLen t ≤ byteListLen (encodeMessagesBodyOnto xs t)
  | .nil, t => by simp [batchMessageListLen, encodeMessagesBodyOnto]
  | .cons x r, t => by
    have := len_messagesBody r t
    have := len_u64Vec x.args (u64BytesOnto x.multiplicity (encodeMessagesBodyOnto r t))
    simp only [batchMessageListLen, encodeMessagesBodyOnto, byteListLen_u64BytesOnto] at *
    omega

theorem mono_u8Vec (x : NatList) (t : ByteList) : byteListLen t ≤ byteListLen (encodeU8VecOnto x t) := by
  have := len_u8Vec x t; omega
theorem mono_digestVec (x : DigestBytesList) (t : ByteList) :
    byteListLen t ≤ byteListLen (encodeDigestVecOnto x t) := by
  have := len_digestVec x t; omega
theorem mono_extVec (x : ExtGlList) (t : ByteList) :
    byteListLen t ≤ byteListLen (encodeExtVecOnto x t) := by
  have := len_extVec x t; omega
theorem mono_round (x : OpenedRound) (t : ByteList) :
    byteListLen t ≤ byteListLen (encodeOpenedRoundOnto x t) := by
  have := len_round x t; omega
theorem mono_u64Vec (x : U64List) (t : ByteList) :
    byteListLen t ≤ byteListLen (encodeU64ListWithLenOnto x t) := by
  have := len_u64Vec x t; omega
theorem mono_u64VecVec (x : U64ListList) (t : ByteList) :
    byteListLen t ≤ byteListLen (encodeU64ListListOnto x t) := by
  have := len_u64VecVec x t; omega
theorem mono_capVec (x : MerkleCapList) (t : ByteList) :
    byteListLen t ≤ byteListLen (encodeCapVecOnto x t) := by
  have := len_capBody x t; simp only [encodeCapVecOnto, byteListLen_encodeCountOnto]; omega
theorem mono_batchOpenings (x : BatchMultiOpeningList) (t : ByteList) :
    byteListLen t ≤ byteListLen (encodeBatchOpeningsOnto x t) := by
  have := len_batchOpeningsBody x t
  simp only [encodeBatchOpeningsOnto, byteListLen_encodeCountOnto]; omega
theorem mono_commitSteps (x : CommitPhaseMultiStepList) (t : ByteList) :
    byteListLen t ≤ byteListLen (encodeCommitStepsOnto x t) := by
  have := len_commitStepsBody x t
  simp only [encodeCommitStepsOnto, byteListLen_encodeCountOnto]; omega
theorem mono_u64Bytes (x : U64Bytes) (t : ByteList) :
    byteListLen t ≤ byteListLen (u64BytesOnto x t) := by
  simp only [byteListLen_u64BytesOnto]; omega
theorem mono_fri (x : FriProof) (t : ByteList) :
    byteListLen t ≤ byteListLen (encodeFriProofOnto x t) := by
  simp only [encodeFriProofOnto]
  exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (mono_u64Bytes _ _) (mono_extVec _ _))
    (mono_commitSteps _ _)) (mono_batchOpenings _ _)) (mono_u64Vec _ _)) (mono_capVec _ _)
theorem mono_prepOpt (x : PreprocessedOpt) (t : ByteList) :
    byteListLen t ≤ byteListLen (encodePrepOptOnto x t) := by
  cases x with
  | noPreprocessed => simp [encodePrepOptOnto]
  | somePreprocessed r =>
    have := mono_round r t; simp only [encodePrepOptOnto, byteListLen_cons]; omega

theorem len_proofsBody : ∀ (xs : ShardProofList) (t : ByteList),
    shardProofListLen xs + byteListLen t ≤ byteListLen (encodeShardProofsBodyOnto xs t)
  | .nil, t => by simp [shardProofListLen, encodeShardProofsBodyOnto]
  | .cons x r, t => by
    have ih := len_proofsBody r t
    simp only [shardProofListLen, encodeShardProofsBodyOnto, Nat.add_assoc]
    refine Nat.le_trans (Nat.add_le_add_left ?_ 1) (len_u8Vec _ _)
    refine Nat.le_trans ?_ (mono_digestVec _ _)
    refine Nat.le_trans ?_ (mono_digestVec _ _)
    refine Nat.le_trans ?_ (mono_digestVec _ _)
    refine Nat.le_trans ?_ (mono_extVec _ _)
    refine Nat.le_trans ?_ (mono_u8Vec _ _)
    refine Nat.le_trans ?_ (mono_fri _ _)
    refine Nat.le_trans ?_ (mono_round _ _)
    refine Nat.le_trans ?_ (mono_prepOpt _ _)
    refine Nat.le_trans ?_ (mono_round _ _)
    refine Nat.le_trans ?_ (mono_round _ _)
    exact ih

/-! ## Round trips, reader by reader -/

theorem readU8_cons {b : Nat} (hb : b < 256) (t : ByteList) :
    readU8 (.cons b t) = { ok := 1, val := b, rest := t } := by
  simp [readU8, hb]

theorem readU8VecN_onto : ∀ (xs : NatList) (t : ByteList), NatListBytes xs →
    readU8VecN (encodeU8VecBodyOnto xs t) (natListLen xs) = { ok := 1, val := xs, rest := t }
  | .nil, t, _ => by simp [readU8VecN, encodeU8VecBodyOnto, natListLen]
  | .cons b r, t, ⟨hb, hr⟩ => by
    rw [natListLen, Nat.add_comm]
    simp [readU8VecN, encodeU8VecBodyOnto, Nat.mod_eq_of_lt hb, readU8_cons hb,
      readU8VecN_onto r t hr]

theorem readU8Vec_onto {xs : NatList} (hx : U8VecOk xs) (t : ByteList) :
    readU8Vec (encodeU8VecOnto xs t) = { ok := 1, val := xs, rest := t } := by
  have := len_u8Body xs t
  simp [readU8Vec, encodeU8VecOnto, readCount_onto hx.2 (Nat.le_trans (Nat.le_add_right _ _) this), readU8VecN_onto xs t hx.1]

theorem readU64VecN_onto : ∀ (xs : U64List) (t : ByteList), U64ListAll xs →
    readU64VecN (u64ListOnto xs t) (u64ListLen xs) = { ok := 1, val := xs, rest := t }
  | .nil, t, _ => by simp [readU64VecN, u64ListOnto, u64ListLen]
  | .cons x r, t, ⟨hx, hr⟩ => by
    rw [u64ListLen, Nat.add_comm]
    simp [readU64VecN, u64ListOnto, readU64LE_onto hx, readU64VecN_onto r t hr]

theorem readU64Vec_onto {xs : U64List} (hx : U64VecOk xs) (t : ByteList) :
    readU64Vec (encodeU64ListWithLenOnto xs t) = { ok := 1, val := xs, rest := t } := by
  have := len_u64Body xs t
  simp [readU64Vec, encodeU64ListWithLenOnto, readCount_onto hx.2 (Nat.le_trans (Nat.le_add_right _ _) this),
    readU64VecN_onto xs t hx.1]

theorem readU64VecVecN_onto : ∀ (xs : U64ListList) (t : ByteList), U64ListListAll xs →
    readU64VecVecN (encodeClaimsBodyOnto xs t) (u64ListListLen xs) =
      { ok := 1, val := xs, rest := t }
  | .nil, t, _ => by simp [readU64VecVecN, encodeClaimsBodyOnto, u64ListListLen]
  | .cons x r, t, ⟨hx, hr⟩ => by
    rw [u64ListListLen, Nat.add_comm]
    simp [readU64VecVecN, encodeClaimsBodyOnto, readU64Vec_onto hx, readU64VecVecN_onto r t hr]

theorem readU64VecVec_onto {xs : U64ListList} (hx : U64VecVecOk xs) (t : ByteList) :
    readU64VecVec (encodeU64ListListOnto xs t) = { ok := 1, val := xs, rest := t } := by
  have := len_u64VecVecBody xs t
  simp [readU64VecVec, encodeU64ListListOnto, readCount_onto hx.2 (Nat.le_trans (Nat.le_add_right _ _) this),
    readU64VecVecN_onto xs t hx.1]

theorem readU64VecVecVecN_onto : ∀ (xs : U64List3) (t : ByteList), U64List3All xs →
    readU64VecVecVecN (encodeU64List3BodyOnto xs t) (u64List3Len xs) =
      { ok := 1, val := xs, rest := t }
  | .nil, t, _ => by simp [readU64VecVecVecN, encodeU64List3BodyOnto, u64List3Len]
  | .cons x r, t, ⟨hx, hr⟩ => by
    rw [u64List3Len, Nat.add_comm]
    simp [readU64VecVecVecN, encodeU64List3BodyOnto, readU64VecVec_onto hx,
      readU64VecVecVecN_onto r t hr]

theorem readU64VecVecVec_onto {xs : U64List3} (hx : U64VecVecVecOk xs) (t : ByteList) :
    readU64VecVecVec (encodeU64List3Onto xs t) = { ok := 1, val := xs, rest := t } := by
  have := len_u64List3Body xs t
  simp [readU64VecVecVec, encodeU64List3Onto, readCount_onto hx.2 (Nat.le_trans (Nat.le_add_right _ _) this),
    readU64VecVecVecN_onto xs t hx.1]

theorem readExtGl_onto {e : ExtGl} (he : ExtOk e) (t : ByteList) :
    readExtGl (encodeExtGlOnto e t) = { ok := 1, val := e, rest := t } := by
  obtain ⟨h0, h1, h2⟩ := he
  simp [readExtGl, encodeExtGlOnto, readGlCanonical_onto h0, readGlCanonical_onto h1,
    readGlCanonical_onto h2]

theorem readExtVecN_onto : ∀ (xs : ExtGlList) (t : ByteList), ExtListAll xs →
    readExtVecN (encodeExtVecBodyOnto xs t) (extGlListLen xs) = { ok := 1, val := xs, rest := t }
  | .nil, t, _ => by simp [readExtVecN, encodeExtVecBodyOnto, extGlListLen]
  | .cons x r, t, ⟨hx, hr⟩ => by
    rw [extGlListLen, Nat.add_comm]
    simp [readExtVecN, encodeExtVecBodyOnto, readExtGl_onto hx, readExtVecN_onto r t hr]

theorem readExtVec_onto {xs : ExtGlList} (hx : ExtVecOk xs) (t : ByteList) :
    readExtVec (encodeExtVecOnto xs t) = { ok := 1, val := xs, rest := t } := by
  have := len_extBody xs t
  simp [readExtVec, encodeExtVecOnto, readCount_onto hx.2 (Nat.le_trans (Nat.le_add_right _ _) this), readExtVecN_onto xs t hx.1]

theorem readExtVecVecN_onto : ∀ (xs : ExtGlListList) (t : ByteList), ExtListListAll xs →
    readExtVecVecN (encodeExtVecVecBodyOnto xs t) (extGlListListLen xs) =
      { ok := 1, val := xs, rest := t }
  | .nil, t, _ => by simp [readExtVecVecN, encodeExtVecVecBodyOnto, extGlListListLen]
  | .cons x r, t, ⟨hx, hr⟩ => by
    rw [extGlListListLen, Nat.add_comm]
    simp [readExtVecVecN, encodeExtVecVecBodyOnto, readExtVec_onto hx, readExtVecVecN_onto r t hr]

theorem readExtVecVec_onto {xs : ExtGlListList} (hx : ExtVecVecOk xs) (t : ByteList) :
    readExtVecVec (encodeExtVecVecOnto xs t) = { ok := 1, val := xs, rest := t } := by
  have := len_extVecVecBody xs t
  simp [readExtVecVec, encodeExtVecVecOnto, readCount_onto hx.2 (Nat.le_trans (Nat.le_add_right _ _) this),
    readExtVecVecN_onto xs t hx.1]

theorem readOpenedRoundN_onto : ∀ (xs : OpenedRound) (t : ByteList), OpenedRoundAll xs →
    readOpenedRoundN (encodeOpenedRoundBodyOnto xs t) (openedRoundLen xs) =
      { ok := 1, val := xs, rest := t }
  | .nil, t, _ => by simp [readOpenedRoundN, encodeOpenedRoundBodyOnto, openedRoundLen]
  | .cons x r, t, ⟨hx, hr⟩ => by
    rw [openedRoundLen, Nat.add_comm]
    simp [readOpenedRoundN, encodeOpenedRoundBodyOnto, readExtVecVec_onto hx,
      readOpenedRoundN_onto r t hr]

theorem readOpenedRound_onto {xs : OpenedRound} (hx : OpenedRoundOk xs) (t : ByteList) :
    readOpenedRound (encodeOpenedRoundOnto xs t) = { ok := 1, val := xs, rest := t } := by
  have := len_roundBody xs t
  simp [readOpenedRound, encodeOpenedRoundOnto, readCount_onto hx.2 (Nat.le_trans (Nat.le_add_right _ _) this),
    readOpenedRoundN_onto xs t hx.1]

theorem readDigest_onto {d : DigestBytes} (hd : DigestOk d) (t : ByteList) :
    readDigest (digestBytesOnto d t) = { ok := 1, val := d, rest := t } := by
  obtain ⟨h0, h1, h2, h3⟩ := hd
  simp [readDigest, digestBytesOnto, readU64LE_onto h0, readU64LE_onto h1, readU64LE_onto h2,
    readU64LE_onto h3]

theorem readDigestVecN_onto : ∀ (xs : DigestBytesList) (t : ByteList), DigestListAll xs →
    readDigestVecN (encodeDigestVecBodyOnto xs t) (digestBytesListLen xs) =
      { ok := 1, val := xs, rest := t }
  | .nil, t, _ => by simp [readDigestVecN, encodeDigestVecBodyOnto, digestBytesListLen]
  | .cons x r, t, ⟨hx, hr⟩ => by
    rw [digestBytesListLen, Nat.add_comm]
    simp [readDigestVecN, encodeDigestVecBodyOnto, readDigest_onto hx, readDigestVecN_onto r t hr]

theorem readDigestVec_onto {xs : DigestBytesList} (hx : DigestVecOk xs) (t : ByteList) :
    readDigestVec (encodeDigestVecOnto xs t) = { ok := 1, val := xs, rest := t } := by
  have := len_digestBody xs t
  simp [readDigestVec, encodeDigestVecOnto, readCount_onto hx.2 (Nat.le_trans (Nat.le_add_right _ _) this),
    readDigestVecN_onto xs t hx.1]

theorem readMerkleCap_onto {c : DigestBytesList} (hc : CapOk c) (t : ByteList) :
    readMerkleCap (encodeDigestVecOnto c t) = { ok := 1, val := c, rest := t } := by
  obtain ⟨d, rfl, hd⟩ := hc
  have rc : readCount (encodeCountOnto 1 (digestBytesOnto d t)) =
      { ok := 1, val := 1, rest := digestBytesOnto d t } :=
    readCount_onto (by decide) (by simp only [digestBytesOnto, byteListLen_u64BytesOnto]; omega)
  simp [readMerkleCap, encodeDigestVecOnto, digestBytesListLen, encodeDigestVecBodyOnto, rc,
    readDigest_onto hd]

theorem readMerkleCapVecN_onto : ∀ (xs : MerkleCapList) (t : ByteList), CapListAll xs →
    readMerkleCapVecN (encodeCapVecBodyOnto xs t) (merkleCapListLen xs) =
      { ok := 1, val := xs, rest := t }
  | .nil, t, _ => by simp [readMerkleCapVecN, encodeCapVecBodyOnto, merkleCapListLen]
  | .cons x r, t, ⟨hx, hr⟩ => by
    rw [merkleCapListLen, Nat.add_comm]
    simp [readMerkleCapVecN, encodeCapVecBodyOnto, readMerkleCap_onto hx,
      readMerkleCapVecN_onto r t hr]

theorem readMerkleCapVec_onto {xs : MerkleCapList} (hx : CapVecOk xs) (t : ByteList) :
    readMerkleCapVec (encodeCapVecOnto xs t) = { ok := 1, val := xs, rest := t } := by
  have := len_capBody xs t
  simp [readMerkleCapVec, encodeCapVecOnto, readCount_onto hx.2 (Nat.le_trans (Nat.le_add_right _ _) this),
    readMerkleCapVecN_onto xs t hx.1]

theorem readCommitments_onto {c : Commitments} (hc : CommitmentsOk c) (t : ByteList) :
    readCommitments (encodeDigestVecOnto c.stage1 (encodeDigestVecOnto c.stage2
      (encodeDigestVecOnto c.quotient t))) = { ok := 1, val := c, rest := t } := by
  obtain ⟨h1, h2, h3⟩ := hc
  simp [readCommitments, readMerkleCap_onto h1, readMerkleCap_onto h2, readMerkleCap_onto h3]

theorem readBatchOpening_onto {b : BatchMultiOpening} (hb : BatchOpeningOk b) (t : ByteList) :
    readBatchOpening (encodeU64List3Onto b.openedValues (encodeDigestVecOnto b.openingProof t)) =
      { ok := 1, val := b, rest := t } := by
  simp [readBatchOpening, readU64VecVecVec_onto hb.1, readDigestVec_onto hb.2]

theorem readBatchOpeningVecN_onto : ∀ (xs : BatchMultiOpeningList) (t : ByteList),
    BatchOpeningListAll xs →
    readBatchOpeningVecN (encodeBatchOpeningsBodyOnto xs t) (batchOpeningListLen xs) =
      { ok := 1, val := xs, rest := t }
  | .nil, t, _ => by simp [readBatchOpeningVecN, encodeBatchOpeningsBodyOnto, batchOpeningListLen]
  | .cons x r, t, ⟨hx, hr⟩ => by
    rw [batchOpeningListLen, Nat.add_comm]
    simp [readBatchOpeningVecN, encodeBatchOpeningsBodyOnto, readBatchOpening_onto hx,
      readBatchOpeningVecN_onto r t hr]

theorem readBatchOpeningVec_onto {xs : BatchMultiOpeningList} (hx : BatchOpeningVecOk xs)
    (t : ByteList) :
    readBatchOpeningVec (encodeBatchOpeningsOnto xs t) = { ok := 1, val := xs, rest := t } := by
  have := len_batchOpeningsBody xs t
  simp [readBatchOpeningVec, encodeBatchOpeningsOnto, readCount_onto hx.2 (Nat.le_trans (Nat.le_add_right _ _) this),
    readBatchOpeningVecN_onto xs t hx.1]

theorem readCommitPhaseStep_onto {s : CommitPhaseMultiStep} (hs : CommitStepOk s) (t : ByteList) :
    readCommitPhaseStep (.cons (s.logArity % 256) (encodeExtVecVecOnto s.siblingValues
      (encodeDigestVecOnto s.openingProof t))) = { ok := 1, val := s, rest := t } := by
  obtain ⟨h0, h1, h2⟩ := hs
  simp [readCommitPhaseStep, Nat.mod_eq_of_lt h0, readU8_cons h0, readExtVecVec_onto h1,
    readDigestVec_onto h2]

theorem readCommitPhaseStepVecN_onto : ∀ (xs : CommitPhaseMultiStepList) (t : ByteList),
    CommitStepListAll xs →
    readCommitPhaseStepVecN (encodeCommitStepsBodyOnto xs t) (commitStepListLen xs) =
      { ok := 1, val := xs, rest := t }
  | .nil, t, _ => by simp [readCommitPhaseStepVecN, encodeCommitStepsBodyOnto, commitStepListLen]
  | .cons x r, t, ⟨hx, hr⟩ => by
    rw [commitStepListLen, Nat.add_comm]
    simp only [readCommitPhaseStepVecN, encodeCommitStepsBodyOnto, readCommitPhaseStep_onto hx,
      readCommitPhaseStepVecN_onto r t hr]
    rfl

theorem readCommitPhaseStepVec_onto {xs : CommitPhaseMultiStepList} (hx : CommitStepVecOk xs)
    (t : ByteList) :
    readCommitPhaseStepVec (encodeCommitStepsOnto xs t) = { ok := 1, val := xs, rest := t } := by
  have := len_commitStepsBody xs t
  simp [readCommitPhaseStepVec, encodeCommitStepsOnto, readCount_onto hx.2 (Nat.le_trans (Nat.le_add_right _ _) this),
    readCommitPhaseStepVecN_onto xs t hx.1]

theorem readFriProof_onto {f : FriProof} (hf : FriProofOk f) (t : ByteList) :
    readFriProof (encodeFriProofOnto f t) = { ok := 1, val := f, rest := t } := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hf
  simp [readFriProof, encodeFriProofOnto, readMerkleCapVec_onto h0, readU64Vec_onto h1,
    readBatchOpeningVec_onto h2, readCommitPhaseStepVec_onto h3, readExtVec_onto h4,
    readU64LE_onto h5]

theorem readPreprocessedOpt_onto {x : PreprocessedOpt} (hx : PrepOptOk x) (t : ByteList) :
    readPreprocessedOpt (encodePrepOptOnto x t) = { ok := 1, val := x, rest := t } := by
  cases x with
  | noPreprocessed => simp [readPreprocessedOpt, encodePrepOptOnto, readU8_cons]
  | somePreprocessed r =>
    simp [readPreprocessedOpt, encodePrepOptOnto, readU8_cons, readOpenedRound_onto hx]

/-- The encoding of one shard proof, as `encodeShardProofsBodyOnto` writes it. -/
def encodeShardProofOnto (q : ShardProof) (t : ByteList) : ByteList :=
  encodeU8VecOnto q.active
    (encodeDigestVecOnto q.commitments.stage1
      (encodeDigestVecOnto q.commitments.stage2
        (encodeDigestVecOnto q.commitments.quotient
          (encodeExtVecOnto q.intermediateAccs
            (encodeU8VecOnto q.logDegrees
              (encodeFriProofOnto q.openingProof
                (encodeOpenedRoundOnto q.quotientOpened
                  (encodePrepOptOnto q.preprocessedOpened
                    (encodeOpenedRoundOnto q.stage1Opened
                      (encodeOpenedRoundOnto q.stage2Opened t))))))))))

theorem readShardProof_onto {q : ShardProof} (hq : ShardProofOk q) (t : ByteList) :
    readShardProof (encodeShardProofOnto q t) = { ok := 1, val := q, rest := t } := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hq
  simp [readShardProof, encodeShardProofOnto, readU8Vec_onto h0, readCommitments_onto h1,
    readExtVec_onto h2, readU8Vec_onto h3, readFriProof_onto h4, readOpenedRound_onto h5,
    readPreprocessedOpt_onto h6, readOpenedRound_onto h7, readOpenedRound_onto h8]

theorem readShardProofVecN_onto : ∀ (xs : ShardProofList) (t : ByteList), ShardProofListAll xs →
    readShardProofVecN (encodeShardProofsBodyOnto xs t) (shardProofListLen xs) =
      { ok := 1, val := xs, rest := t }
  | .nil, t, _ => by simp [readShardProofVecN, encodeShardProofsBodyOnto, shardProofListLen]
  | .cons x r, t, ⟨hx, hr⟩ => by
    rw [shardProofListLen, Nat.add_comm]
    have e : encodeShardProofsBodyOnto (.cons x r) t =
        encodeShardProofOnto x (encodeShardProofsBodyOnto r t) := by
      simp [encodeShardProofsBodyOnto, encodeShardProofOnto]
    simp [readShardProofVecN, e, readShardProof_onto hx, readShardProofVecN_onto r t hr]

theorem readShardHeader_onto {s : ShardHeader} (hs : ShardHeaderOk s) (t : ByteList) :
    readShardHeader (encodeU8VecOnto s.active (encodeDigestVecOnto s.stage1
      (encodeU8VecOnto s.logDegrees (encodeU64ListListOnto s.claims t)))) =
      { ok := 1, val := s, rest := t } := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hs
  simp [readShardHeader, readU8Vec_onto h0, readMerkleCap_onto h1, readU8Vec_onto h2,
    readU64VecVec_onto h3, h4]

theorem readShardHeaderVecN_onto : ∀ (xs : ShardHeaderList) (t : ByteList),
    ShardHeaderListAll xs →
    readShardHeaderVecN (encodeHeadersBodyOnto xs t) (shardHeaderListLen xs) =
      { ok := 1, val := xs, rest := t }
  | .nil, t, _ => by simp [readShardHeaderVecN, encodeHeadersBodyOnto, shardHeaderListLen]
  | .cons x r, t, ⟨hx, hr⟩ => by
    rw [shardHeaderListLen, Nat.add_comm]
    simp [readShardHeaderVecN, encodeHeadersBodyOnto, readShardHeader_onto hx,
      readShardHeaderVecN_onto r t hr]

theorem readBatchMessage_onto {m : BatchMessage} (hm : BatchMessageOk m) (t : ByteList) :
    readBatchMessage (encodeU64ListWithLenOnto m.args (u64BytesOnto m.multiplicity t)) =
      { ok := 1, val := m, rest := t } := by
  obtain ⟨h0, h1, h2, h3⟩ := hm
  simp [readBatchMessage, readU64Vec_onto h0, h1, readU64LE_onto h2, h3]

theorem readBatchMessageVecN_onto : ∀ (xs : BatchMessageList) (t : ByteList),
    BatchMessageListAll xs →
    readBatchMessageVecN (encodeMessagesBodyOnto xs t) (batchMessageListLen xs) =
      { ok := 1, val := xs, rest := t }
  | .nil, t, _ => by simp [readBatchMessageVecN, encodeMessagesBodyOnto, batchMessageListLen]
  | .cons x r, t, ⟨hx, hr⟩ => by
    rw [batchMessageListLen, Nat.add_comm]
    simp [readBatchMessageVecN, encodeMessagesBodyOnto, readBatchMessage_onto hx,
      readBatchMessageVecN_onto r t hr]

/-- **The round trip of the batch reader**: `readBatchProof pinning` reads back every
well-formed batch proof from its canonical encoding, with nothing left over. -/
theorem readBatchProof_encode {pinning : Nat} {b : BatchProof} (hb : BatchProofOk pinning b) :
    readBatchProof pinning (encodeBatchProof pinning b) = { ok := 1, val := b, rest := .nil } := by
  rcases b with ⟨headers, messages, proofs, pinned⟩
  obtain ⟨⟨hh, hhl⟩, ⟨hm, hml⟩, ⟨hp, hpl⟩, hpin⟩ := hb
  simp only at hh hhl hm hml hp hpl hpin
  have rpin : readPinnedValues pinning
      (if pinning == 1 then encodeOpenedRoundOnto pinned .nil else .nil) =
      { ok := 1, val := pinned, rest := .nil } := by
    by_cases h1 : pinning = 1
    · subst h1
      simp only [ite_true] at hpin
      simp [readPinnedValues, readOpenedRound_onto hpin]
    · simp only [h1, ite_false] at hpin
      simp [readPinnedValues, h1, hpin]
  simp only [encodeBatchProof]
  generalize (if pinning == 1 then encodeOpenedRoundOnto pinned .nil else ByteList.nil) = pins
    at rpin ⊢
  have l1 := len_proofsBody proofs pins
  have l2 := len_messagesBody messages
    (encodeCountOnto (shardProofListLen proofs) (encodeShardProofsBodyOnto proofs pins))
  have l3 := len_headersBody headers
    (encodeCountOnto (batchMessageListLen messages) (encodeMessagesBodyOnto messages
      (encodeCountOnto (shardProofListLen proofs) (encodeShardProofsBodyOnto proofs pins))))
  have r1 := readCount_onto hhl (Nat.le_trans (Nat.le_add_right _ _) l3)
  have r2 := readCount_onto hml (Nat.le_trans (Nat.le_add_right _ _) l2)
  have r3 := readCount_onto hpl (Nat.le_trans (Nat.le_add_right _ _) l1)
  simp [readBatchProof, readShardHeaderVec, r1, readShardHeaderVecN_onto _ _ hh,
    readBatchMessageVec, r2, readBatchMessageVecN_onto _ _ hm, readShardProofVec, r3,
    readShardProofVecN_onto _ _ hp, rpin]

end Wire
end Refine
