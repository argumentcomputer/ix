import IxCCAiur.Compression.Refine.Rep.Lists

/-! # Batch proofs in the heap (`Refine.Rep.Proof`)

The representation relations of the values `ProofDeserialize::read_batch` builds against the
mirror's batch proof (`StarkWire.BatchProof`), one per deployed type:

| deployed (`ProofDeserialize::…`)       | mirror (`StarkWire.…`)        | relation               |
|----------------------------------------|-------------------------------|------------------------|
| `Ext`                                  | `ExtGl`                       | `RepExt`               |
| `Digest`                               | `DigestBytes`                 | `RepDigest`            |
| `DigestP = &Digest`                    | `DigestBytes`                 | `RepDigestP`           |
| `MerkleCap`, `Lists::List<DigestP>`    | `DigestBytesList`             | `RepMerkleCap`         |
| `Lists::List<MerkleCap>`               | `MerkleCapList`               | `RepMerkleCapList`     |
| `Lists::List<Ext>`                     | `ExtGlList`                   | `RepExtList`           |
| `Lists::List<Lists::List<Ext>>`        | `ExtGlListList`               | `RepExtListList`       |
| `OpenedRound`                          | `OpenedRound`                 | `RepOpenedRound`       |
| `Lists::List<…<…<UInt64::U64>>>`       | `U64List3`                    | `RepU64List3`          |
| `Commitments`                          | `Commitments`                 | `RepCommitments`       |
| `BatchMultiOpening`                    | `BatchMultiOpening`           | `RepBatchOpening`      |
| `CommitPhaseMultiStep`                 | `CommitPhaseMultiStep`        | `RepCommitStep`        |
| `FriProof`                             | `FriProof`                    | `RepFriProof`          |
| `PreprocessedOpt`                      | `PreprocessedOpt`             | `RepPrepOpt`           |
| `Proof`                                | `ShardProof`                  | `RepProof`             |
| `ShardHeader`                          | `ShardHeader`                 | `RepShardHeader`       |
| `BatchMessage`                         | `BatchMessage`                | `RepBatchMessage`      |
| `Batch`                                | `BatchProof`                  | `RepBatch`             |

and the lists of the compound types (`Rep…List`). `active` and `log_degrees`
(`Lists::List<Field>` and `Lists::List<UInt8::U8>`, one node type since `UInt8::U8 = Field`) are
`RepNatList`; claims are `RepU64ListList`; the words of `UInt64::U64` are `u64V`. Field elements
are canonical (`Canon`), words are bytes (`U64Ok`); the further well-formedness the mirror's
reader needs (counts below `2^32`, single-digest caps, byte-sized entries) is
`Refine.BatchProofOk` (`Rep/Wire.lean`).

The enums are the instances of the prepared program (`nodeEnumName` of the source type with its
aliases expanded: `Ext = [Field; 3]`, `UInt64::U64 = [Field; 8]`, `DigestP = &[[Field; 8]; 4]`);
`Rep/Names.lean` checks them against the derived path lemmas' names. Every relation is monotone
in the heap (`…_mono : Aiur.HeapMono₂ …`). -/

set_option autoImplicit false

namespace Refine

open Aiur Aiur.Generic
open Aiur.Library.List (RepList nodeEnumName repList_heapMono₂)
open StarkWire
open MultiStark (F)

/-! ## Instance names -/

/-- `Lists::List<T>` as a type: a pointer to the node instance at `T`. -/
abbrev listTy (t : Aiur.Generic.Ty) : Aiur.Generic.Ty := .ptr (.named "Lists::Node" [t])

/-- `UInt64::U64 = [UInt8::U8; 8]`. -/
abbrev u64Ty : Aiur.Generic.Ty := .array .field 8

/-- `ProofDeserialize::Ext = Goldilocks::ExtGoldilocks = [Field; 3]`. -/
abbrev extTy : Aiur.Generic.Ty := .array .field 3

/-- `ProofDeserialize::DigestP = &[UInt64::U64; 4]`. -/
abbrev digestPTy : Aiur.Generic.Ty := .ptr (.array u64Ty 4)

/-- The nodes of `Lists::List<Ext>`. -/
def extNodeEnum : String := nodeEnumName extTy

/-- The nodes of `Lists::List<Lists::List<Ext>>`. -/
def extListNodeEnum : String := nodeEnumName (listTy extTy)

/-- The nodes of `OpenedRound = Lists::List<Lists::List<Lists::List<Ext>>>`. -/
def roundNodeEnum : String := nodeEnumName (listTy (listTy extTy))

/-- The nodes of `Lists::List<Lists::List<Lists::List<UInt64::U64>>>`. -/
def u64List3NodeEnum : String := nodeEnumName (listTy (listTy u64Ty))

/-- The nodes of `MerkleCap = Lists::List<DigestP>`. -/
def digestPNodeEnum : String := nodeEnumName digestPTy

/-- The nodes of `Lists::List<MerkleCap>`. -/
def capListNodeEnum : String := nodeEnumName (listTy digestPTy)

/-- The nodes of a list of a non-generic enum `name`. -/
def namedNodeEnum (name : String) : String := nodeEnumName (.named name [])

def batchOpeningNodeEnum : String := namedNodeEnum "ProofDeserialize::BatchMultiOpening"
def commitStepNodeEnum : String := namedNodeEnum "ProofDeserialize::CommitPhaseMultiStep"
def proofNodeEnum : String := namedNodeEnum "ProofDeserialize::Proof"
def headerNodeEnum : String := namedNodeEnum "ProofDeserialize::ShardHeader"
def messageNodeEnum : String := namedNodeEnum "ProofDeserialize::BatchMessage"

/-- The value type of a stored digest: what `&(x)` records for `x : [UInt64::U64; 4]`. -/
def digestValTy : Aiur.Ty := .tuple (List.replicate 4 (.tuple (List.replicate 8 .field)))

theorem digestV_type (d : DigestBytes) : (digestV d : SourceValue F).type = digestValTy := by
  simp [digestV, u64V, Value.type, digestValTy, List.replicate]

/-! ## Scalars and digests -/

/-- An extension element of a deployed list: its three canonical coordinates. -/
def RepExt (_h : Heap F) (e : ExtGl) (v : SourceValue F) : Prop := v = extV e ∧ ExtOk e

/-- A digest value: four words of bytes. -/
def RepDigest (_h : Heap F) (d : DigestBytes) (v : SourceValue F) : Prop :=
  v = digestV d ∧ DigestOk d

/-- **A digest pointer** `DigestP`: a cell holding the digest. -/
def RepDigestP (h : Heap F) (d : DigestBytes) (v : SourceValue F) : Prop :=
  ∃ a, v = .ptr digestValTy a ∧ h[a]? = some (digestV d) ∧ DigestOk d

theorem repExt_mono : HeapMono₂ RepExt := fun _ _ _ _ _ r => r
theorem repDigest_mono : HeapMono₂ RepDigest := fun _ _ _ _ _ r => r
theorem repDigestP_mono : HeapMono₂ RepDigestP := by
  intro h₁ h₂ d v ext ⟨a, hv, ha, hd⟩
  exact ⟨a, hv, ext.getElem?_eq ha, hd⟩

/-! ## Lists of scalars and digests -/

/-- `Lists::List<Ext>`. -/
def RepExtList (h : Heap F) (xs : ExtGlList) (v : SourceValue F) : Prop :=
  RepList extNodeEnum RepExt h xs.toL v

/-- `Lists::List<Lists::List<Ext>>`. -/
def RepExtListList (h : Heap F) (xs : ExtGlListList) (v : SourceValue F) : Prop :=
  RepList extListNodeEnum RepExtList h xs.toL v

/-- `OpenedRound = Lists::List<Lists::List<Lists::List<Ext>>>`. -/
def RepOpenedRound (h : Heap F) (xs : OpenedRound) (v : SourceValue F) : Prop :=
  RepList roundNodeEnum RepExtListList h xs.toL v

/-- `Lists::List<Lists::List<Lists::List<UInt64::U64>>>`. -/
def RepU64List3 (h : Heap F) (xs : U64List3) (v : SourceValue F) : Prop :=
  RepList u64List3NodeEnum RepU64ListList h xs.toL v

/-- `MerkleCap = Lists::List<DigestP>` (also the openings' sibling paths). -/
def RepMerkleCap (h : Heap F) (xs : DigestBytesList) (v : SourceValue F) : Prop :=
  RepList digestPNodeEnum RepDigestP h xs.toL v

/-- `Lists::List<MerkleCap>`. -/
def RepMerkleCapList (h : Heap F) (xs : MerkleCapList) (v : SourceValue F) : Prop :=
  RepList capListNodeEnum RepMerkleCap h xs.toL v

theorem repExtList_mono : HeapMono₂ RepExtList :=
  fun _ _ _ _ ext r => repList_heapMono₂ extNodeEnum repExt_mono ext r
theorem repExtListList_mono : HeapMono₂ RepExtListList :=
  fun _ _ _ _ ext r => repList_heapMono₂ extListNodeEnum repExtList_mono ext r
theorem repOpenedRound_mono : HeapMono₂ RepOpenedRound :=
  fun _ _ _ _ ext r => repList_heapMono₂ roundNodeEnum repExtListList_mono ext r
theorem repU64List3_mono : HeapMono₂ RepU64List3 :=
  fun _ _ _ _ ext r => repList_heapMono₂ u64List3NodeEnum repU64ListList_mono ext r
theorem repMerkleCap_mono : HeapMono₂ RepMerkleCap :=
  fun _ _ _ _ ext r => repList_heapMono₂ digestPNodeEnum repDigestP_mono ext r
theorem repMerkleCapList_mono : HeapMono₂ RepMerkleCapList :=
  fun _ _ _ _ ext r => repList_heapMono₂ capListNodeEnum repMerkleCap_mono ext r

/-! ## The FRI proof -/

/-- `ProofDeserialize::Commitments::Mk(stage_1_trace, stage_2_trace, quotient_chunks)`. -/
def RepCommitments (h : Heap F) (c : Commitments) (v : SourceValue F) : Prop :=
  ∃ a b q, v = .construct "ProofDeserialize::Commitments" "Mk" [a, b, q] ∧
    RepMerkleCap h c.stage1 a ∧ RepMerkleCap h c.stage2 b ∧ RepMerkleCap h c.quotient q

/-- `ProofDeserialize::BatchMultiOpening::Mk(opened_values, opening_proof)`. -/
def RepBatchOpening (h : Heap F) (b : BatchMultiOpening) (v : SourceValue F) : Prop :=
  ∃ a p, v = .construct "ProofDeserialize::BatchMultiOpening" "Mk" [a, p] ∧
    RepU64List3 h b.openedValues a ∧ RepMerkleCap h b.openingProof p

/-- `Lists::List<BatchMultiOpening>`. -/
def RepBatchOpeningList (h : Heap F) (xs : BatchMultiOpeningList) (v : SourceValue F) : Prop :=
  RepList batchOpeningNodeEnum RepBatchOpening h xs.toL v

/-- `ProofDeserialize::CommitPhaseMultiStep::Mk(log_arity, sibling_values, opening_proof)`. -/
def RepCommitStep (h : Heap F) (s : CommitPhaseMultiStep) (v : SourceValue F) : Prop :=
  ∃ a p, v = .construct "ProofDeserialize::CommitPhaseMultiStep" "Mk" [natV s.logArity, a, p] ∧
    Canon s.logArity ∧ RepExtListList h s.siblingValues a ∧ RepMerkleCap h s.openingProof p

/-- `Lists::List<CommitPhaseMultiStep>`. -/
def RepCommitStepList (h : Heap F) (xs : CommitPhaseMultiStepList) (v : SourceValue F) : Prop :=
  RepList commitStepNodeEnum RepCommitStep h xs.toL v

/-- `ProofDeserialize::FriProof::Mk(commit_phase_commits, commit_pow_witnesses, input_openings,
commit_phase_openings, final_poly, query_pow_witness)`. -/
def RepFriProof (h : Heap F) (f : FriProof) (v : SourceValue F) : Prop :=
  ∃ a b c d e, v = .construct "ProofDeserialize::FriProof" "Mk"
      [a, b, c, d, e, u64V f.queryPowWitness] ∧
    RepMerkleCapList h f.commitPhaseCommits a ∧ RepU64List h f.commitPowWitnesses b ∧
    RepBatchOpeningList h f.inputOpenings c ∧ RepCommitStepList h f.commitPhaseOpenings d ∧
    RepExtList h f.finalPoly e ∧ U64Ok f.queryPowWitness

theorem repCommitments_mono : HeapMono₂ RepCommitments := by
  intro h₁ h₂ c v ext ⟨a, b, q, hv, ha, hb, hq⟩
  exact ⟨a, b, q, hv, repMerkleCap_mono ext ha, repMerkleCap_mono ext hb,
    repMerkleCap_mono ext hq⟩

theorem repBatchOpening_mono : HeapMono₂ RepBatchOpening := by
  intro h₁ h₂ c v ext ⟨a, p, hv, ha, hp⟩
  exact ⟨a, p, hv, repU64List3_mono ext ha, repMerkleCap_mono ext hp⟩

theorem repBatchOpeningList_mono : HeapMono₂ RepBatchOpeningList :=
  fun _ _ _ _ ext r => repList_heapMono₂ batchOpeningNodeEnum repBatchOpening_mono ext r

theorem repCommitStep_mono : HeapMono₂ RepCommitStep := by
  intro h₁ h₂ c v ext ⟨a, p, hv, hc, ha, hp⟩
  exact ⟨a, p, hv, hc, repExtListList_mono ext ha, repMerkleCap_mono ext hp⟩

theorem repCommitStepList_mono : HeapMono₂ RepCommitStepList :=
  fun _ _ _ _ ext r => repList_heapMono₂ commitStepNodeEnum repCommitStep_mono ext r

theorem repFriProof_mono : HeapMono₂ RepFriProof := by
  intro h₁ h₂ f v ext ⟨a, b, c, d, e, hv, ha, hb, hc, hd, he, hq⟩
  exact ⟨a, b, c, d, e, hv, repMerkleCapList_mono ext ha, repU64List_mono ext hb,
    repBatchOpeningList_mono ext hc, repCommitStepList_mono ext hd, repExtList_mono ext he, hq⟩

/-! ## Shard proofs, headers, messages, the batch -/

/-- `ProofDeserialize::PreprocessedOpt`. -/
def RepPrepOpt (h : Heap F) : PreprocessedOpt → SourceValue F → Prop
  | .noPreprocessed, v => v = .construct "ProofDeserialize::PreprocessedOpt" "NoPreprocessed" []
  | .somePreprocessed r, v =>
    ∃ a, v = .construct "ProofDeserialize::PreprocessedOpt" "SomePreprocessed" [a] ∧
      RepOpenedRound h r a

/-- `ProofDeserialize::Proof::Mk(active, commitments, intermediate_accumulators, log_degrees,
opening_proof, quotient_opened_values, preprocessed_opened_values, stage_1_opened_values,
stage_2_opened_values)`. -/
def RepProof (h : Heap F) (q : ShardProof) (v : SourceValue F) : Prop :=
  ∃ a c i l f qo po s1 s2, v = .construct "ProofDeserialize::Proof" "Mk"
      [a, c, i, l, f, qo, po, s1, s2] ∧
    RepNatList h q.active a ∧ RepCommitments h q.commitments c ∧
    RepExtList h q.intermediateAccs i ∧ RepNatList h q.logDegrees l ∧
    RepFriProof h q.openingProof f ∧ RepOpenedRound h q.quotientOpened qo ∧
    RepPrepOpt h q.preprocessedOpened po ∧ RepOpenedRound h q.stage1Opened s1 ∧
    RepOpenedRound h q.stage2Opened s2

/-- `Lists::List<Proof>`. -/
def RepProofList (h : Heap F) (xs : ShardProofList) (v : SourceValue F) : Prop :=
  RepList proofNodeEnum RepProof h xs.toL v

/-- `ProofDeserialize::ShardHeader::Mk(active, stage_1, log_degrees, claims)`. -/
def RepShardHeader (h : Heap F) (s : ShardHeader) (v : SourceValue F) : Prop :=
  ∃ a b c d, v = .construct "ProofDeserialize::ShardHeader" "Mk" [a, b, c, d] ∧
    RepNatList h s.active a ∧ RepMerkleCap h s.stage1 b ∧ RepNatList h s.logDegrees c ∧
    RepU64ListList h s.claims d

/-- `Lists::List<ShardHeader>`. -/
def RepShardHeaderList (h : Heap F) (xs : ShardHeaderList) (v : SourceValue F) : Prop :=
  RepList headerNodeEnum RepShardHeader h xs.toL v

/-- `ProofDeserialize::BatchMessage::Mk(args, multiplicity)`. -/
def RepBatchMessage (h : Heap F) (m : BatchMessage) (v : SourceValue F) : Prop :=
  ∃ a, v = .construct "ProofDeserialize::BatchMessage" "Mk" [a, u64V m.multiplicity] ∧
    RepU64List h m.args a ∧ U64Ok m.multiplicity

/-- `Lists::List<BatchMessage>`. -/
def RepBatchMessageList (h : Heap F) (xs : BatchMessageList) (v : SourceValue F) : Prop :=
  RepList messageNodeEnum RepBatchMessage h xs.toL v

/-- **A deployed `ProofDeserialize::Batch`** `Mk(headers, messages, proofs, pinned)` holding the
mirror batch proof `B`. -/
def RepBatch (h : Heap F) (B : BatchProof) (v : SourceValue F) : Prop :=
  ∃ a b c d, v = .construct "ProofDeserialize::Batch" "Mk" [a, b, c, d] ∧
    RepShardHeaderList h B.headers a ∧ RepBatchMessageList h B.messages b ∧
    RepProofList h B.proofs c ∧ RepOpenedRound h B.pinned d

theorem repPrepOpt_mono : HeapMono₂ RepPrepOpt := by
  intro h₁ h₂ x v ext r
  cases x with
  | noPreprocessed => exact r
  | somePreprocessed rd =>
    obtain ⟨a, hv, ha⟩ := r
    exact ⟨a, hv, repOpenedRound_mono ext ha⟩

theorem repProof_mono : HeapMono₂ RepProof := by
  intro h₁ h₂ q v ext ⟨a, c, i, l, f, qo, po, s1, s2, hv, ha, hc, hi, hl, hf, hqo, hpo, hs1, hs2⟩
  exact ⟨a, c, i, l, f, qo, po, s1, s2, hv, repNatList_mono ext ha, repCommitments_mono ext hc,
    repExtList_mono ext hi, repNatList_mono ext hl, repFriProof_mono ext hf,
    repOpenedRound_mono ext hqo, repPrepOpt_mono ext hpo, repOpenedRound_mono ext hs1,
    repOpenedRound_mono ext hs2⟩

theorem repProofList_mono : HeapMono₂ RepProofList :=
  fun _ _ _ _ ext r => repList_heapMono₂ proofNodeEnum repProof_mono ext r

theorem repShardHeader_mono : HeapMono₂ RepShardHeader := by
  intro h₁ h₂ s v ext ⟨a, b, c, d, hv, ha, hb, hc, hd⟩
  exact ⟨a, b, c, d, hv, repNatList_mono ext ha, repMerkleCap_mono ext hb,
    repNatList_mono ext hc, repU64ListList_mono ext hd⟩

theorem repShardHeaderList_mono : HeapMono₂ RepShardHeaderList :=
  fun _ _ _ _ ext r => repList_heapMono₂ headerNodeEnum repShardHeader_mono ext r

theorem repBatchMessage_mono : HeapMono₂ RepBatchMessage := by
  intro h₁ h₂ m v ext ⟨a, hv, ha, hm⟩
  exact ⟨a, hv, repU64List_mono ext ha, hm⟩

theorem repBatchMessageList_mono : HeapMono₂ RepBatchMessageList :=
  fun _ _ _ _ ext r => repList_heapMono₂ messageNodeEnum repBatchMessage_mono ext r

theorem repBatch_mono : HeapMono₂ RepBatch := by
  intro h₁ h₂ B v ext ⟨a, b, c, d, hv, ha, hb, hc, hd⟩
  exact ⟨a, b, c, d, hv, repShardHeaderList_mono ext ha, repBatchMessageList_mono ext hb,
    repProofList_mono ext hc, repOpenedRound_mono ext hd⟩

end Refine
