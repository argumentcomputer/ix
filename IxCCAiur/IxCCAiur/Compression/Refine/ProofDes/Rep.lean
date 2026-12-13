import IxCCAiur.Compression.Refine.ProofDes.Loop

/-! # The parsed batch proof in the heap (`Refine.ProofDes.Rep`)

Representation relations between the mirror's batch-proof types (`StarkWire.BatchProof` and its
parts) and the values `ProofDeserialize::read_batch` builds in the heap, with the number of bytes
each part occupies in the proof (`sz…`). Lists are `Lists::List<T>` linked lists
(`Aiur.Library.List.RepList`) whose node enums are the instance names of the aggregator's source
(`Obs.Names`); records are the enum constructors `ProofDeserialize::<Record>::Mk`; a digest list
holds pointers to digests (`DigestP = &Digest`). Every relation is monotone in the heap.

Each relation carries the element invariants the reader's checks establish (bytes below `256`,
words of bytes, canonical extension coordinates); the list lengths are not part of the
relations (they are stated by the well-formedness predicates of `Refine.ProofDes.Wf`). -/

set_option autoImplicit false

namespace Refine.ProofDes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire
open MultiStark (F)
open Aiur.Library.List (RepList repList_heapMono₂)

namespace Enum
open MultiStarkSource.Aggregate.Obs.Names

abbrev field : String := «Lists::Node<Field>»
abbrev word : String := «Lists::Node<[Field; 8]>»
abbrev words : String := «Lists::Node<&Lists::Node<[Field; 8]>>»
abbrev words3 : String := «Lists::Node<&Lists::Node<&Lists::Node<[Field; 8]>>>»
abbrev ext : String := «Lists::Node<[Field; 3]>»
abbrev exts : String := «Lists::Node<&Lists::Node<[Field; 3]>>»
abbrev round : String := «Lists::Node<&Lists::Node<&Lists::Node<[Field; 3]>>>»
abbrev digest : String := «Lists::Node<&[[Field; 8]; 4]>»
abbrev cap : String := «Lists::Node<&Lists::Node<&[[Field; 8]; 4]>>»
abbrev opening : String := «Lists::Node<ProofDeserialize::BatchMultiOpening>»
abbrev step : String := «Lists::Node<ProofDeserialize::CommitPhaseMultiStep>»
abbrev proof : String := «Lists::Node<ProofDeserialize::Proof>»
abbrev header : String := «Lists::Node<ProofDeserialize::ShardHeader>»
abbrev message : String := «Lists::Node<ProofDeserialize::BatchMessage>»

end Enum

/-! ## Elements -/

/-- A byte as an element of a `Lists::List<UInt8::U8>` (or of the active flags). -/
def RepByte (_h : Heap F) (b : Nat) (v : SourceValue F) : Prop := v = natV b ∧ b < 256

/-- An extension element with canonical coordinates. -/
def RepExt (_h : Heap F) (e : ExtGl) (v : SourceValue F) : Prop := v = extV e ∧ ExtOk e

/-- A pointer to a digest of four words. -/
def RepDigestP (h : Heap F) (d : DigestBytes) (v : SourceValue F) : Prop :=
  DigestOk d ∧ ∃ addr, v = .ptr (digestV d).type addr ∧ h[addr]? = some (digestV d)

theorem repByte_mono : HeapMono₂ RepByte := fun _ _ _ _ _ r => r
theorem repExt_mono : HeapMono₂ RepExt := fun _ _ _ _ _ r => r
theorem repWord_mono : HeapMono₂ RepU64 := fun _ _ _ _ _ r => r

theorem repDigestP_mono : HeapMono₂ RepDigestP := by
  intro h₁ h₂ d v ext ⟨hd, addr, hv, hc⟩
  exact ⟨hd, addr, hv, ext.getElem?_eq hc⟩

/-! ## Lists -/

def RepU8s (h : Heap F) (xs : NatList) (p : SourceValue F) : Prop :=
  RepList Enum.field RepByte h xs.toL p
def RepWords (h : Heap F) (xs : U64List) (p : SourceValue F) : Prop :=
  RepList Enum.word RepU64 h xs.toL p
def RepWordss (h : Heap F) (xs : U64ListList) (p : SourceValue F) : Prop :=
  RepList Enum.words RepWords h xs.toL p
def RepWords3 (h : Heap F) (xs : U64List3) (p : SourceValue F) : Prop :=
  RepList Enum.words3 RepWordss h (u64sssL xs) p
def RepExts (h : Heap F) (xs : ExtGlList) (p : SourceValue F) : Prop :=
  RepList Enum.ext RepExt h (extsL xs) p
def RepExtss (h : Heap F) (xs : ExtGlListList) (p : SourceValue F) : Prop :=
  RepList Enum.exts RepExts h (extssL xs) p
def RepRound (h : Heap F) (xs : OpenedRound) (p : SourceValue F) : Prop :=
  RepList Enum.round RepExtss h (roundL xs) p
def RepDigests (h : Heap F) (xs : DigestBytesList) (p : SourceValue F) : Prop :=
  RepList Enum.digest RepDigestP h (digestsL xs) p
def RepCaps (h : Heap F) (xs : MerkleCapList) (p : SourceValue F) : Prop :=
  RepList Enum.cap RepDigests h (capsL xs) p

theorem repU8s_mono : HeapMono₂ RepU8s :=
  fun _ _ _ _ ext r => repList_heapMono₂ _ repByte_mono ext r
theorem repWords_mono : HeapMono₂ RepWords :=
  fun _ _ _ _ ext r => repList_heapMono₂ _ repWord_mono ext r
theorem repWordss_mono : HeapMono₂ RepWordss :=
  fun _ _ _ _ ext r => repList_heapMono₂ _ repWords_mono ext r
theorem repWords3_mono : HeapMono₂ RepWords3 :=
  fun _ _ _ _ ext r => repList_heapMono₂ _ repWordss_mono ext r
theorem repExts_mono : HeapMono₂ RepExts :=
  fun _ _ _ _ ext r => repList_heapMono₂ _ repExt_mono ext r
theorem repExtss_mono : HeapMono₂ RepExtss :=
  fun _ _ _ _ ext r => repList_heapMono₂ _ repExts_mono ext r
theorem repRound_mono : HeapMono₂ RepRound :=
  fun _ _ _ _ ext r => repList_heapMono₂ _ repExtss_mono ext r
theorem repDigests_mono : HeapMono₂ RepDigests :=
  fun _ _ _ _ ext r => repList_heapMono₂ _ repDigestP_mono ext r
theorem repCaps_mono : HeapMono₂ RepCaps :=
  fun _ _ _ _ ext r => repList_heapMono₂ _ repDigests_mono ext r

/-! ## Records -/

def RepCommitments (h : Heap F) (c : Commitments) (v : SourceValue F) : Prop :=
  ∃ a b q, v = .construct "ProofDeserialize::Commitments" "Mk" [a, b, q] ∧
    RepDigests h c.stage1 a ∧ RepDigests h c.stage2 b ∧ RepDigests h c.quotient q

def RepOpening (h : Heap F) (o : BatchMultiOpening) (v : SourceValue F) : Prop :=
  ∃ a b, v = .construct "ProofDeserialize::BatchMultiOpening" "Mk" [a, b] ∧
    RepWords3 h o.openedValues a ∧ RepDigests h o.openingProof b

def RepOpenings (h : Heap F) (xs : BatchMultiOpeningList) (p : SourceValue F) : Prop :=
  RepList Enum.opening RepOpening h (openingsL xs) p

def RepStep (h : Heap F) (s : CommitPhaseMultiStep) (v : SourceValue F) : Prop :=
  ∃ a b, v = .construct "ProofDeserialize::CommitPhaseMultiStep" "Mk" [natV s.logArity, a, b] ∧
    s.logArity < 256 ∧ RepExtss h s.siblingValues a ∧ RepDigests h s.openingProof b

def RepSteps (h : Heap F) (xs : CommitPhaseMultiStepList) (p : SourceValue F) : Prop :=
  RepList Enum.step RepStep h (stepsL xs) p

def RepFri (h : Heap F) (f : FriProof) (v : SourceValue F) : Prop :=
  ∃ a b c d e, v = .construct "ProofDeserialize::FriProof" "Mk" [a, b, c, d, e, u64V f.queryPowWitness] ∧
    RepCaps h f.commitPhaseCommits a ∧ RepWords h f.commitPowWitnesses b ∧
    RepOpenings h f.inputOpenings c ∧ RepSteps h f.commitPhaseOpenings d ∧
    RepExts h f.finalPoly e ∧ U64Ok f.queryPowWitness

def RepPrep (h : Heap F) : PreprocessedOpt → SourceValue F → Prop
  | .noPreprocessed, v => v = .construct "ProofDeserialize::PreprocessedOpt" "NoPreprocessed" []
  | .somePreprocessed r, v =>
    ∃ a, v = .construct "ProofDeserialize::PreprocessedOpt" "SomePreprocessed" [a] ∧ RepRound h r a

def RepProof (h : Heap F) (p : ShardProof) (v : SourceValue F) : Prop :=
  ∃ a c i l f q pr s1 s2,
    v = .construct "ProofDeserialize::Proof" "Mk" [a, c, i, l, f, q, pr, s1, s2] ∧
    RepU8s h p.active a ∧ RepCommitments h p.commitments c ∧ RepExts h p.intermediateAccs i ∧
    RepU8s h p.logDegrees l ∧ RepFri h p.openingProof f ∧ RepRound h p.quotientOpened q ∧
    RepPrep h p.preprocessedOpened pr ∧ RepRound h p.stage1Opened s1 ∧
    RepRound h p.stage2Opened s2

def RepProofs (h : Heap F) (xs : ShardProofList) (p : SourceValue F) : Prop :=
  RepList Enum.proof RepProof h (proofsL xs) p

def RepHeader (h : Heap F) (hd : ShardHeader) (v : SourceValue F) : Prop :=
  ∃ a s l c, v = .construct "ProofDeserialize::ShardHeader" "Mk" [a, s, l, c] ∧
    RepU8s h hd.active a ∧ RepDigests h hd.stage1 s ∧ RepU8s h hd.logDegrees l ∧
    RepWordss h hd.claims c

def RepHeaders (h : Heap F) (xs : ShardHeaderList) (p : SourceValue F) : Prop :=
  RepList Enum.header RepHeader h (headersL xs) p

def RepMessage (h : Heap F) (m : BatchMessage) (v : SourceValue F) : Prop :=
  ∃ a, v = .construct "ProofDeserialize::BatchMessage" "Mk" [a, u64V m.multiplicity] ∧
    RepWords h m.args a ∧ U64Ok m.multiplicity

def RepMessages (h : Heap F) (xs : BatchMessageList) (p : SourceValue F) : Prop :=
  RepList Enum.message RepMessage h (messagesL xs) p

/-- **The parsed batch** `ProofDeserialize::Batch::Mk(headers, messages, proofs, pinned)`. -/
def RepBatch (h : Heap F) (B : BatchProof) (v : SourceValue F) : Prop :=
  ∃ a b c d, v = .construct "ProofDeserialize::Batch" "Mk" [a, b, c, d] ∧
    RepHeaders h B.headers a ∧ RepMessages h B.messages b ∧ RepProofs h B.proofs c ∧
    RepRound h B.pinned d

theorem repCommitments_mono : HeapMono₂ RepCommitments := by
  intro _ _ _ _ ext ⟨a, b, q, hv, ha, hb, hq⟩
  exact ⟨a, b, q, hv, repDigests_mono ext ha, repDigests_mono ext hb, repDigests_mono ext hq⟩

theorem repOpening_mono : HeapMono₂ RepOpening := by
  intro _ _ _ _ ext ⟨a, b, hv, ha, hb⟩
  exact ⟨a, b, hv, repWords3_mono ext ha, repDigests_mono ext hb⟩

theorem repOpenings_mono : HeapMono₂ RepOpenings :=
  fun _ _ _ _ ext r => repList_heapMono₂ _ repOpening_mono ext r

theorem repStep_mono : HeapMono₂ RepStep := by
  intro _ _ _ _ ext ⟨a, b, hv, hl, ha, hb⟩
  exact ⟨a, b, hv, hl, repExtss_mono ext ha, repDigests_mono ext hb⟩

theorem repSteps_mono : HeapMono₂ RepSteps :=
  fun _ _ _ _ ext r => repList_heapMono₂ _ repStep_mono ext r

theorem repFri_mono : HeapMono₂ RepFri := by
  intro _ _ _ _ ext ⟨a, b, c, d, e, hv, ha, hb, hc, hd, he, hq⟩
  exact ⟨a, b, c, d, e, hv, repCaps_mono ext ha, repWords_mono ext hb, repOpenings_mono ext hc,
    repSteps_mono ext hd, repExts_mono ext he, hq⟩

theorem repPrep_mono : HeapMono₂ RepPrep := by
  intro _ _ x _ ext r
  cases x with
  | noPreprocessed => exact r
  | somePreprocessed rr =>
    obtain ⟨a, hv, ha⟩ := r
    exact ⟨a, hv, repRound_mono ext ha⟩

theorem repProof_mono : HeapMono₂ RepProof := by
  intro _ _ _ _ ext ⟨a, c, i, l, f, q, pr, s1, s2, hv, ha, hc, hi, hl, hf, hq, hpr, h1, h2⟩
  exact ⟨a, c, i, l, f, q, pr, s1, s2, hv, repU8s_mono ext ha, repCommitments_mono ext hc,
    repExts_mono ext hi, repU8s_mono ext hl, repFri_mono ext hf, repRound_mono ext hq,
    repPrep_mono ext hpr, repRound_mono ext h1, repRound_mono ext h2⟩

theorem repProofs_mono : HeapMono₂ RepProofs :=
  fun _ _ _ _ ext r => repList_heapMono₂ _ repProof_mono ext r

theorem repHeader_mono : HeapMono₂ RepHeader := by
  intro _ _ _ _ ext ⟨a, s, l, c, hv, ha, hs, hl, hc⟩
  exact ⟨a, s, l, c, hv, repU8s_mono ext ha, repDigests_mono ext hs, repU8s_mono ext hl,
    repWordss_mono ext hc⟩

theorem repHeaders_mono : HeapMono₂ RepHeaders :=
  fun _ _ _ _ ext r => repList_heapMono₂ _ repHeader_mono ext r

theorem repMessage_mono : HeapMono₂ RepMessage := by
  intro _ _ _ _ ext ⟨a, hv, ha, hm⟩
  exact ⟨a, hv, repWords_mono ext ha, hm⟩

theorem repMessages_mono : HeapMono₂ RepMessages :=
  fun _ _ _ _ ext r => repList_heapMono₂ _ repMessage_mono ext r

theorem repBatch_mono : HeapMono₂ RepBatch := by
  intro _ _ _ _ ext ⟨a, b, c, d, hv, ha, hb, hc, hd⟩
  exact ⟨a, b, c, d, hv, repHeaders_mono ext ha, repMessages_mono ext hb, repProofs_mono ext hc,
    repRound_mono ext hd⟩

/-! ## Sizes in bytes

The number of bytes each part occupies in the proof: eight per count, one per byte, eight per
word, `24` per extension element, `32` per digest. -/

def szU8s (xs : NatList) : Nat := 8 + sumSz (fun _ => 1) xs.toL
def szWords (xs : U64List) : Nat := 8 + sumSz (fun _ => 8) xs.toL
def szWordss (xs : U64ListList) : Nat := 8 + sumSz szWords xs.toL
def szWords3 (xs : U64List3) : Nat := 8 + sumSz szWordss (u64sssL xs)
def szExts (xs : ExtGlList) : Nat := 8 + sumSz (fun _ => 24) (extsL xs)
def szExtss (xs : ExtGlListList) : Nat := 8 + sumSz szExts (extssL xs)
def szRound (xs : OpenedRound) : Nat := 8 + sumSz szExtss (roundL xs)
def szDigests (xs : DigestBytesList) : Nat := 8 + sumSz (fun _ => 32) (digestsL xs)
def szCaps (xs : MerkleCapList) : Nat := 8 + sumSz szDigests (capsL xs)
def szOpening (o : BatchMultiOpening) : Nat := szWords3 o.openedValues + szDigests o.openingProof
def szOpenings (xs : BatchMultiOpeningList) : Nat := 8 + sumSz szOpening (openingsL xs)
def szStep (s : CommitPhaseMultiStep) : Nat :=
  1 + szExtss s.siblingValues + szDigests s.openingProof
def szSteps (xs : CommitPhaseMultiStepList) : Nat := 8 + sumSz szStep (stepsL xs)
def szFri (f : FriProof) : Nat :=
  szCaps f.commitPhaseCommits + szWords f.commitPowWitnesses + szOpenings f.inputOpenings +
    szSteps f.commitPhaseOpenings + szExts f.finalPoly + 8
def szPrep : PreprocessedOpt → Nat
  | .noPreprocessed => 1
  | .somePreprocessed r => 1 + szRound r
def szCommitments (c : Commitments) : Nat :=
  szDigests c.stage1 + szDigests c.stage2 + szDigests c.quotient
def szProof (p : ShardProof) : Nat :=
  szU8s p.active + szCommitments p.commitments + szExts p.intermediateAccs +
    szU8s p.logDegrees + szFri p.openingProof + szRound p.quotientOpened +
    szPrep p.preprocessedOpened + szRound p.stage1Opened + szRound p.stage2Opened
def szProofs (xs : ShardProofList) : Nat := 8 + sumSz szProof (proofsL xs)
def szHeader (hd : ShardHeader) : Nat :=
  szU8s hd.active + szDigests hd.stage1 + szU8s hd.logDegrees + szWordss hd.claims
def szHeaders (xs : ShardHeaderList) : Nat := 8 + sumSz szHeader (headersL xs)
def szMessage (m : BatchMessage) : Nat := szWords m.args + 8
def szMessages (xs : BatchMessageList) : Nat := 8 + sumSz szMessage (messagesL xs)
def szPinned (pin : Nat) (r : OpenedRound) : Nat := if pin = 1 then szRound r else 0
/-- The bytes of a batch proof. -/
def szBatch (pin : Nat) (B : BatchProof) : Nat :=
  szHeaders B.headers + szMessages B.messages + szProofs B.proofs + szPinned pin B.pinned

end Refine.ProofDes
