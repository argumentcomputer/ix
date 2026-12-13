import IxCCAiur.Compression.Refine.ProofDes.Struct
import IxCCAiur.Compression.Refine.Rep.Proof
import IxCCAiur.Compression.Refine.Rep.Names

/-! # The reader's representation is the official one (`Refine.ProofDes.Bridge`)

The relations of `Refine.ProofDes.Rep` (node enums named by the instance symbols of
`Obs.Names`, elements of a mirror list by `extsL`, `digestsL`, …) imply those of
`Refine.Rep.Proof` (node enums named by `nodeEnumName`, elements by `toL`), component by
component: the node enums agree (`Refine.Rep.Names`), the element functions agree, a byte is a
canonical field element (`256 < p`), and a digest pointer's type is `digestValTy`.

The headline `repBatch_toRep` turns `Refine.ProofDes.RepBatch` into `Refine.RepBatch`, and
`read_batch_shape_rep` restates `read_batch_shape` with the official representation. -/

set_option autoImplicit false

namespace Refine.ProofDes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire
open MultiStark (F)
open Aiur.Library.List (RepList)

/-! ## Linked lists along an implication of element relations -/

/-- A linked list stays represented under a weaker element relation and an equal node enum. -/
theorem repList_imp {α : Type} {e e' : String} (he : e = e')
    {R R' : Heap F → α → SourceValue F → Prop} {h : Heap F}
    (hR : ∀ {x : α} {v : SourceValue F}, R h x v → R' h x v)
    {xs : List α} {p : SourceValue F} (r : RepList e R h xs p) : RepList e' R' h xs p := by
  subst he
  induction r with
  | nil cell => exact .nil cell
  | cons cell headRep _ ih => exact .cons cell (hR headRep) ih

/-! ## The element functions are the official ones -/

theorem u64sssL_eq (xs : U64List3) : u64sssL xs = xs.toL := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [u64sssL, U64List3.toL, ih]

theorem digestsL_eq (xs : DigestBytesList) : digestsL xs = xs.toL := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [digestsL, DigestBytesList.toL, ih]

theorem capsL_eq (xs : MerkleCapList) : capsL xs = xs.toL := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [capsL, MerkleCapList.toL, ih]

theorem extsL_eq (xs : ExtGlList) : extsL xs = xs.toL := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [extsL, ExtGlList.toL, ih]

theorem extssL_eq (xs : ExtGlListList) : extssL xs = xs.toL := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [extssL, ExtGlListList.toL, ih]

theorem roundL_eq (xs : OpenedRound) : roundL xs = xs.toL := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [roundL, OpenedRound.toL, ih]

theorem openingsL_eq (xs : BatchMultiOpeningList) : openingsL xs = xs.toL := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [openingsL, BatchMultiOpeningList.toL, ih]

theorem stepsL_eq (xs : CommitPhaseMultiStepList) : stepsL xs = xs.toL := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [stepsL, CommitPhaseMultiStepList.toL, ih]

theorem headersL_eq (xs : ShardHeaderList) : headersL xs = xs.toL := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [headersL, ShardHeaderList.toL, ih]

theorem messagesL_eq (xs : BatchMessageList) : messagesL xs = xs.toL := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [messagesL, BatchMessageList.toL, ih]

theorem proofsL_eq (xs : ShardProofList) : proofsL xs = xs.toL := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [proofsL, ShardProofList.toL, ih]

/-! ## Elements -/

theorem canon_of_lt256 {n : Nat} (hn : n < 256) : Canon n := by
  unfold Canon p
  show n < 18446744069414584321
  omega

theorem repByte_toRep {h : Heap F} {b : Nat} {v : SourceValue F} (r : RepByte h b v) :
    _root_.Refine.RepNat h b v :=
  ⟨r.1, canon_of_lt256 r.2⟩

theorem repExt_toRep {h : Heap F} {e : ExtGl} {v : SourceValue F} (r : RepExt h e v) :
    _root_.Refine.RepExt h e v := r

theorem repDigestP_toRep {h : Heap F} {d : DigestBytes} {v : SourceValue F}
    (r : RepDigestP h d v) : _root_.Refine.RepDigestP h d v := by
  obtain ⟨hd, a, hv, hc⟩ := r
  exact ⟨a, by rw [hv, digestV_type], hc, hd⟩

/-! ## Lists -/

theorem repU8s_toRep {h : Heap F} {xs : NatList} {v : SourceValue F} (r : RepU8s h xs v) :
    _root_.Refine.RepNatList h xs v :=
  repList_imp fieldNodeEnum_eq.symm repByte_toRep r

theorem repWords_toRep {h : Heap F} {xs : U64List} {v : SourceValue F} (r : RepWords h xs v) :
    _root_.Refine.RepU64List h xs v :=
  repList_imp u64NodeEnum_eq.symm id r

theorem repWordss_toRep {h : Heap F} {xs : U64ListList} {v : SourceValue F}
    (r : RepWordss h xs v) : _root_.Refine.RepU64ListList h xs v :=
  repList_imp u64ListNodeEnum_eq.symm repWords_toRep r

theorem repWords3_toRep {h : Heap F} {xs : U64List3} {v : SourceValue F}
    (r : RepWords3 h xs v) : _root_.Refine.RepU64List3 h xs v := by
  unfold RepWords3 at r
  rw [u64sssL_eq] at r
  exact repList_imp u64List3NodeEnum_eq.symm repWordss_toRep r

theorem repExts_toRep {h : Heap F} {xs : ExtGlList} {v : SourceValue F} (r : RepExts h xs v) :
    _root_.Refine.RepExtList h xs v := by
  unfold RepExts at r
  rw [extsL_eq] at r
  exact repList_imp extNodeEnum_eq.symm repExt_toRep r

theorem repExtss_toRep {h : Heap F} {xs : ExtGlListList} {v : SourceValue F}
    (r : RepExtss h xs v) : _root_.Refine.RepExtListList h xs v := by
  unfold RepExtss at r
  rw [extssL_eq] at r
  exact repList_imp extListNodeEnum_eq.symm repExts_toRep r

theorem repRound_toRep {h : Heap F} {xs : OpenedRound} {v : SourceValue F}
    (r : RepRound h xs v) : _root_.Refine.RepOpenedRound h xs v := by
  unfold RepRound at r
  rw [roundL_eq] at r
  exact repList_imp roundNodeEnum_eq.symm repExtss_toRep r

theorem repDigests_toRep {h : Heap F} {xs : DigestBytesList} {v : SourceValue F}
    (r : RepDigests h xs v) : _root_.Refine.RepMerkleCap h xs v := by
  unfold RepDigests at r
  rw [digestsL_eq] at r
  exact repList_imp digestPNodeEnum_eq.symm repDigestP_toRep r

theorem repCaps_toRep {h : Heap F} {xs : MerkleCapList} {v : SourceValue F}
    (r : RepCaps h xs v) : _root_.Refine.RepMerkleCapList h xs v := by
  unfold RepCaps at r
  rw [capsL_eq] at r
  exact repList_imp capListNodeEnum_eq.symm repDigests_toRep r

/-! ## Records -/

theorem repCommitments_toRep {h : Heap F} {c : Commitments} {v : SourceValue F}
    (r : RepCommitments h c v) : _root_.Refine.RepCommitments h c v := by
  obtain ⟨a, b, q, hv, ha, hb, hq⟩ := r
  exact ⟨a, b, q, hv, repDigests_toRep ha, repDigests_toRep hb, repDigests_toRep hq⟩

theorem repOpening_toRep {h : Heap F} {o : BatchMultiOpening} {v : SourceValue F}
    (r : RepOpening h o v) : _root_.Refine.RepBatchOpening h o v := by
  obtain ⟨a, b, hv, ha, hb⟩ := r
  exact ⟨a, b, hv, repWords3_toRep ha, repDigests_toRep hb⟩

theorem repOpenings_toRep {h : Heap F} {xs : BatchMultiOpeningList} {v : SourceValue F}
    (r : RepOpenings h xs v) : _root_.Refine.RepBatchOpeningList h xs v := by
  unfold RepOpenings at r
  rw [openingsL_eq] at r
  exact repList_imp batchOpeningNodeEnum_eq.symm repOpening_toRep r

theorem repStep_toRep {h : Heap F} {s : CommitPhaseMultiStep} {v : SourceValue F}
    (r : RepStep h s v) : _root_.Refine.RepCommitStep h s v := by
  obtain ⟨a, b, hv, hl, ha, hb⟩ := r
  exact ⟨a, b, hv, canon_of_lt256 hl, repExtss_toRep ha, repDigests_toRep hb⟩

theorem repSteps_toRep {h : Heap F} {xs : CommitPhaseMultiStepList} {v : SourceValue F}
    (r : RepSteps h xs v) : _root_.Refine.RepCommitStepList h xs v := by
  unfold RepSteps at r
  rw [stepsL_eq] at r
  exact repList_imp commitStepNodeEnum_eq.symm repStep_toRep r

theorem repFri_toRep {h : Heap F} {f : FriProof} {v : SourceValue F} (r : RepFri h f v) :
    _root_.Refine.RepFriProof h f v := by
  obtain ⟨a, b, c, d, e, hv, ha, hb, hc, hd, he, hq⟩ := r
  exact ⟨a, b, c, d, e, hv, repCaps_toRep ha, repWords_toRep hb, repOpenings_toRep hc,
    repSteps_toRep hd, repExts_toRep he, hq⟩

theorem repPrep_toRep {h : Heap F} {x : PreprocessedOpt} {v : SourceValue F}
    (r : RepPrep h x v) : _root_.Refine.RepPrepOpt h x v := by
  cases x with
  | noPreprocessed => exact r
  | somePreprocessed rr =>
    obtain ⟨a, hv, ha⟩ := r
    exact ⟨a, hv, repRound_toRep ha⟩

theorem repProof_toRep {h : Heap F} {q : ShardProof} {v : SourceValue F} (r : RepProof h q v) :
    _root_.Refine.RepProof h q v := by
  obtain ⟨a, c, i, l, f, qo, po, s1, s2, hv, ha, hc, hi, hl, hf, hqo, hpo, h1, h2⟩ := r
  exact ⟨a, c, i, l, f, qo, po, s1, s2, hv, repU8s_toRep ha, repCommitments_toRep hc,
    repExts_toRep hi, repU8s_toRep hl, repFri_toRep hf, repRound_toRep hqo, repPrep_toRep hpo,
    repRound_toRep h1, repRound_toRep h2⟩

theorem repProofs_toRep {h : Heap F} {xs : ShardProofList} {v : SourceValue F}
    (r : RepProofs h xs v) : _root_.Refine.RepProofList h xs v := by
  unfold RepProofs at r
  rw [proofsL_eq] at r
  exact repList_imp proofNodeEnum_eq.symm repProof_toRep r

theorem repHeader_toRep {h : Heap F} {s : ShardHeader} {v : SourceValue F}
    (r : RepHeader h s v) : _root_.Refine.RepShardHeader h s v := by
  obtain ⟨a, b, c, d, hv, ha, hb, hc, hd⟩ := r
  exact ⟨a, b, c, d, hv, repU8s_toRep ha, repDigests_toRep hb, repU8s_toRep hc,
    repWordss_toRep hd⟩

theorem repHeaders_toRep {h : Heap F} {xs : ShardHeaderList} {v : SourceValue F}
    (r : RepHeaders h xs v) : _root_.Refine.RepShardHeaderList h xs v := by
  unfold RepHeaders at r
  rw [headersL_eq] at r
  exact repList_imp headerNodeEnum_eq.symm repHeader_toRep r

theorem repMessage_toRep {h : Heap F} {m : BatchMessage} {v : SourceValue F}
    (r : RepMessage h m v) : _root_.Refine.RepBatchMessage h m v := by
  obtain ⟨a, hv, ha, hm⟩ := r
  exact ⟨a, hv, repWords_toRep ha, hm⟩

theorem repMessages_toRep {h : Heap F} {xs : BatchMessageList} {v : SourceValue F}
    (r : RepMessages h xs v) : _root_.Refine.RepBatchMessageList h xs v := by
  unfold RepMessages at r
  rw [messagesL_eq] at r
  exact repList_imp messageNodeEnum_eq.symm repMessage_toRep r

/-- **The parsed batch in the official representation.** -/
theorem repBatch_toRep {h : Heap F} {B : BatchProof} {v : SourceValue F} (r : RepBatch h B v) :
    _root_.Refine.RepBatch h B v := by
  obtain ⟨a, b, c, d, hv, ha, hb, hc, hd⟩ := r
  exact ⟨a, b, c, d, hv, repHeaders_toRep ha, repMessages_toRep hb, repProofs_toRep hc,
    repRound_toRep hd⟩

/-- **`read_batch(i, pin)` in the official representation**: a well-formed mirror batch proof
held by the returned value, and the cursor after its `szBatch pin B` bytes. -/
theorem read_batch_shape_rep {i : F} {pin : Nat} (hpin : Canon pin) {r : SourceValue F}
    {h h' : Heap F} (ev : EvalFn W "ProofDeserialize::read_batch" [.field i, natV pin] h r h') :
    Heap.Extends h h' ∧ ∃ (B : BatchProof) (bv : SourceValue F), BatchProofOk pin B ∧
      _root_.Refine.RepBatch h' B bv ∧ r = .tuple [bv, .field (i + (szBatch pin B : F))] := by
  obtain ⟨x, B, bv, hok, hr, hrv⟩ := read_batch_shape hpin ev
  exact ⟨x, B, bv, hok, repBatch_toRep hr, hrv⟩

end Refine.ProofDes
