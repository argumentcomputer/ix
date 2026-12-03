import IxCCAiur.Compression.Refine.StarkVerifier.BatchRep
import IxCCAiur.Compression.Refine.Rep.Sys
import IxCCAiur.Compression.Refine.Rep.Wire

/-! # The batch representations against `Refine.Rep` (`Refine.StarkVerifier.BatchRepBridge`)

`BatchRep.lean` and `Rep/{Proof,Sys}.lean` describe the same deployed layouts. They differ in
presentation only: `BatchRep` lists a mirror list's elements through `ProofDes.…L`, `Rep` through
`….toL`; `BatchRep` names some conjuncts in another order; and `BatchRep`'s digest pointer
`RepDigestP` leaves the pointer's type free, while `Rep`'s fixes it to `digestValTy` (the type
`&(x)` records for a stored digest). So:

* every `Rep` relation implies the `BatchRep` relation of the same name (`…_of_rep`);
* the relations without digests are equivalent (`…_iff_rep` / `…_to_rep`);
* the proof reader's well-formedness at the bound `2^32` is the round trip's
  `Refine.BatchProofOk` (`batchProofOk_of_wf`). -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic
open Aiur.Library.List (RepList)
open StarkWire
open MultiStark (F)
open Refine.ProofDes (headersL proofsL messagesL roundL extssL extsL digestsL capsL u64sssL
  openingsL stepsL)

/-! ## Element lists -/

theorem headersL_toL : ∀ xs : ShardHeaderList, headersL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [headersL, ShardHeaderList.toL, headersL_toL xs]

theorem proofsL_toL : ∀ xs : ShardProofList, proofsL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [proofsL, ShardProofList.toL, proofsL_toL xs]

theorem messagesL_toL : ∀ xs : BatchMessageList, messagesL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [messagesL, BatchMessageList.toL, messagesL_toL xs]

theorem roundL_toL : ∀ xs : OpenedRound, roundL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [roundL, OpenedRound.toL, roundL_toL xs]

theorem extssL_toL : ∀ xs : ExtGlListList, extssL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [extssL, ExtGlListList.toL, extssL_toL xs]

theorem extsL_toL : ∀ xs : ExtGlList, extsL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [extsL, ExtGlList.toL, extsL_toL xs]

theorem digestsL_toL' : ∀ xs : DigestBytesList, digestsL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [digestsL, DigestBytesList.toL, digestsL_toL' xs]

theorem capsL_toL : ∀ xs : MerkleCapList, capsL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [capsL, MerkleCapList.toL, capsL_toL xs]

theorem u64sssL_toL : ∀ xs : U64List3, u64sssL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [u64sssL, U64List3.toL, u64sssL_toL xs]

theorem openingsL_toL : ∀ xs : BatchMultiOpeningList, openingsL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [openingsL, BatchMultiOpeningList.toL, openingsL_toL xs]

theorem stepsL_toL : ∀ xs : CommitPhaseMultiStepList, stepsL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [stepsL, CommitPhaseMultiStepList.toL, stepsL_toL xs]

theorem sysNodesL_toL : ∀ xs : SysNodeList, sysNodesL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [sysNodesL, SysNodeList.toL, sysNodesL_toL xs]

theorem lookupsL_toL : ∀ xs : SysLookupList, lookupsL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [lookupsL, SysLookupList.toL, lookupsL_toL xs]

theorem circuitsL_toL : ∀ xs : SysCircuitList, circuitsL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [circuitsL, SysCircuitList.toL, circuitsL_toL xs]

theorem optIdxsL_toL : ∀ xs : OptIdxList, optIdxsL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [optIdxsL, OptIdxList.toL, optIdxsL_toL xs]

/-! ## Changing the element relation of a list -/

theorem repList_imp {α : Type} {e : String} {R S : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {v : SourceValue F} (f : ∀ a w, R h a w → S h a w)
    (hr : RepList e R h xs v) : RepList e S h xs v := by
  induction hr with
  | nil c => exact .nil c
  | cons c hx _ ih => exact .cons c (f _ _ hx) ih

/-! ## Scalars, extension lists, rounds (equivalent) -/

theorem repExt_iff_rep {h : Heap F} {e : ExtGl} {v : SourceValue F} :
    RepExt h e v ↔ Refine.RepExt h e v := Iff.rfl

theorem repExtList_iff_rep {h : Heap F} {xs : ExtGlList} {v : SourceValue F} :
    RepExtList h xs v ↔ Refine.RepExtList h xs v := by
  unfold RepExtList Refine.RepExtList
  rw [extsL_toL]
  exact ⟨repList_imp fun _ _ x => x, repList_imp fun _ _ x => x⟩

theorem repExtListList_iff_rep {h : Heap F} {xs : ExtGlListList} {v : SourceValue F} :
    RepExtListList h xs v ↔ Refine.RepExtListList h xs v := by
  unfold RepExtListList Refine.RepExtListList
  rw [extssL_toL]
  exact ⟨repList_imp fun _ _ x => repExtList_iff_rep.1 x,
    repList_imp fun _ _ x => repExtList_iff_rep.2 x⟩

theorem repRound_iff_rep {h : Heap F} {xs : OpenedRound} {v : SourceValue F} :
    RepRound h xs v ↔ Refine.RepOpenedRound h xs v := by
  unfold RepRound Refine.RepOpenedRound
  rw [roundL_toL]
  exact ⟨repList_imp fun _ _ x => repExtListList_iff_rep.1 x,
    repList_imp fun _ _ x => repExtListList_iff_rep.2 x⟩

theorem repU64List3_iff_rep {h : Heap F} {xs : U64List3} {v : SourceValue F} :
    RepU64List3 h xs v ↔ Refine.RepU64List3 h xs v := by
  unfold RepU64List3 Refine.RepU64List3
  rw [u64sssL_toL]
  exact ⟨repList_imp fun _ _ x => x, repList_imp fun _ _ x => x⟩

theorem repMessage_iff_rep {h : Heap F} {m : BatchMessage} {v : SourceValue F} :
    RepMessage h m v ↔ Refine.RepBatchMessage h m v := Iff.rfl

theorem repMessages_iff_rep {h : Heap F} {xs : BatchMessageList} {v : SourceValue F} :
    RepMessages h xs v ↔ Refine.RepBatchMessageList h xs v := by
  unfold RepMessages Refine.RepBatchMessageList
  rw [messagesL_toL]
  exact ⟨repList_imp fun _ _ x => x, repList_imp fun _ _ x => x⟩

/-! ## Digests (`Rep` fixes the pointer type) -/

theorem repDigestP_of_rep {h : Heap F} {d : DigestBytes} {v : SourceValue F}
    (r : Refine.RepDigestP h d v) : RepDigestP h d v := by
  obtain ⟨a, hv, ha, ok⟩ := r
  exact ⟨ok, _, a, hv, ha⟩

theorem repDigestList_of_rep {h : Heap F} {xs : DigestBytesList} {v : SourceValue F}
    (r : Refine.RepMerkleCap h xs v) : RepDigestList h xs v := by
  unfold RepDigestList
  rw [digestsL_toL']
  exact repList_imp (fun _ _ x => repDigestP_of_rep x) r

theorem repCapList_of_rep {h : Heap F} {xs : MerkleCapList} {v : SourceValue F}
    (r : Refine.RepMerkleCapList h xs v) : RepCapList h xs v := by
  unfold RepCapList
  rw [capsL_toL]
  exact repList_imp (fun _ _ x => repDigestList_of_rep x) r

/-! ## The batch proof -/

theorem repCommitments_of_rep {h : Heap F} {c : Commitments} {v : SourceValue F}
    (r : Refine.RepCommitments h c v) : RepCommitments h c v := by
  obtain ⟨a, b, q, hv, ha, hb, hq⟩ := r
  exact ⟨a, b, q, hv, repDigestList_of_rep ha, repDigestList_of_rep hb, repDigestList_of_rep hq⟩

theorem repOpening_of_rep {h : Heap F} {o : BatchMultiOpening} {v : SourceValue F}
    (r : Refine.RepBatchOpening h o v) : RepOpening h o v := by
  obtain ⟨a, b, hv, ha, hb⟩ := r
  exact ⟨a, b, hv, repU64List3_iff_rep.2 ha, repDigestList_of_rep hb⟩

theorem repOpenings_of_rep {h : Heap F} {xs : BatchMultiOpeningList} {v : SourceValue F}
    (r : Refine.RepBatchOpeningList h xs v) : RepOpenings h xs v := by
  unfold RepOpenings
  rw [openingsL_toL]
  exact repList_imp (fun _ _ x => repOpening_of_rep x) r

theorem repStep_of_rep {h : Heap F} {s : CommitPhaseMultiStep} {v : SourceValue F}
    (r : Refine.RepCommitStep h s v) : RepStep h s v := by
  obtain ⟨a, b, hv, c, ha, hb⟩ := r
  exact ⟨a, b, hv, c, repExtListList_iff_rep.2 ha, repDigestList_of_rep hb⟩

theorem repSteps_of_rep {h : Heap F} {xs : CommitPhaseMultiStepList} {v : SourceValue F}
    (r : Refine.RepCommitStepList h xs v) : RepSteps h xs v := by
  unfold RepSteps
  rw [stepsL_toL]
  exact repList_imp (fun _ _ x => repStep_of_rep x) r

theorem repFriProof_of_rep {h : Heap F} {f : FriProof} {v : SourceValue F}
    (r : Refine.RepFriProof h f v) : RepFriProof h f v := by
  obtain ⟨a, b, c, d, e, hv, ha, hb, hc, hd, he, ok⟩ := r
  exact ⟨a, b, c, d, e, hv, repCapList_of_rep ha, hb, repOpenings_of_rep hc, repSteps_of_rep hd,
    repExtList_iff_rep.2 he, ok⟩

theorem repPrepOpt_iff_rep {h : Heap F} {x : PreprocessedOpt} {v : SourceValue F} :
    RepPrepOpt h x v ↔ Refine.RepPrepOpt h x v := by
  cases x with
  | noPreprocessed => exact Iff.rfl
  | somePreprocessed rd =>
    exact ⟨fun ⟨a, hv, ha⟩ => ⟨a, hv, repRound_iff_rep.1 ha⟩,
      fun ⟨a, hv, ha⟩ => ⟨a, hv, repRound_iff_rep.2 ha⟩⟩

theorem repProof_of_rep {h : Heap F} {q : ShardProof} {v : SourceValue F}
    (r : Refine.RepProof h q v) : RepProof h q v := by
  obtain ⟨a, c, i, l, f, qo, po, s1, s2, hv, ha, hc, hi, hl, hf, hqo, hpo, hs1, hs2⟩ := r
  exact ⟨a, c, i, l, f, qo, po, s1, s2, hv, ha, repCommitments_of_rep hc,
    repExtList_iff_rep.2 hi, hl, repFriProof_of_rep hf, repRound_iff_rep.2 hqo,
    repPrepOpt_iff_rep.2 hpo, repRound_iff_rep.2 hs1, repRound_iff_rep.2 hs2⟩

theorem repProofs_of_rep {h : Heap F} {xs : ShardProofList} {v : SourceValue F}
    (r : Refine.RepProofList h xs v) : RepProofs h xs v := by
  unfold RepProofs
  rw [proofsL_toL]
  exact repList_imp (fun _ _ x => repProof_of_rep x) r

theorem repHeader_of_rep {h : Heap F} {s : ShardHeader} {v : SourceValue F}
    (r : Refine.RepShardHeader h s v) : RepHeader h s v := by
  obtain ⟨a, b, c, d, hv, ha, hb, hc, hd⟩ := r
  exact ⟨a, b, c, d, hv, ha, repDigestList_of_rep hb, hc, hd⟩

theorem repHeaders_of_rep {h : Heap F} {xs : ShardHeaderList} {v : SourceValue F}
    (r : Refine.RepShardHeaderList h xs v) : RepHeaders h xs v := by
  unfold RepHeaders
  rw [headersL_toL]
  exact repList_imp (fun _ _ x => repHeader_of_rep x) r

/-- **A batch in `Rep`'s layout is one in `BatchRep`'s.** -/
theorem repBatch_of_rep {h : Heap F} {B : BatchProof} {v : SourceValue F}
    (r : Refine.RepBatch h B v) : RepBatch h B v := by
  obtain ⟨a, b, c, d, hv, ha, hb, hc, hd⟩ := r
  exact ⟨a, b, c, d, hv, repHeaders_of_rep ha, repMessages_iff_rep.2 hb, repProofs_of_rep hc,
    repRound_iff_rep.2 hd⟩

/-! ## The verifying key -/

theorem repSysNode_iff_rep {h : Heap F} {n : SysNode} {v : SourceValue F} :
    RepSysNode h n v ↔ Refine.RepSysNode h n v := by
  cases n <;> simp [RepSysNode, Refine.RepSysNode, sysNodeV, SysNodeCanon, sysNodeE]

theorem repSysNodes_iff_rep {h : Heap F} {xs : SysNodeList} {v : SourceValue F} :
    RepSysNodes h xs v ↔ Refine.RepSysNodeList h xs v := by
  unfold RepSysNodes Refine.RepSysNodeList
  rw [sysNodesL_toL]
  exact ⟨repList_imp fun _ _ x => repSysNode_iff_rep.1 x,
    repList_imp fun _ _ x => repSysNode_iff_rep.2 x⟩

theorem repSysLookups_iff_rep {h : Heap F} {xs : SysLookupList} {v : SourceValue F} :
    RepSysLookups h xs v ↔ Refine.RepSysLookupList h xs v := by
  unfold RepSysLookups Refine.RepSysLookupList
  rw [lookupsL_toL]
  exact ⟨repList_imp fun _ _ x => x, repList_imp fun _ _ x => x⟩

theorem repSysCircuit_iff_rep {h : Heap F} {c : SysCircuit} {v : SourceValue F} :
    RepSysCircuit h c v ↔ Refine.RepSysCircuit h c v := by
  constructor
  · rintro ⟨n, z, l, hv, c1, c2, c3, c4, c5, c6, c7, hn, hz, hl⟩
    exact ⟨n, z, l, hv, repSysNodes_iff_rep.1 hn, hz, repSysLookups_iff_rep.1 hl,
      c1, c2, c3, c4, c5, c6, c7⟩
  · rintro ⟨n, z, l, hv, hn, hz, hl, c1, c2, c3, c4, c5, c6, c7⟩
    exact ⟨n, z, l, hv, c1, c2, c3, c4, c5, c6, c7, repSysNodes_iff_rep.2 hn, hz,
      repSysLookups_iff_rep.2 hl⟩

theorem repSysCircuits_iff_rep {h : Heap F} {xs : SysCircuitList} {v : SourceValue F} :
    RepSysCircuits h xs v ↔ Refine.RepSysCircuitList h xs v := by
  unfold RepSysCircuits Refine.RepSysCircuitList
  rw [circuitsL_toL]
  exact ⟨repList_imp fun _ _ x => repSysCircuit_iff_rep.1 x,
    repList_imp fun _ _ x => repSysCircuit_iff_rep.2 x⟩

theorem repSysParams_iff_rep {h : Heap F} {s : SysParams} {v : SourceValue F} :
    RepSysParams h s v ↔ Refine.RepSysParams h s v := Iff.rfl

theorem repOptIdxs_iff_rep {h : Heap F} {xs : OptIdxList} {v : SourceValue F} :
    RepOptIdxs h xs v ↔ Refine.RepOptIdxList h xs v := by
  have e : ∀ (o : OptIdx) (w : SourceValue F), RepOptIdx h o w ↔ Refine.RepOptIdx h o w := by
    intro o w
    cases o <;> simp [RepOptIdx, Refine.RepOptIdx, optIdxV, OptIdxCanon]
  unfold RepOptIdxs Refine.RepOptIdxList
  rw [optIdxsL_toL]
  exact ⟨repList_imp fun _ _ x => (e _ _).1 x, repList_imp fun _ _ x => (e _ _).2 x⟩

theorem repOptCommit_of_rep {h : Heap F} {o : OptCommit} {v : SourceValue F}
    (r : Refine.RepOptCommit h o v) : RepOptCommit h o v := by
  cases o with
  | noCommit => exact r
  | someCommit cap =>
    obtain ⟨a, hv, ha⟩ := r
    exact ⟨a, hv, repDigestList_of_rep ha⟩

/-- **A key in `Rep`'s layout is one in `BatchRep`'s.** -/
theorem repSys_of_rep {h : Heap F} {S : SysKey} {v : SourceValue F}
    (r : Refine.RepSys h S v) : RepSys h S v := by
  obtain ⟨l, c, o, i, hv, hp, hl, hc, ho, hi⟩ := r
  exact ⟨_, l, c, o, i, hv, ⟨rfl, hp⟩, hl, repSysCircuits_iff_rep.2 hc, repOptCommit_of_rep ho,
    repOptIdxs_iff_rep.2 hi⟩

/-! ## Well-formedness: the reader's bound `2^32` is the round trip's -/

section Wf

open Refine.ProofDes

theorem natListBytes_of {xs : NatList} (h : ∀ b ∈ xs.toL, b < 256) : NatListBytes xs := by
  induction xs with
  | nil => trivial
  | cons b r ih =>
    simp only [NatList.toL, List.mem_cons, forall_eq_or_imp] at h
    exact ⟨h.1, ih h.2⟩

theorem natListLen_toL' : ∀ xs : NatList, natListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ r => by simp [natListLen, NatList.toL, natListLen_toL' r]; omega

theorem u8VecOk_of {xs : NatList} (w : U8ListWf (2 ^ 32) xs) : U8VecOk xs :=
  ⟨natListBytes_of w.2, by rw [natListLen_toL']; exact w.1⟩

theorem u64ListLen_toL' : ∀ xs : U64List, u64ListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ r => by simp [u64ListLen, U64List.toL, u64ListLen_toL' r]; omega

theorem u64VecOk_of {xs : U64List} (w : U64ListWf (2 ^ 32) xs) : U64VecOk xs := by
  refine ⟨?_, by rw [u64ListLen_toL']; exact w.1⟩
  obtain ⟨-, w⟩ := w
  induction xs with
  | nil => trivial
  | cons x r ih =>
    simp only [U64List.toL, List.mem_cons, forall_eq_or_imp] at w
    exact ⟨w.1, ih w.2⟩

theorem u64ListListLen_toL' : ∀ xs : U64ListList, u64ListListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ r => by simp [u64ListListLen, U64ListList.toL, u64ListListLen_toL' r]; omega

theorem u64VecVecOk_of {xs : U64ListList} (w : U64ListListWf (2 ^ 32) xs) : U64VecVecOk xs := by
  refine ⟨?_, by rw [u64ListListLen_toL']; exact w.1⟩
  obtain ⟨-, w⟩ := w
  induction xs with
  | nil => trivial
  | cons x r ih =>
    simp only [U64ListList.toL, List.mem_cons, forall_eq_or_imp] at w
    exact ⟨u64VecOk_of w.1, ih w.2⟩

theorem u64List3Len_toL : ∀ xs : U64List3, u64List3Len xs = (u64sssL xs).length
  | .nil => rfl
  | .cons _ r => by simp [u64List3Len, u64sssL, u64List3Len_toL r]; omega

theorem u64VecVecVecOk_of {xs : U64List3} (w : U64List3Wf (2 ^ 32) xs) : U64VecVecVecOk xs := by
  refine ⟨?_, by rw [u64List3Len_toL]; exact w.1⟩
  obtain ⟨-, w⟩ := w
  induction xs with
  | nil => trivial
  | cons x r ih =>
    simp only [u64sssL, List.mem_cons, forall_eq_or_imp] at w
    exact ⟨u64VecVecOk_of w.1, ih w.2⟩

theorem extGlListLen_toL' : ∀ xs : ExtGlList, extGlListLen xs = (extsL xs).length
  | .nil => rfl
  | .cons _ r => by simp [extGlListLen, extsL, extGlListLen_toL' r]; omega

theorem extVecOk_of {xs : ExtGlList} (w : ExtListWf (2 ^ 32) xs) : ExtVecOk xs := by
  refine ⟨?_, by rw [extGlListLen_toL']; exact w.1⟩
  obtain ⟨-, w⟩ := w
  induction xs with
  | nil => trivial
  | cons x r ih =>
    simp only [extsL, List.mem_cons, forall_eq_or_imp] at w
    exact ⟨w.1, ih w.2⟩

theorem extGlListListLen_toL' : ∀ xs : ExtGlListList, extGlListListLen xs = (extssL xs).length
  | .nil => rfl
  | .cons _ r => by simp [extGlListListLen, extssL, extGlListListLen_toL' r]; omega

theorem extVecVecOk_of {xs : ExtGlListList} (w : ExtListListWf (2 ^ 32) xs) : ExtVecVecOk xs := by
  refine ⟨?_, by rw [extGlListListLen_toL']; exact w.1⟩
  obtain ⟨-, w⟩ := w
  induction xs with
  | nil => trivial
  | cons x r ih =>
    simp only [extssL, List.mem_cons, forall_eq_or_imp] at w
    exact ⟨extVecOk_of w.1, ih w.2⟩

theorem openedRoundLen_toL : ∀ xs : OpenedRound, openedRoundLen xs = (roundL xs).length
  | .nil => rfl
  | .cons _ r => by simp [openedRoundLen, roundL, openedRoundLen_toL r]; omega

theorem openedRoundOk_of {xs : OpenedRound} (w : OpenedRoundWf (2 ^ 32) xs) : OpenedRoundOk xs := by
  refine ⟨?_, by rw [openedRoundLen_toL]; exact w.1⟩
  obtain ⟨-, w⟩ := w
  induction xs with
  | nil => trivial
  | cons x r ih =>
    simp only [roundL, List.mem_cons, forall_eq_or_imp] at w
    exact ⟨extVecVecOk_of w.1, ih w.2⟩

theorem digestBytesListLen_toL : ∀ xs : DigestBytesList,
    digestBytesListLen xs = (digestsL xs).length
  | .nil => rfl
  | .cons _ r => by simp [digestBytesListLen, digestsL, digestBytesListLen_toL r]; omega

theorem digestVecOk_of {xs : DigestBytesList} (w : DigestListWf (2 ^ 32) xs) : DigestVecOk xs := by
  refine ⟨?_, by rw [digestBytesListLen_toL]; exact w.1⟩
  obtain ⟨-, w⟩ := w
  induction xs with
  | nil => trivial
  | cons x r ih =>
    simp only [digestsL, List.mem_cons, forall_eq_or_imp] at w
    exact ⟨w.1, ih w.2⟩

theorem merkleCapListLen_toL' : ∀ xs : MerkleCapList, merkleCapListLen xs = (capsL xs).length
  | .nil => rfl
  | .cons _ r => by simp [merkleCapListLen, capsL, merkleCapListLen_toL' r]; omega

theorem capVecOk_of {xs : MerkleCapList} (w : CapListWf (2 ^ 32) xs) : CapVecOk xs := by
  refine ⟨?_, by rw [merkleCapListLen_toL']; exact w.1⟩
  obtain ⟨-, w⟩ := w
  induction xs with
  | nil => trivial
  | cons x r ih =>
    simp only [capsL, List.mem_cons, forall_eq_or_imp] at w
    exact ⟨w.1, ih w.2⟩

theorem batchOpeningListLen_toL' : ∀ xs : BatchMultiOpeningList,
    batchOpeningListLen xs = (openingsL xs).length
  | .nil => rfl
  | .cons _ r => by simp [batchOpeningListLen, openingsL, batchOpeningListLen_toL' r]; omega

theorem batchOpeningVecOk_of {xs : BatchMultiOpeningList} (w : BatchOpeningListWf (2 ^ 32) xs) :
    BatchOpeningVecOk xs := by
  refine ⟨?_, by rw [batchOpeningListLen_toL']; exact w.1⟩
  obtain ⟨-, w⟩ := w
  induction xs with
  | nil => trivial
  | cons x r ih =>
    simp only [openingsL, List.mem_cons, forall_eq_or_imp] at w
    exact ⟨⟨u64VecVecVecOk_of w.1.1, digestVecOk_of w.1.2⟩, ih w.2⟩

theorem commitStepListLen_toL' : ∀ xs : CommitPhaseMultiStepList,
    commitStepListLen xs = (stepsL xs).length
  | .nil => rfl
  | .cons _ r => by simp [commitStepListLen, stepsL, commitStepListLen_toL' r]; omega

theorem commitStepVecOk_of {xs : CommitPhaseMultiStepList} (w : CommitStepListWf (2 ^ 32) xs) :
    CommitStepVecOk xs := by
  refine ⟨?_, by rw [commitStepListLen_toL']; exact w.1⟩
  obtain ⟨-, w⟩ := w
  induction xs with
  | nil => trivial
  | cons x r ih =>
    simp only [stepsL, List.mem_cons, forall_eq_or_imp] at w
    exact ⟨⟨w.1.1, extVecVecOk_of w.1.2.1, digestVecOk_of w.1.2.2⟩, ih w.2⟩

theorem friProofOk_of {f : FriProof} (w : FriProofWf (2 ^ 32) f) : FriProofOk f :=
  ⟨capVecOk_of w.1, u64VecOk_of w.2.1, batchOpeningVecOk_of w.2.2.1,
    commitStepVecOk_of w.2.2.2.1, extVecOk_of w.2.2.2.2.1, w.2.2.2.2.2⟩

theorem shardProofOk_of {q : ShardProof} (w : ShardProofWf (2 ^ 32) q) : ShardProofOk q := by
  obtain ⟨a, c, i, l, f, qo, po, s1, s2⟩ := w
  refine ⟨u8VecOk_of a, c, extVecOk_of i, u8VecOk_of l, friProofOk_of f, openedRoundOk_of qo,
    ?_, openedRoundOk_of s1, openedRoundOk_of s2⟩
  cases hq : q.preprocessedOpened with
  | noPreprocessed => trivial
  | somePreprocessed r =>
    rw [hq] at po
    exact openedRoundOk_of po

theorem shardProofListLen_toL' : ∀ xs : ShardProofList, shardProofListLen xs = (proofsL xs).length
  | .nil => rfl
  | .cons _ r => by simp [shardProofListLen, proofsL, shardProofListLen_toL' r]; omega

theorem shardProofVecOk_of {xs : ShardProofList} (w : ShardProofListWf (2 ^ 32) xs) :
    ShardProofVecOk xs := by
  refine ⟨?_, by rw [shardProofListLen_toL']; exact w.1⟩
  obtain ⟨-, w⟩ := w
  induction xs with
  | nil => trivial
  | cons x r ih =>
    simp only [proofsL, List.mem_cons, forall_eq_or_imp] at w
    exact ⟨shardProofOk_of w.1, ih w.2⟩

theorem u64ListAllLtP_of {xs : U64List} (w : AllLtP xs) : u64ListAllLtP xs = 1 := by
  induction xs with
  | nil => rfl
  | cons x r ih =>
    simp only [AllLtP, U64List.toL, List.mem_cons, forall_eq_or_imp] at w
    simp [u64ListAllLtP, w.1, ih w.2]

theorem u64ListListAllLtP_of {xss : U64ListList} (w : ∀ xs ∈ xss.toL, AllLtP xs) :
    u64ListListAllLtP xss = 1 := by
  induction xss with
  | nil => rfl
  | cons x r ih =>
    simp only [U64ListList.toL, List.mem_cons, forall_eq_or_imp] at w
    simp [u64ListListAllLtP, u64ListAllLtP_of w.1, ih w.2]

theorem shardHeaderOk_of {s : ShardHeader} (w : ShardHeaderWf (2 ^ 32) s) : ShardHeaderOk s :=
  ⟨u8VecOk_of w.1, w.2.1, u8VecOk_of w.2.2.1, u64VecVecOk_of w.2.2.2.1,
    u64ListListAllLtP_of w.2.2.2.2⟩

theorem shardHeaderListLen_toL' : ∀ xs : ShardHeaderList,
    shardHeaderListLen xs = (headersL xs).length
  | .nil => rfl
  | .cons _ r => by simp [shardHeaderListLen, headersL, shardHeaderListLen_toL' r]; omega

theorem shardHeaderVecOk_of {xs : ShardHeaderList} (w : ShardHeaderListWf (2 ^ 32) xs) :
    ShardHeaderVecOk xs := by
  refine ⟨?_, by rw [shardHeaderListLen_toL']; exact w.1⟩
  obtain ⟨-, w⟩ := w
  induction xs with
  | nil => trivial
  | cons x r ih =>
    simp only [headersL, List.mem_cons, forall_eq_or_imp] at w
    exact ⟨shardHeaderOk_of w.1, ih w.2⟩

theorem batchMessageListLen_toL' : ∀ xs : BatchMessageList,
    batchMessageListLen xs = (messagesL xs).length
  | .nil => rfl
  | .cons _ r => by simp [batchMessageListLen, messagesL, batchMessageListLen_toL' r]; omega

theorem batchMessageVecOk_of {xs : BatchMessageList} (w : BatchMessageListWf (2 ^ 32) xs) :
    BatchMessageVecOk xs := by
  refine ⟨?_, by rw [batchMessageListLen_toL']; exact w.1⟩
  obtain ⟨-, w⟩ := w
  induction xs with
  | nil => trivial
  | cons x r ih =>
    simp only [messagesL, List.mem_cons, forall_eq_or_imp] at w
    exact ⟨⟨u64VecOk_of w.1.1, u64ListAllLtP_of w.1.2.1, w.1.2.2.1, w.1.2.2.2⟩, ih w.2⟩

/-- **The proof reader's well-formedness at the bound `2^32` is the round trip's**:
`ProofDes.BatchProofWf (2^32) pin B` gives `Refine.BatchProofOk pin B`, hence
`readBatchProof pin (encodeBatchProof pin B) = ⟨1, B, .nil⟩` (`Wire.readBatchProof_encode`). -/
theorem batchProofOk_of_wf {pin : Nat} {B : BatchProof} (w : BatchProofWf (2 ^ 32) pin B) :
    Refine.BatchProofOk pin B := by
  obtain ⟨wh, wm, wp, wn⟩ := w
  refine ⟨shardHeaderVecOk_of wh, batchMessageVecOk_of wm, shardProofVecOk_of wp, ?_⟩
  rcases wn with ⟨rfl, e⟩ | ⟨rfl, r⟩
  · simp [e]
  · simp [openedRoundOk_of r]

end Wf

end Refine.StarkVerifier
