import IxCCAiur.Compression.Refine.Pcs.OpenLib

/-! # Reading and building the represented lists (`Refine.Pcs.OpenInv`)

For each list representation of the PCS opening: what a loaded cell says about the mirror list
(`…_inv`: an empty list for `Nil`, a head and a represented tail for `Cons`), and the list a cell
stored at the end of the heap represents (`…_store_nil`, `…_store_cons`). -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library Aiur.Library.List
open StarkWire CompressWrapPure
open MultiStark (F)
open IxVM.Refinement.Lib (load_enum_cell rep_store_cons rep_store_nil)

theorem repNatList_iff {h : Heap F} {xs : NatList} {p : SourceValue F} :
    RepNatList h xs p ↔ RepList MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» RepNat h xs.toL p := by
  unfold RepNatList
  rw [fieldNodeEnum_eq]

theorem repU64List_iff {h : Heap F} {xs : U64List} {p : SourceValue F} :
    RepU64List h xs p ↔ RepList MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 8]>» RepU64 h xs.toL p := by
  unfold RepU64List
  rw [u64NodeEnum_eq]

theorem repU64ListList_iff {h : Heap F} {xss : U64ListList} {p : SourceValue F} :
    RepU64ListList h xss p ↔
      RepList MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>» RepU64List h xss.toL p := by
  unfold RepU64ListList
  rw [u64ListNodeEnum_eq]

theorem repExtList_iff {h : Heap F} {xs : ExtGlList} {p : SourceValue F} :
    RepExtList h xs p ↔ RepList MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 3]>» RepExt h xs.toL p := by
  unfold RepExtList
  rw [extNodeEnum_eq]

theorem repExtListList_iff {h : Heap F} {xs : ExtGlListList} {p : SourceValue F} :
    RepExtListList h xs p ↔
      RepList MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 3]>>» RepExtList h xs.toL p := by
  unfold RepExtListList
  rw [extListNodeEnum_eq]

theorem repRound_iff {h : Heap F} {xs : OpenedRound} {p : SourceValue F} :
    RepRound h xs p ↔
      RepList MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 3]>>>» RepExtListList h xs.toL p := by
  show RepOpenedRound h xs p ↔ _
  unfold RepOpenedRound
  rw [roundNodeEnum_eq]

theorem repOptIdxList_iff {h : Heap F} {xs : OptIdxList} {p : SourceValue F} :
    RepOptIdxList h xs p ↔
      RepList MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::OptIdx>» RepOptIdx h xs.toL p := by
  unfold RepOptIdxList
  rw [optIdxNodeEnum_eq]

/-! ## Naturals -/

theorem natList_inv {h : Heap F} {xs : NatList} {p v : SourceValue F}
    (hr : RepNatList h xs p) (hl : loadValue h p = .ok v) :
    (xs = .nil ∧ v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" []) ∨
    (∃ n ns q, xs = .cons n ns ∧ v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Cons" [natV n, q] ∧
      Canon n ∧ RepNatList h ns q) := by
  rw [repNatList_iff] at hr
  cases xs with
  | nil =>
    cases hr with
    | nil cell =>
      rw [load_enum_cell cell] at hl
      cases hl
      exact .inl ⟨rfl, rfl⟩
  | cons n ns =>
    cases hr with
    | cons cell hx hxs =>
      rw [load_enum_cell cell] at hl
      cases hl
      obtain ⟨rfl, hc⟩ := hx
      exact .inr ⟨n, ns, _, rfl, rfl, hc, repNatList_iff.2 hxs⟩

theorem natList_store_nil (h : Heap F) :
    RepNatList (h ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" []]) .nil
      (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>») h.length) :=
  repNatList_iff.2 (rep_store_nil h)

theorem natList_store_cons {h : Heap F} {n : Nat} {ns : NatList} {p : SourceValue F}
    (hn : Canon n) (hns : RepNatList h ns p) :
    RepNatList (h ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Cons" [natV n, p]]) (.cons n ns)
      (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>») h.length) :=
  repNatList_iff.2 (rep_store_cons repNat_mono ⟨rfl, hn⟩ (repNatList_iff.1 hns))

/-- A list of log degrees: a list of bytes. -/
theorem u8List_inv {h : Heap F} {xs : NatList} {p v : SourceValue F}
    (hr : RepU8List h xs p) (hl : loadValue h p = .ok v) :
    (xs = .nil ∧ v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" []) ∨
    (∃ n ns q, xs = .cons n ns ∧ v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Cons" [natV n, q] ∧
      n < 256 ∧ RepU8List h ns q) := by
  rcases natList_inv hr.1 hl with ⟨rfl, rfl⟩ | ⟨n, ns, q, rfl, rfl, -, hns⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨n, ns, q, rfl, rfl, hr.2 n (by simp [NatList.toL]),
      hns, fun b hb => hr.2 b (by simp [NatList.toL, hb])⟩

/-! ## Optional indices -/

theorem optIdxList_inv {h : Heap F} {xs : OptIdxList} {p v : SourceValue F}
    (hr : RepOptIdxList h xs p) (hl : loadValue h p = .ok v) :
    (xs = .nil ∧ v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::OptIdx>» "Nil" []) ∨
    (∃ o os w q, xs = .cons o os ∧
      v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::OptIdx>» "Cons" [w, q] ∧
      RepOptIdx h o w ∧ RepOptIdxList h os q) := by
  rw [repOptIdxList_iff] at hr
  cases xs with
  | nil =>
    cases hr with
    | nil cell =>
      rw [load_enum_cell cell] at hl
      cases hl
      exact .inl ⟨rfl, rfl⟩
  | cons o os =>
    cases hr with
    | cons cell hx hxs =>
      rw [load_enum_cell cell] at hl
      cases hl
      exact .inr ⟨o, os, _, _, rfl, rfl, hx, repOptIdxList_iff.2 hxs⟩

/-! ## Extension elements -/

theorem extList_inv {h : Heap F} {xs : ExtGlList} {p v : SourceValue F}
    (hr : RepExtList h xs p) (hl : loadValue h p = .ok v) :
    (xs = .nil ∧ v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 3]>» "Nil" []) ∨
    (∃ e es q, xs = .cons e es ∧ v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 3]>» "Cons" [extV e, q] ∧
      ExtOk e ∧ RepExtList h es q) := by
  rw [repExtList_iff] at hr
  cases xs with
  | nil =>
    cases hr with
    | nil cell =>
      rw [load_enum_cell cell] at hl
      cases hl
      exact .inl ⟨rfl, rfl⟩
  | cons e es =>
    cases hr with
    | cons cell hx hxs =>
      rw [load_enum_cell cell] at hl
      cases hl
      obtain ⟨rfl, hc⟩ := hx
      exact .inr ⟨e, es, _, rfl, rfl, hc, repExtList_iff.2 hxs⟩

theorem extList_store_nil (h : Heap F) :
    RepExtList (h ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 3]>» "Nil" []]) .nil
      (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 3]>») h.length) :=
  repExtList_iff.2 (rep_store_nil h)

theorem extList_store_cons {h : Heap F} {e : ExtGl} {es : ExtGlList} {p : SourceValue F}
    (he : ExtOk e) (hes : RepExtList h es p) :
    RepExtList (h ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 3]>» "Cons" [extV e, p]]) (.cons e es)
      (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 3]>») h.length) :=
  repExtList_iff.2 (rep_store_cons repExt_mono ⟨rfl, he⟩ (repExtList_iff.1 hes))

theorem extListList_inv {h : Heap F} {xs : ExtGlListList} {p v : SourceValue F}
    (hr : RepExtListList h xs p) (hl : loadValue h p = .ok v) :
    (xs = .nil ∧ v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 3]>>» "Nil" []) ∨
    (∃ e es w q, xs = .cons e es ∧
      v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 3]>>» "Cons" [w, q] ∧
      RepExtList h e w ∧ RepExtListList h es q) := by
  rw [repExtListList_iff] at hr
  cases xs with
  | nil =>
    cases hr with
    | nil cell =>
      rw [load_enum_cell cell] at hl
      cases hl
      exact .inl ⟨rfl, rfl⟩
  | cons e es =>
    cases hr with
    | cons cell hx hxs =>
      rw [load_enum_cell cell] at hl
      cases hl
      exact .inr ⟨e, es, _, _, rfl, rfl, hx, repExtListList_iff.2 hxs⟩

theorem extListList_store_nil (h : Heap F) :
    RepExtListList (h ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 3]>>» "Nil" []]) .nil
      (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 3]>>») h.length) :=
  repExtListList_iff.2 (rep_store_nil h)

theorem extListList_store_cons {h : Heap F} {e : ExtGlList} {es : ExtGlListList}
    {w p : SourceValue F} (he : RepExtList h e w) (hes : RepExtListList h es p) :
    RepExtListList (h ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 3]>>» "Cons" [w, p]])
      (.cons e es) (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 3]>>») h.length) :=
  repExtListList_iff.2 (rep_store_cons repExtList_mono he (repExtListList_iff.1 hes))

theorem round_inv {h : Heap F} {xs : OpenedRound} {p v : SourceValue F}
    (hr : RepRound h xs p) (hl : loadValue h p = .ok v) :
    (xs = .nil ∧ v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 3]>>>» "Nil" []) ∨
    (∃ e es w q, xs = .cons e es ∧
      v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 3]>>>» "Cons" [w, q] ∧
      RepExtListList h e w ∧ RepRound h es q) := by
  rw [repRound_iff] at hr
  cases xs with
  | nil =>
    cases hr with
    | nil cell =>
      rw [load_enum_cell cell] at hl
      cases hl
      exact .inl ⟨rfl, rfl⟩
  | cons e es =>
    cases hr with
    | cons cell hx hxs =>
      rw [load_enum_cell cell] at hl
      cases hl
      exact .inr ⟨e, es, _, _, rfl, rfl, hx, repRound_iff.2 hxs⟩

theorem round_store_cons {h : Heap F} {e : ExtGlListList} {es : OpenedRound}
    {w p : SourceValue F} (he : RepExtListList h e w) (hes : RepRound h es p) :
    RepRound (h ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 3]>>>» "Cons" [w, p]])
      (.cons e es) (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 3]>>>») h.length) :=
  repRound_iff.2 (rep_store_cons repExtListList_mono he (repRound_iff.1 hes))

/-! ## Words -/

theorem u64List_inv {h : Heap F} {xs : U64List} {p v : SourceValue F}
    (hr : RepU64List h xs p) (hl : loadValue h p = .ok v) :
    (xs = .nil ∧ v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 8]>» "Nil" []) ∨
    (∃ x xs' q, xs = .cons x xs' ∧ v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 8]>» "Cons" [u64V x, q] ∧
      U64Ok x ∧ RepU64List h xs' q) := by
  rw [repU64List_iff] at hr
  cases xs with
  | nil =>
    cases hr with
    | nil cell =>
      rw [load_enum_cell cell] at hl
      cases hl
      exact .inl ⟨rfl, rfl⟩
  | cons x xs' =>
    cases hr with
    | cons cell hx hxs =>
      rw [load_enum_cell cell] at hl
      cases hl
      obtain ⟨rfl, hc⟩ := hx
      exact .inr ⟨x, xs', _, rfl, rfl, hc, repU64List_iff.2 hxs⟩

theorem u64ListList_inv {h : Heap F} {xs : U64ListList} {p v : SourceValue F}
    (hr : RepU64ListList h xs p) (hl : loadValue h p = .ok v) :
    (xs = .nil ∧ v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>» "Nil" []) ∨
    (∃ x xs' w q, xs = .cons x xs' ∧
      v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>» "Cons" [w, q] ∧
      RepU64List h x w ∧ RepU64ListList h xs' q) := by
  rw [repU64ListList_iff] at hr
  cases xs with
  | nil =>
    cases hr with
    | nil cell =>
      rw [load_enum_cell cell] at hl
      cases hl
      exact .inl ⟨rfl, rfl⟩
  | cons x xs' =>
    cases hr with
    | cons cell hx hxs =>
      rw [load_enum_cell cell] at hl
      cases hl
      exact .inr ⟨x, xs', _, _, rfl, rfl, hx, repU64ListList_iff.2 hxs⟩

/-! ## Buckets -/

theorem bucketList_inv {h : Heap F} {xs : BucketList} {p v : SourceValue F}
    (hr : RepBucketList h xs p) (hl : loadValue h p = .ok v) :
    (xs = .nil ∧ v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::Bucket>» "Nil" []) ∨
    (∃ b bs w q, xs = .cons b bs ∧ v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::Bucket>» "Cons" [w, q] ∧
      RepBucket h b w ∧ RepBucketList h bs q) := by
  cases xs with
  | nil =>
    cases hr with
    | nil cell =>
      rw [load_enum_cell cell] at hl
      cases hl
      exact .inl ⟨rfl, rfl⟩
  | cons b bs =>
    cases hr with
    | cons cell hx hxs =>
      rw [load_enum_cell cell] at hl
      cases hl
      exact .inr ⟨b, bs, _, _, rfl, rfl, hx, hxs⟩

theorem bucketList_store_nil (h : Heap F) :
    RepBucketList (h ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::Bucket>» "Nil" []]) .nil
      (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::Bucket>») h.length) :=
  rep_store_nil h

theorem bucketList_store_cons {h : Heap F} {b : Bucket} {bs : BucketList} {w p : SourceValue F}
    (hb : RepBucket h b w) (hbs : RepBucketList h bs p) :
    RepBucketList (h ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::Bucket>» "Cons" [w, p]]) (.cons b bs)
      (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::Bucket>») h.length) :=
  rep_store_cons repBucket_mono hb hbs

theorem heightInfoList_inv {h : Heap F} {xs : HeightInfoList} {p v : SourceValue F}
    (hr : RepHeightInfoList h xs p) (hl : loadValue h p = .ok v) :
    (xs = .nil ∧ v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::HeightInfo>» "Nil" []) ∨
    (∃ b bs w q, xs = .cons b bs ∧ v = .construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::HeightInfo>» "Cons" [w, q] ∧
      RepHeightInfo h b w ∧ RepHeightInfoList h bs q) := by
  cases xs with
  | nil =>
    cases hr with
    | nil cell =>
      rw [load_enum_cell cell] at hl
      cases hl
      exact .inl ⟨rfl, rfl⟩
  | cons b bs =>
    cases hr with
    | cons cell hx hxs =>
      rw [load_enum_cell cell] at hl
      cases hl
      exact .inr ⟨b, bs, _, _, rfl, rfl, hx, hxs⟩

theorem heightInfoList_store_nil (h : Heap F) :
    RepHeightInfoList (h ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::HeightInfo>» "Nil" []]) .nil
      (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::HeightInfo>») h.length) :=
  rep_store_nil h

theorem heightInfoList_store_cons {h : Heap F} {b : HeightInfo} {bs : HeightInfoList}
    {w p : SourceValue F} (hb : RepHeightInfo h b w) (hbs : RepHeightInfoList h bs p) :
    RepHeightInfoList (h ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::HeightInfo>» "Cons" [w, p]])
      (.cons b bs) (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::HeightInfo>») h.length) :=
  rep_store_cons repHeightInfo_mono hb hbs

theorem rollBucketList_store_nil (h : Heap F) :
    RepRollBucketList (h ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::RollBucket>» "Nil" []]) .nil
      (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::RollBucket>») h.length) :=
  rep_store_nil h

theorem rollBucketList_store_cons {h : Heap F} {b : RollBucket} {bs : RollBucketList}
    {w p : SourceValue F} (hb : RepRollBucket h b w) (hbs : RepRollBucketList h bs p) :
    RepRollBucketList (h ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::RollBucket>» "Cons" [w, p]])
      (.cons b bs) (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::RollBucket>») h.length) :=
  rep_store_cons repRollBucket_mono hb hbs

/-! ## Field facts -/

/-- The sum of a byte and a natural below `2^32` is canonical. -/
theorem canon_add_small {a b : Nat} (ha : a < 256) (hb : b < 2 ^ 32) : Canon (a + b) := by
  unfold Canon p
  show a + b < 18446744069414584321
  omega

theorem natV_add (a b : Nat) : (natV (a + b) : SourceValue F) = .field ((a : F) + (b : F)) := by
  simp [natV]

theorem add_eval {a b : F} {v : SourceValue F}
    (op : evalBinOp .add (.field a : SourceValue F) (.field b) = .ok v) : v = .field (a + b) := by
  simp only [evalBinOp, Except.ok.injEq] at op
  exact op.symm

theorem sub_eval {a b : F} {v : SourceValue F}
    (op : evalBinOp .sub (.field a : SourceValue F) (.field b) = .ok v) : v = .field (a - b) := by
  simp only [evalBinOp, Except.ok.injEq] at op
  exact op.symm

theorem mul_eval {a b : F} {v : SourceValue F}
    (op : evalBinOp .mul (.field a : SourceValue F) (.field b) = .ok v) : v = .field (a * b) := by
  simp only [evalBinOp, Except.ok.injEq] at op
  exact op.symm

/-- Two canonical naturals are equal exactly when their difference is zero in the field. -/
theorem sub_eq_zero_iff {a b : Nat} (ha : Canon a) (hb : Canon b) :
    ((a : F) - (b : F) = 0) ↔ a = b := by
  rw [sub_eq_zero]
  exact ⟨natCast_inj ha hb, fun h => by rw [h]⟩

end Refine.Pcs
