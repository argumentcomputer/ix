import IxCCAiur.Compression.Refine.Pcs.OpenBatch
import IxCCAiur.Compression.Refine.Pcs.FriQuery

/-! # The PCS query loop against the mirror (`Refine.Pcs.OpenQuery`)

Completes the refinement of the remaining callees inside `Pcs::query_loop`:

* `ro_fold_3pt_obs`, `bucket_update_3pt_obs`, `open_batch_3pt_obs`: three-point reduced openings
  under stage-1 pinning (`roFold3pt`, `bucketUpdate3pt`, `openBatch3pt`);
* `open_quotient_obs`, `open_prep_obs`, `open_prep_3pt_obs`, `open_prep_batch_obs`: quotient and
  preprocessed round openings (`openQuotient`, `openPrep`, `openPrep3pt`, `openPrepBatch`);
* `finalize_buckets_obs`: DEEP quotient finalization (`finalizeBuckets`);
* `peel_step_sibs_obs`, `verify_one_query_obs`, `query_loop_obs`: the full query loop
  (`peelStepSibs`, `verifyOneQuery`, `queryLoop`), discharging `QueryLoopLeaf'`. -/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library.List
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open IxVM.Refinement.Lib (load_enum_cell rep_store_cons rep_store_nil)

/-! ## Additional list inversion and construction helpers -/

theorem repU64List3_iff {h : Heap F} {xsss : U64List3} {p : SourceValue F} :
    RepU64List3 h xsss p ↔
      RepList MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 8]>>>»
        RepU64ListList h xsss.toL p := by
  unfold RepU64List3
  rw [u64List3NodeEnum_eq]

theorem u64List3_inv {h : Heap F} {xs : U64List3} {p v : SourceValue F}
    (hr : RepU64List3 h xs p) (hl : loadValue h p = .ok v) :
    (xs = .nil ∧ v = .construct
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 8]>>>» "Nil" []) ∨
    (∃ x xs' w q, xs = .cons x xs' ∧
      v = .construct
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 8]>>>» "Cons" [w, q] ∧
      RepU64ListList h x w ∧ RepU64List3 h xs' q) := by
  rw [repU64List3_iff] at hr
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
      exact .inr ⟨x, xs', _, _, rfl, rfl, hx, repU64List3_iff.2 hxs⟩

theorem u64ListList_store_nil (h : Heap F) :
    RepU64ListList (h ++ [.construct
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>» "Nil" []])
      .nil (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>»)
        h.length) :=
  repU64ListList_iff.2 (rep_store_nil h)

theorem u64List3_store_nil' (h : Heap F) :
    RepU64List3 (h ++ [.construct
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 8]>>>» "Nil" []])
      .nil (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 8]>>>»)
        h.length) :=
  repU64List3_iff.2 (rep_store_nil h)

theorem u64List3_store_cons {h : Heap F} {x : U64ListList} {xs : U64List3} {w p : SourceValue F}
    (hx : RepU64ListList h x w) (hxs : RepU64List3 h xs p) :
    RepU64List3 (h ++ [.construct
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 8]>>>» "Cons" [w, p]])
      (.cons x xs)
      (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 8]>>>»)
        h.length) :=
  repU64List3_iff.2 (rep_store_cons repU64ListList_mono hx (repU64List3_iff.1 hxs))

theorem round_store_nil (h : Heap F) :
    RepRound (h ++ [.construct
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 3]>>>» "Nil" []])
      .nil (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 3]>>>»)
        h.length) :=
  repRound_iff.2 (rep_store_nil h)

theorem bitList_store_nil (h : Heap F) :
    RepBitList (h ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" []])
      .nil (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>») h.length) :=
  rep_store_nil h

theorem bitListList_inv {h : Heap F} {xs : BitListList} {p v : SourceValue F}
    (hr : RepBitListList h xs p) (hl : loadValue h p = .ok v) :
    (xs = .nil ∧ v = .construct
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<Field>>» "Nil" []) ∨
    (∃ b bs w q, xs = .cons b bs ∧
      v = .construct
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<Field>>» "Cons" [w, q] ∧
      RepBitList h b w ∧ RepBitListList h bs q) := by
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

theorem rollBucketList_inv {h : Heap F} {xs : RollBucketList} {p v : SourceValue F}
    (hr : RepRollBucketList h xs p) (hl : loadValue h p = .ok v) :
    (xs = .nil ∧ v = .construct
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::RollBucket>» "Nil" []) ∨
    (∃ b bs w q, xs = .cons b bs ∧
      v = .construct
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::RollBucket>» "Cons" [w, q] ∧
      RepRollBucket h b w ∧ RepRollBucketList h bs q) := by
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

theorem repOptIdx_inv {h : Heap F} {o : OptIdx} {v : SourceValue F} (hr : RepOptIdx h o v) :
    (o = .noIdx ∧ v = .construct "SystemDeserialize::OptIdx" "NoIdx" []) ∨
    (∃ j, o = .someIdx j ∧ v = .construct "SystemDeserialize::OptIdx" "SomeIdx" [natV j] ∧ Canon j) := by
  cases o with
  | noIdx => exact .inl ⟨rfl, hr.1⟩
  | someIdx j => exact .inr ⟨j, rfl, hr.1, hr.2⟩

/-! ## Bucket height preservation -/

private def bucketHeights : BucketList → NatList
  | .nil => .nil
  | .cons b rest => .cons b.height (bucketHeights rest)

private theorem bucketsDesc_of_heights_eq {prevH : Nat} :
    ∀ {bs1 bs2 : BucketList}, bucketHeights bs1 = bucketHeights bs2 →
      BucketsDesc prevH bs1 → BucketsDesc prevH bs2
  | .nil, .nil, _, h => h
  | .cons b1 r1, .cons b2 r2, heq, ⟨hh, hrest⟩ => by
    simp only [bucketHeights, NatList.cons.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    show b2.height ≤ prevH ∧ BucketsDesc b2.height r2
    rw [← h1]
    exact ⟨hh, bucketsDesc_of_heights_eq h2 hrest⟩

private theorem bucketUpdate1pt_heights : ∀ (bs : BucketList) (lh : Nat) (px : U64List)
    (pz ws : ExtGlList), (bucketUpdate1pt bs lh px pz ws).ok = 1 →
    bucketHeights (bucketUpdate1pt bs lh px pz ws).buckets = bucketHeights bs
  | .nil, _, _, _, _, h => by simp [bucketUpdate1pt] at h
  | .cons b rest, lh, px, pz, ws, h => by
    unfold bucketUpdate1pt at h ⊢
    by_cases heq : (b.height == lh) = true
    · simp only [heq, ↓reduceIte] at h ⊢
      cases how : b.openWs with
      | nil => simp [how] at h
      | cons w0 ow1 =>
        simp only [how] at h ⊢
        by_cases hbad : (u64ListLen px != extGlListLen pz) = true
        · simp [hbad] at h
        · simp [hbad, bucketHeights]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      simp only [bucketHeights, bucketUpdate1pt_heights rest lh px pz ws h]

private theorem bucketUpdate2pt_heights : ∀ (bs : BucketList) (lh : Nat) (px : U64List)
    (pz0 pz1 ws : ExtGlList), (bucketUpdate2pt bs lh px pz0 pz1 ws).ok = 1 →
    bucketHeights (bucketUpdate2pt bs lh px pz0 pz1 ws).buckets = bucketHeights bs
  | .nil, _, _, _, _, _, h => by simp [bucketUpdate2pt] at h
  | .cons b rest, lh, px, pz0, pz1, ws, h => by
    unfold bucketUpdate2pt at h ⊢
    by_cases heq : (b.height == lh) = true
    · simp only [heq, ↓reduceIte] at h ⊢
      cases how : b.openWs with
      | nil => simp [how] at h
      | cons w0 ow1 =>
        cases ow1 with
        | nil => simp [how] at h
        | cons w1 ow2 =>
          simp only [how] at h ⊢
          by_cases hbad : (u64ListLen px != extGlListLen pz0 || u64ListLen px != extGlListLen pz1) = true
          · simp [hbad] at h
          · simp [hbad, bucketHeights]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      simp only [bucketHeights, bucketUpdate2pt_heights rest lh px pz0 pz1 ws h]

private theorem bucketUpdate3pt_heights : ∀ (bs : BucketList) (lh : Nat) (px : U64List)
    (pz0 pz1 pz2 ws : ExtGlList), (bucketUpdate3pt bs lh px pz0 pz1 pz2 ws).ok = 1 →
    bucketHeights (bucketUpdate3pt bs lh px pz0 pz1 pz2 ws).buckets = bucketHeights bs
  | .nil, _, _, _, _, _, _, h => by simp [bucketUpdate3pt] at h
  | .cons b rest, lh, px, pz0, pz1, pz2, ws, h => by
    unfold bucketUpdate3pt at h ⊢
    by_cases heq : (b.height == lh) = true
    · simp only [heq, ↓reduceIte] at h ⊢
      cases how : b.openWs with
      | nil => simp [how] at h
      | cons w0 ow1 =>
        cases ow1 with
        | nil => simp [how] at h
        | cons w1 ow2 =>
          cases ow2 with
          | nil => simp [how] at h
          | cons w2 ow3 =>
            simp only [how] at h ⊢
            by_cases hbad : (u64ListLen px != extGlListLen pz0 || u64ListLen px != extGlListLen pz1 ||
                u64ListLen px != extGlListLen pz2) = true
            · simp [hbad] at h
            · simp [hbad, bucketHeights]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      simp only [bucketHeights, bucketUpdate3pt_heights rest lh px pz0 pz1 pz2 ws h]

/-! ## `Pcs::ro_fold_3pt` -/

theorem ro_fold_3pt_obs : ∀ (px : U64List) {pz0 pz1 pz2 ws : ExtGlList}
    {vx vz0 vz1 vz2 vw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepU64List h px vx → RepExtList h pz0 vz0 → RepExtList h pz1 vz1 →
    RepExtList h pz2 vz2 → RepExtList h ws vw →
    ObsFn W "Pcs::ro_fold_3pt" [vx, vz0, vz1, vz2, vw] h r h' cs →
    h' = h ∧ u64ListLen px = extGlListLen pz0 ∧ u64ListLen px = extGlListLen pz1 ∧
      u64ListLen px = extGlListLen pz2 ∧ u64ListLen px ≤ extGlListLen ws ∧
      ∃ a b c, r = .tuple [a, b, c] ∧ RepExt h (roFold3pt px pz0 pz1 pz2 ws).e0 a ∧
        RepExt h (roFold3pt px pz0 pz1 pz2 ws).e1 b ∧
        RepExt h (roFold3pt px pz0 pz1 pz2 ws).e2 c := by
  intro px
  induction px with
  | nil =>
    intro pz0 pz1 pz2 ws vx vz0 vz1 vz2 vw r h h' cs hx hz0 hz1 hz2 hw ev
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::ro_fold_3pt».obs ev with
      ⟨ldx, ldz0, ldz1, ldz2, rfl, rfl, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ldx, _⟩
    · rcases extList_inv hz0 ldz0 with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · rcases extList_inv hz1 ldz1 with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
        · rcases extList_inv hz2 ldz2 with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
          · exact ⟨rfl, rfl, rfl, rfl, by simp [u64ListLen], _, _, _, rfl,
              by simpa [roFold3pt] using repExt_zero _,
              by simpa [roFold3pt] using repExt_zero _,
              by simpa [roFold3pt] using repExt_zero _⟩
          · simp at he
        · simp at he
      · simp at he
    · rcases u64List_inv hx ldx with ⟨-, he⟩ | ⟨_, _, _, hnil, _⟩
      · simp at he
      · cases hnil
  | cons lane pxr ih =>
    intro pz0 pz1 pz2 ws vx vz0 vz1 vz2 vw r h h' cs hx hz0 hz1 hz2 hw ev
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::ro_fold_3pt».obs ev with
      ⟨ldx, _⟩ |
      ⟨xlane, xpxr, xz0, xr0, xz1, xr1, xz2, xr2, xw, xwr, m1, cs1, s0, s1, s2, vv, m2, cs2,
        va, vb, vc, m3, cs3, vm0, m4, cs4, vsub0, vc01, vc02, m5, cs5, vp0, m6, cs6, vm1, m7, cs7,
        vsub1, vc11, vc12, m8, cs8, vp1, m9, cs9, vm2, m10, cs10, vsub2, vc21, vc22, m11, cs11,
        vp2, ldx, ldz0, ldz1, ldz2, ldw, erec, elf, hr, pj00, esub0, pj01, pj02, emul0, eadd0,
        pj10, esub1, pj11, pj12, emul1, eadd1, pj20, esub2, pj21, pj22, emul2, eadd2, hh, -⟩
    · rcases u64List_inv hx ldx with ⟨hnil, -⟩ | ⟨_, _, _, _, he, _⟩
      · cases hnil
      · simp at he
    · rcases u64List_inv hx ldx with ⟨hnil, -⟩ | ⟨lane', pxr', q, hcons, he, hlane, hpxr⟩
      · cases hnil
      cases hcons
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extList_inv hz0 ldz0 with ⟨-, he⟩ | ⟨z0, r0, q0, rfl, he, -, hr0⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extList_inv hz1 ldz1 with ⟨-, he⟩ | ⟨z1, r1, q1, rfl, he, -, hr1⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extList_inv hz2 ldz2 with ⟨-, he⟩ | ⟨z2, r2, q2, rfl, he, -, hr2⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extList_inv hw ldw with ⟨-, he⟩ | ⟨w, wr, q3, rfl, he, -, hwr⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, hl0, hl1, hl2, hlw, a, b, c, habc, ⟨rfl, -⟩, ⟨rfl, -⟩, ⟨rfl, -⟩⟩ :=
        ih hpxr hr0 hr1 hr2 hwr erec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at habc
      obtain ⟨rfl, rfl, rfl⟩ := habc
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.limb_to_field_spec elf.erase
      obtain ⟨rfl, h0⟩ := fold_term pj00 esub0 pj01 pj02 emul0 eadd0
      obtain ⟨rfl, h1⟩ := fold_term pj10 esub1 pj11 pj12 emul1 eadd1
      obtain ⟨rfl, h2⟩ := fold_term pj20 esub2 pj21 pj22 emul2 eadd2
      subst hr hh
      refine ⟨rfl, by simp [u64ListLen, extGlListLen, hl0], by simp [u64ListLen, extGlListLen, hl1],
        by simp [u64ListLen, extGlListLen, hl2], by simp [u64ListLen, extGlListLen]; omega,
        _, _, _, rfl, ?_, ?_, ?_⟩
      · simpa [roFold3pt] using h0
      · simpa [roFold3pt] using h1
      · simpa [roFold3pt] using h2

/-! ## `Pcs::bucket_update_3pt` -/

theorem bucket_update_3pt_obs : ∀ (bs : BucketList) {lh : Nat} {px : U64List}
    {pz0 pz1 pz2 ws : ExtGlList} {vb vx vz0 vz1 vz2 vw r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepBucketList h bs vb → Canon lh → RepU64List h px vx → RepExtList h pz0 vz0 →
    RepExtList h pz1 vz1 → RepExtList h pz2 vz2 → RepExtList h ws vw →
    ObsFn W "Pcs::bucket_update_3pt" [vb, natV lh, vx, vz0, vz1, vz2, vw] h r h' cs →
    Heap.Extends h h' ∧ (bucketUpdate3pt bs lh px pz0 pz1 pz2 ws).ok = 1 ∧
      RepBucketList h' (bucketUpdate3pt bs lh px pz0 pz1 pz2 ws).buckets r := by
  intro bs lh px pz0 pz1 pz2 ws vb vx vz0 vz1 vz2 vw r h h' cs hb hlh hx hz0 hz1 hz2 hw ev
  induction bs generalizing vb r h' cs with
  | nil =>
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::bucket_update_3pt».obs ev with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, ldb, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ldb, _⟩
    all_goals
      rcases bucketList_inv hb ldb with ⟨-, he⟩ | ⟨_, _, _, _, hnil, _⟩
      · simp at he
      · cases hnil
  | cons b bs' ih =>
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::bucket_update_3pt».obs ev with
      ⟨xrest, xh, xow, xro0, xro1, xro2, m1, cs1, vsub, xw0, xow1, xw1, xow2, xw2, xow3, m2, cs2,
        xs0, xs1, xs2, va0, m3, cs3, vm0, m4, cs4, va1, m5, cs5, vm1, m6, cs6, va2, m7, cs7, vm2,
        m8, cs8, ldb, opsub, ez, ldw0, ldw1, ldw2, efold, emul0, eadd0, emul1, eadd1, emul2, eadd2,
        hr, hh, -⟩ |
      ⟨xrest, xh, xow, xro0, xro1, xro2, vz', m1, cs1, vsub, vrec, m2, cs2, ldb, opsub, ez, hne,
        hr, hh, erec, -⟩
    all_goals
      rcases bucketList_inv hb ldb with ⟨hnil, -⟩ | ⟨b', bs'', w, q, hcons, he, hbw, hbs'⟩
      · cases hnil
      cases hcons
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨ow, hw', hbh, how, hr0, hr1, hr2⟩ := hbw
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hw'
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hw'
      obtain rfl := sub_eval opsub
    · obtain ⟨hbl, rfl⟩ := isZero_sub_one hbh hlh ez
      rcases extList_inv how ldw0 with ⟨-, he⟩ | ⟨w0, ow1, q1, how0, he, hw0ok, how1⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extList_inv how1 ldw1 with ⟨-, he⟩ | ⟨w1, ow2, q2, how1', he, hw1ok, how2⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extList_inv how2 ldw2 with ⟨-, he⟩ | ⟨w2, ow3, q3, how2', he, hw2ok, how3⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, hl0, hl1, hl2, -, a, c, d, hacd, ⟨rfl, -⟩, ⟨rfl, -⟩, ⟨rfl, -⟩⟩ :=
        ro_fold_3pt_obs px hx hz0 hz1 hz2 hw efold
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hacd
      obtain ⟨rfl, rfl, rfl⟩ := hacd
      obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines emul0.erase
      obtain ⟨rfl, rfl, -⟩ := eg3_add_refines eadd0.erase
      obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines emul1.erase
      obtain ⟨rfl, rfl, -⟩ := eg3_add_refines eadd1.erase
      obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines emul2.erase
      obtain ⟨rfl, rfl, -⟩ := eg3_add_refines eadd2.erase
      subst hr hh
      have hbeq : (b.height == lh) = true := by simp [hbl]
      rw [how2'] at how1'; rw [how1'] at how0
      refine ⟨ext, ?_, ?_⟩
      · simp [bucketUpdate3pt, hbeq, how0, ← hl0, ← hl1, ← hl2]
      · simp only [bucketUpdate3pt, hbeq, how0, ← hl0, ← hl1, ← hl2, ↓reduceIte,
          bne_self_eq_false, Bool.or_self]
        exact bucketList_store_cons
          (repBucket_mk
            (b := { height := b.height, openWs := ow3,
                    ro0 := extAdd b.ro0 (extMul w0 (roFold3pt px pz0 pz1 pz2 ws).e0),
                    ro1 := extAdd b.ro1 (extMul w1 (roFold3pt px pz0 pz1 pz2 ws).e1),
                    ro2 := extAdd b.ro2 (extMul w2 (roFold3pt px pz0 pz1 pz2 ws).e2) })
            hbh how3 (extAdd_ok _ _) (extAdd_ok _ _) (extAdd_ok _ _)) hbs'
    · obtain ⟨hbl, rfl⟩ := isZero_sub_ne hbh hlh ez hne
      obtain ⟨ext1, hok, hrec⟩ := ih hbs' erec
      subst hr hh
      have hbeq : (b.height == lh) = false := by simp [hbl]
      refine ⟨ext, by simpa [bucketUpdate3pt, hbeq] using hok, ?_⟩
      simp only [bucketUpdate3pt, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact bucketList_store_cons
        (repBucket_mono ext1 (repBucket_mk hbh how hr0 hr1 hr2)) hrec

/-! ## `open_batch_3pt`, `open_quotient`, `open_prep`, `open_prep_3pt`, `open_prep_batch` -/

theorem openBatch3pt_cons (bs : BucketList) (lb n : Nat) (ns : NatList) (px : U64List)
    (rows : U64ListList) (pz0 pz1 pz2 : ExtGlList) (ops : OpenedRound) (ws : ExtGlList)
    (hok : (bucketUpdate3pt bs (n + lb) px pz0 pz1 pz2 ws).ok = 1) :
    openBatch3pt bs lb (.cons n ns) (.cons px rows)
        (.cons (.cons pz0 (.cons pz1 (.cons pz2 .nil))) ops) ws =
      openBatch3pt (bucketUpdate3pt bs (n + lb) px pz0 pz1 pz2 ws).buckets lb ns rows ops ws := by
  simp [openBatch3pt, hok]

theorem open_batch_3pt_obs : ∀ (lds : NatList) {bs : BucketList} {lb : Nat}
    {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList}
    {vb vld vr vo vw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepBucketList h bs vb → lb < 2 ^ 32 → RepU8List h lds vld → RepU64ListList h rows vr →
    RepRound h opened vo → RepExtList h ws vw →
    ObsFn W "Pcs::open_batch_3pt" [vb, natV lb, vld, vr, vo, vw] h r h' cs →
    Heap.Extends h h' ∧ (openBatch3pt bs lb lds rows opened ws).ok = 1 ∧
      RepBucketList h' (openBatch3pt bs lb lds rows opened ws).buckets r := by
  intro lds bs lb rows opened ws vb vld vr vo vw r h h' cs hb hlb hld hr ho hw ev
  induction lds generalizing bs rows opened vb vld vr vo r h h' cs with
  | nil =>
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::open_batch_3pt».obs ev with
      ⟨ldl, ldr, ldo, rfl, rfl, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ldl, _⟩
    · rcases u64ListList_inv hr ldr with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      · rcases round_inv ho ldo with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
        · exact ⟨ext, by simp [openBatch3pt], by simpa [openBatch3pt] using hb⟩
        · simp at he
      · simp at he
    · rcases u8List_inv hld ldl with ⟨-, he⟩ | ⟨_, _, _, hnil, _⟩
      · simp at he
      · cases hnil
  | cons n ns ih =>
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::open_batch_3pt».obs ev with
      ⟨ldl, _⟩ |
      ⟨xld, xldr, xpx, xbrr, xmat, xopr, xpz0, xmat1, xpz1, xmat2, xpz2, xmat3, vbu, m1, cs1,
        vlh, vtf, m0, cs0, cs2, ldl, ldr, ldo, ldm, ldm1, ldm2, ldm3, etf, opadd, ebu, erec, -⟩
    · rcases u8List_inv hld ldl with ⟨hnil, -⟩ | ⟨_, _, _, _, he, _⟩
      · cases hnil
      · simp at he
    · rcases u8List_inv hld ldl with ⟨hnil, -⟩ | ⟨n', ns', q, hcons, he, hn, hns⟩
      · cases hnil
      cases hcons
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases u64ListList_inv hr ldr with ⟨-, he⟩ | ⟨px, rows', w1, q1, rfl, he, hpx, hrows'⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases round_inv ho ldo with ⟨-, he⟩ | ⟨mat, ops, w2, q2, rfl, he, hmat, hops⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv hmat ldm with ⟨-, he⟩ | ⟨pz0, mat1, w3, q3, rfl, he, hpz0, hmat1⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv hmat1 ldm1 with ⟨-, he⟩ | ⟨pz1, mat2, w4, q4, rfl, he, hpz1, hmat2⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv hmat2 ldm2 with ⟨-, he⟩ | ⟨pz2, mat3, w5, q5, rfl, he, hpz2, hmat3⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv hmat3 ldm3 with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      swap
      · simp at he
      obtain ⟨rfl, rfl⟩ := u8_to_field etf.erase
      obtain rfl := add_eval opadd
      rw [natV_add'] at ebu
      obtain ⟨ext1, hok, hbu⟩ :=
        bucket_update_3pt_obs bs hb (canon_add_small hn hlb) hpx hpz0 hpz1 hpz2 hw ebu
      obtain ⟨ext2, hok2, hrec⟩ := ih hbu (repU8List_mono ext1 hns)
        (repU64ListList_mono ext1 hrows') (repRound_mono ext1 hops) (repExtList_mono ext1 hw) erec
      rw [openBatch3pt_cons _ _ _ _ _ _ _ _ _ _ _ hok]
      exact ⟨ext, hok2, hrec⟩

theorem openQuotient_cons (bs : BucketList) (lb n : Nat) (ns : NatList) (px : U64List)
    (rows : U64ListList) (pz0 : ExtGlList) (ops : OpenedRound) (ws : ExtGlList)
    (hok : (bucketUpdate1pt bs (n + lb) px pz0 ws).ok = 1) :
    openQuotient bs lb (.cons n ns) (.cons px rows) (.cons (.cons pz0 .nil) ops) ws =
      openQuotient (bucketUpdate1pt bs (n + lb) px pz0 ws).buckets lb ns rows ops ws := by
  simp [openQuotient, hok]

theorem open_quotient_obs : ∀ (lds : NatList) {bs : BucketList} {lb : Nat}
    {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList}
    {vb vld vr vo vw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepBucketList h bs vb → lb < 2 ^ 32 → RepU8List h lds vld → RepU64ListList h rows vr →
    RepRound h opened vo → RepExtList h ws vw →
    ObsFn W "Pcs::open_quotient" [vb, natV lb, vld, vr, vo, vw] h r h' cs →
    Heap.Extends h h' ∧ (openQuotient bs lb lds rows opened ws).ok = 1 ∧
      RepBucketList h' (openQuotient bs lb lds rows opened ws).buckets r := by
  intro lds bs lb rows opened ws vb vld vr vo vw r h h' cs hb hlb hld hr ho hw ev
  induction lds generalizing bs rows opened vb vld vr vo r h h' cs with
  | nil =>
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::open_quotient».obs ev with
      ⟨ldl, ldr, ldo, rfl, rfl, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ldl, _⟩
    · rcases u64ListList_inv hr ldr with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      · rcases round_inv ho ldo with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
        · exact ⟨ext, by simp [openQuotient], by simpa [openQuotient] using hb⟩
        · simp at he
      · simp at he
    · rcases u8List_inv hld ldl with ⟨-, he⟩ | ⟨_, _, _, hnil, _⟩
      · simp at he
      · cases hnil
  | cons n ns ih =>
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::open_quotient».obs ev with
      ⟨ldl, _⟩ |
      ⟨xld, xldr, xpx, xbrr, xmat, xopr, xpz0, xmat1, vbu, m1, cs1, vlh, vtf, m0, cs0, cs2,
        ldl, ldr, ldo, ldm, ldm1, etf, opadd, ebu, erec, -⟩
    · rcases u8List_inv hld ldl with ⟨hnil, -⟩ | ⟨_, _, _, _, he, _⟩
      · cases hnil
      · simp at he
    · rcases u8List_inv hld ldl with ⟨hnil, -⟩ | ⟨n', ns', q, hcons, he, hn, hns⟩
      · cases hnil
      cases hcons
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases u64ListList_inv hr ldr with ⟨-, he⟩ | ⟨px, rows', w1, q1, rfl, he, hpx, hrows'⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases round_inv ho ldo with ⟨-, he⟩ | ⟨mat, ops, w2, q2, rfl, he, hmat, hops⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv hmat ldm with ⟨-, he⟩ | ⟨pz0, mat1, w3, q3, rfl, he, hpz0, hmat1⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv hmat1 ldm1 with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      swap
      · simp at he
      obtain ⟨rfl, rfl⟩ := u8_to_field etf.erase
      obtain rfl := add_eval opadd
      rw [natV_add'] at ebu
      obtain ⟨ext1, hok, hbu⟩ :=
        bucket_update_1pt_obs bs hb (canon_add_small hn hlb) hpx hpz0 hw ebu
      obtain ⟨ext2, hok2, hrec⟩ := ih hbu (repU8List_mono ext1 hns)
        (repU64ListList_mono ext1 hrows') (repRound_mono ext1 hops) (repExtList_mono ext1 hw) erec
      rw [openQuotient_cons _ _ _ _ _ _ _ _ _ hok]
      exact ⟨ext, hok2, hrec⟩

theorem open_prep_obs : ∀ (lds : NatList) {bs : BucketList} {lb : Nat}
    {pis : OptIdxList} {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList}
    {vb vld vpi vr vo vw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepBucketList h bs vb → lb < 2 ^ 32 → RepU8List h lds vld → RepOptIdxList h pis vpi →
    RepU64ListList h rows vr → RepRound h opened vo → RepExtList h ws vw →
    ObsFn W "Pcs::open_prep" [vb, natV lb, vld, vpi, vr, vo, vw] h r h' cs →
    Heap.Extends h h' ∧ (openPrep bs lb lds pis rows opened ws).ok = 1 ∧
      RepBucketList h' (openPrep bs lb lds pis rows opened ws).buckets r := by
  intro lds bs lb pis rows opened ws vb vld vpi vr vo vw r h h' cs hb hlb hld hpi hr ho hw ev
  induction lds generalizing bs pis rows opened vb vld vpi vr vo r h h' cs with
  | nil =>
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::open_prep».obs ev with
      ⟨ldl, ldpi, ldr, ldo, rfl, rfl, -⟩ |
      ⟨_, _, _, _, ldl, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ldl, _⟩
    · rcases optIdxList_inv hpi ldpi with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      · rcases u64ListList_inv hr ldr with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
        · rcases round_inv ho ldo with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
          · exact ⟨ext, by simp [openPrep], by simpa [openPrep] using hb⟩
          · simp at he
        · simp at he
      · simp at he
    · rcases u8List_inv hld ldl with ⟨-, he⟩ | ⟨_, _, _, hnil, _⟩
      · simp at he
      · cases hnil
    · rcases u8List_inv hld ldl with ⟨-, he⟩ | ⟨_, _, _, hnil, _⟩
      · simp at he
      · cases hnil
  | cons n ns ih =>
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::open_prep».obs ev with
      ⟨ldl, _⟩ |
      ⟨xld, xldr, xpir, cs1, ldl, ldpi, erec, -⟩ |
      ⟨xld, xldr, xpir, xj, xpx, xbrr, xmat, xopr, xpz0, xmat1, xpz1, xmat2, vbu, m1, cs1,
        vlh, vtf, m0, cs0, cs2, ldl, ldpi, ldr, ldo, ldm, ldm1, ldm2, etf, opadd, ebu, erec, -⟩
    · rcases u8List_inv hld ldl with ⟨hnil, -⟩ | ⟨_, _, _, _, he, _⟩
      · cases hnil
      · simp at he
    · rcases u8List_inv hld ldl with ⟨hnil, -⟩ | ⟨n', ns', q, hcons, he, -, hns⟩
      · cases hnil
      cases hcons
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases optIdxList_inv hpi ldpi with ⟨-, he⟩ | ⟨o, os, w0, q0, rfl, he, ho0, hos⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases repOptIdx_inv ho0 with ⟨rfl, -⟩ | ⟨j, rfl, h1, -⟩
      swap
      · simp at h1
      obtain ⟨ext1, hok, hrec⟩ := ih hb hns hos hr ho hw erec
      exact ⟨ext, by simpa [openPrep] using hok, by simpa [openPrep] using hrec⟩
    · rcases u8List_inv hld ldl with ⟨hnil, -⟩ | ⟨n', ns', q, hcons, he, hn, hns⟩
      · cases hnil
      cases hcons
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases optIdxList_inv hpi ldpi with ⟨-, he⟩ | ⟨o, os, w0, q0, rfl, he, ho0, hos⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases repOptIdx_inv ho0 with ⟨rfl, h1⟩ | ⟨j, rfl, -, -⟩
      · simp at h1
      rcases u64ListList_inv hr ldr with ⟨-, he⟩ | ⟨px, rows', w1, q1, rfl, he, hpx, hrows'⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases round_inv ho ldo with ⟨-, he⟩ | ⟨mat, ops, w2, q2, rfl, he, hmat, hops⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv hmat ldm with ⟨-, he⟩ | ⟨pz0, mat1, w3, q3, rfl, he, hpz0, hmat1⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv hmat1 ldm1 with ⟨-, he⟩ | ⟨pz1, mat2, w4, q4, rfl, he, hpz1, hmat2⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv hmat2 ldm2 with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      swap
      · simp at he
      obtain ⟨rfl, rfl⟩ := u8_to_field etf.erase
      obtain rfl := add_eval opadd
      rw [natV_add'] at ebu
      obtain ⟨ext1, hok, hbu⟩ :=
        bucket_update_2pt_obs bs hb (canon_add_small hn hlb) hpx hpz0 hpz1 hw ebu
      obtain ⟨ext2, hok2, hrec⟩ := ih hbu (repU8List_mono ext1 hns)
        (repOptIdxList_mono ext1 hos) (repU64ListList_mono ext1 hrows')
        (repRound_mono ext1 hops) (repExtList_mono ext1 hw) erec
      exact ⟨ext, by simpa [openPrep, hok] using hok2, by simpa [openPrep, hok] using hrec⟩

theorem open_prep_3pt_obs : ∀ (lds : NatList) {bs : BucketList} {lb : Nat}
    {pis : OptIdxList} {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList}
    {vb vld vpi vr vo vw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepBucketList h bs vb → lb < 2 ^ 32 → RepU8List h lds vld → RepOptIdxList h pis vpi →
    RepU64ListList h rows vr → RepRound h opened vo → RepExtList h ws vw →
    ObsFn W "Pcs::open_prep_3pt" [vb, natV lb, vld, vpi, vr, vo, vw] h r h' cs →
    Heap.Extends h h' ∧ (openPrep3pt bs lb lds pis rows opened ws).ok = 1 ∧
      RepBucketList h' (openPrep3pt bs lb lds pis rows opened ws).buckets r := by
  intro lds bs lb pis rows opened ws vb vld vpi vr vo vw r h h' cs hb hlb hld hpi hr ho hw ev
  induction lds generalizing bs pis rows opened vb vld vpi vr vo r h h' cs with
  | nil =>
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::open_prep_3pt».obs ev with
      ⟨ldl, ldpi, ldr, ldo, rfl, rfl, -⟩ |
      ⟨_, _, _, _, ldl, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ldl, _⟩
    · rcases optIdxList_inv hpi ldpi with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      · rcases u64ListList_inv hr ldr with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
        · rcases round_inv ho ldo with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
          · exact ⟨ext, by simp [openPrep3pt], by simpa [openPrep3pt] using hb⟩
          · simp at he
        · simp at he
      · simp at he
    · rcases u8List_inv hld ldl with ⟨-, he⟩ | ⟨_, _, _, hnil, _⟩
      · simp at he
      · cases hnil
    · rcases u8List_inv hld ldl with ⟨-, he⟩ | ⟨_, _, _, hnil, _⟩
      · simp at he
      · cases hnil
  | cons n ns ih =>
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::open_prep_3pt».obs ev with
      ⟨ldl, _⟩ |
      ⟨xld, xldr, xpir, cs1, ldl, ldpi, erec, -⟩ |
      ⟨xld, xldr, xpir, xj, xpx, xbrr, xmat, xopr, xpz0, xmat1, xpz1, xmat2, xpz2, xmat3, vbu,
        m1, cs1, vlh, vtf, m0, cs0, cs2, ldl, ldpi, ldr, ldo, ldm, ldm1, ldm2, ldm3, etf, opadd,
        ebu, erec, -⟩
    · rcases u8List_inv hld ldl with ⟨hnil, -⟩ | ⟨_, _, _, _, he, _⟩
      · cases hnil
      · simp at he
    · rcases u8List_inv hld ldl with ⟨hnil, -⟩ | ⟨n', ns', q, hcons, he, -, hns⟩
      · cases hnil
      cases hcons
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases optIdxList_inv hpi ldpi with ⟨-, he⟩ | ⟨o, os, w0, q0, rfl, he, ho0, hos⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases repOptIdx_inv ho0 with ⟨rfl, -⟩ | ⟨j, rfl, h1, -⟩
      swap
      · simp at h1
      obtain ⟨ext1, hok, hrec⟩ := ih hb hns hos hr ho hw erec
      exact ⟨ext, by simpa [openPrep3pt] using hok, by simpa [openPrep3pt] using hrec⟩
    · rcases u8List_inv hld ldl with ⟨hnil, -⟩ | ⟨n', ns', q, hcons, he, hn, hns⟩
      · cases hnil
      cases hcons
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases optIdxList_inv hpi ldpi with ⟨-, he⟩ | ⟨o, os, w0, q0, rfl, he, ho0, hos⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases repOptIdx_inv ho0 with ⟨rfl, h1⟩ | ⟨j, rfl, -, -⟩
      · simp at h1
      rcases u64ListList_inv hr ldr with ⟨-, he⟩ | ⟨px, rows', w1, q1, rfl, he, hpx, hrows'⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases round_inv ho ldo with ⟨-, he⟩ | ⟨mat, ops, w2, q2, rfl, he, hmat, hops⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv hmat ldm with ⟨-, he⟩ | ⟨pz0, mat1, w3, q3, rfl, he, hpz0, hmat1⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv hmat1 ldm1 with ⟨-, he⟩ | ⟨pz1, mat2, w4, q4, rfl, he, hpz1, hmat2⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv hmat2 ldm2 with ⟨-, he⟩ | ⟨pz2, mat3, w5, q5, rfl, he, hpz2, hmat3⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv hmat3 ldm3 with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      swap
      · simp at he
      obtain ⟨rfl, rfl⟩ := u8_to_field etf.erase
      obtain rfl := add_eval opadd
      rw [natV_add'] at ebu
      obtain ⟨ext1, hok, hbu⟩ :=
        bucket_update_3pt_obs bs hb (canon_add_small hn hlb) hpx hpz0 hpz1 hpz2 hw ebu
      obtain ⟨ext2, hok2, hrec⟩ := ih hbu (repU8List_mono ext1 hns)
        (repOptIdxList_mono ext1 hos) (repU64ListList_mono ext1 hrows')
        (repRound_mono ext1 hops) (repExtList_mono ext1 hw) erec
      exact ⟨ext, by simpa [openPrep3pt, hok] using hok2, by simpa [openPrep3pt, hok] using hrec⟩

theorem open_prep_batch_obs {bs : BucketList} {rows : U64ListList} {po : PreprocessedOpt}
    {pis : OptIdxList} {lds : NatList} {lb pinning : Nat} {ws : ExtGlList}
    {vb vr vpo vpi vld vw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hb : RepBucketList h bs vb) (hr : RepU64ListList h rows vr) (hpo : RepPrep h po vpo)
    (hpi : RepOptIdxList h pis vpi) (hld : RepU8List h lds vld) (hlb : lb < 2 ^ 32)
    (hw : RepExtList h ws vw) (hpin : pinning = 0 ∨ pinning = 1)
    (ev : ObsFn W "Pcs::open_prep_batch" [vb, vr, vpo, vpi, vld, natV lb, vw, natV pinning] h r h' cs) :
    Heap.Extends h h' ∧ (openPrepBatch bs rows po pis lds lb ws pinning).ok = 1 ∧
      RepBucketList h' (openPrepBatch bs rows po pis lds lb ws pinning).buckets r := by
  have ext := ev.heap_extends
  rcases MultiStarkSource.Aggregate.Obs.«Pcs::open_prep_batch».obs ev with
    ⟨hpo0, rfl, rfl, -⟩ | ⟨pr, cs1, hne, hpo1, hp0, eop, -⟩ | ⟨pr, cs1, hne, hpo1, hp0, hp1, eop, -⟩
  · cases po with
    | noPreprocessed => exact ⟨ext, by simp [openPrepBatch], by simpa [openPrepBatch] using hb⟩
    | somePreprocessed _ =>
      obtain ⟨_, h1, -⟩ := hpo
      rw [h1] at hpo0; simp at hpo0
  · have : pinning = 0 := by
      rcases hpin with rfl | rfl
      · rfl
      · exact absurd (Value.field.inj hp0) one_ne_zero
    subst this
    cases po with
    | noPreprocessed => exact absurd hpo (hne [] rfl)
    | somePreprocessed rd =>
      obtain ⟨a, ha, hrd⟩ := hpo
      rw [ha] at hpo1
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hpo1
      subst hpo1
      obtain ⟨ext1, hok, hrec⟩ := open_prep_obs lds hb hlb hld hpi hr hrd hw eop
      exact ⟨ext1, by simpa [openPrepBatch] using hok, by simpa [openPrepBatch] using hrec⟩
  · have : pinning = 1 := by
      rcases hpin with rfl | rfl
      · exact absurd rfl hp0
      · rfl
    subst this
    cases po with
    | noPreprocessed => exact absurd hpo (hne [] rfl)
    | somePreprocessed rd =>
      obtain ⟨a, ha, hrd⟩ := hpo
      rw [ha] at hpo1
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hpo1
      subst hpo1
      obtain ⟨ext1, hok, hrec⟩ := open_prep_3pt_obs lds hb hlb hld hpi hr hrd hw eop
      exact ⟨ext1, by simpa [openPrepBatch] using hok, by simpa [openPrepBatch] using hrec⟩

/-! ## Height preservation of the batch-opening passes -/

private theorem bucketUpdate1pt_ok01 : ∀ (bs : BucketList) (lh : Nat) (px : U64List)
    (pz ws : ExtGlList), (bucketUpdate1pt bs lh px pz ws).ok = 0 ∨
      (bucketUpdate1pt bs lh px pz ws).ok = 1
  | .nil, _, _, _, _ => .inl rfl
  | .cons b rest, lh, px, pz, ws => by
    unfold bucketUpdate1pt
    split
    · cases b.openWs with
      | nil => exact .inl rfl
      | cons _ _ =>
        dsimp only
        split
        · exact .inl rfl
        · exact .inr rfl
    · exact bucketUpdate1pt_ok01 rest lh px pz ws

private theorem bucketUpdate2pt_ok01 : ∀ (bs : BucketList) (lh : Nat) (px : U64List)
    (pz0 pz1 ws : ExtGlList), (bucketUpdate2pt bs lh px pz0 pz1 ws).ok = 0 ∨
      (bucketUpdate2pt bs lh px pz0 pz1 ws).ok = 1
  | .nil, _, _, _, _, _ => .inl rfl
  | .cons b rest, lh, px, pz0, pz1, ws => by
    unfold bucketUpdate2pt
    split
    · cases b.openWs with
      | nil => exact .inl rfl
      | cons _ ow1 =>
        cases ow1 with
        | nil => exact .inl rfl
        | cons _ _ =>
          dsimp only
          split
          · exact .inl rfl
          · exact .inr rfl
    · exact bucketUpdate2pt_ok01 rest lh px pz0 pz1 ws

private theorem bucketUpdate3pt_ok01 : ∀ (bs : BucketList) (lh : Nat) (px : U64List)
    (pz0 pz1 pz2 ws : ExtGlList), (bucketUpdate3pt bs lh px pz0 pz1 pz2 ws).ok = 0 ∨
      (bucketUpdate3pt bs lh px pz0 pz1 pz2 ws).ok = 1
  | .nil, _, _, _, _, _, _ => .inl rfl
  | .cons b rest, lh, px, pz0, pz1, pz2, ws => by
    unfold bucketUpdate3pt
    split
    · cases b.openWs with
      | nil => exact .inl rfl
      | cons _ ow1 =>
        cases ow1 with
        | nil => exact .inl rfl
        | cons _ ow2 =>
          cases ow2 with
          | nil => exact .inl rfl
          | cons _ _ =>
            dsimp only
            split
            · exact .inl rfl
            · exact .inr rfl
    · exact bucketUpdate3pt_ok01 rest lh px pz0 pz1 pz2 ws

private theorem openBatch2pt_desc : ∀ (lds : NatList) {prevH : Nat} {bs : BucketList} {lb : Nat}
    {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList},
    BucketsDesc prevH bs → (openBatch2pt bs lb lds rows opened ws).ok = 1 →
    BucketsDesc prevH (openBatch2pt bs lb lds rows opened ws).buckets
  | .nil, prevH, bs, lb, rows, opened, ws, hd, h => by
    cases rows <;> cases opened <;> simp [openBatch2pt] at h ⊢
    exact hd
  | .cons ld rest, prevH, bs, lb, rows, opened, ws, hd, h => by
    cases rows with
    | nil => simp [openBatch2pt] at h
    | cons px br =>
      cases opened with
      | nil => simp [openBatch2pt] at h
      | cons mat op =>
        cases mat with
        | nil => simp [openBatch2pt] at h
        | cons pz0 m1 =>
          cases m1 with
          | nil => simp [openBatch2pt] at h
          | cons pz1 m2 =>
            cases m2 with
            | cons _ _ => simp [openBatch2pt] at h
            | nil =>
              simp only [openBatch2pt] at h ⊢
              rcases bucketUpdate2pt_ok01 bs (ld + lb) px pz0 pz1 ws with h0 | h1
              · simp [h0] at h
              · simp only [h1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h ⊢
                exact openBatch2pt_desc rest
                  (bucketsDesc_of_heights_eq (bucketUpdate2pt_heights _ _ _ _ _ _ h1).symm hd) h

private theorem openBatch3pt_desc : ∀ (lds : NatList) {prevH : Nat} {bs : BucketList} {lb : Nat}
    {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList},
    BucketsDesc prevH bs → (openBatch3pt bs lb lds rows opened ws).ok = 1 →
    BucketsDesc prevH (openBatch3pt bs lb lds rows opened ws).buckets
  | .nil, prevH, bs, lb, rows, opened, ws, hd, h => by
    cases rows <;> cases opened <;> simp [openBatch3pt] at h ⊢
    exact hd
  | .cons ld rest, prevH, bs, lb, rows, opened, ws, hd, h => by
    cases rows with
    | nil => simp [openBatch3pt] at h
    | cons px br =>
      cases opened with
      | nil => simp [openBatch3pt] at h
      | cons mat op =>
        cases mat with
        | nil => simp [openBatch3pt] at h
        | cons pz0 m1 =>
          cases m1 with
          | nil => simp [openBatch3pt] at h
          | cons pz1 m2 =>
            cases m2 with
            | nil => simp [openBatch3pt] at h
            | cons pz2 m3 =>
              cases m3 with
              | cons _ _ => simp [openBatch3pt] at h
              | nil =>
                simp only [openBatch3pt] at h ⊢
                rcases bucketUpdate3pt_ok01 bs (ld + lb) px pz0 pz1 pz2 ws with h0 | h1
                · simp [h0] at h
                · simp only [h1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h ⊢
                  exact openBatch3pt_desc rest
                    (bucketsDesc_of_heights_eq (bucketUpdate3pt_heights _ _ _ _ _ _ _ h1).symm hd) h

private theorem openQuotient_desc : ∀ (lds : NatList) {prevH : Nat} {bs : BucketList} {lb : Nat}
    {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList},
    BucketsDesc prevH bs → (openQuotient bs lb lds rows opened ws).ok = 1 →
    BucketsDesc prevH (openQuotient bs lb lds rows opened ws).buckets
  | .nil, prevH, bs, lb, rows, opened, ws, hd, h => by
    cases rows <;> cases opened <;> simp [openQuotient] at h ⊢
    exact hd
  | .cons ld rest, prevH, bs, lb, rows, opened, ws, hd, h => by
    cases rows with
    | nil => simp [openQuotient] at h
    | cons px br =>
      cases opened with
      | nil => simp [openQuotient] at h
      | cons mat op =>
        cases mat with
        | nil => simp [openQuotient] at h
        | cons pz0 m1 =>
          cases m1 with
          | cons _ _ => simp [openQuotient] at h
          | nil =>
            simp only [openQuotient] at h ⊢
            rcases bucketUpdate1pt_ok01 bs (ld + lb) px pz0 ws with h0 | h1
            · simp [h0] at h
            · simp only [h1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h ⊢
              exact openQuotient_desc rest
                (bucketsDesc_of_heights_eq (bucketUpdate1pt_heights _ _ _ _ _ h1).symm hd) h

private theorem openPrep_desc : ∀ (lds : NatList) {prevH : Nat} {bs : BucketList} {lb : Nat}
    {pis : OptIdxList} {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList},
    BucketsDesc prevH bs → (openPrep bs lb lds pis rows opened ws).ok = 1 →
    BucketsDesc prevH (openPrep bs lb lds pis rows opened ws).buckets
  | .nil, prevH, bs, lb, pis, rows, opened, ws, hd, h => by
    cases pis <;> cases rows <;> cases opened <;> simp [openPrep] at h ⊢
    exact hd
  | .cons ld rest, prevH, bs, lb, pis, rows, opened, ws, hd, h => by
    cases pis with
    | nil => simp [openPrep] at h
    | cons pi pirest =>
      cases pi with
      | noIdx =>
        simp only [openPrep] at h ⊢
        exact openPrep_desc rest hd h
      | someIdx _ =>
        cases rows with
        | nil => simp [openPrep] at h
        | cons px br =>
          cases opened with
          | nil => simp [openPrep] at h
          | cons mat op =>
            cases mat with
            | nil => simp [openPrep] at h
            | cons pz0 m1 =>
              cases m1 with
              | nil => simp [openPrep] at h
              | cons pz1 m2 =>
                cases m2 with
                | cons _ _ => simp [openPrep] at h
                | nil =>
                  simp only [openPrep] at h ⊢
                  rcases bucketUpdate2pt_ok01 bs (ld + lb) px pz0 pz1 ws with h0 | h1
                  · simp [h0] at h
                  · simp only [h1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h ⊢
                    exact openPrep_desc rest
                      (bucketsDesc_of_heights_eq (bucketUpdate2pt_heights _ _ _ _ _ _ h1).symm hd) h

private theorem openPrep3pt_desc : ∀ (lds : NatList) {prevH : Nat} {bs : BucketList} {lb : Nat}
    {pis : OptIdxList} {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList},
    BucketsDesc prevH bs → (openPrep3pt bs lb lds pis rows opened ws).ok = 1 →
    BucketsDesc prevH (openPrep3pt bs lb lds pis rows opened ws).buckets
  | .nil, prevH, bs, lb, pis, rows, opened, ws, hd, h => by
    cases pis <;> cases rows <;> cases opened <;> simp [openPrep3pt] at h ⊢
    exact hd
  | .cons ld rest, prevH, bs, lb, pis, rows, opened, ws, hd, h => by
    cases pis with
    | nil => simp [openPrep3pt] at h
    | cons pi pirest =>
      cases pi with
      | noIdx =>
        simp only [openPrep3pt] at h ⊢
        exact openPrep3pt_desc rest hd h
      | someIdx _ =>
        cases rows with
        | nil => simp [openPrep3pt] at h
        | cons px br =>
          cases opened with
          | nil => simp [openPrep3pt] at h
          | cons mat op =>
            cases mat with
            | nil => simp [openPrep3pt] at h
            | cons pz0 m1 =>
              cases m1 with
              | nil => simp [openPrep3pt] at h
              | cons pz1 m2 =>
                cases m2 with
                | nil => simp [openPrep3pt] at h
                | cons pz2 m3 =>
                  cases m3 with
                  | cons _ _ => simp [openPrep3pt] at h
                  | nil =>
                    simp only [openPrep3pt] at h ⊢
                    rcases bucketUpdate3pt_ok01 bs (ld + lb) px pz0 pz1 pz2 ws with h0 | h1
                    · simp [h0] at h
                    · simp only [h1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h ⊢
                      exact openPrep3pt_desc rest
                        (bucketsDesc_of_heights_eq (bucketUpdate3pt_heights _ _ _ _ _ _ _ h1).symm hd) h

private theorem openPrepBatch_desc {prevH : Nat} {bs : BucketList} {rows : U64ListList}
    {po : PreprocessedOpt} {pis : OptIdxList} {lds : NatList} {lb pinning : Nat} {ws : ExtGlList}
    (hd : BucketsDesc prevH bs) (h : (openPrepBatch bs rows po pis lds lb ws pinning).ok = 1) :
    BucketsDesc prevH (openPrepBatch bs rows po pis lds lb ws pinning).buckets := by
  cases po with
  | noPreprocessed => simpa [openPrepBatch] using hd
  | somePreprocessed rd =>
    simp only [openPrepBatch] at h ⊢
    by_cases hp : (pinning == 1) = true
    · simp only [hp, ↓reduceIte] at h ⊢
      exact openPrep3pt_desc lds hd h
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact openPrep_desc lds hd h

/-! ## `Pcs::finalize_buckets` -/

private theorem bitsL_bitListDrop : ∀ (n : Nat) (bs : BitList),
    bitsL (bitListDrop n bs) = (bitsL bs).drop n
  | 0, bs => by simp [bitListDrop]
  | n + 1, .nil => by simp [bitListDrop, bitsL]
  | n + 1, .cons _ rest => by simp [bitListDrop, bitsL, bitsL_bitListDrop n rest]

private theorem drop_field_name :
    MultiStarkSource.Aggregate.Obs.Names.«Lists::drop<Field>» =
      (Instance.mk "Lists::drop" [.field]).symbol := by
  symm
  apply String.toList_inj.mp
  simp only [MultiStarkSource.Aggregate.Obs.Names.«Lists::drop<Field>», Instance.symbol,
    List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, String.toList_ofList, Symbol.key, Symbol.ty,
    Symbol.tys, Symbol.elems, Symbol.string, Symbol.escapeChar, Symbol.litKeyName,
    Symbol.litKeyTypes, Symbol.litField, String.reduceToList, List.flatMap_cons, List.flatMap_nil,
    Char.reduceEq, Char.reduceToNat, Nat.reduceLeDiff, ↓reduceIte, List.cons_append,
    List.nil_append]

private theorem fieldNode_eq' :
    MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» =
      (Instance.mk "Lists::Node" [.field]).symbol :=
  fieldNodeEnum_eq.symm

private theorem extOfBase_V (x : Nat) :
    (Value.tuple [natV x, .field 0, .field 0] : SourceValue F) = extV (extOfBase x) := by
  simp [extOfBase, extV, natV]

private theorem glCosetShift_eq : glCosetShift = 7 := rfl

private theorem extIsZero_of_extEq_zero {a : ExtGl} (h : extEq a extZero = 1) :
    extIsZero a = 1 := by
  have h1 := (WireBridge.toF3_eq_iff a extZero).2 h
  have h0 : WireBridge.toF3 extZero = 0 := rfl
  rw [h0] at h1
  exact (WireBridge.toF3_eq_zero_iff a).1 h1

theorem finalize_buckets_obs : ∀ (bs : BucketList) {infos : HeightInfoList} {curBits : BitList}
    {prevH lb pinning : Nat} {zeta z0 : ExtGl} {vb vi vc r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepBucketList h bs vb → RepHeightInfoList h infos vi → RepBitList h curBits vc →
    Canon prevH → lb < 2 ^ 32 → ExtOk zeta → (pinning = 0 ∨ pinning = 1) → ExtOk z0 →
    BucketsDesc prevH bs →
    ObsFn W "Pcs::finalize_buckets"
      [vb, vi, vc, natV prevH, natV lb, extV zeta, natV pinning, extV z0] h r h' cs →
    Heap.Extends h h' ∧
      (finalizeBuckets bs infos curBits prevH lb zeta pinning z0).ok = 1 ∧
      RepRollBucketList h'
        (finalizeBuckets bs infos curBits prevH lb zeta pinning z0).rollBuckets r := by
  intro bs infos curBits prevH lb pinning zeta z0 vb vi vc r h h' cs
    hb hi hc hprev hlb hzeta hpin hz0 hdesc ev
  induction bs generalizing infos curBits prevH vb vi vc r h h' cs with
  | nil =>
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::finalize_buckets».obs ev with
      ⟨ldb, ldi, rfl, rfl, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ldb, _⟩
    · rcases heightInfoList_inv hi ldi with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      · exact ⟨ext, by simp [finalizeBuckets], by simpa [finalizeBuckets] using rollBucketList_store_nil h⟩
      · simp at he
    · rcases bucketList_inv hb ldb with ⟨-, he⟩ | ⟨_, _, _, _, hnil, _⟩
      · simp at he
      · cases hnil
  | cons b brest ih =>
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::finalize_buckets».obs ev with
      ⟨ldb, _⟩ |
      ⟨xbrest, xirest, xh, xow, xro0, xro1, xro2, xhih, xzn, xgh, vbits, m1, cs1, vsub, vx, m2,
        cs2, vexp, m3, cs3, vrev, m4, cs4, m5, vd0, m6, cs6, vd1, m7, cs7, vq0, m8, cs8, vq1, m9,
        cs9, vro01, m10, cs10, vm0, vm1, m11, cs11, m12, cs12, vro, m13, cs13, vz, m14, cs14, vrec,
        m15, cs15, ldb, ldi, opsub, edrop, hm5, erev, eexp, egmul, esub0, esub1, einv0, einv1,
        emul0, emul1, eadd01, segPin, segZero, hr, hh, erec, -⟩
    · rcases bucketList_inv hb ldb with ⟨hnil, -⟩ | ⟨_, _, _, _, _, he, _⟩
      · cases hnil
      · simp at he
    · rcases bucketList_inv hb ldb with ⟨hnil, -⟩ | ⟨b', brest', wb, qb, hcons, he, hbw, hbrest⟩
      · cases hnil
      cases hcons
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨ow, hwb, hbh, how, hr0, hr1, hr2⟩ := hbw
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hwb
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hwb
      rcases heightInfoList_inv hi ldi with ⟨-, he⟩ | ⟨info, irest, wi, qi, rfl, he, hiw, hirest⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hwi, -, hzn, hgh⟩ := hiw
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hwi
      obtain ⟨rfl, rfl, rfl⟩ := hwi
      obtain ⟨hble, hdesc'⟩ := hdesc
      obtain rfl := sub_eval opsub
      have hsubCast : (prevH : F) - (b.height : F) = ((prevH - b.height : Nat) : F) := by
        rw [Nat.cast_sub hble]
      have hsubVal : ((prevH : F) - (b.height : F)).val = prevH - b.height := by
        rw [hsubCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hprev)]
      rw [drop_field_name] at edrop
      have hc' : RepList (Instance.mk "Lists::Node" [.field]).symbol RepNat h (bitsL curBits) vc := by
        rw [← fieldNode_eq']; exact hc
      obtain ⟨-, hdrop, hm1⟩ := drop_spec (prevH - b.height) hsubVal edrop hc'
      subst m1
      rw [hsubVal, ← bitsL_bitListDrop] at hdrop
      have hbits : RepBitList h (bitListDrop (prevH - b.height) curBits) vbits := by
        unfold RepBitList; rw [fieldNode_eq']; exact hdrop
      subst hm5
      have ext5 := Heap.Extends.snoc h
        (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" [])
      obtain ⟨ext4, hrev⟩ := glist_rev_refines (repBitList_mono ext5 hbits) (bitList_store_nil h)
        erev.erase
      obtain ⟨rfl, rfl, hexpC⟩ := exp_by_bits_refines hrev eexp.erase
      obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Field.gl_mul_spec egmul.erase
      set xNat := glMul glCosetShift
        (glExpByBits info.genH (bitListRevOnto (bitListDrop (prevH - b.height) curBits) .nil))
      have hxEq : Value.field ((7 : F) * ((glExpByBits info.genH
          (bitListRevOnto (bitListDrop (prevH - b.height) curBits) .nil) : Nat) : F)) =
          natV xNat := by
        simp only [natV, Value.field.injEq, xNat, glCosetShift_eq, glMul]
        change (7 : F) * _ = (((7 * _) % p : Nat) : F)
        rw [ZMod.natCast_mod]
        push_cast
        rfl
      rw [hxEq] at esub0 esub1 segPin
      rw [extOfBase_V] at esub0 esub1
      obtain ⟨rfl, rfl, hd0ok⟩ := eg3_sub_refines esub0.erase
      obtain ⟨rfl, rfl, hd1ok⟩ := eg3_sub_refines esub1.erase
      obtain ⟨hd0nz, rfl, rfl, hq0ok⟩ := eg3_inv_nonzero_refines einv0.erase
      obtain ⟨hd1nz, rfl, rfl, hq1ok⟩ := eg3_inv_nonzero_refines einv1.erase
      obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines emul0.erase
      obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines emul1.erase
      obtain ⟨rfl, rfl, hro01ok⟩ := eg3_add_refines eadd01.erase
      set ro01 := extAdd (extMul (extInvDirect (extSub zeta (extOfBase xNat))) b.ro0)
        (extMul (extInvDirect (extSub info.zetaNext (extOfBase xNat))) b.ro1)
      set roMirror := if pinning == 1 then
        extAdd ro01 (extMul (extInvDirect (extSub z0 (extOfBase xNat))) b.ro2) else ro01
      have hpinSeg : m13 = m10 ∧ vro = extV roMirror ∧ ExtOk roMirror ∧
          (pinning == 1 && extIsZero (extSub z0 (extOfBase xNat)) == 1) = false := by
        cases segPin with
        | n0 hp0 hro hm13 _ =>
          have : pinning = 0 := by
            rcases hpin with rfl | rfl
            · rfl
            · exact absurd (Value.field.inj hp0) one_ne_zero
          subst this hro hm13
          exact ⟨rfl, by simp [roMirror], by simpa [roMirror] using hro01ok, by simp⟩
        | n1 _ _ _ _ _ _ _ _ _ _ hp0 hp1 esub2 einv2 emul2 eadd2 _ =>
          have : pinning = 1 := by
            rcases hpin with rfl | rfl
            · exact absurd rfl hp0
            · rfl
          subst this
          rw [extOfBase_V] at esub2
          obtain ⟨rfl, rfl, -⟩ := eg3_sub_refines esub2.erase
          obtain ⟨hd2nz, rfl, rfl, -⟩ := eg3_inv_nonzero_refines einv2.erase
          obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines emul2.erase
          obtain ⟨rfl, rfl, hroOk⟩ := eg3_add_refines eadd2.erase
          exact ⟨rfl, by simp [roMirror], by simpa [roMirror] using hroOk, by simp [hd2nz]⟩
      obtain ⟨hm13, rfl, hroOk, hd2false⟩ := hpinSeg
      subst m13
      have hlbC : Canon lb := canon_of_lt32 hlb
      have hzeroSeg : m14 = m10 ∧ (if b.height == lb then extIsZero roMirror else 1) = 1 := by
        cases segZero with
        | n1 _ _ _ _ _ _ opsubZ eizZ eeqZ heq1 _ hm14 _ =>
          obtain rfl := sub_eval opsubZ
          obtain ⟨hbeqlb, rfl⟩ := isZero_sub_one hbh hlbC eizZ
          rw [show (Value.tuple [.field 0, .field 0, .field 0] : SourceValue F) = extV extZero by
            simp [extV, extZero, natV]] at eeqZ
          obtain ⟨rfl, hrv, heqC⟩ := eg3_eq_refines eeqZ.erase
          rw [heq1] at hrv
          have heqOne : extEq roMirror extZero = 1 :=
            natCast_inj heqC (by unfold Canon p; show 1 < 18446744069414584321; omega)
              (by simpa using (Value.field.inj hrv).symm)
          subst hm14
          exact ⟨rfl, by simp [hbeqlb, extIsZero_of_extEq_zero heqOne]⟩
        | other _ _ _ _ opsubZ eizZ hneZ _ hm14 _ =>
          obtain rfl := sub_eval opsubZ
          obtain ⟨hbnelb, rfl⟩ := isZero_sub_ne hbh hlbC eizZ hneZ
          subst hm14
          exact ⟨rfl, by simp [hbnelb]⟩
      obtain ⟨hm14, hzeroOk⟩ := hzeroSeg
      subst m14
      have e4 : Heap.Extends h m10 := ext5.trans ext4
      obtain ⟨extRec, hokRec, hrecR⟩ := ih
        (repBucketList_mono e4 hbrest) (repHeightInfoList_mono e4 hirest)
        (repBitList_mono e4 hbits) hbh hdesc' erec
      subst hr hh
      have hfbEq : finalizeBuckets (.cons b brest) (.cons info irest) curBits prevH lb zeta
          pinning z0 =
          { ok := 1
            rollBuckets := .cons { height := b.height, ro := roMirror }
              (finalizeBuckets brest irest (bitListDrop (prevH - b.height) curBits)
                b.height lb zeta pinning z0).rollBuckets } := by
        conv_lhs => unfold finalizeBuckets
        dsimp only
        rw [hd0nz, hd1nz, hd2false]
        rw [show (if (((0 : Nat) == 1 || (0 : Nat) == 1) || false) = true then
            ({ ok := 0, rollBuckets := .nil } : FinalizeBucketsOut) else
            { ok := if ((if b.height == lb then extIsZero roMirror else 1) == 1 &&
                (finalizeBuckets brest irest (bitListDrop (prevH - b.height) curBits) b.height lb
                  zeta pinning z0).ok == 1) then 1 else 0
              rollBuckets := .cons { height := b.height, ro := roMirror }
                (finalizeBuckets brest irest (bitListDrop (prevH - b.height) curBits) b.height lb
                  zeta pinning z0).rollBuckets }) =
            { ok := if ((if b.height == lb then extIsZero roMirror else 1) == 1 &&
                (finalizeBuckets brest irest (bitListDrop (prevH - b.height) curBits) b.height lb
                  zeta pinning z0).ok == 1) then 1 else 0
              rollBuckets := .cons { height := b.height, ro := roMirror }
                (finalizeBuckets brest irest (bitListDrop (prevH - b.height) curBits) b.height lb
                  zeta pinning z0).rollBuckets } from rfl]
        rw [hzeroOk, hokRec]
        rfl
      rw [hfbEq]
      exact ⟨ext, rfl, rollBucketList_store_cons ⟨rfl, hbh, hroOk⟩ hrecR⟩

/-! ## `Pcs::peel_step_sibs` (with lengths) -/

private theorem peelStepSibs_lens : ∀ (ss : OpenedRound), (peelStepSibs ss).ok = 1 →
    extGlListListLen (peelStepSibs ss).qSibs = openedRoundLen ss ∧
      openedRoundLen (peelStepSibs ss).rem = openedRoundLen ss
  | .nil, _ => by simp [peelStepSibs, extGlListListLen, openedRoundLen]
  | .cons sibs rest, h => by
    cases sibs with
    | nil => simp [peelStepSibs] at h
    | cons qsib sibsr =>
      simp only [peelStepSibs] at h ⊢
      obtain ⟨h1, h2⟩ := peelStepSibs_lens rest h
      exact ⟨by simp [extGlListListLen, openedRoundLen, h1],
        by simp [openedRoundLen, h2]⟩

theorem peel_step_sibs_lens (ss : OpenedRound) {vs r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hss : RepRound h ss vs)
    (ev : ObsFn W "Pcs::peel_step_sibs" [vs] h r h' cs) :
    Heap.Extends h h' ∧ (peelStepSibs ss).ok = 1 ∧
      extGlListListLen (peelStepSibs ss).qSibs = openedRoundLen ss ∧
      openedRoundLen (peelStepSibs ss).rem = openedRoundLen ss ∧
      ∃ qs rs, r = .tuple [qs, rs] ∧
        RepExtListList h' (peelStepSibs ss).qSibs qs ∧
        RepRound h' (peelStepSibs ss).rem rs := by
  obtain ⟨hok, ext, qs, rs, hqr, hqR, hrR⟩ := peel_step_sibs_obs ss hss ev
  obtain ⟨h1, h2⟩ := peelStepSibs_lens ss hok
  exact ⟨ext, hok, h1, h2, qs, rs, hqr, hqR, hrR⟩

/-! ## `Pcs::verify_one_query` -/

private theorem arities_eq_onesFor : ∀ (arities : NatList) (ops : ExtGlListList),
    (∀ a ∈ arities.toL, a = 1) → natListLen arities = extGlListListLen ops →
    arities = onesFor ops
  | .nil, .nil, _, _ => rfl
  | .nil, .cons _ _, _, h => by simp [natListLen, extGlListListLen] at h; omega
  | .cons _ _, .nil, _, h => by simp [natListLen, extGlListListLen] at h
  | .cons a rest, .cons o orest, hall, h => by
    have ha : a = 1 := hall a (by simp [NatList.toL])
    have hrest : rest = onesFor orest :=
      arities_eq_onesFor rest orest (fun x hx => hall x (by simp [NatList.toL, hx]))
        (by simp [natListLen, extGlListListLen] at h; omega)
    subst ha hrest
    rfl

private theorem evalFinalPoly_singleton (c : ExtGl) (hc : ExtOk c) (x : Nat) :
    evalFinalPoly (.cons c .nil) x = c := by
  obtain ⟨h0, h1, h2⟩ := hc
  have hp : glPrime = p := rfl
  cases c with
  | mk c0 c1 c2 =>
    simp only [evalFinalPoly, extScale, extZero, glMul, Nat.zero_mul, Nat.zero_mod,
      extAdd, glAdd, Nat.add_zero]
    simp only [hp]
    rw [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

private theorem extEq_symm (a b : ExtGl) : extEq a b = 1 → extEq b a = 1 := by
  intro h
  exact (WireBridge.toF3_eq_iff b a).1 ((WireBridge.toF3_eq_iff a b).2 h).symm

theorem verify_one_query_obs {idxBits : BitList} {rowsS1 rowsS2 rowsQ rowsP : U64ListList}
    {qSibs : ExtGlListList} {arities : NatList} {initBuckets : BucketList}
    {heightInfos : HeightInfoList} {colWs : ExtGlList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {prepIndices : OptIdxList} {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logGmax : Nat} {betas : ExtGlList} {finalEval : ExtGl}
    {pinning : Nat} {z0 : ExtGl}
    {vi vr1 vr2 vrq vrp vqs vib vhi vcw vs1 vs2 vq vpo vpi vld vbet r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hi : RepBitList h idxBits vi) (hr1 : RepU64ListList h rowsS1 vr1)
    (hr2 : RepU64ListList h rowsS2 vr2) (hrq : RepU64ListList h rowsQ vrq)
    (hrp : RepU64ListList h rowsP vrp) (hqs : RepExtListList h qSibs vqs)
    (hib : RepBucketList h initBuckets vib) (hhi : RepHeightInfoList h heightInfos vhi)
    (hcw : RepExtList h colWs vcw) (hs1 : RepRound h stage1 vs1)
    (hs2 : RepRound h stage2 vs2) (hq : RepRound h qOpened vq)
    (hpo : RepPrep h prepOpt vpo) (hpi : RepOptIdxList h prepIndices vpi)
    (hld : RepU8List h logDegrees vld) (hzeta : ExtOk zeta) (hlb : logBlowup < 2 ^ 32)
    (hgC : Canon logGmax) (hbet : RepExtList h betas vbet) (hfe : ExtOk finalEval)
    (hpin : pinning = 0 ∨ pinning = 1) (hz0 : ExtOk z0)
    (hAr1 : ∀ a ∈ arities.toL, a = 1) (hArLen : natListLen arities = extGlListLen betas)
    (hQsLen : extGlListListLen qSibs = extGlListLen betas)
    (hg32 : logGmax ≤ 32) (hgEq : logGmax = logBlowup + extGlListLen betas)
    (hdesc : BucketsDesc logGmax initBuckets)
    (ev : ObsFn W "Pcs::verify_one_query"
      [vi, vr1, vr2, vrq, vrp, vqs, vib, vhi, vcw, vs1, vs2, vq, vpo, vpi, vld, extV zeta,
        natV logBlowup, natV logGmax, vbet, extV finalEval, natV pinning, extV z0] h r h' cs) :
    Heap.Extends h h' ∧
      (verifyOneQuery idxBits rowsS1 rowsS2 rowsQ rowsP qSibs arities initBuckets heightInfos colWs
        stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logBlowup 1
        betas (.cons finalEval .nil) pinning z0).ok = 1 ∧
      RepU64ListList h' (verifyOneQuery idxBits rowsS1 rowsS2 rowsQ rowsP qSibs arities initBuckets
        heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup
        logGmax logBlowup 1 betas (.cons finalEval .nil) pinning z0).rows r := by
  have ext := ev.heap_extends
  obtain ⟨vb1, m1, cs1, vb2, m2, cs2, vb3, m3, cs3, vb4, m4, cs4, vrb, m5, cs5, xror, xh0, xfs,
    viz, m6, cs6, vsub, m7, cs7, xf, xrows, veq, m8, cs8, seg1, eb2, eqo, epb, efin, ldrb, opsub,
    eiz, hiz1, evq, eeq, heq1, hr, hh, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«Pcs::verify_one_query».obs ev
  set b1 := if pinning == 1 then openBatch3pt initBuckets logBlowup logDegrees rowsS1 stage1 colWs
    else openBatch2pt initBuckets logBlowup logDegrees rowsS1 stage1 colWs
  have hb1 : Heap.Extends h m1 ∧ b1.ok = 1 ∧ RepBucketList m1 b1.buckets vb1 ∧
      BucketsDesc logGmax b1.buckets := by
    cases seg1 with
    | n0 _ hp0 eob _ =>
      have : pinning = 0 := by
        rcases hpin with rfl | rfl
        · rfl
        · exact absurd (Value.field.inj hp0) one_ne_zero
      subst this
      obtain ⟨e1, hok, hrep⟩ := open_batch_2pt_obs logDegrees hib hlb hld hr1 hs1 hcw eob
      exact ⟨e1, by simpa [b1] using hok, by simpa [b1] using hrep,
        by simpa [b1] using openBatch2pt_desc logDegrees hdesc hok⟩
    | n1 _ hp0 hp1 eob _ =>
      have : pinning = 1 := by
        rcases hpin with rfl | rfl
        · exact absurd rfl hp0
        · rfl
      subst this
      obtain ⟨e1, hok, hrep⟩ := open_batch_3pt_obs logDegrees hib hlb hld hr1 hs1 hcw eob
      exact ⟨e1, by simpa [b1] using hok, by simpa [b1] using hrep,
        by simpa [b1] using openBatch3pt_desc logDegrees hdesc hok⟩
  obtain ⟨e1, hb1ok, hb1R, hd1⟩ := hb1
  obtain ⟨e2, hb2ok, hb2R⟩ := open_batch_2pt_obs logDegrees hb1R hlb (repU8List_mono e1 hld)
    (repU64ListList_mono e1 hr2) (repRound_mono e1 hs2) (repExtList_mono e1 hcw) eb2
  have hd2 := openBatch2pt_desc logDegrees hd1 hb2ok
  have e12 := e1.trans e2
  obtain ⟨e3, hb3ok, hb3R⟩ := open_quotient_obs logDegrees hb2R hlb (repU8List_mono e12 hld)
    (repU64ListList_mono e12 hrq) (repRound_mono e12 hq) (repExtList_mono e12 hcw) eqo
  have hd3 := openQuotient_desc logDegrees hd2 hb3ok
  have e13 := e12.trans e3
  obtain ⟨e4, hb4ok, hb4R⟩ := open_prep_batch_obs hb3R (repU64ListList_mono e13 hrp)
    (repPrep_mono e13 hpo) (repOptIdxList_mono e13 hpi) (repU8List_mono e13 hld) hlb
    (repExtList_mono e13 hcw) hpin epb
  have hd4 := openPrepBatch_desc hd3 hb4ok
  have e14 := e13.trans e4
  obtain ⟨e5, hfinOk, hfinR⟩ := finalize_buckets_obs _ hb4R (repHeightInfoList_mono e14 hhi)
    (repBitList_mono e14 hi) hgC hlb hzeta hpin hz0 hd4 efin
  have e15 := e14.trans e5
  rcases rollBucketList_inv hfinR ldrb with ⟨-, he⟩ | ⟨b0, roRest, wb0, qrb, hrbEq, he, hb0w, hroRestR⟩
  · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨hwb0, hb0h, hb0ro⟩ := hb0w
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hwb0
  obtain ⟨rfl, rfl⟩ := hwb0
  obtain rfl := sub_eval opsub
  rw [hiz1] at eiz
  obtain ⟨hb0g, rfl⟩ := isZero_sub_one hb0h hgC eiz
  have hArEq : arities = onesFor qSibs := arities_eq_onesFor arities qSibs hAr1 (by omega)
  obtain ⟨hvqOk, e7, fv, rv, hvqr, ⟨rfl, -⟩, hvqRows⟩ := verify_query_obs 1 (le_refl 1) qSibs
    hb0ro (repExtList_mono e15 hbet) (repExtListList_mono e15 hqs) (repBitList_mono e15 hi)
    hroRestR (canon_of_lt32 hlb) (by omega) hg32 hQsLen.symm evq
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvqr
  obtain ⟨rfl, rfl⟩ := hvqr
  obtain ⟨rfl, hrv, heqC⟩ := eg3_eq_refines eeq.erase
  rw [heq1] at hrv
  have heqOne : extEq finalEval (verifyQueryMulti b0.ro betas qSibs (onesFor qSibs) idxBits
      logGmax roRest logBlowup 1).folded = 1 :=
    natCast_inj heqC (by unfold Canon p; show 1 < 18446744069414584321; omega)
      (by simpa using (Value.field.inj hrv).symm)
  have heqSym := extEq_symm _ _ heqOne
  subst hr hh
  have if10 : ∀ {α : Type} (a b : α), (if (1 : Nat) == 0 then a else b) = b := fun _ _ => rfl
  have ifFalse : ∀ {α : Type} (a b : α), (if false = true then a else b) = b := fun _ _ => rfl
  have hmir : verifyOneQuery idxBits rowsS1 rowsS2 rowsQ rowsP qSibs arities initBuckets
      heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup
      logGmax logBlowup 1 betas (.cons finalEval .nil) pinning z0 =
      verifyQueryMulti b0.ro betas qSibs (onesFor qSibs) idxBits logGmax roRest logBlowup 1 := by
    unfold verifyOneQuery
    dsimp only
    rw [hb1ok, if10, hb2ok, if10, hb3ok, if10, hb4ok, if10, hfinOk, if10, hrbEq]
    dsimp only
    rw [hb0g, bne_self_eq_false, ifFalse, hArEq, hvqOk, if10, evalFinalPoly_singleton _ hfe, heqSym]
    rfl
  rw [hmir]
  exact ⟨ext, hvqOk, hvqRows⟩

/-! ## `Pcs::query_loop` and `QueryLoopLeaf'` -/

theorem query_loop_obs : ∀ (indices : BitListList) {s1rows s2rows qrows prows : U64List3}
    {stepSibs : OpenedRound} {arities : NatList} {initBuckets : BucketList}
    {heightInfos : HeightInfoList} {colWs : ExtGlList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {prepIndices : OptIdxList} {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logGmax : Nat} {betas : ExtGlList} {finalEval : ExtGl}
    {pinning : Nat} {z0 : ExtGl}
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepBitListList h indices v1 → RepU64List3 h s1rows v2 → RepU64List3 h s2rows v3 →
    RepU64List3 h qrows v4 → RepU64List3 h prows v5 → RepRound h stepSibs v6 →
    RepBucketList h initBuckets v7 → RepHeightInfoList h heightInfos v8 →
    RepExtList h colWs v9 → RepRound h stage1 v10 → RepRound h stage2 v11 →
    RepRound h qOpened v12 → RepPrep h prepOpt v13 → RepOptIdxList h prepIndices v14 →
    RepU8List h logDegrees v15 → ExtOk zeta → logBlowup < 2 ^ 32 → Canon logGmax →
    RepExtList h betas v16 → ExtOk finalEval → (pinning = 0 ∨ pinning = 1) → ExtOk z0 →
    (∀ a ∈ arities.toL, a = 1) → natListLen arities = extGlListLen betas →
    openedRoundLen stepSibs = extGlListLen betas →
    logGmax ≤ 32 → logGmax = logBlowup + extGlListLen betas →
    BucketsDesc logGmax initBuckets →
    ObsFn W "Pcs::query_loop"
      [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, extV zeta,
        natV logBlowup, natV logGmax, v16, extV finalEval, natV pinning, extV z0] h r h' cs →
    Heap.Extends h h' ∧
      (queryLoop indices s1rows s2rows qrows prows stepSibs arities initBuckets heightInfos colWs
        stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logBlowup 1
        betas (.cons finalEval .nil) pinning z0).ok = 1 ∧
      RepU64List3 h' (queryLoop indices s1rows s2rows qrows prows stepSibs arities initBuckets
        heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup
        logGmax logBlowup 1 betas (.cons finalEval .nil) pinning z0).allRows r := by
  intro indices s1rows s2rows qrows prows stepSibs arities initBuckets heightInfos colWs
    stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax betas
    finalEval pinning z0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 r h h' cs
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hzeta hlb hgC h16 hfe hpin hz0
    hAr1 hArLen hSSLen hg32 hgEq hdesc ev
  induction indices generalizing s1rows s2rows qrows prows stepSibs v1 v2 v3 v4 v5 v6 r h h' cs with
  | nil =>
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::query_loop».obs ev with
      ⟨ldi, lds1, lds2, ldq, ldp, rfl, rfl, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ldi, _⟩
    · rcases u64List3_inv h2 lds1 with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      · rcases u64List3_inv h3 lds2 with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
        · rcases u64List3_inv h4 ldq with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
          · rcases u64List3_inv h5 ldp with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
            · exact ⟨ext, by simp [queryLoop], by simpa [queryLoop] using u64List3_store_nil' h⟩
            · simp at he
          · simp at he
        · simp at he
      · simp at he
    · rcases bitListList_inv h1 ldi with ⟨-, he⟩ | ⟨_, _, _, _, hnil, _⟩
      · simp at he
      · cases hnil
  | cons idxb irest ih =>
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::query_loop».obs ev with
      ⟨ldi, _⟩ |
      ⟨xib, xir, xrs1, xs1r, xrs2, xs2r, xrq, xqr, m1, cs1, xrp, xpr, m2, cs2, xqs, xnss,
        vqout, m3, cs3, vrec, m4, cs4, ldi, lds1, lds2, ldq, segP, epeel, evoq, hr, hh, erec, -⟩
    · rcases bitListList_inv h1 ldi with ⟨hnil, -⟩ | ⟨_, _, _, _, _, he, _⟩
      · cases hnil
      · simp at he
    · rcases bitListList_inv h1 ldi with ⟨hnil, -⟩ | ⟨idxb', irest', wib, qir, hcons, he, hibR, hirR⟩
      · cases hnil
      cases hcons
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases u64List3_inv h2 lds1 with ⟨-, he⟩ | ⟨rS1, s1rest, ws1, qs1, rfl, he, hs1r, hs1rest⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases u64List3_inv h3 lds2 with ⟨-, he⟩ | ⟨rS2, s2rest, ws2, qs2, rfl, he, hs2r, hs2rest⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases u64List3_inv h4 ldq with ⟨-, he⟩ | ⟨rQ, qrest, wq, qq, rfl, he, hqr, hqrest⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      -- prep slice
      have hps : ∃ (rowP : U64ListList) (restP : U64List3),
          Heap.Extends h m1 ∧ RepU64ListList m1 rowP xrp ∧ RepU64List3 m1 restP xpr ∧
          ((prepOpt = .noPreprocessed ∧ rowP = .nil ∧ restP = prows) ∨
           (∃ rd, prepOpt = .somePreprocessed rd ∧ prows = .cons rowP restP)) := by
        cases segP with
        | NoPreprocessed m0 hpo0 hres hm0 hm1 _ =>
          cases prepOpt with
          | noPreprocessed =>
            subst hm0 hm1
            simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
            obtain ⟨rfl, rfl⟩ := hres
            have e0 := Heap.Extends.snoc h
              (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>» "Nil" [])
            exact ⟨.nil, prows, e0, u64ListList_store_nil h, repU64List3_mono e0 h5,
              .inl ⟨rfl, rfl, rfl⟩⟩
          | somePreprocessed _ =>
            obtain ⟨_, ha, -⟩ := h13
            rw [ha] at hpo0; simp at hpo0
        | SomePreprocessed _ _ _ hne hpo1 ldp hres hm1 _ =>
          cases prepOpt with
          | noPreprocessed => exact absurd h13 (hne [] rfl)
          | somePreprocessed rd =>
            subst hm1
            simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
            obtain ⟨rfl, rfl⟩ := hres
            rcases u64List3_inv h5 ldp with ⟨-, he⟩ | ⟨rp, rpr, wp, qp, rfl, he, hrpR, hrprR⟩
            · simp at he
            simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
            obtain ⟨rfl, rfl⟩ := he
            exact ⟨rp, rpr, Heap.Extends.refl _, hrpR, hrprR, .inr ⟨rd, rfl, rfl⟩⟩
      obtain ⟨rowP, restP, e1, hrowPR, hrestPR, hpsCases⟩ := hps
      obtain ⟨e2, hpeelOk, hqsLen, hremLen, qs, rs, hqr, hqsR, hremR⟩ :=
        peel_step_sibs_lens stepSibs (repRound_mono e1 h6) epeel
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hqr
      obtain ⟨rfl, rfl⟩ := hqr
      have e12 := e1.trans e2
      obtain ⟨e3, hvoqOk, hvoqR⟩ := verify_one_query_obs
        (repBitList_mono e12 hibR) (repU64ListList_mono e12 hs1r)
        (repU64ListList_mono e12 hs2r) (repU64ListList_mono e12 hqr)
        (repU64ListList_mono e2 hrowPR) hqsR
        (repBucketList_mono e12 h7) (repHeightInfoList_mono e12 h8)
        (repExtList_mono e12 h9) (repRound_mono e12 h10) (repRound_mono e12 h11)
        (repRound_mono e12 h12) (repPrep_mono e12 h13) (repOptIdxList_mono e12 h14)
        (repU8List_mono e12 h15) hzeta hlb hgC (repExtList_mono e12 h16) hfe hpin hz0
        hAr1 hArLen (hqsLen.trans hSSLen) hg32 hgEq hdesc evoq
      have e13 := e12.trans e3
      obtain ⟨e4, hrecOk, hrecR⟩ := ih
        (repBitListList_mono e13 hirR) (repU64List3_mono e13 hs1rest)
        (repU64List3_mono e13 hs2rest) (repU64List3_mono e13 hqrest)
        (repU64List3_mono (e2.trans e3) hrestPR) (repRound_mono e3 hremR)
        (repBucketList_mono e13 h7) (repHeightInfoList_mono e13 h8)
        (repExtList_mono e13 h9) (repRound_mono e13 h10) (repRound_mono e13 h11)
        (repRound_mono e13 h12) (repPrep_mono e13 h13) (repOptIdxList_mono e13 h14)
        (repU8List_mono e13 h15) (repExtList_mono e13 h16)
        (hremLen.trans hSSLen) erec
      subst hr hh
      have if10 : ∀ {α : Type} (a b : α), (if (1 : Nat) == 0 then a else b) = b := fun _ _ => rfl
      have hqStep : queryLoop (.cons idxb irest) (.cons rS1 s1rest) (.cons rS2 s2rest)
          (.cons rQ qrest) prows stepSibs arities initBuckets heightInfos colWs stage1 stage2
          qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logBlowup 1 betas
          (.cons finalEval .nil) pinning z0 =
          let qOut := verifyOneQuery idxb rS1 rS2 rQ rowP (peelStepSibs stepSibs).qSibs arities
            initBuckets heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees
            zeta logBlowup logGmax logBlowup 1 betas (.cons finalEval .nil) pinning z0
          let tail := queryLoop irest s1rest s2rest qrest restP (peelStepSibs stepSibs).rem arities
            initBuckets heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees
            zeta logBlowup logGmax logBlowup 1 betas (.cons finalEval .nil) pinning z0
          { ok := tail.ok, allRows := .cons qOut.rows tail.allRows } := by
        rcases hpsCases with ⟨rfl, rfl, rfl⟩ | ⟨rd, rfl, rfl⟩
        · conv_lhs => unfold queryLoop
          dsimp only
          rw [if10, hpeelOk, if10, hvoqOk, if10]
        · conv_lhs => unfold queryLoop
          dsimp only
          rw [if10, hpeelOk, if10, hvoqOk, if10]
      rw [hqStep]
      exact ⟨ext, hrecOk, u64List3_store_cons (repU64ListList_mono e4 hvoqR) hrecR⟩

/-- **The query-loop leaf** (`QueryLoopLeaf'`), closing `PcsOpenLeaves`. -/
theorem queryLoop_leaf : QueryLoopLeaf' := by
  intro indices s1rows s2rows qrows prows stepSibs arities initBuckets heightInfos colWs
    stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax betas
    finalEval pinning z0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 r h h' cs
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hzeta hlb hgC h16 hfe hpin hz0
    hAr1 hArLen hSSLen hg32 hgEq hdesc ob _
  exact query_loop_obs indices h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    hzeta hlb hgC h16 hfe hpin hz0 hAr1 hArLen hSSLen hg32 hgEq hdesc ob

/-- info: 'Refine.Pcs.queryLoop_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms queryLoop_leaf

end Refine.Pcs
