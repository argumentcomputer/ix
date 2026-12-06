import IxCCAiur.Compression.Refine.Pcs.OpenFold

/-! # Adding one matrix's reduced openings to its height's bucket (`Refine.Pcs.OpenBucket`)

`Pcs::bucket_update_1pt(buckets, lh, p_x, pz0, col_ws)` and
`Pcs::bucket_update_2pt(buckets, lh, p_x, pz0, pz1, col_ws)` find the first bucket of height
`lh`, fold the matrix's columns (`ro_fold_1pt`/`ro_fold_2pt`), add the folds weighted by the
bucket's next opening weights to its reduced openings, and drop those weights: the mirror's
`bucketUpdate1pt` and `bucketUpdate2pt`. Heights are compared in the field (`is_zero(h - lh)`),
which agrees with the mirror's comparison of naturals when both are canonical. A derivation
always finds the bucket and enough weights, and its folds see opened values as long as the base
row, so the mirror accepts. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

/-- A bucket with its fields replaced, as the deployed code rebuilds it. -/
theorem repBucket_mk {h : Heap F} {b : Bucket} {ow : SourceValue F} (hh : Canon b.height)
    (how : RepExtList h b.openWs ow) (h0 : ExtOk b.ro0) (h1 : ExtOk b.ro1) (h2 : ExtOk b.ro2) :
    RepBucket h b
      (.construct "Pcs::Bucket" "Mk" [natV b.height, ow, extV b.ro0, extV b.ro1, extV b.ro2]) :=
  ⟨ow, rfl, hh, how, h0, h1, h2⟩

theorem bucket_update_1pt_obs : ∀ (bs : BucketList) {lh : Nat} {px : U64List}
    {pz ws : ExtGlList} {vb vx vz vw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepBucketList h bs vb → Canon lh → RepU64List h px vx → RepExtList h pz vz →
    RepExtList h ws vw →
    ObsFn W "Pcs::bucket_update_1pt" [vb, natV lh, vx, vz, vw] h r h' cs →
    Heap.Extends h h' ∧ (bucketUpdate1pt bs lh px pz ws).ok = 1 ∧
      RepBucketList h' (bucketUpdate1pt bs lh px pz ws).buckets r
  | bs, lh, px, pz, ws, vb, vx, vz, vw, r, h, h', cs, hb, hlh, hx, hz, hw, ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::bucket_update_1pt».obs ev with
      ⟨xrest, xh, xow, xro0, xro1, xro2, m1, cs1, vsub, xw0, xow1, vfold, m2, cs2, va0, m3, cs3,
        vm0, m4, cs4, ldb, opsub, ez, ldw0, efold, emul0, eadd0, hr, hh, -⟩ |
      ⟨xrest, xh, xow, xro0, xro1, xro2, vz', m1, cs1, vsub, vrec, m2, cs2, ldb, opsub, ez, hne,
        hr, hh, erec, -⟩
    all_goals
      rcases bucketList_inv hb ldb with ⟨-, he⟩ | ⟨b, bs', w, q, rfl, he, hbw, hbs'⟩
      · simp at he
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
      obtain ⟨rfl, hl0, -, rfl, hsok⟩ := ro_fold_1pt_obs px hx hz hw efold
      obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines emul0.erase
      obtain ⟨rfl, rfl, -⟩ := eg3_add_refines eadd0.erase
      subst hr hh
      have hbeq : (b.height == lh) = true := by simp [hbl]
      refine ⟨ext, ?_, ?_⟩
      · simp [bucketUpdate1pt, hbeq, how0, hl0]
      · simp only [bucketUpdate1pt, hbeq, how0, hl0, ↓reduceIte, bne_self_eq_false,
          Bool.false_eq_true]
        exact bucketList_store_cons
          (repBucket_mk
            (b := { height := b.height, openWs := ow1,
                    ro0 := extAdd b.ro0 (extMul w0 (roFold1pt px pz ws)),
                    ro1 := b.ro1, ro2 := b.ro2 })
            hbh how1 (extAdd_ok _ _) hr1 hr2) hbs'
    · obtain ⟨hbl, rfl⟩ := isZero_sub_ne hbh hlh ez hne
      obtain ⟨ext1, hok, hrec⟩ := bucket_update_1pt_obs bs' hbs' hlh hx hz hw erec
      subst hr hh
      have hbeq : (b.height == lh) = false := by simp [hbl]
      refine ⟨ext, by simpa [bucketUpdate1pt, hbeq] using hok, ?_⟩
      simp only [bucketUpdate1pt, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact bucketList_store_cons
        (repBucket_mono ext1 (repBucket_mk hbh how hr0 hr1 hr2)) hrec

theorem bucket_update_2pt_obs : ∀ (bs : BucketList) {lh : Nat} {px : U64List}
    {pz0 pz1 ws : ExtGlList} {vb vx vz0 vz1 vw r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepBucketList h bs vb → Canon lh → RepU64List h px vx → RepExtList h pz0 vz0 →
    RepExtList h pz1 vz1 → RepExtList h ws vw →
    ObsFn W "Pcs::bucket_update_2pt" [vb, natV lh, vx, vz0, vz1, vw] h r h' cs →
    Heap.Extends h h' ∧ (bucketUpdate2pt bs lh px pz0 pz1 ws).ok = 1 ∧
      RepBucketList h' (bucketUpdate2pt bs lh px pz0 pz1 ws).buckets r
  | bs, lh, px, pz0, pz1, ws, vb, vx, vz0, vz1, vw, r, h, h', cs, hb, hlh, hx, hz0, hz1, hw,
      ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::bucket_update_2pt».obs ev with
      ⟨xrest, xh, xow, xro0, xro1, xro2, m1, cs1, vsub, xw0, xow1, xw1, xow2, m2, cs2, xs0, xs1,
        va0, m3, cs3, vm0, m4, cs4, va1, m5, cs5, vm1, m6, cs6, ldb, opsub, ez, ldw0, ldw1, efold,
        emul0, eadd0, emul1, eadd1, hr, hh, -⟩ |
      ⟨xrest, xh, xow, xro0, xro1, xro2, vz', m1, cs1, vsub, vrec, m2, cs2, ldb, opsub, ez, hne,
        hr, hh, erec, -⟩
    all_goals
      rcases bucketList_inv hb ldb with ⟨-, he⟩ | ⟨b, bs', w, q, rfl, he, hbw, hbs'⟩
      · simp at he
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
      obtain ⟨rfl, hl0, hl1, -, a, c, hac, ⟨rfl, -⟩, ⟨rfl, -⟩⟩ :=
        ro_fold_2pt_obs px hx hz0 hz1 hw efold
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hac
      obtain ⟨rfl, rfl⟩ := hac
      obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines emul0.erase
      obtain ⟨rfl, rfl, -⟩ := eg3_add_refines eadd0.erase
      obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines emul1.erase
      obtain ⟨rfl, rfl, -⟩ := eg3_add_refines eadd1.erase
      subst hr hh
      have hbeq : (b.height == lh) = true := by simp [hbl]
      have hl01 : extGlListLen pz0 = extGlListLen pz1 := hl0.symm.trans hl1
      rw [how1'] at how0
      refine ⟨ext, ?_, ?_⟩
      · simp [bucketUpdate2pt, hbeq, how0, hl0, hl01]
      · simp only [bucketUpdate2pt, hbeq, how0, hl0, hl01, ↓reduceIte, bne_self_eq_false,
          Bool.false_eq_true, Bool.or_self]
        exact bucketList_store_cons
          (repBucket_mk
            (b := { height := b.height, openWs := ow2,
                    ro0 := extAdd b.ro0 (extMul w0 (roFold2pt px pz0 pz1 ws).e0),
                    ro1 := extAdd b.ro1 (extMul w1 (roFold2pt px pz0 pz1 ws).e1),
                    ro2 := b.ro2 })
            hbh how2 (extAdd_ok _ _) (extAdd_ok _ _) hr2) hbs'
    · obtain ⟨hbl, rfl⟩ := isZero_sub_ne hbh hlh ez hne
      obtain ⟨ext1, hok, hrec⟩ := bucket_update_2pt_obs bs' hbs' hlh hx hz0 hz1 hw erec
      subst hr hh
      have hbeq : (b.height == lh) = false := by simp [hbl]
      refine ⟨ext, by simpa [bucketUpdate2pt, hbeq] using hok, ?_⟩
      simp only [bucketUpdate2pt, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact bucketList_store_cons
        (repBucket_mono ext1 (repBucket_mk hbh how hr0 hr1 hr2)) hrec

end Refine.Pcs
