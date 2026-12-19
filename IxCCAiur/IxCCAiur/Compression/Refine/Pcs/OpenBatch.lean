import IxCCAiur.Compression.Refine.Pcs.OpenBucket

/-! # Opening a round of matrices at two points (`Refine.Pcs.OpenBatch`)

`Pcs::open_batch_2pt(buckets, log_blowup, log_degrees, base_rows, opened, col_ws)` walks the
circuits' log degrees, base rows and opened matrices together; each matrix holds its values at
`ζ` and `ζ·g`, and is added to the bucket of height `log_degree + log_blowup`
(`bucket_update_2pt`): the mirror's `openBatch2pt`. The height is a byte plus a word, so it is
canonical. -/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

theorem openBatch2pt_cons (bs : BucketList) (lb n : Nat) (ns : NatList) (px : U64List)
    (rows : U64ListList) (pz0 pz1 : ExtGlList) (ops : OpenedRound) (ws : ExtGlList)
    (hok : (bucketUpdate2pt bs (n + lb) px pz0 pz1 ws).ok = 1) :
    openBatch2pt bs lb (.cons n ns) (.cons px rows) (.cons (.cons pz0 (.cons pz1 .nil)) ops) ws =
      openBatch2pt (bucketUpdate2pt bs (n + lb) px pz0 pz1 ws).buckets lb ns rows ops ws := by
  simp [openBatch2pt, hok]

theorem open_batch_2pt_obs : ∀ (lds : NatList) {bs : BucketList} {lb : Nat}
    {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList}
    {vb vld vr vo vw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepBucketList h bs vb → lb < 2 ^ 32 → RepU8List h lds vld → RepU64ListList h rows vr →
    RepRound h opened vo → RepExtList h ws vw →
    ObsFn W "Pcs::open_batch_2pt" [vb, natV lb, vld, vr, vo, vw] h r h' cs →
    Heap.Extends h h' ∧ (openBatch2pt bs lb lds rows opened ws).ok = 1 ∧
      RepBucketList h' (openBatch2pt bs lb lds rows opened ws).buckets r
  | lds, bs, lb, rows, opened, ws, vb, vld, vr, vo, vw, r, h, h', cs, hb, hlb, hld, hr, ho, hw,
      ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::open_batch_2pt».obs ev with
      ⟨ldl, ldr, ldo, rfl, rfl, -⟩ |
      ⟨xld, xldr, xpx, xbrr, xmat, xopr, xpz0, xmat1, xpz1, xmat2, vbu, m1, cs1, vlh, vtf, m0,
        cs0, cs2, ldl, ldr, ldo, ldm, ldm1, ldm2, etf, opadd, ebu, erec, -⟩
    · rcases u8List_inv hld ldl with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · rcases u64ListList_inv hr ldr with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
        · rcases round_inv ho ldo with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
          · exact ⟨ext, by simp [openBatch2pt], by simpa [openBatch2pt] using hb⟩
          · simp at he
        · simp at he
      · simp at he
    · rcases u8List_inv hld ldl with ⟨-, he⟩ | ⟨n, ns, q, rfl, he, hn, hns⟩
      · simp at he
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
      rcases extListList_inv hmat2 ldm2 with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      swap
      · simp at he
      obtain ⟨rfl, rfl⟩ := u8_to_field etf.erase
      obtain rfl := add_eval opadd
      rw [natV_add'] at ebu
      obtain ⟨ext1, hok, hbu⟩ :=
        bucket_update_2pt_obs bs hb (canon_add_small hn hlb) hpx hpz0 hpz1 hw ebu
      obtain ⟨ext2, hok2, hrec⟩ := open_batch_2pt_obs ns hbu hlb (repU8List_mono ext1 hns)
        (repU64ListList_mono ext1 hrows') (repRound_mono ext1 hops) (repExtList_mono ext1 hw) erec
      rw [openBatch2pt_cons _ _ _ _ _ _ _ _ _ _ hok]
      exact ⟨ext, hok2, hrec⟩

end Refine.Pcs
