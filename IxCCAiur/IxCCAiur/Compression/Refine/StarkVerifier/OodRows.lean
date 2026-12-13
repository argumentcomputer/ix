import IxCCAiur.Compression.Refine.StarkVerifier.OodArith

/-! # The quotient row (`Refine.StarkVerifier`)

`StarkVerifier::reconstruct_ext_row(raw)` reassembles the opened quotient row three base
coordinates at a time (`from_ext_basis`); it fails unless the row's length is a multiple of
three. The mirror `reconstructExtRowFuel fuel raw` does the same with a fuel; any fuel with
`|raw| ≤ 3 · fuel` gives the deployed result (`reconstruct_ext_row_refines`), whose length is a
third of the row's. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

theorem extsL_eq_cons {raw : ExtGlList} {a : ExtGl} {l : List ExtGl} (h : raw.toL = a :: l) :
    ∃ rest, raw = .cons a rest ∧ rest.toL = l := by
  cases raw with
  | nil => simp [ExtGlList.toL] at h
  | cons x rest =>
    simp only [ExtGlList.toL, List.cons.injEq] at h
    exact ⟨rest, by rw [h.1], h.2⟩

theorem extsL_eq_nil {raw : ExtGlList} (h : raw.toL = []) : raw = .nil := by
  cases raw with
  | nil => rfl
  | cons _ _ => simp [ExtGlList.toL] at h

theorem reconstruct_nil (fuel : Nat) : reconstructExtRowFuel fuel .nil = .nil := by
  cases fuel <;> rfl

theorem reconstruct_ext_row_obs : ∀ (fuel : Nat) (raw : ExtGlList) {vr r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    extGlListLen raw ≤ 3 * fuel → RepExtList h raw vr →
    ObsFn W "StarkVerifier::reconstruct_ext_row" [vr] h r h' cs →
    Heap.Extends h h' ∧ RepExtList h' (reconstructExtRowFuel fuel raw) r ∧
      3 * extGlListLen (reconstructExtRowFuel fuel raw) = extGlListLen raw
  | fuel, raw, vr, r, h, h', cs, hlen, hs, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::reconstruct_ext_row».obs ob with
      ⟨ld, rfl, rfl, -⟩ |
      ⟨x_c0, x_t1, x_c1, x_t2, x_c2, x_t3, v1, v2, m1, cs1, m2, cs2, ld1, ld2, ld3, rfl, rfl, e1,
        e2, -⟩
    · rcases repList_load_inv hs ld with ⟨hnil, -⟩ | ⟨_, _, _, _, _, he, _, _⟩
      · obtain rfl := extsL_eq_nil hnil
        rw [reconstruct_nil]
        refine ⟨Heap.Extends.snoc h _, ?_, rfl⟩
        show Aiur.Library.List.RepList extNodeEnum RepExt _ [] _
        rw [extNodeEnum_eq]
        exact repList_nil_snoc h
      · exact absurd he nil_ne_cons
    · rcases repList_load_inv hs ld1 with ⟨-, he⟩ | ⟨y0, ys0, hv0, tp0, hxs0, he0, hy0, hr0⟩
      · exact absurd he cons_ne_nil
      obtain ⟨rfl, rfl⟩ := cons_inj he0
      obtain ⟨r1, rfl, rfl⟩ := extsL_eq_cons hxs0
      rcases repList_load_inv hr0 ld2 with ⟨-, he⟩ | ⟨y1, ys1, hv1, tp1, hxs1, he1, hy1, hr1⟩
      · exact absurd he cons_ne_nil
      obtain ⟨rfl, rfl⟩ := cons_inj he1
      obtain ⟨r2, rfl, rfl⟩ := extsL_eq_cons hxs1
      rcases repList_load_inv hr1 ld3 with ⟨-, he⟩ | ⟨y2, ys2, hv2, tp2, hxs2, he2, hy2, hr2⟩
      · exact absurd he cons_ne_nil
      obtain ⟨rfl, rfl⟩ := cons_inj he2
      obtain ⟨rest, rfl, rfl⟩ := extsL_eq_cons hxs2
      simp only [extGlListLen] at hlen
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      obtain ⟨rfl, hb⟩ := from_ext_basis_refines hy0 hy1 hy2 e1.erase
      obtain ⟨ext2, hrest, hl⟩ := reconstruct_ext_row_obs f rest (by omega) hr2 e2
      refine ⟨ext2.trans (Heap.Extends.snoc _ _), ?_, ?_⟩
      · show Aiur.Library.List.RepList extNodeEnum RepExt _ (_ :: _) _
        have hrest' : Aiur.Library.List.RepList extNodeEnum RepExt m2
            (reconstructExtRowFuel f rest).toL v2 := hrest
        rw [extNodeEnum_eq] at hrest' ⊢
        exact repList_cons_snoc repExt_mono hb hrest'
      · simp only [reconstructExtRowFuel, extGlListLen]
        omega

/-- **`StarkVerifier::reconstruct_ext_row(raw)`** is `reconstructExtRowFuel fuel raw` for every
fuel with `|raw| ≤ 3 · fuel`, and the row has three times as many entries as the result. -/
theorem reconstruct_ext_row_refines {fuel : Nat} {raw : ExtGlList} {vr r : SourceValue F}
    {h h' : Heap F} (hlen : extGlListLen raw ≤ 3 * fuel) (hs : RepExtList h raw vr)
    (ev : EvalFn W "StarkVerifier::reconstruct_ext_row" [vr] h r h') :
    Heap.Extends h h' ∧ RepExtList h' (reconstructExtRowFuel fuel raw) r ∧
      3 * extGlListLen (reconstructExtRowFuel fuel raw) = extGlListLen raw :=
  let ⟨_, ob⟩ := ev.observe
  reconstruct_ext_row_obs fuel raw hlen hs ob

/-! ## The fixed rows of a circuit -/

theorem extssL_eq_cons {m : ExtGlListList} {a : ExtGlList} {l : List ExtGlList}
    (h : m.toL = a :: l) :
    ∃ rest, m = .cons a rest ∧ rest.toL = l := by
  cases m with
  | nil => simp [ExtGlListList.toL] at h
  | cons x rest =>
    simp only [ExtGlListList.toL, List.cons.injEq] at h
    exact ⟨rest, by rw [h.1], h.2⟩

theorem extssL_eq_nil {m : ExtGlListList} (h : m.toL = []) : m = .nil := by
  cases m with
  | nil => rfl
  | cons _ _ => simp [ExtGlListList.toL] at h

theorem roundL_eq_cons {r : OpenedRound} {a : ExtGlListList} {l : List ExtGlListList}
    (h : r.toL = a :: l) :
    ∃ rest, r = .cons a rest ∧ rest.toL = l := by
  cases r with
  | nil => simp [OpenedRound.toL] at h
  | cons x rest =>
    simp only [OpenedRound.toL, List.cons.injEq] at h
    exact ⟨rest, by rw [h.1], h.2⟩

theorem roundL_eq_nil {r : OpenedRound} (h : r.toL = []) : r = .nil := by
  cases r with
  | nil => rfl
  | cons _ _ => simp [OpenedRound.toL] at h

/-- The deployed `(prep, prep_next, prep_opt)` of `ood_prep_rows`. -/
def RepPrepRows (h : Heap F) (pr : PrepRowsOut) (v : SourceValue F) : Prop :=
  ∃ vp vpn vo, v = .tuple [vp, vpn, vo] ∧ RepExtList h pr.prep vp ∧
    RepExtList h pr.prepNext vpn ∧ RepPrepOpt h pr.nextOpt vo

/-- **`StarkVerifier::ood_prep_rows(prep_opt, oi)`** is `oodPrepRows`, except that the deployed
function hands a circuit with a fixed-trace index empty fixed rows when the proof has no fixed
round, where the mirror rejects; the caller's width check rules that case out. -/
theorem ood_prep_rows_refines {po : PreprocessedOpt} {oi : OptIdx} {vpo voi r : SourceValue F}
    {h h' : Heap F} (hpo : RepPrepOpt h po vpo) (hoi : RepOptIdx h oi voi)
    (ev : EvalFn W "StarkVerifier::ood_prep_rows" [vpo, voi] h r h') :
    Heap.Extends h h' ∧
      (((oodPrepRows po oi).ok = 1 ∧ RepPrepRows h' (oodPrepRows po oi) r) ∨
        ((∃ j, oi = .someIdx j) ∧ po = .noPreprocessed ∧
          RepPrepRows h' ⟨0, .nil, .nil, .noPreprocessed⟩ r)) := by
  obtain ⟨_, ob⟩ := ev.observe
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::ood_prep_rows».obs ob with
    ⟨m1, m2, hoi', rfl, rfl, rfl, rfl, -⟩ |
    ⟨x_j, m1, m2, -, hoi', hpo', rfl, rfl, rfl, rfl, -⟩ |
    ⟨x_j, x_round, x_pr, x_rr, x_p0, x_pr1, x_p1, x_pr2, -, hoi', -, hpo', ld1, ld2, ld3, ld4, rfl,
      rfl, -⟩
  · -- no index: empty rows, the fixed round unchanged
    have hoi0 : oi = .noIdx := by
      cases oi with
      | noIdx => rfl
      | someIdx j => simp [RepOptIdx, optIdxV, hoi'] at hoi
    subst hoi0
    have e1 := Heap.Extends.snoc h
      (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 3]>» "Nil" [])
    refine ⟨e1.trans (Heap.Extends.snoc _ _), .inl ⟨rfl, _, _, _, rfl, ?_, ?_, ?_⟩⟩
    · show Aiur.Library.List.RepList extNodeEnum RepExt _ [] _
      rw [extNodeEnum_eq]
      exact (repList_nil_snoc h).mono repExt_mono (Heap.Extends.snoc _ _)
    · show Aiur.Library.List.RepList extNodeEnum RepExt _ [] _
      rw [extNodeEnum_eq]
      exact repList_nil_snoc _
    · exact repPrepOpt_mono (e1.trans (Heap.Extends.snoc _ _)) hpo
  · -- an index, no fixed round
    have hpo0 : po = .noPreprocessed := by
      cases po with
      | noPreprocessed => rfl
      | somePreprocessed rd =>
        obtain ⟨rv, hv, -⟩ := hpo
        rw [hpo'] at hv
        simp at hv
    subst hpo0
    have hj : ∃ j, oi = .someIdx j := by
      cases oi with
      | noIdx => simp [RepOptIdx, optIdxV, hoi'] at hoi
      | someIdx j => exact ⟨j, rfl⟩
    have e1 := Heap.Extends.snoc h
      (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 3]>» "Nil" [])
    refine ⟨e1.trans (Heap.Extends.snoc _ _), .inr ⟨hj, rfl, _, _, _, rfl, ?_, ?_, hpo'⟩⟩
    · show Aiur.Library.List.RepList extNodeEnum RepExt _ [] _
      rw [extNodeEnum_eq]
      exact (repList_nil_snoc h).mono repExt_mono (Heap.Extends.snoc _ _)
    · show Aiur.Library.List.RepList extNodeEnum RepExt _ [] _
      rw [extNodeEnum_eq]
      exact repList_nil_snoc _
  · -- an index and a fixed round: its first matrix's two rows
    obtain ⟨j, rfl⟩ : ∃ j, oi = .someIdx j := by
      cases oi with
      | noIdx => simp [RepOptIdx, optIdxV, hoi'] at hoi
      | someIdx j => exact ⟨j, rfl⟩
    cases po with
    | noPreprocessed => simp [RepPrepOpt, hpo'] at hpo
    | somePreprocessed rd =>
      obtain ⟨rv, hv, hrd⟩ := hpo
      rw [hpo'] at hv
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
      subst hv
      rcases repList_load_inv hrd ld1 with ⟨-, he⟩ | ⟨m, ms, vm, tp, hxs, he, hm, hr⟩
      · exact absurd he cons_ne_nil
      obtain ⟨rfl, rfl⟩ := cons_inj he
      obtain ⟨rest, rfl, rfl⟩ := roundL_eq_cons hxs
      rcases repList_load_inv hm ld2 with ⟨-, he⟩ | ⟨r0, rs0, v0, tp0, hxs0, he0, hr0, hrs0⟩
      · exact absurd he cons_ne_nil
      obtain ⟨rfl, rfl⟩ := cons_inj he0
      obtain ⟨m1, rfl, rfl⟩ := extssL_eq_cons hxs0
      rcases repList_load_inv hrs0 ld3 with ⟨-, he⟩ | ⟨r1, rs1, v1, tp1, hxs1, he1, hr1, hrs1⟩
      · exact absurd he cons_ne_nil
      obtain ⟨rfl, rfl⟩ := cons_inj he1
      obtain ⟨m2, rfl, rfl⟩ := extssL_eq_cons hxs1
      rcases repList_load_inv hrs1 ld4 with ⟨hnil, -⟩ | ⟨_, _, _, _, _, he, _, _⟩
      · obtain rfl := extssL_eq_nil hnil
        exact ⟨Heap.Extends.refl _, .inl ⟨rfl, _, _, _, rfl, hr0, hr1, _, rfl, hr⟩⟩
      · exact absurd he nil_ne_cons

/-- With fuel for every chunk of three, `reconstructExtRowFuel` does not depend on the fuel. -/
theorem reconstruct_fuel_eq : ∀ (f g : Nat) (raw : ExtGlList), extGlListLen raw ≤ 3 * f →
    extGlListLen raw ≤ 3 * g → reconstructExtRowFuel f raw = reconstructExtRowFuel g raw
  | 0, g, raw, hf, _ => by
    cases raw with
    | nil => rw [reconstruct_nil, reconstruct_nil]
    | cons _ _ => simp [extGlListLen] at hf
  | f + 1, 0, raw, _, hg => by
    cases raw with
    | nil => rw [reconstruct_nil, reconstruct_nil]
    | cons _ _ => simp [extGlListLen] at hg
  | f + 1, g + 1, raw, hf, hg => by
    match raw with
    | .nil => rfl
    | .cons _ .nil => rfl
    | .cons _ (.cons _ .nil) => rfl
    | .cons a (.cons b (.cons c rest)) =>
      simp only [extGlListLen] at hf hg
      simp only [reconstructExtRowFuel]
      rw [reconstruct_fuel_eq f g rest (by omega) (by omega)]

/-! ## The public values -/

theorem canon_zero : Canon 0 := by unfold Canon p; decide

theorem extOfBase_ok {c : Nat} (hc : Canon c) : ExtOk (extOfBase c) :=
  ⟨hc, canon_zero, canon_zero⟩

/-- **`StarkVerifier::build_publics(lch, fch, acc, acc')`** is `buildPublics`: the twelve base
coordinates of the four challenges and sums, each as an extension element. -/
theorem build_publics_refines {lch fch accp naccp : ExtGl} {vl vf va vn r : SourceValue F}
    {h h' : Heap F} (hl : RepExt h lch vl) (hf : RepExt h fch vf) (ha : RepExt h accp va)
    (hn : RepExt h naccp vn)
    (ev : EvalFn W "StarkVerifier::build_publics" [vl, vf, va, vn] h r h') :
    Heap.Extends h h' ∧ RepExtList h' (buildPublics lch fch accp naccp) r := by
  have ext := ev.heap_extends
  obtain ⟨rfl, l0, l1, l2⟩ := hl
  obtain ⟨rfl, f0, f1, f2⟩ := hf
  obtain ⟨rfl, a0, a1, a2⟩ := ha
  obtain ⟨rfl, n0, n1, n2⟩ := hn
  obtain ⟨_, ob⟩ := ev.observe
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::build_publics».obs ob
  ext_walk
  subst_vars
  refine ⟨ext, ?_⟩
  show Aiur.Library.List.RepList extNodeEnum RepExt _ (buildPublics lch fch accp naccp).toL _
  rw [extNodeEnum_eq]
  simp only [buildPublics, ExtGlList.toL]
  repeat
    first
    | exact repList_nil_snoc _
    | refine repList_cons_snoc repExt_mono ⟨by simp [extV, extOfBase], extOfBase_ok (by assumption)⟩ ?_

end Refine.StarkVerifier
