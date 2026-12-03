import IxCCAiur.Compression.Refine.Pcs.OpenHeights
import IxCCAiur.Compression.Refine.Pcs.VerifyLeaves

/-! # Opened rounds of the PCS opening (`Refine.Pcs.OpenRound`)

* `append_pin_rows`: under stage-1 pinning, each matrix opened at `ζ` and `ζ·g` gets its claimed
  values at `z₀` as a third row (`appendPinRows`, which accepts).
* `points_onto`, `round_onto`, `prep_onto`: the opened values onto a byte stream, in order
  (`pointsOnto`, `roundOnto`, `prepOnto`), from `ext_row_onto` (`ExtRowOntoLeaf`).
* `round_max_width`: the widest first row of the round's matrices (`roundMaxWidth`), every
  width below `2^32` (`max2`'s comparison). -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

/-! ## `append_pin_rows` -/

set_option maxRecDepth 20000 in
theorem append_pin_rows_obs :
    ∀ (round : OpenedRound) {pins : ExtGlListList} {vr vp r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
    RepRound h round vr → RepExtListList h pins vp →
    ObsFn W "Pcs::append_pin_rows" [vr, vp] h r h' cs →
    Heap.Extends h h' ∧ (appendPinRows round pins).ok = 1 ∧
      RepRound h' (appendPinRows round pins).round r
  | round, pins, vr, vp, r, h, h', cs, hr, hp, ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::append_pin_rows».obs ev with
      ⟨ld, lp, rfl, rfl, -⟩ |
      ⟨mat, rest, pin, prest, r0, mat1, r1, mat2, v, m1, m2, m3, m4, m5, cs1, ld, lp, lm, lm1, lm2,
        rfl, rfl, rfl, rfl, rfl, rfl, evr, -⟩
    · rcases round_inv hr ld with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      · rcases extListList_inv hp lp with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
        · exact ⟨ext, by simp [appendPinRows], by simpa [appendPinRows] using hr⟩
        · simp at he
      · simp at he
    · rcases round_inv hr ld with ⟨-, he⟩ | ⟨m, ms, w, q, rfl, he, hm, hms⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv hp lp with ⟨-, he⟩ | ⟨pn, pns, wp, qp, rfl, he, hpn, hpns⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv hm lm with ⟨-, he⟩ | ⟨e0, es0, w0, q0, rfl, he, he0, hes0⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv hes0 lm1 with ⟨-, he⟩ | ⟨e1, es1, w1, q1, rfl, he, he1, hes1⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv hes1 lm2 with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      swap
      · simp at he
      -- the new matrix `[r0, r1, pin]`, stored before the recursive call
      have hnil := extListList_store_nil h
      have hc2 := extListList_store_cons (repExtList_mono (Heap.Extends.snoc _ _) hpn) hnil
      have hc1 := extListList_store_cons
        (repExtList_mono ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)) he1) hc2
      have hc0 := extListList_store_cons
        (repExtList_mono (((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)).trans
          (Heap.Extends.snoc _ _)) he0) hc1
      obtain ⟨ext1, hok, hrec⟩ :=
        append_pin_rows_obs ms (repRound_mono ⟨_, by simp; rfl⟩ hms) (repExtListList_mono ⟨_, by simp; rfl⟩ hpns) evr
      refine ⟨ext, ?_, ?_⟩
      · simp [appendPinRows, hok]
      · simp only [appendPinRows]
        exact round_store_cons (repExtListList_mono ext1 hc0) hrec

/-! ## The opened values onto the transcript -/

theorem points_onto_obs (L : ExtRowOntoLeaf) :
    ∀ (pts : ExtGlListList) {tail : ByteList} {vp vt r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
    RepExtListList h pts vp → RepBytes h tail vt →
    ObsFn W "Pcs::points_onto" [vp, vt] h r h' cs → FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ RepBytes h' (pointsOnto pts tail) r
  | pts, tail, vp, vt, r, h, h', cs, hp, ht, ev, hb => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::points_onto».obs ev with
      ⟨ld, rfl, rfl, -⟩ | ⟨row, rest, cs1, v, m, cs2, ld, evr, eve, rfl⟩
    · rcases extListList_inv hp ld with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      · exact ⟨ext, by simpa [pointsOnto] using ht⟩
      · simp at he
    · rcases extListList_inv hp ld with ⟨-, he⟩ | ⟨e, es, w, q, rfl, he, he', hes⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      have hb1 : FieldArgsBounded cs2 callBound :=
        hb.mono (fun c hc => by simp [hc])
      have hb2 : FieldArgsBounded cs1 callBound :=
        hb.mono (fun c hc => by simp [hc])
      obtain ⟨ext1, hrec⟩ := points_onto_obs L es hes ht evr hb1
      obtain ⟨-, hrow⟩ := L (repExtList_mono ext1 he') hrec eve hb2
      exact ⟨ext, by simpa [pointsOnto] using hrow⟩

theorem round_onto_obs (L : ExtRowOntoLeaf) :
    ∀ (round : OpenedRound) {tail : ByteList} {vr vt r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
    RepRound h round vr → RepBytes h tail vt →
    ObsFn W "Pcs::round_onto" [vr, vt] h r h' cs → FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ RepBytes h' (roundOnto round tail) r
  | round, tail, vr, vt, r, h, h', cs, hr, ht, ev, hb => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::round_onto».obs ev with
      ⟨ld, rfl, rfl, -⟩ | ⟨mat, rest, cs1, v, m, cs2, ld, evr, evp, rfl⟩
    · rcases round_inv hr ld with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      · exact ⟨ext, by simpa [roundOnto] using ht⟩
      · simp at he
    · rcases round_inv hr ld with ⟨-, he⟩ | ⟨e, es, w, q, rfl, he, he', hes⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      have hb1 : FieldArgsBounded cs2 callBound :=
        hb.mono (fun c hc => by simp [hc])
      have hb2 : FieldArgsBounded cs1 callBound :=
        hb.mono (fun c hc => by simp [hc])
      obtain ⟨ext1, hrec⟩ := round_onto_obs L es hes ht evr hb1
      obtain ⟨-, hpts⟩ := points_onto_obs L e (repExtListList_mono ext1 he') hrec evp hb2
      exact ⟨ext, by simpa [roundOnto] using hpts⟩

theorem roundOnto_leaf (L : ExtRowOntoLeaf) : RoundOntoLeaf :=
  fun hr ht ev hb => round_onto_obs L _ hr ht ev hb

theorem prepOnto_leaf (L : ExtRowOntoLeaf) : PrepOntoLeaf := by
  intro po tail vp vt r h h' cs hp ht ev hb
  rcases MultiStarkSource.Aggregate.Obs.«Pcs::prep_onto».obs ev with
    ⟨hv, rfl, rfl, -⟩ | ⟨rd, cs1, hne, hv, evr, rfl⟩
  · cases po with
    | noPreprocessed => exact ⟨Heap.Extends.refl _, by simpa [prepOnto] using ht⟩
    | somePreprocessed rr =>
      obtain ⟨q, hq, -⟩ := hp
      rw [hq] at hv
      simp at hv
  · cases po with
    | noPreprocessed => exact absurd hp (hne [] rfl)
    | somePreprocessed rr =>
      obtain ⟨q, hq, hrr⟩ := hp
      rw [hq] at hv
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
      subst hv
      have hb1 : FieldArgsBounded cs1 callBound := hb.mono (fun c hc => by simp [hc])
      obtain ⟨ext, hres⟩ := round_onto_obs L rr hrr ht evr hb1
      exact ⟨ext, by simpa [prepOnto] using hres⟩

/-! ## `round_max_width` -/

theorem extGlListLen_eq : ∀ xs : ExtGlList, extGlListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ xs => by
    simp only [extGlListLen, ExtGlList.toL, List.length_cons, extGlListLen_eq xs]
    omega

/-- `Lists::length` of a list of extension elements. -/
theorem length_ext {xs : ExtGlList} {l r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 3]>» [l] h r h' cs) (hl : RepExtList h xs l) :
    r = natV (extGlListLen xs) ∧ h' = h := by
  have e1 : MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 3]>» =
      (Instance.mk "Lists::length" [.array .field 3]).symbol := by decide +kernel
  have e2 : MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 3]>» =
      (Instance.mk "Lists::Node" [.array .field 3]).symbol := by decide +kernel
  rw [e1] at ev
  rw [repExtList_iff, e2] at hl
  obtain ⟨rfl, rfl⟩ := length_spec ev hl
  exact ⟨by rw [extGlListLen_eq], rfl⟩

theorem round_max_width_obs :
    ∀ (round : OpenedRound) {acc : Nat} {vr r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
    RepRound h round vr → acc < 2 ^ 32 →
    (∀ mat ∈ round.toL, ∀ row ∈ mat.toL, extGlListLen row < p) →
    ObsFn W "Pcs::round_max_width" [vr, natV acc] h r h' cs →
    h' = h ∧ r = natV (roundMaxWidth round acc) ∧ roundMaxWidth round acc < 2 ^ 32
  | round, acc, vr, r, h, h', cs, hr, hacc, hw, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::round_max_width».obs ev with
      ⟨ld, rfl, rfl, -⟩ |
      ⟨mat, rest, row0, mrest, cs1, v, m1, cs2, v2, m2, cs3, ld, lm, evl, evm, evr, -⟩
    · rcases round_inv hr ld with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      · exact ⟨rfl, by simp [roundMaxWidth], by simpa [roundMaxWidth] using hacc⟩
      · simp at he
    · rcases round_inv hr ld with ⟨-, he⟩ | ⟨e, es, w, q, rfl, he, he', hes⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases extListList_inv he' lm with ⟨-, he⟩ | ⟨x0, xs0, w0, q0, rfl, he, hx0, -⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, rfl⟩ := length_ext evl hx0
      have hlen : extGlListLen x0 < p :=
        hw (.cons x0 xs0) (by simp [OpenedRound.toL]) x0 (by simp [ExtGlListList.toL])
      obtain ⟨h1, h2, rfl, rfl⟩ := max2_refines (canon_of_lt32 hacc) hlen evm
      have hmax : max2Nat acc (extGlListLen x0) < 2 ^ 32 := by
        unfold max2Nat
        split <;> omega
      obtain ⟨rfl, hres, hlt⟩ := round_max_width_obs es hes hmax
        (fun mat hm row hrow => hw mat (by simp [OpenedRound.toL, hm]) row hrow) evr
      exact ⟨rfl, by simpa [roundMaxWidth] using hres, by simpa [roundMaxWidth] using hlt⟩

theorem roundMaxWidth_leaf : RoundMaxWidthLeaf :=
  fun hr hacc hw ev _ => round_max_width_obs _ hr hacc hw ev

theorem appendPinRows_leaf : AppendPinRowsLeaf :=
  fun hr hp ev _ => append_pin_rows_obs _ hr hp ev

end Refine.Pcs
