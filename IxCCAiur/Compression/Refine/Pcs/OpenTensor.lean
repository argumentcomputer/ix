import IxCCAiur.Compression.Refine.Pcs.OpenRound
import IxCCAiur.Compression.Refine.Pcs.FriExt

/-! # Multilinear tensor weights (`Refine.Pcs.OpenTensor`)

`FriBatching::Tensor` weighs the columns and the openings of a height by the tensor products of
sampled challenges: starting from `[1]`, each challenge `r` appends the list scaled by `r`, until
the target length, the last step truncated. The deployed `scale_ext_list`, `take_ext_list`,
`tensor_weights_loop` and `tensor_weights` compute the mirror's `scaleExtList`, `takeExtList`,
`tensorWeightsLoop` and `tensorWeights`. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

theorem extOne_ok : ExtOk extOne := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [extOne] <;> unfold Canon p <;>
    show _ < 18446744069414584321 <;> omega

theorem extGlListAppend_toL : ∀ xs ys : ExtGlList,
    (extGlListAppend xs ys).toL = xs.toL ++ ys.toL
  | .nil, _ => rfl
  | .cons x xs, ys => by
    simp only [extGlListAppend, ExtGlList.toL, List.cons_append, extGlListAppend_toL xs ys]

/-- `Lists::concat` of two lists of extension elements. -/
theorem concat_ext {xs ys : ExtGlList} {a b r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W MultiStarkSource.Aggregate.Obs.Names.«Lists::concat<[Field; 3]>» [a, b] h r h' cs) (ha : RepExtList h xs a)
    (hb : RepExtList h ys b) : RepExtList h' (extGlListAppend xs ys) r := by
  have e1 : MultiStarkSource.Aggregate.Obs.Names.«Lists::concat<[Field; 3]>» =
      (Instance.mk "Lists::concat" [.array .field 3]).symbol := by decide +kernel
  have e2 : MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 3]>» =
      (Instance.mk "Lists::Node" [.array .field 3]).symbol := by decide +kernel
  rw [e1] at ev
  rw [repExtList_iff, e2] at ha hb
  rw [repExtList_iff, extGlListAppend_toL, e2]
  exact concat_spec repExt_mono ev ha hb

theorem scale_ext_list_obs {s : ExtGl} (hs : ExtOk s) :
    ∀ (ws : ExtGlList) {vw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepExtList h ws vw → ObsFn W "Pcs::scale_ext_list" [vw, extV s] h r h' cs →
    Heap.Extends h h' ∧ RepExtList h' (scaleExtList ws s) r
  | ws, vw, r, h, h', cs, hw, ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::scale_ext_list».obs ev with
      ⟨ld, rfl, rfl, -⟩ | ⟨x, rest, v1, v2, m1, cs1, m2, cs2, ld, rfl, rfl, evm, evr, -⟩
    · rcases extList_inv hw ld with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · exact ⟨ext, extList_store_nil h⟩
      · simp at he
    · rcases extList_inv hw ld with ⟨-, he⟩ | ⟨e, es, q, rfl, he, he', hes⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, rfl, hok⟩ := eg3_mul_refines evm.erase
      obtain ⟨-, hrec⟩ := scale_ext_list_obs hs es hes evr
      exact ⟨ext, extList_store_cons hok hrec⟩

theorem take_ext_list_obs :
    ∀ (n : Nat) {ws : ExtGlList} {vw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon n → RepExtList h ws vw → ObsFn W "Pcs::take_ext_list" [vw, natV n] h r h' cs →
    Heap.Extends h h' ∧ RepExtList h' (takeExtList ws n) r
  | n, ws, vw, r, h, h', cs, hn, hw, ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::take_ext_list».obs ev with
      ⟨hz, rfl, rfl, -⟩ | ⟨x, rest, v, m, cs1, v1, hz, ld, rfl, rfl, op, evr, -⟩
    · have : n = 0 := natCast_inj hn (by simp [Canon, p]) (by simpa using Value.field.inj hz)
      subst this
      exact ⟨ext, by simpa [takeExtList] using extList_store_nil h⟩
    · rcases extList_inv hw ld with ⟨-, he⟩ | ⟨e, es, q, rfl, he, he', hes⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      match n, hn, hz with
      | 0, _, hz => exact absurd (by simp [natV]) hz
      | k + 1, hn, _ =>
        obtain rfl := sub_eval op
        have hk : (.field (((k + 1 : Nat) : F) - 1) : SourceValue F) = natV k := by
          simp [natV]
        rw [hk] at evr
        obtain ⟨-, hrec⟩ := take_ext_list_obs k (by unfold Canon at hn ⊢; omega) hes evr
        exact ⟨ext, by simpa [takeExtList] using extList_store_cons he' hrec⟩

/-- The field difference of two words below `2^32` is below `2^32` only when it is the natural
difference. -/
theorem sub_small {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : (((a : F) - (b : F))).val < 2 ^ 32) : b ≤ a ∧ (a : F) - (b : F) = ((a - b : Nat) : F) := by
  by_cases hab : b ≤ a
  · exact ⟨hab, by rw [Nat.cast_sub hab]⟩
  · exfalso
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    have hd : d < 2 ^ 32 := by omega
    have hd0 : 0 < d := by omega
    have hp0 : ((p : Nat) : F) = 0 := ZMod.natCast_self _
    have e : (a : F) - ((a + d : Nat) : F) = ((p - d : Nat) : F) := by
      rw [Nat.cast_sub (show d ≤ p by unfold p; show d ≤ 18446744069414584321; omega),
        Nat.cast_add, hp0]
      ring
    have hc : Canon (p - d) := by
      unfold Canon p; show 18446744069414584321 - d < 18446744069414584321; omega
    rw [e, val_natCast hc] at h
    unfold p at h
    change 18446744069414584321 - d < 2 ^ 32 at h
    omega

theorem tensor_weights_loop_obs {target : Nat} (ht : target < 2 ^ 32) :
    ∀ (chals : ExtGlList) {ws : ExtGlList} {cur : Nat} {vc vw r : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
    cur < 2 ^ 32 → RepExtList h chals vc → RepExtList h ws vw →
    ObsFn W "Pcs::tensor_weights_loop" [vc, vw, natV cur, natV target] h r h' cs →
    Heap.Extends h h' ∧ RepExtList h' (tensorWeightsLoop chals ws cur target) r
  | chals, ws, cur, vc, vw, r, h, h', cs, hcur, hc, hw, ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::tensor_weights_loop».obs ev with
      ⟨ld, rfl, rfl, -⟩ |
      ⟨x, rest, v1, m1, cs1, v2, m2, cs2, cs3, v3, v4, m3, cs4, ld, op1, evl, evs, evc, op2, evr,
        -⟩ |
      ⟨x, rest, v1, v2, m1, cs1, v3, m2, cs2, v4, m3, cs3, cs4, ld, op1, evl, hv, evt, evs, evc,
        -⟩
    · rcases extList_inv hc ld with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · exact ⟨ext, by simpa [tensorWeightsLoop] using hw⟩
      · simp at he
    · rcases extList_inv hc ld with ⟨-, he⟩ | ⟨e, es, q, rfl, he, he', hes⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain rfl := sub_eval op1
      obtain ⟨-, h2, hv, rfl⟩ := less_than_fields evl.erase
      rw [val_natCast (canon_of_lt32 hcur)] at hv
      obtain ⟨hle, hsub⟩ := sub_small ht hcur h2
      rw [hsub, val_natCast (canon_of_lt32 (by omega))] at hv
      have hlt : cur < target - cur := by
        by_contra hc'
        simp only [hc', ↓reduceIte] at hv
        exact one_ne_zero (Value.field.inj hv)
      obtain ⟨ext1, hs⟩ := scale_ext_list_obs he' ws hw evs
      have hcat := concat_ext evc (repExtList_mono ext1 hw) hs
      obtain rfl := add_eval op2
      rw [natV_add'] at evr
      obtain ⟨-, hrec⟩ := tensor_weights_loop_obs ht es (by omega)
        (repExtList_mono ((ext1.trans evc.heap_extends)) hes) hcat evr
      refine ⟨ext, ?_⟩
      simpa [tensorWeightsLoop, hlt] using hrec
    · rcases extList_inv hc ld with ⟨-, he⟩ | ⟨e, es, q, rfl, he, he', hes⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain rfl := sub_eval op1
      obtain ⟨-, h2, rfl, rfl⟩ := less_than_fields evl.erase
      rw [val_natCast (canon_of_lt32 hcur)] at hv
      obtain ⟨hle, hsub⟩ := sub_small ht hcur h2
      rw [hsub, val_natCast (canon_of_lt32 (by omega))] at hv
      have hlt : ¬ cur < target - cur := by
        intro hc'
        simp only [hc', ↓reduceIte] at hv
        exact hv rfl
      rw [hsub] at evt
      obtain ⟨ext1, htk⟩ := take_ext_list_obs (target - cur) (canon_of_lt32 (by omega)) hw evt
      obtain ⟨ext2, hs⟩ := scale_ext_list_obs he' _ htk evs
      have hcat := concat_ext evc (repExtList_mono (ext1.trans ext2) hw) hs
      refine ⟨ext, ?_⟩
      simpa [tensorWeightsLoop, hlt] using hcat

/-- **`Pcs::tensor_weights(chals, len)`** is `tensorWeights chals len`. -/
theorem tensorWeights_leaf : TensorWeightsLeaf := by
  intro chals len vc r h h' cs hc hlen ev _
  have ext := ev.heap_extends
  rcases MultiStarkSource.Aggregate.Obs.«Pcs::tensor_weights».obs ev with
    ⟨hz, rfl, rfl, -⟩ | ⟨cs1, m1, m2, hz, rfl, rfl, evl, -⟩
  · have : len = 0 := natCast_inj (canon_of_lt32 hlen) (by simp [Canon, p])
      (by simpa using Value.field.inj hz)
    subst this
    exact ⟨ext, by simpa [tensorWeights] using extList_store_nil h⟩
  · have hne : len ≠ 0 := fun e => hz (by simp [e, natV])
    have h1 := extList_store_cons (es := .nil) extOne_ok (extList_store_nil h)
    have hone : (.tuple [.field 1, .field 0, .field 0] : SourceValue F) = extV extOne := by
      simp [extV, extOne, natV]
    rw [hone] at evl
    have e1 : (.field 1 : SourceValue F) = natV 1 := by simp [natV]
    rw [e1] at evl
    obtain ⟨-, hres⟩ := tensor_weights_loop_obs hlen chals (by decide)
      (repExtList_mono ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)) hc) h1 evl
    refine ⟨ext, ?_⟩
    simpa [tensorWeights, hne] using hres

end Refine.Pcs
