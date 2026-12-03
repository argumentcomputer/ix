import IxCCAiur.Compression.Refine.Pcs.OpenInv
import IxCCAiur.Compression.Refine.Pcs.FriExt
import Ix.Cert.MultiStarkSource.Obs.MPcs1
import Ix.Cert.MultiStarkSource.Obs.MPcs2
import Ix.Cert.MultiStarkSource.Obs.MPcs3

/-! # Heights and counts of the PCS opening (`Refine.Pcs.OpenHeights`)

The deployed helpers that compute on log heights and counts, against the mirror's functions of
the same role (`CompressWrapPure`): `heights_all`, `heights_max`, `heights_prep`,
`insert_height_desc`, `collect_heights_desc`, `heights_fit`, `prep_count`, `max2`,
`tensor_num_challenges_loop`, `tensor_num_challenges`, `build_init_buckets`.

A log height is a byte (a log degree) plus the log blowup; with the log blowup below `2^32` it
is canonical, so the deployed field arithmetic on heights is the mirror's natural arithmetic and
the deployed equality tests (`Fields::is_zero(a - b)`) and comparisons
(`UInt32::less_than_fields`) decide the mirror's. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

/-! ## Library calls on canonical naturals -/

theorem isZero_one {a : F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Fields::is_zero" [.field a] h (.field 1) h' cs) : a = 0 ∧ h' = h := by
  obtain ⟨hr, rfl⟩ := fields_is_zero ev.erase
  refine ⟨?_, rfl⟩
  by_contra ha
  simp only [ha, ↓reduceIte, Value.field.injEq] at hr
  exact one_ne_zero hr

theorem isZero_ne {a : F} {v : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Fields::is_zero" [.field a] h v h' cs) (hv : v ≠ .field 1) :
    a ≠ 0 ∧ h' = h := by
  obtain ⟨rfl, rfl⟩ := fields_is_zero ev.erase
  refine ⟨fun ha => hv (by simp [ha]), rfl⟩

/-- `Fields::is_zero(a - b) = 1` on canonical naturals: `a = b`. -/
theorem isZero_sub_one {a b : Nat} (ha : Canon a) (hb : Canon b) {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Fields::is_zero" [.field ((a : F) - (b : F))] h (.field 1) h' cs) :
    a = b ∧ h' = h := by
  obtain ⟨hz, rfl⟩ := isZero_one ev
  exact ⟨(sub_eq_zero_iff ha hb).1 hz, rfl⟩

theorem isZero_sub_ne {a b : Nat} (ha : Canon a) (hb : Canon b) {v : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Fields::is_zero" [.field ((a : F) - (b : F))] h v h' cs)
    (hv : v ≠ .field 1) : a ≠ b ∧ h' = h := by
  obtain ⟨hz, rfl⟩ := isZero_ne ev hv
  exact ⟨fun e => hz ((sub_eq_zero_iff ha hb).2 e), rfl⟩

theorem lt_eval {a b : Nat} (ha : Canon a) (hb : Canon b) {v : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "UInt32::less_than_fields" [natV a, natV b] h v h' cs) :
    a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ v = natV (if a < b then 1 else 0) ∧ h' = h :=
  less_than_nat ha hb ev.erase

theorem lt_one {a b : Nat} (ha : Canon a) (hb : Canon b) {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::less_than_fields" [natV a, natV b] h (.field 1) h' cs) :
    a < b ∧ a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ h' = h := by
  obtain ⟨h1, h2, hv, rfl⟩ := lt_eval ha hb ev
  refine ⟨?_, h1, h2, rfl⟩
  by_contra hab
  simp only [hab, ↓reduceIte, natV, Nat.cast_zero, Value.field.injEq] at hv
  exact one_ne_zero hv

theorem lt_ne_one {a b : Nat} (ha : Canon a) (hb : Canon b) {v : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "UInt32::less_than_fields" [natV a, natV b] h v h' cs) (hv : v ≠ .field 1) :
    ¬ a < b ∧ a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ h' = h := by
  obtain ⟨h1, h2, rfl, rfl⟩ := lt_eval ha hb ev
  refine ⟨fun hab => hv (by simp [hab]), h1, h2, rfl⟩

theorem lt_zero {a b : Nat} (ha : Canon a) (hb : Canon b) {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt32::less_than_fields" [natV a, natV b] h (.field 0) h' cs) :
    ¬ a < b ∧ a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ h' = h := by
  obtain ⟨h1, h2, hv, rfl⟩ := lt_eval ha hb ev
  refine ⟨fun hab => ?_, h1, h2, rfl⟩
  simp only [hab, ↓reduceIte, natV, Nat.cast_one, Value.field.injEq] at hv
  exact zero_ne_one hv

theorem lt_ne_zero {a b : Nat} (ha : Canon a) (hb : Canon b) {v : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "UInt32::less_than_fields" [natV a, natV b] h v h' cs) (hv : v ≠ .field 0) :
    a < b ∧ a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ h' = h := by
  obtain ⟨h1, h2, rfl, rfl⟩ := lt_eval ha hb ev
  refine ⟨?_, h1, h2, rfl⟩
  by_contra hab
  exact hv (by simp [hab])

theorem canon_of_lt32 {a : Nat} (ha : a < 2 ^ 32) : Canon a := by
  unfold Canon p
  show a < 18446744069414584321
  omega

theorem natV_add' (a b : Nat) : (.field ((a : F) + (b : F)) : SourceValue F) = natV (a + b) := by
  simp [natV]

/-! ## `max2` -/

/-- **`Pcs::max2(a, b)`** on canonical naturals is `max2Nat a b`; both are below `2^32`. -/
theorem max2_refines {a b : Nat} (ha : Canon a) (hb : Canon b) {r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Pcs::max2" [natV a, natV b] h r h' cs) :
    a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ r = natV (max2Nat a b) ∧ h' = h := by
  rcases MultiStarkSource.Aggregate.Obs.«Pcs::max2».obs ev with
    ⟨m, cs1, evl, rfl, rfl, -⟩ | ⟨v, m, cs1, evl, hv, rfl, rfl, -⟩
  · obtain ⟨hab, h1, h2, rfl⟩ := lt_one ha hb evl
    exact ⟨h1, h2, by simp [max2Nat, hab], rfl⟩
  · obtain ⟨hab, h1, h2, rfl⟩ := lt_ne_one ha hb evl hv
    exact ⟨h1, h2, by simp [max2Nat, hab], rfl⟩

/-! ## Height lists -/

/-- **`Pcs::heights_all(log_degrees, log_blowup)`**: the log height of every matrix. -/
theorem heights_all_obs (lb : Nat) (hlb : lb < 2 ^ 32) :
    ∀ (lds : NatList) {vld r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepU8List h lds vld → ObsFn W "Pcs::heights_all" [vld, natV lb] h r h' cs →
    Heap.Extends h h' ∧ RepNatList h' (heightsAll lds lb) r
  | lds, vld, r, h, h', cs, hld, ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::heights_all».obs ev with
      ⟨ld, rfl, rfl, -⟩ |
      ⟨x, rest, v1, v2, xf, m1, cs1, m2, cs2, ld, rfl, rfl, evf, op, evr, -⟩
    · rcases u8List_inv hld ld with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · exact ⟨ext, natList_store_nil h⟩
      · simp at he
    · rcases u8List_inv hld ld with ⟨-, he⟩ | ⟨n, ns, q, rfl, he, hn, hns⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, rfl⟩ := u8_to_field evf.erase
      obtain rfl := add_eval op
      obtain ⟨-, hrec⟩ := heights_all_obs lb hlb ns hns evr
      refine ⟨ext, ?_⟩
      rw [natV_add']
      exact natList_store_cons (canon_add_small hn hlb) hrec

/-- **`Pcs::heights_prep(log_degrees, log_blowup, prep_indices)`**: the log heights of the
matrices with a fixed trace. -/
theorem heights_prep_obs (lb : Nat) (hlb : lb < 2 ^ 32) :
    ∀ (lds : NatList) {pis : OptIdxList} {vld vpi r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
    RepU8List h lds vld → RepOptIdxList h pis vpi →
    ObsFn W "Pcs::heights_prep" [vld, natV lb, vpi] h r h' cs →
    Heap.Extends h h' ∧ RepNatList h' (heightsPrep lds lb pis) r
  | lds, pis, vld, vpi, r, h, h', cs, hld, hpi, ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::heights_prep».obs ev with
      ⟨ld, lp, rfl, rfl, -⟩ |
      ⟨x, xr, pr, cs1, ld, lp, evr, -⟩ |
      ⟨x, xr, pr, j, v1, v2, xf, m1, cs1, m2, cs2, ld, lp, rfl, rfl, evf, op, evr, -⟩
    · rcases u8List_inv hld ld with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · exact ⟨ext, natList_store_nil h⟩
      · simp at he
    · rcases u8List_inv hld ld with ⟨-, he⟩ | ⟨n, ns, q, rfl, he, hn, hns⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases optIdxList_inv hpi lp with ⟨-, he⟩ | ⟨o, os, w, q', rfl, he, ho, hos⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      cases o with
      | noIdx =>
        obtain ⟨-, hrec⟩ := heights_prep_obs lb hlb ns hns hos evr
        exact ⟨ext, by simpa [heightsPrep] using hrec⟩
      | someIdx j' =>
        obtain ⟨he', -⟩ := ho
        simp [optIdxV] at he'
    · rcases u8List_inv hld ld with ⟨-, he⟩ | ⟨n, ns, q, rfl, he, hn, hns⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases optIdxList_inv hpi lp with ⟨-, he⟩ | ⟨o, os, w, q', rfl, he, ho, hos⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      cases o with
      | noIdx => simp [RepOptIdx, optIdxV] at ho
      | someIdx j' =>
        obtain ⟨rfl, rfl⟩ := u8_to_field evf.erase
        obtain rfl := add_eval op
        obtain ⟨-, hrec⟩ := heights_prep_obs lb hlb ns hns hos evr
        refine ⟨ext, ?_⟩
        simp only [heightsPrep]
        rw [natV_add']
        exact natList_store_cons (canon_add_small hn hlb) hrec

/-- **`Pcs::heights_max(hs)`**: the largest height (`0` for none). -/
theorem heights_max_obs :
    ∀ (hs : NatList) {vh r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepNatList h hs vh → ObsFn W "Pcs::heights_max" [vh] h r h' cs →
    r = natV (heightsMax hs) ∧ Canon (heightsMax hs) ∧ h' = h
  | hs, vh, r, h, h', cs, hh, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::heights_max».obs ev with
      ⟨ld, rfl, rfl, -⟩ |
      ⟨x, rest, v, m1, cs1, m2, cs2, ld, evr, evl, rfl, rfl, -⟩ |
      ⟨x, rest, v, m1, cs1, w, m2, cs2, ld, evr, evl, hw, rfl, rfl, -⟩
    · rcases natList_inv hh ld with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · exact ⟨by simp [heightsMax], by simp [heightsMax, Canon, p], rfl⟩
      · simp at he
    · rcases natList_inv hh ld with ⟨-, he⟩ | ⟨n, ns, q, rfl, he, hn, hns⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, hc, rfl⟩ := heights_max_obs ns hns evr
      obtain ⟨hlt, -, -, rfl⟩ := lt_zero hc hn evl
      have hm : heightsMax (.cons n ns) = heightsMax ns := by
        simp only [heightsMax, max2Nat]
        split <;> omega
      exact ⟨by rw [hm], by rw [hm]; exact hc, rfl⟩
    · rcases natList_inv hh ld with ⟨-, he⟩ | ⟨n, ns, q, rfl, he, hn, hns⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, hc, rfl⟩ := heights_max_obs ns hns evr
      obtain ⟨hlt, -, -, rfl⟩ := lt_ne_zero hc hn evl hw
      have hm : heightsMax (.cons n ns) = n := by
        simp only [heightsMax, max2Nat]
        split <;> omega
      exact ⟨by rw [hm], by rw [hm]; exact hn, rfl⟩

/-- **`Pcs::insert_height_desc(hs, lh)`** inserts a canonical height into a list sorted in
decreasing order, unless it is already there. -/
theorem insert_height_desc_obs (lh : Nat) (hlh : Canon lh) :
    ∀ (hs : NatList) {vh r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepNatList h hs vh → ObsFn W "Pcs::insert_height_desc" [vh, natV lh] h r h' cs →
    Heap.Extends h h' ∧ RepNatList h' (insertHeightDesc hs lh) r
  | hs, vh, r, h, h', cs, hh, ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::insert_height_desc».obs ev with
      ⟨m, ld, rfl, rfl, rfl, -⟩ |
      ⟨x, rest, m, cs1, d, ld, op, evz, rfl, rfl, -⟩ |
      ⟨x, rest, v, m1, cs1, d, m2, cs2, ld, op, evz, hv, evl, rfl, rfl, -⟩ |
      ⟨x, rest, v, m1, cs1, d, w, m2, cs2, y, m3, cs3, ld, op, evz, hv, evl, hw, rfl, rfl, evr, -⟩
    · rcases natList_inv hh ld with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · refine ⟨ext, ?_⟩
        simp only [insertHeightDesc]
        exact natList_store_cons hlh (natList_store_nil h)
      · simp at he
    · rcases natList_inv hh ld with ⟨-, he⟩ | ⟨n, ns, q, rfl, he, hn, hns⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain rfl := sub_eval op
      obtain ⟨rfl, rfl⟩ := isZero_sub_one hn hlh evz
      refine ⟨ext, ?_⟩
      simpa [insertHeightDesc] using hh
    · rcases natList_inv hh ld with ⟨-, he⟩ | ⟨n, ns, q, rfl, he, hn, hns⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain rfl := sub_eval op
      obtain ⟨hne, rfl⟩ := isZero_sub_ne hn hlh evz hv
      obtain ⟨hlt, -, -, rfl⟩ := lt_one hn hlh evl
      refine ⟨ext, ?_⟩
      have : insertHeightDesc (.cons n ns) lh = .cons lh (.cons n ns) := by
        simp [insertHeightDesc, hne, hlt]
      rw [this]
      exact natList_store_cons hlh hh
    · rcases natList_inv hh ld with ⟨-, he⟩ | ⟨n, ns, q, rfl, he, hn, hns⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain rfl := sub_eval op
      obtain ⟨hne, rfl⟩ := isZero_sub_ne hn hlh evz hv
      obtain ⟨hlt, -, -, rfl⟩ := lt_ne_one hn hlh evl hw
      obtain ⟨-, hrec⟩ := insert_height_desc_obs lh hlh ns hns evr
      refine ⟨ext, ?_⟩
      have : insertHeightDesc (.cons n ns) lh = .cons n (insertHeightDesc ns lh) := by
        simp [insertHeightDesc, hne, hlt]
      rw [this]
      exact natList_store_cons hn hrec

/-- **`Pcs::collect_heights_desc(log_degrees, log_blowup, acc)`**: the distinct log heights,
in decreasing order, inserted into `acc`. -/
theorem collect_heights_desc_obs (lb : Nat) (hlb : lb < 2 ^ 32) :
    ∀ (lds : NatList) {acc : NatList} {vld va r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
    RepU8List h lds vld → RepNatList h acc va →
    ObsFn W "Pcs::collect_heights_desc" [vld, natV lb, va] h r h' cs →
    Heap.Extends h h' ∧ RepNatList h' (collectHeightsDesc lds lb acc) r
  | lds, acc, vld, va, r, h, h', cs, hld, ha, ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::collect_heights_desc».obs ev with
      ⟨ld, rfl, rfl, -⟩ |
      ⟨x, rest, v1, xf, m1, cs1, cs2, v2, m2, cs3, ld, evf, op, evi, evr, -⟩
    · rcases u8List_inv hld ld with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · exact ⟨ext, by simpa [collectHeightsDesc] using ha⟩
      · simp at he
    · rcases u8List_inv hld ld with ⟨-, he⟩ | ⟨n, ns, q, rfl, he, hn, hns⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, rfl⟩ := u8_to_field evf.erase
      obtain rfl := add_eval op
      rw [natV_add'] at evi
      obtain ⟨ext1, hi⟩ := insert_height_desc_obs (n + lb) (canon_add_small hn hlb) acc ha evi
      obtain ⟨-, hrec⟩ := collect_heights_desc_obs lb hlb ns (repU8List_mono ext1 hns) hi evr
      exact ⟨ext, by simpa [collectHeightsDesc] using hrec⟩

/-- **`Pcs::heights_fit(log_degrees, log_blowup, log_gmax, n)`** with `n` the number of log
degrees: `1` when every log height is at most `log_gmax`, else `0`. -/
theorem heights_fit_obs (lb g : Nat) (hlb : lb < 2 ^ 32) (hg : g < 2 ^ 32) :
    ∀ (lds : NatList) {vld r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepU8List h lds vld → natListLen lds < p →
    ObsFn W "Pcs::heights_fit" [vld, natV lb, natV g, natV (natListLen lds)] h r h' cs →
    r = natV (heightsFit lds lb g) ∧ h' = h
  | lds, vld, r, h, h', cs, hld, hlen, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::heights_fit».obs ev with
      ⟨hrem, rfl, rfl, -⟩ |
      ⟨x, rest, lt, y, m1, cs1, v1, v2, xf, m2, cs2, cs3, v3, hrem, ld, evf, op1, op2, evl, op3,
        evr, op4, -⟩
    · cases lds with
      | nil => exact ⟨by simp [heightsFit], rfl⟩
      | cons n ns =>
        exfalso
        have h0 : ((natListLen (.cons n ns) : Nat) : F) = ((0 : Nat) : F) := by
          rw [Nat.cast_zero]; exact Value.field.inj hrem
        have := natCast_inj hlen (by simp [Canon, p]) h0
        simp [natListLen] at this
    · rcases u8List_inv hld ld with ⟨rfl, -⟩ | ⟨n, ns, q, rfl, he, hn, hns⟩
      · exact absurd (by simp [natListLen]) hrem
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, rfl⟩ := u8_to_field evf.erase
      obtain rfl := add_eval op1
      obtain rfl := add_eval op2
      obtain rfl := sub_eval op3
      have hg1 : (.field ((g : F) + 1) : SourceValue F) = natV (g + 1) := by simp [natV]
      rw [natV_add', hg1] at evl
      obtain ⟨-, -, rfl, rfl⟩ := lt_eval (canon_add_small hn hlb) (by unfold Canon p; show g + 1 < 18446744069414584321; omega) evl
      have hlen' : natListLen ns < p := by
        have e : natListLen (.cons n ns) = 1 + natListLen ns := rfl
        omega
      have hv3 : (.field (((natListLen (.cons n ns) : Nat) : F) - 1) : SourceValue F) =
          natV (natListLen ns) := by
        simp only [natListLen, natV, Nat.cast_add, Nat.cast_one]; ring_nf
      rw [hv3] at evr
      obtain ⟨rfl, rfl⟩ := heights_fit_obs lb g hlb hg ns hns hlen' evr
      obtain rfl := mul_eval op4
      refine ⟨?_, rfl⟩
      by_cases hle : n + lb ≤ g
      · have hl : n + lb < g + 1 := by omega
        simp [heightsFit, hle, hl, natV]
      · have hl : ¬ n + lb < g + 1 := by omega
        simp [heightsFit, hle, hl, natV]

/-- The number of preprocessed rounds. -/
def prepCnt : PreprocessedOpt → Nat
  | .noPreprocessed => 0
  | .somePreprocessed _ => 1

/-- **`Pcs::prep_count(prep_opt)`**: `1` with a preprocessed round, else `0`. -/
theorem prep_count_refines {po : PreprocessedOpt} {vpo r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hpo : RepPrep h po vpo)
    (ev : ObsFn W "Pcs::prep_count" [vpo] h r h' cs) :
    r = natV (prepCnt po) ∧ h' = h := by
  rcases MultiStarkSource.Aggregate.Obs.«Pcs::prep_count».obs ev with
    ⟨hv, rfl, rfl, -⟩ | ⟨rr, hne, hv, rfl, rfl, -⟩
  · cases po with
    | noPreprocessed => exact ⟨by simp [natV, prepCnt], rfl⟩
    | somePreprocessed rd =>
      obtain ⟨q, hq, -⟩ := hpo
      rw [hq] at hv
      simp at hv
  · cases po with
    | noPreprocessed =>
      exact absurd hpo (hne [] rfl)
    | somePreprocessed rd => exact ⟨by simp [natV, prepCnt], rfl⟩

/-- **`Pcs::build_init_buckets(hs, open_ws)`**: one bucket per height, each with the opening
weights `open_ws` and zero reduced openings. -/
theorem build_init_buckets_obs {ows : ExtGlList} {vw : SourceValue F} :
    ∀ (hs : NatList) {vh r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepNatList h hs vh → RepExtList h ows vw →
    ObsFn W "Pcs::build_init_buckets" [vh, vw] h r h' cs →
    Heap.Extends h h' ∧ RepBucketList h' (buildInitBuckets hs ows) r
  | hs, vh, r, h, h', cs, hh, hw, ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::build_init_buckets».obs ev with
      ⟨ld, rfl, rfl, -⟩ | ⟨x, rest, v, m, cs1, ld, rfl, rfl, evr, -⟩
    · rcases natList_inv hh ld with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · exact ⟨ext, bucketList_store_nil h⟩
      · simp at he
    · rcases natList_inv hh ld with ⟨-, he⟩ | ⟨n, ns, q, rfl, he, hn, hns⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨ext1, hrec⟩ := build_init_buckets_obs ns hns hw evr
      refine ⟨ext, ?_⟩
      simp only [buildInitBuckets]
      refine bucketList_store_cons ⟨vw, ?_, hn, repExtList_mono ext1 hw, extZero_ok, extZero_ok,
        extZero_ok⟩ hrec
      simp [extV, extZero, natV]

/-! ## The number of tensor challenges -/

theorem pow2_canon {j : Nat} (hj : j ≤ 32) : Canon (2 ^ j) := by
  unfold Canon p
  show 2 ^ j < 18446744069414584321
  calc 2 ^ j ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hj
    _ < 18446744069414584321 := by decide

/-- **`Pcs::tensor_num_challenges_loop(n, 2^j, k)`**: the mirror's loop with the fuel left,
`32 - j`. -/
theorem tensor_num_challenges_loop_obs {n : Nat} (hn : Canon n) :
    ∀ (f : Nat) {j : Nat} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    j + f = 32 →
    ObsFn W "Pcs::tensor_num_challenges_loop" [natV n, natV (2 ^ j), natV j] h r h' cs →
    r = natV (tensorNumChallengesFuel f n (2 ^ j) j) ∧ h' = h
  | f, j, r, h, h', cs, hjf, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::tensor_num_challenges_loop».obs ev with
      ⟨m, cs1, cs2, v1, v2, evl, op1, op2, evr, -⟩ | ⟨v, m, cs1, evl, hv, rfl, rfl, -⟩
    · obtain ⟨hlt, -, hn32, rfl⟩ := lt_one (pow2_canon (by omega)) hn evl
      obtain rfl := add_eval op1
      obtain rfl := add_eval op2
      match f, hjf with
      | 0, hjf =>
        exfalso
        have : 2 ^ j = 2 ^ 32 := by rw [show j = 32 by omega]
        omega
      | f' + 1, hjf =>
        have hp : (.field ((((2 ^ j : Nat) : F)) + ((2 ^ j : Nat) : F)) : SourceValue F) =
            natV (2 ^ (j + 1)) := by
          show (Value.field _ : SourceValue F) = Value.field _
          congr 1
          push_cast [pow_succ]
          ring
        have hk1 : (.field ((j : F) + 1) : SourceValue F) = natV (j + 1) := by simp [natV]
        rw [hp, hk1] at evr
        obtain ⟨rfl, rfl⟩ := tensor_num_challenges_loop_obs hn f' (j := j + 1) (by omega) evr
        refine ⟨?_, rfl⟩
        simp only [tensorNumChallengesFuel, hlt, ↓reduceIte]
        rw [show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by rw [pow_succ]; ring]
    · obtain ⟨hlt, -, -, rfl⟩ := lt_ne_one (pow2_canon (by omega)) hn evl hv
      refine ⟨?_, rfl⟩
      match f with
      | 0 => simp [tensorNumChallengesFuel]
      | f' + 1 => simp [tensorNumChallengesFuel, hlt]

/-- **`Pcs::tensor_num_challenges(n)`** is `tensorNumChallenges n`. -/
theorem tensor_num_challenges_refines {n : Nat} (hn : Canon n) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ev : ObsFn W "Pcs::tensor_num_challenges" [natV n] h r h' cs) :
    r = natV (tensorNumChallenges n) ∧ h' = h := by
  obtain ⟨cs1, evl, -⟩ := MultiStarkSource.Aggregate.Obs.«Pcs::tensor_num_challenges».obs ev
  have e1 : (.field 1 : SourceValue F) = natV (2 ^ 0) := by simp [natV]
  have e0 : (.field 0 : SourceValue F) = natV 0 := by simp [natV]
  rw [e1, e0] at evl
  exact tensor_num_challenges_loop_obs hn 32 (j := 0) rfl evl

end Refine.Pcs
