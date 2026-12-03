import IxCCAiur.Compression.Refine.Pcs.Verify

/-! # The number of openings per height (`Refine.Pcs.OpenMax`)

* `openings_at_height_obs`: `Pcs::openings_at_height(t, log_blowup, log_degrees, prep_opt,
  prep_indices, pinning)` is the mirror's `openingsAtHeight`: per circuit of log height
  `t - log_blowup`, `5 + pinning` openings of the stage-1, stage-2 and quotient traces and
  `2 + pinning` more for a fixed trace. The deployed function compares heights and adds counts
  in the field; heights are a byte plus a word and the counts stay below `9` per circuit, so
  with fewer than `2^56` circuits every value is canonical.
* `max_openings_obs`: `Pcs::max_openings_across_heights` is `maxOpeningsAcrossHeights`; its
  `max2` compares words (`UInt32::less_than_fields`), so every count it meets, and the result,
  is below `2^32`. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

/-- The openings a fixed trace adds at a matching height: `2 + pinning` for a circuit with a
preprocessed index under a preprocessed round, else none. -/
def prepAdd (po : PreprocessedOpt) (o : OptIdx) (pin : Nat) : Nat :=
  match po with
  | .noPreprocessed => 0
  | .somePreprocessed _ =>
    match o with
    | .noIdx => 0
    | .someIdx _ => 2 + pin

theorem openingsAtHeight_le (t lb : Nat) (po : PreprocessedOpt) (pin : Nat) (hpin : pin ≤ 1) :
    ∀ (lds : NatList) (pis : OptIdxList),
    openingsAtHeight t lb lds po pis pin ≤ 9 * natListLen lds
  | .nil, _ => by simp [openingsAtHeight]
  | .cons ld rest, .nil => by simp [openingsAtHeight]
  | .cons ld rest, .cons pi pis => by
    have ih := openingsAtHeight_le t lb po pin hpin rest pis
    simp only [openingsAtHeight, natListLen]
    split
    · split
      · omega
      · split <;> omega
    · omega

theorem openings_at_height_obs : ∀ (lds : NatList) {t lb : Nat} {po : PreprocessedOpt}
    {pis : OptIdxList} {pin : Nat} {vld vpo vpi r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepU8List h lds vld → Canon t → lb < 2 ^ 32 → RepPrep h po vpo → RepOptIdxList h pis vpi →
    (pin = 0 ∨ pin = 1) → natListLen lds < 2 ^ 56 →
    ObsFn W "Pcs::openings_at_height" [natV t, natV lb, vld, vpo, vpi, natV pin] h r h' cs →
    h' = h ∧ r = natV (openingsAtHeight t lb lds po pis pin)
  | lds, t, lb, po, pis, pin, vld, vpo, vpi, r, h, h', cs, hld, ht, hlb, hpo, hpi, hpin, hlen,
      ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::openings_at_height».obs ev with
      ⟨ld, ldpi, rfl, rfl, -⟩ |
      ⟨xld, xldr, xpi, xpir, vrest, m1, cs1, m2, cs2, vdiff, vsum, vldf, m3, cs3, vpadd, m4, cs4,
        vs2, vs1, ld, ldpi, erec, evf, op1, op2, evz, seg, op3, op4, hh, op5, -⟩ |
      ⟨xld, xldr, xpi, xpir, vrest, m1, cs1, vz, m2, cs2, vdiff, vsum, vldf, m3, cs3, ld, ldpi,
        erec, evf, op1, op2, evz, hne, hr, hh, -⟩
    · rcases u8List_inv hld ld with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · exact ⟨rfl, by simp [openingsAtHeight, natV]⟩
      · simp at he
    all_goals
      rcases u8List_inv hld ld with ⟨-, he⟩ | ⟨n, ns, q, rfl, he, hn, hns⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases optIdxList_inv hpi ldpi with ⟨-, he'⟩ | ⟨o, os, w, q', rfl, he', ho, hos⟩
      · simp at he'
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he'
      obtain ⟨rfl, rfl⟩ := he'
      have hlen' : natListLen ns < 2 ^ 56 := by simp only [natListLen] at hlen; omega
      obtain ⟨rfl, rfl⟩ := openings_at_height_obs ns hns ht hlb hpo hos hpin hlen' erec
      obtain ⟨rfl, rfl⟩ := u8_to_field evf.erase
      obtain rfl := add_eval op1
      obtain rfl := sub_eval op2
      rw [show ((n : F) + (lb : F) - (t : F)) = (((n + lb : Nat) : F) - (t : F)) by push_cast; ring] at evz
    · -- the height matches
      obtain ⟨hnt, rfl⟩ := isZero_sub_one (canon_add_small hn hlb) ht evz
      have hrestle := openingsAtHeight_le t lb po pin (by omega) ns os
      obtain ⟨rfl, hpv⟩ : m4 = m2 ∧ vpadd = natV (prepAdd po o pin) := by
        rcases prep_shape hpo with ⟨rfl, rfl⟩ | ⟨rd, a, rfl, rfl, -⟩
        · rcases seg with ⟨-, rfl, rfl, -⟩ | ⟨xr, -, hp, -⟩ | ⟨xr, xj, -, hp, -⟩
          · exact ⟨rfl, by simp [prepAdd, natV]⟩
          · simp at hp
          · simp at hp
        · obtain ⟨hw, -⟩ := ho
          subst hw
          rcases seg with ⟨hp, -⟩ | ⟨xr, -, -, hpi', rfl, rfl, -⟩ |
            ⟨xr, xj, -, -, -, hpi', rfl, op, -⟩
          · simp at hp
          · cases o with
            | noIdx => exact ⟨rfl, by simp [prepAdd, natV]⟩
            | someIdx j => simp [optIdxV] at hpi'
          · cases o with
            | noIdx => simp [optIdxV] at hpi'
            | someIdx j =>
              obtain rfl := add_eval op
              exact ⟨rfl, by simp [prepAdd, natV]⟩
      subst hpv hh
      obtain rfl := add_eval op3
      obtain rfl := add_eval op4
      obtain rfl := add_eval op5
      refine ⟨rfl, ?_⟩
      simp only [openingsAtHeight, hnt, beq_self_eq_true, ↓reduceIte, natV]
      cases po <;> (try cases o) <;> simp [prepAdd] <;> ring
    · -- another height
      obtain ⟨hnt, rfl⟩ := isZero_sub_ne (canon_add_small hn hlb) ht evz hne
      subst hr hh
      refine ⟨rfl, ?_⟩
      have : (n + lb == t) = false := by simpa using hnt
      simp only [openingsAtHeight, this, Bool.false_eq_true, ↓reduceIte]

theorem max_openings_obs : ∀ (hs : NatList) {lb : Nat} {lds : NatList} {po : PreprocessedOpt}
    {pis : OptIdxList} {pin acc : Nat} {vh vld vpo vpi r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepNatList h hs vh → lb < 2 ^ 32 → RepU8List h lds vld → RepPrep h po vpo →
    RepOptIdxList h pis vpi → (pin = 0 ∨ pin = 1) → acc < 2 ^ 32 → natListLen lds < 2 ^ 56 →
    ObsFn W "Pcs::max_openings_across_heights"
      [vh, natV lb, vld, vpo, vpi, natV pin, natV acc] h r h' cs →
    h' = h ∧ r = natV (maxOpeningsAcrossHeights hs lb lds po pis pin acc) ∧
      maxOpeningsAcrossHeights hs lb lds po pis pin acc < 2 ^ 32
  | hs, lb, lds, po, pis, pin, acc, vh, vld, vpo, vpi, r, h, h', cs, hh, hlb, hld, hpo, hpi,
      hpin, hacc, hlen, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::max_openings_across_heights».obs ev with
      ⟨ld, rfl, rfl, -⟩ |
      ⟨xh, xrest, vc, m1, cs1, cs2, vm, m2, cs3, ld, eoh, emax, erec, -⟩
    · rcases natList_inv hh ld with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · exact ⟨rfl, by simp [maxOpeningsAcrossHeights], by simpa [maxOpeningsAcrossHeights] using hacc⟩
      · simp at he
    · rcases natList_inv hh ld with ⟨-, he⟩ | ⟨x, xs, q, rfl, he, hcx, hxs⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, rfl⟩ := openings_at_height_obs lds hld hcx hlb hpo hpi hpin hlen eoh
      have hcle := openingsAtHeight_le x lb po pin (by omega) lds pis
      have hcc : Canon (openingsAtHeight x lb lds po pis pin) := by
        unfold Canon p; show _ < 18446744069414584321; omega
      obtain ⟨-, hc32, rfl, rfl⟩ := max2_refines (canon_of_lt32 hacc) hcc emax
      have hm32 : max2Nat acc (openingsAtHeight x lb lds po pis pin) < 2 ^ 32 := by
        unfold max2Nat; split <;> omega
      obtain ⟨rfl, rfl, hlt⟩ := max_openings_obs xs hxs hlb hld hpo hpi hpin hm32 hlen erec
      exact ⟨rfl, by simp [maxOpeningsAcrossHeights], by simpa [maxOpeningsAcrossHeights] using hlt⟩

theorem maxOpenings_leaf : MaxOpeningsLeaf :=
  fun hh hlb hld hpo hpi hpin hacc hlen ob _ =>
    max_openings_obs _ hh hlb hld hpo hpi hpin hacc hlen ob

end Refine.Pcs
