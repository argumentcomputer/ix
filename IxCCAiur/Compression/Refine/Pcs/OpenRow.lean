import IxCCAiur.Compression.Refine.Pcs.EntryLeaves
import IxCCAiur.Compression.Refine.Pcs.FriBetas
import IxCCAiur.Compression.Refine.Transcript.Absorb
import IxCCAiur.Compression.Refine.Transcript.FiatShamir
import IxCCAiur.Compression.WireBridge.OodSel

/-! # Transcript rows, sampled challenges and height data of the PCS (`Refine.Pcs.OpenRow`)

* `ext_row_onto_obs`: `Pcs::ext_row_onto(row, tail)` prepends the eight little-endian bytes of
  every coordinate of every element of `row` to `tail`, the mirror's `extRowOnto`;
* `sample_ext_n_obs`: `Pcs::sample_ext_n(input, output, n)` draws `n` extension challenges, the
  mirror's `sampleExtN` when it accepts;
* `build_height_infos_obs`: `Pcs::build_height_infos(hs, log_blowup, ζ)` lists, per height `h`,
  `ζ·ω_{h - log_blowup}` and `ω_h`, the mirror's `buildHeightInfos`, for heights between the
  log blowup and `32` (the domain of `two_adic_gen`).

Each gives the corresponding field of `PcsOpenLeaves`. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

/-! ## `Pcs::ext_row_onto` -/

theorem ext_row_onto_obs : ∀ (row : ExtGlList) {tail : ByteList} {vr vt r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepExtList h row vr → RepBytes h tail vt →
    ObsFn W "Pcs::ext_row_onto" [vr, vt] h r h' cs →
    Heap.Extends h h' ∧ RepBytes h' (extRowOnto row tail) r
  | row, tail, vr, vt, r, h, h', cs, hr, ht, ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::ext_row_onto».obs ev with
      ⟨ld, rfl, rfl, -⟩ |
      ⟨xe, xrest, cs0, w0, t0, mA, csA, c0, mB, csB, w1, t1, mC, csC, c1, mD, csD, w2, trec, mE,
        csE, c2, mF, csF, ld, pj0, g0, pj1, g1, pj2, g2, erec, eb2, eb1, eb0, -⟩
    · rcases extList_inv hr ld with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · exact ⟨ext, by simpa [extRowOnto] using ht⟩
      · simp at he
    · rcases extList_inv hr ld with ⟨-, he⟩ | ⟨e, es, q, rfl, he, hok, hes⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨q0, q1, q2⟩ := proj_extV e
      rw [q0] at pj0
      rw [q1] at pj1
      rw [q2] at pj2
      cases pj0; cases pj1; cases pj2
      obtain ⟨rfl, rfl, hw0⟩ := gl_to_bytes_canon hok.1 g0
      obtain ⟨rfl, rfl, hw1⟩ := gl_to_bytes_canon hok.2.1 g1
      obtain ⟨rfl, rfl, hw2⟩ := gl_to_bytes_canon hok.2.2 g2
      obtain ⟨x1, hrec⟩ := ext_row_onto_obs es hes ht erec
      obtain ⟨x2, hb2⟩ := Refine.StarkVerifier.b8_onto_refines hw2 hrec eb2
      obtain ⟨x3, hb1⟩ := Refine.StarkVerifier.b8_onto_refines hw1 hb2 eb1
      obtain ⟨x4, hb0⟩ := Refine.StarkVerifier.b8_onto_refines hw0 hb1 eb0
      exact ⟨ext, by simpa [extRowOnto] using hb0⟩

theorem extRowOnto_leaf : ExtRowOntoLeaf :=
  fun hr ht ob _ => ext_row_onto_obs _ hr ht ob

/-! ## `Pcs::sample_ext_n` -/

theorem sampleExtN_succ_ok {st : ChallengerState} {n : Nat} (hok : (sampleExtN st (n + 1)).ok = 1) :
    (chSampleExt st).ok = 1 ∧ (sampleExtN (chSampleExt st).state n).ok = 1 ∧
      sampleExtN st (n + 1) =
        { ok := (sampleExtN (chSampleExt st).state n).ok
          vals := .cons (chSampleExt st).val (sampleExtN (chSampleExt st).state n).vals
          state := (sampleExtN (chSampleExt st).state n).state } := by
  have h01 := Refine.Transcript.chSampleExt_ok01 st
  have hs : (chSampleExt st).ok = 1 := by
    rcases h01 with h0 | h1
    · simp [sampleExtN, h0] at hok
    · exact h1
  refine ⟨hs, ?_, by simp [sampleExtN, hs]⟩
  simpa [sampleExtN, hs] using hok

theorem sample_ext_n_obs : ∀ (n : Nat) {st : ChallengerState} {vi vo r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepBytes h st.input vi → RepBytes h st.output vo → byteListLen st.input < 2 ^ 64 →
    Canon n → (sampleExtN st n).ok = 1 →
    ObsFn W "Pcs::sample_ext_n" [vi, vo, natV n] h r h' cs →
    Heap.Extends h h' ∧ ∃ vl vi' vo', r = .tuple [vl, vi', vo'] ∧
      RepExtList h' (sampleExtN st n).vals vl ∧ RepBytes h' (sampleExtN st n).state.input vi' ∧
      RepBytes h' (sampleExtN st n).state.output vo' ∧
      byteListLen (sampleExtN st n).state.input < 2 ^ 64
  | n, st, vi, vo, r, h, h', cs, hi, ho, hl, hc, hok, ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::sample_ext_n».obs ev with
      ⟨m, hn, hr, hm, hh, -⟩ |
      ⟨m1, cs1, c0, c1, c2, i1, o1, m2, cs2, vsub, xrest, i2, o2, m3, g0v, g1v, g2v, m4, cs4, m5,
        cs5, m6, cs6, hne, ese, hsub, erec, hr, hm3, eg0, eg1, eg2, hh, -⟩
    · have hn0 : n = 0 := natCast_inj hc ((canon_iff 0).2 (by decide)) (by simpa [natV] using hn)
      subst hn0 hr hm hh
      refine ⟨ext, _, _, _, rfl, ?_, by simpa [sampleExtN] using hi.mono (Heap.Extends.snoc _ _),
        by simpa [sampleExtN] using ho.mono (Heap.Extends.snoc _ _), by simpa [sampleExtN] using hl⟩
      simp only [sampleExtN]
      unfold RepExtList
      rw [extNodeEnum_eq]
      exact list_nil_snoc _ _ h
    · cases n with
      | zero => exact (hne (by simp [natV])).elim
      | succ k =>
      obtain ⟨okb, okr, hm⟩ := sampleExtN_succ_ok hok
      obtain ⟨x1, hs0, hs1, hs2, i', o', hse, hch⟩ :=
        Refine.Transcript.ch_sample_ext_refines ⟨hi, ho, hl⟩ okb ese.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hse
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hse
      have hv : vsub = natV k := by
        obtain rfl := sub_eval hsub
        simp [natV]
      subst hv
      have hck : Canon k := by unfold Canon at hc ⊢; omega
      obtain ⟨x2, vl, vi', vo', heq, hvals, hin, hout, hlen⟩ :=
        sample_ext_n_obs k hch.1 hch.2.1 hch.2.2 hck okr erec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec eg0
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec eg1
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec eg2
      subst hr hm3 hh
      have hbeta := chSampleExt_val okb
      rw [hm]
      refine ⟨ext, _, _, _, rfl, ?_, hin.mono (Heap.Extends.snoc _ _),
        hout.mono (Heap.Extends.snoc _ _), hlen⟩
      unfold RepExtList at hvals ⊢
      rw [extNodeEnum_eq] at hvals ⊢
      refine list_cons_snoc repExt_mono ⟨?_, ?_⟩ hvals
      · rw [hbeta]
        simp only [extV, natV, castF_glValBytes']
      · rw [hbeta]
        exact ⟨glValBytes_canon _, glValBytes_canon _, glValBytes_canon _⟩

theorem sampleExtN_leaf : SampleExtNLeaf :=
  fun hi ho hl hc hok ob _ => sample_ext_n_obs _ hi ho hl hc hok ob

/-! ## `Pcs::build_height_infos` -/

theorem glTwoAdicGen_lt : ∀ k : Fin 33, glTwoAdicGen k.val < glPrime := by decide

theorem two_adic_gen_obs {k : Nat} (hk : k ≤ 32) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ev : ObsFn W "StarkVerifier::two_adic_gen" [natV k] h r h' cs) :
    h' = h ∧ r = natV (glTwoAdicGen k) ∧ Canon (glTwoAdicGen k) := by
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.FriFold.two_adic_gen_spec hk ev.erase
  exact ⟨rfl, congrArg Value.field (WireBridge.cast_glTwoAdicGen (by omega)).symm,
    (canon_iff _).2 (glTwoAdicGen_lt ⟨k, by omega⟩)⟩

theorem extMul_extOfBase (a : ExtGl) (k : Nat) : extMul a (extOfBase k) = extScale a k :=
  ext_eq_of_toF3 (extMul_ok _ _) (extScale_ok _ _) (by
    rw [WireBridge.toF3_extMul, WireBridge.toF3_extOfBase, WireBridge.toF3_extScale, mul_comm])

theorem build_height_infos_obs : ∀ (hs : NatList) {lb : Nat} {zeta : ExtGl}
    {vh r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepNatList h hs vh → ExtOk zeta → (∀ x ∈ hs.toL, lb ≤ x ∧ x ≤ 32) →
    ObsFn W "Pcs::build_height_infos" [vh, natV lb, extV zeta] h r h' cs →
    Heap.Extends h h' ∧ RepHeightInfoList h' (buildHeightInfos hs lb zeta) r
  | hs, lb, zeta, vh, r, h, h', cs, hr, hz, hhs, ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::build_height_infos».obs ev with
      ⟨ld, rfl, rfl, -⟩ |
      ⟨xh, xrest, vzn, m1, cs1, vg1, m2, cs2, vsub, vg2, m3, cs3, vrec, m4, cs4, ld, hsub, eg1, em,
        eg2, hr', hh, erec, -⟩
    · rcases natList_inv hr ld with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · exact ⟨ext, by simpa [buildHeightInfos] using heightInfoList_store_nil h⟩
      · simp at he
    · rcases natList_inv hr ld with ⟨-, he⟩ | ⟨x, xs, q, rfl, he, hcx, hxs⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hlb, hx32⟩ := hhs x (by simp [NatList.toL])
      have hv : vsub = natV (x - lb) := by
        obtain rfl := sub_eval hsub
        simp [natV, Nat.cast_sub hlb]
      subst hv
      obtain ⟨rfl, rfl, -⟩ := two_adic_gen_obs (by omega) eg1
      have e : (Value.tuple [natV (glTwoAdicGen (x - lb)), .field 0, .field 0] : SourceValue F) =
          extV (extOfBase (glTwoAdicGen (x - lb))) := by
        simp [extV, extOfBase, natV]
      rw [e] at em
      obtain ⟨rfl, hzn, hznok⟩ := eg3_mul_refines em.erase
      obtain ⟨rfl, rfl, hgc⟩ := two_adic_gen_obs hx32 eg2
      obtain ⟨x1, hrec⟩ := build_height_infos_obs xs hxs hz
        (fun y hy => hhs y (by simp [NatList.toL, hy])) erec
      subst hr' hh
      refine ⟨ext, ?_⟩
      simp only [buildHeightInfos]
      refine heightInfoList_store_cons ⟨?_, hcx, ?_, hgc⟩ hrec
      · rw [hzn, extMul_extOfBase]
      · exact extScale_ok _ _

theorem buildHeightInfos_leaf : BuildHeightInfosLeaf :=
  fun hr _ hz hhs ob _ => build_height_infos_obs _ hr hz hhs ob

end Refine.Pcs
