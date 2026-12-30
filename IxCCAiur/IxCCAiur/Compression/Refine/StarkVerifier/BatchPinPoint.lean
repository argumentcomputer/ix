import IxCCAiur.Compression.Refine.StarkVerifier.BatchShardLeaf
import IxCCAiur.Compression.Refine.StarkVerifier.OodArith
import IxCCAiur.Compression.Refine.Pcs.OpenTensor
import IxCCAiur.Compression.Refine.Pcs.OpenHeights
import IxCCAiur.Compression.Refine.Pcs.OpenLib

/-! # The pinning point and the claimed values at `z₀` (`Refine.StarkVerifier.BatchPinPoint`)

* `split_pins_refines`: `StarkVerifier::split_pins(acirc, aprep, pins)` is `splitPins`: each
  active circuit's claimed row splits into its main values (the row without its first
  `prepWidth` values) and, for a circuit with a fixed trace, its fixed values (the first
  `prepWidth`). The deployed `Lists::drop` and `take_ext_list` have derivations only when the
  row is long enough, where they agree with the mirror's lenient `extGlListDrop`/`takeExtList`.
* `pinning_heights_ok_refines`: `StarkVerifier::pinning_heights_ok(z₀, lds, log_blowup)` is
  `pinningHeightsOk`: for every height `k`, `z₀^(2^k) ≠ 1` and `(z₀/7)^(2^(k + log_blowup)) ≠ 1`
  (`2635249152773512046 = 7⁻¹ = glCosetShiftInv`).
* `pinning_point_ok_refines`: `StarkVerifier::pinning_point_ok(z₀, log_degrees, log_blowup)` is
  `pinningPointOk`. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Aiur.Library.List (RepList)

/-! ## Mirror lists -/

theorem sysCircuits_toL_cons {C : SysCircuitList} {x : SysCircuit} {xs : List SysCircuit}
    (e : C.toL = x :: xs) : ∃ Cr, C = .cons x Cr ∧ Cr.toL = xs := by
  cases C with
  | nil => simp [SysCircuitList.toL] at e
  | cons y Cr =>
    simp only [SysCircuitList.toL, List.cons.injEq] at e
    exact ⟨Cr, by rw [e.1], e.2⟩

theorem sysCircuits_toL_nil {C : SysCircuitList} (e : C.toL = []) : C = .nil := by
  cases C with
  | nil => rfl
  | cons _ _ => simp [SysCircuitList.toL] at e

theorem optIdxs_toL_cons {I : OptIdxList} {x : OptIdx} {xs : List OptIdx}
    (e : I.toL = x :: xs) : ∃ Ir, I = .cons x Ir ∧ Ir.toL = xs := by
  cases I with
  | nil => simp [OptIdxList.toL] at e
  | cons y Ir =>
    simp only [OptIdxList.toL, List.cons.injEq] at e
    exact ⟨Ir, by rw [e.1], e.2⟩

theorem extGlListDrop_toL : ∀ (n : Nat) (xs : ExtGlList),
    (extGlListDrop n xs).toL = xs.toL.drop n
  | 0, xs => by simp [extGlListDrop]
  | n + 1, .nil => by simp [extGlListDrop, ExtGlList.toL]
  | n + 1, .cons x xs => by simp [extGlListDrop, ExtGlList.toL, extGlListDrop_toL n xs]

/-! ## `split_pins` -/

theorem dropName_eq :
    MultiStarkSource.Aggregate.Obs.Names.«Lists::drop<[Field; 3]>» =
      (Aiur.Generic.Instance.mk "Lists::drop" [Refine.extTy]).symbol := by
  decide +kernel

/-- **`StarkVerifier::split_pins(acirc, aprep, pins)`** is `splitPins`: the mirror accepts and
the two results hold its main and fixed values. -/
theorem split_pins_refines : ∀ (C : SysCircuitList) {I : OptIdxList} {P : ExtGlListList}
    {cv iv pv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Refine.RepSysCircuitList h C cv → Refine.RepOptIdxList h I iv →
    Refine.RepExtListList h P pv →
    ObsFn W "StarkVerifier::split_pins" [cv, iv, pv] h r h' cs →
    Heap.Extends h h' ∧ (splitPins C I P).ok = 1 ∧
      ∃ mv fv, r = .tuple [mv, fv] ∧ Refine.RepExtListList h' (splitPins C I P).mains mv ∧
        Refine.RepExtListList h' (splitPins C I P).fixeds fv
  | C, I, P, cv, iv, pv, r, h, h', cs, hC, hI, hP, ob => by
    have ext := ob.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::split_pins».obs ob with
      ⟨m1, m2, ld, hr, hm1, hm2, hh, -⟩ |
      ⟨crest, prest, row, rows, m1, cs1, mains, fixeds, _, _, _, _, _, _, _, pw, _, _, m2,
        ldC, ldI, ldP, erec, hr, hm2, hh, -⟩ |
      ⟨crest, prest, row, rows, m1, cs1, mains, fixeds, _, _, _, _, _, _, _, pw, _, _, _, m2,
        vdrop, m3, cs2, m4, vtake, m5, cs3, ldC, ldI, ldP, erec, hr, hm2, edrop, hm4, etake, hh,
        -⟩
    · rw [← Refine.sysCircuitNodeEnum_eq] at ld
      have e := sysCircuits_toL_nil (repList_nil hC ld)
      subst e hh hm2 hm1 hr
      refine ⟨ext, by simp [splitPins], _, _, rfl, ?_, ?_⟩
      · exact Refine.repExtListList_mono (Heap.Extends.snoc _ _)
          (Refine.Pcs.extListList_store_nil h)
      · exact Refine.Pcs.extListList_store_nil _
    · rw [← Refine.sysCircuitNodeEnum_eq] at ldC
      rw [← Refine.optIdxNodeEnum_eq] at ldI
      obtain ⟨c, cs', eC, hc, hCr⟩ := repList_cons hC ldC
      obtain ⟨o, os, eI, ho, hIr⟩ := repList_cons hI ldI
      rcases Refine.Pcs.extListList_inv hP ldP with ⟨-, he⟩ | ⟨rw', rws, wv, q, rfl, he, hrow, hPr⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      have hrow' : Refine.RepExtList h rw' row := by rw [he.1]; exact hrow
      have hPr' : Refine.RepExtListList h rws rows := by rw [he.2]; exact hPr
      obtain ⟨Cr, rfl, eCr⟩ := sysCircuits_toL_cons eC
      obtain ⟨Ir, rfl, eIr⟩ := optIdxs_toL_cons eI
      have ho' : o = .noIdx := by
        cases o with
        | noIdx => rfl
        | someIdx _ => simp [Refine.RepOptIdx, Refine.optIdxV] at ho
      subst ho'
      have hCr' : Refine.RepSysCircuitList h Cr crest := by
        show RepList _ _ _ Cr.toL _; rw [eCr]; exact hCr
      have hIr' : Refine.RepOptIdxList h Ir prest := by
        show RepList _ _ _ Ir.toL _; rw [eIr]; exact hIr
      obtain ⟨x1, hok, mv, fv, hr', hm, hf⟩ := split_pins_refines Cr hCr' hIr' hPr' erec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr'
      obtain ⟨e1, e2⟩ := hr'
      rw [← e1] at hm
      rw [← e2] at hf
      have x2 : Heap.Extends m1 h' := by rw [hh, hm2]; exact Heap.Extends.snoc _ _
      have hmains := Refine.Pcs.extListList_store_cons (Refine.repExtList_mono x1 hrow') hm
      subst hr hh hm2
      refine ⟨x1.trans x2, by simpa [splitPins] using hok, _, _, rfl, ?_, ?_⟩
      · simpa [splitPins] using hmains
      · simpa [splitPins] using Refine.repExtListList_mono x2 hf
    · rw [← Refine.sysCircuitNodeEnum_eq] at ldC
      rw [← Refine.optIdxNodeEnum_eq] at ldI
      obtain ⟨c, cs', eC, hc, hCr⟩ := repList_cons hC ldC
      obtain ⟨o, os, eI, ho, hIr⟩ := repList_cons hI ldI
      rcases Refine.Pcs.extListList_inv hP ldP with ⟨-, he⟩ | ⟨rw', rws, wv, q, rfl, he, hrow, hPr⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      have hrow' : Refine.RepExtList h rw' row := by rw [he.1]; exact hrow
      have hPr' : Refine.RepExtListList h rws rows := by rw [he.2]; exact hPr
      obtain ⟨Cr, rfl, eCr⟩ := sysCircuits_toL_cons eC
      obtain ⟨Ir, rfl, eIr⟩ := optIdxs_toL_cons eI
      have ho' : ∃ j, o = .someIdx j := by
        cases o with
        | noIdx => simp [Refine.RepOptIdx, Refine.optIdxV] at ho
        | someIdx j => exact ⟨j, rfl⟩
      obtain ⟨j, rfl⟩ := ho'
      obtain ⟨_, _, _, hcv, -, -, -, hcan⟩ := hc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hcv
      obtain ⟨-, -, -, -, -, -, -, rfl, -, -⟩ := hcv
      have hpw : Canon c.prepWidth := hcan.2.2.2.2.1
      have hCr' : Refine.RepSysCircuitList h Cr crest := by
        show RepList _ _ _ Cr.toL _; rw [eCr]; exact hCr
      have hIr' : Refine.RepOptIdxList h Ir prest := by
        show RepList _ _ _ Ir.toL _; rw [eIr]; exact hIr
      obtain ⟨x1, hok, mv, fv, hr', hm, hf⟩ := split_pins_refines Cr hCr' hIr' hPr' erec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr'
      obtain ⟨e1, e2⟩ := hr'
      rw [← e1] at hm
      rw [← e2] at hf
      -- `Lists::drop(row, pw)`
      rw [dropName_eq] at edrop
      obtain ⟨-, hdrop, hm31⟩ := Refine.Pcs.drop_spec (t := Refine.extTy) (R := Refine.RepExt)
        c.prepWidth (Refine.Pcs.val_natCast hpw) edrop (Refine.repExtList_mono x1 hrow')
      rw [Refine.Pcs.val_natCast hpw] at hdrop
      rw [hm31] at hm2 hr
      have hdrop' : Refine.RepExtList m1 (extGlListDrop c.prepWidth rw') vdrop := by
        show RepList _ _ _ (extGlListDrop c.prepWidth rw').toL _
        rw [extGlListDrop_toL]
        exact hdrop
      have x2 : Heap.Extends m1 m2 := by rw [hm2]; exact Heap.Extends.snoc _ _
      have hmains := Refine.Pcs.extListList_store_cons hdrop' hm
      rw [← hm2] at hmains
      -- `take_ext_list(row, pw)`
      obtain ⟨x3, htake⟩ := Refine.Pcs.take_ext_list_obs c.prepWidth hpw
        (Refine.repExtList_mono (x1.trans x2) hrow') etake
      have x4 : Heap.Extends m5 h' := by rw [hh, hm4]; exact Heap.Extends.snoc _ _
      have hfixeds := Refine.Pcs.extListList_store_cons htake
        (Refine.repExtListList_mono (x2.trans x3) hf)
      rw [← hm4, ← hh] at hfixeds
      subst hr
      refine ⟨((x1.trans x2).trans x3).trans x4, by simpa [splitPins] using hok, _, _, rfl, ?_, ?_⟩
      · simpa [splitPins] using Refine.repExtListList_mono (x3.trans x4) hmains
      · simpa [splitPins] using hfixeds

/-! ## `pinning_heights_ok` -/

theorem glCosetShiftInv_eq : glCosetShiftInv = 2635249152773512046 := by decide

/-- Two canonical extension elements with the same field image are equal. -/
theorem ext_eq_of_toF3 {a b : ExtGl} (ha : ExtOk a) (hb : ExtOk b)
    (e : WireBridge.toF3 a = WireBridge.toF3 b) : a = b := by
  have h1 := (CompressWrapSpec.extEq_eq_one_iff a b).1 ((WireBridge.toF3_eq_iff a b).1 e)
  obtain ⟨a0, a1, a2⟩ := ha
  obtain ⟨b0, b1, b2⟩ := hb
  have hp : glPrime = p := rfl
  rw [hp] at h1
  unfold Canon at a0 a1 a2 b0 b1 b2
  rw [Nat.mod_eq_of_lt a0, Nat.mod_eq_of_lt b0, Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt b1,
    Nat.mod_eq_of_lt a2, Nat.mod_eq_of_lt b2] at h1
  obtain ⟨e0, e1, e2⟩ := h1
  cases a; cases b
  simp_all

/-- Multiplying by the base element `c` is scaling by `c`. -/
theorem extMul_base (z : ExtGl) (c : Nat) :
    extMul z { c0 := c, c1 := 0, c2 := 0 } = extScale z c := by
  apply ext_eq_of_toF3 (Refine.Pcs.extMul_ok _ _) (Refine.Pcs.extScale_ok _ _)
  rw [WireBridge.toF3_extMul, WireBridge.toF3_extScale]
  ext <;> simp [WireBridge.toF3, Cryptix.CertiFRI.P3.Fp3Model.embed] <;> ring

theorem lit_extV :
    (Value.tuple [.field 2635249152773512046, .field 0, .field 0] : SourceValue F) =
      extV { c0 := 2635249152773512046, c1 := 0, c2 := 0 } := by
  simp [extV, natV]

theorem extEq_zero_of {a b : ExtGl} {v : SourceValue F} (hv : v = natV (extEq a b))
    (h0 : v = .field 0) : extEq a b = 0 := by
  rcases WireBridge.extEq_zero_or_one a b with e | e
  · exact e
  · rw [hv, e] at h0
    simp [natV] at h0

/-- **`StarkVerifier::pinning_heights_ok(z₀, lds, log_blowup)`** is `pinningHeightsOk`, on
heights whose sums with the log blowup are below `2^32`; the heap is unchanged. -/
theorem pinning_heights_ok_refines (lb : Nat) : ∀ (lds : NatList) {z0 : ExtGl}
    {zv lv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Refine.RepExt h z0 zv → RepNatList h lds lv → (∀ k ∈ lds.toL, k + lb < 2 ^ 32) →
    ObsFn W "StarkVerifier::pinning_heights_ok" [zv, lv, natV lb] h r h' cs →
    h' = h ∧ r = .field 1 ∧ pinningHeightsOk z0 lds lb = 1
  | lds, z0, zv, lv, r, h, h', cs, hz, hl, hsmall, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::pinning_heights_ok».obs ob with
      ⟨ld, rfl, rfl, -⟩ |
      ⟨xk, xrest, v1, m1, cs1, v2, m2, cs2, v3, m3, cs3, v4, m4, cs4, v5, m5, cs5, vadd, cs6,
        ld, e1, e2, h2, e3, eadd, e4, e5, h5, erec, -⟩
    · rcases Refine.Pcs.natList_inv hl ld with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · exact ⟨rfl, rfl, by simp [pinningHeightsOk]⟩
      · simp at he
    · rcases Refine.Pcs.natList_inv hl ld with ⟨-, he⟩ | ⟨k, ks, q, rfl, he, hk, hks⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      have hsk : k + lb < 2 ^ 32 := hsmall k (by simp [NatList.toL])
      -- `z₀^(2^k)`
      obtain ⟨rfl, hp1⟩ := ext_exp_pow2_obs k hk hz e1
      obtain ⟨rfl, hv1⟩ := ext_is_one_refines hp1 e2.erase
      have hq1 := extEq_zero_of hv1 h2
      -- `z₀ · 7⁻¹`
      obtain ⟨rfl, hzok⟩ := hz
      rw [lit_extV] at e3
      obtain ⟨rfl, hu⟩ := Refine.Pcs.eg3_mul_refines e3.erase
      rw [extMul_base, ← glCosetShiftInv_eq] at hu
      -- `k + log_blowup`
      have hadd := Refine.Pcs.add_eval eadd
      rw [← Refine.Pcs.natV_add] at hadd
      subst hadd
      obtain ⟨rfl, hp2⟩ := ext_exp_pow2_obs (k + lb) (canon_lt (by omega)) hu e4
      obtain ⟨rfl, hv2⟩ := ext_is_one_refines hp2 e5.erase
      have hq2 := extEq_zero_of hv2 h5
      obtain ⟨rfl, rfl, hrec⟩ := pinning_heights_ok_refines lb ks ⟨rfl, hzok⟩ hks
        (fun k' hm => hsmall k' (by simp [NatList.toL, hm])) erec
      exact ⟨rfl, rfl, by simp [pinningHeightsOk, hq1, hq2, hrec]⟩

/-! ## `pinning_point_ok` -/

theorem mem_insertHeightDesc : ∀ (hs : NatList) (lh k : Nat),
    k ∈ (insertHeightDesc hs lh).toL → k ∈ hs.toL ∨ k = lh
  | .nil, lh, k, hm => by simp [insertHeightDesc, NatList.toL] at hm; exact .inr hm
  | .cons x rest, lh, k, hm => by
    simp only [insertHeightDesc] at hm
    split at hm
    · exact .inl hm
    · split at hm
      · simp only [NatList.toL, List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact .inr rfl
        · exact .inl (by simpa [NatList.toL] using hm)
      · simp only [NatList.toL, List.mem_cons] at hm ⊢
        rcases hm with rfl | hm
        · exact .inl (.inl rfl)
        · rcases mem_insertHeightDesc rest lh k hm with h | h
          · exact .inl (.inr h)
          · exact .inr h

theorem mem_collectHeightsDesc : ∀ (lds : NatList) (lb : Nat) (acc : NatList) (k : Nat),
    k ∈ (collectHeightsDesc lds lb acc).toL → k ∈ acc.toL ∨ ∃ d ∈ lds.toL, k = d + lb
  | .nil, lb, acc, k, hm => .inl (by simpa [collectHeightsDesc] using hm)
  | .cons d rest, lb, acc, k, hm => by
    simp only [collectHeightsDesc] at hm
    rcases mem_collectHeightsDesc rest lb _ k hm with h | ⟨d', hd, rfl⟩
    · rcases mem_insertHeightDesc acc (d + lb) k h with h | rfl
      · exact .inl h
      · exact .inr ⟨d, by simp [NatList.toL], rfl⟩
    · exact .inr ⟨d', by simp [NatList.toL, hd], rfl⟩

/-- **`StarkVerifier::pinning_point_ok(z₀, log_degrees, log_blowup)`** is `pinningPointOk`, for
a log blowup below `2^16` and byte log degrees. -/
theorem pinning_point_ok_refines {z0 : ExtGl} {lds : NatList} {lb : Nat}
    {zv lv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hz : Refine.RepExt h z0 zv) (hl : Refine.Pcs.RepU8List h lds lv) (hlb : lb < 2 ^ 16)
    (ob : ObsFn W "StarkVerifier::pinning_point_ok" [zv, lv, natV lb] h r h' cs) :
    Heap.Extends h h' ∧ r = .field 1 ∧ pinningPointOk z0 lds lb = 1 := by
  have ext := ob.heap_extends
  obtain ⟨v1, m1, cs1, cs2, v2, m2, cs3, m3, e1, h1, hm3, e2, e3, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::pinning_point_ok».obs ob
  obtain ⟨x1, hv1⟩ := ext_is_zero_refines hz e1
  have hz0 : extIsZero z0 = 0 := by
    rcases WireBridge.extIsZero_zero_or_one z0 with e | e
    · exact e
    · rw [hv1, e] at h1; simp [natV] at h1
  subst hm3
  rw [show (Value.field 0 : SourceValue F) = natV 0 by simp [natV]] at e2
  obtain ⟨x2, hhs⟩ := Refine.Pcs.collect_heights_desc_obs 0 (by norm_num) lds
    (Refine.Pcs.repU8List_mono (x1.trans (Heap.Extends.snoc _ _)) hl)
    (Refine.Pcs.natList_store_nil m1) e2
  have hsmall : ∀ k ∈ (collectHeightsDesc lds 0 .nil).toL, k + lb < 2 ^ 32 := by
    intro k hm
    rcases mem_collectHeightsDesc lds 0 .nil k hm with h | ⟨d, hd, hk⟩
    · simp [NatList.toL] at h
    · have := hl.2 d hd
      rw [hk]
      omega
  obtain ⟨-, rfl, hok⟩ := pinning_heights_ok_refines lb _
    (Refine.repExt_mono (x1.trans ((Heap.Extends.snoc _ _).trans x2)) hz) hhs hsmall e3
  exact ⟨ext, rfl, by simp [pinningPointOk, hz0, hok]⟩

end Refine.StarkVerifier
