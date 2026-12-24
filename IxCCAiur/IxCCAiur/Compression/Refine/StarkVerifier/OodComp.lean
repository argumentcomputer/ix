import IxCCAiur.Compression.Refine.StarkVerifier.OodLogup
import IxCCAiur.Compression.Refine.StarkVerifier.OodRows

/-! # The composition polynomial at the out-of-domain point (`Refine.StarkVerifier`)

`StarkVerifier::ood_composition` folds a circuit's constraint roots (`fold_roots`) and then its
lookup constraints (`logup_steps_fold`, or, for a circuit without lookups, the three
coordinates of the accumulator's step and its last-row term) with `α`
(`ood_composition_refines`, the mirror's `oodComposition` at fuel `nodeCount + 1`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

theorem proj0 {x : ExtGl} {v : SourceValue F} (e : projectValue (extV x) 0 = .ok v) :
    v = natV x.c0 :=
  (Except.ok.inj ((projectValue_extV x).1.symm.trans e)).symm

theorem proj1 {x : ExtGl} {v : SourceValue F} (e : projectValue (extV x) 1 = .ok v) :
    v = natV x.c1 :=
  (Except.ok.inj ((projectValue_extV x).2.1.symm.trans e)).symm

theorem proj2 {x : ExtGl} {v : SourceValue F} (e : projectValue (extV x) 2 = .ok v) :
    v = natV x.c2 :=
  (Except.ok.inj ((projectValue_extV x).2.2.symm.trans e)).symm

/-- **`StarkVerifier::ood_composition`** is `oodComposition` on a well-formed circuit. -/
theorem ood_composition_refines {h h' : Heap F} {c : SysCircuit} (hw : CircuitWf c)
    {ctx : EvalCtx} {lch fch accp naccp alpha : ExtGl} {inorm : Nat}
    {vn vz vlks vm vmn vp vpn vs2 vs2n vpub vf vl vt r : SourceValue F}
    (hn : RepSysNodeList h c.nodes vn) (hz : RepNatList h c.zeros vz)
    (hl : RepSysLookupList h c.lookups vlks)
    (hc : RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt])
    (hfch : ExtOk fch) (halpha : ExtOk alpha)
    (ev : EvalFn W "StarkVerifier::ood_composition"
      [vn, vz, vlks, natV c.lookupGroupSize, vm, vmn, vp, vpn, vs2, vs2n, vpub, extV lch, extV fch,
        extV accp, extV naccp, vf, vl, vt, extV alpha, natV inorm] h r h') :
    h' = h ∧ RepExt h (oodComposition c.nodes c.nodeCount c.zeros c.lookups c.lookupGroupSize ctx
      lch fch accp naccp alpha inorm) r := by
  obtain ⟨hnc, hns, hlc, hk1, hk8, -⟩ := hw
  have hfuel : sysNodeListLen c.nodes ≤ c.nodeCount + 1 := by omega
  have hc' := hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, he, hm, hmn, hp, hpn, hs2, hs2n, hpub, hf, hlr, ht⟩ := hc'
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨rfl, -⟩ := hlr
  obtain ⟨_, ob⟩ := ev.observe
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::ood_composition».obs ob with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12, B13, B14, B15, B16, B17, B18, B19, B20, B21, B22, B23, B24, B25, B26, B27, B28, B29, B30, B31, B32, B33, B34, B35, B36, B37⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12, B13, B14, B15, B16, B17, B18, B19, B20, B21, B22, B23, B24, B25⟩
  all_goals
    rw [← extV_zero] at B0
    obtain ⟨rfl, hbase⟩ := fold_roots_obs hns hfuel c.zeros (acc := extZero)
      ⟨rfl, Refine.Pcs.extZero_ok⟩ ⟨rfl, halpha⟩ hz hn hc B0
    obtain ⟨rfl, hbok⟩ := hbase
    obtain rfl := proj0 B1
    obtain rfl := proj1 B2
    obtain rfl := proj2 B3
    obtain rfl := proj0 B4
    obtain rfl := proj1 B5
    obtain rfl := proj2 B6
    obtain rfl := proj0 B7
    obtain rfl := proj1 B8
    obtain rfl := proj2 B9
    obtain rfl := proj0 B10
    obtain rfl := proj1 B11
    obtain rfl := proj2 B12
    simp only [← extV_ofBase] at B13 B14 B16 B17 B19 B20
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines B13.erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines B14.erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines B15.erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines B16.erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines B17.erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines B18.erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines B19.erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines B20.erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines B21.erase
  · -- no lookups
    rcases repList_load_inv hl B22 with ⟨hnil, -⟩ | ⟨_, _, _, _, _, he, _, _⟩
    · have hnl := SysLookupList.toL_eq_nil hnil
      rw [field_zero_natV] at B23 B24
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines hs2n (canon_lt (by norm_num)) B23
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines hs2 (canon_lt (by norm_num)) B24
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines B25.erase
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines B26.erase
      obtain ⟨rfl, ⟨rfl, -⟩⟩ := ood_fold_refines B27.erase
      rw [field_one_natV] at B28 B29
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines hs2n (canon_lt (by norm_num)) B28
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines hs2 (canon_lt (by norm_num)) B29
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines B30.erase
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines B31.erase
      obtain ⟨rfl, ⟨rfl, -⟩⟩ := ood_fold_refines B32.erase
      rw [field_two_natV] at B33 B34
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines hs2n (canon_lt (by norm_num)) B33
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines hs2 (canon_lt (by norm_num)) B34
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines B35.erase
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines B36.erase
      obtain ⟨rfl, hfin⟩ := ood_fold_refines B37.erase
      refine ⟨rfl, ?_⟩
      simp only [oodComposition, hnl]
      exact hfin
    · exact absurd he nil_ne_cons
  · -- lookups
    rcases repList_load_inv hl B22 with ⟨-, he⟩ | ⟨lk, ls', _, _, hxs, -, -, -⟩
    · exact absurd he cons_ne_nil
    obtain ⟨rest, hrest, -⟩ := SysLookupList.toL_eq_cons hxs
    obtain ⟨rfl, rfl⟩ := length_lookups_refines hl B23
    simp only [← extV_ofBase, ← extV_one, ← extV_zero] at B24
    rw [field_zero_natV] at B24
    obtain ⟨g0, g1, g2⟩ := hfch
    obtain ⟨rfl, hfin⟩ := logup_steps_fold_obs (inj := ⟨_, _, _⟩) (bv := ⟨_, _, _⟩)
      (gv := ⟨extOfBase fch.c0, extOfBase fch.c1, extOfBase fch.c2⟩) hns hfuel hn hc
      (lcount := sysLookupListLen c.lookups) hlc hk1 hk8
      ⟨extOfBase_ok g0, extOfBase_ok g1, extOfBase_ok g2⟩ c.lookups
      hbok hl (Nat.zero_add _) le_rfl hk1 le_rfl B24
    refine ⟨rfl, ?_⟩
    rw [hrest] at hfin
    simp only [oodComposition, hrest]
    exact hfin

end Refine.StarkVerifier
