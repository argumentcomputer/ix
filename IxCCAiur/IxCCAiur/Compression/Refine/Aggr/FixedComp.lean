import IxCCAiur.Compression.Refine.Aggr.FixedEval
import IxCCAiur.Compression.Refine.Aggr.FixedRoots
import IxCCAiur.Compression.Refine.StarkVerifier.OodComp

/-! # Fixed-key composition polynomial

The root fold starts at the circuit's checked slice. The canonical lookup
count determines whether the verifier folds the three accumulator
coordinates directly or calls the lookup loop.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let names := ["FixedIxvmKey::ood_composition_fixed"]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => names.contains f.name
  unless selected.length == names.length do throwError "missing fixed composition function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedComp.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] } [] .anonymous
  let _ : Target MultiStark.F := extTarget names
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  let run := ObsExt.run nt src (names.contains ·)
  unless run.derived.size == names.length do throwError "missing fixed composition paths"
  let paths := (adapt (extText names run) names).replace
    "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedComp."
  let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
    "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
  let paths := paths.replace "Refine.Aggr.FixedComp.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
  elabText "fixed composition paths" paths

namespace Refine.Aggr.FixedComp

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure Refine.StarkVerifier
open MultiStarkSource.Transfer MultiStarkSource.Aggregate.Obs.Names
open FixedDispatch (matchesFunction lookup_of_match)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def helpers := [«Lists::lookup<[Field; 3]>», "Pcs::eg3_add", "Pcs::eg3_sub",
  "Pcs::eg3_mul", "StarkVerifier::ood_fold"]

def check (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::ood_composition_fixed" Code.FixedIxvmKey.ood_composition_fixed &&
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers) &&
  FixedRoots.check s && FixedEval.check s

private theorem transfer {s : Source F} {name : String} {args : List (SourceValue F)}
    {h t : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ok : sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers) = true)
    (ob : ObsFn s.world name args h r t cs) (mem : name ∈ helpers) :
    ObsFn MultiStarkSource.Aggregate.W name args h r t cs :=
  obs_of_sharedCalls ok (List.mem_append_left _ mem) ob

/-- The observed lookup loop, supplied by the fixed LogUp refinement. -/
abbrev Steps (s : Source F) : Prop :=
  ∀ {base start fuel lcount k : Nat} {ns : SysNodeList} {ctx : EvalCtx}
    {alpha : ExtGl} {inj bv gv : ExtTriple} {h : Heap F}
    {vm vmn vp vpn vs2 vs2n vpub vf vl vt : SourceValue F}
    (_ : FixedNode.Reads s base ns)
    (_ : sysNodeListLen ns ≤ fuel)
    (_ : RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt])
    (_ : lcount < 2 ^ 16) (_ : 1 ≤ k) (_ : k ≤ 8) (_ : TripOk gv)
    (lks : SysLookupList) {acc : ExtGl} {j g rem : Nat} {p0 p1 p2 r0 r1 r2 : ExtGl}
    {r : SourceValue F} {h' : Heap F} {cs : List (Call F)}
    (_ : ExtOk acc) (_ : FixedRoots.Lookups s (start + j) lks)
    (_ : vkLookupsCovered lks (sysNodeListLen ns) = true)
    (_ : j + sysLookupListLen lks = lcount) (_ : g ≤ j) (_ : 1 ≤ rem) (_ : rem ≤ k)
    (_ : ObsFn s.world "FixedIxvmKey::logup_steps_fold_fixed"
      [extV acc, extV alpha, natV start, natV j, natV lcount, natV g, natV rem, natV k,
        extV p0, extV p1, extV p2, extV r0, extV r1, extV r2,
        extV inj.e0, extV inj.e1, extV inj.e2, extV bv.e0, extV bv.e1, extV bv.e2,
        extV gv.e0, extV gv.e1, extV gv.e2, natV base, vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
      h r h' cs),
    h' = h ∧ Refine.RepExt h (logupStepsFold acc alpha lks j lcount g rem k ⟨p0, p1, p2⟩
      ⟨r0, r1, r2⟩ inj bv gv ns ctx fuel) r

/-- Evaluate one circuit's composition polynomial using the rows and ranges
authenticated by the prepared circuit, node and identifier maps. -/
theorem result {s : Source F} (ok : check s = true) (steps : Steps s)
    {h h' : Heap F} {cs : List (Call F)} {c : SysCircuit} {row : Array Nat}
    (nodes : FixedNode.Facts s row c) (roots : FixedRoots.Facts s row c) (hw : CircuitWf c)
    {ctx : EvalCtx} {lch fch accp naccp alpha : ExtGl} {inorm : Nat}
    {vm vmn vp vpn vs2 vs2n vpub vf vl vt r : SourceValue F}
    (hc : RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt])
    (hfch : ExtOk fch) (halpha : ExtOk alpha)
    (ob : ObsFn s.world "FixedIxvmKey::ood_composition_fixed"
      [natV (row.getD 0 0), natV (row.getD 2 0), natV (natListLen c.zeros),
        natV (row.getD 5 0), natV (sysLookupListLen c.lookups), natV c.lookupGroupSize,
        vm, vmn, vp, vpn, vs2, vs2n, vpub, extV lch, extV fch,
        extV accp, extV naccp, vf, vl, vt, extV alpha, natV inorm] h r h' cs) :
    h' = h ∧ Refine.RepExt h (oodComposition c.nodes c.nodeCount c.zeros c.lookups c.lookupGroupSize ctx
      lch fch accp naccp alpha inorm) r := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨code, shared⟩, fold⟩, ev⟩ := ok
  have eval : FixedRoots.Eval s (row.getD 0 0) c.nodes :=
    fun {ctx vctx} i {f r h t cs} hi hf hc o => FixedEval.result ev nodes.reads i hi hf hc o
  obtain ⟨hnc, _, hlc, hk1, hk8, -⟩ := hw
  have hfuel : sysNodeListLen c.nodes ≤ c.nodeCount + 1 := by omega
  have hz := nodes.zeros
  have valid := nodes.lookups
  rw [hnc] at hz valid
  have hc' := hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, he, hm, hmn, hp, hpn, hs2, hs2n, hpub, hf, hlr, ht⟩ := hc'
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨rfl, -⟩ := hlr
  rcases Paths.«FixedIxvmKey::ood_composition_fixed».obs (lookup_of_match code) ob with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12, B13, B14, B15, B16, B17, B18, B19, B20, B21, B22, B23, B24, B25, B26, B27, B28, B29, B30, B31, B32, B33, B34, B35, B36, B37, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      B0, B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12, B13, B14, B15, B16, B17, B18, B19, B20, B21, B22, B23, -⟩
  all_goals
    rw [← extV_zero] at B0
    obtain ⟨rfl, hbase⟩ := FixedRoots.result (acc := extZero) fold eval hfuel roots.zeros hz
      ⟨rfl, Refine.Pcs.extZero_ok⟩ ⟨rfl, halpha⟩ hc B0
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
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (transfer shared B13 (by decide +kernel)).erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines (transfer shared B14 (by decide +kernel)).erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines (transfer shared B15 (by decide +kernel)).erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (transfer shared B16 (by decide +kernel)).erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines (transfer shared B17 (by decide +kernel)).erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines (transfer shared B18 (by decide +kernel)).erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (transfer shared B19 (by decide +kernel)).erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines (transfer shared B20 (by decide +kernel)).erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines (transfer shared B21 (by decide +kernel)).erase
  · have hnl : c.lookups = .nil := by
      cases e : c.lookups with
      | nil => rfl
      | cons lk rest =>
        have small := FixedRoots.lookup_count roots.lookups
        rw [e, sysLookupListLen, Nat.add_comm 1] at small B22
        exact absurd B22 (SysDes.natV_succ_ne_zero small)
    rw [field_zero_natV] at B23 B24
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines hs2n (canon_lt (by norm_num)) (transfer shared B23 (by decide +kernel))
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines hs2 (canon_lt (by norm_num)) (transfer shared B24 (by decide +kernel))
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (transfer shared B25 (by decide +kernel)).erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines (transfer shared B26 (by decide +kernel)).erase
    obtain ⟨rfl, ⟨rfl, -⟩⟩ := ood_fold_refines (transfer shared B27 (by decide +kernel)).erase
    rw [field_one_natV] at B28 B29
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines hs2n (canon_lt (by norm_num)) (transfer shared B28 (by decide +kernel))
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines hs2 (canon_lt (by norm_num)) (transfer shared B29 (by decide +kernel))
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (transfer shared B30 (by decide +kernel)).erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines (transfer shared B31 (by decide +kernel)).erase
    obtain ⟨rfl, ⟨rfl, -⟩⟩ := ood_fold_refines (transfer shared B32 (by decide +kernel)).erase
    rw [field_two_natV] at B33 B34
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines hs2n (canon_lt (by norm_num)) (transfer shared B33 (by decide +kernel))
    obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines hs2 (canon_lt (by norm_num)) (transfer shared B34 (by decide +kernel))
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (transfer shared B35 (by decide +kernel)).erase
    obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines (transfer shared B36 (by decide +kernel)).erase
    obtain ⟨rfl, hfin⟩ := ood_fold_refines (transfer shared B37 (by decide +kernel)).erase
    refine ⟨rfl, ?_⟩
    simp only [oodComposition, hnl]
    exact hfin
  · have hne : c.lookups ≠ .nil := by
      intro e
      rw [e, sysLookupListLen] at B22
      exact B22 natV_zero
    simp only [← extV_ofBase, ← extV_one, ← extV_zero] at B23
    rw [field_zero_natV] at B23
    obtain ⟨g0, g1, g2⟩ := hfch
    obtain ⟨rfl, hfin⟩ := steps (start := row.getD 5 0) (j := 0) (g := 0)
      (inj := ⟨_, _, _⟩) (bv := ⟨_, _, _⟩)
      (gv := ⟨extOfBase fch.c0, extOfBase fch.c1, extOfBase fch.c2⟩) nodes.reads hfuel hc
      (lcount := sysLookupListLen c.lookups) hlc hk1 hk8
      ⟨extOfBase_ok g0, extOfBase_ok g1, extOfBase_ok g2⟩ c.lookups
      hbok roots.lookups valid (Nat.zero_add _) le_rfl hk1 le_rfl B23
    refine ⟨rfl, ?_⟩
    cases hrest : c.lookups with
    | nil => exact absurd hrest hne
    | cons lk rest =>
      rw [hrest] at hfin
      simp only [oodComposition]
      exact hfin

/-- info: 'Refine.Aggr.FixedComp.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedComp
