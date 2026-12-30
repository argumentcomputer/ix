import IxCCAiur.Compression.Refine.Aggr.FixedFingerprint
import IxCCAiur.Compression.Refine.Aggr.FixedEval
import IxCCAiur.Compression.Refine.Aggr.FixedRoots
import IxCCAiur.Compression.Refine.StarkVerifier.OodLogup

/-! # Lookup constraints in the prepared fixed verifier -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let names := ["FixedIxvmKey::logup_steps_fold_fixed"]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => names.contains f.name
  unless selected.length == names.length do throwError "missing fixed lookup loop function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedLogup.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] } [] .anonymous
  let _ : Target MultiStark.F := extTarget names
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  let run := ObsExt.run nt src (names.contains ·)
  unless run.derived.size == names.length do throwError "missing fixed lookup loop paths"
  let paths := (adapt (extText names run) names).replace
    "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedLogup."
  let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
    "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
  let paths := paths.replace "Refine.Aggr.FixedLogup.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
  elabText "fixed lookup loop paths" paths

namespace Refine.Aggr.FixedLogup

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure MultiStarkSource.Transfer
open FixedDispatch (matchesFunction lookup_of_match)
open Refine.StarkVerifier
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

open MultiStarkSource.Aggregate.Obs.Names

private def helpers : List String :=
  ["StarkVerifier::triple_mul", "StarkVerifier::ood_fold", "Pcs::eg3_add",
    "Pcs::eg3_mul", "Pcs::eg3_sub", «Lists::lookup<[Field; 3]>»]

private def shared (s : Source F) : Bool :=
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers)

private theorem move {s : Source F} {name : String} {args : List (SourceValue F)}
    {h t : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hs : shared s = true) (ob : ObsFn s.world name args h r t cs)
    (mem : name ∈ helpers) : ObsFn MultiStarkSource.Aggregate.W name args h r t cs :=
  obs_of_sharedCalls hs (List.mem_append_left _ mem) ob

def check (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::logup_steps_fold_fixed" Code.FixedIxvmKey.logup_steps_fold_fixed &&
  shared s && FixedEval.check s && FixedFingerprint.check s

set_option hygiene false in
/-- Recover the lookup argument slice and evaluate the message and multiplicity.
Then accumulate the group's product and weighted sum. -/
local macro "fixed_lookup_prefix" : tactic => `(tactic| (
  obtain rfl := add_natV keyIndex
  obtain ⟨rfl, argBase, rfl, slice⟩ := FixedRoots.lookup_head mapped read
  simp only [projectValue, List.getElem?_cons_zero, List.getElem?_cons_succ,
    pure, Except.pure, Except.ok.injEq] at field0 field1 field2
  obtain rfl := field0
  obtain rfl := field1
  obtain rfl := field2
  obtain ⟨rfl, hF, -⟩ := FixedFingerprint.result (gv := gv) (fuel := fuel) fp slice argsOk
    (fun i {_ _ _} hi ob' => FixedEval.result ev reads i hi (.inl hfuel) hc ob') hc
    ⟨rfl, g0ok⟩ ⟨rfl, g1ok⟩ ⟨rfl, g2ok⟩ A1
  obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hF
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines (move hs A2 (by decide +kernel)).erase
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines (move hs A3 (by decide +kernel)).erase
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines (move hs A4 (by decide +kernel)).erase
  obtain ⟨rfl, rfl, -⟩ := FixedEval.result ev reads lk.multNode multOk (.inl hfuel) hc A5
  obtain ⟨rfl, hrm, -⟩ := triple_mul_refines3 (a := ⟨r0, r1, r2⟩) (move hs A6 (by decide +kernel)).erase
  obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hrm
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines (move hs A7 (by decide +kernel)).erase
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines (move hs A8 (by decide +kernel)).erase
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines (move hs A9 (by decide +kernel)).erase
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines (move hs A10 (by decide +kernel)).erase
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_mul_refines (move hs A11 (by decide +kernel)).erase
  obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines (move hs A12 (by decide +kernel)).erase
  obtain ⟨rfl, hnp, -⟩ := triple_mul_refines3 (a := ⟨p0, p1, p2⟩) (move hs A13 (by decide +kernel)).erase
  obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hnp
  obtain rfl := add_one_natV A14))

/-- The fixed verifier computes the decoded lookup constraints. The table slice
starts at the current lookup offset. Each read consumes exactly one entry. -/
theorem result {s : Source F} {base start fuel lcount k : Nat} {ns : SysNodeList} {ctx : EvalCtx}
    {alpha : ExtGl} {inj bv gv : ExtTriple} {h : Heap F}
    {vm vmn vp vpn vs2 vs2n vpub vf vl vt : SourceValue F}
    (ok : check s = true) (reads : FixedNode.Reads s base ns)
    (hfuel : sysNodeListLen ns ≤ fuel)
    (hc : RepCtx h ctx [vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt])
    (hlc : lcount < 2 ^ 16) (hk1 : 1 ≤ k) (hk : k ≤ 8) (hgv : TripOk gv)
    (lks : SysLookupList) {acc : ExtGl} {j g rem : Nat} {p0 p1 p2 r0 r1 r2 : ExtGl}
    {r : SourceValue F} {h' : Heap F} {cs : List (Call F)}
    (hacc : ExtOk acc) (mapped : FixedRoots.Lookups s (start + j) lks)
    (below : vkLookupsCovered lks (sysNodeListLen ns) = true)
    (hj : j + sysLookupListLen lks = lcount) (hg : g ≤ j) (hr1 : 1 ≤ rem) (hrk : rem ≤ k)
    (ob : ObsFn s.world "FixedIxvmKey::logup_steps_fold_fixed"
      [extV acc, extV alpha, natV start, natV j, natV lcount, natV g, natV rem, natV k,
        extV p0, extV p1, extV p2, extV r0, extV r1, extV r2,
        extV inj.e0, extV inj.e1, extV inj.e2, extV bv.e0, extV bv.e1, extV bv.e2,
        extV gv.e0, extV gv.e1, extV gv.e2, natV base, vm, vmn, vp, vpn, vs2, vs2n, vpub, vf, vl, vt]
      h r h' cs) :
    h' = h ∧ Refine.RepExt h (logupStepsFold acc alpha lks j lcount g rem k ⟨p0, p1, p2⟩
      ⟨r0, r1, r2⟩ inj bv gv ns ctx fuel) r := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨code, hs⟩, ev⟩, fp⟩ := ok
  obtain ⟨g0ok, g1ok, g2ok⟩ := hgv
  have hlcc : Canon lcount := canon_lt (by omega)
  induction lks generalizing acc j g rem p0 p1 p2 r0 r1 r2 cs with
  | nil =>
    rw [sysLookupListLen, Nat.add_zero] at hj
    cases Paths.«FixedIxvmKey::logup_steps_fold_fixed».obs (lookup_of_match code) ob with
    | n0 _ out heap _ => exact ⟨heap, out, hacc⟩
    | other_n0 | other_other_n0 | other_other_other =>
      exact absurd hj.symm (sub_natV_ne (a := lcount) (b := j) (by assumption) (by assumption))
  | cons lk rest ih =>
    have hc' := hc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, he, _, _, _, _, hs2, hs2n, _⟩ := hc'
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
    simp only [vkLookupsCovered, Bool.and_eq_true, decide_eq_true_eq] at below
    obtain ⟨⟨multOk, argsOk⟩, restOk⟩ := below
    have hrest := FixedRoots.lookup_tail mapped
    rw [Nat.add_assoc] at hrest
    rw [sysLookupListLen] at hj
    cases Paths.«FixedIxvmKey::logup_steps_fold_fixed».obs (lookup_of_match code) ob with
    | n0 zero =>
      have := sub_natV_zero hlcc (b := j) (canon_lt (by omega)) zero
      omega
    | other_n0 =>
      rename_i _ _ keyIndex read field0 field1 field2
        A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16
        A17 A18 A19 A20 A21 A22 A23 A24 A25 A26 A27 A28 A29 A30 A31 A32
        A33 A34 A35 A36 A37 A38 _
      fixed_lookup_prefix
      have hjl : j + 1 = lcount := sub_natV_zero (a := j + 1) (canon_lt (by omega)) hlcc A15
      obtain rfl := add_natV A16
      obtain rfl := add_natV A17
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g) hs2 (canon_lt (by omega))
        (move hs A18 (by decide +kernel))
      obtain rfl := add_one_natV A19
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g + 1) hs2 (canon_lt (by omega))
        (move hs A20 (by decide +kernel))
      rw [field_two_natV] at A21
      obtain rfl := add_natV A21
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g + 2) hs2 (canon_lt (by omega))
        (move hs A22 (by decide +kernel))
      rw [field_zero_natV] at A23
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := 0) hs2n (canon_lt (by omega))
        (move hs A23 (by decide +kernel))
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines (move hs A24 (by decide +kernel)).erase
      rw [field_one_natV] at A25
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := 1) hs2n (canon_lt (by omega))
        (move hs A25 (by decide +kernel))
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines (move hs A26 (by decide +kernel)).erase
      rw [field_two_natV] at A27
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := 2) hs2n (canon_lt (by omega))
        (move hs A27 (by decide +kernel))
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_add_refines (move hs A28 (by decide +kernel)).erase
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (move hs A29 (by decide +kernel)).erase
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (move hs A30 (by decide +kernel)).erase
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (move hs A31 (by decide +kernel)).erase
      obtain ⟨rfl, hcc, -⟩ := triple_mul_refines3 (move hs A32 (by decide +kernel)).erase
      obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hcc
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (move hs A33 (by decide +kernel)).erase
      obtain ⟨rfl, ⟨rfl, -⟩⟩ := ood_fold_refines (move hs A34 (by decide +kernel)).erase
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (move hs A35 (by decide +kernel)).erase
      obtain ⟨rfl, ⟨rfl, -⟩⟩ := ood_fold_refines (move hs A36 (by decide +kernel)).erase
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (move hs A37 (by decide +kernel)).erase
      obtain ⟨rfl, hfin⟩ := ood_fold_refines (move hs A38 (by decide +kernel)).erase
      refine ⟨rfl, ?_⟩
      simp only [logupStepsFold, hjl, beq_self_eq_true, ↓reduceIte]
      exact hfin
    | other_other_n0 =>
      rename_i _ _ keyIndex read field0 field1 field2
        A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16
        A17 A18 A19 A20 A21 A22 A23 A24 A25 A26 A27 A28 A29 A30 A31 A32
        A33 A34 A35 A36 A37 A38 A39 A40 A41 A42 A43 _
      fixed_lookup_prefix
      have hjl : j + 1 ≠ lcount := sub_natV_ne A15 A16
      obtain rfl := sub_one_natV_zero (a := rem) (canon_lt (by omega)) A17
      obtain rfl := add_natV A18
      obtain rfl := add_natV A19
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g) hs2 (canon_lt (by omega))
        (move hs A20 (by decide +kernel))
      obtain rfl := add_one_natV A21
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g + 1) hs2 (canon_lt (by omega))
        (move hs A22 (by decide +kernel))
      rw [field_two_natV] at A23
      obtain rfl := add_natV A23
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g + 2) hs2 (canon_lt (by omega))
        (move hs A24 (by decide +kernel))
      rw [show (Value.field 3 : SourceValue F) = natV 3 by simp] at A25
      obtain rfl := add_natV A25
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g + 3) hs2 (canon_lt (by omega))
        (move hs A26 (by decide +kernel))
      rw [show (Value.field 4 : SourceValue F) = natV 4 by simp] at A27
      obtain rfl := add_natV A27
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g + 4) hs2 (canon_lt (by omega))
        (move hs A28 (by decide +kernel))
      rw [show (Value.field 5 : SourceValue F) = natV 5 by simp] at A29
      obtain rfl := add_natV A29
      obtain ⟨rfl, -, ⟨rfl, -⟩⟩ := lookup_ext_refines (i := g + g + g + 5) hs2 (canon_lt (by omega))
        (move hs A30 (by decide +kernel))
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (move hs A31 (by decide +kernel)).erase
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (move hs A32 (by decide +kernel)).erase
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (move hs A33 (by decide +kernel)).erase
      obtain ⟨rfl, hcc, -⟩ := triple_mul_refines3 (move hs A34 (by decide +kernel)).erase
      obtain ⟨rfl, rfl, rfl⟩ := tuple3_inj hcc
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (move hs A35 (by decide +kernel)).erase
      obtain ⟨rfl, ⟨rfl, -⟩⟩ := ood_fold_refines (move hs A36 (by decide +kernel)).erase
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (move hs A37 (by decide +kernel)).erase
      obtain ⟨rfl, ⟨rfl, -⟩⟩ := ood_fold_refines (move hs A38 (by decide +kernel)).erase
      obtain ⟨rfl, rfl, -⟩ := Refine.Pcs.eg3_sub_refines (move hs A39 (by decide +kernel)).erase
      obtain ⟨rfl, ⟨rfl, -⟩⟩ := ood_fold_refines (move hs A40 (by decide +kernel)).erase
      obtain rfl := add_one_natV A41
      obtain rfl := add_one_natV A42
      simp only [← extV_one, ← extV_zero] at A43
      obtain ⟨rfl, hfin⟩ := ih (Refine.Pcs.extAdd_ok _ _) hrest restOk (by omega) (by omega) hk1 le_rfl A43
      refine ⟨rfl, ?_⟩
      have hb : (j + 1 == lcount) = false := by simpa using hjl
      simp only [logupStepsFold, hb, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
      exact hfin
    | other_other_other =>
      rename_i _ _ keyIndex read field0 field1 field2
        A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16
        A17 A18 A19 A20 A21 _
      fixed_lookup_prefix
      have hjl : j + 1 ≠ lcount := sub_natV_ne A15 A16
      have hr2 : rem ≠ 1 := sub_one_natV_ne A17 A18
      obtain rfl := add_one_natV A19
      obtain rfl := sub_one_natV' hr1 A20
      obtain ⟨rfl, hfin⟩ := ih hacc hrest restOk (by omega) (by omega) (by omega) (by omega) A21
      refine ⟨rfl, ?_⟩
      have hb : (j + 1 == lcount) = false := by simpa using hjl
      have hb2 : (rem == 1) = false := by simpa using hr2
      simp only [logupStepsFold, hb, hb2, Bool.false_eq_true, ↓reduceIte]
      exact hfin

/-- info: 'Refine.Aggr.FixedLogup.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedLogup
