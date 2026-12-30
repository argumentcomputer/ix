import IxCCAiur.Compression.Refine.Aggr.FixedExecution

/-! # Active circuit indices in the prepared fixed verifier

The scan skips a circuit only if its preprocessed height and encoded
index both vanish. It returns the original circuit numbers for active
rows, in order, alongside their decoded preprocessing indices. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let names := ["FixedIxvmKey::select_active_fixed"]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => names.contains f.name
  unless selected.length == names.length do throwError "missing fixed active selection function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedActive.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] } [] .anonymous
  let _ : Target MultiStark.F := extTarget names
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  let run := ObsExt.run nt src (names.contains ·)
  unless run.derived.size == names.length do throwError "missing fixed active selection paths"
  let paths := (adapt (extText names run) names).replace
    "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedActive."
  let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
    "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
  let paths := paths.replace "Refine.Aggr.FixedActive.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
  -- The local match builds an optional index without any function calls.
  let paths := paths.replace "Seg_woiudwwr (s := s)" "Seg_woiudwwr"
  elabText "fixed active selection paths" paths

namespace Refine.Aggr.FixedActive

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure
open FixedDispatch (matchesFunction lookup_of_match)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open MultiStarkSource.Aggregate.Obs.Names
open Refine.StarkVerifier
open private Refine.Aggr.FixedPinRows.proj from IxCCAiur.Compression.Refine.Aggr.FixedPinRows

private def encoded : OptIdx → Nat
  | .noIdx => 0
  | .someIdx n => n + 1

private def metadata (tbl : FlatIxvmTables) : Nat → SysCircuitList → OptIdxList → Bool
  | _, .nil, .nil => true
  | i, .cons c rest, .cons o os =>
    match tbl.circuits[i]? with
    | none => false
    | some row =>
      row.size == 13 && row.getD 10 0 == c.prepHeight && row.getD 12 0 == encoded o &&
      decide (c.prepHeight < p) && decide (encoded o < p) && metadata tbl (i + 1) rest os
  | _, _, _ => false

/-- Check columns 10 and 12 against the decoded circuit and optional index.
The canonical bounds ensure zero tests on both columns are exact. -/
def check (s : Source F) (tbl : FlatIxvmTables) (C : SysCircuitList) (I : OptIdxList) : Bool :=
  matchesFunction s "FixedIxvmKey::select_active_fixed" Code.FixedIxvmKey.select_active_fixed &&
  FixedMaps.checkMap s "FixedIxvmKey::key_circuit" tbl.circuits FixedMaps.circuitV &&
  decide (sysCircuitListLen C < p) && metadata tbl 0 C I

private theorem read {s : Source F} {tbl : FlatIxvmTables} {i : Nat} {row : Array Nat}
    {c : SysCircuit} {o : OptIdx} {h t : Heap F} {out ph pi : SourceValue F} {cs : List (Call F)}
    (maps : FixedMaps.checkMap s "FixedIxvmKey::key_circuit" tbl.circuits FixedMaps.circuitV = true)
    (canon : Canon i) (hit : tbl.circuits[i]? = some row) (size : row.size = 13)
    (height : row.getD 10 0 = c.prepHeight) (index : row.getD 12 0 = encoded o)
    (ob : ObsFn s.world "FixedIxvmKey::key_circuit" [natV i] h out t cs)
    (ten : projectValue out 10 = .ok ph) (twelve : projectValue out 12 = .ok pi) :
    t = h ∧ ph = natV c.prepHeight ∧ pi = natV (encoded o) := by
  obtain ⟨rfl, _, found, rfl⟩ := FixedMaps.read maps canon ob
  rw [hit] at found
  cases found
  rw [← height, ← index]
  exact ⟨rfl, Refine.Aggr.FixedPinRows.proj (by omega) ten, Refine.Aggr.FixedPinRows.proj (by omega) twelve⟩

private theorem decode {o : OptIdx} {ph row b ar ci rem av v : SourceValue F}
    {h t : Heap F} {cs : List (Call F)} (small : Canon (encoded o))
    (seg : Paths.«FixedIxvmKey::select_active_fixed».Seg_woiudwwr
      (natV (encoded o)) ph row b ar ci rem av h v t cs) :
    t = h ∧ StarkVerifier.RepOptIdx h o v := by
  cases o with
  | noIdx =>
    rcases seg with ⟨_, rfl, ht, _⟩ | ⟨_, ne, _⟩
    · exact ⟨ht, rfl⟩
    · exact absurd natV_zero ne
  | someIdx n =>
    rcases seg with ⟨zero, _⟩ | ⟨_, _, rfl, sub, ht, _⟩
    · exact absurd zero (SysDes.natV_succ_ne_zero small)
    · obtain rfl := SysDes.natV_sub_one (c := n) sub
      exact ⟨ht, rfl, Nat.lt_of_succ_lt small⟩

private theorem scan {s : Source F} {tbl : FlatIxvmTables} (full : List SysCircuit)
    (code : s.program.sourceFunction? "FixedIxvmKey::select_active_fixed" =
      some (FixedDispatch.closureOf Code.FixedIxvmKey.select_active_fixed))
    (maps : FixedMaps.checkMap s "FixedIxvmKey::key_circuit" tbl.circuits FixedMaps.circuitV = true)
    (C : SysCircuitList) : ∀ {i : Nat} {I : OptIdxList} {A : NatList}
      {av idv prv : SourceValue F} {h t : Heap F} {cs : List (Call F)},
      Canon (i + sysCircuitListLen C) → full.drop i = C.toL → metadata tbl i C I = true →
      RepNatList h A av →
      ObsFn s.world "FixedIxvmKey::select_active_fixed"
        [natV i, natV (sysCircuitListLen C), av] h (.tuple [idv, prv]) t cs →
      (selectActiveCircuits C A).ok = 1 ∧ (selectActivePrep I A).ok = 1 ∧
      ∃ ids : NatList, RepNatList t ids idv ∧
        StarkVerifier.RepOptIdxs t (selectActivePrep I A).prepIndices prv ∧
        WireBridge.LRel (fun j c => full[j]? = some c) ids.toL
          (selectActiveCircuits C A).circuits.toL := by
  induction C with
  | nil =>
    intro i I A av idv prv h t cs _ _ checked ha ob
    cases I with
    | cons => simp [metadata] at checked
    | nil =>
      cases Paths.«FixedIxvmKey::select_active_fixed».obs code ob with
      | n0 =>
        rename_i _ ld eq e1 e2 ht _
        obtain rfl := natL_nil ha ld
        obtain ⟨rfl, rfl⟩ := tuple2_inj eq
        subst ht e2 e1
        refine ⟨rfl, rfl, .nil, ?_, optL_store_nil _, trivial⟩
        exact repNatList_mono (Heap.Extends.snoc _ _) (natL_store_nil h)
      | other_n0 | other_other => exact absurd natV_zero (by assumption)
  | cons c rest ih =>
    intro i I A av idv prv h t cs canon suffix checked ha ob
    cases I with
    | nil => simp [metadata] at checked
    | cons o os =>
      rw [metadata] at checked
      split at checked
      · contradiction
      next row hit =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
        obtain ⟨⟨⟨⟨⟨size, height⟩, index⟩, hph⟩, hpi⟩, tail⟩ := checked
        rw [sysCircuitListLen, Nat.add_comm 1] at canon ob
        have live : Canon (sysCircuitListLen rest + 1) := by unfold Canon at *; omega
        have cur : Canon i := by unfold Canon at *; omega
        have nextBound : Canon (i + 1 + sysCircuitListLen rest) := by unfold Canon at *; omega
        have atIndex : full[i]? = some c := by
          have e := congrArg (fun l => l[0]?) suffix
          simpa [List.getElem?_drop, SysCircuitList.toL] using e
        have next : full.drop (i + 1) = rest.toL := by
          rw [← List.drop_drop, suffix]
          rfl
        cases Paths.«FixedIxvmKey::select_active_fixed».obs code ob with
        | n0 =>
          rename_i eq _ _ _ _ _ _
          exact absurd eq (SysDes.natV_succ_ne_zero live)
        | other_n0 =>
          rename_i _ ld key ten twelve zeroH zeroI inc dec recur _
          obtain ⟨b, A1, rfl, hb, hbc, ha1⟩ := natL_cons ha ld
          have hb0 : b = 0 := natCast_inj hbc SysDes.canon_zero
            (by simpa using (Value.field.inj hb).symm)
          obtain ⟨rfl, rfl, rfl⟩ := read maps cur hit size height index key ten twelve
          have hzero : c.prepHeight = 0 := natCast_inj hph SysDes.canon_zero
            (by simpa using Value.field.inj zeroH)
          have absent : o = .noIdx := by
            cases o with
            | noIdx => rfl
            | someIdx n => exact absurd zeroI (SysDes.natV_succ_ne_zero (c := n) hpi)
          subst o
          rw [natV_add_one inc, SysDes.natV_sub_one dec] at recur
          simpa [selectActiveCircuits, selectActivePrep, hb0, hzero] using
            ih nextBound next tail ha1 recur
        | other_other =>
          rename_i _ ld key ten twelve nonzero seg inc dec recur eq e1 e2 ht _
          obtain ⟨b, A1, rfl, rfl, _, ha1⟩ := natL_cons ha ld
          have hb : (b == 0) = false := by
            rw [beq_eq_false_iff_ne]
            rintro rfl
            exact nonzero natV_zero
          obtain ⟨rfl, rfl, rfl⟩ := read maps cur hit size height index key ten twelve
          obtain ⟨rfl, oi⟩ := decode hpi seg
          rw [natV_add_one inc, SysDes.natV_sub_one dec] at recur
          obtain ⟨okC, okI, ids, repIds, repPrep, linked⟩ := ih nextBound next tail ha1 recur
          have grow := recur.heap_extends
          obtain ⟨rfl, rfl⟩ := tuple2_inj eq
          subst ht e2 e1
          simp only [selectActiveCircuits, selectActivePrep, hb, Bool.false_eq_true, ↓reduceIte]
          refine ⟨okC, okI, .cons i ids, ?_, ?_, atIndex, linked⟩
          · exact repNatList_mono (Heap.Extends.snoc _ _) (natL_store_cons cur repIds)
          · exact optL_store_cons
              (StarkVerifier.repOptIdx_mono (grow.trans (Heap.Extends.snoc _ _)) oi)
              (repOptIdxs_mono (Heap.Extends.snoc _ _) repPrep)

/-- The returned indices address the decoded key in active circuit order.
The second output is exactly the corresponding list of preprocessing indices. -/
theorem result {s : Source F} {tbl : FlatIxvmTables} {C : SysCircuitList} {I : OptIdxList}
    {A : NatList} {av idv prv : SourceValue F} {h t : Heap F} {cs : List (Call F)}
    (checked : check s tbl C I = true) (ha : RepNatList h A av)
    (ob : ObsFn s.world "FixedIxvmKey::select_active_fixed"
      [.field 0, natV (sysCircuitListLen C), av] h (.tuple [idv, prv]) t cs) :
    (selectActiveCircuits C A).ok = 1 ∧ (selectActivePrep I A).ok = 1 ∧
    ∃ ids : NatList, RepNatList t ids idv ∧
      StarkVerifier.RepOptIdxs t (selectActivePrep I A).prepIndices prv ∧
      WireBridge.LRel (fun i c => C.toL[i]? = some c) ids.toL
        (selectActiveCircuits C A).circuits.toL := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨code, maps⟩, size⟩, rows⟩ := checked
  rw [← natV_zero] at ob
  exact scan C.toL (lookup_of_match code) maps C (by unfold Canon; omega) rfl rows ha ob

/-- info: 'Refine.Aggr.FixedActive.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedActive
