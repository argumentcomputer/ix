import IxCCAiur.Compression.Refine.Aggr.FixedBudget

/-! # The pin rows consumed by one fixed shard

The prepared verifier takes widths from columns 8, 9 and 12 of each
circuit row. Check the resulting field sum against a canonical mirror
width, then use the deployed count bound to recover equality in Nat. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let names := ["FixedIxvmKey::assert_shard_pins_shape_fixed"]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => names.contains f.name
  unless selected.length == names.length do throwError "missing fixed pin function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedPinRows.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] } [] .anonymous
  let _ : Target MultiStark.F := extTarget names
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  let run := ObsExt.run nt src (names.contains ·)
  unless run.derived.size == names.length do throwError "missing fixed pin paths"
  let paths := (adapt (extText names run) names).replace
    "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedPinRows."
  let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
    "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
  let paths := paths.replace "Refine.Aggr.FixedPinRows.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
  -- This local match only projects a column and never calls the world.
  let paths := paths.replace "Seg_myxdoomy (s := s)" "Seg_myxdoomy"
  elabText "fixed pin paths" paths

namespace Refine.Aggr.FixedPinRows

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure MultiStarkSource.Transfer
open FixedDispatch (matchesFunction lookup_of_match)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open MultiStarkSource.Aggregate.Obs.Names
open Refine.StarkVerifier
open Refine.ProofDes (countBound extssL extsL)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def width (row : Array Nat) : F :=
  (if (row.getD 12 0 : F) = 0 then 0 else (row.getD 9 0 : F)) + (row.getD 8 0 : F)

private def widths (tbl : FlatIxvmTables) : Nat → SysCircuitList → OptIdxList → Bool
  | _, .nil, .nil => true
  | i, .cons c rest, .cons o os =>
    match tbl.circuits[i]? with
    | none => false
    | some row =>
      row.size == 13 && decide (pinnedWidth c o < p) &&
      decide (width row = (pinnedWidth c o : F)) && widths tbl (i + 1) rest os
  | _, _, _ => false

private def helpers := [«Lists::length<[Field; 3]>»]

def check (s : Source F) (tbl : FlatIxvmTables) (C : SysCircuitList) (I : OptIdxList) : Bool :=
  matchesFunction s "FixedIxvmKey::assert_shard_pins_shape_fixed"
    Code.FixedIxvmKey.assert_shard_pins_shape_fixed &&
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers) &&
  FixedMaps.checkMap s "FixedIxvmKey::key_circuit" tbl.circuits FixedMaps.circuitV &&
  decide (sysCircuitListLen C < p) && widths tbl 0 C I

private theorem proj {row : Array Nat} {i : Nat} {v : SourceValue F}
    (hi : i < row.size)
    (obs : projectValue (FixedMaps.circuitV row) i = .ok v) :
    v = natV (row.getD i 0) := by
  simp [FixedMaps.circuitV, projectValue, hi] at obs
  simpa [Array.getD_eq_getD_getElem?, hi] using obs.symm

private theorem sum {row : Array Nat} {pw mw prow srest b arest ci rem av nv fw r : SourceValue F}
    {h t : Heap F} {cs : List (Call F)} (size : row.size = 13)
    (m : projectValue (FixedMaps.circuitV row) 8 = .ok mw)
    (p : projectValue (FixedMaps.circuitV row) 9 = .ok pw)
    (seg : Paths.«FixedIxvmKey::assert_shard_pins_shape_fixed».Seg_myxdoomy
      pw mw (FixedMaps.circuitV row) prow srest b arest ci rem av nv h fw t cs)
    (add : evalBinOp .add fw mw = .ok r) :
    t = h ∧ r = .field (width row) := by
  obtain rfl := proj (by omega) m
  obtain rfl := proj (by omega) p
  rcases seg with ⟨e, rfl, rfl, _⟩ | ⟨_, e, nonzero, rfl, rfl, _⟩
  · have z := (Value.field.inj (proj (by omega) e)).symm
    rw [add_field] at add
    cases add
    exact ⟨rfl, by rw [width, ite_eq_left z]⟩
  · rw [proj (by omega) e] at nonzero
    have nz : (row.getD 12 0 : F) ≠ 0 := fun eq => nonzero (congrArg Value.field eq)
    rw [add_field] at add
    cases add
    exact ⟨rfl, by rw [width, ite_eq_right nz]⟩

private theorem scan {s : Source F} {tbl : FlatIxvmTables}
    (code : s.program.sourceFunction? "FixedIxvmKey::assert_shard_pins_shape_fixed" =
      some (FixedDispatch.closureOf Code.FixedIxvmKey.assert_shard_pins_shape_fixed))
    (share : sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers) = true)
    (maps : FixedMaps.checkMap s "FixedIxvmKey::key_circuit" tbl.circuits FixedMaps.circuitV = true)
    (C : SysCircuitList) : ∀ {i : Nat} {I : OptIdxList} {A : NatList} {pins : ExtGlListList}
      {av nv : SourceValue F} {h t : Heap F} {cs : List (Call F)},
      Canon (i + sysCircuitListLen C) → widths tbl i C I = true →
      RepNatList h A av → StarkVerifier.RepExtListList h pins nv → ProofDes.ExtListListWf countBound pins →
      ObsFn s.world "FixedIxvmKey::assert_shard_pins_shape_fixed"
        [natV i, natV (sysCircuitListLen C), av, nv] h (.field 1) t cs →
      t = h ∧ shardPinsOk C I A pins = 1 := by
  induction C with
  | nil =>
    intro i I A pins av nv h t cs _ _ _ hp _ ob
    cases Paths.«FixedIxvmKey::assert_shard_pins_shape_fixed».obs code ob with
    | n0 _ _ ld _ ht _ =>
      rw [← StarkVerifier.extListNodeEnum_eq] at ld
      have hnil := extss_eq_nil (repList_nil hp ld)
      subst pins
      exact ⟨ht, rfl⟩
    | other_n0 | other_other => exact absurd natV_zero (by assumption)
  | cons c rest ih =>
    intro i I A pins av nv h t cs canon checked ha hp wf ob
    cases I with
    | nil => simp [widths] at checked
    | cons o os =>
      rw [widths] at checked
      split at checked
      · contradiction
      next row hi =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
        obtain ⟨⟨⟨size, small⟩, eq⟩, tail⟩ := checked
        rw [sysCircuitListLen, Nat.add_comm 1] at canon ob
        have live : Canon (sysCircuitListLen rest + 1) := by unfold Canon at *; omega
        have nextBound : Canon (i + 1 + sysCircuitListLen rest) := by unfold Canon at *; omega
        cases Paths.«FixedIxvmKey::assert_shard_pins_shape_fixed».obs code ob with
        | n0 eq => exact absurd eq (SysDes.natV_succ_ne_zero live)
        | other_n0 =>
          rename_i _ la _ _ _ inc dec recur _
          obtain ⟨b, A1, rfl, hb, hbc, ha1⟩ := natL_cons ha la
          have hb0 : b = 0 := natCast_inj hbc SysDes.canon_zero
            (by simpa using (Value.field.inj hb).symm)
          rw [natV_add_one inc, SysDes.natV_sub_one dec] at recur
          simpa [shardPinsOk, hb0] using ih nextBound tail ha1 hp wf recur
        | other_other =>
          rename_i _ la _ _ _ nonzero lp key main prep seg len add lenEq inc dec recur _
          obtain ⟨b, A1, rfl, rfl, _, ha1⟩ := natL_cons ha la
          have hb : b ≠ 0 := by
            rintro rfl
            exact nonzero natV_zero
          rw [← StarkVerifier.extListNodeEnum_eq] at lp
          obtain ⟨xs, rows, ep, hrow, hrows⟩ := repList_cons hp lp
          obtain ⟨Pr, rfl, ePr⟩ := extss_eq_cons ep
          obtain ⟨rfl, _, hit, rfl⟩ := FixedMaps.read maps
            (by unfold Canon at *; omega) key
          rw [hi] at hit
          cases hit
          obtain ⟨rfl, rfl⟩ := sum size main prep seg add
          obtain ⟨rfl, rfl⟩ := len3_leaf StarkVerifier.RepExt hrow
            (obs_of_sharedCalls share (List.mem_append_left _ (by simp [helpers])) len)
          have short : (extsL xs).length < countBound := (wf.2 xs (by simp [extssL])).1
          have hlen : (extsL xs).length = pinnedWidth c o := by
            rw [eq] at lenEq
            refine natCast_inj ?_ small (Value.field.inj lenEq)
            unfold Canon
            rw [p_eq]
            unfold countBound at short
            omega
          subst rows
          have wf' : ProofDes.ExtListListWf countBound Pr :=
            ⟨by have := wf.1; simp [extssL] at this; omega,
              fun es hm => wf.2 es (by simp [extssL]; exact .inr hm)⟩
          rw [natV_add_one inc, SysDes.natV_sub_one dec] at recur
          simpa [shardPinsOk, hb, extGlListLen_eq_pins, hlen] using
            ih nextBound tail ha1 hrows wf' recur

/-- An observed scan consumes exactly the pin rows of the active circuits,
at the widths specified by the decoded key. -/
theorem result {s : Source F} {tbl : FlatIxvmTables} {C : SysCircuitList} {I : OptIdxList}
    (checked : check s tbl C I = true) :
    ∀ {A : NatList} {pins : ExtGlListList} {av nv : SourceValue F} {h t : Heap F}
      {cs : List (Call F)}, RepNatList h A av → StarkVerifier.RepExtListList h pins nv →
      ProofDes.ExtListListWf countBound pins →
      ObsFn s.world "FixedIxvmKey::assert_shard_pins_shape_fixed"
        [.field 0, natV (sysCircuitListLen C), av, nv] h (.field 1) t cs →
      t = h ∧ shardPinsOk C I A pins = 1 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨code, share⟩, maps⟩, size⟩, rows⟩ := checked
  intro A pins av nv h t cs ha hp wf ob
  rw [← natV_zero] at ob
  exact scan (lookup_of_match code) share maps C (by unfold Canon; omega) rows ha hp wf ob

/-- info: 'Refine.Aggr.FixedPinRows.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedPinRows
