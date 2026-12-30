import IxCCAiur.Compression.Refine.Aggr.FixedExecution

/-! # Splitting the fixed verifier's pinned rows

The table selects a circuit by its original identifier, not its position
in the active list. Match those identifiers to decoded circuits before
reading the main and preprocessing widths. The fixed verifier returns
the preprocessing rows first, in contrast to the generic verifier.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let names := ["FixedIxvmKey::split_shard_pins_fixed"]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => names.contains f.name
  unless selected.length == names.length do throwError "missing fixed pin function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedSplit.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] } [] .anonymous
  let _ : Target MultiStark.F := extTarget names
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  let run := ObsExt.run nt src (names.contains ·)
  unless run.derived.size == names.length do throwError "missing fixed pin paths"
  let paths := (adapt (extText names run) names).replace
    "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedSplit."
  let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
    "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
  let paths := paths.replace "Refine.Aggr.FixedSplit.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
  elabText "fixed pin paths" paths

namespace Refine.Aggr.FixedSplit

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure MultiStarkSource.Transfer
open FixedDispatch (matchesFunction lookup_of_match)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open MultiStarkSource.Aggregate.Obs.Names
open Refine.StarkVerifier
open Refine.ProofDes (countBound)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def rowOk (c : SysCircuit) (row : Array Nat) : Bool :=
  row.size == 13 && row.getD 8 0 == c.mainWidth && row.getD 9 0 == c.prepWidth &&
  decide (c.mainWidth < p) && decide (c.prepWidth < p)

private def widths (tbl : FlatIxvmTables) : Nat → SysCircuitList → Bool
  | _, .nil => true
  | i, .cons c rest =>
    match tbl.circuits[i]? with
    | none => false
    | some row => rowOk c row && widths tbl (i + 1) rest

private def helpers := ["Pcs::take_ext_list", «Lists::drop<[Field; 3]>»]

def check (s : Source F) (tbl : FlatIxvmTables) (C : SysCircuitList) : Bool :=
  matchesFunction s "FixedIxvmKey::split_shard_pins_fixed"
    Code.FixedIxvmKey.split_shard_pins_fixed &&
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers) &&
  FixedMaps.checkMap s "FixedIxvmKey::key_circuit" tbl.circuits FixedMaps.circuitV &&
  widths tbl 0 C

variable {s : Source F} {tbl : FlatIxvmTables} {C : SysCircuitList}

private theorem lookup {c : SysCircuit} {i j : Nat}
    (checked : widths tbl j C = true) (rel : C.toL[i]? = some c) :
    ∃ row, tbl.circuits[j + i]? = some row ∧ rowOk c row = true := by
  induction C generalizing i j with
  | nil => simp [SysCircuitList.toL] at rel
  | cons x rest ih =>
    rw [widths] at checked
    split at checked
    · contradiction
    next row hit =>
      obtain ⟨ok, tail⟩ := Bool.and_eq_true_iff.mp checked
      cases i with
      | zero =>
        simp only [SysCircuitList.toL, List.getElem?_cons_zero, Option.some.injEq] at rel
        subst c
        exact ⟨row, hit, ok⟩
      | succ i =>
        rw [show j + i.succ = j + 1 + i by omega]
        exact ih tail (by simpa [SysCircuitList.toL] using rel)

open private proj from IxCCAiur.Compression.Refine.Aggr.FixedPinRows

private theorem columns {c : SysCircuit} {i : Nat} {h t : Heap F} {out mw pw : SourceValue F}
    {cs : List (Call F)}
    (checked : check s tbl C = true) (rel : C.toL[i]? = some c) (canon : Canon i)
    (key : ObsFn s.world "FixedIxvmKey::key_circuit" [natV i] h out t cs)
    (m : projectValue out 8 = .ok mw) (p : projectValue out 9 = .ok pw) :
    t = h ∧ mw = natV c.mainWidth ∧ pw = natV c.prepWidth ∧ Canon c.prepWidth := by
  simp only [check, Bool.and_eq_true] at checked
  obtain ⟨rfl, row, hit, rfl⟩ := FixedMaps.read checked.1.2 canon key
  obtain ⟨r, found, ok⟩ := lookup checked.2 rel
  rw [Nat.zero_add, hit] at found
  cases found
  simp only [rowOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨size, main⟩, prep⟩, _⟩, cp⟩ := ok
  rw [← main, ← prep]
  exact ⟨rfl, proj (by omega) m, proj (by omega) p, by rwa [prep]⟩

private theorem pinCons {h : Heap F} {pins : ExtGlListList} {pv row rows : SourceValue F}
    (hp : Refine.RepExtListList h pins pv)
    (ld : loadValue h pv =
      .ok (.construct «Lists::Node<&Lists::Node<[Field; 3]>>» "Cons" [row, rows])) :
    ∃ x xs, pins = .cons x xs ∧ Refine.RepExtList h x row ∧ Refine.RepExtListList h xs rows := by
  rcases Refine.Pcs.extListList_inv hp ld with ⟨_, he⟩ | ⟨x, xs, _, _, rfl, he, hx, hxs⟩
  · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨x, xs, rfl, hx, hxs⟩

/-- On the active circuits identified by the returned indices, splitting
the rows puts the preprocessing entries first and preserves the main rows.
No length bound is needed for this representation result. -/
theorem scan (checked : check s tbl C = true) :
    ∀ (active : SysCircuitList) {ids : NatList} {I : OptIdxList} {pins : ExtGlListList}
      {h t : Heap F} {idv prv pv fv mv : SourceValue F} {cs : List (Call F)},
    RepNatList h ids idv → StarkVerifier.RepOptIdxs h I prv →
    WireBridge.LRel (fun i c => C.toL[i]? = some c) ids.toL active.toL →
    Refine.RepExtListList h pins pv →
    ObsFn s.world "FixedIxvmKey::split_shard_pins_fixed" [idv, prv, pv] h (.tuple [fv, mv]) t cs →
    (splitPins active I pins).ok = 1 ∧ Refine.RepExtListList t (splitPins active I pins).mains mv ∧
      Refine.RepExtListList t (splitPins active I pins).fixeds fv
  | active, ids, I, pins, h, t, idv, prv, pv, fv, mv, cs, ha, hi, rel, hp, ob => by
    have checks := checked
    simp only [check, Bool.and_eq_true] at checks
    have share := checks.1.1.2
    rcases Paths.«FixedIxvmKey::split_shard_pins_fixed».obs
        (lookup_of_match checks.1.1.1) ob with
      ⟨m1, m2, la, _, _, hr, hm1, hm2, ht, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, m1, _, _, _, _, m2, _, _, la, li, lp,
        key, main, prep, recu, len, _, hr, hm, ht, _⟩ |
      ⟨_, _, _, row, _, _, _, _, _, _, m1, _, _, _, _, _, m2, _, dropV, m3, _, _, m4,
        _, m5, _, la, li, lp, key, main, prep, recu, take, drop, len, _, hr, hm5, hm6, ht, _⟩
    · have empty := natL_nil ha la
      subst ids
      cases active with
      | cons => cases rel
      | nil =>
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
        obtain ⟨rfl, rfl⟩ := hr
        subst ht hm2 hm1
        exact ⟨rfl, Refine.Pcs.extListList_store_nil _,
          Refine.repExtListList_mono (Heap.Extends.snoc _ _) (Refine.Pcs.extListList_store_nil h)⟩
    · obtain ⟨i, tail, rfl, rfl, canon, ha'⟩ := natL_cons ha la
      cases active with
      | nil => cases rel
      | cons c rest =>
        obtain ⟨o, os, rfl, ho, hi'⟩ := optL_cons hi li
        have no : o = .noIdx := by
          cases o with
          | noIdx => rfl
          | someIdx _ => simp [StarkVerifier.RepOptIdx] at ho
        subst no
        obtain ⟨x, xs, rfl, hx, hp'⟩ := pinCons hp lp
        obtain ⟨rfl, _, _, _⟩ := columns checked (c := c) rel.1 canon key main prep
        obtain ⟨ok, hmains, hfixeds⟩ := scan checked rest ha' hi' rel.2 hp' recu
        have ext := recu.heap_extends.trans len.heap_extends
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
        obtain ⟨rfl, rfl⟩ := hr
        subst ht hm
        exact ⟨ok, Refine.Pcs.extListList_store_cons (Refine.repExtList_mono ext hx)
          (Refine.repExtListList_mono len.heap_extends hmains),
          Refine.repExtListList_mono (len.heap_extends.trans (Heap.Extends.snoc _ _)) hfixeds⟩
    · obtain ⟨i, tail, rfl, rfl, canon, ha'⟩ := natL_cons ha la
      cases active with
      | nil => cases rel
      | cons c rest =>
        obtain ⟨o, os, rfl, ho, hi'⟩ := optL_cons hi li
        have someIdx : ∃ j, o = .someIdx j := by
          cases o with
          | noIdx => simp [StarkVerifier.RepOptIdx] at ho
          | someIdx j => exact ⟨j, rfl⟩
        obtain ⟨j, rfl⟩ := someIdx
        obtain ⟨x, xs, rfl, hx, hp'⟩ := pinCons hp lp
        obtain ⟨rfl, _, rfl, cp⟩ := columns checked (c := c) rel.1 canon key main prep
        obtain ⟨ok, hmains, hfixeds⟩ := scan checked rest ha' hi' rel.2 hp' recu
        have x1 := recu.heap_extends
        obtain ⟨x2, htake⟩ := Refine.Pcs.take_ext_list_obs c.prepWidth cp
          (Refine.repExtList_mono x1 hx)
          (obs_of_sharedCalls share (List.mem_append_left _ (by simp [helpers])) take)
        have edrop := obs_of_sharedCalls share
          (List.mem_append_left _ (by simp [helpers])) drop
        rw [dropName_eq] at edrop
        obtain ⟨_, hdrop, eq⟩ := Refine.Pcs.drop_spec (t := Refine.extTy) (R := Refine.RepExt)
          c.prepWidth (Refine.Pcs.val_natCast cp) edrop (Refine.repExtList_mono (x1.trans x2) hx)
        rw [Refine.Pcs.val_natCast cp] at hdrop
        have hd : Refine.RepExtList m2 (extGlListDrop c.prepWidth x) dropV := by
          show Aiur.Library.List.RepList _ _ _ (extGlListDrop c.prepWidth x).toL _
          rw [extGlListDrop_toL]
          exact hdrop
        subst eq
        have x3 := len.heap_extends
        have x4 : Heap.Extends m4 m5 := by rw [hm5]; exact Heap.Extends.snoc _ _
        have fixed := Refine.Pcs.extListList_store_cons (Refine.repExtList_mono x3 htake)
          (Refine.repExtListList_mono (x2.trans x3) hfixeds)
        rw [← hm5] at fixed
        have mains := Refine.Pcs.extListList_store_cons
          (Refine.repExtList_mono (x3.trans x4) hd)
          (Refine.repExtListList_mono ((x2.trans x3).trans x4) hmains)
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
        obtain ⟨rfl, rfl⟩ := hr
        subst ht hm6
        exact ⟨ok, mains, Refine.repExtListList_mono (Heap.Extends.snoc _ _) fixed⟩

theorem result {active : SysCircuitList} {ids : NatList} {I : OptIdxList} {pins : ExtGlListList}
    {h t : Heap F} {idv prv pv fv mv : SourceValue F} {cs : List (Call F)}
    (checked : check s tbl C = true) (ha : RepNatList h ids idv)
    (hi : StarkVerifier.RepOptIdxs h I prv)
    (rel : WireBridge.LRel (fun i c => C.toL[i]? = some c) ids.toL active.toL)
    (hp : Refine.RepExtListList h pins pv) (_wf : ProofDes.ExtListListWf countBound pins)
    (ob : ObsFn s.world "FixedIxvmKey::split_shard_pins_fixed" [idv, prv, pv] h (.tuple [fv, mv]) t cs) :
    (splitPins active I pins).ok = 1 ∧ Refine.RepExtListList t (splitPins active I pins).mains mv ∧
      Refine.RepExtListList t (splitPins active I pins).fixeds fv :=
  scan checked active ha hi rel hp ob

/-- info: 'Refine.Aggr.FixedSplit.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedSplit
