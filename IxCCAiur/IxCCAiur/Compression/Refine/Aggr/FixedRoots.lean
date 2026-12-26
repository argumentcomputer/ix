import IxCCAiur.Compression.Refine.Aggr.FixedNode
import IxCCAiur.Compression.Refine.StarkVerifier.OodEval

/-! # Identifier segments of the fixed verifier

The roots and each lookup argument list occupy consecutive entries in
the same map. Check them against the decoded system before reading the
corresponding node identifiers at runtime.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedRoots

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure

def Slice (s : Source F) (start : Nat) (ids : NatList) : Prop :=
  Canon (start + natListLen ids) ∧
  ∀ {j i : Nat} {h t : Heap F} {out : SourceValue F} {cs : List (Call F)},
    ids.toL[j]? = some i →
    ObsFn s.world "FixedIxvmKey::key_id" [natV (start + j)] h out t cs →
    t = h ∧ out = natV i

variable {s : Source F} {tbl : FlatIxvmTables} {start i : Nat} {ids : NatList}

theorem head {h t : Heap F} {out : SourceValue F} {cs : List (Call F)}
    (sl : Slice s start (.cons i ids))
    (ob : ObsFn s.world "FixedIxvmKey::key_id" [natV start] h out t cs) :
    t = h ∧ out = natV i :=
  sl.2 (j := 0) rfl ob

theorem tail (sl : Slice s start (.cons i ids)) : Slice s (start + 1) ids := by
  constructor
  · have h := sl.1
    rw [natListLen, ← Nat.add_assoc] at h
    exact h
  · intro j n h t out cs hit ob
    rw [show start + 1 + j = start + (j + 1) by omega] at ob
    exact sl.2 (j := j + 1) hit ob

theorem count (sl : Slice s start ids) : Canon (natListLen ids) :=
  lt_of_le_of_lt (Nat.le_add_left _ _) sl.1

private def scan (tbl : FlatIxvmTables) : Nat → NatList → Bool
  | _, .nil => true
  | j, .cons n ns => tbl.ids[j]? == some n && scan tbl (j + 1) ns

def checkSlice (tbl : FlatIxvmTables) (start : Nat) (ids : NatList) : Bool :=
  decide (start + natListLen ids < p) && scan tbl start ids

theorem slice (map : FixedMaps.checkMap s "FixedIxvmKey::key_id" tbl.ids natV = true)
    (ok : checkSlice tbl start ids = true) : Slice s start ids := by
  induction ids generalizing start with
  | nil =>
    refine ⟨show start + natListLen .nil < p from of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1, ?_⟩
    intro j i h t out cs hit
    simp [NatList.toL] at hit
  | cons x xs ih =>
    simp only [checkSlice, scan, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    refine ⟨ok.1, ?_⟩
    intro j n h t out cs hit ob
    have bound := ok.1
    rw [natListLen, ← Nat.add_assoc] at bound
    cases j with
    | zero =>
      simp only [NatList.toL, List.getElem?_cons_zero, Option.some.injEq] at hit
      subst n
      obtain ⟨rfl, y, hy, rfl⟩ := FixedMaps.read map (by unfold Canon; omega) ob
      rw [Nat.add_zero, ok.2.1] at hy
      cases hy
      exact ⟨rfl, rfl⟩
    | succ j =>
      have sl := ih (start := start + 1)
        (Bool.and_eq_true_iff.mpr ⟨decide_eq_true bound, ok.2.2⟩)
      rw [show start + j.succ = start + 1 + j by omega] at ob
      exact sl.2 (j := j) hit ob


private def scanLookups (tbl : FlatIxvmTables) : Nat → SysLookupList → Bool
  | _, .nil => true
  | start, .cons l ls =>
    match tbl.lookups[start]? with
    | none => false
    | some row =>
      row.multiplicity == l.multNode && row.argCount == natListLen l.args &&
      checkSlice tbl row.argBase l.args && scanLookups tbl (start + 1) ls

def checkLookups (tbl : FlatIxvmTables) (start : Nat) (ls : SysLookupList) : Bool :=
  decide (start + sysLookupListLen ls < p) && scanLookups tbl start ls

private def reads (s : Source F) : Nat → SysLookupList → Prop
  | _, .nil => True
  | start, .cons l ls =>
    (∀ {h t : Heap F} {out : SourceValue F} {cs : List (Call F)},
      ObsFn s.world "FixedIxvmKey::key_lookup" [natV start] h out t cs →
      t = h ∧ ∃ argBase, out = .tuple [natV l.multNode, natV argBase, natV (natListLen l.args)] ∧
        Slice s argBase l.args) ∧ reads s (start + 1) ls

def Lookups (s : Source F) (start : Nat) (ls : SysLookupList) : Prop :=
  Canon (start + sysLookupListLen ls) ∧ reads s start ls

variable {l : SysLookup} {ls : SysLookupList}

theorem lookup_head {h t : Heap F} {out : SourceValue F} {cs : List (Call F)}
    (lk : Lookups s start (.cons l ls))
    (ob : ObsFn s.world "FixedIxvmKey::key_lookup" [natV start] h out t cs) :
    t = h ∧ ∃ argBase, out = .tuple [natV l.multNode, natV argBase, natV (natListLen l.args)] ∧
      Slice s argBase l.args :=
  lk.2.1 ob

theorem lookup_tail (lk : Lookups s start (.cons l ls)) : Lookups s (start + 1) ls := by
  have h := lk.1
  rw [sysLookupListLen, ← Nat.add_assoc] at h
  exact ⟨h, lk.2.2⟩

theorem lookup_count (lk : Lookups s start ls) : Canon (sysLookupListLen ls) :=
  lt_of_le_of_lt (Nat.le_add_left _ _) lk.1

theorem lookups
    (map : FixedMaps.checkMap s "FixedIxvmKey::key_id" tbl.ids natV = true)
    (key : FixedMaps.checkMap s "FixedIxvmKey::key_lookup" tbl.lookups FixedMaps.lookupV = true)
    (ok : checkLookups tbl start ls = true) : Lookups s start ls := by
  induction ls generalizing start with
  | nil => exact ⟨show start + sysLookupListLen .nil < p from of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1, trivial⟩
  | cons x xs ih =>
    obtain ⟨small, scanOk⟩ := Bool.and_eq_true_iff.mp ok
    have bound := of_decide_eq_true small
    refine ⟨bound, ?_⟩
    rw [sysLookupListLen, ← Nat.add_assoc] at bound
    rw [scanLookups] at scanOk
    split at scanOk
    · contradiction
    next row hit =>
      simp only [Bool.and_eq_true, beq_iff_eq] at scanOk
      obtain ⟨⟨⟨mul, len⟩, args⟩, more⟩ := scanOk
      refine ⟨?_, (ih (start := start + 1)
        (Bool.and_eq_true_iff.mpr ⟨decide_eq_true bound, more⟩)).2⟩
      intro h t out cs ob
      obtain ⟨rfl, r, hr, rfl⟩ := FixedMaps.read key (by unfold Canon; omega) ob
      rw [hit] at hr
      cases hr
      exact ⟨rfl, row.argBase, by rw [FixedMaps.lookupV, mul, len], slice map args⟩

private def rows (tbl : FlatIxvmTables) : Nat → List SysCircuit → Bool
  | _, [] => true
  | j, c :: rest =>
    match tbl.circuits[j]? with
    | none => false
    | some row =>
      row.size == 13 && row.getD 3 0 == natListLen c.zeros &&
      checkSlice tbl (row.getD 2 0) c.zeros &&
      row.getD 6 0 == sysLookupListLen c.lookups &&
      checkLookups tbl (row.getD 5 0) c.lookups &&
      rows tbl (j + 1) rest

/-- Match the declared spans of each decoded circuit to the flattened maps. -/
def checkCircuits (s : Source F) (tbl : FlatIxvmTables) (C : SysCircuitList) : Bool :=
  FixedMaps.checkMap s "FixedIxvmKey::key_id" tbl.ids natV &&
  FixedMaps.checkMap s "FixedIxvmKey::key_lookup" tbl.lookups FixedMaps.lookupV &&
  rows tbl 0 C.toL

structure Facts (s : Source F) (row : Array Nat) (c : SysCircuit) : Prop where
  zeroCount : row.getD 3 0 = natListLen c.zeros
  zeros : Slice s (row.getD 2 0) c.zeros
  lookupCount : row.getD 6 0 = sysLookupListLen c.lookups
  lookups : Lookups s (row.getD 5 0) c.lookups

private theorem row_at {j : Nat} {xs : List SysCircuit} {c : SysCircuit} {row : Array Nat}
    (map : FixedMaps.checkMap s "FixedIxvmKey::key_id" tbl.ids natV = true)
    (key : FixedMaps.checkMap s "FixedIxvmKey::key_lookup" tbl.lookups FixedMaps.lookupV = true)
    (ok : rows tbl j xs = true) (atCircuit : xs[i]? = some c)
    (hit : tbl.circuits[j + i]? = some row) : Facts s row c := by
  induction xs generalizing j i with
  | nil => simp at atCircuit
  | cons d rest ih =>
    rw [rows] at ok
    split at ok
    · contradiction
    next r found =>
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨⟨_, zc⟩, zs⟩, lc⟩, lk⟩, more⟩ := ok
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at atCircuit
        subst d
        rw [Nat.add_zero, found] at hit
        cases hit
        exact ⟨zc, slice map zs, lc, lookups map key lk⟩
      | succ i =>
        rw [show j + i.succ = j + 1 + i by omega] at hit
        exact ih more (i := i) atCircuit hit

theorem facts {C : SysCircuitList} {c : SysCircuit} {row : Array Nat}
    (ok : checkCircuits s tbl C = true) (atCircuit : C.toL[i]? = some c)
    (hit : tbl.circuits[i]? = some row) : Facts s row c := by
  simp only [checkCircuits, Bool.and_eq_true] at ok
  exact row_at ok.1.1 ok.1.2 ok.2 atCircuit (by rw [Nat.zero_add]; exact hit)

/-- info: 'Refine.Aggr.FixedRoots.facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms facts

end Refine.Aggr.FixedRoots

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let names := ["FixedIxvmKey::fold_roots_fixed"]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => names.contains f.name
  unless selected.length == names.length do throwError "missing fixed root fold function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedRoots.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] } [] .anonymous
  let _ : Target MultiStark.F := extTarget names
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  let run := ObsExt.run nt src (names.contains ·)
  unless run.derived.size == names.length do throwError "missing fixed root fold paths"
  let paths := (adapt (extText names run) names).replace
    "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedRoots."
  let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
    "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
  let paths := paths.replace "Refine.Aggr.FixedRoots.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
  elabText "fixed root fold paths" paths

namespace Refine.Aggr.FixedRoots

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure Refine.StarkVerifier
open MultiStarkSource.Transfer
open FixedDispatch (matchesFunction lookup_of_match)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def helpers := ["StarkVerifier::ood_fold"]

def check (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::fold_roots_fixed" Code.FixedIxvmKey.fold_roots_fixed &&
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers)

/-- The node evaluator is used only for roots that lie inside this circuit. -/
def Eval (s : Source F) (base : Nat) (ns : SysNodeList) : Prop :=
  ∀ {ctx : EvalCtx} {vctx : List (SourceValue F)} (i : Nat) {f : Nat}
    {r : SourceValue F} {h t : Heap F} {cs : List (Call F)},
    i < sysNodeListLen ns → (sysNodeListLen ns ≤ f ∨ i < f) →
    StarkVerifier.RepCtx h ctx vctx →
    ObsFn s.world "FixedIxvmKey::eval_at_fixed" (natV base :: natV i :: vctx) h r t cs →
    t = h ∧ Refine.RepExt h (evalAtFuel ns ctx f i) r

/-- The root accumulator uses exactly the mapped root indices in order. -/
theorem result {s : Source F} {base start fuel : Nat} {ns : SysNodeList} {zs : NatList}
    {ctx : EvalCtx} {vctx : List (SourceValue F)} {acc alpha : ExtGl}
    {va valpha r : SourceValue F} {h t : Heap F} {cs : List (Call F)}
    (ok : check s = true) (eval : Eval s base ns)
    (hfuel : sysNodeListLen ns ≤ fuel)
    (sl : Slice s start zs) (valid : vkIdsBelow zs (sysNodeListLen ns) = true)
    (hacc : Refine.RepExt h acc va) (halpha : Refine.RepExt h alpha valpha)
    (hc : StarkVerifier.RepCtx h ctx vctx)
    (ob : ObsFn s.world "FixedIxvmKey::fold_roots_fixed"
      (va :: valpha :: natV start :: natV (natListLen zs) :: natV base :: vctx) h r t cs) :
    t = h ∧ Refine.RepExt h (foldRoots acc alpha zs ns ctx fuel) r := by
  obtain ⟨code, shared⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩ := id hc
  induction zs generalizing start acc va cs with
  | nil =>
    rcases Paths.«FixedIxvmKey::fold_roots_fixed».obs (lookup_of_match code) ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, ne, _⟩
    · exact ⟨rfl, hacc⟩
    · exact absurd natV_zero ne
  | cons z zs ih =>
    have canon := count sl
    rw [natListLen, Nat.add_comm 1] at canon ob
    rcases Paths.«FixedIxvmKey::fold_roots_fixed».obs (lookup_of_match code) ob with
      ⟨eq, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, key, call, fold, inc, dec, recur, _⟩
    · exact absurd eq (SysDes.natV_succ_ne_zero canon)
    · obtain ⟨rfl, rfl⟩ := head sl key
      simp only [vkIdsBelow, Bool.and_eq_true, decide_eq_true_eq] at valid
      obtain ⟨rfl, rfl, _⟩ := eval z valid.1 (.inl hfuel) hc call
      obtain ⟨rfl, _⟩ := hacc
      obtain ⟨rfl, _⟩ := halpha
      have same := obs_of_sharedCalls shared (List.mem_append_left _ (by simp [helpers])) fold
      obtain ⟨rfl, hf⟩ := ood_fold_refines same.erase
      rw [natV_add_one inc, SysDes.natV_sub_one dec] at recur
      exact ih (tail sl) valid.2 hf recur

/-- info: 'Refine.Aggr.FixedRoots.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedRoots
