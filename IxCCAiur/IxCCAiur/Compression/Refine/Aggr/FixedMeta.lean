import IxCCAiur.Compression.Refine.Aggr.FixedNode

/-! # Link all projections of an observed circuit to its decoded metadata -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedMeta

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure
open private proj from IxCCAiur.Compression.Refine.Aggr.FixedPinRows

private def Matches (row : Array Nat) (c : SysCircuit) : Prop :=
  SysCircuitCanon c ∧ row.getD 3 0 = natListLen c.zeros ∧ row.getD 4 0 = c.maxDegree ∧
  row.getD 6 0 = sysLookupListLen c.lookups ∧ row.getD 7 0 = c.lookupGroupSize ∧
  row.getD 8 0 = c.mainWidth ∧ row.getD 9 0 = c.prepWidth ∧
  row.getD 10 0 = c.prepHeight ∧ row.getD 11 0 = c.stage2Width

private instance (row : Array Nat) (c : SysCircuit) : Decidable (Matches row c) := by
  unfold Matches SysCircuitCanon Canon
  infer_instance

private def scan (tbl : FlatIxvmTables) : Nat → List SysCircuit → Bool
  | _, [] => true
  | j, c :: cs =>
    match tbl.circuits[j]? with
    | none => false
    | some row => decide (Matches row c) && scan tbl (j + 1) cs

def check (s : Source F) (tbl : FlatIxvmTables) (C : SysCircuitList) : Bool :=
  FixedNode.checkCircuits s tbl C && scan tbl 0 C.toL

variable {s : Source F} {tbl : FlatIxvmTables} {C : SysCircuitList} {i : Nat} {c : SysCircuit}

private theorem matchesAt {j : Nat} {xs : List SysCircuit} {row : Array Nat}
    (ok : scan tbl j xs = true) (atCircuit : xs[i]? = some c)
    (hit : tbl.circuits[j + i]? = some row) : Matches row c := by
  induction xs generalizing i j with
  | nil => simp at atCircuit
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [Nat.add_zero] at hit
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atCircuit
      subst x
      simp only [scan, hit, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact ok.1
    | succ i =>
      rw [scan] at ok
      split at ok
      · contradiction
      rw [show j + (i + 1) = j + 1 + i by omega] at hit
      exact ih (Bool.and_eq_true_iff.mp ok).2 atCircuit hit

/-- Resolve the eleven projections used by the out-of-domain loop.
The three bases remain offsets into the same row's checked slices. -/
theorem read {h t : Heap F} {cs : List (Call F)}
    {out base zeros nzeros md lookup nlk k mw pw ph s2w : SourceValue F}
    (ok : check s tbl C = true) (atCircuit : C.toL[i]? = some c)
    (ob : ObsFn s.world "FixedIxvmKey::key_circuit" [natV i] h out t cs)
    (p0 : projectValue out 0 = .ok base) (p2 : projectValue out 2 = .ok zeros)
    (p3 : projectValue out 3 = .ok nzeros) (p4 : projectValue out 4 = .ok md)
    (p5 : projectValue out 5 = .ok lookup) (p6 : projectValue out 6 = .ok nlk)
    (p7 : projectValue out 7 = .ok k) (p8 : projectValue out 8 = .ok mw)
    (p9 : projectValue out 9 = .ok pw) (p10 : projectValue out 10 = .ok ph)
    (p11 : projectValue out 11 = .ok s2w) :
    t = h ∧ ∃ row, tbl.circuits[i]? = some row ∧ SysCircuitCanon c ∧
      base = natV (row.getD 0 0) ∧ zeros = natV (row.getD 2 0) ∧
      nzeros = natV (natListLen c.zeros) ∧ md = natV c.maxDegree ∧
      lookup = natV (row.getD 5 0) ∧ nlk = natV (sysLookupListLen c.lookups) ∧
      k = natV c.lookupGroupSize ∧ mw = natV c.mainWidth ∧ pw = natV c.prepWidth ∧
      ph = natV c.prepHeight ∧ s2w = natV c.stage2Width := by
  obtain ⟨nodes, metadata⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨rfl, row, hit, rfl, facts⟩ := FixedNode.circuit nodes atCircuit ob
  obtain ⟨canon, z, degree, nl, group, m, p, height, stage⟩ :=
    matchesAt metadata atCircuit (row := row) (by simpa using hit)
  have size := facts.size
  refine ⟨rfl, row, hit, canon, ?_⟩
  rw [← z, ← degree, ← nl, ← group, ← m, ← p, ← height, ← stage]
  exact ⟨proj (by omega) p0, proj (by omega) p2, proj (by omega) p3,
    proj (by omega) p4, proj (by omega) p5, proj (by omega) p6, proj (by omega) p7,
    proj (by omega) p8, proj (by omega) p9, proj (by omega) p10, proj (by omega) p11⟩

/-- info: 'Refine.Aggr.FixedMeta.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms read

end Refine.Aggr.FixedMeta
