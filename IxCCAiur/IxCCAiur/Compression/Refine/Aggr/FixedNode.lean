import IxCCAiur.Compression.Refine.Aggr.FixedExecution

/-! # Node reads of a fixed out-of-domain evaluation

The source map is flat across circuits. A successful map read need not be
local to the current circuit. Check each circuit's contiguous slice against
its mirror, including the strict operand bounds needed on recursive calls.
The caller supplies the local bound for the initial node. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedNode

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure
open Refine.StarkVerifier (NodeOk NodesOk)

private def valid (j : Nat) (n : SysNode) : Decidable (SysNodeCanon n ∧ NodeOk j n) := by
  cases n <;> simp only [SysNodeCanon, Canon, NodeOk] <;> infer_instance

private def scan (tbl : FlatIxvmTables) (base : Nat) : Nat → SysNodeList → Bool
  | _, .nil => true
  | j, .cons n rest =>
    match tbl.nodes[base + j]? with
    | none => false
    | some nd =>
      decide (ofNode nd = n) && @decide _ (valid j n) && scan tbl base (j + 1) rest

/-- Check node values as natural numbers before embedding them into the field. -/
def checkNodes (tbl : FlatIxvmTables) (base : Nat) (ns : SysNodeList) : Bool :=
  decide (base + sysNodeListLen ns < p) && scan tbl base 0 ns

variable {s : Source F} {tbl : FlatIxvmTables} {base : Nat} {ns : SysNodeList}

private theorem scan_at {j i : Nat} (ok : scan tbl base j ns = true)
    (hi : i < sysNodeListLen ns) :
    ∃ nd, tbl.nodes[base + (j + i)]? = some nd ∧ ofNode nd = sysNodeLookup ns i ∧
      SysNodeCanon (sysNodeLookup ns i) ∧ NodeOk (j + i) (sysNodeLookup ns i) := by
  induction ns generalizing j i with
  | nil => simp [sysNodeListLen] at hi
  | cons n rest ih =>
    rw [scan] at ok
    split at ok
    · contradiction
    next nd hit =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨eq, good⟩, tail⟩ := ok
      cases i with
      | zero => exact ⟨nd, hit, eq, good⟩
      | succ i =>
        rw [sysNodeListLen] at hi
        rw [show j + (i + 1) = j + 1 + i by omega]
        exact ih tail (i := i) (by omega)

/-- A read in this circuit's range preserves the heap and returns the
mirror node with canonical arguments and strictly earlier operands. -/
def Reads (s : Source F) (base : Nat) (ns : SysNodeList) : Prop :=
  ∀ {i : Nat} {h t : Heap F} {out : SourceValue F} {cs : List (Call F)},
    i < sysNodeListLen ns →
    ObsFn s.world "FixedIxvmKey::key_node" [natV (base + i)] h out t cs →
    t = h ∧ RepSysNode h (sysNodeLookup ns i) out ∧ NodeOk i (sysNodeLookup ns i)

theorem reads
    (map : FixedMaps.checkMap s "FixedIxvmKey::key_node" tbl.nodes (sysNodeV ∘ ofNode) = true)
    (ok : checkNodes tbl base ns = true) : Reads s base ns := by
  intro i h t out cs hi ob
  simp only [checkNodes, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨nd, hit, eq, canon, good⟩ := scan_at ok.2 hi
  rw [Nat.zero_add] at hit good
  have addr : Canon (base + i) := lt_trans (Nat.add_lt_add_left hi _) ok.1
  obtain ⟨rfl, x, hx, rfl⟩ := FixedMaps.read map addr ob
  rw [hit] at hx
  cases hx
  exact ⟨rfl, ⟨congrArg sysNodeV eq, canon⟩, good⟩

private def rows (tbl : FlatIxvmTables) : Nat → List SysCircuit → Bool
  | _, [] => true
  | i, c :: rest =>
    match tbl.circuits[i]? with
    | none => false
    | some row =>
      row.size == 13 && row.getD 1 0 == c.nodeCount &&
      c.nodeCount == sysNodeListLen c.nodes &&
      checkNodes tbl (row.getD 0 0) c.nodes &&
      vkIdsBelow c.zeros c.nodeCount && vkLookupsCovered c.lookups c.nodeCount &&
      rows tbl (i + 1) rest

/-- Bind each circuit to its base and count. Check the roots, multiplicities
and lookup arguments that start evaluations, as well as the recursive edges. -/
def checkCircuits (s : Source F) (tbl : FlatIxvmTables) (C : SysCircuitList) : Bool :=
  FixedMaps.checkMap s "FixedIxvmKey::key_node" tbl.nodes (sysNodeV ∘ ofNode) &&
  FixedMaps.checkMap s "FixedIxvmKey::key_circuit" tbl.circuits FixedMaps.circuitV &&
  decide (tbl.circuits.size < p) && tbl.circuits.size == C.toL.length &&
  rows tbl 0 C.toL

structure Facts (s : Source F) (row : Array Nat) (c : SysCircuit) : Prop where
  size : row.size = 13
  count : row.getD 1 0 = c.nodeCount
  length : c.nodeCount = sysNodeListLen c.nodes
  canon : Canon c.nodeCount
  nodes : NodesOk c.nodes
  reads : Reads s (row.getD 0 0) c.nodes
  zeros : vkIdsBelow c.zeros c.nodeCount = true
  lookups : vkLookupsCovered c.lookups c.nodeCount = true

private theorem row_at {i j : Nat} {xs : List SysCircuit} {c : SysCircuit}
    (map : FixedMaps.checkMap s "FixedIxvmKey::key_node" tbl.nodes (sysNodeV ∘ ofNode) = true)
    (ok : rows tbl j xs = true) (atCircuit : xs[i]? = some c) :
    ∃ row, tbl.circuits[j + i]? = some row ∧ Facts s row c := by
  induction xs generalizing j i with
  | nil => simp at atCircuit
  | cons d rest ih =>
    rw [rows] at ok
    split at ok
    · contradiction
    next row hit =>
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨⟨⟨size, count⟩, len⟩, nds⟩, zs⟩, ls⟩, tail⟩ := ok
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at atCircuit
        subst d
        refine ⟨row, hit, size, count, len, ?_, ?_, reads map nds, zs, ls⟩
        · have small := of_decide_eq_true (Bool.and_eq_true_iff.mp nds).1
          unfold Canon
          omega
        · intro i hi
          obtain ⟨_, _, _, _, good⟩ := scan_at (Bool.and_eq_true_iff.mp nds).2 hi
          rwa [Nat.zero_add] at good
      | succ i =>
        rw [show j + (i + 1) = j + 1 + i by omega]
        exact ih tail (i := i) atCircuit

variable {C : SysCircuitList} {i : Nat} {c : SysCircuit}

theorem facts {row : Array Nat} (ok : checkCircuits s tbl C = true)
    (atCircuit : C.toL[i]? = some c) (hit : tbl.circuits[i]? = some row) :
    Facts s row c := by
  simp only [checkCircuits, Bool.and_eq_true] at ok
  obtain ⟨_, eq, result⟩ := row_at ok.1.1.1.1 ok.2 atCircuit
  rw [Nat.zero_add, hit] at eq
  cases eq
  exact result

/-- Recover the graph for the observed circuit, including the node base in
column zero of the actual circuit table. -/
theorem circuit {h t : Heap F} {out : SourceValue F} {cs : List (Call F)}
    (ok : checkCircuits s tbl C = true) (atCircuit : C.toL[i]? = some c)
    (ob : ObsFn s.world "FixedIxvmKey::key_circuit" [natV i] h out t cs) :
    t = h ∧ ∃ row, tbl.circuits[i]? = some row ∧ out = FixedMaps.circuitV row ∧ Facts s row c := by
  have checked := ok
  simp only [checkCircuits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
  have hi : i < C.toL.length := List.getElem?_eq_some_iff.mp atCircuit |>.choose
  have canon : Canon i := by unfold Canon; omega
  obtain ⟨rfl, row, hit, val⟩ := FixedMaps.read checked.1.1.1.2 canon ob
  exact ⟨rfl, row, hit, val, facts ok atCircuit hit⟩

/-- info: 'Refine.Aggr.FixedNode.reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reads

/-- info: 'Refine.Aggr.FixedNode.circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circuit

end Refine.Aggr.FixedNode
