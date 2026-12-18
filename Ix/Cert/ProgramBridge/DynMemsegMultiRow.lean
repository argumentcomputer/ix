import Ix.Cert.ProgramBridge.DynMemsegSoundRow

set_option autoImplicit false

/-! # Sharded Multi-Row Witness Checker for `zeroVars` Non-Membership (Tier C)

Extends `DynMemsegSoundRow` in two ways needed by large Tier C circuits:
1. **Multiple sparse witness rows in one pass:** positive columns of a single channel tag may be
   mutually disjoint (`s₁ * s₂ = 0`), so no single satisfying row can make all of them nonzero at
   once. `checkMultiRowZeroW` runs `mulFactorsW` once per zero node and checks every row in `rows`.
2. **`SegTree Nat` sharding over `zeros`:** `MultiRowsOk` splits `zeros` into independent leaves
   combined in `O(1)` by `multiRowsOk_node`, keeping every kernel `decide +kernel` obligation small.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open CertiFri CertiFri.P3 CertiFri.P3.Wire CertiFri.Stark
open Ix.Cert.MultiStark
open Ix.Cert.ProgramBridge.KeyStructuralCert

/-- Per-zero multi-row check: `mulFactorsW` succeeds once and either the zero is not a
transition-free current-row product or its factor product vanishes on every witness row. -/
def checkMultiRowZeroW (nw : Radix16 AdmissionSpec.NodeView)
    (aw : Radix16 (Option AdmissionSpec.Affine)) (n : Nat) (rows : List (List (Nat × Nat)))
    (z : Nat) : Bool :=
  match mulFactorsW nw aw n z 0 #[] (n + 1) with
  | some (tc, fs) =>
    tc != 0 || !fs.all AdmissionSpec.Affine.isCurOnly ||
      rows.all (fun row => prodEval (rowOf row) fs.toList % AdmissionSpec.GOLDILOCKS_P_NAT == 0)
  | none => false

/-- Sharded multi-row check over a `SegTree Nat` of circuit zero indices. -/
def checkMultiRowsTree (nw : Radix16 AdmissionSpec.NodeView)
    (aw : Radix16 (Option AdmissionSpec.Affine)) (n : Nat) (rows : List (List (Nat × Nat))) :
    SegTree Nat → Bool
  | .leaf zs => zs.all (checkMultiRowZeroW nw aw n rows)
  | .node l r => checkMultiRowsTree nw aw n rows l && checkMultiRowsTree nw aw n rows r

/-- Compositional per-slice predicate for `checkMultiRowsTree`. -/
def MultiRowsOk (nw : Radix16 AdmissionSpec.NodeView)
    (aw : Radix16 (Option AdmissionSpec.Affine)) (n : Nat) (rows : List (List (Nat × Nat)))
    (zsT : SegTree Nat) : Prop :=
  checkMultiRowsTree nw aw n rows zsT = true

/-- `O(1)` composition rule combining two independently proved `MultiRowsOk` subtrees. -/
theorem multiRowsOk_node {nw : Radix16 AdmissionSpec.NodeView}
    {aw : Radix16 (Option AdmissionSpec.Affine)} {n : Nat} {rows : List (List (Nat × Nat))}
    {l r : SegTree Nat}
    (hl : MultiRowsOk nw aw n rows l) (hr : MultiRowsOk nw aw n rows r) :
    MultiRowsOk nw aw n rows (.node l r) := by
  simp only [MultiRowsOk, checkMultiRowsTree, Bool.and_eq_true]
  exact ⟨hl, hr⟩

private theorem checkMultiRowsTree_flatten (nw : Radix16 AdmissionSpec.NodeView)
    (aw : Radix16 (Option AdmissionSpec.Affine)) (n : Nat) (rows : List (List (Nat × Nat))) :
    ∀ t : SegTree Nat,
      checkMultiRowsTree nw aw n rows t = true →
      ∀ z ∈ t.flatten, checkMultiRowZeroW nw aw n rows z = true
  | .leaf zs, h, z, hz => List.all_eq_true.mp h z hz
  | .node l r, h, z, hz => by
    simp only [checkMultiRowsTree, Bool.and_eq_true] at h
    simp only [SegTree.flatten, List.mem_append] at hz
    rcases hz with hl | hr
    · exact checkMultiRowsTree_flatten nw aw n rows l h.1 z hl
    · exact checkMultiRowsTree_flatten nw aw n rows r h.2 z hr

private theorem checkRowZeroW_of_multi {nw : Radix16 AdmissionSpec.NodeView}
    {aw : Radix16 (Option AdmissionSpec.Affine)} {n : Nat} {rows : List (List (Nat × Nat))}
    {z : Nat} (h : checkMultiRowZeroW nw aw n rows z = true)
    {row : List (Nat × Nat)} (hmem : row ∈ rows) :
    checkRowZeroW nw aw n row z = true := by
  unfold checkMultiRowZeroW at h
  unfold checkRowZeroW
  split at h
  · rename_i tc fs hmf
    rw [hmf]
    simp only [Bool.or_eq_true] at h ⊢
    rcases h with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (List.all_eq_true.mp h3 row hmem)
  · cases h

/-- Every row in a checked `MultiRowsOk` tree passes `checkRowsW`. -/
theorem checkRowsW_of_multiRowsOk {nw : Radix16 AdmissionSpec.NodeView}
    {aw : Radix16 (Option AdmissionSpec.Affine)} {n : Nat} {zeros : Array Nat}
    {zerosT : SegTree Nat} (hZeros : zeros.toList = zerosT.flatten)
    {rows : List (List (Nat × Nat))} (hRows : MultiRowsOk nw aw n rows zerosT)
    {row : List (Nat × Nat)} (hmem : row ∈ rows) :
    checkRowsW nw aw n zeros row = true := by
  unfold checkRowsW
  rw [List.all_eq_true]
  intro z hz
  rw [hZeros] at hz
  exact checkRowZeroW_of_multi (checkMultiRowsTree_flatten nw aw n rows zerosT hRows z hz) hmem

/-- **Multi-row `zeroVars` non-membership:** any column made nonzero by any witness row in a
checked `MultiRowsOk` tree survives `BoolAnalysis.build`'s `zeroVars` (and `dropZeroVars`). -/
theorem zeroVars_contains_false_of_multiRowsOk {c : KeyCircuit}
    {aw : Radix16 (Option AdmissionSpec.Affine)} {nw : Radix16 AdmissionSpec.NodeView}
    {nodesT : SegTree (Node Goldilocks)} {zerosT : SegTree Nat}
    (hNodes : c.graph.nodes.toList = nodesT.flatten) (hCap : nodesT.length ≤ 2 ^ STR_TRIE_DEPTH)
    (hAffWit : AffWitOk aw 0 nodesT) (hNW : NodesSparseOk nw 0 nodesT)
    (hZeros : c.graph.zeros.toList = zerosT.flatten)
    (rows : List (List (Nat × Nat)))
    (hRows : MultiRowsOk nw aw c.graph.nodes.size rows zerosT)
    {row : List (Nat × Nat)} (hmem : row ∈ rows)
    {col : Nat} (hcol : rowOf row col % AdmissionSpec.GOLDILOCKS_P_NAT ≠ 0) :
    (AdmissionSpec.BoolAnalysis.build (Pinned.KeyCircuit.toAdmissionView c).nodes
      (Pinned.KeyCircuit.toAdmissionView c).zeros
      (AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false)).zeroVars.contains
        col = false :=
  zeroVars_contains_false_of_checkRowsW hNodes hCap hAffWit hNW row
    (checkRowsW_of_multiRowsOk hZeros hRows hmem) hcol

/-! ## Axiom Fences -/

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.checkRowsW_of_multiRowsOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkRowsW_of_multiRowsOk

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.zeroVars_contains_false_of_multiRowsOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroVars_contains_false_of_multiRowsOk

end Ix.Cert.ProgramBridge.DynamicMemsegCert
