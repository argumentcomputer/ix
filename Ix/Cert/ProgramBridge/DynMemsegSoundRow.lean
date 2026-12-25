import Ix.Cert.ProgramBridge.DynMemsegWit
import Ix.Cert.ProgramBridge.DynMemsegSound

set_option autoImplicit false

/-! # Kernel-Cheap Sparse-Row Check for `RowSatZeros` (Tier C)

A sparse witness row `row : List (Nat × Nat)` (`(col, value)`; unlisted columns read `0`) is
checked against every zero of a circuit. Each zero's product-tree factorization is read from the
read-only witnesses (`mulFactorsW`, affines from `aw` validated by `AffWitOk`, nodes from `nw`
validated by `NodesSparseOk`). For a current-row, transition-free factorization the product of the
factor values on the row must vanish mod `p`.

`rowSatZeros_of_checkRowsW` turns a passing check into `RowSatZeros`. Then
`zeroVars_contains_false_of_checkRowsW` gives, for every column with a nonzero witness value,
`(BoolAnalysis.build …).zeroVars.contains col = false` on the circuit's admission view. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark
open Ix.Cert.MultiStark
open Ix.Cert.ProgramBridge.KeyStructuralCert

/-- Row values of a sparse witness row (`(col, value)` pairs; unlisted columns read `0`). -/
def rowOf (row : List (Nat × Nat)) (col : Nat) : Nat := (row.lookup col).getD 0

/-- Per-zero check: the witnessed factorization of zero node `z` is not a transition-free
current-row product, or its product vanishes on the row. -/
def checkRowZeroW (nw : Radix16 AdmissionSpec.NodeView)
    (aw : Radix16 (Option AdmissionSpec.Affine)) (n : Nat) (row : List (Nat × Nat)) (z : Nat) :
    Bool :=
  match mulFactorsW nw aw n z 0 #[] (n + 1) with
  | some (tc, fs) =>
    tc != 0 || !fs.all AdmissionSpec.Affine.isCurOnly ||
      prodEval (rowOf row) fs.toList % AdmissionSpec.GOLDILOCKS_P_NAT == 0
  | none => false

/-- Sparse-row check over every zero of a circuit. -/
def checkRowsW (nw : Radix16 AdmissionSpec.NodeView) (aw : Radix16 (Option AdmissionSpec.Affine))
    (n : Nat) (zeros : Array Nat) (row : List (Nat × Nat)) : Bool :=
  zeros.toList.all (checkRowZeroW nw aw n row)

/-- A passing sparse-row check establishes `RowSatZeros` for any node/affine arrays the
witnesses agree with. -/
theorem rowSatZeros_of_checkRowsW {nodes : Array AdmissionSpec.NodeView}
    {affs : Array (Option AdmissionSpec.Affine)} {zeros : Array Nat}
    {nw : Radix16 AdmissionSpec.NodeView} {aw : Radix16 (Option AdmissionSpec.Affine)} {n : Nat}
    (hn : nodes.size = n) (haffs : ∀ j < n, affs[j]?.join = aw.getD j none)
    (hnodes : ∀ j < n, ∀ v, nw.get j = some v → nodes[j]? = some v)
    (row : List (Nat × Nat)) (hchk : checkRowsW nw aw n zeros row = true) :
    RowSatZeros nodes zeros affs (rowOf row) := by
  intro z hz fs hcm hcur
  have hz' := List.all_eq_true.mp hchk z hz
  unfold checkRowZeroW at hz'
  split at hz'
  · rename_i tc fs' hmf
    have hgo := mulFactorsW_sound nw aw nodes affs n haffs hnodes (n + 1) z 0 #[] (tc, fs') hmf
    have hcm' : AdmissionSpec.collectMulFactorsExt nodes z affs = some (tc, fs') := by
      unfold AdmissionSpec.collectMulFactorsExt
      rw [hn]
      exact hgo
    rw [hcm] at hcm'
    cases hcm'
    simpa [hcur] using hz'
  · cases hz'

/-- Circuit form: a checked sparse row satisfies the consumed zeros of the admission view. -/
theorem rowSatZeros_of_checkRowsW_key {c : KeyCircuit} {aw : Radix16 (Option AdmissionSpec.Affine)}
    {nw : Radix16 AdmissionSpec.NodeView} {nodesT : SegTree (Node Goldilocks)}
    (hNodes : c.graph.nodes.toList = nodesT.flatten) (hCap : nodesT.length ≤ 2 ^ STR_TRIE_DEPTH)
    (hAffWit : AffWitOk aw 0 nodesT) (hNW : NodesSparseOk nw 0 nodesT)
    (row : List (Nat × Nat)) (hchk : checkRowsW nw aw c.graph.nodes.size c.graph.zeros row = true) :
    RowSatZeros (Pinned.KeyCircuit.toAdmissionView c).nodes
      (Pinned.KeyCircuit.toAdmissionView c).zeros
      (AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false)
      (rowOf row) :=
  rowSatZeros_of_checkRowsW (by simp [Pinned.KeyCircuit.toAdmissionView])
    (computeAffines_join_of_affWit hNodes hCap hAffWit) (nodesSparse_view hNodes hNW) row hchk

/-- **Per-column corollary.** For a circuit with a checked sparse row, every column with a nonzero
witness value survives `BoolAnalysis.build`'s `zeroVars` (hence `ba.dropZeroVars`). -/
theorem zeroVars_contains_false_of_checkRowsW {c : KeyCircuit}
    {aw : Radix16 (Option AdmissionSpec.Affine)} {nw : Radix16 AdmissionSpec.NodeView}
    {nodesT : SegTree (Node Goldilocks)}
    (hNodes : c.graph.nodes.toList = nodesT.flatten) (hCap : nodesT.length ≤ 2 ^ STR_TRIE_DEPTH)
    (hAffWit : AffWitOk aw 0 nodesT) (hNW : NodesSparseOk nw 0 nodesT)
    (row : List (Nat × Nat)) (hchk : checkRowsW nw aw c.graph.nodes.size c.graph.zeros row = true)
    {col : Nat} (hcol : rowOf row col % AdmissionSpec.GOLDILOCKS_P_NAT ≠ 0) :
    (AdmissionSpec.BoolAnalysis.build (Pinned.KeyCircuit.toAdmissionView c).nodes
      (Pinned.KeyCircuit.toAdmissionView c).zeros
      (AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView c).nodes false)).zeroVars.contains
        col = false :=
  zeroVars_contains_false_of_row
    (rowSatZeros_of_checkRowsW_key hNodes hCap hAffWit hNW row hchk) hcol

/-! ## Axiom Fences -/

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.rowSatZeros_of_checkRowsW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rowSatZeros_of_checkRowsW

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.zeroVars_contains_false_of_checkRowsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroVars_contains_false_of_checkRowsW

end Ix.Cert.ProgramBridge.DynamicMemsegCert
