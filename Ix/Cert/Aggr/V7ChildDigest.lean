import Ix.Cert.Aggr.V7ChildWords
import Mathlib.Tactic.FinCases

/-! # Exact sixteen-word reads and comparisons in the recursive v7 program -/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.IxVMBridge (Digest16)
open IxVM.Refinement (digestValue)
open Obs

variable {s : Checked} {h h' : Heap F} {xs : List F} {v r : Val} {cs : Calls}

def digestAt (xs : List F) (start : Nat) : Digest16 :=
  fun i => xs.getD (start + i.val) 0

private theorem addIndex {i j : Nat} {a : Val}
    (op : evalBinOp .add (natV i) (natV j) = .ok a) : a = natV (i + j) := by
  simpa [evalBinOp, natV] using op.symm

/-- All sixteen returned coordinates come from contiguous, range-checked words. -/
theorem claimDigest {i : Nat} (small : i ≤ 18) (rep : Row h xs v)
    (ob : ObsFn (W s) "AggregationV7::aggr_claim_digest" [v, natV i] h r h' cs) :
    h' = h ∧ r = digestValue (digestAt xs i) ∧ ∀ j, (digestAt xs i j).val < 2^32 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, rfl, e0, a1, e1, a2, e2, a3,
      e3, a4, e4, a5, e5, a6, e6, a7, e7, a8, e8, a9, e9, a10,
      e10, a11, e11, a12, e12, a13, e13, a14, e14, a15, e15, rfl, -⟩ :=
    «AggregationV7::aggr_claim_digest».obs ob
  obtain ⟨rfl, rfl, h0⟩ := claimLimb (by omega) rep e0
  rw [addIndex (j := 1) a1] at e1
  obtain ⟨rfl, rfl, h1⟩ := claimLimb (by omega) rep e1
  rw [addIndex (j := 2) a2] at e2
  obtain ⟨rfl, rfl, h2⟩ := claimLimb (by omega) rep e2
  rw [addIndex (j := 3) a3] at e3
  obtain ⟨rfl, rfl, h3⟩ := claimLimb (by omega) rep e3
  rw [addIndex (j := 4) a4] at e4
  obtain ⟨rfl, rfl, h4⟩ := claimLimb (by omega) rep e4
  rw [addIndex (j := 5) a5] at e5
  obtain ⟨rfl, rfl, h5⟩ := claimLimb (by omega) rep e5
  rw [addIndex (j := 6) a6] at e6
  obtain ⟨rfl, rfl, h6⟩ := claimLimb (by omega) rep e6
  rw [addIndex (j := 7) a7] at e7
  obtain ⟨rfl, rfl, h7⟩ := claimLimb (by omega) rep e7
  rw [addIndex (j := 8) a8] at e8
  obtain ⟨rfl, rfl, h8⟩ := claimLimb (by omega) rep e8
  rw [addIndex (j := 9) a9] at e9
  obtain ⟨rfl, rfl, h9⟩ := claimLimb (by omega) rep e9
  rw [addIndex (j := 10) a10] at e10
  obtain ⟨rfl, rfl, h10⟩ := claimLimb (by omega) rep e10
  rw [addIndex (j := 11) a11] at e11
  obtain ⟨rfl, rfl, h11⟩ := claimLimb (by omega) rep e11
  rw [addIndex (j := 12) a12] at e12
  obtain ⟨rfl, rfl, h12⟩ := claimLimb (by omega) rep e12
  rw [addIndex (j := 13) a13] at e13
  obtain ⟨rfl, rfl, h13⟩ := claimLimb (by omega) rep e13
  rw [addIndex (j := 14) a14] at e14
  obtain ⟨rfl, rfl, h14⟩ := claimLimb (by omega) rep e14
  rw [addIndex (j := 15) a15] at e15
  obtain ⟨rfl, rfl, h15⟩ := claimLimb (by omega) rep e15
  refine ⟨rfl, ?_, ?_⟩
  · rfl
  · intro j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
    · exact h12
    · exact h13
    · exact h14
    · exact h15

private theorem projected {d : Digest16} (i : Fin 16) :
    projectValue (digestValue d) i.val = .ok (.field (d i)) := by
  fin_cases i <;> rfl

private theorem sameAt {a b : Digest16} {x y : Val} {i : Fin 16}
    (ha : projectValue (digestValue a) i.val = .ok x)
    (hb : projectValue (digestValue b) i.val = .ok y)
    (he : x = y) : a i = b i := by
  rw [projected] at ha hb
  exact Value.field.inj ((Except.ok.inj ha).trans (he.trans (Except.ok.inj hb).symm))

/-- No component may differ, including the upper eight limbs and the last limb. -/
theorem assertDigest {a b : Digest16}
    (ob : ObsFn (W s) "AggregationV7::aggr_assert_digest"
      [digestValue a, digestValue b] h r h' cs) :
    h' = h ∧ r = .tuple [] ∧ a = b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, p0, q0, e0, p1, q1, e1, p2, q2, e2, p3,
      q3, e3, p4, q4, e4, p5, q5, e5, p6, q6, e6, p7, q7, e7,
      p8, q8, e8, p9, q9, e9, p10, q10, e10, p11, q11, e11, p12, q12,
      e12, p13, q13, e13, p14, q14, e14, p15, q15, e15, rfl, rfl, -⟩ :=
    «AggregationV7::aggr_assert_digest».obs ob
  refine ⟨rfl, rfl, ?_⟩
  funext i
  fin_cases i
  · exact sameAt p0 q0 e0
  · exact sameAt p1 q1 e1
  · exact sameAt p2 q2 e2
  · exact sameAt p3 q3 e3
  · exact sameAt p4 q4 e4
  · exact sameAt p5 q5 e5
  · exact sameAt p6 q6 e6
  · exact sameAt p7 q7 e7
  · exact sameAt p8 q8 e8
  · exact sameAt p9 q9 e9
  · exact sameAt p10 q10 e10
  · exact sameAt p11 q11 e11
  · exact sameAt p12 q12 e12
  · exact sameAt p13 q13 e13
  · exact sameAt p14 q14 e14
  · exact sameAt p15 q15 e15

end Ix.Cert.Aggr.V7Child
