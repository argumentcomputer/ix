import IxCCAiur.Translate.Slice.Level

/-! # The slice as a root

The last step of the chain, at one function of the slice: every run of the checked source
program's `natListContainsFO` on related arguments that does not time out returns a value
related to the Lean function's result; so a run that returns the encoding of `true` gives the
Lean equation. No shape check and no model enters: the generated theorem produces a run, and
clock monotonicity excludes every other outcome. -/

open IxCC.Translate IxCC.Src IxCC.Sem

namespace IxccSlice

theorem relBool_inj (P : Program) {b b' : Bool} {v : Value} (h : IxccSlice.rel.Bool P b v)
    (h' : IxccSlice.rel.Bool P b' v) : b = b' := by
  cases b <;> cases b'
  · rfl
  · obtain ⟨_, _, _, e, _⟩ := h
    obtain ⟨_, _, _, e', _⟩ := h'
    rw [e] at e'
    simp at e'
  · obtain ⟨_, _, _, e, _⟩ := h
    obtain ⟨_, _, _, e', _⟩ := h'
    rw [e] at e'
    simp at e'
  · rfl

/-- Every run of `natListContainsFO`'s constant on related arguments that does not time out
returns a value related to `natListContainsFO xs n`. -/
theorem natListContainsFO_run (P : Program) (H : Facts P) (xs : List Nat) (n : Nat)
    (vx : Value) (hx : IxccSlice.rel.List P Nat RNat xs vx) {k : Nat} {r : Result Value}
    (hrun : run P k (ixcc_cid% IxccSlice Ix.Kernel.natListContainsFO) [vx, .lit n] = r)
    (hr : r ≠ .timeout) :
    ∃ w, r = .ok w ∧ IxccSlice.rel.Bool P (Ix.Kernel.natListContainsFO xs n) w := by
  have hsat := IxccSlice.sat.Ix.Kernel.natListContainsFO P H xs n
  have hev := EvC.of_eqn_sat (ls := [])
    (ixcc_fact% IxccSlice H Ix.Kernel.natListContainsFO) rfl hsat
  obtain ⟨k0, w, hw, hq⟩ := run_ok_of_evC (vs := [vx, .lit n]) hev
    (And.intro hx (And.intro rfl True.intro))
  exact ⟨w, run_unique hw hrun hr, hq⟩

/-- A run that returns the encoding of `true` gives the Lean equation. -/
theorem natListContainsFO_eq_true (P : Program) (H : Facts P) (xs : List Nat) (n : Nat)
    (vx : Value) (hx : IxccSlice.rel.List P Nat RNat xs vx) {k : Nat}
    (hrun : run P k (ixcc_cid% IxccSlice Ix.Kernel.natListContainsFO) [vx, .lit n] =
      .ok (.con IxccSlice.manifest.boolT [] [] [])) :
    Ix.Kernel.natListContainsFO xs n = true := by
  obtain ⟨w, hw, hq⟩ := natListContainsFO_run P H xs n vx hx hrun (by intro e; cases e)
  cases hw
  exact relBool_inj P hq (hand.relBool_of P true)

end IxccSlice

/-- info: 'IxccSlice.sat.Ix.Kernel.levelEqFO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxccSlice.sat.Ix.Kernel.levelEqFO

/-- info: 'IxccSlice.sat.Ix.Kernel.levelSubstGoFO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxccSlice.sat.Ix.Kernel.levelSubstGoFO

/-- info: 'IxccSlice.natListContainsFO_eq_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxccSlice.natListContainsFO_eq_true
