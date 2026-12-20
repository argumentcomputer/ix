import Ix.Cli.CheckLeanCmd
import Ix.HostAdmission.FileFrameProof
import Ix.Cli.VerifyHostCmd

/-! # Whole-check pin policy

Both paths through the command's pure whole-artifact verdict return an
admission statement only after the selected pin check. Conditional checks
must also return an empty list of user axioms.
-/

namespace Ix.Cli.CheckLeanCmd

open Ix.Kernel Ix.Kernel.Admission Ix.RoleBinding Ix.HostAdmission

open private Ix.Cli.CheckLeanCmd.checkWholeWithCoverage Ix.Cli.CheckLeanCmd.admitWholeWithCoverage
  Ix.Cli.CheckLeanCmd.certifiedVerdictWithCoverage
  Ix.Cli.CheckLeanCmd.WholeCoverage from Ix.Cli.CheckLeanCmd

variable {p : PreparedInput} {selection : CheckLeanTargets.Selection} {cap : Option Nat}
  {result : ArtifactAdmission} {statement : Statement} {coverage : Ix.Cli.CheckLeanCmd.WholeCoverage}

private theorem passed {ε α : Type} {x : Except ε α} {f : ε → DriverError} {v : α}
    (h : x.mapError f = .ok v) : x = .ok v := by
  cases x <;> cases h
  rfl

private theorem verdict {artifact : Ixon.Env} {limits : Limits} {run : Run artifact limits}
    (h : Ix.Cli.CheckLeanCmd.certifiedVerdictWithCoverage artifact run =
      .ok (some (result, some statement, coverage))) :
    statementOf artifact limits run = .ok statement ∧ result = ArtifactAdmission.ofRun run := by
  unfold Ix.Cli.CheckLeanCmd.certifiedVerdictWithCoverage at h
  obtain ⟨_, derived, h⟩ := bind_ok h
  cases h
  exact ⟨passed derived, rfl⟩

private theorem admitted_fidelity (V : Type u) [SetTheory V]
    (h : Ix.Cli.CheckLeanCmd.admitWholeWithCoverage p selection cap =
      .ok (some (result, some statement, coverage))) :
    wholeEntry p selection cap = .ok true ∧
    ∃ checked : Checked statement p.parts.env p.settings.limits,
      result = ArtifactAdmission.ofRun checked.run ∧ PinnedFidelity V p.pins checked := by
  unfold Ix.Cli.CheckLeanCmd.admitWholeWithCoverage at h
  obtain ⟨whole, entry, h⟩ := bind_ok h
  cases whole with
  | false => cases h
  | true =>
    refine ⟨entry, ?_⟩
    split at h
    case isFalse => cases h
    split at h
    · split at h
      · obtain ⟨receipt, accepted, out⟩ := bind_ok h
        split at out
        · rename_i noAxioms
          obtain ⟨derived, eq⟩ := verdict out
          exact ⟨⟨_, derived⟩, eq, conditionalTiered_fidelity V (passed accepted) noAxioms derived⟩
        · cases out
      · obtain ⟨receipt, accepted, out⟩ := bind_ok h
        split at out
        · rename_i noAxioms
          obtain ⟨derived, eq⟩ := verdict out
          exact ⟨⟨_, derived⟩, eq, conditional_fidelity V (passed accepted) noAxioms derived⟩
        · cases out
    · obtain ⟨⟨_, checked⟩, accepted, out⟩ := bind_ok h
      cases out
      exact ⟨checked, rfl, certify_fidelity V (passed accepted)⟩

theorem checkWholeWithCoverage_fidelity (V : Type u) [SetTheory V]
    (h : Ix.Cli.CheckLeanCmd.checkWholeWithCoverage p selection cap =
      .ok (some (result, some statement, coverage))) :
    wholeEntry p selection cap = .ok true ∧
    ∃ checked : Checked statement p.parts.env p.settings.limits,
      result = ArtifactAdmission.ofRun checked.run ∧ FileFidelity V p.parts.backing p.pins checked := by
  unfold Ix.Cli.CheckLeanCmd.checkWholeWithCoverage at h
  obtain ⟨out, accepted, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · split at h
    case isFalse => cases h
    rename_i frame
    cases h
    obtain ⟨whole, checked, eq, fidelity⟩ := admitted_fidelity V accepted
    exact ⟨whole, checked, eq, FileFrame.check_covers frame, fidelity⟩
  · rename_i miss
    cases h
    exact (miss _ _ _ rfl).elim

theorem checkWhole_fidelity (V : Type u) [SetTheory V]
    (h : checkWhole p selection cap = .ok (some (result, some statement))) :
    wholeEntry p selection cap = .ok true ∧
    ∃ checked : Checked statement p.parts.env p.settings.limits,
      result = ArtifactAdmission.ofRun checked.run ∧ FileFidelity V p.parts.backing p.pins checked := by
  unfold checkWhole at h
  cases eq : Ix.Cli.CheckLeanCmd.checkWholeWithCoverage p selection cap with
  | error => rw [eq] at h; cases h
  | ok x =>
    rw [eq] at h
    rcases x with _ | ⟨verdict, s, cov⟩
    · cases h
    cases h
    exact checkWholeWithCoverage_fidelity V eq

/-- The CLI never selects the unpinned mode. Trust anchors remain pinned
even when custom literal support is allowed. -/
theorem rolePins_pinned {allowCustom : Bool} {table : RoleTable}
    (h : Pinned (rolePins allowCustom) table) :
    ∃ reference, Reader.defaultTable = .ok reference ∧
      table.PinnedRoles Role.trustAnchorsPinned reference ∧
      (allowCustom = false → table.PinnedTo reference) := by
  cases allowCustom with
  | false =>
    obtain ⟨reference, hr, all⟩ := h
    exact ⟨reference, hr, fun r mem => all r (List.mem_append_right _ mem), fun _ => all⟩
  | true =>
    obtain ⟨reference, hr, anchors⟩ := h
    exact ⟨reference, hr, anchors, nofun⟩

theorem checkWhole_rolePins (V : Type u) [SetTheory V] {allowCustom : Bool}
    (configured : p.pins = rolePins allowCustom)
    (h : checkWhole p selection cap = .ok (some (result, some statement))) :
    ∃ checked : Checked statement p.parts.env p.settings.limits,
      result = ArtifactAdmission.ofRun checked.run ∧ FileFidelity V p.parts.backing p.pins checked ∧
      ∃ reference, Reader.defaultTable = .ok reference ∧
        checked.run.prepared.table.PinnedRoles Role.trustAnchorsPinned reference ∧
        (allowCustom = false → checked.run.prepared.table.PinnedTo reference) := by
  obtain ⟨_, checked, eq, fidelity⟩ := checkWhole_fidelity V h
  exact ⟨checked, eq, fidelity, rolePins_pinned (configured ▸ fidelity.admitted.2.1)⟩

end Ix.Cli.CheckLeanCmd

#guard_kernel_axioms Ix.Cli.CheckLeanCmd.checkWholeWithCoverage_fidelity
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Cli.CheckLeanCmd.checkWhole_fidelity
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Cli.CheckLeanCmd.checkWhole_rolePins
  [propext, Classical.choice, Quot.sound]

namespace Ix.Cli.VerifyHostCmd

open Ix.HostAdmission Ix.Kernel Ix.Kernel.Admission

/-- In either format the verifier reruns admission with the local policy,
authenticates the addressed statement and checks its file spans. -/
theorem verifyFile_fidelity (V : Type u) [SetTheory V] {checker : Option Address}
    {address : Address} {bytes file : ByteArray} {artifact : Ixon.Env}
    {limits : Limits} {pins : RolePins} {statement : Statement}
    {checked : Checked statement artifact limits}
    (h : verifyFile checker address bytes file artifact limits pins = .ok ⟨statement, checked⟩) :
    Address.admissionHash bytes = address ∧ FileFidelity V file pins checked := by
  unfold verifyFile at h
  cases checker <;> dsimp only at h
  all_goals
    obtain ⟨out, passed, h⟩ := bind_ok h
    split at h
    case isFalse => cases h
    rename_i frame
    cases h
    have spans := FileFrame.check_covers frame
  · obtain ⟨digest, _, result⟩ := verifyAddressed_fidelity V passed
    exact ⟨digest, spans, result⟩
  · obtain ⟨digest, _, _, _, result⟩ := V2.verifyAddressed_fidelity V passed
    exact ⟨digest, spans, result⟩

end Ix.Cli.VerifyHostCmd

#guard_kernel_axioms Ix.Cli.VerifyHostCmd.verifyFile_fidelity [propext, Classical.choice, Quot.sound]

namespace Ix.Cli.CheckLeanCmd

open Ix.Kernel.Admission

open private Ix.Cli.CheckLeanCmd.checkWholeWithCoverage Ix.Cli.CheckLeanCmd.admitWholeWithCoverage from Ix.Cli.CheckLeanCmd

/-- Only an uncapped whole selection on a bound, closed artifact can
reach either form of whole-artifact verdict. -/
theorem wholeEntry_scope {p : PreparedInput} {selection : CheckLeanTargets.Selection}
    {cap : Option Nat} (h : wholeEntry p selection cap = .ok true) :
    p.bound = true ∧ selection = .all ∧ cap = none ∧ p.parts.env.assumptions.isEmpty = true := by
  unfold wholeEntry at h
  split at h
  · rename_i full
    split at h
    · rename_i closed
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at full
      refine ⟨full.1.1, ?_, full.2, closed⟩
      cases selection
      · rfl
      · cases full.1.2
    · cases h
  · cases h

/-- A selection, cap or missing binding disables the whole entry before
the kernel or receipt code can run, even in the user-axiom mode. -/
theorem checkWhole_no_subset {p : PreparedInput} {selection : CheckLeanTargets.Selection}
    {cap : Option Nat}
    (partialRun : p.bound = false ∨ selection ≠ .all ∨ cap ≠ none) :
    checkWhole p selection cap = .ok none := by
  have scope : (p.bound && selection.isWhole && cap.isNone) = false := by
    rcases partialRun with unbound | selected | capped
    · simp [unbound]
    · cases selection <;> simp_all [CheckLeanTargets.Selection.isWhole]
    · cases cap <;> simp_all
  have disabled : wholeEntry p selection cap = .ok false := by
    simp [wholeEntry, scope, pure, Except.pure]
  simp only [checkWhole, Ix.Cli.CheckLeanCmd.checkWholeWithCoverage,
    Ix.Cli.CheckLeanCmd.admitWholeWithCoverage, disabled, bind, Except.bind]
  rfl

/-- A zero exit for a requested whole check cannot come from the worker
pool alone, including when declines were allowed. -/
theorem runExit_whole {report : CheckReport} {host declined : Bool}
    (ok : runExit report true host declined = 0) :
    report.artifactAdmission.isSome = true ∧ declined = false ∧
    (host = true → report.hostStatement.isSome = true) ∧
    report.conditionalOn.isEmpty = true ∧ report.failures.isEmpty = true ∧ report.tier.active = false := by
  unfold runExit at ok
  repeat' split at ok
  all_goals try cases ok
  all_goals
    simp_all only [Bool.not_eq_true', Bool.and_eq_true, Bool.or_eq_true, Bool.true_and,
      not_or, not_and, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]
    rename_i _ _ hostOK wholeOK _ _
    exact ⟨wholeOK.2, trivial, hostOK, trivial, trivial, trivial⟩

end Ix.Cli.CheckLeanCmd

#guard_kernel_axioms Ix.Cli.CheckLeanCmd.checkWhole_no_subset [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Cli.CheckLeanCmd.runExit_whole [propext]
