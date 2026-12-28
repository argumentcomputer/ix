import IxCC.X86.SafeSteps

/-!
# Typed-machine export exit predicates (`IxCC.X86.StreamSafeDefs`)

`Exit` and the halted-`rax` lemmas factored out of `X86.SafeStepsObject` so
`Xv.Stacking.Proof.Exit` does not pull in `X86.ObjectExecution` / `X86.ELFLink`.
-/

namespace IxCC.X86

/-- A step that halts the typed machine is a top-level `ret`, which reports
`rax`. -/
theorem step_halted_rax {runtime : Runtime} {checked : Checked} {machine : Machine}
    (running : machine.status = .running) {result : Word}
    (halted : (step runtime checked machine).status = .halted result) :
    result = (step runtime checked machine).core.readReg .rax := by
  obtain ⟨block, found, position, term, returns, coreEqual⟩ := Stream.halting_shape runtime machine running halted
  have one := Stream.source_terminator runtime machine running found position
  rcases term with hret | ⟨k, hk, hatRet⟩
  · rw [one, hret] at halted ⊢
    simp only [executeTerminator, returns, Status.halted.injEq] at halted ⊢
    exact halted.symm
  · have hbeq : ((machine.kernel.getD { relRip := 0, flags := {} }).relRip.toNat == k.retOffset) = true :=
      beq_iff_eq.mpr hatRet
    rw [one, hk] at halted ⊢
    simp only [executeTerminator, hbeq, ↓reduceIte, returns, Status.halted.injEq] at halted ⊢
    exact halted.symm

theorem Steps.of_not_running {runtime : Runtime} {checked : Checked} {count : Nat} {before after : Machine}
    (steps : Steps runtime checked count before after) (finished : before.status ≠ .running) : after = before := by
  have same := steps.run_eq
  rw [run_of_not_running _ _ _ _ finished] at same
  exact same.symm

/-- A halted run's status is the `rax` of its final core. -/
theorem Steps.halted_rax {runtime : Runtime} {checked : Checked} {count : Nat} {before after : Machine}
    (steps : Steps runtime checked count before after) (running : before.status = .running) {result : Word}
    (halted : after.status = .halted result) : result = after.core.readReg .rax := by
  induction steps with
  | refl => rw [running] at halted; cases halted
  | @cons before middle after count first rest ih =>
      cases status : middle.status with
      | running => exact ih status halted
      | halted value =>
          have same := rest.of_not_running (by simp [status])
          subst same
          rw [← first] at status halted ⊢
          exact step_halted_rax running halted
      | trapped fault =>
          have same := rest.of_not_running (by simp [status])
          subst same
          rw [status] at halted
          cases halted

/-- How an export ends: halted with status `st` in `rax` and
value `val` in `rdx`, the caller's callee-saved registers and stack pointer
restored, and the caller's return address in its slot. -/
structure Exit (core₀ : Core) (retAddr st val : Word) (after : Machine) : Prop where
  halted : after.status = .halted st
  value : after.core.readReg .rdx = val
  saved : ∀ register ∈ SysV.calleeSaved, after.core.readReg register = core₀.readReg register
  rsp : after.core.readReg .rsp = core₀.readReg .rsp
  slot : after.core.memory.read64? (after.core.readReg .rsp) = .ok retAddr

theorem rsp_not_calleeSaved {register : GPR} (member : register ∈ SysV.calleeSaved) : register ≠ .rsp := by
  intro equal
  subst equal
  simp [SysV.calleeSaved] at member

end IxCC.X86
