import IxCCTests.EvalCert.RecheckFibEval
import IxCCTests.EvalCert.KernelRfl

/-! # The intermediate certificate as a theorem a `check` claim certifies

IxVM's consistency theorem (PR #678) covers `check` and `checkEnv` claims, not `Eval` claims:
`ix verify` says of an `Eval` proof that no theorem states the output is the input's normal
form. An evaluation lifts into a type. `run_eq_rfl : input = output` is the closed equation
"the certificate checker's run on the committed fib artifact (`Recheck.run`, its object read
as `Nat`s) is exactly the object's 2032 bytes" (`RecheckFib.input`, `RecheckFib.output`, the
endpoints of the `Eval` claim), proved by `Eq.refl` (`kernel_rfl`: the kernel's
definitional-equality check reduces the run); `RecheckFib.input_eq_output` is the same equation
proved by `decide +kernel` (the kernel reduces the decision `decide (input = output)` to `true`).

**Why a proved `check` claim of either certifies the bytes.** The consistency theorem gives the
claim's environment, this theorem included, a model, in which the equation holds. Both sides
are closed; `output` is a literal of a type with decidable equality
(`Except Recheck.Err (List Nat)`), and `input` reduces to a closed literal (the run's true
value) as well, so the environment also proves `input = v` by computation. Were `v` another
literal than `output`'s, the environment would prove the two distinct literals equal, hence
`False` by the decision procedure, and would have no model. So the run's value is `output`'s
literal. The one condition: the theorem is a CLOSED equation between a computation and a
literal of a type with decidable equality (no free variables, no hypotheses, nothing assumed
about the computation's result). An `Eval` claim stays useful as a fast pre-check.

The claim is formed modulo the same assumptions as the `Eval` claim (every constant the two
endpoints reach, their typing assumed), so the theorem's own constants (its auxiliary lemma,
`Eq.refl` or the decision's instances) are checked, never assumed
(`IxManualTests evalcert-claim` with `IX_EVC_CHECK`). The negative control is the same theorem
with `output` replaced by `outputWrong` (byte 1000 changed), which Lean and `ix compile` refuse
to produce, so it is forged on the compiled environment (`IxManualTests evalcert-forge`).
Manual: compiled by `ix compile` for the evaluation-certificate lane. -/

namespace IxCCTests.EvalCert.RecheckFib

/-- The checker's run on the committed fib artifact produces exactly the object's bytes, by
`Eq.refl`: the kernel's definitional-equality check reduces the run. -/
theorem run_eq_rfl : input = output := by kernel_rfl

end IxCCTests.EvalCert.RecheckFib
