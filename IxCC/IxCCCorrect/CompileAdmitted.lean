import IxCCCorrect.CompileCertified
import IxCC.Compile.Admitted

/-! # The certified route with admission supplied (`IxCCCorrect.CompileAdmitted`)

The admission split of an argument-carrying build: a `checkEnv` claim stands for the
environment's typing, and an `Eval` claim is about the rest of the compiler,
`compileAdmittedCertified env target opts acc` (`Compile.compileAdmitted` and the shape
decision of `compileCertified`): no type checker runs in it and no byte of the
envelope is read.

**What the split needs from the other side**, as propositions:

* `AdmissionObligation envBytes env limits acc`: the bytes decode to `env` and the
  certified kernel accepts `env` at `limits` with exactly `acc`.
* `SeedObligation env target opts acc`: the seed-closure check (the kernel's logical
  entry on the records the target and the accepted table reach, under the committed
  prelude and default role table) passes on whatever `Compile.checkAdmitted` returns.

**The theorem** (`compileAdmittedCertified_sound`): under both obligations, a successful
`compileAdmittedCertified` is a successful `compileCertified` on the bytes with the
same output (`compileCertified_eq_admitted`), so `compileCertified_sound` applies:
the claim names the target and the options, binds the file, and `CompiledSound`
holds of it, with no escape. Nothing is weakened: the conclusion is
`compileCertified_sound`'s, and the obligations are exactly the two kernel runs
`compile` makes.

**What discharging the obligations takes** (the IxVM workstream's part, not proved
here). An IxVM `checkEnv` proof states that every constant of the environment with
root `R` is well typed under the binding `B` (IxVM's consistency theorem, relative to
the certified Lean model). `AdmissionObligation` is about IxCK's `accept` instead, and
names its output `acc`. Two routes:
1. a bridge theorem: an IxVM `checkEnv` verdict on `R` for a decoding `env` with
   root `R` implies that IxCK's `accept env limits` succeeds (IxCK complete relative
   to IxVM on the records, within the limits) with an `acc` that is a function of
   `env` computable without type checking (the reading and installation the tiered
   entry performs); the same for the seed closure, a subset of the records under the
   committed default table, which the environment's table must restrict;
2. or, better, the statements restated in the model's terms: `CompiledAs` and the
   grounding's `Admits` ask for `accept … = .ok acc`, but what they use of it is that
   `acc.env` is the accepted reading of the records and has models. If they asked for
   "every record of `env` denotes in the certified model" (which IxCK's `accept_spec`
   and IxVM's consistency theorem both give), the `checkEnv` claim would discharge it
   directly and IxCK would leave the argument altogether. That restatement belongs to
   the statement library's owners. -/

set_option autoImplicit false

namespace IxCC.Correct

/-- **The admission obligation**: the bytes decode to `env`, and the certified kernel
accepts `env` at `limits`, returning `acc`. -/
def AdmissionObligation (envBytes : ByteArray) (env : Ixon.V3.Env)
    (limits : Ix.Kernel.Admission.Limits) (acc : Src.KernelFront.Accepted) : Prop :=
  Ixon.V3.decodeAnonymousEnv envBytes = .ok env ∧ Src.KernelFront.accept env limits = .ok acc

/-- **The seed-closure obligation**: on whatever `checkAdmitted` returns, the
seed-closure check `compile` runs after the checker passes. -/
def SeedObligation (env : Ixon.V3.Env) (target : Ixon.Address) (opts : Compile.Options)
    (acc : Src.KernelFront.Accepted) : Prop :=
  ∀ c, Compile.checkAdmitted env target opts acc = .ok c →
    ∃ a, CompileClaim.checkSeedClosure c.inp target c.replay.table opts.kernelLimits = .ok a

/-- **The certified route's compiler with admission supplied**: `compileCertified` with
`Compile.check` replaced by `Compile.checkAdmitted`. -/
def compileAdmittedCertified (env : Ixon.V3.Env) (target : Ixon.Address)
    (opts : Compile.Options) (acc : Src.KernelFront.Accepted) : Except Decline Compile.Output := do
  let c ← (Compile.checkAdmitted env target opts acc).mapError Decline.compile
  let out ← (Compile.build target opts c).mapError Decline.compile
  let () ← shapeDecide c.replay (paramsOf opts.kind out.claim.arity)
  pure out

theorem seedClosure_of_obligation {env : Ixon.V3.Env} {target : Ixon.Address}
    {opts : Compile.Options} {acc : Src.KernelFront.Accepted}
    (hseed : SeedObligation env target opts acc) {c : Compile.Checked}
    (hc : Compile.checkAdmitted env target opts acc = .ok c) :
    Compile.seedClosure c.inp target c.replay.table opts.kernelLimits = .ok () := by
  obtain ⟨a, ha⟩ := hseed c hc
  unfold Compile.seedClosure
  rw [ha]
  rfl

/-- **Equal to `compileCertified`** under the two obligations. -/
theorem compileCertified_eq_admitted {envBytes : ByteArray} {env : Ixon.V3.Env}
    {target : Ixon.Address} {opts : Compile.Options} {acc : Src.KernelFront.Accepted}
    (hobl : AdmissionObligation envBytes env opts.kernelLimits acc)
    (hseed : SeedObligation env target opts acc) :
    compileCertified envBytes target opts = compileAdmittedCertified env target opts acc := by
  -- Rewrites only (no `simp`): the kernel re-checks a `simp only [ok_bind]` proof here by
  -- unfolding the checker's continuation, past its recursion limit.
  cases hc : Compile.checkAdmitted env target opts acc with
  | error e =>
    have hcheck : Compile.check envBytes target opts = .error e := by
      rw [Compile.check_eq_admitted hobl.1 hobl.2, hc, Compile.error_bind]
    unfold compileCertified compileAdmittedCertified
    rw [hcheck, hc]
  | ok c =>
    have hcheck : Compile.check envBytes target opts = .ok c := by
      rw [Compile.check_eq_admitted hobl.1 hobl.2, hc, Compile.ok_bind]
      show (Compile.seedClosure c.inp target c.replay.table opts.kernelLimits >>= fun _ => pure c) = _
      rw [seedClosure_of_obligation hseed hc, Compile.ok_bind]
      rfl
    unfold compileCertified compileAdmittedCertified
    rw [hcheck, hc]

/-- **The theorem of the certified route, with admission supplied.** Under the two
obligations, a successful `compileAdmittedCertified` has `compileCertified_sound`'s
conclusion: the claim names the target and the options, its digest is the file's, and
`CompiledSound` holds of the claim, the environment's bytes and the file. -/
theorem compileAdmittedCertified_sound {envBytes : ByteArray} {env : Ixon.V3.Env}
    {target : Ixon.Address} {opts : Compile.Options} {acc : Src.KernelFront.Accepted}
    {out : Compile.Output}
    (hobl : AdmissionObligation envBytes env opts.kernelLimits acc)
    (hseed : SeedObligation env target opts acc)
    (h : compileAdmittedCertified env target opts acc = .ok out) :
    out.claim.target = target ∧ out.claim.options = opts ∧
    Binds out.claim out.exe ∧ CompiledSound out.claim envBytes out.exe :=
  compileCertified_sound (by rw [compileCertified_eq_admitted hobl hseed]; exact h)

/-- Conversely, a successful `compileCertified` is a successful
`compileAdmittedCertified` on its decoding and acceptance (no seed obligation needed:
`compileCertified` ran the check). -/
theorem compileAdmittedCertified_of_compileCertified {envBytes : ByteArray}
    {env : Ixon.V3.Env} {target : Ixon.Address} {opts : Compile.Options}
    {acc : Src.KernelFront.Accepted} {out : Compile.Output}
    (hobl : AdmissionObligation envBytes env opts.kernelLimits acc)
    (h : compileCertified envBytes target opts = .ok out) :
    compileAdmittedCertified env target opts acc = .ok out := by
  unfold compileCertified at h
  rw [Compile.check_eq_admitted hobl.1 hobl.2] at h
  obtain ⟨c, hc, h⟩ := except_bind_ok h
  have hc' := except_mapError_ok hc
  obtain ⟨c', hc'', hseed⟩ := Compile.bind_ok hc'
  obtain ⟨_, -, hpure⟩ := Compile.bind_ok hseed
  simp only [pure, Except.pure, Except.ok.injEq] at hpure
  subst hpure
  unfold compileAdmittedCertified
  rw [hc'', Compile.mapError_ok_eq, Compile.ok_bind]
  exact h

end IxCC.Correct
