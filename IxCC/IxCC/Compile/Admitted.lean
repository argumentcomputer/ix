import IxCC.Compile.Proof

/-! # `compile` with the kernel taken out (`IxCC.Compile.Admitted`)

```text
compileAdmitted : (env : Ixon.V3.Env) → (target : Ixon.Address) → (opts : Options)
    → (acc : Src.KernelFront.Accepted) → Except Err Output
```

`compile` runs the certified kernel twice: at ingress (`Src.KernelFront.accept`, the
whole environment) and after the certificate checker (`seedClosure`, the records the
target and the accepted table reach). An argument-carrying build can instead take
the environment's typing from a `checkEnv` claim, which is what IxVM proves natively,
and evaluate only the rest. `compileAdmitted` is that rest: `compile` on an
environment already decoded (`env`) with the kernel's acceptance supplied (`acc`),
and without the seed-closure check. It runs no type checker and reads no bytes of
the envelope: the decoder's cost (a byte read per position, BLAKE3 of every object)
and the kernel are both outside it.

**What relates it to `compile`** (exactly): if the bytes decode to `env` and the kernel
accepts `env` with `acc` at the options' limits, then `compile` is `checkAdmitted`,
then the seed-closure check, then `build` (`compile_eq_admitted`). So a successful
`compile` is a successful `compileAdmitted` with the same output
(`compileAdmitted_of_compile`), and a successful `compileAdmitted` whose seed-closure
check passes is a successful `compile` with the same output
(`compile_of_compileAdmitted`). The facts an argument has to supply beside an `Eval`
claim of `compileAdmitted` are therefore the decoding, the acceptance and the seed
closure (`IxCCCorrect.CompileAdmitted.AdmissionObligation`, `SeedObligation`).

The definitions repeat `ingressRoots`, `ingressAs` and `check` with the kernel's two
runs removed, step for step, so that the equalities hold by unfolding. -/

set_option autoImplicit false

namespace IxCC.Compile

open IxCC.Recheck

/-! ## The functions -/

/-- **`ingressRoots` after admission**: everything `ingressRoots` does once the
kernel's acceptance has returned `acc` (the mode check, the pins, the discovered
proposals, reach, reading, and the program read against the kernel's reading). -/
def ingressRootsAdmitted (env : Ixon.V3.Env) (chosen : Array (Ixon.Address × Option String))
    (acc : Src.KernelFront.Accepted) : Except Err Input := do
  let pins := Src.KernelFront.pinsOfTable acc.table
  let names := chosen.toList.zipIdx.map fun ((_, n), i) => n.getD s!"root{i}"
  let namedRoots := chosen.zipIdx.map fun ((a, n), i) => (a, some (n.getD s!"root{i}"))
  let hints : Src.Hints := { roots := namedRoots, proposals := Src.AutoHints.discover env pins }
  let records ← (Src.Ingress.reach env (Src.Ingress.Seeds.of hints pins)).mapError fun m =>
    ingressErr "decode" m
  let () ← (Src.KernelFront.defaultModeCheck { acc with eqns := modeCheckEqns hints }).mapError fun r =>
    { stage := .ingress, code := "mode-check", message := r.report }
  let p ← (Src.Ingress.readConsts env records (namedRoots.map (·.1))).mapError fun m =>
    ingressErr "ingress" m
  let p := { p with known := { pins } }
  let p := { p with known := Src.Pinned.known p }
  let rd ← (Src.KernelFront.Reading.build acc p).mapError fun m => ingressErr "faithful" m
  pure { env, hints, program := p, names, kernel := { acc, rd, fe := Ix.Kernel.mkFEnv acc.env } }

/-- **`ingressAs` after decoding and admission**: the target a constant of `env`, then
`ingressRootsAdmitted` with the target, named `name`, as the only root. -/
def ingressAdmittedAs (env : Ixon.V3.Env) (target : Ixon.Address) (name : Option String)
    (acc : Src.KernelFront.Accepted) : Except Err Input := do
  let () ← require (env.consts.contains target)
    (ingressErr "roots" s!"target {target} is not a constant of the environment")
  ingressRootsAdmitted env #[(target, name)] acc

/-- `ingressAdmittedAs` with the root unnamed (`root0`): `ingress` after decoding and
admission. -/
def ingressAdmitted (env : Ixon.V3.Env) (target : Ixon.Address)
    (acc : Src.KernelFront.Accepted) : Except Err Input :=
  ingressAdmittedAs env target none acc

/-- **`check` after decoding and admission, without the seed-closure check**: the
root check, the role table, the function-parameter refusal, and the producer's
certificate through the checker with the inline-round retry. -/
def checkAdmitted (env : Ixon.V3.Env) (target : Ixon.Address) (opts : Options)
    (acc : Src.KernelFront.Accepted) : Except Err Checked := do
  let inp ← ingressAdmittedAs env target opts.name acc
  let () ← require (targetIsRoot inp target)
    (ingressErr "roots" "the ingested program's first root is not the target")
  let roleTable ← orRefuse (ingressErr "kernel" "the environment is not role-bound") inp.env.bindingAddress
  let cfg := Config.forInput {} inp
  let () ← checkFnParams cfg.names inp.program
  let c ← withRetry cfg fun cfg => certify opts.rc cfg inp
  pure { c with inp, roleTable }

/-- **The compiler with the kernel taken out**: `checkAdmitted`, then `build`. -/
def compileAdmitted (env : Ixon.V3.Env) (target : Ixon.Address) (opts : Options)
    (acc : Src.KernelFront.Accepted) : Except Err Output := do
  let c ← checkAdmitted env target opts acc
  build target opts c

/-! ## Equal to `compile`, given the decoding and the acceptance -/

/-- A bind on a success is the continuation (by unfolding; stated so that rewriting never
asks the elaborator to unfold the continuation's checks). -/
theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = (Except.error e : Except ε β) := rfl

theorem pure_eq_ok {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl

theorem mapError_ok_eq {ε ε' α : Type} (f : ε → ε') (a : α) :
    (Except.ok a : Except ε α).mapError f = .ok a := rfl

theorem mapError_error_eq {ε ε' α : Type} (f : ε → ε') (e : ε) :
    (Except.error e : Except ε α).mapError f = .error (f e) := rfl

theorem ingressRoots_eq_admitted {env : Ixon.V3.Env}
    {chosen : Array (Ixon.Address × Option String)} {limits : Ix.Kernel.Admission.Limits}
    {acc : Src.KernelFront.Accepted} (h : Src.KernelFront.accept env limits = .ok acc) :
    ingressRoots env chosen limits = ingressRootsAdmitted env chosen acc := by
  unfold ingressRoots ingressRootsAdmitted
  rw [h]
  rfl

theorem ingressAs_eq_admitted {envBytes : ByteArray} {target : Ixon.Address}
    {name : Option String} {limits : Ix.Kernel.Admission.Limits} {env : Ixon.V3.Env}
    {acc : Src.KernelFront.Accepted}
    (hdec : Recheck.decodeEnvAt envBytes limits = .ok env)
    (hacc : Src.KernelFront.accept env limits = .ok acc) :
    ingressAs envBytes target name limits = ingressAdmittedAs env target name acc := by
  have hroots : ingressRoots env #[(target, name)] limits =
      ingressRootsAdmitted env #[(target, name)] acc := ingressRoots_eq_admitted hacc
  unfold ingressAs ingressAdmittedAs
  rw [hdec]
  show (do let () ← require _ _; ingressRoots env #[(target, name)] limits) = _
  rw [hroots]

theorem ingress_eq_admitted {envBytes : ByteArray} {target : Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {env : Ixon.V3.Env} {acc : Src.KernelFront.Accepted}
    (hdec : Recheck.decodeEnvAt envBytes limits = .ok env)
    (hacc : Src.KernelFront.accept env limits = .ok acc) :
    ingress envBytes target limits = ingressAdmitted env target acc :=
  ingressAs_eq_admitted hdec hacc

/-- **`check` is `checkAdmitted` then the seed-closure check**, given the decoding and
the kernel's acceptance at the options' limits. -/
theorem check_eq_admitted {envBytes : ByteArray} {target : Ixon.Address} {opts : Options}
    {env : Ixon.V3.Env} {acc : Src.KernelFront.Accepted}
    (hdec : Recheck.decodeEnvAt envBytes opts.kernelLimits = .ok env)
    (hacc : Src.KernelFront.accept env opts.kernelLimits = .ok acc) :
    check envBytes target opts = (checkAdmitted env target opts acc >>= fun c =>
      seedClosure c.inp target c.replay.table opts.kernelLimits >>= fun _ => pure c) := by
  unfold check checkAdmitted
  rw [ingressAs_eq_admitted hdec hacc]
  simp only [bind_assoc, pure_bind]

/-- **`compile` is `checkAdmitted`, the seed-closure check, then `build`**, given the
decoding and the kernel's acceptance at the options' limits. -/
theorem compile_eq_admitted {envBytes : ByteArray} {target : Ixon.Address} {opts : Options}
    {env : Ixon.V3.Env} {acc : Src.KernelFront.Accepted}
    (hdec : Recheck.decodeEnvAt envBytes opts.kernelLimits = .ok env)
    (hacc : Src.KernelFront.accept env opts.kernelLimits = .ok acc) :
    compile envBytes target opts = (checkAdmitted env target opts acc >>= fun c =>
      seedClosure c.inp target c.replay.table opts.kernelLimits >>= fun _ => build target opts c) := by
  unfold compile
  rw [check_eq_admitted hdec hacc]
  simp only [bind_assoc, pure_bind]

/-- A successful `compile` is a successful `compileAdmitted`, with the same output. -/
theorem compileAdmitted_of_compile {envBytes : ByteArray} {target : Ixon.Address}
    {opts : Options} {env : Ixon.V3.Env} {acc : Src.KernelFront.Accepted} {out : Output}
    (hdec : Recheck.decodeEnvAt envBytes opts.kernelLimits = .ok env)
    (hacc : Src.KernelFront.accept env opts.kernelLimits = .ok acc)
    (h : compile envBytes target opts = .ok out) :
    compileAdmitted env target opts acc = .ok out := by
  rw [compile_eq_admitted hdec hacc] at h
  obtain ⟨c, hc, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  unfold compileAdmitted
  rw [hc]
  exact h

/-- A successful `compileAdmitted` whose seed-closure check passes is a successful
`compile`, with the same output. -/
theorem compile_of_compileAdmitted {envBytes : ByteArray} {target : Ixon.Address}
    {opts : Options} {env : Ixon.V3.Env} {acc : Src.KernelFront.Accepted} {out : Output}
    (hdec : Recheck.decodeEnvAt envBytes opts.kernelLimits = .ok env)
    (hacc : Src.KernelFront.accept env opts.kernelLimits = .ok acc)
    (hseed : ∀ c, checkAdmitted env target opts acc = .ok c →
      seedClosure c.inp target c.replay.table opts.kernelLimits = .ok ())
    (h : compileAdmitted env target opts acc = .ok out) :
    compile envBytes target opts = .ok out := by
  unfold compileAdmitted at h
  obtain ⟨c, hc, h⟩ := bind_ok h
  rw [compile_eq_admitted hdec hacc, hc, ok_bind]
  show (seedClosure c.inp target c.replay.table opts.kernelLimits >>= fun _ => build target opts c) =
    .ok out
  rw [hseed c hc, ok_bind]
  exact h

/-- **What `checkAdmitted` computed** (`check_sound` without the decoding and the
acceptance): the input is `ingressAdmittedAs`'s (the root named by the options), its
first root is the target, the role table is the environment's, the configuration is the
input's (or that without the retry), and the proved checker accepted the certificate
for the input's program. -/
theorem checkAdmitted_sound {env : Ixon.V3.Env} {target : Ixon.Address} {opts : Options}
    {acc : Src.KernelFront.Accepted} {c : Checked}
    (h : checkAdmitted env target opts acc = .ok c) :
    ingressAdmittedAs env target opts.name acc = .ok c.inp ∧
    (∃ rootId, c.inp.program.roots.head? = some (target, rootId)) ∧
    c.inp.env.bindingAddress = some c.roleTable ∧
    (c.cfg = Config.forInput {} c.inp ∨ c.cfg = (Config.forInput {} c.inp).noRetry) ∧
    c.replay.Accepted c.cfg c.inp.program c.cert c.policy := by
  unfold checkAdmitted at h
  obtain ⟨inp, hing, h⟩ := bind_ok h
  obtain ⟨_, htarget, h⟩ := bind_ok h
  obtain ⟨roleTable, hrole, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨cert, hcert, h⟩ := bind_ok h
  cases h
  refine ⟨hing, targetIsRoot_ok (require_ok htarget), orRefuse_ok hrole, ?_⟩
  rcases withRetry_ok hcert with hc | hc
  · have hs := certify_sound hc
    exact ⟨.inl hs.cfg_eq, by rw [hs.cfg_eq]; exact hs.accepted⟩
  · have hs := certify_sound hc
    exact ⟨.inr hs.cfg_eq, by rw [hs.cfg_eq]; exact hs.accepted⟩

end IxCC.Compile
