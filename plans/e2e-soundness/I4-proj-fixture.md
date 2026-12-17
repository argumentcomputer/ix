# I4: modeled projection function, by execution

Tree: `/home/sam/repos/ix.e2e-soundness`. Everything below was run with `#eval` in a scratch
module (deleted; a copy is at `/tmp/claude-1000/s/931617689106/scratchpad/ModeledProjProbe.lean`).
The permanent fixture is `IxCCAiur/IxCCAiur/IxVM/ModeledProjFixture.lean`. It builds clean, and
its `#guard`s cover only the honest case.

## Input

These are `.anon` kernel declarations with hand-made addresses:

- `S` = `#01ab…`, `S.mk` = `#02ab…`, `S.rec` = `#03ab…`.
- Basis: `.basisDecl .eqK`, `.basisDecl .natK`.
- Advice, each under its `auxKey`:
  - `S._model := Nat`
  - `S.mk._model := fun a => a`
  - `S.rec._model := fun motive mk t => mk t`, plus `S.rec._model.iota_0`
  - `S._model.proj_0 := fun s => s`, at type `S._model → Nat` (honest) or `S._model → S._model` (adversarial)
  - `proj_0.iota : ∀ a, @Eq Nat (proj_0 (mk_m a)) a`
  - optionally the eta theorem `∀ x, x = mk_m (proj_0 x)`
  - every proof is `Eq.refl`.
- Then `.indDecl block 0`.

## The claim-verifier entry: `runCertifiedKernelTrie`, the FinalCheck route

| case | result | projFn `projFnName S 0` | projection table | caps on `S` |
|---|---|---|---|---|
| no model (native) | accepted | none | yes, body `Nat` | eta=true, etaFields=1, sortZ=never |
| honest, with or without the eta theorem | accepted | **none** | none | `{}` (all default) |
| adversarial, with or without the eta theorem | accepted | **none** | none | `{}` |

**Why.** The route is modeled because `S._model` is installed (`FinalCheck.lean:510-516`). That
route calls `checkModeledFO` (`IxCK/Kernel/Checker/NativeFast.lean:2052`), which is proved equal
to `checkModeledFast`, not to `checkModeled`. It only does three things:

- it checks the members against their models;
- it installs the members with caps `{}`;
- it checks the recursors.

It has no capability phase and no projection phase. **So on the IxVM path the suspected bug cannot
occur**: no projection function is ever installed, and nothing reads the projection model's type.

Consequences:

- The final run with the adversarial block that has two recursors is also accepted, with no
  projFn and caps `{}`.
- `D1` (below) is rejected on this route, because `projFnName S 0` does not resolve.

## The reference checker: `checkModeled` and `checkDeclsPure`

`checkDecl` (`Checker.lean:446`) dispatches on the recogniser alone. `S` with one recursor goes
native, even when the advice is present: it is accepted with a table and eta=true. To reach
`checkModeled` I used two inputs:

- **Direct call.** `checkModeled .verified (fueledOps .verified 64)` at the advice environment,
  as `IxCK/Fixtures/MutualPairRen.lean` does.
- **Two-recursor block.** `blockTwoRec` adds a second recursor `#04ab…` with the same type and
  rule, plus its model and its iota theorem. The recogniser declines it, so `checkDeclsPure`
  reaches `checkModeled`.

| case | result | projFn type | caps |
|---|---|---|---|
| honest + eta (direct, and two-recursor) | accepted | `S → Nat` | eta=true |
| adversarial + eta (direct, and two-recursor) | accepted | **`S → S`** | eta=true |
| adversarial, no eta | accepted | **`S → S`** | eta=false |

In every case the rule is `{ctor := S.mk, nfields := 1, fire := plain, rhs := fun (a:Nat) => a}`,
and no table is installed. **The reviewer's suspicion is confirmed for `checkModeled`.**

## Exploitability on the reference checker (adversarial + eta, two-recursor block)

Each probe below is a declaration appended after the block. The definition `r : S → Nat` is
`fun x => S.rec.{1} (fun _ => Nat) (fun a => a) x`.

### D1: subject reduction fails, but only through a direct reference

- Declaration: `def d1 : S := projFnName S 0 (S.mk 0)`.
- Adversarial: **accepted**. `whnf d1 = lit 0`, and the kernel infers `Nat` for that reduct.
- Honest: rejected (type mismatch).
- This is the strongest wrong fact I obtained: subject reduction fails.

### Other probes

- **D5** `def : S := pf (pf (S.mk 0))`: accepted. It whnfs to `pf (lit 0)`, which is stuck, and
  is inferred as `S`.
- **D6** `def : Nat := Nat.succ (pf (S.mk 0))`: rejected (application type mismatch). The type
  barrier between `S` and `Nat` holds.
- **D8** `def : Nat := S.rec (fun _ => Nat) (fun a => succ a) (pf (S.mk 0))`: accepted, and stuck.
  The major whnfs to `lit 0`, no rule fires, and no rescue happens.
- **Eta rescue** on `r x` (x a free variable):
  - honest: `whnf = projFnName S 0 x : Nat`;
  - adversarial: stuck at `S.rec … x`.
  - The rescue's `iotaCerts` against the constructor telescope (`Core.lean` `majorToCtor`) rejects
    the fabricated argument at type `S`.
- **tEta** `∀ x : S, x = S.mk (r x)`, proved by `Eq.refl`:
  - honest: accepted;
  - adversarial: **rejected**, with eta and without it;
  - FinalCheck: accepted natively, rejected modeled.
  - So adversarial advice only loses completeness here.
- **tEta2** `∀ x, x = S.mk (pf x)`: adversarial rejected as ill-typed; honest accepted.

### Why there is no route to `False`

- Kernel-built uses of `projFnName` either pass regardless of the codomain, or reject:
  - `structEtaProjCerts` certifies only `[b]` against the domain;
  - the cross-check against the constructor telescope sits under `mode.ttChecks`, which is
    constantly false, and is absent in `CoreFinal`;
  - the rescue cert rejects.
- The defeq decision `S.mk y ≡ x ⇔ y ≡ pf x` does not depend on `pf`'s type.
- Every result stays consistent with the model reading `S = Nat`.

### Can user terms name `projFnName`?

- Declaring a constant with that key is refused: `keyIsProjFnShapeFO` in `checkConstantValFinal`,
  and the reference checker has the same check.
- Referencing it is allowed at kernel level (D1).
- No frontend emits it: there is no `projFnName` in `IxCK/Kernel/{Frontend,Ingress,Ixon}` or `IxCC`.
- On the wire, `keyOfAddrWith` (`IxonWire.lean:4441`) yields only `.id`, `.role`, or model keys
  (`model`, `iota j`, `projModel i`, `projIota`; `ClaimVerify.lean:4077-4118`). It never yields
  `projFn`.

**Verdict.**

- **Reference checker:** the stored type is wrong, which breaks subject reduction once a
  hand-built term references the constant. No frontend or the wire can reach it, and kernel-built
  terms do not carry the wrong type into acceptance.
- **IxVM / FinalCheck:** not applicable, because nothing is installed.

## Capability flags for block `S`

| route | eta theorem present | absent |
|---|---|---|
| native (any checker) | eta=true (shape) | eta=true |
| reference `checkModeled` | eta=true | eta=false |
| FinalCheck `checkModeledFO` | eta=false, caps `{}` | eta=false, caps `{}` |

`unitlike` was false everywhere; the unitlike theorem is unprovable for a `Nat` model.

- On FinalCheck the prover picks the route by supplying `S._model`, so it decides whether eta
  holds for `S`. tEta shows that acceptance depends on the route.
- The reference checker and FinalCheck install **different** environments for the same
  declarations:
  - one-recursor block with a model: native on the reference checker, modeled on FinalCheck;
  - two-recursor block: projFn and eta on the reference checker, neither on FinalCheck.

## Not determined

- Whether the FinalCheck soundness proof (FinalRef / `checkModeledFast`) accounts for the
  environment differing from `checkDeclsPure`'s on the same input. I did not read those proofs.
- Whether a dependent-field structure could make a codomain mismatch observable without a
  direct reference. The basis has no Sigma, so I did not build that model.
