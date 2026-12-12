# Evaluation claims

`Eval(input, output, assumptions)` uses the existing Ixon claim encoding (object format 4).
Both addresses identify ordinary constants; neither is the hash of an entire
environment. There is no new expression object or wire-format version.

The input is a safe body-bearing declaration: a definition, theorem, opaque
declaration, or definition projection. The output is a safe standalone
definition wrapping the expected result, with the input's universe parameter
count and type. For example, an output may be an anonymous definition
`_obj : Nat := 42`.

IxVM verifies the claim by:

1. Typechecking the input and its transitive dependencies. An assumption tree
   may waive dependency checks, but cannot contain the input itself.
2. Authenticating the output constant through the existing constant channel.
   Its universe parameter count must equal the input's, and its decoded,
   erased type must be structurally identical to the input's type.
3. Recursively normalizing the input body with the existing WHNF reducer.
   This includes binder domains and bodies, application arguments, and
   projection operands. The reducer preserves opaque/theorem references and
   the kernel's compact symbolic arithmetic forms.
4. Comparing that normal form structurally with the decoded, erased output
   body. The proposed output is not reduced, and proof irrelevance does not
   make different results interchangeable.
5. Typechecking the output declaration and its transitive dependencies, as a
   `check` claim checks its target: under the claim's role binding, user
   axioms and assumptions. The assumption tree cannot contain the output.

The output check does not rest on type preservation of reduction. An assumed
dependency is not checked, so with assumptions the input's normal form can be
ill-typed even though the input is well typed. The output type must preserve
the input's syntax after table resolution and erasure; a merely
definitionally equal type is rejected. Different table layouts and sharing
choices can still denote the same term.

A claim that names user axioms (the context's axioms tree) also typechecks
every leaf of that tree with its closure, whether or not the input or output
uses it. This holds for `check` and `checkEnv` claims too. A leaf that is also in
the claim's assumption tree is not checked: like any assumption, the claim is
conditional on it, and holds only if that leaf is accepted on its own. Sharded
proving needs this, since a shard's assumptions can hold a user axiom that
another shard owns and checks.

The validator is `erased-lean-v2`, and the claim carries its context (the
specification digest, the role binding's hash and the axioms beyond the
standard three; see the claim formats in [Ixon](Ixon.md)). Eval claims always
validate their binding: only `check` and `checkEnv` may assume it (validator
`erased-lean-v2-assumed`). Resource annotations remain committed in
constant bytes but are erased by the kernel; Eval does not certify resource
admission or resource preservation. It also does not assert that arbitrary
inputs terminate or impose an execution-time bound.

## Verification policy and soundness status

For handwritten `--ixvm-a`, `IxVM.Refinement.Endpoint.circuitComposed_eval_sound`
requires an accepted binding run alongside the evaluation run. Subject to
its scope and collision alternative, it gives a model and definitional
equality. It does not prove that the output is the input's normal form.
The compiled route has no corresponding evaluation theorem.
Accordingly, `ix verify` and `ix compress` **refuse `eval` claims by default**
(`Ix/Cli/ClaimPolicy.lean`); accepting one on `ix verify` requires passing
`--allow-eval-claim` explicitly (`ix compress` accepts only aggregate `checkEnv`
or native-STARK `catalog` proofs).

## Environment bundles

The output can be shipped in an ordinary `.ixe` bundle whose `main` points
to the anonymous definition. Existing `ix pack` closure traversal carries
its referenced constants and literal blobs. A receiver compares `main` with
the output address expected by the claim, then supplies the input and output
closures through the existing witness builder.

The output address commits to its type, value, and definition fields. It is
independent of unrelated environment entries and display metadata. The
bundle is the transport artifact; its whole-file hash is not the eval output.
Bundle assumptions describe missing dependencies and do not automatically
authorize the typing assumptions committed by the claim.

## Host integration and tests

`Ix.Commit.evalClaimWithEnv` compiles both endpoints with the same type and
returns the claim together with the compilation cache containing their bytes.
`evalClaim` retains its existing interface. `#ixeval` uses Lean's
`Meta.reduceAll` to propose a result and prints the claim and digest; it does
not execute IxVM or prove the claim. Lean and IxVM can choose different
normal forms at opacity and symbolic-arithmetic boundaries, so a proposed
claim still needs verification.

The `IxVMTests` `ixvm-eval` (PR fast subset, `ci:ixvm`) and `ixvm-eval-full`
(full 24-term generated arithmetic suite, `ci:nightly-ixvm`) suites cover
reductions, output type and safety checks, malformed/authenticated bytes,
assumptions, dependent and recursive programs, generated arithmetic programs,
and exact FFT-cost pins for successful evaluations. The command regression packs
both endpoints into ordinary bundles before executing its printed claim. These
tests execute Aiur without proving:

```sh
lake build IxVMTests
lake env .lake/build/bin/IxVMTests ixvm-eval
lake env .lake/build/bin/IxVMTests ixvm-eval-full
```
