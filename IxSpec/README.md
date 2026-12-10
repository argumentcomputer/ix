# IxSpec

The specification of four results, each resting on the ones before. A
standalone Lean project with **no external dependencies**, made to be read.

```mermaid
flowchart LR
  K["<b>IxCK</b><br/>a proof checker"] -->|"<b>IxCC → Aiur</b><br/>Lean → Aiur circuits"| V["<b>IxVM</b><br/>IxCK, as a circuit"]
  A["<b>Aiur</b><br/>a circuit compiler"] -->|"<b>IxCC → Aiur</b>"| V
  K -.- K1["accepts only<br/>consistent input"]
  A -.- A1["accepted traces match<br/>source evaluation"]
  V -.- V1["accepts only<br/>what IxCK accepts"]
```

1. **IxCK is sound.** It checks Lean declarations, given as bytes, and whatever
   it accepts is consistent: it never accepts a proof of `False`.
2. **Aiur is sound.** Any execution trace accepted by its grouped circuit
   checker (`plan.checkMemo`) comes from a genuine evaluation of the Aiur
   source program.
3. **IxCC → Aiur does not change what a program means.** Compiling a checked
   Lean constant down to an Aiur circuit preserves its set-theoretic meaning.
4. **So the IxVM is sound and consistent.** The IxVM is IxCK itself, compiled
   by IxCC into an Aiur circuit.

## Start here

Open this folder as the project root in your editor, then open
[`Tour.lean`](Tour.lean). It builds the picture from the ground up in eight
short sections: terms, declarations, the checker, what an accept guarantees,
checking from bytes, Aiur, IxCC → Aiur, and the IxVM.

Its `#check` lines are the main theorems, thirteen of them. Ctrl+click one to
open its statement; from there, ctrl+click any name to reach its definition.
Every `#guard` is a worked example that runs the real definitions and is
verified by the build.

## What is stated here, and what is not

| Result | Theorem | Here |
| --- | --- | --- |
| IxCK accepts only consistent environments | `model_exists`, `checkBytes_has_model` | stated |
| Aiur's grouped circuit checker agrees with source evaluation | `Prepared.depth_grouped_activated_heap_sound` (`…_goldilocks`, `…_bounded_goldilocks`) | stated |
| IxCC's evaluator returns what the kernel means | `Grounded.same` | stated |
| The Aiur circuit IxCC produces agrees with `IxCC.Src` and the kernel | `accepted_nat_sound`, `accepted_enum_sound`, `grounded_accepted_nat_sameDenotation` | stated |
| The IxVM program `verify` accepts only consistent environments | `verify_check_seeds_inhabited` | stated |
| MultiSTARK / FRI cryptographic soundness & compiled IxVM circuit wrapper | proved in the full development (compiled IxVM given two hypotheses) | described in the tour |

The final row requires the cryptographic STARK/FRI layer (`CertiFri`, `Ix.Cert`,
which depends on Mathlib and is left out to keep `IxSpec` dependency-free) and
is not yet unconditional for the shipped IxVM circuit: the tour's final section
names the two hypotheses.

## Build

```sh
lake build
```

Lean `4.34.1`, about a minute the first time on a multi-core machine, with zero
external Lake dependencies (`Aiur/Algebra.lean` provides a minimal standalone
shim for `Field`, `ZMod`, `Nat.Prime`, `CharP`, and `Set`). The build prints
the statement of every `#check` in the tour; `lake build -q` keeps it quiet.

## Layout

| Path | Contents |
| --- | --- |
| [`Tour.lean`](Tour.lean) | The guided tour |
| [`IxSpec/IxCK.lean`](IxSpec/IxCK.lean) | IxCK is sound |
| [`IxSpec/Aiur.lean`](IxSpec/Aiur.lean) | Aiur is sound |
| [`IxSpec/IxCC.lean`](IxSpec/IxCC.lean) | IxCC → Aiur does not change what a program means |
| [`IxSpec/IxVM.lean`](IxSpec/IxVM.lean) | The IxVM is sound and consistent |
| `IxCK/` | The checker's definitions |
| `Aiur/` | Aiur AST, source semantics, circuit compiler, depth pass, grouping, and zero-dependency `Algebra.lean` shim |
| `IxCC/`, `IxCCCorrect/` | The compiler's source language, Fir IR, evaluator, and checks against the kernel |
| `IxCCAiur/` | The IxCC → Aiur lowering, world check, claim definitions, and the IxVM program (`IxVM/`) |
| `Blake3/` | BLAKE3 in plain Lean, which the IxVM program hashes with |

The core checker, admission, Aiur, and IxCC → Aiur definitions are the ones
that run (exercised by the `#guard` checks in [`Tour.lean`](Tour.lean)).
Theorem proofs and non-essential internal IxVM / fast-checker plumbing bodies
are omitted (`sorry`) while preserving every type, inductive, structure,
`abbrev`, and function signature, and the build is configured not to warn about
it.
