# IxSpec

The specification of three results, each resting on the one before. A
standalone Lean project with no dependencies, made to be read.

```mermaid
flowchart LR
  K["<b>IxCK</b><br/>a proof checker"] -->|"<b>IxCC</b>, a compiler"| V["<b>IxVM</b><br/>IxCK, as a circuit"]
  K -.- K1["accepts only<br/>consistent input"]
  V -.- V1["accepts only<br/>what IxCK accepts"]
```

1. **IxCK is sound.** It checks Lean declarations, given as bytes, and whatever
   it accepts is consistent: it never accepts a proof of `False`.
2. **IxCC does not change what a program means.** What its compiled output
   computes is what the logic says the program denotes.
3. **So the IxVM is sound and consistent.** The IxVM is IxCK itself, compiled by
   IxCC into a circuit.

## Start here

Open this folder as the project root in your editor, then open
[`Tour.lean`](Tour.lean). It builds the picture from the ground up in seven
short sections: terms, declarations, the checker, what an accept guarantees,
checking from bytes, IxCC, the IxVM.

Its `#check` lines are the main theorems, seven of them. Ctrl+click one to open
its statement; from there, ctrl+click any name to reach its definition. Every
`#guard` is a worked example that runs the real definitions and is verified by
the build.

## What is stated here, and what is not

| Result | Theorem | Here |
| --- | --- | --- |
| IxCK accepts only consistent environments | `model_exists`, `checkBytes_has_model` | stated |
| IxCC's evaluator returns what the kernel means | `Grounded.same` | stated |
| The circuit IxCC produces agrees with that evaluator | proved in the full development | described in the tour |
| The IxVM program `verify` accepts only consistent environments | `verify_check_seeds_inhabited` | stated |
| The compiled IxVM circuit does too | proved given two hypotheses | described in the tour |

The two rows that are only described need the circuit layer to be stated, and
this project leaves it out. The last row is not yet unconditional: the tour's
final section names the two hypotheses.

## Build

```sh
lake build
```

Lean `4.34.1`, about a minute the first time on a multi-core machine. The build prints the statement of every `#check` in the tour;
`lake build -q` keeps it quiet.

## Layout

| Path | Contents |
| --- | --- |
| [`Tour.lean`](Tour.lean) | The guided tour |
| [`IxSpec/IxCK.lean`](IxSpec/IxCK.lean) | IxCK is sound |
| [`IxSpec/IxCC.lean`](IxSpec/IxCC.lean) | IxCC does not change what a program means |
| [`IxSpec/IxVM.lean`](IxSpec/IxVM.lean) | The IxVM is sound and consistent |
| `IxCK/` | The checker's definitions |
| `IxCC/`, `IxCCCorrect/` | The compiler's source language, evaluator and checks |
| `IxCCAiur/IxVM/` | The IxVM program |
| `Blake3/`, `Aiur/` | BLAKE3 in plain Lean, which the IxVM program hashes with |

The core checker, admission, and IxCC definitions are the ones that run (exercised by the `#guard` checks in [`Tour.lean`](Tour.lean)). Theorem proofs and non-essential internal IxVM / fast-checker plumbing bodies are omitted (`sorry`) while preserving every type, inductive, structure, `abbrev`, and function signature, and the build is configured not to warn about it.
