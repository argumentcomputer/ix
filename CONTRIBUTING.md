# Contributing to Ix

We build Ix in the open and welcome contributions across compilers, formal verification,
type theory, systems code, benchmarks, and documentation.

The best places to ask questions, discuss open problems, or talk through an idea are
**[Argument Zulip](https://zulip.argument.xyz)** and GitHub issues or discussions.
Please note our review bandwidth up front: we do not guarantee that any particular patch
will be reviewed or accepted in a timely manner, though we make a good-faith effort to
respond to all enquiries.

## Scope & Coordination

- **Keep pull requests small and single-purpose.** Focused patches are dramatically
  easier to audit. In particular, separate mechanical file moves, formatting, or module
  splits from semantic or theorem-statement changes so proof diffs stay legible.
- **Coordinate larger work before starting.** Before investing in a substantial feature,
  cross-cutting refactor, or major proof effort, open an issue or check in on
  [Argument Zulip](https://zulip.argument.xyz) so we can align on the design and avoid
  duplicating work already underway on active branches.

## Tooling, Agentic AI & Commit Attribution

We welcome contributions regardless of how they are produced, including full use of
agentic AI and autonomous systems. Two rules apply to every submission:

- **No tool advertisements in commits or pull requests.** Commit messages, code
  comments, and PR descriptions must not contain AI attribution trailers or promotional
  lines (such as `Co-Authored-By: Claude` or *"Generated with Claude Code"*).
- **Clear accountability.** Every commit must identify in its Git `Author:` metadata the
  human, organization, or legal person responsible for the work and reachable in case of
  issues. Autonomous contributions are welcome provided that an accountable party stands
  behind the submission — verifying the diff, ensuring formal theorem statements were not
  quietly weakened, and providing a clear summary of *what* changed and *why*.

## Proof & TCB Hygiene

Soundness in Ix rests on its verifiers and mechanized proofs. Package-level invariants
and static CI gates are documented in [AGENTS.md](AGENTS.md), [docs/ci.md](docs/ci.md), and
[docs/claims.md](docs/claims.md); every contribution touching Lean code or trust
boundaries must preserve three core rules:

- **Standard axioms only, zero escapes.** Certified Lean packages must compile using
  **only** Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) —
  with zero `sorry`, zero custom `axiom` declarations, zero `native_decide` or
  `bv_decide`, and zero unproved `unsafe`, `@[extern]`, or `@[implemented_by]` escapes.
- **Prove about the executed code.** Soundness theorems must be stated directly on the
  executable functions that ship (`check*`, `verify*`, `compile*`), never on a parallel
  specification copy. Never "fix" a broken build by weakening a theorem conclusion,
  narrowing coverage, or adding hidden hypotheses; repair the proof instead, or call out
  an intentional specification change explicitly in the commit message and PR
  description.
- **Respect TCB boundaries and pins.** Preserve static import disjointness across
  packages (keeping Rust/CUDA prover code outside the verifier TCB and keeping
  independent backstops disjoint). When a legitimate circuit, compiler, or kernel change
  alters closure manifests, verifying-key pins, or trust ledgers, regenerate them
  mechanically in the same pull request and explain why they changed.

## Building & Testing Locally

Full setup prerequisites and build options live in [docs/install.md](docs/install.md)
and [docs/ci.md](docs/ci.md). While a cold full-repository build peaks at high memory,
you do not need a high-RAM workstation or an NVIDIA GPU to contribute: after entering
`nix develop` or fetching prebuilt caches (`lake exe cache get`), you can build and test
individual subsystems (`IxCC`, `Aiur`, Rust `crates/`, documentation, or targeted Lean
modules) on a standard Linux machine.

Before opening a pull request, run the verification suites covering your changes (or the
full pre-PR check set below) and note in your PR description any gates you could not run
locally:

```sh
lake test
lake run check-modules
lake run check-kernel --with-model
cargo test --workspace
lake -d IxCC build
```

## Security & Soundness Disclosures

If you discover an exploitable security or soundness vulnerability — such as proof
forgery, `False` inhabitation in the kernel, miscompilation of certified code, or a
verifier check bypass — please report it privately first if possible by emailing
**[contact@argument.xyz](mailto:contact@argument.xyz)** or
**[jcb@argument.xyz](mailto:jcb@argument.xyz)**, or via GitHub Private Vulnerability
Reporting on the repository.

We prefer coordinated private reports so users can update before exploit details
circulate, **but public disclosure is always preferable to no disclosure**: if private
reporting is impractical for you, please file a public issue rather than letting a
soundness bug go unreported.

## Licensing

All code and documentation contributed to Ix must be licensed to the public under dual
**MIT / Apache-2.0** terms ([MIT](https://opensource.org/license/mit) and
[Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0)), matching the repository
license so downstream libre software can compose cleanly with Ix.

Only submit work — including ports, translations, or adaptations — that you have the
legal right to license under `MIT OR Apache-2.0`. We do not require a Contributor
License Agreement (CLA) or `Signed-off-by:` DCO trailers; submitting a pull request
signifies your agreement to license your contribution under `MIT OR Apache-2.0`.

## Code of Conduct

Participation in the Ix project and its community spaces is governed by our
[Code of Conduct](CODE_OF_CONDUCT.md) (Contributor Covenant 3.0).
