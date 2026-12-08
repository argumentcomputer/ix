# Documentation guide

This guide indexes current contracts, plans and evidence. At Release 0.5.0
(Lean `4.34.1`, `0` native externs, `4` required Nix checks, `9,437` proof +
`641` grounding + `339` target-statement axiom fences, `94/94` `RootUse`
capstones), the scalar, general plain-RC, `--opt`, `--bignat`, and `--stdin`
recheck pipelines (`ixcc check-cert --stdin`, `ixcc verify-exe`), closed-world
defunctionalisation (P8), Phase B `IxMP` (`mulFast`), standalone certified EP1
STARK verifier ELF (`34.76 ms` median) with Route D `IxCCCorrect.Ep1Bridge`,
certified-kernel front end, and `IxCCGrounding` are implemented. Documents for
the retired pipeline, the Ixby backend and the Stage2 fixture are on branch
`jcb/ixby-archive` of the pre-merge `argumentcomputer/Compilatr.ix` repository.

## Direction and process

- [Reviewer guide](reviewer-guide.md): top-down audit path across the end-to-end
  soundness theorems, TCB and axiom fences, Produce-and-Recheck split, compiler
  passes, Ring-0 PCC, and commit structure.
- [Workspaces and recovery](workspaces-and-recovery.md): recovery checkpoints,
  workspace retirement and validation.

- [Roadmap](roadmap.md): mission, current state, milestones across all tracks,
  benchmark rungs and the decision register.
- [End-to-end certification](end-to-end.md): the theorems the plan aims at for
  the x86 and Aiur back ends, the spine they share, and what each trusts.
- [Compiler design](compiler-design.md): the pipeline, its
  semantics, ownership and runtime design, backend, and trust obligations.
- [Development and validation](development-plan.md): landing work,
  validation commands and documentation maintenance.
- [CI builds and required coverage](ci.md): the current check surface and
  its coverage-change record.

## Designs of planned extensions

The [roadmap](roadmap.md#plan) orders these; nothing in them is implemented
unless a line says so.
- [Closures](closures-design.md): higher-order code by closed-world
  defunctionalisation (P8, P9).
- [Data, roots and effects](data-and-roots-design.md): heap completion,
  fixed-width integers, arrays, strings, library structures, the root and
  claim interface, state-machine effects.
- [Bignums](bignum-design.md): the limb library compiled by IxCC.
- [Certification](certification-design.md): grounding IxCC in Ixon and IxCK:
  the chain link by link, the premises discharged by proofs, the spine's
  milestones, the first grounded fragment, and the earlier items CD1–CD4.
- [EP1 bridge](ep1-bridge.md): Route D design and theorems from the certified
  EP1 verifier binary to CertiFRI soundness (`IxCCCorrect.Ep1Bridge`).
- [Evaluator interface](evaluator-interface.md): SrcEval as a versioned
  contract and the Src image, what the Aiur evaluator route needs first.
- [Hardening](hardening-design.md): resource bounds for the verifier against
  dishonest input.
- [The front end over the certified kernel](kernel-front-end-design.md): acceptance
  and the relevance annotation from IxCK instead of IxCC's erased type checker
  (the native discharge of the premises); since the switch, the only front
  end, and the erased checker is deleted.
- [Resource soundness](resource-soundness-design.md): what usage, ownership
  and locality annotations guarantee, the ownership checker that verifies them
  and the instrumented-evaluator theorem.
- [Standalone executables](standalone-executables-design.md): executables
  written by IxCC with no C driver, C library or linker; the start-up shell, the
  platform interface and effects in stages.

## Source boundary

- [Compile and recheck boundary](compile-boundary.md): what the public
  theorem covers, the hashing dependencies, and the remaining source-adequacy
  obligations.
- [The byte contract](byte-contract.md): exactly which bytes a compile claim
  is about and how they are identified (the envelope, the root, the role
  binding and the pins it gives, the records, the hash), term for term with a
  kernel claim about the same artifact.
- [Ixon v4](ixon-v4.md): the ix pins (the v4 codec and the producer), contract encoding,
  strict decoding and role-bound ingress (IxCC's private v4 resource port was retired).

## x86 target

- [Encoded instructions (E1)](x86-encoded-instructions.md): per-form
  encoder, decoder and byte-execution laws.
- [Streams and ELF objects (E2)](x86-stream-objects.md): complete-stream
  validation, relocations and object execution.
- [Stream checking](stream-checking.md): validation of production emission.
- [Reference model](x86-reference-model.md) and its
  [machine-readable pin](x86-reference-model.json): the Sail x86 candidate and
  the plan for agreement.

## Legacy Aiur bytecode model

Retired (RL-3): the legacy verifier-side model (`IxCC/Aiur`), vendored snapshot
(`IxCC/Vendor`), `ixcc-aiur` check and its seven documents were removed; neither
Aiur route of the plan uses that bytecode.

## Trust and measurement

- [Trusted-extern ledger](trusted-extern-ledger.md) and its
  [machine-readable form](trusted-externs.json): native interfaces,
  specification assumptions and the build and seed supply chain.
- [Source steps](source-steps.md): the unit of SrcEval work (charged rule
  applications), its counter and the `src-steps` tool.
- [Benchmark design](benchmark-plan.md): comparison rules and rows; the
  [first-wave fixtures](../benchmarks/fixtures/README.md) and the optional
  [measurement runner](../benchmarks/runner/README.md).
- [Performance reports](performance/README.md): SrcEval step counts on the
  committed fixtures, and historical measurements of the retired pipeline.
- [2026-09-09 review](review-2026-09-09.md): a historical snapshot.
