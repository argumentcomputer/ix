# Ix Documentation

Cross-cutting user, release, security, and CI guides live here. For repository
layout, invariants, and verification commands, see [AGENTS.md](../AGENTS.md).
Subsystem architecture and wire/proof contracts live directly in source module
and declaration docstrings (`.lean` `/-! ... -/` and `.rs` `//! ...`).

## User & Release Guides

- [0.6-release-notes.md](0.6-release-notes.md) — **Ix 0.6.0 ("Bourbaki") release notes**, highlights, breaking changes, and 0.7 ("Gauss") outlook
- [0.6-perf-report.md](0.6-perf-report.md) — **Ix 0.6.0 vs 0.5.0 performance report** (clean-room CPU, Blackwell GPU Pure `v7` / `CertiWHIR` / ZKML, and Zen 5 hardware PMU benchmarks)
- [install.md](install.md) — Building and installing `ix`, `ixck`, and `ixcc`
- [quickstart.md](quickstart.md) — End-to-end compile, prove, verify, `CertiWHIR` ZK compress, and `513 B` margin walkthrough
- [cli.md](cli.md) — Command-line reference for `ix`, `ixck`, and `ixcc`
- [hardware.md](hardware.md) — CPU, RAM, and GPU sizing guidance
- [claims.md](claims.md) — Formal claim coverage, theorem inventory, closure manifests, and open assumptions
- [claim-binders.md](claim-binders.md) — Generated theorem binder inventory (`Scripts/CheckClaimTheorems.lean`)
- [security.md](security.md) — Cryptographic endpoints, pinned Pure `v7` keys, and security posture
- [stark-parameters.md](stark-parameters.md) — Pure Protocol `v7` (128-bit PQ QROM, `mla=4, lfp=8`, `CertiWHIR` ZK) parameters, retired `v6` reference, and bounds
- [legacy-pairing.md](legacy-pairing.md) — Legacy BLS12-381 pairing demonstration endpoint (BN254/EP3 removed in Ix 0.6.0)
- [ci.md](ci.md) — CI workflows, runners, and merge-queue gates
- [benchmarking.md](benchmarking.md) — Benchmarking methodology and runner setup
- [ixcc-x86.md](ixcc-x86.md) — IxCC x86-64 features, formal soundness, Intel SDM XML verification, architecture profiles, and performance
- [ixcc-bench-results.md](ixcc-bench-results.md) — Per-fixture IxCC x86-64 benchmark tables (0.5.0 34-fixture baseline)

## Subsystem Entry Modules (In-Source Docstrings)

- **Ixon & IxCK:** [IxCK/Kernel.lean](../IxCK/Kernel.lean), [IxCK/Kernel/Admission.lean](../IxCK/Kernel/Admission.lean), [IxCK/Resource.lean](../IxCK/Resource.lean), [crates/ixon/src/lib.rs](../crates/ixon/src/lib.rs)
- **Host & Compiler:** [Ix/HostAdmission.lean](../Ix/HostAdmission.lean), [Ix/Compile/SourceContract.lean](../Ix/Compile/SourceContract.lean), [Ix/CompileM.lean](../Ix/CompileM.lean), [Ix/Cert/Canon.lean](../Ix/Cert/Canon.lean)
- **Formal Soundness & Keys:** [Ix/Cert/Security/SecurityAudit.lean](../Ix/Cert/Security/SecurityAudit.lean), [Ix/Cert/Aggr/Recursion.lean](../Ix/Cert/Aggr/Recursion.lean), [Ix/Cert/MultiStark/FormalKey.lean](../Ix/Cert/MultiStark/FormalKey.lean), [Ix/Cert/IxVMBridge/EndToEnd.lean](../Ix/Cert/IxVMBridge/EndToEnd.lean), [Ix/IxEval.lean](../Ix/IxEval.lean)
- **Aiur & Rust Prover:** [Aiur/Aiur/Modules.lean](../Aiur/Aiur/Modules.lean), [crates/ix-prover/src/lib.rs](../crates/ix-prover/src/lib.rs), [crates/aggregate-controller/src/lib.rs](../crates/aggregate-controller/src/lib.rs), [crates/aiur/src/trace.rs](../crates/aiur/src/trace.rs), [crates/aiur/src/trace/stark/gpu.rs](../crates/aiur/src/trace/stark/gpu.rs), [crates/ffi/src/lib.rs](../crates/ffi/src/lib.rs)
- **IxCC & IxCCAiur:** [IxCC/README.md](../IxCC/README.md), [IxCCAiur/README.md](../IxCCAiur/README.md), [IxCCAiur/IxCCAiur.lean](../IxCCAiur/IxCCAiur.lean)
