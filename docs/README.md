# Ix 0.5.0 Documentation

Ix 0.5.0 (Lean `4.34.1`, CertiFRI `927cad7`) is a content-addressed proof-carrying compilation and verification stack for Lean 4: a standalone certified Lean kernel (`ixck`), a certified Lean-to-Ixon compiler and `.ix` frontend (`ix compile`, `ix elab`), a Multi-STARK prover/aggregator (`ix`), transparent and hiding Protocol `v6` / `v6-zk` STARK compression (1–8 hops, verified live by `OuterCompact.outerAcceptsStrict`), amortized 257-byte Merkle margin proofs (`ix margin`), and a zero-native-extern certified Lean-to-x86-64 compiler (`ixcc`, shipping a `983 KiB` standalone certified Endpoint 1 STARK verifier ELF).

## Core Guide (Release 0.5.0)

1. **[Install](install.md)** — Nix and source builds, toolchain prerequisites (`4.34.1` / `1.98.1`), the ~56 GiB RAM peak for compiling `IxCK/Kernel/Binding/Witness.lean`, and CUDA builds.
2. **[Quickstart](quickstart.md)** — End-to-end walkthrough of `ix compile`, `ix elab`, `ixck check`, `ix prove`, `ix verify`, `ix compress --stark` / `--stark-zk`, and `ix margin`.
3. **[Claims & Formal Guarantees](claims.md)** — Claim kinds, default fail-closed admission policy, machine-checked theorems, and explicit named assumptions.
4. **[Security & Trust Base](security.md)** — Classical byte-ROM bounds (124b / 123b transparent, 123.7b / 123b hiding), ideal-sponge post-quantum QROM bounds (~61.7b / 64.0b across inner, 1-shard outer compact, and multi-circuit stacks), 171-root `CompiledIxVMClosureManifest` & 78-root `Release05` closure manifest, zero-knowledge scope, TCB inventory, and legacy pairing status.
5. **[Hardware & Resource Sizing](hardware.md)** — Reference hardware tiers (96 GiB Blackwell GPU, 48 GiB GPU, H200 `Init+Std` / `Mathlib` benchmarks, 8–16 GiB CPU verifier, source build host) and memory/sharding controls.
6. **[CLI Reference](cli.md)** — Concise reference for `ix`, `ixck`, `ix elab`, `ix margin`, `ix legacy`, `ix dev`, `ixcc`, and verification policy gates.

## Technical Reference

- **Kernel & Wire Format:** [kernel.md](kernel.md), [host-admission.md](host-admission.md), [Ixon.md](Ixon.md), [Ixon-v4.md](Ixon-v4.md), [ixon-text-v3.md](ixon-text-v3.md), [ix_canonicity.md](ix_canonicity.md), [kernel_identity.md](kernel_identity.md), [source-contracts.md](source-contracts.md), [resource-checking.md](resource-checking.md), [sharing-minimum.md](sharing-minimum.md)
- **Proving, Soundness & Security:** [stark-parameters.md](stark-parameters.md), [endpoint-security-review.md](endpoint-security-review.md), [recursion-soundness.md](recursion-soundness.md), [deployed-verifier-gaps.md](deployed-verifier-gaps.md), [ix-aiur-soundness.md](ix-aiur-soundness.md), [ixvm-end-to-end.md](ixvm-end-to-end.md), [key-provenance.md](key-provenance.md), [pq-protocol-decision.md](pq-protocol-decision.md), [eval-claims.md](eval-claims.md), [legacy-pairing.md](legacy-pairing.md)
- **GPU Proving & Architecture:** [aiur-gpu-proving.md](aiur-gpu-proving.md), [prover-resource-defaults.md](prover-resource-defaults.md), [formal-aiur-unified-controller.md](formal-aiur-unified-controller.md), [formal-aiur-orchestration.md](formal-aiur-orchestration.md), [aiur-stark-shrinker-migration.md](aiur-stark-shrinker-migration.md), [formal-aiur-migration.md](formal-aiur-migration.md), [benchmarking.md](benchmarking.md)
- **Compilers & Developer Guides:** [ixcc-aiur-compiler.md](ixcc-aiur-compiler.md), [ixcc-bench-results.md](ixcc-bench-results.md), [formal-aiur-codegen.md](formal-aiur-codegen.md), [formal-aiur-direct-ffi.md](formal-aiur-direct-ffi.md), [formal-aiur-modules.md](formal-aiur-modules.md), [formal-aiur-native-execution.md](formal-aiur-native-execution.md), [formal-aiur-streaming-traces.md](formal-aiur-streaming-traces.md), [ffi.md](ffi.md), [ci.md](ci.md), [retired-rust.md](retired-rust.md)
- **Historical Archive:** [archive/README.md](archive/README.md) — Pre-0.5 design studies, superseded plans, and archived measurements.
