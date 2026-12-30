# Ix Roadmap: 0.5.0 to 1.0

This document summarizes the verified boundary of **Ix Release 0.5.0** and sets
out the concrete proof, compiler, cryptographic, and packaging roadmap to
**1.0**. It is written for external cryptographers, formal-methods referees, and
paper co-authors who need an unambiguous separation between what 0.5.0 proves
end-to-end today, what remains an explicit assumption or engineering gap, what
is a permanent mathematical or physical foundation, and how each gap closes in
1.0.

Throughout this document, three distinct security units are kept separate (see
[security.md](security.md) and [claims.md](claims.md)):

- **Classical byte-ROM bits of hashing work** (e.g., `124b` transparent and
  `123.7b` hiding outer verifier bounds; `127.71b` ideal-sponge ceiling for
  32-byte BLAKE3-256).
- **Post-quantum QROM quantum oracle queries** (e.g., `61.5b` full-cap and
  `64.0b` direct-only verifier bounds in the typed ideal-sponge standard QRO).
- **Johnson query-phase estimates** (FRI query term alone, distinct from full
  verifier soundness bounds).

---

## 0. Release Versioning & Unified 4-Pillar Target Architecture (`Ix 0.6.0` "Bourbaki")

**Standard SemVer Versioning (`IxVersion = [major, minor]`):**
- **`0.5` Archimedes → `0.6` Bourbaki → `0.7` Gauss → `0.8` Dedekind → `0.9` Euler → `1.0` (reserved until production-ready).**
- During `0.x` (`major = 0x00`), each `0.minor` is its own breaking epoch (`Ix 0.6.0` "Bourbaki" uses `IxVersion = [0x00, 0x06]` across every versioned wire format, including `RoleTableV6` `0xE8 0C` harmonized to 2-byte `IxVersion` alongside `.ixe`, `.ixh`, `.ixsplit`, `TensorBlobV1`, `BinaryCert`, `ClaimV1`, `ToolReport`, `BenchReport`, `ArtifactPin`, `MigrationManifest`, `B2M16` outboard, `BlackQuartz`, `EA 09`, and `CertiFRI v7`); patch releases (`0.6.x`) are off-wire and non-breaking.
- Starting at `1.0` (`major >= 0x01`, reserved until production-ready), `major` is the breaking epoch and `minor <= maxSupported` is backward-compatible. `0xFF.*` is permanently reserved for local dev/experimental objects and rejected fail-closed.
- *(`Akita` refers only to the legacy Cat-1 signature preset `legacyAkitaCat1`, not release `0.5`.)*

`Ix 0.6.0` ("Bourbaki") consolidates the roadmap below into **four cohesive pillars** on Lean `v4.37.1`
(baseline commit `6d585be75c`, local `CertiFRI@fa2838b410`, zero pushes to `origin`;
100% standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`/`@[implemented_by]`,
and zero Mathlib in `IxCK`/`IxCC`/`IxMP`/`IxFP`/`IxNN`):

| Pillar | Scope | Key `Ix 0.6.0` → `1.0` Deliverables & Harmonizations |
| --- | --- | --- |
| **1. Canonical `IxON v6` & Streaming Compiler** | `ConstantV6`, `NodeV6`, `RoleTableV6`, SoA `.ixe` v6, sidecars | `64 B` `BLAKE2b-512` (`B2M16`) addresses, version-byte-free `0xC`–`0xD` `ConstantV6` (`NAT_IMM` + `serBigNatV6`, zero `PropWhen`), single-block `128 B` `MerkleV1` joins (`192 B` §6 `CommV1`), **`93`-entry `TagRegistry`** (`93` `ObjectTag` variants / `79` wire mappings in 1:1 Lean↔Rust parity: `0xE8 0C` `RoleTableV6` 112-slot union with 2-byte `IxVersion = [0x00, 0x06]`, `0xE8 11` `AccFfiClaim`, `0xE9 00` footer-indexed SoA `.ixe` v6, `0xE9 14` `TensorBlobV1`, `0xE9 15` `.ixh`, `0xE9 16` `.ixsplit`, `0xE9 17` `AccFfiArtifact`, `0xF9 04`/`0xF9 05` `CertiWHIR` Option D2; `0xE8 03` migration-only), deleting `41,191` LOC of `IxSharingVerify/` + eager `KernelAnnotate`, plus `crates/olean-reader` & `--base` `CompileOverlay`. |
| **2. 128-Bit Post-Quantum Soundness & `4,096`-Shard Recursion** | `CertiFRI v7-128` / `v7-128-zk`, bound Option D2 `CertiWHIR` `v2`, `CDHZ25`, Wave 5B closure | `F9 00` / `F9 02` / `F9 04` (`< 512,000 B` Trans) / `F9 05` (`< 560,000 B` `m=23` ZK) `[0x00, 0x06]` envelopes (`Fp^5` + `BLAKE2b-512`, `CDHZ25` `(3,187)`/`(4,142)`/`(4,136)` with `+2`-bit floors reconciled for `≤ 4,096` shards across 21 aggregation shapes `0..20` incl. `k=4` QuadJoin Shapes `19`–`20` + Shape 18 Mode 2 `EvalAssumption` `0xE8 0E`), pure-Lean `V7Zk` + ROM HVZK (`≤ 2^-314`), `R24`–`R28`/`R30`/`R34`–`R42`/`R56`/`R79`–`R82` graduation, and **one coordinated 5-key Option 1A rotation** (`tools/formal-aiur.keys`, 5/5 byte-equal). *(Note: `ix verify` verifies bound Option D2 `F9 04`/`F9 05` `v2` and `F9 00`/`F9 02` envelopes end-to-end while printing `zkInProgressNotice` on Rust-proved hiding routes until `IxMP.Prover.V7Zk` replaces Rust `zk.rs` end-to-end; unbound `v1` PCS stubs fail closed.)* |
| **3. Certified `IxCC` x86-64, `ThreadShell` & `IxCK` Performance** | Zero-libc ELF64, `thread-exe`, `DualArena`, `IxCK`/`Aiur` ceilings | Mode `0x04` (`IsaTarget` + `requiredFeatures` bitmask), `ixcc thread-exe` (`1 TiB` `PF_R` `sharedInputBase = 0x0200_0000_0000`, `4 KiB` guard pages, `78/78` `ByteEval` proved in `Thread/Proof.lean:4596`; `ThreadShell.lean:50-56` docstring stale; `LocalThread`/`clone`/`futex`/TSO boundary open), unified `E9 09 [0x00, 0x06]` `UnifiedBinaryCertV1` (`fpContract` + runtime-guarded `StackSeccompBounds.maxStackBytes`), `DualArena` wiring, full-limb `NatLit` hashing, uncapped `hHashNat`, skew-binary RAL `SubstFast`, `Aiur` `NoMemo` TCO, `W2-I` mode elision, live `aesenc`, and `ldmxcsr 0x1F80`. |
| **4. Single-Carrier `IxFP` & Batch-Invariant `IxNN`** | Deterministic IEEE-754 & LLM/Transformer batch invariance | Mirrors `IxMP`: `lean_lib IxFP` & `lean_lib IxNN` inside `IxCC` (`IxFP.Spec` `Init`-only, fenced by `IxFPGuards`, zero 2-tier split, zero circular package edges; `IxFPReal` `ℝ` bounds + `IxCCAiur.Float` ZK-ML live in `IxCCAiur` directly over `IxFP.Spec`). 3-phase argument-carrying lifecycle (`fpContract = 0x01`, `0%` hot-loop tax), `0xE9 14` `TensorBlobV1` (`canonicalQNaNOnly=1`, 64B-aligned `PF_R`), Thinking-Machines batch-invariant `RMSNorm` / `MatMul` (`K_TILE=16, C=256` + `FP8 E4M3FN → Int64` & `INT8 → Int32` exact quires) / `Attention`+`RoPE` (`KV_BLOCK=64`), and 3 capstones (`BatchThreadChunkInvariant`, `WholeNetFiniteNoNaN`, `MachineRefinesSpec`). |

**Wave 5 Execution DAG:** `5A` (wire/`TagRegistry`/`IxON v6` Phase 0–1/`BinaryCert` `fpContract`/`v4.37.1` clean-room blockers/ledger & docs) → `{5B (soundness closure + 4,096-shard key rotation) ‖ 5C (IxFP + IxCC FP/SIMD + ThreadShell + IxCK/Aiur perf)}` → `5D` (`IxNN` batch-invariant Transformer + 3 capstones) → `5E` (`IxCCAiur` `B2M16` + ZK-ML + `IxFPReal` + seam assurance) → `5F` (final release 14-gate audit & `Xeon 6975P-C` benchmarks; `1.0.0` reserved until production-ready). *(Cargo note: while `CertiFRI` commit `fa2838b4106d2c2305f9a25b27c3634046c7a250` is local-only prior to upstream push, remote builds pass `--config 'patch."https://github.com/argumentcomputer/CertiFRI.git".multi-stark.path="<certifri-v7>/multi-stark"'` without hardcoding machine paths in tracked config files.)*

---

## 1. Executive Summary & 0.5.0 Verified Boundary

Release 0.5.0 establishes a working, formally anchored stack across content
addressing (**Ixon**), certified typechecking (**IxCK**), transparent
multi-STARK proofs (**IxVM-C** / **CertiFRI** `64a17ec8`), and standalone
certified x86-64 executables (**IxCC**). Where end-to-end certification is
incomplete—most notably multi-hop recursion key instantiation, witness hiding
on the Rust prover, multi-threaded native checking, and elaboration
certification—0.5.0 fails closed, prints explicit notices, or confines
uncertified routes to `ix dev`.

| Subsystem | Proved End-to-End in 0.5.0 | Explicit Assumption / Gap in 0.5.0 | Target in 1.0 |
| --- | --- | --- | --- |
| **Ixon & Lean-to-Ixon compiler** | `Ix.Cert.CompileCorrect` covers pure `Ix.Cert.compileReport` (modulo alias-fiber quotienting and standard Lean axioms). | `Ix.RoleBinding.Compile.finalize`, display metadata, and mutual-block `DeclMatches` alignment are stage-isolated outside `CompileCorrect`; anonymous addressing collapses alias fibers. | Fold finalization and mutual-block alignment into `CompileCorrect`; formalize alias-fiber auditing contracts. |
| **Certified kernel (`IxCK`)** | `checkBytesNative_has_model`, `checkBytesFinal_has_model`, `nativeABI_envModelT`, `nativeABICached_envModelT`, and `no_proof_of_False` / `no_proof_of_Empty` under `[SetTheory V]`. | Host `ixck` runs on `leanc`/glibc with `withExclusiveUnsafe`, `Runtime.markPersistent`, and `@[implemented_by Address.blake3]`; fast multi-threaded checking relies on a C driver and replay-only staging. | Run packed SoA `IxCK.Kernel.Native` inside certified zero-libc `ThreadShell` with streaming `.ixe` ingress; reach `con-ron`-class throughput and retire host FFI/`unsafe` helpers. |
| **Certified x86-64 compiler (`IxCC`)** | Standalone `ixcc --exe --nat-cells` emits zero-C-shim static `ET_EXEC` binaries backed unconditionally by Mode `0x03` `.ix.cert` proofs (`cellsGrounded_shipped_sound_unconditional`, `correctCellsGroundedShippedStdin_unconditional`) and Route D `IxCC.Correct.Ep1Bridge.Cells.verify_sound` (standard Lean axioms, zero native externs). | `x86_64-linux` only; `isaV3 : Bool` blocks `x86_64-avx512 --exe --embed-cert`; single-root `--exe` only; shared RX `PT_LOAD[0]`; partial correctness only; 288/345 x86 rows mapped to Sail-x86 by inspection (57 unmapped); Gen-0 `ixcc` trusted for `verify-exe`. | Multi-core `ThreadShell`, wider ISA trailer + AVX2/AVX-512/crypto lowering, grounded multi-root `--exe`, strict `PF_R` W^X split, AArch64/macOS, Sail-x86/LNSym proofs, Gen-1 self-hosting + diverse double compilation. |
| **Single-call STARK verifiers (Protocol `v6`)** | Inner and 1-hop Endpoint 1 transparent (`124b` classical byte-ROM) and hiding (`123.7b` classical byte-ROM) outer verifier soundness; `61.5b` full-cap / `64.0b` direct-only (`--qrom64`) ideal-sponge QROM; Lean-model ROM HVZK in CertiFRI; Mode `0x03` key-pinning and claim-binding EP1 ELFs for transparent 1-hop and 4-hop `compact`/`balanced` profiles. | Default `v6` uses `Fp^3` + 32-byte BLAKE3-256 (`≤ 127.71b` classical / `~85b` BHT QROM); `61.5b` QROM leaves fixed columns unconstrained; 4-hop `fixedRoot` is checked offline for transparent `compact-lb5`/`balanced-lb5` (`tiling2-fixed-root-check`, not in PR CI or runtime verify); compiled EP1 ELFs omit `fast`, `fast-lb5`, and `zk`. | Migrate default profile to Protocol `v7`/`v7-zk` (`Fp^5` + `BLAKE2b-512` + `IXSTARK7`) for 128-bit QROM-Q1; certify `fixedRoot` and `fixedRootZk` across all profiles; ship compiled EP1 ELFs for `fast`, `fast-lb5`, and `zk`. |
| **Recursive aggregation & multi-hop extraction** | `RelativizedRomSetup` and `Oracle.RelativizedAggr` eliminate `ChildKnowledgeAfter` for oracle-gated generic `ix_aggr^O`, giving arbitrary-depth 123-bit PCD theorems under explicit hypotheses. | Manual leaf-discharge seam; 4 documented `MultiStark::Aggregation` circuit loosenesses (+2 adjacent checks); `OuterTiling2MixedLink` / `OuterTiling2SingleLink` unproved; `OuterRelativizedAfter` / `MultiHopRelativizedAfter`, `ValidTreeCallsLogged`, and key-binding predicates remain explicit hypotheses. | Automatic leaf discharge; fold Shapes 13/14/18 auxiliary bindings; tighten all 6 circuit checks on key rotation; construct `OuterTiling2*Link` and discharge `OracleGateExtract`, `hExec`, and `ValidTreeCallsLogged`. |
| **Zero-knowledge prover hiding** | CertiFRI proves ROM HVZK (`v6Zk_hvzk`) on a Lean model of `v6-zk` with fixed challenges. | Shipped Rust prover (`crates/aiur/src/trace/stark/zk.rs`) has **no hiding proof** and no quantum HVZK theorem; every `--mode stark-zk` run prints `BatchVerifier.zkInProgressNotice`. | Fast `IxCC`-compiled certified Lean prover (pure-Lean `IxMP.Crypto` primitives) proving both soundness and witness hiding against the executing binary; extend to quantum HVZK; retire notice. |
| **Elaboration certification (`R24`–`R26`)** | Conditional theorems in `CompiledEndToEnd.lean` for `verifyParsePure`, `verifyElabPure`, `verifyElabStxPure`, and `verifyElabIxonLitePure`. | `CertifiedFrontendLinked` / `CertifiedFrontendLinkedBelow` are unconstructed; `IxonLite` only (`fullCompiler = true` refused); confined to `ix dev verify`. | Construct concrete witnesses, pin frontend VKs in `tools/formal-aiur.keys` and `ClaimPolicy`, cover `fullCompiler`, and promote `R24`–`R26` to release `ix verify`. |
| **Accept-path ledger & UX** | Across 84 cataloged paths in [AcceptPaths.lean](../Ix/Ledger/AcceptPaths.lean) (`39` release, `21` dev, `18` relabel, `6` remove): `9` `.proved`, `32` exit-0 bypasses fixed, mandatory `--expected-claim-digest` in `Accept.lean`, and committed `tools/ep1-tiling2-caps/`. | `29` `.pendingTracks`, `1` `.zkInProgress` (`R30`), `2` exit-0 items open on non-release helpers (`R81`–`R82`); optional `--expected-vk-digest` in `Accept.lean`; no `--json` on `ix verify`/`ixcc`; no shipped `tiling2` prover bundle. | Graduate pending paths as proofs land; non-zero ELF reject codes; `--json` schemas; reproducible Day-1 and `tiling2` prover bundles; clean Nix/advisory posture. |

### Permanent Foundations vs. Engineering Debt

Not every assumption listed in 0.5.0 is a proof defect. Referees should
distinguish permanent mathematical and physical foundations from parameter
choices and removable engineering debt:

| Assumption Class | Status | Why Permanent vs. Removable | Repository Anchor |
| --- | --- | --- | --- |
| **Set-theoretic universes (`[SetTheory V]` / `OmegaUniverses`)** | **Permanent foundation** | Any consistency proof for dependent type theory with a universe hierarchy requires ZF⁻ plus an $\omega$-chain of Grothendieck universes (`carneiro_implies_vset_omegaUniverses` derives `VSet.OmegaUniverses` from $\omega$ inaccessible cardinals). | [Core.lean](../IxCK/Kernel/SetTheory/Core.lean), [FiniteChain.lean](../IxCK/Kernel/SetTheory/FiniteChain.lean), [claims.md](claims.md) |
| **Ideal-sponge ROM / QROM & hash collision resistance** | **Permanent foundation** (ceiling is a **parameter choice**) | Treating concrete BLAKE3-256 (or 1.0 `BLAKE2b-512`) as an ideal sponge / random oracle is a standard cryptographic assumption. The `127.71b` classical / `~85b` BHT QROM / `Fp^3` ceilings are proved properties of 32-byte digests and `Fp^3`, not proof bugs; reaching `128b` PQ is a parameter upgrade (`v7`/`v7-zk`). | [SecurityAudit.lean](../Ix/Cert/Security/SecurityAudit.lean), [stark-parameters.md](stark-parameters.md) |
| **FRI proximity & concrete soundness error bounds** | **Permanent foundation** | `CertiFRI` (`64a17ec8`) already proves unconditional Johnson-regime `CurveListCA` / `BatchedLineListCA` (retiring legacy `2^33`/`2^36` `htensor` caps across `kCol + kOpen ≤ 32, logMaxHeight ≤ 32`). Concrete soundness error terms remain inherent to probabilistic proofs (and literature estimates remain distinct from Lean-certified Johnson bounds). | [lake-manifest.json](../lake-manifest.json), [stark-parameters.md](stark-parameters.md) |
| **Lean 4 meta-kernel, compiler, runtime, OS & hardware** | **Permanent foundation** (surface shrinkable) | Checking `.olean` proofs trusts a root proof checker (Lean `v4.37.1`'s kernel in `Ix 1.0`, upgraded from `v4.34.1` in Wave 2.0); executing any binary trusts CPU silicon and the Linux kernel/ELF loader. Moving `ix`/`ixck` onto `ixcc`-compiled pure Lean shrinks the host/FFI TCB, and diverse double-checking plus diverse double-compilation (DDC) shrink meta-kernel and compiler-bootstrap trust (see below and §6.1), though neither eliminates a root proof checker or physical hardware. | [security.md](security.md), [claims.md](claims.md), [ci.md](ci.md) |
| **C driver, `--replay-only` staging, unproved Rust prover, missing `OuterTiling2*Link`, `isaV3`, optional CLI checks** | **Engineering debt** | All are removable by the proof, compiler, and packaging work detailed in Sections 2–6. | Sections 2–6 below |

**Shrinking meta-kernel and bootstrap trust (diverse double-checking & DDC).**
While a root proof checker and physical hardware cannot be eliminated
completely, the meta-kernel and compiler-bootstrap TCB can be substantially
shrunk via **diverse double-checking** and **diverse double-compilation (DDC)**.
In 0.5.0, CI already replays `IxCK`'s audit closure (alongside
`IxSetTheoryModel`, `Aiur`, `IxVM_A`, and `Ix.Cert` audit modules) with Lean
4's standalone C++ kernel (`leanchecker`), and replays full import closures of
`IxCC`, `IxCCAiur`, and `IxVM_A_Refinement` with
[KernelReplay.lean](../Scripts/KernelReplay.lean) (see [ci.md](ci.md)). Beyond
that single-kernel baseline, cross-checking the meta-level soundness proofs
(`IxCK`, `IxCC`, and `CertiFRI`/`IxVM`) with **multiple independent Lean
kernels**—Lean 4's C++ kernel / `leanchecker`, independent checkers such as
`con-leche`, `con-ron`, and `con-agua`, and self-checking exported proofs with
`ixck` itself—ensures no single kernel bug can silently accept a flawed
soundness proof. Pairing that ensemble with address-exact Gen-1 DDC (§6.1)
likewise reduces compiler-bootstrap trust from a single seed binary to
correlated failures across independent implementations; external-checker
cross-checking, `ixck` self-checking of the meta-level proofs, and Gen-1 DDC
remain 1.0 hardening goals rather than 0.5.0 CI gates.

---

## 2. Paper Note: Zero-C-Shim Standalone `ixcc --exe` vs. Multi-Threaded `ixck-native` C Driver

*This section is self-contained and suitable for direct adaptation into the
system paper's TCB and implementation sections.*

A frequent source of confusion when auditing compiled Lean verification tools
is the difference between **standalone `ixcc --exe` executables** and the
**multi-threaded `ixck-native` native-checking runner**. The two paths have
fundamentally different runtime architectures and trusted computing bases in
Release 0.5.0.

### 2.1 Standalone `ixcc --exe` (Zero `as`, Zero `ld`, Zero `libc`, Zero C Shim)

When `ixcc compile --nat-cells --exe <out> --embed-cert` emits a standalone
Linux x86-64 executable—including the shipped Endpoint 1 STARK verifier
ELFs—it writes a complete static `ET_EXEC` binary directly from Lean, with an
embedded Mode `0x03` `.ix.cert` trailer. **No assembler (`as`), no system
linker (`ld`), no `libc`, and no C shim are involved in either building or
executing the output binary** (see [ixcc-x86.md](ixcc-x86.md)).

On the formal side, the trailer-verified executable path is backed
unconditionally by:

- `cellsGrounded_shipped_sound_unconditional` in
  [CellsGroundedSound.lean](../IxCC/IxCCCorrect/CellsGroundedSound.lean),
- `correctCellsGroundedShippedStdin_unconditional` in
  [CellsGroundedBytesSound.lean](../IxCC/IxCCCorrect/CellsGroundedBytesSound.lean),
  and
- the Route D Endpoint 1 verifier bridge (`IxCC.Correct.Ep1Bridge.Cells.verify_sound`
  and `IxCC.Correct.Ep1Bridge.verifyClosures_sound` in
  [CellsShipped.lean](../IxCC/IxCCCorrect/Ep1Bridge/CellsShipped.lean); see also
  [ep1-bridge.md](../IxCC/docs/ep1-bridge.md)).

Every theorem in this chain uses only Lean's three standard axioms
(`[propext, Classical.choice, Quot.sound]`), and `IxCC`'s trusted-externs
manifest records `"native_interfaces": []`
([trusted-externs.json](../IxCC/docs/trusted-externs.json)). The remaining TCB
for a standalone `ixcc --exe` binary consists solely of: (i) the formal x86-64
instruction semantics (`x86-v0-local-semantics`), (ii) the single-threaded
Linux ELF loader and minimal syscall ABI, (iii) the host `ixcc` binary invoked
to run `verify-exe`, and (iv) `[SetTheory V]`.

In 0.5.0, [Scripts/VerifyEp1Elf.lean](../Scripts/VerifyEp1Elf.lean) pins and
Route D-verifies all eight Mode `0x03` (`--nat-cells`) EP1 profiles: four
key-pinning profiles (`compact`, `balanced`, `tiling2-compact`,
`tiling2-balanced`) and four claim-binding `claim-*` profiles (`claim-compact`,
`claim-balanced`, `claim-tiling2-compact`, `claim-tiling2-balanced`), paired
with fail-closed `--expected-claim-digest` checking in
[Scripts/Ep1/Accept.lean](../Scripts/Ep1/Accept.lean).

### 2.2 Multi-Threaded `ixck-native` C Driver (`tools/ixck-native/`)

By contrast, the high-throughput multi-threaded `IxCK.Kernel.Native` runner in
`tools/ixck-native/` links the compiled 7-root `NativeABI` object file (`.o`)
against a small POSIX C driver—`ixck_native_harness.c` (1,595 lines) and
`ixe_loader.c` (1,114 lines)—**strictly** to provide OS capabilities not yet
certified inside `ixcc --exe`:

- spawning worker threads via `pthread_create`,
- walking the shared environment graph to mark headers immortal
  (`rc := INT32_MIN`) before concurrent reads,
- freezing the shared environment read-only via `mprotect(PROT_READ)`, backed by
  a forked child write probe asserting hardware `SIGSEGV`,
- managing per-worker `mmap` arenas with `madvise(MADV_DONTNEED)` trimming and
  O(1) `cx_init` resets, and
- marshaling `.cfk1` / `.cfkc` / `.ixk1` / `.ixkc` / `.ixe` chunks into
  64-byte-aligned immortal `Array UInt32` cells
  ([ixe_loader.h](../tools/ixck-native/ixe_loader.h)).

Consequently, Release 0.5.0 explicitly places **three unproved components** in
the TCB of the multi-threaded `ixck-native` path (none of which enter
standalone `ixcc --exe` or Endpoint 1 verifier ELFs):

1. **`--nat-cells --replay-only` object staging:** In
   [Makefile](../tools/ixck-native/Makefile), `check-cert --nat-cells` performs
   replay-only byte-reproduction checks and skips grounding,
   `checkSeedClosure`, `checkCanonicalRelevance`, and `NatLib` gates;
   [build_and_bench.sh](../tools/ixck-native/build_and_bench.sh) also exposes an
   opt-in `--allow-uncertified-obj` path.
2. **POSIX C harness and loader:** The 2,709 lines of
   [ixck_native_harness.c](../tools/ixck-native/ixck_native_harness.c) and
   [ixe_loader.c](../tools/ixck-native/ixe_loader.c) are unproved C code.
3. **Chunk exporter:** [DumpCfkc.lean](../tools/ixck-native-export/DumpCfkc.lean)
   (980 lines, converting `.ixe` to `CFKC` containers) is outside the certified
   kernel closure and exposes `--allow-unverified-partial` (which relaxes
   typing-tier, record-read, and prefix-cap refusals).

### 2.3 Concrete 1.0 Upgrade Path (Retiring the C Driver)

The repository already contains an in-tree prototype for eliminating `libc`,
`pthread`, and the C harness entirely:
[ThreadShell.lean](../IxCC/IxCC/X86/Exe/ThreadShell.lean). It emits a
zero-libc, zero-pthread, cBPF `seccomp`-confined Linux x86-64 ELF64 binary
featuring:

- process confinement via `prctl(PR_SET_NO_NEW_PRIVS, 1)` and
  `seccomp(SECCOMP_SET_MODE_FILTER, 0, &fprog)` before argument parsing or
  thread creation,
- raw `clone(0x00210F00, ...)` worker creation and
  `futex` / `CLONE_CHILD_CLEARTID` joins,
- unmapped 4 KiB MMU guard pages separating control, stack, and heap regions,
- a strictly read-only `.rodata` segment (`PF_R` at `0x0800_0000`), and
- an optional strictly read-only frozen shared input segment (`PF_R` at
  `0x0C00_0000`, up to 64 MiB) for zero-copy concurrent worker reads.

In Release 0.5.0, `thread-exe` was refused at the CLI (exit `2` in
[Cli.lean](../IxCC/IxCC/Cli.lean)) with only **2 of 78** shell blocks
(`TB.joinSlot` and `TB.reduceCombine`) `ByteEval`-proved; in `Ix 1.0`,
`ixcc thread-exe` is wired in [Cli.lean](../IxCC/IxCC/Cli.lean) and
`IxCC/IxCC/X86/Exe/Thread/Proof.lean` proves `all_78_blocks_byteEval_verified`
(78/78 blocks, plus `shellCallEdge_rank_decreases` and
`shellStackBytes_lt_guardGap`; `ThreadShell.lean`'s 2/78 docstring is stale).
`LocalThread` instantiation over `X86.LinkedAt`, the Linux `clone`/`futex`
contract, and x86-TSO remain unproved. Retiring the C driver in 1.0 therefore
reduces to three remaining engineering milestones:

1. Instantiate `LocalThread` over `X86.LinkedAt` and formalize the
   `clone`/`futex` and x86-TSO memory-model assumptions alongside `PF_R`
   shared-environment freezing (`sharedInputBase = 0x0200_0000_0000`, `1 TiB` window).
2. Certify grounded Mode `0x03`/`0x04` multi-root compilation (removing the current
   single-root `lib.nUser != 1` restriction in `Cli.lean`) and expose grounded
   `thread-exe`.
3. Replace `DumpCfkc.lean` and `ixe_loader.c` with certified streaming `.ixe`
   ingress compiled directly into the standalone `ThreadShell` executable.

---

## 3. `IxCK` Performance & Architecture (`0.5 → 1.0`)

Release 0.5.0 maintains four distinct kernel execution surfaces, separating
certified native checking, circuit-friendly semantics, experimental memory
layouts, and host tooling:

| Layer | 0.5.0 Status & Architecture | Certified Boundary / Gap | 1.0 Target |
| --- | --- | --- | --- |
| **`IxCK.Kernel.Native`** ([Native.lean](../IxCK/Kernel/Native.lean), [NativeABI.lean](../IxCK/Kernel/Checker/NativeABI.lean)) | Pure-`Array` 7-root ABI (`nativeEnvEmpty` through `nativeEnvTaskCount`); zero `String` literals, `Std.HashMap`, `USize`, `partial`, `unsafe`, or `@[extern]`; structural equality prepared for pointer-equality reflection. | End-to-end `EnvModelT`, `no_proof_of_False`, and `no_proof_of_Empty` proved (`nativeABI_envModelT`, `nativeABICached_envModelT`, `checkBytesNative_has_model` in [NativeABIRef.lean](../IxCK/Kernel/Verify/Cached/NativeABIRef.lean) and [NativeAudit.lean](../IxCK/Kernel/Audit/NativeAudit.lean)). Currently hosted by the C driver with boxed `Array UInt32` chunk marshaling. | Primary 1.0 certified kernel engine running inside `ixcc --exe` `ThreadShell` with packed streaming `.ixe` ingress; targets `con-ron`-class throughput. |
| **`IxCK.Kernel.Checker.Circuit`** ([Circuit.lean](../IxCK/Kernel/Checker/Circuit.lean), [FinalEnv.lean](../IxCK/Kernel/Env/FinalEnv.lean)) | Shard-immutable, limit-free checker shared with the `IxVM` circuit closure. | Proved equivalent to `CoreFast` and raw-bytes `checkBytesFinal_has_model` ([NativeAudit.lean](../IxCK/Kernel/Audit/NativeAudit.lean)). Optimized for circuit/trie immutability rather than multi-core SoA native throughput. | Retain as the shared semantic/circuit reference and `IxVM` core. |
| **`IxCK.Experimental.X86`** ([X86.lean](../IxCK/Experimental/X86.lean), [Arena.lean](../IxCK/Experimental/X86/Arena.lean), [Checker.lean](../IxCK/Experimental/X86/Checker.lean)) | Quarantined prototype using hash-consed struct-of-arrays `LevelArena`/`ExprArena`/`DualArena` (O(1) equality without `unsafe ptrEq`) and packed open-addressed `Array UInt32`/`UInt64` hash tables. | `#guard`-tested only; **no `EnvModelT` soundness proof** over `Checker.lean`. | Harvest the SoA `DualArena` and packed hash-table layout into `IxCK.Kernel.Native` with full `EnvModelT` proofs, then retire `Experimental/X86`. |
| **Host `ixck` (`leanc` binary)** | Shipped host checker emitting `IXHC` v2 receipts by default (`R61`–`R67` proved in [AcceptPaths.lean](../Ix/Ledger/AcceptPaths.lean)). | Carries the Lean runtime/GC, `withExclusiveUnsafe`, `Address.blake3` FFI substitution, and `Runtime.markPersistent`. | Unify native checking onto `ixcc`-compiled `IxCK.Kernel.Native`, retiring the `leanc`/glibc runtime overhead. |

Once `IxCK.Kernel.Native` reaches `con-ron`-class throughput inside `ixcc
--exe` `ThreadShell`, `ixck` itself can also serve as an independent checker
in the diverse double-checking ensemble for the meta-level soundness proofs
(`IxCK`, `IxCC`, `CertiFRI`/`IxVM`) alongside `leanchecker` and
`con-leche`/`con-ron`/`con-agua`, complementing the Gen-1 compiler DDC path in
§6.1.

### 3.1 Native Caching & the `con-ix` Pure-Lean Kernel Track (`0.5.1 → 1.0`)

0.5.0 preserves full `16384/32768/32768/8192` cache sizing across out-of-order
dynamic slice-stealing prefix resets in
[NativeABI.lean](../IxCK/Kernel/Checker/NativeABI.lean) (`checkBatchLoop` /
`checkBatchLoopKeep` via `CacheProv.emptyFull`) and defers uniform inductive
block checks (`CFK1` `tag = 7`) to parallel Phase B. One main native-kernel
workstream closes the remaining gap to `con-ron`-class multi-core throughput:

- **`con-ix` pure-Lean native kernel evolution (`0.5.1 → 1.0`):** Alongside
  harvesting [Experimental/X86](../IxCK/Experimental/X86.lean)'s layout into
  `IxCK.Kernel.Native`, the `con-ix` track develops a pure-Lean 1.0 native
  kernel adapting `con-leche`'s dense hash-consed struct-of-arrays (SoA) arenas,
  open-addressing hash-map WHNF/defeq/infer caches, and binder usage annotations
  without circuit-compilation constraints. Written in pure total Lean so a
  single codebase compiles cleanly under both Lean 4 and `IxCC` Mode `0x03`
  (and [ThreadShell.lean](../IxCC/IxCC/X86/Exe/ThreadShell.lean) in 1.0),
  `con-ix` targets `con-ron` parity while proving soundness against the same
  ZFC `StrongModel` ([Core.lean](../IxCK/Kernel/SetTheory/Core.lean)).

### Retiring Host FFI & `unsafe` Helpers

None of the host FFI or `unsafe` shims below enter `IxCC`'s compiled closure
(`"native_interfaces": []`), but all remain in the Gen-0 host `ix`/`ixck`
binaries in 0.5.0 and are targeted for retirement in 1.0:

- **`Address.blake3` substitution:** `Address.admissionHash` is logically
  `Address.blake3Pure` ([Admission.lean](../Ix/Address/Admission.lean)) but
  executes via `@[implemented_by Address.blake3]`, recorded as the sole entry in
  `assumedSubstitutions` ([Roots.lean](../IxCK/Kernel/Audit/Roots.lean)) and
  differential-tested in [AddressPure.lean](../Tests/Ix/Kernel/AddressPure.lean).
  1.0 replaces this assumption with verified compiled/SIMD BLAKE3 matching
  `Blake3.Pure.hash`. (Separately, three unused default-argument `native_decide`
  sites in generic `Blake3.lean` signatures remain audited and uncalled in
  [trusted-externs.json](../IxCC/docs/trusted-externs.json).)
- **Retired K16 sharing pointer hint:** Formerly used `unsafe ptrAddrUnsafe`
  as a hash-cache bucket hint, audited in
  [Audit.lean](../Ix/HostAdmission/Audit.lean). Removed when K16 sharing search
  was deleted in favor of `IxON v6` `ConstantV6` + `WireCheckV6` bijectivity.
- **Host runtime hooks:** `Ix.Kernel.withExclusiveUnsafe`
  ([Exclusive.lean](../IxCK/Kernel/Exclusive.lean)), `unsafe
  Runtime.markPersistent` ([KernelAnnotate.lean](../Ix/Compile/KernelAnnotate.lean),
  [Pool.lean](../Ix/KernelCheck/Pool.lean),
  [Stream.lean](../Ix/KernelCheck/Stream.lean)), and root `Ix/` `@[extern]`
  bridges ([TracingTexray.lean](../Ix/TracingTexray.lean),
  [Keccak.lean](../Ix/Keccak.lean),
  [KernelCheck.lean](../Ix/KernelCheck.lean)). Retiring these follows from
  moving `ix`/`ixck` execution onto `ixcc`-compiled pure Lean.

---

## 4. Zero-Knowledge & Certified Prover Refinement (`0.5` Verifier-Only → `1.0` Certified Lean Prover)

Release 0.5.0 separates **verifier soundness** (proved for Protocol `v6` and
`v6-zk` Lean verifiers) from **prover witness hiding** (proved only on an
abstract Lean model, not on the shipped Rust prover):

| Property | 0.5.0 Status & Repository Anchor | Why Deferred | 1.0 Upgrade Path |
| --- | --- | --- | --- |
| **Transparent outer verifier soundness** | `~124`-bit classical byte-ROM on the single terminal outer verifier (`outerVerify_strict_sound_pinnedVk_bits_124`, `OuterSoundImportedBits124` in [OuterTiling2CompiledPinnedSound.lean](../Ix/Cert/MultiStark/OuterTiling2CompiledPinnedSound.lean)); `~61.5b` full-cap QROM (`BatchHasWitness`, unconstrained fixed columns) and `~64.0b` direct-only via `ix verify --qrom64` ([security.md](security.md)). | Protocol `v6` uses 32-byte BLAKE3-256 (`≤ 127.71b` classical / `~85b` BHT QROM) and `Fp^3`. | Migrate default profile to Protocol `v7`/`v7-zk` (`Fp^5` + `BLAKE2b-512` + `IXSTARK7`, non-default prototype documented in [stark-parameters.md](stark-parameters.md)) for 128-bit QROM-Q1. |
| **Hiding (`stark-zk`) outer verifier soundness** | `~123.7`-bit (`123b`) classical byte-ROM (`outerVerify_zk_sound_pinnedVk_bits_123_7` in [OuterZkSound.lean](../Ix/Cert/MultiStark/OuterZkSound.lean)). Pinned-VK specs leave `fixedTraceOkZk` and `KeygenZk.fixedRootZk` unevaluated at verify time; no compiled `zk` EP1 ELF exists. | Compiled `zk` ELFs deferred behind certified prover work and fixed-root evaluation. | Evaluate/certify `fixedRootZk`, compile grounded `zk` EP1 ELFs, and discharge multi-hop ZK extraction. |
| **Lean-model HVZK** | Proved in the classical ROM for CertiFRI's (`64a17ec8`) Lean-model `v6-zk` prover with fixed challenges: `v6Zk_hvzk`, `goldilocksExt3_v6Zk_hvzk`, and `goldilocksExt3_ultraCompact400KBZk_hvzk` (bound $N_{\text{RO}} \cdot L_{\text{unopened}} / |\text{Salt}|$; [Security128Audit.lean](../Ix/Cert/MultiStark/Security128Audit.lean), [Security128ClosureManifest.lean](../Ix/Cert/Security128ClosureManifest.lean)). Not quantum HVZK. | Covers the abstract Lean model only; the Rust prover is a separate implementation. | Extend to quantum HVZK and prove binary-level refinement from the certified Lean prover to the HVZK model. |
| **Rust prover witness hiding & honest disclosure** | [zk.rs](../crates/aiur/src/trace/stark/zk.rs) derives salts with keyed BLAKE3-CTR from a 32-byte seed with **no hiding proof**. Every `--mode stark-zk` prove, compress, or verify invocation prints `BatchVerifier.zkInProgressNotice` ([BatchVerifier.lean](../Ix/Cli/BatchVerifier.lean), [FormalAggregate.lean](../Ix/Cli/FormalAggregate.lean), [ProveCmd.lean](../Ix/Cli/ProveCmd.lean), [CompressCmd.lean](../Ix/Cli/CompressCmd.lean)). Ledger entry `R30` remains `.zkInProgress`. | Certifying the multi-threaded/GPU Rust prover is infeasible and out of scope for 0.5.0. | Replace the Rust prover with a fast **`IxCC`-compiled certified Lean prover** (built on pure-Lean `IxMP.Crypto` primitives), proving **both** soundness and witness hiding (HVZK/ZK over an explicit CSPRNG seed interface) against the executing binary; retire `zkInProgressNotice` and mark `R30` proved. |

---

## 5. Remaining Formal Soundness Discharges Across the 8-Link Chain (`0.5 → 1.0`)

### 5.1 Links 4–5: Aggregation Fidelity & In-Circuit Tightening

- **Automatic leaf discharge & `leaves` binding:** In the aggregation fidelity
  capstone, verified leaf entries and base-step properties are currently
  supplied conditionally rather than constructed automatically from
  `VmChildStatementWithCap`, and `generic_aggr_capstone_of_oracleGate_closed`
  ([RelativizedAggr.lean](../IxCCAiur/IxCCAiur/Compression/Oracle/RelativizedAggr.lean))
  leaves `leaves` unbound to the root node's children. In 1.0, an automatic
  leaf-entry constructor and base-step discharge eliminate the manual witness
  seam, and `leaves` is bound directly to the tree statement.
- **Auxiliary-binding folding (Shapes 12, 13, 14, 18) & non-`.checkEnv`
  digests:** In
  [FixedTraversalRel.lean](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedTraversalRel.lean),
  Shape 12 (`rangeRoot`) emits `[(od, node)]` (stricter, not unsound), while
  Shapes 13, 14, and 18 do not yet fold auxiliary binding or Mode-2 `@Eq`
  `Claim.check` leaves into the top-level environment predicate, and
  non-`.checkEnv` digests map to empty assumption sets (still preimage-pinned
  in the table). 1.0 folds auxiliary-binding and Mode-2 `@Eq` leaves directly
  into the tree-order capstone.
- **Four documented circuit loosenesses + two adjacent checks:** Inherited from
  `MultiStark::Aggregation` and listed in
  [RelativizedAggrCapstone.lean](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/RelativizedAggrCapstone.lean)
  and [security.md](security.md), leaving enforcement to callers / `ClaimPolicy`
  until a key rotation:
  1. `aggr_binding_class` and `aggr_binding_eq_addr` ignore `_version` and do
     not assert `Nil` on trailing bytes (`aggr_binding_eq_addr` also leaves
     `count` unconstrained and stops at role `8`).
  2. `aggr_verify_eq_check_record` leaves `flags` bits `4..7` unconstrained.
  3. `aggr_assert_codec_arity` skips arity checks for `codec ∉ {1, 2}` (Shape 18
     Mode 3a separately enforces `codec = 1`).
  4. `aggr_verify_bridge_cert` (`tag = 228`, `Claim.check`) accepts
     `cert_claim_addr = cert_const ∨ checked_const = cert_const` (versus strict
     equality for `tag = 229`, `Claim.checkEnv`).
  5. *Adjacent:* `ProofDeserialize::read_count` omits a `< 2^32` check (guarded
     externally by `claimBytes.size < 2^35` on Shape 17).
  6. *Adjacent:* Hops 1–3 of the in-circuit multi-arity FRI verifier
     (`MultiStark/MultiStark/Modules/PcsMultiArity.lean`) accept any valid
     prover-chosen arity schedule summing to the target reduction (host and
     codec enforce the canonical schedule).
  - *1.0 path:* Tighten all six checks in `MultiStark` circuits during the
    planned 1.0 key rotation (e.g., alongside `v7`/`v7-zk`), eliminating
    caller-side guards.

### 5.2 Links 6–7: Outer/Multi-Hop Extraction, Key Binding, Framing & Compiled Twins

- **`OuterTiling2MixedLink` / `OuterTiling2SingleLink` and segmented hop 1:**
  No declaration in the repository constructs either `OuterTiling2MixedLink` or
  `OuterTiling2SingleLink`
  ([OuterTiling2Link.lean](../Ix/Cert/ProgramBridge/OuterTiling2Link.lean)). Hop
  1 (`hop_pins[0]` in [outer-meta.json](../tools/ep1-tiling2/outer-meta.json))
  is a wide segmented `CompressWrap::verify_root` lowering evaluated outside CI
  by [KeyDiffHop1.lean](../Scripts/KeyDiffHop1.lean),
  [CheckHop1SegLink.lean](../Scripts/CheckHop1SegLink.lean), and
  [CheckHop1SegPins.lean](../Scripts/CheckHop1SegPins.lean) with no Lean
  derivation theorem. 1.0 supplies a certified link constructor from exported
  keys and a kernel-checked segmented hop-1 soundness theorem wired into CI.
- **`OuterRelativizedAfter` / `MultiHopRelativizedAfter` and in-circuit BLAKE3
  ROM extraction:** In
  [OuterRelEp1Claim.lean](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/OuterRelEp1Claim.lean)
  and
  [RelativizedAggr.lean](../IxCCAiur/IxCCAiur/Compression/Oracle/RelativizedAggr.lean),
  `outerStays`/`midStays`/`finalStays` and `innerRel` remain explicit
  hypotheses. Closing them requires: (i) concrete `keyedDigest` instantiation
  of the three in-circuit `v6` oracle gates (`Transcript::ch_sample8`,
  `Pcs::leaf_hash_at`, `Mmcs::mmcs_compress`), (ii) discharging
  `OracleGateExtract` over concrete `ObsFnV6` (bundling `SampleBoundG`,
  collision exclusion, blob pins, `< 2^40` buffers, and `¬ ExternalCheck`),
  (iii) lifting the narrow shrinker refinement modules to `ObsFnG`, and
  (iv) lifting fixed-key traversal modules to discharge `hExec`.
- **`ValidTreeOracleConsistent` & `ValidTreeCallsLogged`:** Explicit event
  conjuncts in [RelativizedRom.lean](../Ix/Cert/Aggr/RelativizedRom.lean)
  (carrying the `+ 1 / 2^256` lazy-ROM unlogged-query term under
  `resolveTreeAfter` / `resolveTree`). 1.0 discharges `ValidTreeCallsLogged`
  automatically from the oracle-parametric verifier execution trace.
- **Outer/leaf key-binding and package hypotheses:**
  `PinnedMidKeysBindPins`
  ([MultiHopRelExtract.lean](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/MultiHopRelExtract.lean)),
  `InnerAggrKeyBound`
  ([CompiledIxVMOuterExtract.lean](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMOuterExtract.lean)),
  `Ep1Tiling2TerminalRootSpec`, `StaticPolicy`, `DigestLink`,
  `frontAutoCertified`, `linkTypedWithEnv`, `buildFromExportPerChip`, and
  outdated `2519`-function count constants in
  [OuterRelEp1Claim.lean](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/OuterRelEp1Claim.lean),
  plus un-evaluated `FixedKeygen.fixedRoot` for the terminal 4-hop keys
  ([OuterTiling2CompiledPinnedSound.lean](../Ix/Cert/MultiStark/OuterTiling2CompiledPinnedSound.lean)).
  1.0 commits deterministic keygen recipes and `FIXED.bin` traces, evaluates
  `fixedRoot` certificates, refreshes stale constants, and discharges each
  binding predicate in CI.
- **`IXSTARK6\0` envelope framing:** `ix verify` parses `IXSTARK6\0` v3 headers
  ([StarkShrinker.lean](../Ix/Cli/StarkShrinker.lean),
  [FormalAggregate.lean](../Ix/Cli/FormalAggregate.lean)), whereas EP1 ELF
  frames carry bare `vkBytes ‖ Ix.Claim.ser claimBytes ‖ compactBytes` and do
  not inspect envelope metadata (`shrinker_vk_digest`, key policy, hop count).
  1.0 either verifies framing inside the compiled ELF or proves the
  frame-to-envelope bijection in
  [OuterClaimTiling2PinnedSound.lean](../Ix/Cert/MultiStark/OuterClaimTiling2PinnedSound.lean).
- **Missing compiled EP1 ELF twins (`fast`, `fast-lb5`, `zk`):** Compiled Mode
  `0x03` (`--nat-cells`) key-pinning and claim-binding EP1 verifiers are pinned
  and Route D-verified for transparent `compact`/`balanced` (1-hop) and
  `compact-lb5`/`balanced-lb5` (4-hop)
  ([OuterCompiledPinned.lean](../Ix/Cert/MultiStark/OuterCompiledPinned.lean),
  [OuterTiling2CompiledPinned.lean](../Ix/Cert/MultiStark/OuterTiling2CompiledPinned.lean),
  [OuterClaimPinned.lean](../Ix/Cert/MultiStark/OuterClaimPinned.lean),
  [OuterClaimTiling2Pinned.lean](../Ix/Cert/MultiStark/OuterClaimTiling2Pinned.lean),
  [VerifyEp1Elf.lean](../Scripts/VerifyEp1Elf.lean)).
  `fast`/`fast-lb5` lack pinned verifier definitions and ELFs, `zk` has
  reference specs only, and `FormalAggregate.lean` skips `checkOuterEp1Claim` on
  those profiles (still verified by `BatchVerifier.checkOuter`). 1.0 compiles
  and pins Mode `0x03` claim-binding EP1 ELFs for `fast`, `fast-lb5`, and `zk`
  as well.

### 5.3 Elaboration Certification (`R24`–`R26`) & Compiler Boundaries (`R56`)

- **Elaboration certification (`R24` `.ixa`, `R25` `--frontend-vk`, `R26`
  paired `--elab-proof`):** All three routes are `.dev` (refused by release
  `ix verify` with exit `2`; [VerifyCmd.lean](../Ix/Cli/VerifyCmd.lean)).
  [CompiledEndToEnd.lean](../IxCCAiur/IxCCAiur/Frontend/CompiledEndToEnd.lean)
  assumes unconstructed `CertifiedFrontendLinked` /
  `CertifiedFrontendLinkedBelow` witnesses, and `verifyElabIxonLitePure` covers
  `IxonLite` only (`fullCompiler = true` refused). 1.0 constructs concrete
  witnesses, pins frontend VKs in [formal-aiur.keys](../tools/formal-aiur.keys)
  and [ClaimPolicy.lean](../Ix/Cli/ClaimPolicy.lean), covers `fullCompiler`,
  and promotes `R24`–`R26` to release `ix verify`.
- **Compiler finalization (`R56`) & semantic limits:** `Ix.Cert.CompileCorrect`
  covers pure `Ix.Cert.compileReport`, leaving
  `Ix.RoleBinding.Compile.finalize`, display metadata, and mutual-block
  `DeclMatches` alignment stage-isolated. Additionally, [claims.md](claims.md)
  documents alias-fiber collapse under anonymous content addressing, the
  singleton-only `IsRefFalseConst` consumer corollary, and the known ZFC-sound
  accept-supersets relative to Lean `v4.37.1` (including the tracked legacy
  `IxVM-A` modeled-route nested-inductive gap).

### 5.4 Scaling Fixed-Trace Root Certification (`tiling2-fixed-root-check`, `0.5 → 1.0`)

In Release 0.5.0, checking `k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]`
for the 4-hop `lean-tiling2-v1` terminal keys relies on offline evaluation of
`FixedRootStream.fixedRootStreamed` ([FixedRootStream.lean](../Ix/Cert/ProgramBridge/FixedRootStream.lean))
via [CheckTiling2FixedRoot.lean](../Scripts/CheckTiling2FixedRoot.lean). Proved
bridges (`fixedRootStreamed_eq` in
[OuterTiling2FixedRoot.lean](../Ix/Cert/ProgramBridge/OuterTiling2FixedRoot.lean),
`tiling2FixedRootB_root_fast` in
[Tiling2FastColumns.lean](../Ix/Cert/ProgramBridge/Tiling2FastColumns.lean), and
`tiling2FixedRootB_transfer_of_congrB` via `fixedRootStreamed_congr` in
[OuterTiling2PinnedRootRun.lean](../Ix/Cert/ProgramBridge/OuterTiling2PinnedRootRun.lean))
allow a single run with `--also` to discharge both transparent `compact-lb5` and
`balanced-lb5` profiles (and `fast-lb5` under the same shape congruence).

At hop-4 scale—dominated by a single width-20 periodic shard with
`Periodic.fixedWidth 20 = 105` fixed columns
([Periodic.lean](../Aiur/Aiur/Tiling/Periodic.lean)) extended from $2^{24}$ to
$2^{29}$ rows ($56.37\text{B}$ LDE elements, $536.9\text{M}$ 840-byte leaf
hashes / $8.05\text{B}$ `Blake3.compress` calls)—the 0.5.0 baseline requires
**~9.4 hours** and **~232 GiB peak RSS** (`--cols 5 --rows 2 --ntt 0`) and
covers transparent keys only (omitting `KeygenZk.fixedRootZk` for hiding
`zk-*-lb5` keys, whose doubled $2^{30}$ coset would exceed 450 GiB under the
current layout). Peak memory and runtime are dominated by out-of-place recursive
`nttGo` allocations (`CertiFriP3/FixedKeygen.lean`), boxed `Array Goldilocks`
(`24 B/elem`), per-task `ownCopy` duplicates of the $2^{29}$-entry `twFwd`
table (`4 GiB` each), doubled boxed `Array RowState` (`~72–88 GiB`), and
bit-reversed random-stride gathers (`reverseBitsLen j 29`) across 32 GiB of
packed columns.

Release 1.0 executes a staged four-tier upgrade path while preserving standard
Lean axioms (`[propext, Classical.choice, Quot.sound]`):

| Tier | Architecture | Est. Hop-4 Time | Est. Peak RAM | TCB & Coverage Impact | Target |
| --- | --- | ---: | ---: | --- | --- |
| **0.5.0 Baseline** | Monolithic $2^{29}$ `nttGo` + 8-col `RowState` streaming | ~9.4 h | ~232 GiB | Trusts `leanc`/glibc; transparent only | Shipped |
| **Tier 0** | Solo `--cols 7 --rows 4`, `ByteArray` twiddles (no `ownCopy`), parallel `nodeFromLevels` | ~3.5–4.5 h | ~195–280 GiB | Unchanged (~30 LOC proof diff) | `0.5.x` |
| **Tier 1** | **Coset-factored DIF subtree streaming** + **unboxed in-place `ByteArray` NTT & flat BLAKE3** | **~10–25 min** | **~6–20 GiB** (~1.6 GiB w/ spill) | **0 TCB change**; extends cleanly to `KeygenZk.fixedRootZk` (64 cosets) and `v7` `BLAKE2b-512` | `0.6–0.7` |
| **Tier 2** | **`IxCC` Mode `0x03` native ELF + verified `ThreadShell`** + AVX2/AVX-512 (`Cert.lean` ISA bitmask) | **~0.5–3 min** | **~6–20 GiB** | **Smaller TCB**: retires `leanc`, C runtime, and `glibc`; CI-runnable on key rotations | `0.8–1.0` |
| **Tier 3** | **Proof-carrying keygen** (coset-sharded STARK/GKR or proximity-certified RS commitment) | **`< 1 s` verify** | **`< 100 MiB`** verify | Cryptographically sound (unlike naive spot-checking, which misses 1-cell AIR backdoors & selective leaf tampering); covers transparent + `fixedRootZk` | `1.0` |

**Key algorithmic lever (Tier 1 → Tier 2/3 foundation).** Because Plonky3 /
CertiFRI indexes Merkle leaf $j = q \cdot 2^k + r$ ($0 \le q < 2^{\text{lb}}$,
$0 \le r < 2^k$) at `reverseBitsLen (q * 2^k + r) (k + lb) = reverseBitsLen r k * 2^lb + reverseBitsLen q lb`,
and every circuit has committed log-height $k_i + \text{lb} \ge \text{lb}$, the
entire multi-matrix Merkle tree factors into **$2^{\text{lb}} = 32$ completely
independent subtrees** ($64$ for `fixedRootZk` at `lb + 1 = 6`). Subtree $q$
evaluates each circuit on the shifted coset $(s \cdot g_{k_i+\text{lb}}^u) \cdot \langle g_{k_i} \rangle$
($u = \operatorname{reverseBitsLen}(q, \text{lb})$) via an **in-place
Gentleman-Sande DIF** $2^{k_i}$-point NTT whose output is already in exact
Merkle leaf order—eliminating the $2^{29}$ `twFwd` table, turning random-stride
bit-reversed gathers into sequential cache-friendly reads, shrinking per-row
BLAKE3 state from 536.9M boxed `RowState`s to a flat 512 MiB `cv` buffer
(single-chunk fast path for width $\le 128$ columns) plus a 768-byte Merkle
frontier stack, and matching [ThreadShell.lean](../IxCC/IxCC/X86/Exe/ThreadShell.lean)'s
shared-nothing C1/C2 worker model (and Tier 3 coset-sharded recursive proving)
directly.

### 5.5 Deferred Conformance, Coverage, and Cleanup Backlog (`0.5.1 → 1.0`)

Beyond the major soundness and scalability milestones above, several non-blocking
hardening, conformance, and prover-cleanup items are queued for `0.5.1` and the
next coordinated key rotation:

- **Zero-key-rotation proof and operational hardening (`0.5.1`):**
  - *Cross-checker backend agreement:* formalize a unified agreement theorem
    showing that host `IxCK`, hand-written `IxVM-A`, and compiled `IxVM-C`
    establish the same claimed theorem address under their respective soundness
    hypotheses.
  - *Retired-key denylist:* add an explicit retired verifying-key denylist that
    rejects superseded VK digests even under custom or `ix dev` key paths.
  - *CLI coverage, ingress, and prover performance:* extend formal proofs linking
    CLI whole-check and aggregate coverage plus host pins to `Statement`, expand
    definitional-equality regression tests (including lazy structure projection
    cases), refuse `Named.original` records on strict section-5 ingress readers,
    and cache user-axiom lookups in `crates/ixon`'s prover `ClaimContext`.
- **Next key-rotation conformance and cleanup (`0.5.1 / 1.0`, ZFC-sound in `0.5.0`):**
  - *`RoleTable` v4 → v5 wrapper roles:* add dedicated `outParam`, `optParam`,
    and `autoParam` roles with explicit bound-wrapper validation and tighter
    wrapper-unfolding scoping across `Ix/RoleBinding/`, `IxVM-A`, `IxVM-C`,
    aggregation, and `crates/ixon`.
  - *Kernel definitional-equality and budget conformance:* align `IxCK` proof
    irrelevance checking with `irrel_commit` (common-type checking on `Prop`
    comparisons, optional for ZFC soundness) and tighten kernel loop-budget
    bounds.
  - *Single-inductive occurrence check and circuit slot cleanup:* add the
    single non-mutual inductive uniform-occurrence conformance check matching
    Lean's `inductive.cpp` on `IxVM-A`, and remove the dead channel-7 struct
    slot in `crates/ixvm`.

---

## 6. Compiler, Packaging & Verifier UX (`0.5 → 1.0`)

### 6.1 `IxCC` Compiler & Runtime

- **Wider `.ix.cert` ISA tag & `x86_64-avx512` / crypto lowering:**
  `--isa avx512 --exe --embed-cert` is refused at exit `2`
  ([Cli.lean](../IxCC/IxCC/Cli.lean)) because the trailer packs the ISA into a
  single `isaV3 : Bool` bit ([Cert.lean](../IxCC/IxCC/X86/Exe/Cert.lean)),
  encoding only `x86_64-base` vs. `x86_64-modern`. 1.0 widens this tag to an
  `IsaTarget` / feature bitmask and completes verified VEX/EVEX/crypto lowering
  (AVX2, AVX-512, AES-NI, PCLMULQDQ, IFMA, VAES, VPCLMULQDQ, SHA-NI) alongside
  stack-SROA, LICM, BCE, and RC code-size hygiene to close the `2.33–2.50×` gap
  vs. Clang/GCC/Rust on array and cryptography benchmarks
  ([ixcc-x86.md](ixcc-x86.md)).
- **Grounded multi-root `--exe` & richer root ABIs:** Grounded `--exe` refuses
  `lib.nUser != 1` (`ground.multiroot`), word-parameter roots (`word.w64-root`),
  and direct `String`/data results ([release-0.5-claim.md](../IxCC/docs/release-0.5-claim.md)).
  1.0 adds grounded multi-root linking, entry ABI width masking, and validated
  UTF-8/`String`/data shells, and retires legacy `--cert-mode 01|02` and
  `--shape-only` CLI routes in favor of Mode `0x03`.
- **Strict W^X segment layout:** Plain and `--stdin` ELFs place headers,
  `.rodata`, `.note.ixcc`, and shell data in RX `PT_LOAD[0]` (never RWX). 1.0
  splits read-only sections into a `PF_R`-only `PT_LOAD` (matching
  `ThreadShell.lean`'s `.rodata` split).
- **`IxCC` → `rustc` (LLVM) Compiler Parity Track (`0.7` "Gauss"):** While `0.6.0`
  already matches or beats `rustc`/Clang/GMP on certified SIMD leaf kernels
  (`IxFP` AVX-512 `99.5%` of GCC, `IxMP` ADX/AVX-512 `1.04–1.66×` faster than
  `libgmp`) and FBIP/persistent-tree workloads (`rbmap_fbip`, `queue`, `foldl`),
  four compiler-architecture tracks are explicitly scoped for **`0.7` ("Gauss")**
  to close the remaining `rustc`/LLVM gaps without destabilizing `0.6.0`:
  1. **Loop-invariant RC/uniqueness & bounds-check hoisting (`&mut [T]`-speed
     array loops):** Hoist uniqueness and bounds proofs out of tight mutable
     array loops (closing the `0.6.0` `2.33×` `array-qsort` and `1.47×` `nsieve`
     gaps vs. Clang/Rust) alongside general loop unrolling and auto-vectorization.
  2. **Live-range-splitting register allocation & interprocedural optimization:**
     Add greedy live-range splitting, rematerialization, shrink-wrapping,
     aggressive cross-function inlining, and x86 peepholes (`lea` 3-op folding,
     predicted `cmov`, µop fusion) to close the `~1.3–1.8×` retired-instruction
     gap on large state machines (`con-ix`, self-hosted `ixcc`).
  3. **General unboxed value layouts & stack-SROA:** Support unboxed inline
     structs, fixed arrays, niche-optimized flat enums, and stack allocation by
     default instead of requiring manual SoA encodings.
  4. **Modular separate-`.o` certified compilation & incremental linking:**
     Build per-module compilation and compositional certified linking on top of
     `IxCC.X86.Proof.CallSpec`, replacing multi-minute whole-program `.ixe`
     compiles and `~150 MiB` monolithic `.ix.cert` trailers.
- **Cross-arch & macOS backends (`0.7` "Gauss"):** `ixcc` targets `x86_64-linux`
  only in `0.5.0`/`0.6.0` ([install.md](install.md)). `0.7` adds a certified
  AArch64 ISA table (Kraken Rank 4), NEON/SVE lowering, ELF64/Mach-O emitters,
  and macOS release builds.
- **x86-64 specification, totality & Gen-0 trust:** In `x86-v0-local-semantics`,
  288 of 345 rows are mapped by source inspection to Sail-x86
  ([x86-reference-model.json](../IxCC/docs/x86-reference-model.json)) and 57
  newer rows remain unmapped, with no formal Sail-x86/LNSym equivalence proof;
  additionally, [ixcc-x86.md](ixcc-x86.md) reports `78,416+` differential tests
  versus `63,475` cases in
  [trusted-extern-ledger.md](../IxCC/docs/trusted-extern-ledger.md), which
  should be reconciled prior to publication. 1.0 completes formal Sail-x86/LNSym
  equivalence, pursues Gen-1 self-hosting with address-exact diverse double
  compilation (DDC) (retiring single-seed trust in Lean `v4.37.1` and the Gen-0
  host `ixcc` used for `verify-exe`), pairs it with diverse double-checking of
  the meta-level soundness proofs (`IxCK`, `IxCC`, `CertiFRI`/`IxVM`) across
  `leanchecker`, independent Lean kernels (`con-leche`, `con-ron`, `con-agua`),
  and `ixck` itself (§1), and adds an optional total/resource-bounded fragment
  (`tiers.total := false` in 0.5.0).
- **Verifier hardening & axiom-fence completion (`0.5.1`):** Before enabling
  [ThreadShell.lean](../IxCC/IxCC/X86/Exe/ThreadShell.lean) in 1.0, harden
  `verifyThreadExe` in [Thread.lean](../IxCC/IxCC/Cli/Thread.lean) (currently
  disabled at the CLI) to validate ELF execution headers, entry points,
  `PT_LOAD` flags/bounds/overlaps, and section headers; harden standalone
  `extractTrailer` callers in [Cert.lean](../IxCC/IxCC/X86/Exe/Cert.lean)
  against extra `PT_LOAD` segments outside paired `checkTrailer` paths; and add
  `#print axioms` fences to the 17 remaining unfenced theorems in `IxCCCorrect/`
  (matching [Fence.lean](../IxCC/IxCCCorrect/Fence.lean)).
- **Compiler budget ceilings & backend optimization wins (`0.5.1 → 1.0`):**
  Lift the quadratic `dispatchWork` closure-dispatch ceiling in
  [Defun.lean](../IxCC/IxCC/Anf/Defun.lean) (which caps escaping/lifted arity at
  ~255–510 despite the 32k tag space) and resolve the global-versus-program
  `maxBackWork` asymmetry in [Budget.lean](../IxCC/IxCC/Anf/Budget.lean); narrow
  `isTrivialStub` in [Driver.lean](../IxCC/IxCC/Lir/Opt/Driver.lean) so
  0-argument functions exceeding 400 blocks no longer skip all local SSA
  optimizations; wire the proved tail-recursion-modulo-cons pass
  ([Trmc.lean](../IxCC/IxCC/Lir/Opt/Trmc.lean)) into `Lir.Opt.run`; fix the
  structural `BEq` check on `KTerm` in
  [Reading.lean](../IxCC/IxCC/Src/KernelFront/Reading.lean) that breaks O(1)
  DAG memoization on cache hits; and reorder
  [Select/Driver.lean](../IxCC/IxCC/Xv/Select/Driver.lean) so
  [Schedule.lean](../IxCC/IxCC/Xv/Select/Schedule.lean) runs *after* BMI2/ADX
  `retarget` while lifting the `n ≤ 48` instruction segment cap.

### 6.2 Accept-Path Graduation & Fail-Closed Hardening

Across all 84 accept paths cataloged in
[AcceptPaths.lean](../Ix/Ledger/AcceptPaths.lean), 0.5.0 records **39**
`.release`, **21** `.dev`, **18** `.relabel`, and **6** `.remove` entries; by
theorem status, **9** `.proved` (`R61`–`R63`, `R65`–`R67`, `R72`–`R73`,
`R75`), **29** `.pendingTracks`, **1** `.zkInProgress` (`R30`),
and **45** `.nonRelease`; and on the exit-0 audit, **32** fixed, **2** pending
(`R81`, `R82`), and **50** not applicable. Aside from the proof discharges in
Sections 4–5 (with non-release/diagnostic paths remaining permanently outside
release `ix verify`), 1.0 closes five concrete hardening items:

1. **Additional digest pinning in `Scripts/Ep1/Accept.lean`:** 0.5.0 requires
   `--expected-claim-digest` fail-closed by default in
   [Accept.lean](../Scripts/Ep1/Accept.lean) (unless explicit dev
   `--allow-any-claim` is supplied), while `--expected-vk-digest` remains
   optional for key-pinning frames. 1.0 retires `--allow-any-claim` from
   release paths and pins VK digests uniformly.
2. **Raw EP1 ELF exit codes & legacy framing (`R81`, `R82`):** 0.5.0 ships
   Mode `0x03` claim-binding `claim-*` ELFs that verify inner-VK and claim
   digests in-binary, while raw EP1 ELFs still exit `0` when printing `#0`
   reject and legacy script-level frame builders (`R82`) remain for
   key-pinning profiles. 1.0 returns non-zero ELF exit codes directly on reject
   and retires legacy frame-builder pinning.
3. **Forbidden environment variables:** Move `IX_TILING2_OUTER_DIR`
   ([FormalAggregate.lean](../Ix/Cli/FormalAggregate.lean)) into
   `verifyForbiddenEnvVars` ([FormalAiur.lean](../Ix/Cli/FormalAiur.lean)).
4. **Fail-closed pin/metadata checks:** Remove the silent hex fallback in
   `embeddedCompiledPinDigestHex`
   ([FormalAiur.lean](../Ix/Cli/FormalAiur.lean)) and reject missing JSON
   fields in `parseTiling2PinnedMeta`
   ([StarkShrinker.lean](../Ix/Cli/StarkShrinker.lean)).
5. **User-facing banner synchronization:** Update remaining banners in
   [BatchVerifier.lean](../Ix/Cli/BatchVerifier.lean) and
   [ClaimPolicy.lean](../Ix/Cli/ClaimPolicy.lean) that still refer to
   `ChildKnowledgeAfter` or `--1hop` only.

### 6.3 Packaging, Dependencies & Distribution

- **Nix `nativeExecutors`, build RAM & CUDA ergonomics:**
  [flake.nix](../flake.nix) pins portable `x86-64-v3` Rust codegen
  (`+adx,+aes,+pclmulqdq`) and strips `nativeExecutors`
  (`def nativeExecutors : Bool := false`), forcing interpreter fallback in Nix
  builds. Cold source builds peak near ~56 GiB RSS while elaborating
  [Witness.lean](../IxCK/Kernel/Binding/Witness.lean)
  ([install.md](install.md)), and Nix+CUDA on non-NixOS requires manual
  `LD_PRELOAD`/`LD_LIBRARY_PATH` overrides. 1.0 pre-generates deterministic
  executors inside the Nix derivation, splits/compresses `Witness.lean` to cut
  build memory, ships clean CUDA library wrappers, and publishes `x86_64-base`,
  `x86_64-avx512`, and macOS artifacts.
- **Advisory cleanup (`deny.toml`):** [deny.toml](../deny.toml) ignores three
  unmaintained-crate advisories in optional/transitive `net` dependencies:
  `RUSTSEC-2024-0436` (`paste`), `RUSTSEC-2025-0141` (`bincode`, optional direct
  dependency in [Cargo.toml](../crates/ffi/Cargo.toml)), and
  `RUSTSEC-2026-0543` (`chrono` via `iroh` → `netwatch` → `wmi`). 1.0 replaces
  `bincode` with a maintained codec (or canonical Ixon), upgrades `iroh` / drops
  `paste`, and shrinks the `ix-ffi` surface as certified Lean replaces Rust.
- **Machine-readable `--json` output:** `ix verify` emits structured prose
  rather than `--json` ([cli.md](cli.md)), and `ixcc` likewise lacks `--json`.
  1.0 adds stable `--json` schemas to both tools.
- **Reproducible verification bundles & keygen provenance:**
  `tools/ep1-tiling2/` ships the six outer verifying keys and
  [manifest.json](../tools/ep1-tiling2/manifest.json), and
  `tools/ep1-tiling2-caps/` commits the per-hop sizing caps for offline
  re-derivation (`Scripts/KeyDiffTiling2.lean caps`) and hop-4 fixed-root
  verification (`tiling2-fixed-root-check` for transparent `compact-lb5` and
  `balanced-lb5`), while no prebuilt 4-hop prover bundle is shipped
  ([quickstart.md](quickstart.md) points to
  [BuildEp1Tiling2Bundle.sh](../Scripts/BuildEp1Tiling2Bundle.sh)). 1.0
  publishes self-contained Day-1 verification fixture bundles (proof, `.ixe`,
  expected digest, and receipt), distributes prebuilt `tiling2` prover bundles,
  and commits `FIXED.bin` traces / fixed-root checks across all six outer keys.

### 6.4 CI & Supply-Chain Hardening (`0.5.1`)

Several workflow-security, path-filter, and script-hardening items are queued
immediately for `0.5.1`:

- **PR-branch benchmark dispatch lockdown:** Harden
  [bench-pr.yml](../.github/workflows/bench-pr.yml) so `!benchmark`
  `workflow_dispatch` triggers cannot run a PR branch's copy of the workflow
  with repository secrets (require execution from the default-branch workflow
  or enforce strict same-repository and pinned-SHA guards).
- **Trusted Cachix write-token scoping:** Restrict `CACHIX_AUTH_TOKEN` pushes in
  [ci.yml](../.github/workflows/ci.yml) and
  [ixcc.yml](../.github/workflows/ixcc.yml) strictly to `refs/heads/main`,
  matching [nix.yml](../.github/workflows/nix.yml).
- **Path-filter, build-dependency, and gate coverage:** Watch
  `contracts/groth16/**` in [nix.yml](../.github/workflows/nix.yml) and
  [ci.yml](../.github/workflows/ci.yml) (and include `contracts/` plus
  [formal-aiur.keys](../tools/formal-aiur.keys) in
  [lakefile.lean](../lakefile.lean)'s `rustInputDeps`); include
  [IxCK/Kernel.lean](../IxCK/Kernel.lean),
  [IxCK/Resource.lean](../IxCK/Resource.lean), and
  [check-bytes-closure-manifest.txt](../Tests/Fixtures/check-bytes-closure-manifest.txt)
  in the `ixcc` path filter and [nix.yml](../.github/workflows/nix.yml); harden
  the `nm`/`nm -D` pipeline in
  [CheckVerifierLinkage.lean](../Scripts/CheckVerifierLinkage.lean) on stripped
  binaries so errors cannot mask symbol checks; and extend
  [CheckDocs.lean](../Scripts/CheckDocs.lean) and
  [CODEOWNERS](../.github/CODEOWNERS) coverage to [flake.nix](../flake.nix),
  `flake.lock`, and [lakefile.lean](../lakefile.lean).

---

## 7. Summary Upgrade-Path Table (`0.5.0 → 1.0`)

| Area | 0.5.0 Posture | Classification | 1.0 Target | Repository Anchor |
| --- | --- | --- | --- | --- |
| Set-theory universes, ROM/QROM, FRI bounds, Lean kernel/OS/HW | Explicit foundational axioms (`leanchecker` CI replay in 0.5.0) | **Permanent foundation** (kernel/seed surface shrinkable) | Retained as roots; shrink meta-kernel & seed TCB via diverse double-checking & Gen-1 DDC | [Core.lean](../IxCK/Kernel/SetTheory/Core.lean), [SecurityAudit.lean](../Ix/Cert/Security/SecurityAudit.lean), [claims.md](claims.md), [ci.md](ci.md) |
| Standalone `ixcc --exe` (incl. EP1 ELFs) | Zero C shim; Mode `0x03` unconditional soundness | Shipped (expand coverage) | Keep zero-C-shim model; cover all release profiles + multi-root | [CellsGroundedSound.lean](../IxCC/IxCCCorrect/CellsGroundedSound.lean), [CellsShipped.lean](../IxCC/IxCCCorrect/Ep1Bridge/CellsShipped.lean) |
| Multi-threaded `ixck-native` C driver | 2,709-line C harness + `--replay-only` `.o` + `DumpCfkc.lean` | Engineering debt | Replace with verified `ThreadShell` + streaming `.ixe` ingress | [ixck_native_harness.c](../tools/ixck-native/ixck_native_harness.c), [ThreadShell.lean](../IxCC/IxCC/X86/Exe/ThreadShell.lean) |
| `ThreadShell.lean` multi-core ELF64 | `0.5.0`: `2/78` proved, CLI refused; `Ix 1.0`: `78/78` `ByteEval` proved (`Thread/Proof.lean`), `thread-exe` wired | Engineering debt | Instantiate `LocalThread`, `clone`/`futex`, TSO; retire stale `ThreadShell.lean` docstring | [ThreadShell.lean](../IxCC/IxCC/X86/Exe/ThreadShell.lean), [Proof.lean](../IxCC/IxCC/X86/Exe/Thread/Proof.lean), [Cli.lean](../IxCC/IxCC/Cli.lean) |
| `IxCK` native throughput & FFI retirement | `IxCK.Kernel.Native` certified (full-size slice-steal resets & parallel `indDecl`); `Experimental/X86` unproved; host FFI shims | Engineering debt | Advance `con-ix` pure-Lean SoA/hash-map kernel (Lean 4 + `IxCC` Mode `0x03`/`ThreadShell`) with `StrongModel` proofs; retire host FFI/`unsafe` shims | [NativeABI.lean](../IxCK/Kernel/Checker/NativeABI.lean), [X86.lean](../IxCK/Experimental/X86.lean), [Roots.lean](../IxCK/Kernel/Audit/Roots.lean) |
| STARK PQ security profile | Protocol `v6` (`Fp^3`, BLAKE3-256; `61.5b`/`64.0b` QROM) | Parameter upgrade | Migrate default to `v7`/`v7-zk` (`Fp^5`, `BLAKE2b-512`, `IXSTARK7`, `128b` QROM-Q1) | [stark-parameters.md](stark-parameters.md), [security.md](security.md) |
| ZK prover hiding (`R30`) | Lean-model ROM HVZK only; Rust prover unproved (`zkInProgressNotice`) | Engineering debt | `IxCC`-compiled certified Lean prover (soundness + hiding) + quantum HVZK | [zk.rs](../crates/aiur/src/trace/stark/zk.rs), [Security128Audit.lean](../Ix/Cert/MultiStark/Security128Audit.lean), [BatchVerifier.lean](../Ix/Cli/BatchVerifier.lean) |
| Links 4–5 leaf discharge & circuit checks | Manual leaf-entry seam; 4+2 circuit loosenesses; un-folded Shapes 13/14/18 | Engineering debt | Automatic leaf constructor; fold aux bindings; tighten all 6 checks on key rotation | [RelativizedAggrCapstone.lean](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/RelativizedAggrCapstone.lean), [FixedTraversalRel.lean](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedTraversalRel.lean) |
| Links 6–7 outer/multi-hop links & framing | `OuterTiling2*Link` unproved; `OuterRelativizedAfter`, `ValidTreeCallsLogged`, key bindings explicit; bare ELF frames | Engineering debt | Construct links + hop-1 theorem; discharge `OracleGateExtract`/`hExec`/`ValidTreeCallsLogged`; certify `fixedRoot` & framing | [OuterTiling2Link.lean](../Ix/Cert/ProgramBridge/OuterTiling2Link.lean), [OuterRelEp1Claim.lean](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/OuterRelEp1Claim.lean), [RelativizedRom.lean](../Ix/Cert/Aggr/RelativizedRom.lean) |
| EP1 compiled ELF profile coverage | Mode `0x03` key-pinning + claim-binding ELFs for transparent `compact`/`balanced` (1-hop & 4-hop) | Engineering debt | Mode `0x03` claim-binding ELFs for `fast`, `fast-lb5`, and `zk` | [VerifyEp1Elf.lean](../Scripts/VerifyEp1Elf.lean), [OuterCompiledPinned.lean](../Ix/Cert/MultiStark/OuterCompiledPinned.lean) |
| Elaboration certification (`R24`–`R26`) & `R56` | `ix dev verify` only (`CertifiedFrontendLinked` unconstructed); `finalize` outside `CompileCorrect` | Engineering debt | Construct witnesses, pin frontend VKs, cover `fullCompiler`, promote `R24`–`R26`; fold `finalize`/mutual alignment | [CompiledEndToEnd.lean](../IxCCAiur/IxCCAiur/Frontend/CompiledEndToEnd.lean), [VerifyCmd.lean](../Ix/Cli/VerifyCmd.lean), [claims.md](claims.md) |
| `IxCC` verifier, ISA, opts, W^X, Sail-x86, self-hosting | `isaV3 : Bool`; shared RX `PT_LOAD[0]`; `verifyThreadExe` disabled; `dispatchWork`/`isTrivialStub`/`Trmc`/`Schedule` ceilings; 17 unfenced theorems; Gen-0 `verify-exe`; Linux x86-64 only | Engineering debt | Harden `verifyThreadExe`/`extractTrailer` & 17 fences; lift `Defun`/`Budget`/`Schedule`/`isTrivialStub` ceilings & wire `Trmc`; feature bitmask + AVX-512/crypto; `PF_R` split; Sail-x86/LNSym; AArch64/macOS; Gen-1 DDC | [Thread.lean](../IxCC/IxCC/Cli/Thread.lean), [Cert.lean](../IxCC/IxCC/X86/Exe/Cert.lean), [Defun.lean](../IxCC/IxCC/Anf/Defun.lean), [Driver.lean](../IxCC/IxCC/Lir/Opt/Driver.lean) |
| Verifier UX, fail-closed pins & packaging | Mandatory `--expected-claim-digest` in `Accept.lean`; `tools/ep1-tiling2-caps/` committed; `R81`–`R82` exit-0; no `--json`; stripped Nix `nativeExecutors`; 3 `deny.toml` ignores | Engineering debt | Non-zero ELF reject codes; `verifyForbiddenEnvVars` & fail-closed pin/metadata checks; `--json`; Nix executors & RAM reduction; Day-1 + `tiling2` prover bundles | [Accept.lean](../Scripts/Ep1/Accept.lean), [flake.nix](../flake.nix), [deny.toml](../deny.toml), [cli.md](cli.md) |
| CI & supply-chain hardening (`0.5.1`) | `bench-pr.yml` PR-ref dispatch; non-`main` Cachix push in `ci.yml`/`ixcc.yml`; path-filter, `rustInputDeps`, `nm` pipe & `CODEOWNERS` gaps | Engineering debt | Lock down `bench-pr.yml`; restrict Cachix push to `refs/heads/main`; close path-filter/build-dep/`CheckVerifierLinkage`/`CODEOWNERS` gaps | [bench-pr.yml](../.github/workflows/bench-pr.yml), [ci.yml](../.github/workflows/ci.yml), [CheckVerifierLinkage.lean](../Scripts/CheckVerifierLinkage.lean), [CODEOWNERS](../.github/CODEOWNERS) |
