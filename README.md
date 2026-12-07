<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/ix-logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/ix-logo-light.svg">
    <img src="docs/assets/ix-logo-light.svg" alt="Ix" width="168">
  </picture>

  <h1>Ix — A post-quantum certified compiler and zkVM for Lean</h1>

  <p>
    <strong>Release 0.5.0</strong> &middot; Lean <code>4.34.1</code> (<code>ix --version</code> = <code>4.34.1|0.5.0</code>) &middot;
    <a href="https://argument.xyz/blog/ix-0-5">Release 0.5 Announcement</a> &middot;
    <a href="docs/README.md">Docs</a> &middot;
    <a href="docs/quickstart.md">Quickstart</a> &middot;
    <a href="docs/security.md">Security</a> &middot;
    <a href="docs/cli.md">CLI</a>
  </p>
</div>

**Ix** compiles [Lean 4](https://github.com/leanprover/lean4) environments into
**Ixon** — an alpha-invariant, content-addressed binary wire format — typechecks
them with a formally verified Lean kernel (**IxCK**), compiles them to certified
native x86-64 binaries (**IxCC**) or formal **Aiur** arithmetic circuits
(**IxCCAiur**), and produces transparent, post-quantum **CertiFRI** multi-STARK
proofs of Ixon typechecking and evaluation (**IxVM**).

For the release walkthrough and interactive browser verifier, see the
[Release 0.5 announcement](https://argument.xyz/blog/ix-0-5). For the full
system paper and amortized margin-proof framing, see *"Ix: But It Does Fit in
the Margin!"* (preprint).

<table>
  <tr>
    <td align="center" width="25%">
      <a href="docs/Ixon.md">
        <picture>
          <source media="(prefers-color-scheme: dark)" srcset="docs/assets/ixon-dark.svg">
          <source media="(prefers-color-scheme: light)" srcset="docs/assets/ixon-light.svg">
          <img src="docs/assets/ixon-light.svg" alt="IXON" width="124">
        </picture>
      </a><br/>
      <sub><strong>Wire IR</strong><br/>Content-Addressed Ixon v5</sub>
    </td>
    <td align="center" width="25%">
      <a href="docs/kernel.md">
        <picture>
          <source media="(prefers-color-scheme: dark)" srcset="docs/assets/ixck-dark.svg">
          <source media="(prefers-color-scheme: light)" srcset="docs/assets/ixck-light.svg">
          <img src="docs/assets/ixck-light.svg" alt="IXCK" width="124">
        </picture>
      </a><br/>
      <sub><strong>Certified Kernel</strong><br/>Set-Theoretic Soundness</sub>
    </td>
    <td align="center" width="25%">
      <a href="docs/formal-aiur-migration.md">
        <picture>
          <source media="(prefers-color-scheme: dark)" srcset="docs/assets/ixvm-dark.svg">
          <source media="(prefers-color-scheme: light)" srcset="docs/assets/ixvm-light.svg">
          <img src="docs/assets/ixvm-light.svg" alt="IXVM" width="124">
        </picture>
      </a><br/>
      <sub><strong>Post-Quantum zkVM</strong><br/>CertiFRI Multi-STARKs</sub>
    </td>
    <td align="center" width="25%">
      <a href="IxCC/README.md">
        <picture>
          <source media="(prefers-color-scheme: dark)" srcset="docs/assets/ixcc-dark.svg">
          <source media="(prefers-color-scheme: light)" srcset="docs/assets/ixcc-light.svg">
          <img src="docs/assets/ixcc-light.svg" alt="IXCC" width="124">
        </picture>
      </a><br/>
      <sub><strong>Certified Compiler</strong><br/>Zero-C x86-64 ELF</sub>
    </td>
  </tr>
</table>

## Release 0.5.0 Overview

| Component | Path | What it does |
| --- | --- | --- |
| **Ixon & Certified Compiler** | `Ix/CompileM.lean`, `Ix/Cert/`, [docs/Ixon.md](docs/Ixon.md) | Alpha-invariant content-addressed wire format (v5) and certified Lean-to-Ixon compiler (`Ix.Cert.compileReport`, proved by `Ix.Cert.CompileCorrect`). |
| **IxCK** | `IxCK/Kernel/`, [docs/kernel.md](docs/kernel.md) | Certified Ixon typechecker derived from [con-leche](https://github.com/leanprover/con-leche). `Ix.Kernel.Admission.checkBytes_has_model` proves every accepted environment has a model in any set theory with an $\omega$-chain of Grothendieck universes (`checkBytes_no_proof_of_False`). |
| **IxVM & Formal Aiur** | `Aiur/`, `IxVM/`, `MultiStark/`, `crates/aiur/`, `crates/ixvm/`, `crates/ix-prover/` | First-order zkDSL and formal Aiur circuit implementation of Ixon typechecking and evaluation with recursive multi-STARK aggregation (`ix shard`, `ix prove`, `ix verify`) and optional CUDA acceleration. |
| **Post-Quantum CertiFRI STARKs** | `Ix/Cert/MultiStark/`, `crates/stark-key/`, `crates/stark-shrinker/` | Pure-Lean and Rust Protocol `v6` STARK verifiers backed by [CertiFRI](https://github.com/argumentcomputer/CertiFRI) (`927cad7`). Supported compact output is the transparent Endpoint 1 STARK shrinker (`ix compress --stark` / `--stark-zk`, `IXSTARK6` v3, 1–8 hops, zero trusted setup), verified live in Lean by `OuterCompact.outerAcceptsStrict`. |
| **IxCC (Certified x86-64)** | `IxCC/`, [IxCC/README.md](IxCC/README.md) | Certified Ixon-to-x86-64 native compiler (`ixcc compile`, `check-cert [--stdin]`, `verify-exe`) with `0` native externs and `180/180` `RootUse` capstones, compiling a standalone certified Endpoint 1 STARK verifier x86-64 ELF (`OuterCompiled`, `983 KiB` core, `34.76 ms` median live Linux `stdin` verification). Zero-RC and plain-RC routes carry covered provenance (`provenanceCovered = true`); arbitrary-precision `--bignat` uses lib-pinned partial replay (`uncertifiedPolicyBit` set while `lowerRepBig` refinement remains unproved). |
| **IxCCAiur & Certified Frontend** | `IxCCAiur/`, [IxCCAiur/README.md](IxCCAiur/README.md) | Certified Lean-to-Formal-Aiur circuit compiler (`open scoped Ix.Circuit`) targeting Goldilocks, BN254 `Fr`, and BLS12-381 `Fr`, with a 180-root `CompiledIxVMClosureManifest` (`53,693` constants, standard Lean axioms only) and all 4 `IxCCAiur.Frontend.*` circuits (`verifyParsePure`, `verifyElabPure`, `verifyElabStxPure`, `verifyElabIxonLitePure`) 100% `[CERTIFIED]` backing `ix elab`. |
| **P2P Artifact Sharing** | `Ix/Cli/ServeCmd.lean`, `Ix/Cli/ConnectCmd.lean` | Content-addressed Ixon exchange over [iroh](https://www.iroh.computer/) (`ix serve`, `ix connect`). |

**Documentation guides:** [docs/README.md](docs/README.md) (index),
[docs/install.md](docs/install.md), [docs/quickstart.md](docs/quickstart.md),
[docs/claims.md](docs/claims.md), [docs/security.md](docs/security.md),
[docs/stark-parameters.md](docs/stark-parameters.md),
[docs/hardware.md](docs/hardware.md), [docs/cli.md](docs/cli.md),
[docs/formal-aiur-migration.md](docs/formal-aiur-migration.md),
[docs/formal-aiur-unified-controller.md](docs/formal-aiur-unified-controller.md),
[IxCC/README.md](IxCC/README.md), and
[docs/ixcc-aiur-compiler.md](docs/ixcc-aiur-compiler.md).

## Cryptographic Endpoints & Security Claims

- **Default proofs (`ix prove` / `ix prove --aggregate`):** Transparent (not
  zero-knowledge) Goldilocks $F_p^3$ + 32-byte BLAKE3-256 Protocol `v6`
  multi-STARKs with mandatory stage-1 out-of-domain pinning
  (`stage_1_pinning = 1`). `ix verify` decides acceptance with the pure-Lean
  CertiFRI batch verifier and bundled key checks
  (`Ix.Cert.MultiStark.ConsumerChecks`, `ConsumerKeyCheck`; **124-bit**
  single-proof / **123-bit** two-run byte-ROM, **~61.7-bit** full-cap /
  **64.0-bit** `≤ 2^23` ideal-sponge standard-QRO). Pass `--ixvm-vk` /
  `--aggr-vk` for the zero-Rust-FFI pure-Lean production verification path.
- **Supported compact output — Endpoint 1 STARK (`ix compress --stark`):**
  Shrinks an aggregate `CheckEnv` or `Catalog` root into a compact transparent
  `IXSTARK6` v3 STARK (1–8 hops, zero trusted setup; ~361–405 KiB at 1–4 hops,
  ~495–498 KiB at 8 hops on full `Init+Std` / `Mathlib`). `ix verify` checks the
  outer proof with CertiFRI's strict compact verifier
  (`OuterCompact.outerAcceptsStrict`, with `--outer-vk` / `--outer-vk-digest` /
  `--outer-meta` / `--outer-meta-digest` for `1..=8`-hop `lean-tiling2-v1`
  chains), proved sound up to **124 bits** classical byte-ROM on the outer proof
  (`OuterCompact.outerVerify_sound`), composed constructively across 1–8-hop
  `LeanTiling2V1` / `CompressWrap` / `FixedHop` chains at **123 bits** classical
  byte-ROM (`CompiledIxVMOuterE2E`, `ConstructiveMultiHopAllShapesE2E`,
  `FrontendMultiHopE2E`, `CompressWrapMultiHopE2E`, under
  `ChildKnowledgeAfter`), plus **~61.7-bit** full-cap (default) / **64.0-bit**
  per-preset outer caps (`balanced ≤ 2^22`, `fast ≤ 2^24`, `compact ≤ 2^19`; ZK
  `≤ 2^21/2^23/2^18`, enforced at runtime via `ix verify --qrom64`; `2^23` EP1
  requires `fast` via `IX_AIUR_SHRINK_FAST_POW=1`) ideal-sponge standard-QRO
  (`Release05.SecurityAudit`, `CompiledIxVMOuterQrom`, `CompiledIxVMFullQrom`,
  `CompiledIxVMShippedOuterQrom`; about 85-bit BHT post-quantum collision
  resistance on 32-byte BLAKE3).
- **Optional blinded STARK (`ix compress --stark-zk`):** Protocol `v6-zk`,
  blinded by design. `OuterCompact.outerVerify_zk_sound_bits_123_7` /
  `outerVerify_zk_sound_pinnedVk_bits_123_7` / `outerVerify_zk_sound_bits_123`
  prove **123.7-bit / 123-bit** classical byte-ROM soundness on the outer
  circuit (composed constructively across 1–8-hop chains under
  `ChildKnowledgeAfter`), and `Ix.Cert.Release05.SecurityAudit` proves
  **~61.7-bit / 61.5-bit** full-cap and **64.0-bit** (`≤ 2^21/23/18`)
  ideal-sponge standard-QRO soundness for the 1-shard hiding outer compact
  verifier (`outerCompactZk_outerZkKeyCheck{,PinnedVk}_stdQro*`,
  `stdQro64_verifySingleMultiZk_*`). CertiFRI (`927cad7`) proves an
  honest-verifier zero-knowledge (HVZK) theorem in the ROM for a Lean model of
  `v6-zk`, while **no hiding property is proved for the shipped Rust prover**.
- **Legacy pairing demonstrations (not supported in production):** BN254
  (~100b classical exTNFS, 0b PQ) and BLS12-381 (~113.4b classical Cheon on
  Filecoin `challenge_19`, 0b PQ) KZG/PLONK compression (`ix legacy`,
  `--aiur-stages`, `--aiur-gl`, `--aiur-chain`) and Solidity verifiers
  (`contracts/`) are retained as legacy demonstrations only and refused by
  `ix verify` unless `--allow-legacy` is passed. No release verifying key or
  stage manifest is bundled for them.

## Reference End-to-End GPU Benchmarks (NVIDIA H200)

| Workload | Constants (Total → Claimable) | Prove + Aggregate | Root → 8-Hop Shrunk STARK | Pure-Lean Verify | Tamper Suite |
| --- | --- | --- | --- | --- | --- |
| **`Init + Std`** | `117,694` → `99,465` | `10m 09s` | `11.91 MiB` → `498.28 KiB` | `69.44 ms` | `12/12` rejected |
| **Full `Mathlib`** (`1.47T` cells) | `783,115` → `684,691` | `77m 05s` | `11.90 MiB` → `494.62 KiB` | `58.57 ms` | `12/12` rejected |

## Certified Ixon Kernel (`IxCK`)

`IxCK/Kernel` is Ix's standalone typechecker for canonical `ixon` bytes. Its
entry point `Ix.Kernel.Admission.checkBytes` is proved sound by
`Ix.Kernel.Admission.checkBytes_has_model` (any accepted environment has a model
in every set theory with an $\omega$-chain of Grothendieck universes,
`Ix.Kernel.SetTheory`), yielding `checkBytes_no_proof_of_False`. The proofs use
only Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`);
`Models/SetTheory` constructs a set theory from $\omega$ inaccessible cardinals.
See [docs/kernel.md](docs/kernel.md) for what is proved, what is trusted, and
what the audit gate checks:

```sh
lake run check-kernel --with-model
```

## Usage

### Prerequisites

- Linux (`x86_64-linux` or `aarch64-linux`). macOS is not currently supported.
- Clang / `libclang` for `rust-bindgen` (`LIBCLANG_PATH` set per
  https://rust-lang.github.io/rust-bindgen/requirements.html), or enter
  `nix develop`.
- See [docs/install.md](docs/install.md) and
  [docs/hardware.md](docs/hardware.md) for full build prerequisites, memory
  sizing (~56 GiB peak RSS for cold source builds vs. 8–16 GiB for verification),
  and GPU tiers.

### Build

```sh
# Build the Ix library and CLI
lake build
lake build ix

# Optionally install the `ix` binary on PATH
lake run install
```

The prover runs inside `ix`; proving commands compile and cache formal Aiur
artifacts in the checkout `ix` was built in (an installed copy locates the
checkout via `IX_ROOT`, or accepts prebuilt artifacts via `--aiur-artifact` /
`IX_AIUR_ARTIFACT`, `--aggr-artifact` / `IX_AGGR_ARTIFACT`, and
`--verifier-artifact` / `IX_VERIFIER_ARTIFACT`).

### Common Commands

```sh
# Compile a Lean file to a content-addressed Ixon environment (.ixe)
lake exe ix compile <file>.lean --out <file>.ixe

# Parse, elaborate, and emit/verify a certified .ix frontend ElabClaim
lake exe ix elab <source>.ix --out <file>.ixe --claim-out <file>.claim

# Check a compiled .ixe with the standalone certified IxCK kernel (`ixck`)
lake exe ixck check <file>.ixe

# Compute the content address of a constant
lake exe ix addr-of --ixe <file>.ixe <Constant.Name>

# Shard an environment and generate an aggregated multi-STARK proof
lake exe ix shard <file>.ixe --out <file>.ixes
lake exe ix prove --aggregate --ixe <file>.ixe --ixes <file>.ixes

# Verify an aggregate proof (from the store or a file)
lake exe ix verify --aggregate <proof-addr-or-file>

# Shrink an aggregate proof into a compact transparent Endpoint 1 STARK
lake exe ix compress --stark <proof-addr-or-file>
lake exe ix verify --aggregate <shrunk-proof-addr-or-file>

# Compile an Ixon closure to a certified native x86-64 ELF executable (IxCC)
lake -d IxCC exe ixcc compile <file>.ixe --equations <file>.equations.json \
  --root <Constant.Name> --rc on --opt --exe <out-bin> --embed-cert
lake -d IxCC exe ixcc check-cert <file>.ixe --equations <file>.equations.json \
  --root <Constant.Name> --cert <out>.cert [--stdin]
lake -d IxCC exe ixcc verify-exe <out-bin>
```

### CUDA-Accelerated Aiur Proving

CUDA is opt-in: ordinary Cargo and Lake builds remain CPU-only and require no
CUDA toolkit or runtime. Build `ix` with `IX_CUDA=1` (also accepts `true` or
`yes`) on a machine with an NVIDIA GPU and `nvcc`, then pass `--gpu-device N`:

```sh
IX_CUDA=1 lake build ix
lake exe ix compile Benchmarks/Compile/CompileInitStd.lean --out InitStd.ixe
lake exe ix prove --gpu-device 0 --ixe InitStd.ixe Vector.extract_append
```

GPU proofs use the same Goldilocks/BLAKE3 protocol and wire format as CPU proofs
and remain verifiable on CPU. Multi-GPU sharded aggregation
(`ix prove --aggregate --lanes N --gpu-device 0 --ixe E --ixes M`) is documented
in [docs/formal-aiur-orchestration.md](docs/formal-aiur-orchestration.md).
Benchmarks are tracked at https://bencher.dev/console/projects/ix/plots
(`ix bench`, [docs/benchmarking.md](docs/benchmarking.md)).

### Testing

**Lean host & proof tests:**

```sh
# Primary host test suite (registered in Tests/Main.lean)
lake test

# Run specific suites or tiers (primary, manual, ci:<job>, landing)
lake test -- --list
lake test -- <name>...
lake test -- --tier <tier>

# Module coverage, kernel audit, Ixon tests, and IxCK proofs
lake run check-modules
lake run check-kernel --with-model
lake exe ixon-tests
lake -d IxCK build --wfail
lake build --wfail IxSharingVerify
```

**Rust tests:**

```sh
cargo test --workspace
# or: cargo nextest run --workspace
```

**IxCC compiler tests:**

```sh
lake -d IxCC build
```

See [IxCC/README.md](IxCC/README.md) for the full list of IxCC verification and
native execution suites.

### Nix

The flake supports `x86_64-linux` and `aarch64-linux` (macOS is not supported).
Enable flakes (`experimental-features = nix-command flakes` in `nix.conf`), then:

```sh
# Build the Mathlib-free Ix CLI, standalone kernel checker, and IxCC compiler CLI
nix build .#ix
nix build .#ixck
nix build .#ixcc-cli

# Enter the Lean + Rust development shell
nix develop
```

Pass `--accept-flake-config` to use the Cachix binary cache
(`https://argumentcomputer.cachix.org`). Nix builds compile Rust with portable
`x86-64-v3` codegen for cacheability; inside `nix develop`, `cargo` and `lake`
use `-Ctarget-cpu=native` via `.cargo/config.toml`.
