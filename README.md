# Ix: a proof-carrying code platform for Lean 4

> We have just folded space from Ix. Many machines on Ix. New machines.

![Planet IX](https://upload.wikimedia.org/wikipedia/commons/5/5a/Planet_nine_artistic_plain.png)

-----------

**Ix 0.5** compiles [Lean 4](https://github.com/leanprover/lean4) environments into
**Ixon** — an alpha-invariant, content-addressed binary wire format — checks them
with a formally verified Lean kernel (**IxCK**), compiles them to certified native
x86-64 binaries (**IxCC**) or formal **Aiur** arithmetic circuits (**IxCCAiur**),
and produces verifiable post-quantum-friendly **CertiFRI** multi-STARK proofs of
Ixon typechecking and evaluation (**IxVM**).

## Release 0.5 Overview

| Component | Path | What it does |
| --- | --- | --- |
| **Ixon & Certified Compiler** | `Ix/CompileM.lean`, `Ix/Cert/`, `docs/Ixon.md` | Alpha-invariant content-addressed wire format (v5) and certified Lean-to-Ixon compiler (`Ix.Cert.compileReport`, proved by `Ix.Cert.CompileCorrect`). |
| **IxCK** | `IxCK/Kernel/`, `docs/kernel.md` | Certified Ixon typechecker derived from [con-leche](https://github.com/leanprover/con-leche). `Ix.Kernel.Admission.checkBytes_has_model` proves every accepted environment has a model in any set theory with an $\omega$-chain of Grothendieck universes (`checkBytes_no_proof_of_False`). |
| **IxVM & Formal Aiur** | `Aiur/`, `IxVM/`, `MultiStark/`, `crates/aiur/`, `crates/ixvm/`, `crates/ix-prover/` | First-order zkDSL and formal Aiur circuit implementation of Ixon typechecking and evaluation with recursive multi-STARK aggregation (`ix shard`, `ix prove`, `ix verify`) and optional CUDA acceleration. |
| **Post-Quantum CertiFRI STARKs** | `Ix/Cert/MultiStark/`, `crates/stark-key/`, `crates/stark-shrinker/` | Pure-Lean and Rust Protocol `v6` STARK verifiers backed by [CertiFRI](https://github.com/argumentcomputer/CertiFRI) (`927cad7`). Supported compact output is the transparent Endpoint 1 STARK shrinker (`ix compress --stark`, ~361–405 KiB `IXSTARK6` v3, zero trusted setup). |
| **IxCC (Certified x86-64)** | `IxCC/`, [IxCC/README.md](IxCC/README.md) | Certified Ixon-to-x86-64 native compiler with rechecked intermediate certificates (`ixcc compile`, `check-cert`, `verify-exe`). Zero-RC and plain-RC routes carry covered provenance (`provenanceCovered = true`); arbitrary-precision `--bignat` uses lib-pinned partial replay (`uncertifiedPolicyBit` set while `lowerRepBig` refinement remains unproved). |
| **IxCCAiur (Certified Aiur)** | `IxCCAiur/`, [IxCCAiur/README.md](IxCCAiur/README.md) | Certified Lean-to-Formal-Aiur circuit compiler (`open scoped Ix.Circuit`) compiling IxCC FIR directly to Formal Aiur circuits across Goldilocks, BN254 `Fr`, and BLS12-381 `Fr`. |
| **P2P Artifact Sharing** | `Ix/Cli/ServeCmd.lean`, `Ix/Cli/ConnectCmd.lean` | Content-addressed Ixon exchange over [iroh](https://www.iroh.computer/) (`ix serve`, `ix connect`). |

See [docs/formal-aiur-migration.md](docs/formal-aiur-migration.md) for formal Aiur
build commands and trust boundaries,
[docs/formal-aiur-unified-controller.md](docs/formal-aiur-unified-controller.md)
for how sharded claims and aggregation are proven,
[docs/stark-parameters.md](docs/stark-parameters.md) for STARK soundness parameters,
[IxCC/README.md](IxCC/README.md) for the certified native x86-64 compiler, and
[docs/ixcc-aiur-compiler.md](docs/ixcc-aiur-compiler.md) for the Lean-to-Aiur
circuit compiler.

### Cryptographic Endpoints & Security Claims

- **Default proofs (`ix prove` / `ix prove --aggregate`):** Transparent (not
  zero-knowledge) Goldilocks $F_p^3$ + BLAKE3 Protocol `v6` multi-STARKs with
  stage-1 out-of-domain pinning. `ix verify` decides acceptance with the pure-Lean
  CertiFRI batch verifier and bundled key checks (`Ix.Cert.MultiStark.ConsumerChecks`,
  `ConsumerKeyCheck`).
- **Supported compact output — Endpoint 1 STARK (`ix compress --stark`):**
  Shrinks an aggregate `CheckEnv` or `Catalog` root into a ~361–405 KiB transparent
  `IXSTARK6` v3 STARK with no trusted setup. `ix verify` checks the outer proof
  with CertiFRI's compact verifier (`OuterCompact.outerVerify_sound`, proved up to
  about 124 bits of hashing work in the random-oracle model for BLAKE3; about
  85-bit post-quantum collision resistance with 32-byte BLAKE3); inner aggregate
  verification inside the outer circuit rests on the recursive-composition heuristic.
- **Optional blinded STARK (`ix compress --stark-zk`):** Protocol `v6-zk`, blinded
  by design. `OuterCompact.outerVerify_zk_sound_bits_123_7` / `outerVerify_zk_sound_bits_123`
  prove 123.7-bit / 123-bit classical ROM soundness on the outer circuit (inner
  verification under the recursive-composition heuristic; QROM is out of 0.5 scope).
  CertiFRI (`927cad7`) proves an honest-verifier zero-knowledge (HVZK) theorem in the
  random-oracle model for a Lean model of `v6-zk`, while no hiding property is proved
  for the shipped Rust prover.
- **Legacy pairing demonstrations (not supported in production):** BN254 and
  BLS12-381 KZG/PLONK compression (`ix compress --aiur-stages`, `--aiur-gl`,
  `--aiur-chain`) and Solidity verifiers (`contracts/`) are retained as legacy
  pairing demonstrations only. No release verifying key or stage manifest is
  bundled for them.

### Certified Ixon Kernel (`IxCK`)

`IxCK/Kernel` is Ix's standalone typechecker for canonical `ixon` bytes. Its entry
point `Ix.Kernel.Admission.checkBytes` is proved sound by
`Ix.Kernel.Admission.checkBytes_has_model` (any accepted environment has a model in
every set theory with an $\omega$-chain of Grothendieck universes,
`Ix.Kernel.SetTheory`), yielding `checkBytes_no_proof_of_False`. The proofs use
only Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`);
`Models/SetTheory` constructs a set theory from $\omega$ inaccessible cardinals.
See [docs/kernel.md](docs/kernel.md) for what is proved, what is trusted, and what
the audit gate checks:

```sh
lake run check-kernel --with-model
```

## Usage

### Prerequisites

- Linux (`x86_64-linux` or `aarch64-linux`). macOS is not currently supported.
- Clang / `libclang` for `rust-bindgen` (`LIBCLANG_PATH` set per
  https://rust-lang.github.io/rust-bindgen/requirements.html), or enter `nix develop`.

### Build

```sh
# Build the Ix library and CLI
lake build
lake build ix

# Optionally install the `ix` binary on PATH
lake run install
```

The prover runs inside `ix`; proving commands compile and cache formal Aiur
artifacts in the checkout `ix` was built in (an installed copy locates the checkout
via `IX_ROOT`, or accepts prebuilt artifacts via `--aiur-artifact` /
`IX_AIUR_ARTIFACT`, `--aggr-artifact` / `IX_AGGR_ARTIFACT`, and
`--verifier-artifact` / `IX_VERIFIER_ARTIFACT`).

### Common Commands

```sh
# Compile a Lean file to a content-addressed Ixon environment (.ixe)
lake exe ix compile <file>.lean --out <file>.ixe

# Check a compiled .ixe with the certified IxCK kernel
lake exe ix check --ixe <file>.ixe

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
lake -d IxCC exe ixcc verify-exe <out-bin>
```

### CUDA-Accelerated Aiur Proving

CUDA is opt-in: ordinary Cargo and Lake builds remain CPU-only and require no CUDA
toolkit or runtime. Build `ix` with `IX_CUDA=1` (also accepts `true` or `yes`) on a
machine with an NVIDIA GPU and `nvcc`, then pass `--gpu-device N`:

```sh
IX_CUDA=1 lake build ix
lake exe ix compile Benchmarks/Compile/CompileInitStd.lean --out InitStd.ixe
lake exe ix prove --gpu-device 0 --ixe InitStd.ixe Vector.extract_append
```

GPU proofs use the same Goldilocks/BLAKE3 protocol and wire format as CPU proofs
and remain verifiable on CPU. Multi-GPU sharded aggregation
(`ix prove --aggregate --lanes N --gpu-device 0 --ixe E --ixes M`) is documented in
[docs/formal-aiur-orchestration.md](docs/formal-aiur-orchestration.md). Benchmarks
are tracked at https://bencher.dev/console/projects/ix/plots (`ix bench`,
[docs/benchmarking.md](docs/benchmarking.md)).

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
# Build the Mathlib-free Ix CLI and IxCC compiler CLI
nix build .#ix
nix build .#ixcc-cli

# Enter the Lean + Rust development shell
nix develop
```

Pass `--accept-flake-config` to use the Cachix binary cache
(`https://argumentcomputer.cachix.org`). Nix builds compile Rust with portable
`x86-64-v3` codegen for cacheability; inside `nix develop`, `cargo` and `lake` use
`-Ctarget-cpu=native` via `.cargo/config.toml`.
