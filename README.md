<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/ix-logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/ix-logo-light.svg">
    <img src="docs/assets/ix-logo-light.svg" alt="Ix" width="168">
  </picture>

  <h1>Ix — A certified compiler and proof system for Lean</h1>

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
them under the formally verified rules of **IxCK**, and compiles programs to
x86-64 binaries (**IxCC**) or **Aiur** arithmetic circuits (**IxCCAiur**).
**IxVM** produces transparent **CertiFRI** multi-STARK proofs for these circuits.
The [post-quantum bounds](#cryptographic-endpoints--security-claims) apply to
verifier calls in the typed ideal-sponge model. For the default compiled circuit
(`ixvm-c`), all 31 substituted functions carry kernel-checked backward contracts
with bodies pinned by digest, while the native link gate (`ShippedLinkGate.ok` /
`Scripts/CheckIxvmFir.lean`) validates the Aiur wrapper bodies, package pins, and
driver hypotheses.

For the release walkthrough and interactive browser verifier, see the
[Release 0.5 announcement](https://argument.xyz/blog/ix-0-5). For the full
system paper and amortized margin-proof framing, see *"Ix: But It Does Fit in
the Margin!"* (preprint).

<table>
  <tr>
    <td align="center" width="25%">
      <a href="crates/ixon/src/lib.rs">
        <picture>
          <source media="(prefers-color-scheme: dark)" srcset="docs/assets/ixon-dark.svg">
          <source media="(prefers-color-scheme: light)" srcset="docs/assets/ixon-light.svg">
          <img src="docs/assets/ixon-light.svg" alt="IXON" width="124">
        </picture>
      </a><br/>
      <sub><strong>Wire IR</strong><br/>Content-Addressed Ixon v5</sub>
    </td>
    <td align="center" width="25%">
      <a href="IxCK/Kernel.lean">
        <picture>
          <source media="(prefers-color-scheme: dark)" srcset="docs/assets/ixck-dark.svg">
          <source media="(prefers-color-scheme: light)" srcset="docs/assets/ixck-light.svg">
          <img src="docs/assets/ixck-light.svg" alt="IXCK" width="124">
        </picture>
      </a><br/>
      <sub><strong>Certified Kernel</strong><br/>Set-Theoretic Soundness</sub>
    </td>
    <td align="center" width="25%">
      <a href="Aiur/Aiur/Modules.lean">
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
| **Ixon & Certified Compiler** | `Ix/CompileM.lean`, `Ix/Cert/`, [crates/ixon/src/lib.rs](crates/ixon/src/lib.rs) | Alpha-invariant content-addressed wire format (v5) and certified Lean-to-Ixon compiler (`Ix.Cert.compileReport`, proved by `Ix.Cert.CompileCorrect`). |
| **IxCK** | `IxCK/Kernel/`, [IxCK/Kernel.lean](IxCK/Kernel.lean) | Certified Ixon typechecker derived from [con-leche](https://github.com/leanprover/con-leche). `Ix.Kernel.Admission.checkBytes_has_model` proves every accepted environment has a model in any set theory with an $\omega$-chain of Grothendieck universes (`checkBytes_no_proof_of_False`). |
| **IxVM & Formal Aiur** | `Aiur/`, `IxVM_A/`, `IxCCAiur/`, `MultiStark/`, `crates/aiur/`, `crates/ixvm/`, `crates/ix-prover/` | First-order zkDSL and Aiur circuit implementations of Ixon typechecking with recursive multi-STARK aggregation (`ix shard`, `ix prove`, `ix verify`) and optional CUDA acceleration. The default backend is IxVM-C, compiled from IxCK by IxCCAiur; the hand-written IxVM-A is selected with `--backend ixvm-a`. |
| **Post-Quantum CertiFRI STARKs** | `Ix/Cert/MultiStark/`, `crates/stark-key/`, `crates/stark-shrinker/` | The soundness theorems cover the Lean Protocol `v6` STARK verifier. Tests compare the Rust verifier with Lean. Both use [CertiFRI](https://github.com/argumentcomputer/CertiFRI) (`64a17ec8`). Supported compact output is the transparent Endpoint 1 STARK shrinker (`ix compress` with `--mode stark` / `--mode stark-zk`, `IXSTARK6` v3, zero trusted setup; one `compiled-trace-v1` hop by default, and a 4-hop `lean-tiling2-v1` ladder is also pinned), verified live in Lean by `OuterCompact.outerAcceptsStrict`. |
| **IxCC (Certified x86-64)** | `IxCC/`, [docs/ixcc-x86.md](docs/ixcc-x86.md), [IxCC/README.md](IxCC/README.md) | Certified Ixon-to-x86-64 native compiler with `0` native externs (`ixcc compile`, `ixcc verify-exe`, `ixcc check-cert`) targeting `x86_64-base`, `x86_64-modern`, and `x86_64-avx512`, with grounded plain-RC, `--opt`, `--stdin`, and Mode `0x03` counted-cells (`--nat-cells`) routes plus certified pure-Lean `IxMP` arithmetic, eight pinned Mode `0x03` key-pinning and claim-binding EP1 verifier ELFs ([Scripts/VerifyEp1Elf.lean](Scripts/VerifyEp1Elf.lean)), and a `RootUse` instantiation of every root of the compiled-IxVM closure manifest (466 at this commit), including a [Route D checker](IxCC/docs/ep1-bridge.md) for grounded standard-input binaries. Zero-RC and plain-RC routes carry covered provenance (`provenanceCovered = true`). |
| **IxCCAiur & Certified Frontend** | `IxCCAiur/`, [IxCCAiur/README.md](IxCCAiur/README.md) | Certified Lean-to-Formal-Aiur circuit compiler (`open scoped Ix.Circuit`) targeting Goldilocks, BN254 `Fr`, and BLS12-381 `Fr`, with a 466-root `CompiledIxVMClosureManifest` (61,429 constants, standard Lean axioms only; see [closure manifests](docs/claims.md#closure-manifests)) and theorems for four `IxCCAiur.Frontend.*` circuits (`verifyParsePure`, `verifyElabPure`, `verifyElabStxPure`, `verifyElabIxonLitePure`). Those theorems take `CertifiedFrontendLinked` as a hypothesis, which nothing in the tree constructs, and no shipped verifier uses a frontend circuit. `ix elab --verify-claim` replays native elaboration and gives no typing judgment. |
| **P2P Artifact Sharing** | `Ix/Cli/NetCmd.lean`, `Ix/Cli/ServeCmd.lean`, `Ix/Cli/ConnectCmd.lean` | Content-addressed Ixon exchange over [iroh](https://www.iroh.computer/) (`ix dev net serve|put|get`). A demonstration: the server has no per-peer quota and no tests. |

**Documentation guides:** [docs/README.md](docs/README.md) (index),
[AGENTS.md](AGENTS.md) (repo & contributor map),
[docs/install.md](docs/install.md), [docs/quickstart.md](docs/quickstart.md),
[docs/claims.md](docs/claims.md), [docs/security.md](docs/security.md),
[docs/stark-parameters.md](docs/stark-parameters.md),
[docs/roadmap-0.5-to-1.0.md](docs/roadmap-0.5-to-1.0.md),
[docs/hardware.md](docs/hardware.md), [docs/cli.md](docs/cli.md),
[Aiur/Aiur/Modules.lean](Aiur/Aiur/Modules.lean),
[crates/aggregate-controller/src/lib.rs](crates/aggregate-controller/src/lib.rs),
[IxCC/README.md](IxCC/README.md), and
[IxCCAiur/IxCCAiur.lean](IxCCAiur/IxCCAiur.lean).

## Cryptographic Endpoints & Security Claims

The following are verifier bounds. On the default compiled `IxVM-C` path, all 31
hand-bound chips are covered by the executable linked-program check
`StreamBindings.checkLinked` (`Refine.EndToEnd.StreamDriverFixedE2E`, zero open
`hBound` / `CertifiedBindings23Cert` premises) and evaluated in CI via
`CheckIxvmFirDriver.lean` alongside `VerifyIxvmTranslateClosure.sh` and `verify-ixvm-pin`.
Standalone `ix verify` checks the pinned verifying key and relies on those CI pin
checks rather than re-running compilation and translation at verify time, so a
successful `ix verify` alone does not itself replay the end-to-end typing theorem.
See [claims and assumptions](docs/claims.md).

- **Inner batch proofs** use Protocol `v6`, Goldilocks cubic extension arithmetic,
  BLAKE3-256 and mandatory Stage-1 pinning. The byte-ROM results give 124 bits
  for one proof and 123 bits for two runs with the required binding evidence.
  Pass `--ixvm-vk` or `--aggr-vk` for pure Lean batch verification.
- **Fixed-key aggregation (`--aggr-mode fixed`)** is covered across all 19 shapes
  by `Refine.Aggr.FixedTraversal` (`CompiledIxVMFixedAggrE2E` /
  `StreamDriverFixedE2E`), with its executable `StaticPolicy` predicate
  live-verified on the shipped `ixvm-c` and `aggregation-c` keys; deriving the
  root claim still requires an observed `TreeClosed` witness tree and the
  recursive-composition hypotheses (`ChildKnowledgeAfter`, `WellFounded Dep`).
  `ChildKnowledgeAfter` is an assumption: no theorem proves it for the shipped
  aggregation verifier.
- **Endpoint 1** uses the strict Lean verifier `OuterCompact.outerAcceptsStrict`.
  The outer byte-ROM levels are 124 bits for `--mode stark` and 123.7 bits for
  `--mode stark-zk`. These bound the one outer verifier: an accepted compact proof
  implies the statement of its outer circuit. The 123-bit composition results
  that continue to the aggregated claim assume `ChildKnowledgeAfter`, matching
  keys and a chain of linked hops, and none of them has an instance at the
  pinned keys ([security.md](docs/security.md), section 3). `ix compress` and
  `ix prove env --compress` default to a single compiled-trace hop
  (`compiled-trace-v1`, about 5 MiB), whose outer key check runs at verify time.
  `tools/ep1-tiling2/` and `tools/formal-aiur.keys` also pin a 4-hop
  `lean-tiling2-v1` ladder (`tools/ep1-tiling2/manifest.json`, `"hops": 4`) for
  `--hops 4` / `--tiling2-bundle <DIR>` (or `IX_TILING2_BUNDLE_DIR`), verified
  by zero-flag `ix verify --aggregate`. Its per-hop sizing caps are committed
  in `tools/ep1-tiling2-caps/` (allowing offline key re-derivation via
  `Scripts/KeyDiffTiling2.lean caps` and hop-4 fixed-root verification via
  `tiling2-fixed-root-check` for transparent `compact-lb5`/`balanced-lb5`),
  while the prover bundle itself is not shipped
  (`Scripts/BuildEp1Tiling2Bundle.sh` builds one), and runtime verification
  checks pinned key digests only.

Classical byte-ROM levels count bits of hashing work, including transcript payload words.
Counting oracle queries instead gives about 111.5 bits for one inner proof at
2^16 shards and 122.4–123.8 bits for Endpoint 1, depending on the preset.
Post-quantum levels count quantum queries to the typed ideal sponge.
A single verifier call for an aggregate or compact proof covers its circuit
statement. Deriving the root claim requires separate recursion hypotheses.
The explicit-chain bounds (about 60.0 bits at the full cap and 62.5 bits
under the tighter caps, for a model chain of eight hops) require every hop's
proof to be output and checked. A compact proof contains only the last one,
and the shipped ladders have one and four hops, so these figures describe no
shipped proof. Extraction from a single narrow outer proof assumes local
`ChildKnowledge` and incurs the additional extractor error.

The default full-cap bound is 61.5 bits per verifier call
(`innerV6_keyOk_stdQro61_5`; the 61.7 sometimes quoted is the leading term
alone).
`ix verify --qrom64` accepts only direct, nonrecursive batches meeting the
key shape, 4,096-shard limit, weighted row budget and 2^23 active and
preprocessed height caps. The pinned compiled key has 315 circuits, under the
910-circuit cap of that shape. The tighter theorem still requires the other
checks on each proof. The flag refuses aggregate and compact proofs.

The honest-verifier zero-knowledge result uses fixed challenges and the
Lean-model prover. The Rust prover derives salts with keyed BLAKE3 from
a 32-byte seed and has no proved hiding guarantee.

- **Legacy pairing demonstrations (not supported in production):** BN254
  (~100b classical exTNFS, 0b PQ) and BLS12-381 (~113.4b classical Cheon on
  Filecoin `challenge_19`, 0b PQ) KZG/PLONK compression (`ix legacy`,
  `--aiur-stages`, `--aiur-gl`, `--aiur-chain`) and Solidity verifiers
  (`contracts/`) are retained as legacy demonstrations only, confined strictly
  to `ix legacy`, and refused by production `ix verify`. No release verifying
  key or stage manifest is bundled for them.

## Performance

[Benchmark records](Benchmarks/v05_manifest.json) distinguish historical
handwritten-circuit runs from compiled IxVM-C. The [Init + Std reference
artifact](Tests/Fixtures/initstd-reference.txt) contains 100,402 Ixon records,
of which 99,465 are [claimable](IxCK/Kernel.lean). The builder
excludes 931 outside Lean's logic, 4 inert roots and 2 records that depend
on those roots.

## Certified Ixon Kernel (`IxCK`)

`IxCK/Kernel` checks Ixon bytes. The `ixck` host uses the artifact prelude
after checking its addresses and records against the committed prelude.
`Ix.HostAdmission.Checked.no_empty_type` gives a model in which each logical
constant's stored type has nonempty denotation whenever it denotes.
Typing-tier declarations lie outside that model. The standalone API
`Ix.Kernel.Admission.checkBytes` is proved sound by
`Ix.Kernel.Admission.checkBytes_has_model` (any accepted environment has a model
in every set theory with an $\omega$-chain of Grothendieck universes,
`Ix.Kernel.SetTheory`), yielding `checkBytes_no_proof_of_False`. The proofs use
only Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`);
`Models/SetTheory` constructs a set theory from $\omega$ inaccessible cardinals.
An IxCK accept is a statement about these rules. Their conversion differs from
that of Lean's kernel, and no theorem relates the two verdicts
([scope limits](docs/claims.md#scope-limits)).
See [IxCK/Kernel.lean](IxCK/Kernel.lean) for what is proved, what is trusted, and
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
checkout via `IX_ROOT`, or accepts prebuilt artifacts via explicit CLI flags
`--ixvm-compiled`, `--aiur-artifact`, `--aggr-artifact`, and
`--verifier-artifact`). On release `ix verify`, pass explicit CLI flags
(`--ixvm-compiled`, `--ixvm-vk`, `--aggr-vk`) because `IX_*_ARTIFACT` and other
trust-altering environment variables fail closed with exit `2` (see
[docs/cli.md](docs/cli.md), section 4).

### Common Commands

```sh
# Compile a Lean file to a content-addressed Ixon environment (.ixe).
# The argument is a path to a .lean file inside a Lake project, not a module name.
# --local selects the file's own declarations and their dependencies and also
# writes <file>.ixe.equations.json, which ixcc reads.
lake exe ix compile <file>.lean --out <file>.ixe
lake exe ix compile --local <file>.lean --out <file>.ixe

# Parse and elaborate .ix source and emit a native replay commitment. `ixck check` does not
# accept an .ixe that `ix elab` wrote over its default prelude (docs/quickstart.md, section 1).
lake exe ix elab <source>.ix --out <file>.ixe --claim-out <file>.claim

# Check an .ixe from `ix compile` with the standalone certified IxCK kernel (`ixck`)
lake exe ixck check <file>.ixe

# Compute the content address of a constant
lake exe ix env addr --ixe <file>.ixe <Constant.Name>

# Shard an environment and generate an aggregated multi-STARK proof
lake exe ix shard split <file>.ixe --out <file>.ixes
lake exe ix prove env <file>.ixe --aggregate --ixes <file>.ixes

# Verify an aggregate proof anchored to your self-compiled environment and shard manifest
# (pass --root-only only when intentionally verifying a root hash without an --ixe environment)
lake exe ix verify --aggregate --ixe <file>.ixe --ixes <file>.ixes <proof-addr-or-file>

# Shrink an aggregate proof into a compact transparent Endpoint 1 STARK
lake exe ix compress <proof-addr-or-file>
lake exe ix verify --aggregate --ixe <file>.ixe --ixes <file>.ixes <shrunk-proof-addr-or-file>

# Compile an Ixon closure to a certified native x86-64 ELF executable (IxCC).
# The default certification level is grounded; it refuses --opt on plain
# executables (add --shape-only to use --opt at the weaker level).
lake -d IxCC exe ixcc compile <file>.ixe --equations <file>.ixe.equations.json \
  --root <Constant.Name> --rc on --exe <out-bin> --embed-cert
# Emit a certificate with an object file, then recheck it (replay diagnostic)
lake -d IxCC exe ixcc compile <file>.ixe --equations <file>.ixe.equations.json \
  --root <Constant.Name> --emit-cert <out>.cert -o <out>.o
lake -d IxCC exe ixcc check-cert <file>.ixe --equations <file>.ixe.equations.json \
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
lake exe ix prove claim --gpu-device 0 --ixe InitStd.ixe Vector.extract_append
```

GPU proofs use the same Goldilocks/BLAKE3 protocol and wire format as CPU proofs
and remain verifiable on CPU. Multi-GPU sharded aggregation
(`ix prove env E --aggregate --lanes N --gpu-device 0 --ixes M`) is documented
in [crates/ix-prover/src/lib.rs](crates/ix-prover/src/lib.rs).
Benchmarks are tracked at https://bencher.dev/console/projects/ix/plots
(`ix dev bench`, [docs/benchmarking.md](docs/benchmarking.md)).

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
`x86-64-v3` codegen on x86-64 for cacheability. Cargo and Lake builds, inside
or outside `nix develop`, use the Rust target baseline: `.cargo/config.toml`
sets no `target-cpu`. For a local benchmark build, set
`RUSTFLAGS="-Ctarget-cpu=native"` yourself, as the benchmark jobs do.
