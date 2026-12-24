<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/ix-logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/ix-logo-light.svg">
    <img src="docs/assets/ix-logo-light.svg" alt="Ix" width="168">
  </picture>

  <h1>Ix</h1>
  <p><strong>Argument-carrying code for Lean 4: A certified compiler, kernel and zkSTARK VM</strong></p>

  <p>
    <a href="https://github.com/argumentcomputer/ix-paper/blob/main/ix_paper.pdf">Paper</a> &middot;
    <a href="https://argument.xyz/blog/ix-0-5/">Blog</a> &middot;
    <a href="docs/README.md">Docs</a> &middot;
    <a href="docs/quickstart.md">Quickstart</a> &middot;
    <a href="docs/security.md">Security</a> &middot;
    <a href="docs/cli.md">CLI</a> &middot;
    <a href="https://zulip.argument.xyz">Zulip</a>
  </p>
</div>

> *We have just folded space from Ix. Many machines on Ix. New machines.*

<table>
  <tr valign="top">
    <td align="center" valign="top" width="25%">
      <a href="crates/ixon/src/lib.rs">
        <picture>
          <source media="(prefers-color-scheme: dark)" srcset="docs/assets/ixon-dark.svg">
          <source media="(prefers-color-scheme: light)" srcset="docs/assets/ixon-light.svg">
          <img src="docs/assets/ixon-light.svg" alt="IXON" width="124">
        </picture>
      </a><br/>
      <sub><strong>Content-Addressed</strong><br/>BLAKE3 Merkle DAG</sub>
    </td>
    <td align="center" valign="top" width="25%">
      <a href="IxCK/Kernel.lean">
        <picture>
          <source media="(prefers-color-scheme: dark)" srcset="docs/assets/ixck-dark.svg">
          <source media="(prefers-color-scheme: light)" srcset="docs/assets/ixck-light.svg">
          <img src="docs/assets/ixck-light.svg" alt="IXCK" width="124">
        </picture>
      </a><br/>
      <sub><strong>Certified Kernel</strong><br/>ZFC + &omega; Soundness</sub>
    </td>
    <td align="center" valign="top" width="25%">
      <a href="Aiur/Aiur/Modules.lean">
        <picture>
          <source media="(prefers-color-scheme: dark)" srcset="docs/assets/ixvm-dark.svg">
          <source media="(prefers-color-scheme: light)" srcset="docs/assets/ixvm-light.svg">
          <img src="docs/assets/ixvm-light.svg" alt="IXVM" width="124">
        </picture>
      </a><br/>
      <sub><strong>Post-Quantum zkVM</strong><br/>CertiFRI zkSTARKs</sub>
    </td>
    <td align="center" valign="top" width="25%">
      <a href="IxCC/README.md">
        <picture>
          <source media="(prefers-color-scheme: dark)" srcset="docs/assets/ixcc-dark.svg">
          <source media="(prefers-color-scheme: light)" srcset="docs/assets/ixcc-light.svg">
          <img src="docs/assets/ixcc-light.svg" alt="IXCC" width="124">
        </picture>
      </a><br/>
      <sub><strong>Certified Compiler</strong><br/>Zero-libc &amp; Aiur</sub>
    </td>
  </tr>
</table>

> [!WARNING]
> Alpha-release: Maintained and Accepting [Contributions](CONTRIBUTING.md). Please expect breaking changes, formalization gaps, and imperfect documentation as we work towards an audited production-ready release.

## What Ix Is

**Ix** implements *argument-carrying code* for [Lean 4](https://github.com/leanprover/lean4).
Instead of forcing every downstream verifier to download and replay multi-million-line
formal proof trees in the clear, Ix pairs mathematical claims and compiled binaries
with constant-size, post-quantum cryptographic arguments (`zkSTARK`s) — keeping
verification $O(1)$ regardless of proof size and optionally zero-knowledge.

Lean declarations lower into **IxON**, an $\alpha$-invariant, BLAKE3 content-addressed IR
whose isolated per-declaration reference tables and certified three-phase subterm sharing
collapse $\alpha$-equivalent duplicates and keep `.ixe` archives smaller than `.olean`
files both raw and `zstd`-compressed, while storing display names and layout hints outside
hashed records. **IxCK** — a circuit-friendly Lean kernel proved consistent in
$\mathsf{ZFC}$ with $\omega$ inaccessible cardinals, checking `100%` of `safe` declarations
alongside fenced `partial`/`unsafe` typing tiers with uniform in-kernel checked inductives —
compiles through **IxCC** into both native x86-64 (`ixck-native`) and our default
**IxVM-C** circuit prover (paired with compiler-disjoint **IxVM-A** over **CertiFRI**
STARKs). On its native path, **IxCC**'s produce-and-recheck pipeline emits zero-`libc`,
zero-`libgmp` Linux x86-64 executables carrying `.ix.cert` proof trailers — including
standalone zero-`libc` STARK verifier binaries (`OuterCompiled`).

## Performance at a Glance

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench-proving-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/bench-proving-light.svg">
    <img src="docs/assets/bench-proving-light.svg" alt="IxVM whole-library zkSTARK proving and verification benchmarks" width="100%">
  </picture>
</p>

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/bench-ixcc-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/bench-ixcc-light.svg">
    <img src="docs/assets/bench-ixcc-light.svg" alt="IxCC certified native x86-64 execution speed vs. optimizing compilers" width="100%">
  </picture>
</p>

- **Whole-library & multi-toolchain proving:** One 96 GiB workstation GPU proves and compresses all `684,691` safe Mathlib constants into a `~402–465 KiB` post-quantum STARK in `60m 15s` on default `IxVM-C` (`45m 46s` on `IxVM-A`, `~31m` wall / `21m 34s` lanes across 4 GPUs, `+~4%` on Mathlib for zero-knowledge), verifiable in `~3.0 ms` in Rust or **`40–50 ms`** in a standalone zero-`libc` `IxCC`-compiled x86-64 binary. Across 5 Lean toolchains, Ix proves 12 complete libraries (`8.65M` constants — including Anthropic's `1.32M`-constant Fermat's Last Theorem) and folds them into a single `409 KiB` `TruthLib` catalog STARK, with per-theorem `Ix.Margin` BLAKE3 Merkle inclusion proofs of `257 B` (`≤ 256` theorems) or `< 2 KiB` (`2,032 B` catalog / `2,056 B` depth-64) verified in microseconds.
- **Certified native x86-64 compilation (`IxCC`):** Across 28 non-GMP reference-counted benchmarks (34 total including pure-Lean `NatLib` bignums), zero-`libc` `IxCC` executables outrun `Lean 4` (`1.51×`, tying `1.00×` across all 34 against `libgmp`), `OCaml` (`1.22×`), `OxCaml` (`1.05×`), and `CakeML` (`2.16×`, and `14.7×` on arbitrary-precision `Nat`), land within `~5%` of `CompCert` (`0.95×`), beat `Rust -O3` on symbolic tree rewriting (`1.19×`) and `Clang -O3` on scalars (`1.01×`), and scale `22.7–23.8×` across 24 cores on 5 of 6 parallel kernels.
- **Out-of-circuit kernel checking & compact `IxON` serialization:** Outside the zkVM, `ixck --anon` checks Mathlib directly from authenticated `2.24 GiB` `.ixe` bytes (`2.33×` smaller raw and `1.24×` smaller `zstd -19` than `.olean`; `3.15×` smaller `zstd -19` on the `1.26 GB` anonymous checking prefix) in `4m 40s` on 32 cores — or **`2m 55s`** (`20.0 GiB` RSS at 32 cores; `8m 01s` in `15.1 GiB` RSS at 4 cores) via `IxCC`-compiled `ixck-native`, expending less total CPU work than C++ `leanchecker` (`33.7m`) and `lean4lean` (`40.1m`).

For full benchmark tables, methodology, and interactive in-browser proof verification,
see the **[benchmark write-up](https://argument.xyz/blog/ix-0-5/)**,
**[docs/ixcc-bench-results.md](docs/ixcc-bench-results.md)**, and the
**[Ix system paper](https://github.com/argumentcomputer/ix-paper/blob/main/ix_paper.pdf)** ([repository](https://github.com/argumentcomputer/ix-paper)).

## Build & Install

Ix runs on Linux (`x86_64` and `aarch64`). Source builds peak near 56 GiB RAM;
verification needs 8–16 GiB — see [docs/install.md](docs/install.md) and
[docs/hardware.md](docs/hardware.md).

```sh
# Option A: Nix flakes (uses https://argumentcomputer.cachix.org)
nix build .#ix .#ixck .#ixcc-cli --accept-flake-config
nix develop

# Option B: Lake & Cargo from source (fetch prebuilt Mathlib oleans first)
lake exe cache get
lake build ixck ix
lake -d IxCC build ixcc
lake run install

# Optional: enable CUDA GPU proving (or IX_CUDA_TRACE_CODEGEN=1 for device trace codegen)
IX_CUDA=1 lake build ix && lake run install
```

## Using Ix (End-to-End Tour)

With `ix`, `ixck`, and `ixcc` on your `PATH` (or via `lake exe`; see [docs/quickstart.md](docs/quickstart.md) and [docs/cli.md](docs/cli.md)):

```sh
# 1. Lower a Lake module to a content-addressed IxON bundle (.ixe) and check on CPU
ix compile MyModule.lean --local --out local.ixe
ixck check local.ixe --anon

# 2. Compile and certify a standalone zero-libc x86-64 executable with IxCC
ixcc compile local.ixe --root MyModule.main --rc on --opt --exe ./mybin --embed-cert
ixcc verify-exe ./mybin

# 3. Shard, prove & aggregate on default IxVM-C, and verify the aggregate root
ix shard split local.ixe --out local.ixes
ix prove env local.ixe --ixes local.ixes --aggregate --out-ixes local-proven.ixes > prove.out
ROOT_PROOF=$(tail -n 1 prove.out)
ix verify --aggregate --ixe local.ixe --ixes local-proven.ixes "$ROOT_PROOF"

# 4. Compress to a standalone CertiFRI STARK (1-hop out of the box; --hops 4 with a local bundle)
SHRUNK=$(ix compress "$ROOT_PROOF")          # add --mode stark-zk for blinded outer STARK
ix verify "$SHRUNK"

# 5. Export and verify a 257-byte Merkle margin proof (<= 256 claimable constants)
ix margin export --ixe local.ixe --proof "$ROOT_PROOF" --out margin256.json
ix margin prove --table margin256.json MyModule.myTheorem --out theorem.ixmp
ix margin verify --proof "$ROOT_PROOF" --table margin256.json \
  --const MyModule.myTheorem theorem.ixmp
```

## Repository Map & TCB Boundary

| Directory | Contents | In Soundness TCB? |
| --- | --- | --- |
| `Ix/` & `IxSharingVerify/` | `IxON` codec, certified 3-phase subterm sharing, `ix elab` `.ix` frontend, `CertiFRI` verifier bridges, `Ix.Margin`, and `ix` CLI (`Ix/Ledger/AcceptPaths.lean` 84-route ledger) | **Yes** (verifiers & specs) |
| `IxCK/` & `Models/` | Standalone Mathlib-free certified Lean kernel, substructural mode checker, uniform checked inductives, and $\mathsf{ZFC} + \omega$ set-theoretic model proofs | **Yes** |
| `IxCC/` | Certified produce-and-recheck compiler to zero-`libc` x86-64 ELF64, Perceus RC, pure-Lean `NatLib`/`IxMP` bignums, `.ix.cert` verifiers, and `OuterCompiled` verifier ELFs | **Yes** |
| `Aiur/` & `IxCCAiur/` | Multi-field verified functional circuit DSL (`Aiur`), `Fir`-to-`Aiur` circuit backend (`IxCCAiur`), and default compiled **IxVM-C** refinement proofs | **Yes** |
| `IxVM_A/`, `IxVM_A_Refinement/` & `MultiStark/` | Compiler-disjoint circuit twin (**IxVM-A**, `--backend ixvm-a`), 19-shape recursive aggregator, and 4-hop outer shrinker circuits | **Yes** (independent backstop) |
| `crates/` | High-throughput Rust & CUDA witness generators, Plonky3/`multi-stark` provers, native fast-path STARK verifier, `ixon` Rust mirror, and `iroh` P2P transport | **Provers: No** (completeness only) |
| `Tests/` & `Scripts/` | Definitional closure manifests, independent `leanchecker` kernel replay, and static TCB/import-disjointness gates | CI audit gates |

Soundness in Ix is strictly a property of the verifiers: all Rust and CUDA provers sit
outside the soundness TCB, so a prover bug can fail a run, never forge an accepted
certificate. Every mechanized theorem across `IxCK`, `IxCC`, `Aiur`, `IxVM-C`, `IxVM-A`,
and `CertiFRI` replays under `leanchecker` using **only** Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) — enforced in CI with zero `sorry` and zero
`native_decide`/`bv_decide` — establishing `123–124`-bit classical byte-ROM and
`61.5–64.0`-bit post-quantum ideal-sponge QRO verifier bounds. Ix is currently in alpha;
remaining 1.0 items (in-verifier closure/link checks vs. CI-pinned keys, certified
`--mode stark-zk` prover hiding, release linking for `ix elab` statement proofs, verified
zero-`libc` multi-threading, `~128`-bit post-quantum Protocol `v7`, and an external
cryptographic audit) are tracked in [docs/claims.md](docs/claims.md),
[docs/security.md](docs/security.md), and
[docs/roadmap-0.5-to-1.0.md](docs/roadmap-0.5-to-1.0.md).

## Contributing & Community

Before opening a pull request, run the Lean, Rust, and kernel-audit test suites:

```sh
lake test
lake run check-modules
lake run check-kernel --with-model
cargo test --workspace
lake -d IxCC build
```

We build Ix in the open and welcome contributors across compilers, formal verification,
type theory, and post-quantum cryptography. Join us on **[Argument Zulip](https://zulip.argument.xyz)**
to ask questions, discuss open problems, and coordinate before tackling larger changes.

## License

Ix is dual-licensed under either of:

- **Apache License, Version 2.0** (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0)
- **MIT License** (`MIT`, https://opensource.org/license/mit)

at your option.
