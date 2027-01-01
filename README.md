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
    <a href="docs/0.6-release-notes.md">0.6.0 Notes</a> &middot;
    <a href="docs/0.6-perf-report.md">Benchmarks</a> &middot;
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
      <sub><strong>Content-Addressed</strong><br/>64 B B2M16 Merkle DAG</sub>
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
      <sub><strong>Post-Quantum zkVM</strong><br/>Pure v7 &amp; CertiWHIR ZK</sub>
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

Lean declarations lower into **IxON v6** (`IxVersion = [0x00, 0x06]`), an
$\alpha$-invariant, **64-byte `BLAKE2b-512` (`B2M16`)** content-addressed IR
whose isolated per-declaration reference tables and certified `dagShareRoots`
subterm sharing collapse $\alpha$-equivalent duplicates and keep display names
and layout hints outside hashed records. **IxCK** — a circuit-friendly Lean
kernel proved consistent in $\mathsf{ZFC}$ with $\omega$ inaccessible cardinals,
checking `100%` of `safe` declarations alongside fenced `partial`/`unsafe`
typing tiers with uniform in-kernel checked inductives — compiles through
**IxCC** into both standalone zero-C static x86-64 binaries (`con-ix`,
`ixck-native`) and our default **IxVM-C** circuit prover (paired with
compiler-disjoint **IxVM-A** over **Pure Protocol `v7`** STARKs
and bound Option D2 **`CertiWHIR`** `F9 04` `< 512,000 B` Transparent / `F9 05`
`< 560,000 B` ZK). On its native path, **IxCC**'s
produce-and-recheck pipeline emits zero-`libc`, zero-`libgmp` Linux x86-64
executables carrying Mode `0x03`/`0x04` `.ix.cert` and `E9 09` proof trailers —
including certified `IxMP` ADX/AVX-512 bignums, deterministic IEEE-754 `IxFP` /
batch-invariant `IxNN` neural networks, `IxCCAiurNative` trace/execution ELFs,
and the pure-kernel `Eq.refl` (`∅` axioms) Bootstrap Ladder 3 `a1.elf`.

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

- **Whole-library 128-bit PQ proving (Pure Protocol `v7` + bound Option D2 `CertiWHIR` `F9 04` `< 512,000 B` Trans / `F9 05` `< 560,000 B` ZK):** On Lean `v4.37.1`, one `96 GiB` Blackwell GPU proves **all `726,045` safe constants (`832,788` named / `731,840` unique) of full `Mathlib.ixe`** end-to-end in a single uninterrupted cold Pure-`v7` run (Wave-2 baseline `4h 54m 23s` prove / `4h 55m 18s` wall on `IxVM-A`, `30.59 MiB` root verified zero-FFI in pure Lean in `4.96 s` with `4/4` tamper reject; cold 1-shot post-turbo `ixvm-a` / `vec_r6` `ixvm-c` Blackwell runs completing for RC1), and compresses the Full-`Mathlib` root end-to-end through `Hop 2.5 → Hop 3 → Hop 4` (`WhirEnvelopeHeaderV2`) into a **cryptographically bound `509,925 B` (`497.97 KiB` < `512,000 B`) Transparent `F9 04` proof** and **`538,845 B` (`526.22 KiB` < `560,000 B`, Option D2 `m=23`) ZOOK MSB ZK `F9 05` proof** (`4.06–4.37 ms` Rust verify, **`ACCEPT` + `5/5` tamper REJECT** zero-FFI in unmodified Pure-Lean `Ix.Cli.WhirD2`; standalone `m=20` PCS benchmarks are `482.27–493.09 KiB`). Canonical pinned `Init` (`58,998` safe) produces **`509,221 B` (`497.29 KiB`) `F9 04`** and **`542,365 B` (`529.65 KiB`) `F9 05`** bound proofs (`ACCEPT` + `5/5` tamper REJECT under `requirePinnedVk = true`), with bit-exact dual-TCB `IxVM-A` == `IxVM-C` `root_claim_b2m16` parity. Per-theorem `Ix.Margin` `B2M16` Merkle inclusion proofs are **`513 B`** (`≤ 524 B` wire budget, depth `8` for `≤ 256` constants) verified in microseconds.
- **Certified native x86-64 compilation (`IxCC`), `IxMP`, `IxFP`/`IxNN`, & `IxCCAiurZkml`:** Across clean-room K1–K4 (`12/12` grounded Mode `0x03`, incl. `nsieve` & `fannkuch`), zero-`libc` `IxCC` beats Lean `v4.37.1` by **`1.76×`** (ex-`sum-loop` `11/11` overlap beats Rust `1.09×`; K2 beats Lean `1.75×`, Rust `1.49×`, GCC `1.17×`, and Clang `1.16×`), `DR3 StreamShell` `B2M16` streams at **`88.4–91.6 MiB/s`** (`12.93×` faster & `16.6×` less RSS), `ThreadShell` scales **`31.94×` @ `32T`** (`99.8%` eff.), and 32-stage self-hosted `IxCC` reaches an exact bit-for-bit zero-libc fixpoint (**`ixcc-gen2 == ixcc-gen3`**, `104,427,808 B`). Wired Stage-2 K5 `IxMP` Mode `0x04` (`--isa avx512`, 16 `@[extern_certified]` ADX/AVX-512 blobs, zero C, zero `libgmp`) accelerates K5 **`5.04×`** over `0.5.0` (`1.48×` Lean, `2.01×` Rust+Nix GMP), while standalone `.o` kernels **beat both Nix & Fat `libgmp 6.3.0`** (`1.29–1.66×` on `addmul_1`/`addmul_2`, `1.02–1.28×` on 3-prime NTT `big-mul`). Certified AVX-512 `f32_fma_tree16_zmm` hits **`80.93 GFLOP/s`** (`97.6%` GCC 15.2 AVX-512, latency **`101.9%`**), `IxNN` ships a `41,432 B` batch-invariant static ELF64 Mini-Transformer (`0` bit diffs across `108` configs), and `IxCCAiurZkml` sustains **`64.5M` INT8 MACs/s** (`38.3M` FP8 LUT MACs/s, `411k` FP32 FMAs/s, up to `693 M cells/s`, `26–40×` vs 32T CPU) on Blackwell with standalone `m=20` `< 512,000 B` `CertiWHIR` ZK proofs.
- **Out-of-circuit kernel checking (`ixck` / `con-ix`) & `IxON v6`:** Outside the zkVM, clean-room `ixck check` verifies `Init+Std` (`v4.37.1`) in **`13.27 s`** (`32T`) / **`20.55 s`** (`8T`, **`9.56×`** faster than `0.5.0`), certified AVX-512 8-way `b2m16_leaf.o` hashes at **`82.5 GiB/s`** (`32T`), and zero-C static `con-ix` (`10.31 MiB` ELF64, full `Lir.Opt`) verifies `oflist_lits.ndjson` in **`6.49 G` inst / `1.08 s` Arena vCPU** (`4.31×` fewer inst), `Init.cfka` in **`440.02 G` / `7.01 s`** (`32T` idle Xeon, beating `ixck`), `InitStd.cfka` in **`860.25 G` / `12.65 s`** (`32T`, beating `ixck`), and all **`705,621/705,621`** `Mathlib.cfka` tasks (`RC=0`) in **`75.50 T` / `21.42 min`** (`32T` idle Xeon; `17.25 min` `8T` Zen 5, `20.93 GiB` RSS). *(Benchmark container disclosure: `con-ix`'s `Init`/`InitStd`/`Mathlib` figures run on pre-encoded authenticated `CFKA` `B2M16` containers rather than raw `.olean`/`lean4export` NDJSON inputs used by `con-ron`/`con-leche`/Lean Kernel Arena; `oflist_lits.ndjson` and the Arena compliance suites run directly on `.ndjson`/`.olean`.)* `.ixe` v6 `soa_radix` writes at **`3.10 GB/s`** (`15.8 ms` for `500k`), verifies in **`3.77 ms`** (`64T`), and cuts `SEC_NAMES` by **`−89.3%`**.

For full `0.6.0` ("Bourbaki") benchmark tables, methodology, and release details,
see **[docs/0.6-perf-report.md](docs/0.6-perf-report.md)**,
**[docs/0.6-release-notes.md](docs/0.6-release-notes.md)**,
**[docs/ixcc-bench-results.md](docs/ixcc-bench-results.md)** (0.5.0 34-fixture baseline),
and the **[Ix system paper](https://github.com/argumentcomputer/ix-paper/blob/main/ix_paper.pdf)** ([repository](https://github.com/argumentcomputer/ix-paper)).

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

# 4. Compress & verify bound Option D2 CertiWHIR v2 envelopes (F9 04 < 512,000 B Trans / F9 05 < 560,000 B ZK)
SHRUNK=$(ix compress --mode stark-zk "$ROOT_PROOF")
ix verify --aggregate --ixe local.ixe --ixes local-proven.ixes "$SHRUNK"

# The GPU example requires a one-shard root and a matching Hop 2.5 bundle.
ix-prover e2e-prove --ixe local.ixe --ixes local.ixes --ixvm ixvm-c.ixa --aggr aggr-v7-c.ixa \
  --out-dir ./out --protocol v7 --v7-arity 16 --device 0 --hop25-dir "$HOP25_DIR" --whir-terminal zk --whir-preset cdhz25
ix-prover whir-check cdhz25 zk ./out/terminal_whir_cdhz25_zk.bin
lake build multiStark/stark-export
MultiStark/.lake/build/bin/stark-export verify-v7 --tamper-test ./out/aggr.vk.bin ./out/root_claims.bin ./out/root_v7_envelope.bin

# 5. Export and verify a 513-byte B2M16 Merkle margin proof (<= 256 claimable constants, <= 524 B budget)
ix margin export --ixe local.ixe --proof "$ROOT_PROOF" --out margin256.json
ix margin prove --table margin256.json MyModule.myTheorem --out theorem.ixmp
ix margin verify --proof "$ROOT_PROOF" --table margin256.json \
  --const MyModule.myTheorem theorem.ixmp
```

## Repository Map & TCB Boundary

| Directory | Contents | In Soundness TCB? |
| --- | --- | --- |
| `Ix/` | `IxON v6` (`64 B` `B2M16`) codec, certified `dagShareRoots` sharing, `ix elab` `.ix` frontend, Pure `v7` / `CertiFRI` verifier bridges, `Ix.Margin` (`513 B`), and `ix` CLI (`Ix/Ledger/AcceptPaths.lean` 84-route ledger) | **Yes** (verifiers & specs) |
| `IxCK/` & `Models/` | Standalone Mathlib-free certified Lean kernel (`IxCK`), zero-C `con-ix` static ELF64 kernel, substructural mode checker, uniform checked inductives, and $\mathsf{ZFC} + \omega$ set-theoretic model proofs | **Yes** |
| `IxCC/` | Certified produce-and-recheck compiler to zero-`libc` x86-64 ELF64 (Mode `0x03`/`0x04` & `E9 09`), Perceus RC, `ThreadShell`/`StreamShell`, pure-Lean `IxMP` (ADX/AVX-512), `IxFP`/`IxNN`, `IxCC.Bootstrap` Ladder 3, and `IxCC.X86.Proof` | **Yes** |
| `Aiur/`, `IxCCAiur/`, `IxCCAiurNative/` & `IxCCAiurZkml/` | Multi-field verified functional circuit DSL (`Aiur`), `Fir`-to-`Aiur` circuit backend (`IxCCAiur`), compiled **IxVM-C** refinement proofs, zero-Rust native executor/Stage-1 trace populator (`IxCCAiurNative`), and ZKML circuits (`IxCCAiurZkml`) | **Yes** |
| `IxVM_A/`, `IxVM_A_Refinement/` & `MultiStark/` | Compiler-disjoint circuit twin (**IxVM-A**, `--backend ixvm-a`) and **21-shape (`0..20`, incl. `k=4` QuadJoin Shapes 19–20)** Pure Protocol `v7` recursive aggregator | **Yes** (independent backstop) |
| `crates/` | High-throughput Rust & CUDA witness generators, Plonky3/`multi-stark` `v7` & `CertiWHIR` provers, native fast-path verifier, `ixon` (`soa_radix` v6) & `olean-reader` crates, and `iroh` P2P transport | **Provers: No** (completeness only) |
| `Tests/`, `Scripts/` & `tools/` | Definitional closure manifests, independent `leanchecker` replay, static TCB/import-disjointness gates, and quarantined off-TCB Intel SDM XML (`tools/ixcc-sdm/`) & silicon differential oracles | CI audit gates (off-TCB) |

Soundness in Ix is strictly a property of the verifiers: all Rust and CUDA provers sit
outside the soundness TCB, so a prover bug can fail a run, never forge an accepted
certificate. Every mechanized theorem across `IxCK`, `IxCC`, `Aiur`, `IxVM-C`, `IxVM-A`,
and `Cryptix` (`CertiFRI` / `CertiWHIR`) replays under `leanchecker` using **only** Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — enforced in CI with
zero `sorry` and zero `native_decide`/`bv_decide`. **Ix 0.6.0 ("Bourbaki")** runs on
**Pure Protocol `v7`** ($\mathbb{F}_{p^5}$ + `BLAKE2b-512`, targeting 128-bit PQ QROM security under `CDHZ25`,
`lb=3, mla=4, lfp=8, q=187, qpow=28`) + bound Option D2 `CertiWHIR` (`F9 04`
`< 512,000 B` / `< 500 KiB` Transparent & `F9 05` `< 560,000 B` / `< 550 KiB`
`m=23` ZK, verified purely in Lean by `ix verify`) and `64 B`
`B2M16` content addressing, retiring legacy Protocol `v6` (`Fp^3` + BLAKE3),
unbound `v1` WHIR stubs, and BN254 (`EP3`)
fail-closed (keeping BLS12-381 `EP2` quarantined strictly under `ix legacy`).
The [end-to-end bound for the shipped routes](docs/claims.md#what-the-single-digest-result-establishes) remains open. Ix is
currently in alpha; remaining 1.0 items (certified `v7-zk` / `CertiWHIR` prover
hiding & full Rust prover retirement, in-verifier closure/link discharges,
release linking for `ix elab` statement proofs,
verified zero-`libc` multi-threading TSO/`clone` proofs, AArch64, and an external
cryptographic audit) are tracked in [docs/claims.md](docs/claims.md),
[docs/security.md](docs/security.md), [docs/0.6-release-notes.md](docs/0.6-release-notes.md),
and [docs/roadmap-0.5-to-1.0.md](docs/roadmap-0.5-to-1.0.md).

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
