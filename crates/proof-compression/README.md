# Ix proof compression

The pipeline is Goldilocks/Blake3 FRI → BN254 or BLS12-381 KZG → recursive KZG,
with an optional final PLONK or Groth16 proof. FRI uses Goldilocks and its
cubic extension (`Fp^3 = Fp[X]/(X^3 - X - 1)`, Protocol `v6`) with domain-separated
Blake3 Merkle commitments and `FriBatching::Tensor`. Curve arithmetic starts
when the FRI verifier is translated into curve scalar-field constraints.

BN254 is unconditional, including builds with `--no-default-features`.
The main Cargo features are `parallel`, `plonk`, `groth16`, and `cuda`.
Final PLONK and Groth16 run natively in pure Rust (+ optional CUDA via sppark;
the legacy Go/gnark C archive and `tools/gnark` have been removed).

```sh
lake build ix
IX_CUDA=1 lake build ix
```

Lake's `IX_CUDA` switch enables CUDA for Aiur, FRI, KZG, and native PLONK/Groth16.
Native BN254 and BLS12-381 arithmetic use arkworks and shared sppark/BLST support
with zero Go or CGo dependencies.

KZG uses authenticated Ignition parameters or explicit known-trapdoor
development parameters. Default verification pins one version of the verifying keys,
[`0.6`](verifying-keys/0.6): recursive KZG verifying key and fixed root layout,
statement prefix and Ignition parameters they were derived for. They belong to
the formal IxVM and aggregation backends under the default STARK parameters
([STARK parameters](../../docs/stark-parameters.md)); see
[Deriving the verifying keys](#deriving-the-verifying-keys) for how they are
made. `ix verify` selects the key by the proof's tag and requires
the packet's key identifier to name it; there is no catalog of alternatives.
Bundled recursive KZG proofs verify under Ignition; the legacy hand-written
final PLONK and Groth16 (`pipeline::plonk`, `pipeline::groth16`) paths are
retired and fail closed (`ix verify` rejects them). The archived 0.5 Groth16
development key is `#[cfg(test)]`-only; no production Groth16 verifier exists.
For final PLONK proofs over the Lean-compiled Aiur L3 stages, use the pure-Rust
native PLONK backend (`aiur_backend/plonk/native/`, verified via
`ix verify --l3-verifier <bundle> --l3-verifier-blake3 <pin>` or
`IxL3PlonkVerifier.sol`).
The library's `verify_with_vk` can
verify recursive KZG proofs under an independently pinned key and statement.
Local development final keys use `verify_with_development_verifier`; the CLI
requires `--verifier-bundle`, its independent `--verifier-bundle-blake3` pin,
and `--dev-srs`.

BN254 supports radix-2 domains through `2^28`; traces and quotient domains
must both fit. Existing BN254 proof and verifier encodings are retained.

## Ignition setup

The released recursive KZG and PLONK verifying keys fix the approved Ignition
parameters. Verification needs no SRS file, source manifest or admission JSON.
Proving loads a prefix of the release's standard gnark `SRS.WriteRawTo` file:

```sh
ix compress setup
ix compress ROOT_PROOF_ADDRESS --out /path/to/new-run
```

`ix compress setup` downloads the file if it is missing and checks it against
its pinned SHA-256, then publishes every stage's fixed preprocessing to the
fixed cache; entries already present are only checked. The file is
`bn254-ignition-main-197/srs.bin` under `IX_PARAMS_DIR` (default
`~/.ix/compression/params`). `IX_KZG_SRS` can select another local copy of the
same release SRS; it is not pin-checked. Its G1/G2 anchors must match the
released key. Provenance comes from release preparation and distribution;
these runtime checks do not replay the ceremony or verify participant
signatures.

`--dev-kzg-srs` selects known-trapdoor inner parameters and bypasses Ignition
loading. Use `--dev-final-srs` as well for development final PLONK/Groth16 keys.
`verify_with_vk` verifies an independently pinned recursive key and expected
statement, requiring `allow_development` when its parameters differ from the
release. The default verifier accepts only the bundled keys.

### Parameter release provenance

The pinned Ignition SRS file (`bn254-ignition-main-197/srs.bin`) is the trust
root for BN254 recursive KZG proving: `ix compress setup` and
`pipeline::prepare::check_release_srs` verify its exact SHA-256 digest and its
G1/G2 anchors against the bundled recursive verifying key. The historical offline
Go transcript-conversion tool (`tools/gnark/cmd/ignition`) has been removed;
ceremony provenance rests on release review of the pinned `srs.bin` (MAIN
IGNITION positions 196–197). To reproduce and check release-key derivation from
a clean state, run `tools/rederive-release-keys.sh`.

## Proving and verification

`ix compress ROOT` and `ix prove ... --compress kzg|plonk|groth16` automatically
normalize the formal aggregate root (an `IXAGGR2` proof) using the versioned
[version 0.6 layout](verifying-keys/0.6/root-layout.ixl).
`--fixed-root` is an optional layout override from `ix compress layout`, and
`ix compress normalize` writes the root input directory without compressing. The
default layout covers `Nat.add_comm`, `Init+Std`, and full `Mathlib` 4.34.1
roots with one more doubling of every circuit (`--headroom 1`). Its root
verifier is the formal Protocol `v6` aggregation key pinned in
`tools/formal-aiur.keys` (`RELEASE_ROOT_VK_BLAKE3`, derived at build time in
`build.rs`).
The default rejects another backend key, and normalization rejects executions
that exceed the fixed bounds before allocating traces. A larger supported
layout is a new release; `ix compress layout` derives one when a release is
cut, and compression never resizes it per proof.

A layout file (`.ixl`, [`FixedRoot`](src/pipeline/root/fixed.rs)) is Ixon,
written with `aiur::ixon`'s primitives, and its BLAKE3 digest is its identity;
the release pins its own (`LAYOUT_BLAKE3`):

```text
layout = "IXROOTL\0" nat(1) list(nat(log_height))
         list(nat(memory_width) nat(circuit)) nat(claim_len)
```

`nat` is Ixon's TagN integer and a `list` is its length followed by its
items. Heights follow the aggregation key's circuit order; memory circuits are
listed by ascending width. Decoding refuses another magic or version,
out-of-range values and trailing bytes, so an accepted file re-encodes to
itself.

`ix compress` and `ix prove ... --compress` run every stage in the `ix`
process through `pipeline::compress(CompressInput, &CompressConfig)`: FRI
compression of the normalized root, first KZG, recursive KZG and, when
selected, the final proof. Real inputs require tens of millions of rows
and substantial RAM; use the measurements above when choosing a host and
place outputs and caches on fast local storage.

Stages are kept under the output directory, `~/.ix/compression/<root>` by
default or `--out`: `root/`, `fri/`, `first-kzg/`, `final-kzg/` (including
`vk.bin`), then `plonk/` or `groth16/`, and the returned `compressed.bin`.
Rerunning the same command resumes: a stage is reused when the proof in its
directory verifies for the expected statement and setup (and, for this
version's backend under Ignition, the bundled keys), the same check that
follows proving; the first stage that fails, and every later one, is proved
again. A non-empty directory whose `root/` does not match the proof, layout
and statement is refused unchanged. The first KZG stage's partition height is
fixed at 2^24, the height the bundled keys were derived for. Fixed-preprocessing and
development SRS caches are shared under `~/.ix/compression/cache`;
`IX_KZG_FIXED_CACHE` and `IX_KZG_SRS_CACHE` override them.

`ix verify` checks recursive KZG proofs under the bundled key. To verify
under an independently pinned key instead, `verify_with_vk` takes the independently reviewed BLAKE3
digest of `final-kzg/vk.bin`, the original claim and independently expected
root claims. It needs no proving SRS or cache, and checks the verifying key
digest, development opt-in, claim digest, all expected statement words, outer
KZG proof and deferred pairing; the verifier never obtains its trusted pin
from the proof.

### Validation and sizing entry points

`fri_sizing --statistics <outer-vk.bin>` exports key statistics through the
Rust decoder without building a circuit. Pipe its JSON to
`lake exe fri-security -` for parameter estimates (`docs/stark-parameters.md`).
`fri_sizing` also retains opt-in frontend sizing.

Focused entry points include the field primitives and complete verifier
witness, with additional curve, transcript, MSM and public-pairing modules:

```sh
cargo test -p ix-proof-compression --no-default-features --features parallel \
  --lib recursive::native_field::
cargo test -p ix-proof-compression --no-default-features --features parallel \
  --lib recursive::native_verifier::reuse_tests::recursive_witness_rejects_tampering_without_native_preverification -- --exact
```

## Deriving the verifying keys

A release follows from trusted inputs alone: the IxVM and aggregation keys,
the root layout and the Ignition SRS. No proof is read. Derive a new version
whenever one of them changes: an IxVM or aggregation circuit, the STARK
parameters, or the layout. Version 0.2 was derived this way on a 64-core,
495 GB host without a GPU, from the repository root in the dev shell (`ix` is
`.lake/build/bin/ix`):

```sh
# The formal artifacts and their keys.
lake build ix ixvm/ixvm multiStark/stark-export
cargo build --release --locked -p ixvm -p stark-verifier -p ix-prover \
  --features parallel --bin ixvm-proof --bin stark-verifier --bin ix-prover
lake env IxVM/.lake/build/bin/ixvm export-claim-trace ixvm.ixa
lake env MultiStark/.lake/build/bin/stark-export export-trace aggregate.ixa --aggregate
target/release/ixvm-proof key ixvm.ixa ixvm-key
target/release/stark-verifier key aggregate.ixa aggr-key
export IX_AIUR_ARTIFACT=$PWD/ixvm.ixa IX_AGGR_ARTIFACT=$PWD/aggregate.ixa

# Nat.add_comm's aggregate root in each root shape: a wrapped leaf, joins of
# wrapped leaves, structural joins, and joins of raw leaves. Each prints its
# root's address last.
printf 'theorem ixReleaseLayout : True := trivial\n' > env.lean
lake env .lake/build/bin/ix compile --no-build --consts Nat.add_comm env.lean --out nat.ixe
for n in 1 2 16; do ix shard nat.ixe --shards $n --out nat$n.ixes; done
ix prove --aggregate --ixe nat.ixe --ixes nat1.ixes
ix prove --aggregate --no-cache --ixe nat.ixe --ixes nat16.ixes
ix prove --aggregate --no-cache --structural-above 0 --ixe nat.ixe --ixes nat16.ixes
ix prove --aggregate --no-cache --direct-joins --ixe nat.ixe --ixes nat2.ixes

# One layout for the four roots, with one more doubling of every circuit.
ix compress layout --headroom 1 root-layout.ixl ROOT_ADDRESS...

# The Ignition SRS under IX_PARAMS_DIR, checked against its pin. For a backend
# the bundled keys do not cover yet, setup stops after this check.
ix compress setup

# The recursive key and the pins it fixes (no Go required). It publishes its
# caches where `ix compress` reads them and refuses a cache directory that
# already holds entries, as well as IX_KZG_SRS and IX_KZG_*_CACHE overrides.
# Run `tools/rederive-release-keys.sh` for a clean-state reproduction check.
cargo run --release --locked -p ix-proof-compression --example release_keys -- \
  ixvm-key aggr-key root-layout.ixl release ~/.ix/compression/cache
```

The four roots of version 0.2 need the same heights, so the root wrap's
execution depends on the aggregation program rather than on the root's shape;
the doubling is headroom. The recursive key took 1,256 s and 99 GB of peak
memory (re-deriving 0.5's at 16 threads peaked at 115.6 GB).
Compressing a root under the new keys then took 2,326 s and 389 GB.

`release` holds `root-layout.ixl` and `recursive-vk.bin`, and the tool prints
the pins for `src/pipeline/verifying_keys.rs`. (Legacy Go/gnark final
`plonk-verifying-key.bin` and `groth16-development-verifying-key.bin` derivation
is retired.) To publish them:

1. Copy `root-layout.ixl` and `recursive-vk.bin` to `verifying-keys/VERSION/`,
   and set `VERSION` and the printed pins in `src/pipeline/verifying_keys.rs`.
2. Compress the wrapped root (`ix compress ROOT_ADDRESS`), check the result
   with `ix verify`, and replace the proof `lake test -- compression-cli`
   verifies, `Tests/Fixtures/Compression/nat-add-comm.ixon-proof`, with it.

## Final PLONK (Aiur L3 native backend)

The legacy hand-written `ix compress --plonk` and `--groth16` paths (which
previously invoked Go/gnark) are retired and return an error. Final PLONK
proving and Solidity verifier export now run through the pure-Rust native
PLONK-SCS backend (`src/aiur_backend/plonk/native/`) on the Lean-compiled Aiur
L3 stages (`ix compress --aiur-stages`), verified via
`ix verify --l3-verifier <bundle> --l3-verifier-blake3 <pin>` or on-chain via
[`contracts/plonk`](../../contracts/plonk/README.md) (`IxL3PlonkVerifier.sol`).
See [docs/aiur-compression-architecture.md](../../docs/aiur-compression-architecture.md)
and [docs/ixcc-aiur-compiler.md](../../docs/ixcc-aiur-compiler.md).

## CUDA and profiling

### Backend configuration

The `cuda` feature compiles the KZG kernels with nvcc and runs
interpolation, commitments, coset evaluation, lookup and quotient
construction and opening divisions on NVIDIA GPUs. It needs the CUDA
toolkit at build time and a visible GPU at runtime; a CPU-only build
neither compiles sppark nor links CUDA.

```sh
IX_CUDA=1 MULTI_STARK_CUDA_ARCHS=120 lake build ix
cargo test --release -p ix-proof-compression --features cuda
```

`IX_CUDA=1` enables both multi-stark's Goldilocks backend for the Aiur
prover and the KZG backend here; there is no separate switch. The KZG and
PLONK kernels build into one `libix_bn254_cuda.so` (one sppark, a private C++
runtime, C exports only), which Lake copies into `.lake/build/lib` beside
multi-stark's `libmulti_stark_cuda.so`.

`IX_NO_PAR=1` builds without the `parallel` feature.

See [Formal Aiur in Ix](../../docs/formal-aiur-migration.md#cuda-and-native-builds)
for shared CUDA backend packaging and host-toolchain requirements. When deploying `ix`,
copy both libraries from `.lake/build/lib` into `../lib` relative to the
executable.

With the feature compiled, every proving operation above the size
thresholds in the prover runs on the devices and a rejected memory
admission is an error; tune the residency limit or chunk size below rather
than expecting a host fallback. A CUDA build keeps every committed column
in memory; a CPU build serves the fixed columns from their cache files and
produces identical proof bytes. `ix` reads these settings from the
environment and installs them once, before the first KZG stage:

| Variable | Values | Default |
| --- | --- | --- |
| `IX_KZG_CUDA_DEVICES` | CUDA ordinals, comma separated, in preference order | `0`; the library itself defaults to every supported device |
| `IX_KZG_MSM_CHUNK_POINTS` | `1..=2^28` | `2^24` |
| `IX_KZG_CUDA_RESIDENT_GIB` | device bytes kept for resident coefficients, in GiB | adaptive (`total / 3`, bounded by `total / 2` and free VRAM minus reserve) |
| `IX_KZG_CUDA_SRS_CACHE` | `0`, `1` | `1` |
| `IX_KZG_CUDA_PASSES` | `0`, `1`, `force` | `1`: constraint passes when the dense working set does not fit |
| `IX_KZG_CUDA_PROFILE` | set to record NVTX ranges and transfer timings | unset |

With several devices selected, each runs one native operation at a time
and the work spreads by job: partitions prove concurrently, FFT queues and
MSM chunks split across the devices, and resident coefficients are retained
on whichever device has the most room. A lookup, quotient or constraint
pass runs whole on one device that admits its working set, preferring the
device holding most of its resident columns and uploading the others from
the host; the first free admitted device is taken rather than waiting for
the preferred one. Devices never exchange data directly, so there is no
peer access to configure. The pipeline selects device `0` by default;
set `IX_KZG_CUDA_DEVICES` to use additional devices.

`IX_KZG_CUDA_ARCHS` selects the SM architectures at build time and falls
back to `MULTI_STARK_CUDA_ARCHS`, so one variable configures both CUDA
backends of a Lake build. Without either variable, the build detects the
installed GPUs; set explicit targets for headless CI or cross builds.
Device discovery admits only GPUs compatible with a compiled kernel image;
an architecture excluded by the toolkit or an explicit selection is rejected
before proving. The feature-compiled test suite
needs a GPU host; device unit tests are marked ignored and run with
`--ignored`. CPU/GPU proof-byte parity is checked by comparing the two builds' outputs.

### Profiling

The global `IX_TEXRAY=1` switch enables TeXRay for proving, aggregation,
compression, and the Typecheck benchmark. On `ix compress` it reports
coarse phase timings and RSS summaries on stderr, with one root per stage:
`compression/fri`, `compression/kzg`, `compression/wrap`, and
`compression/plonk` or `compression/groth16`. The tree covers circuit
construction, witness generation, lowering, setup, preprocessing caches,
commitments, proving, verification, and output. The inherited `stark/*`
lookup, quotient, and opening phases are included; `stark/fri_open` also
names KZG openings in the generic prover. Prefetched trace generation can
overlap commitment, so child durations should not be summed as wall time.

`IX_KZG_CUDA_PROFILE=1` independently enables fine-grained NVTX ranges and
per-device transfer/kernel timings. Use both switches to relate whole-stage
costs to CUDA execution; GPU operation detail stays out of the TeXRay tree.

## Library interfaces and tests

The library also exposes `pipeline::prepare_root` for aggregate roots with
multiple Aiur trace shards, `FixedRoot` for a bounded normalized root, and
`pipeline::setup` to construct a verifier from trusted parameters without a
proof witness. `Prepared::prove_fri`, `prepare_kzg`, `Prepared::prove_kzg` and
`prepare_recursive` compose the stages with caller-selected bounds and SRS.
These APIs return verifier-only metadata and keep the expected claim separate
from the proof; they do not change the bundled keys. The CLI uses
`pipeline::compress` and the bundled verifying keys described above.

`fri` constrains FRI verification, `foreign` translates Goldilocks arithmetic
into scalar-field constraints, `kzg` implements the commitment backend, and
`recursive` constrains KZG verification with public pairing operands.
`pipeline` runs the stages through the Plonkish API.

Focused CPU checks use the small BN254 fixtures:

```sh
cargo test --release --locked -p ix-proof-compression --test integration \
  -- kzg::
```

`Scripts/KzgBackendParity.lean` (`lake env lean --run Scripts/KzgBackendParity.lean`) compares independent CPU/CUDA builds on small
ordinary KZG proofs. Complete Init proofs, GPU tests, and sizing runs have
substantial resource costs and are run separately from the small checks.
The CLI tests (`lake test -- compression-cli`) cover setup selection, claim
type checks, unsupported proof versions, rejection of untrusted verifying
keys, and the release keys' acceptance of the formal backends: the release
layout and statement prefix for the formal aggregation key, and `ix verify` of
a compressed `Nat.add_comm` root.

Sizing and benchmark context is retained in the
[benchmark comparison](../../docs/proof-benchmark-comparison.md) and
[stage construction notes](../../docs/compression-stage-collapse.md).
