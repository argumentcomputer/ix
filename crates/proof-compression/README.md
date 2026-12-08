# Ix proof compression

The pairing-based compression backends of the Lean-compiled Aiur compression
stages: BN254 and BLS12-381 KZG (`kzg`), the Aiur KZG, PLONK and Groth16 stage
backends and the L3 verifier (`aiur_backend`), and the 18-word statement of an
aggregate root (`statement`).

> **Legacy demonstration status (NOT supported in production):**
> All pairing-based endpoints are grouped under `ix legacy` and refused by
> `ix verify` unless `--allow-legacy` is explicitly passed
> ([docs/legacy-pairing.md](../../docs/legacy-pairing.md)).
> - **BN254:** **~100 bits classical** (limited by exTNFS target-group field
>   sieve; ~113.5 bits Cheon on Aztec Ignition), **0 bits post-quantum** (Shor).
> - **BLS12-381:** **~113.4 bits classical** (limited by Cheon's attack on the
>   published Filecoin `challenge_19` `2^28` powers-of-tau setup — **not**
>   126–128 bits), **0 bits post-quantum** (Shor).
>
> The supported production compressed output is the transparent, hash-based
> Endpoint 1 STARK (`ix compress --stark` / `--stark-zk`, `crates/stark-shrinker`).

The hand-written Rust compression pipeline that this crate used to hold (FRI →
KZG → recursive KZG with an optional final PLONK or Groth16 proof: `fri`,
`foreign`, `recursive`, `pipeline`, the bundled `verifying-keys/`, and the
`ix compress layout` / `normalize` subcommands) was removed in commit
`ab8827bcc0`. `ix verify` refuses its recursive KZG proofs (`IXCMP`, `IXBN`).

The release pins the L3 verifier binds (`statement::RELEASE_ROOT_VK_BLAKE3`,
`RELEASE_STATEMENT_PREFIX`) are derived at build time from
`tools/formal-aiur.keys` (`build.rs`).

BN254 is unconditional, including builds with `--no-default-features`.
The main Cargo features are `parallel`, `plonk`, `groth16`, and `cuda`.
Native BN254 and BLS12-381 arithmetic use arkworks and shared sppark/BLST
support, with no Go or CGo dependencies.

```sh
lake build ix
IX_CUDA=1 lake build ix
```

## Ignition setup

`ix legacy setup` (legacy alias `ix compress setup`) downloads the BN254
Ignition SRS file if it is missing and checks it against its pinned SHA-256.
The file is `bn254-ignition-main-197/srs.bin` under `IX_PARAMS_DIR` (default
`~/.ix/compression/params`). `IX_KZG_SRS` can select another local copy of the
same release SRS; it is not pin-checked. Provenance comes from release
preparation and distribution; these runtime checks do not replay the ceremony
or verify participant signatures. `--dev-kzg-srs` selects known-trapdoor
development parameters (not production-secure).

## Final PLONK (Aiur L3 native backend)

The legacy hand-written `ix compress --plonk` and `--groth16` paths (which
previously invoked Go/gnark) are retired and return an error. Final PLONK
proving and Solidity verifier export now run through the pure-Rust native
PLONK-SCS backend (`src/aiur_backend/plonk/native/`) on the Lean-compiled Aiur
L3 stages (`ix legacy compress --aiur-stages`), verified via
`ix verify --allow-legacy --l3-verifier <bundle> --l3-verifier-blake3 <pin>`
(or `ix legacy verify --allow-legacy ...`) or on-chain via
[`contracts/plonk`](../../contracts/plonk/README.md) (`IxL3PlonkVerifier.sol`).
See [docs/legacy-pairing.md](../../docs/legacy-pairing.md),
[docs/archive/aiur-compression-architecture.md](../../docs/archive/aiur-compression-architecture.md),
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

Focused CPU checks use the small BN254 fixtures:

```sh
cargo test --release --locked -p ix-proof-compression --test integration \
  -- kzg::
```

`Scripts/KzgBackendParity.lean` (`lake env lean --run Scripts/KzgBackendParity.lean`) compares independent CPU/CUDA builds on small
ordinary KZG proofs. Complete Init proofs, GPU tests, and sizing runs have
substantial resource costs and are run separately from the small checks.
The CLI tests (`lake test -- compression-cli`) cover setup selection, claim
type checks and the refusal of unsupported or retired proof versions.

Sizing and benchmark context is retained in the archived
[benchmark comparison](../../docs/archive/proof-benchmark-comparison.md) and
[stage construction notes](../../docs/archive/compression-stage-collapse.md).
