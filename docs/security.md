# Security Model, Concrete Bounds, and Trust Base (Ix 0.5)

This page states the concrete cryptographic parameters, machine-checked classical and post-quantum security levels, zero-knowledge boundaries, trusted computing base (TCB), and legacy pairing status for Ix 0.5.

## 1. Shipped Cryptographic Profile (Protocol `v6` + Stage-1 Pinning)

All supported production proofs in Ix 0.5 are transparent hash-based Multi-STARK proofs over Goldilocks:

- **Base field:** Goldilocks $F_p$, $p = 2^{64} - 2^{32} + 1$ (2-adicity 32).
- **Extension field:** Cubic extension $F_p^3 = F_p[X]/(X^3 - X - 1)$, $|F_p^3| \approx 2^{192.00}$.
- **Hash / Merkle / Transcript:** 32-byte `BLAKE3-256` with domain-separated `derive_key`.
- **FRI batching:** Multilinear tensor batching (`FriBatching::Tensor`).
- **Multi-shard LogUp:** Mandatory **Stage-1 pinning** (`stage_1_pinning = 1`), closing Johnson-regime multi-shard integer LogUp balance without $L^{\#\text{circuits}\cdot S}$ blowup.

| Layer | FRI parameters `(lb, q, cpow, qpow, mla, lfp, cap)` | Tightened CertiFRI RBR |
|---|---|---|
| **Inner layers** (IxVM, Recursion, Aggregation) | `(2, 128, 0, 20, 1, 0, 0)` | $\theta = 553/1024,\; L = 7,\; \varepsilon_{\text{rbr}} \le \tfrac{3}{4}\cdot 2^{-133}$ |
| **Endpoint 1 `--stark` (default `COMPACT_400KB_BALANCED`)** | `(4, 58, 0, 28, 3, 8, 0)` | $\theta = 289/1024,\; L = 13,\; \varepsilon_{\text{rbr}} \le \tfrac{3}{4}\cdot 2^{-133}$ |
| **Endpoint 1 `--stark --compact` (`ULTRA_COMPACT_400KB_ZK`)** | `(4, 55, 0, 30, 3, 8, 0)` | Same checked compact outer verifier stack |
| **Endpoint 1 `IX_AIUR_SHRINK_FAST_POW=1` (`COMPACT_400KB_FAST`)** | `(4, 62, 0, 24, 3, 8, 0)` | Same checked compact outer verifier stack |

## 2. Security Summary Table

| Endpoint / Layer | Classical Soundness (ROM) | Post-Quantum Soundness (QROM) | Zero-Knowledge / Hiding | Status in 0.5 |
|---|---|---|---|---|
| **Inner Protocol `v6` (`IxVM`, `Recursion`, `Aggregation`)** | **124 bits** single-proof / **123 bits** two-run byte-ROM (`≤ 127.71b` ideal-sponge hash ceiling) | **~61.7 bits** unconditional full-cap / **64.0 bits** (`≤ 2^23`) concrete ideal-sponge standard-QRO (~85b BHT collision on BLAKE3-256) | Non-ZK (transparent) | **Supported (default)** |
| **Endpoint 1 `--stark` (Protocol `v6`, `IXSTARK6` v3)** | **124 bits** byte-ROM on outer circuit (`OuterCompact.outerVerify_sound`, `tightBound_bits_124`); inner verification under `ChildKnowledgeAfter` | **~61.7 bits** full-cap / **64.0 bits** (`≤ 2^23`) ideal-sponge standard-QRO on outer circuit (~85b BHT collision) | Non-ZK (transparent) | **Supported (default compressed output)** |
| **Endpoint 1 `--stark-zk` (Protocol `v6-zk`, `IXSTARK6` v3)** | **123.7 bits** / **123 bits** byte-ROM on outer circuit (`OuterCompact.outerVerify_zk_sound_bits_123_7` / `outerVerify_zk_sound_bits_123`); inner verification under `ChildKnowledgeAfter` | **Out of 0.5 QROM scope** | Blinded by design; Lean-model ROM HVZK proved in CertiFRI; **no hiding proof on Rust prover** | **Supported (hiding mode)** |
| **Legacy BLS12-381 KZG / PLONK (`ix legacy`, `--allow-legacy`)** | **~113.4 bits** (limited by Cheon's attack on Filecoin `challenge_19` `2^28` setup — **not** 126–128 bits) | **0 bits** (broken by Shor's algorithm) | Trusted setup (Filecoin phase 1) | **Legacy demonstration only (refused without `--allow-legacy`)** |
| **Legacy BN254 KZG / PLONK (`ix legacy`, `--allow-legacy`)** | **~100 bits** (limited by exTNFS field sieve; ~113.5b Cheon on Aztec Ignition) | **0 bits** (broken by Shor's algorithm) | Trusted setup (Aztec Ignition) | **Legacy demonstration only (refused without `--allow-legacy`)** |

See [legacy-pairing.md](legacy-pairing.md) for the complete inventory of legacy pairing endpoints, ceremony provenance, and deprecation status, and [endpoint-security-review.md](endpoint-security-review.md) and [stark-parameters.md](stark-parameters.md) for detailed derivations.

## 3. Honest Ceilings and Negative Controls

`Ix/Cert/Release05/SecurityAudit.lean` proves explicit **negative controls** so Ix never overclaims beyond what its primitives support:

- **32-byte BLAKE3-256 cannot clear `128.0` bits classical:** $3 \cdot (2^{128})^2 / (2 \cdot 2^{256}) = 3/2 > 1$ (`negControl_release05_blake3_256_below_128_classical`). The exact ideal-sponge ceiling is **127.71 bits**; the shipped byte-level verifier proves **124 bits** (1 proof) / **123 bits** (2 runs).
- **32-byte BLAKE3-256 cannot clear `128` bits QROM:** BHT quantum collision resistance is ~85 bits (~83–84 bits under conservative CMS19 constants, `negControl_release05_blake3_256_below_128_qrom`).
- **`Goldilocks^3` ($p^3 < 2^{192}$) cannot clear `100` bits QROM** (`negControl_release05_fp3_below_100_qrom`).
- **Ideal-sponge vs byte-level QROM:** The proved ~61.7b / 64.0b standard-QRO bounds (`stdQro64_verifyBatchTensorPinned_v6_uncond_checked` and `stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond_checked`) treat BLAKE3-256 as an ideal sponge / random oracle; reducing multi-block byte-level BLAKE3 squeezing in the QROM is explicitly post-0.5.
- **Recursion boundary & lenient vs strict sampler fuel:** Soundness across recursive hops (aggregation trees and the Endpoint 1 shrinker) rests on the named `ChildKnowledgeAfter` assumption ([recursion-soundness.md](recursion-soundness.md), [claims.md](claims.md)). Unconditional H-2 closure (`outerVerify_*_sound_closed` in `IxCCAiur/Compression/Refine/Outer/EntryH2.lean`) proves `OuterMirrorLenientHolds` (`∃ fuel pb, verifyMultiStarkProofPureF fuel ... = 1`), matching the deployed circuit's unbounded `Transcript::ch_sample_field` rejection loop; bridging all the way into CertiFRI's `Pinned.verifyBatchBytesPinned` (`WireBridge`) additionally requires `SampleBound 64` (strict `verifyMultiStarkProofPure`, `verify_multi_stark_proof_strict64` / `outerSource_recursionEntry_strict64_knownClaims`) or `SampleBound 256` (`Lenient/Certi.lean`, matching CertiFRI's `rejectionFuel = 256`; per-draw rejection failure probability `≤ 2^-2048` / `2^-8192` in the ROM).
- **Compiled-IxVM `rowCap = 2^30` verifier alignment:** The `IxCCAiur` compiled-IxVM 124-bit single-run, 123-bit two-run, and `VSet.{u}` `no-False` theorems (`*_withCap` in `CompiledChain`, `CompiledEndToEnd`, `CompiledDriverBridge`, and `CompiledIxVM128`) are parameterized by verifier-enforced `rowCap ≤ 2^39` (`PinnedVerifier.batchRowsOkWithCap` / `verifyBatchBytesPinnedWithCap`), and `shipped_ixvm_rowCap_2p30_fuel_2p55_ok` instantiates them directly on the shipped `fuelEraseMin = 2^55` compiled IxVM artifact at `rowCap = 2^30`. To obtain that soundness theorem in deployment, the live verifier must enforce the artifact pin's `row_cap` (`verifyBatchBytesPinnedWithCap (2^30)`, enforced fail-closed by `ix verify --ixvm-compiled` and `ixvm-proof verify` via `<path>.pin.json` `row_cap ∈ [1, 2^39]`) rather than the unconstrained `2^39` batch ceiling.

## 4. Trusted Computing Base (TCB)

| Component | In `ixck` TCB | In `ix verify` (default) | In `ix verify --ixvm-vk / --aggr-vk` | Notes |
|---|:---:|:---:|:---:|---|
| Lean 4 kernel & runtime + OS/hardware | Yes | Yes | Yes | Base execution substrate |
| `IxCK` certified kernel (`Ix.Kernel.Admission.checkBytes`) | Yes | No (off-circuit only for `--binding-env`) | No | Machine-checked `model_exists` |
| Pure-Lean STARK verifier (`Ix.Cert.MultiStark`) | No | Yes | Yes | Directly matches CertiFRI theorems |
| Rust STARK verifier + `ix-ffi` | No | Yes (must agree with Lean verifier) | **No** | Eliminated by `--ixvm-vk` / `--aggr-vk` |
| CUDA runtime (`libcuda` / `libcudart`) | **No** | **No** (CPU builds) | **No** | Never required for verification |
| Pinned VKs (`tools/formal-aiur.keys`) | No | Yes | Yes | Verified by `Scripts/CheckFormalKeys.lean` |
| Key-check / table-admission disk caches | No | **Off by default** | **Off by default** | Strictly opt-in (`IX_KEY_CHECK_CACHE=1`, `IX_TABLE_ADMISSION_CACHE=1`) |

### Verifier Isolation

- `ixck` links neither CUDA, nor `ix-prover`, nor `stark-verifier`, nor the networking stack (`iroh`/`tokio`).
- The standalone `stark-verifier` Rust crate links neither CUDA nor `ix-prover` by default.
- CPU builds of `ix` dynamically link only standard libc/pthreads/libm (zero `libcuda` / `libcudart`). Because `ix` is a combined prover+verifier CLI, it statically links prover code for `ix prove`, while verification paths remain CPU-only and refuse unpinned keys (`--dev-keys` prints a warning and marks proofs non-production).
- `Scripts/CheckVerifierLinkage.lean` enforces the crate feature graph, binary linkage checks, and cache opt-in defaults as a reproducible audit check.
