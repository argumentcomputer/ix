# BLS12-381 Aiur compression stages

## 1. Overview

Endpoint 2 (`--bls12-381`, ~113-bit classical (Cheon on the Filecoin setup; field sieve about 126 bits) / 0-bit post-quantum
security, EIP-2537 PLONK verifier, Filecoin `challenge_19` SRS) uses the same
narrow/tall stage architecture as the BN254 endpoint, with every stage relation
written in Lean and compiled to Aiur. The stage programs exist and are
individually tested; **the BLS12-381 pipeline has not been run end to end**
(no full `ix compress --bls12-381 --aiur-stages` run on a real aggregate root
has been recorded), so nothing below claims parity with BN254 in performance or
completeness.

```
Formal Aggregate Root (IXAGGR2, Goldilocks Fp^3)
  │
  ▼  Stage 0: CompressWrap (Goldilocks, WideExport lean-wide-v1)
  │
  ▼  Stage 1: CompressGLBLS (BLS12-381 Fr, WideExport field="bls12-381",
  │           emulated Goldilocks + BLAKE3) → packed-SHPLONK KZG proof
  ▼  Stage 2: CompressNarrowFixedBLS (BLS12-381 Fr, TilingExport2
  │           field="bls12-381", narrow/tall shards) → fixed-key narrow
  │           packed-SHPLONK proof (23-word step_v1 claim: 17 args + 6 u128 chunks)
  ▼  Terminal: native Rust PLONK + BSB22 over BLS12-381 (ix-aiur-native-plonk-v1)
              on CompressFinalNarrowBLS::verify_v1, which checks the pairing in-circuit,
              wrapped as an IXL3BL1 envelope; verified by
              `ix verify --l3-verifier` and contracts/plonk/src/IxL3PlonkVerifier.sol
```

The terminal stage (`crates/proof-compression/src/aiur_backend/stages/terminal.rs`)
accepts only self-contained entries whose SCS has no outputs and rejects
deferred-output accumulator entries fail-closed. Its default entry is
`CompressFinalNarrow::verify_v1` (BN254); a manifest names the BLS12-381 entry
explicitly. Both narrow terminals check the pairing in-circuit with the Aiur
pairing libraries (`Aiur/Aiur/Library/Field/{BN254,BLS12381}/Pairing*`).

`MultiStark/MultiStark/CompressFinalNarrowBLS.lean` has two entries over the
same folded KZG accumulator pair, and both assert that the folded pair lies in
G1 (`BLS12381G1::assert_subgroup`):

- `CompressFinalNarrowBLS::verify_v1`: self-contained, checks the pairing
  (`BLS12381Pairing::check`); this is the terminal entry.
- `CompressFinalNarrowBLS::verify_accumulator_v1`: deferred, returns the 22
  affine output words (`2 × [5×80b X, 5×80b Y, inf]`) and leaves the pairing
  check to an outer verifier. The terminal stage refuses it, so nothing
  consumes or checks its outputs.

## 2. BLS12-381 vs BN254 wire and cryptographic dimensions

| Component | BN254 (Endpoint 3) | BLS12-381 (Endpoint 2) |
| --- | --- | --- |
| Scalar field $F_r$ | 254-bit (`2^28` two-adicity) | 255-bit (`2^32` two-adicity) |
| Base field $F_q$ | 254-bit (`4 × 80`-bit limbs) | 381-bit (`5 × 80`-bit limbs, top limb `< 2^61`) |
| G1 curve equation | $y^2 = x^3 + 3$ (cofactor $h_1 = 1$) | $y^2 = x^3 + 4$ (cofactor $h_1 = (\lvert u \rvert + 1)^2/3$, $u = -\texttt{0xd201000000010000}$) |
| G1 subgroup check in Aiur | Not needed ($h_1 = 1$) | GLV check $[u^2]P = (\beta x, -y)$ (`BLS12381G1::assert_subgroup`) |
| G1 affine words (`to_raw`, `AiurCurve::G1_WORDS`) | 9 (`4 + 4 + 1`) | 11 (`5 + 5 + 1`) |
| G1 compressed bytes (arkworks) | 32 B little-endian (flags in byte 31) | 48 B Zcash big-endian (`0x80 \| 0x40 \| 0x20` in byte 0) |
| G2 anchor pair bytes (`G2_PAIR_COMPRESSED_BYTES`) | 128 B | 192 B (`2 × 96` B Zcash BE `x.c1 \|\| x.c0`) |
| PLONK verifier anchor bytes (`KzgCurve::PLONK_ANCHOR_BYTES`) | 320 B | 240 B |
| Accumulator chunks (`ACCUMULATOR_CHUNKS`) | 4 × `u128` (64 B) | 6 × `u128` (96 B) |
| Narrow `step_v1` claim width | 21 (`17 + 4`) | 23 (`17 + 6`) |
| Deferred-terminal output words (`TERMINAL_OUTPUT_WORDS`) | 18 (`2 × 9`) | 22 (`2 × 11`) |
| Ceremony SRS | Aztec Ignition (100,800,000 G1 powers; PLONK domains up to `2^26`) | Filecoin `challenge_19` (`2^27` prefix) |

The Rust constants live in `AiurCurve` (`crates/proof-compression/src/aiur_backend.rs`)
and `KzgCurve` (`crates/proof-compression/src/kzg/curve.rs`); the unit test
`bls12_381_lean_constants_match_arkworks_g1_g2_and_glv_endo` checks the Lean
`ENDO_BETA` constant and the 48/96-byte compressed encodings against arkworks.

### 2.1 Deferred G1 subgroup checks

BLS12-381 G1 has a non-trivial cofactor, so every point a verifier relies on
must be shown to lie in the prime-order subgroup $\mathbb{G}_1$. Each GLV
check $[u^2]P = (\beta x, -y)$ costs about 128 G1 doublings and additions. The
estimates below (not measurements) put one check at roughly 1–1.5M SCS
constraints in PLONK and roughly 0.5M rows in narrow tiling.

The argument for checking only the reduced pairing operands:

1. $\#E(\mathbb{F}_q) = h_1 \cdot r$ with $\gcd(h_1, r) = 1$, so
   $E(\mathbb{F}_q) \cong \mathbb{G}_1 \oplus E[h_1]$ and the projection
   $\pi_{\mathbb{G}_1}$ is a group homomorphism.
2. The affine group law in `Aiur/Aiur/Library/Field/BLS12381/G1.lean`
   (`add`, `double`, `neg`) is exact on all of $E(\mathbb{F}_q)$;
   `from_raw_on_curve` / `from_bytes_on_curve` enforce canonical coordinates,
   curve membership and canonical 48-byte encoding, while `from_raw` /
   `from_bytes` additionally enforce `assert_subgroup`.
3. Commitments and opening witnesses are decoded on $E(\mathbb{F}_q)$; the
   verifiers enforce `assert_subgroup` on the reduced deferred pairing pair
   `(A, B)`. With $A, B \in \mathbb{G}_1$, applying $\pi_{\mathbb{G}_1}$ to the
   linear combination gives the prime-order KZG/SHPLONK pairing equation on the
   projected commitments, which the canonical commitment bytes in the
   Fiat–Shamir transcript already bind.
4. Stage 2 (`CompressNarrowFixedBLS::step_v1`) checks the freshly computed
   SHPLONK pair once (`assert_subgroup(current_a)`, `assert_subgroup(current_b)`).
   Estimated effect: about 50 → 2 subgroup checks per narrow step.
5. The narrow terminals (`CompressFinalNarrowBLS::verify_v1` and
   `verify_accumulator_v1`) call `assert_subgroup` on both points of the
   folded pair; by subgroup closure, `previous ∈ G1²` and
   `acc = current + [w]·previous ∈ G1²` imply `current ∈ G1²`. Estimated
   effect: about 15 → 2 subgroup checks.

The check counts (about 50 → 2 and about 15 → 2) and the per-check costs are
estimates from counting call sites, not measured constraint or row counts.

## 3. Modules

### Lean Aiur libraries and soundness proofs
- `Aiur/Aiur/Library/Field/BLS12381/Prime.lean`: Lucas primality certificate
  for BLS12-381 `Fr` (`modulus_prime`).
- `Aiur/Aiur/Library/Field/BLS12381/{Fq,FqRelation,G1,G1Encoding}.lean`:
  5×80-bit canonical `Fq`, deferred `FqRelation`, affine `G1` with the GLV
  subgroup check, the 48-byte Zcash/arkworks codec, and the 6×`u128`
  accumulator encoding.
- `Aiur/Aiur/Library/Blake3/BLS12381.lean` and
  `Aiur/Aiur/Library/Field/Goldilocks/Emulated.lean`: BLAKE3 and emulated
  Goldilocks over BLS12-381 `Fr` (`programBLS12381`, `product_bound_bls12381`,
  `reduction_bound_bls12381`).
- `Aiur/Aiur/Plonk/` (parameterized over a prime `p`; `Aiur/Aiur/Plonk/BLS12381.lean`)
  and `Aiur/Aiur/Tiling/{Claims,Grouped}.lean`: BLS12-381 soundness theorems
  `narrow_heap_sound_compact_bls12381_exported`,
  `mixed_heap_sound_bls12381_exported`, `wide_heap_sound_bls12381_exported`,
  `grouped_heap_sound_bls12381_compiled`,
  `grouped_heap_sound_shared_bls12381_compiled`.

### MultiStark programs and exporters
- `MultiStark/MultiStark/CompressGLBLS.lean`: the stage-1 GL verifier over
  BLS12-381 `Fr` (`stark-export export-trace … --compress-gl-bls12-381`).
- `MultiStark/MultiStark/BLS/`: BLS12-381 column and packed-SHPLONK KZG
  verifiers, accumulator fold, and the embedded-key terminal
  (`KzgPackedTerminal`).
- `MultiStark/MultiStark/CompressNarrowFixedBLS.lean`: the stage-2 narrow
  fixed-key verifier.
- `MultiStark/MultiStark/CompressFinalNarrowBLS.lean`: the terminal
  (`verify_v1`) and its deferred variant (`verify_accumulator_v1`, no
  consumer), described in §1.
- `MultiStark/MultiStark/Export/WideExport.lean` and `TilingExport2.lean`
  (`"bn254" | "bls12-381" | "goldilocks"`), `MultiStark/Examples/PlonkExport.lean`
  (`--curve bn254 | bls12-381`).

### Rust stage driver and CLI
- `crates/proof-compression/src/aiur_backend/template.rs`, `template/v2.rs`,
  `template/v2/lean.rs`: generic over `F: AiurField`. `input2` sends
  `"field": "bls12-381"` to `tiling_export2` for BLS12-381 (BN254 inputs are
  unchanged), and a loaded layout whose `field` / `modulus` name another curve
  is rejected.
- `crates/proof-compression/src/aiur_backend/stages.rs` and `stages/{gl,narrow,terminal}.rs`:
  curve-dispatched `Bn254 | Bls12381` from the manifest's `curve`, with
  curve-separated commitment caches. The stages always use the ceremony
  setups: `ix compress --aiur-stages` rejects `--dev-kzg-srs`.
- `crates/ffi/src/aiur_stages.rs` and `Ix/Cli/AiurStages.lean`:
  `ix compress --aiur-stages` and `ix compress run-stages`. The manifest's
  BLAKE3 pin, format, curve and stage graph are checked
  (`rs_stages_check_manifest`) before the output directory is touched, and
  `--bn254` / `--bls12-381` must agree with the manifest's curve.

## 4. GPU host playbook (untested)

These steps have **not** been run; they are the intended sequence on a CUDA
GPU host (for example an RTX PRO 6000 Blackwell 96 GiB) and may need
adjustment. `.github/workflows/bench-gpu-compress.yml` automates steps 1–3
together with the Aiur STARK shrinker benchmark.

```bash
# 1. Build the ix CLI (CUDA + native PLONK) and the Lean exporters
IX_CUDA=1 IX_PLONK=1 lake build ix \
  multiStark/stark-export multiStark/wide_export multiStark/tiling_export2 \
  multiStark/plonk_export multiStark/compress_gl_bls_export \
  multiStark/compress_narrow_fixed_bls_export multiStark/compress_final_narrow_bls_export

# 2. Rust BLS12-381 unit and end-to-end tests
cargo test --release --features "parallel,plonk,cuda" -p ix-proof-compression --lib aiur_backend::
cargo test --release --features "parallel,plonk,cuda" -p ix-proof-compression --test bls12_381_e2e

# 3. Export the BLS12-381 stage-1 CompressGL artifact
lake env MultiStark/.lake/build/bin/stark-export export-trace \
  out/bls/compress-gl-bls.ixa --compress-gl-bls12-381

# 4. Production Filecoin challenge_19 run (needs an ix-aiur-stages-v1 manifest
#    with "curve": "bls12-381" and its independent BLAKE3 pin)
IX_KZG_FILECOIN_CACHE=/path/to/filecoin-prefix-2p27.bin \
  ix compress <root-proof> --bls12-381 --aiur-stages out/bls/stages.json \
    --aiur-stages-blake3 <pin>

# 5. Verify the resulting IXL3BL1 proof against the emitted verifier bundle
ix verify <proof-address> --l3-verifier <bundle> --l3-verifier-blake3 <bundle-pin>
```

## 5. Cutover checklist

Done:

- The hand-written Rust compression pipeline (`fri`, `foreign`, `recursive`,
  `pipeline`, `circuit_metadata` in `crates/proof-compression`) and the
  Plonkish STARK shrinker are gone. `ix compress` produces KZG/SNARK output only
  through the Aiur stages (`--aiur-stages`) or `--aiur-gl` / `--aiur-chain`, and
  without them fails with an error naming the missing manifest; `ix verify`
  refuses recursive-KZG (`IXBN…`) proofs and `IXSTARK6\0` v2 envelopes.
- Both narrow terminals check the pairing in-circuit (`verify_v1`).

Remaining, once the BLS12-381 stages have been run end to end and benchmarked
next to the BN254 stages:

1. Bundle released BN254 (Ignition) and BLS12-381 (Filecoin)
   `ix-aiur-stages-v1` manifests and artifacts as the default backends of
   `ix compress [--bn254 | --bls12-381]`, together with release L3 verifier
   bundles.
2. Fold `Ix/Cli/AiurStages.lean` into the default `ix compress`, keeping
   `--aiur-stages` only as an override for custom manifests, and retire
   `run-stages` and the `--aiur-gl` / `--aiur-chain` flags.
3. Decide whether `CompressFinalNarrowBLS::verify_accumulator_v1` gets a
   consumer (an outer verifier that performs the deferred pairing check) or is
   removed.
