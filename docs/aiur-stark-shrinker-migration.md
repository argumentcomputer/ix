# Endpoint 1: opt-in Lean-compiled Aiur STARK shrinker (`IXSTARK6\0` v3)

`ix compress --stark-128` / `--stark-128-zk` keep their default behaviour:

| Claim | Default shrinker | Envelope |
|---|---|---|
| `CheckEnv` | 1-circuit Plonkish (`crates/stark-shrinker/src/plonkish.rs`) | `IXSTARK6\0` v2 |
| `Catalog` | standalone `.ixa` Aiur (`crates/stark-shrinker/src/lib.rs`) | `IXSTARK6\0` v1 |

Adding `--aiur-shrinker` selects the Lean-compiled Aiur shrinker
(`crates/stark-shrinker/src/aiur_shrinker.rs`, FFI
`rs_stark_shrinker_shrink_aiur` / `rs_stark_shrinker_verify_aiur`) and emits a
v3 envelope. It exists so the two shrinkers can be benchmarked against each
other. The Plonkish shrinker remains the default and is not being removed.
`ix verify` accepts v1, v2 and v3 envelopes.

## Pipeline

- **1 hop** (`Catalog`, or `CheckEnv` with no `CompressWrap` package
  configured): the outer circuit verifies the inner Protocol `v6` proof
  directly.
- **2 hops** (`CheckEnv` with `IX_COMPRESS_WRAP_ARTIFACT` or
  `IX_STARK_SHRINK_ARTIFACT` set): Hop 1 runs `CompressWrap::verify_root` under
  `Parameters::DEFAULT` (`lb=2, q=128, qpow=20, mla=1, lfp=0`) and normalizes the
  root to one shard; Hop 2 runs the outer `StarkShrink` program
  (`WideOuterBackend`) under the Endpoint 1 `OuterFriParams`.

The outer system is either the Lean `WideExport` lowering (`lean-wide-v1`, when
`IX_WIDE_EXPORT` / `IX_WIDE_EXPORT_CACHE` are set or the checkout's
`MultiStark/.lake/build/bin/wide_export` exists) or the standalone compiled-trace
lowering (`compiled-trace-v1`). Both use non-segmented ROMs, so `v6-zk` proofs
carry no `MEMSEG` boundary messages. `MultiStark/MultiStark/StarkShrink.lean`
defines the FRI-oriented function grouping (6 groups plus the
`CompressWrap::verify_root` and `Blake3::compress` singletons) and the
`--stark-shrink` export of the `StarkShrink` package.

### Statement chaining (2 hops)

The verifier does not need Hop 1's prover key. `Hop1Pin { vk_digest,
entry_call_channel, entry_fn_index }`, derived from the local Hop-1 package, is
hashed into the v3 `shrinker_vk_digest`. From the trusted
`(root_vk_digest, root_claims_digest)` the verifier rebuilds Hop 1's 18-word
claim, the Hop-2 statement
`(hop1_vk_digest, BLAKE3(claims_bytes([hop1_claim])))`, and the outer claim.

### Height alignment and the zero-knowledge floor

With `max_log_arity = 3` every active trace height is aligned to
`max_log - 3k` so FRI never takes a forced lower-arity round. The minimum
active log height is:

- `v6`: `lfp + 1 = 9` (at `lfp = 8`).
- `v6-zk`: `max(min_zk_log_degree_for_arity(q, 3, max_log_arity), lfp)`, the
  arity-aware floor from `stark_key::security`. Each query opens a
  `2^max_log_arity`-element coset, so the floor is 9 for the 8-ary profiles
  (`q = 55, 58, 62`).

Map tables pad by repeating row 0 with zero multiplicity; ROM address tables
pad with fresh addresses; dynamic traces pad with inactive zero rows.
`max_align_cells` (default `2^28`) skips alignment padding for very wide
circuits.

The v3 verifier also enforces the proved `htensor` cap for the profile
(`proved_htensor_cap_for_profile`), as the Plonkish verifier does.

## Profiles

The verifier admits only these `(mode, params)` pairs (`AIUR_PROFILES`); the
outer system is derived from the matching constant, not from the envelope.

| Profile | `lb` | `q` | `qpow` | `mla` | `lfp` | Selection |
|---|---:|---:|---:|---:|---:|---|
| `COMPACT_400KB_BALANCED` | 4 | 58 | 28 | 3 | 8 | default |
| `COMPACT_400KB_FAST` | 4 | 62 | 24 | 3 | 8 | `IX_AIUR_SHRINK_FAST_POW=1` |
| `ULTRA_COMPACT_400KB_ZK` | 4 | 55 | 30 | 3 | 8 | `--compact` |

Security figures for these profiles are the classical query-phase estimates in
`OuterFriParams` (see `plonkish.rs`); they are shared with the Plonkish path.

## Proof size and prover time

Not measured. Any size or latency figures for the Aiur path (including those in
earlier design notes) are projections, not results. The intended comparison is
`ProofBreakdown::summary_line()` and wall time for the same root under the
Plonkish default and under `--aiur-shrinker`.

## Artifacts and pinning

| Variable | Meaning |
|---|---|
| `IX_STARK_SHRINK_ARTIFACT` | outer `StarkShrink` `.ixa` |
| `IX_STARK_SHRINK_ARTIFACT_DIGEST` | 64-hex BLAKE3 pin for it |
| `IX_COMPRESS_WRAP_ARTIFACT` | Hop-1 `CompressWrap` `.ixa` |
| `IX_COMPRESS_WRAP_ARTIFACT_DIGEST` | 64-hex BLAKE3 pin for it |
| `IX_COMPRESS_WRAP_LAYOUT` | optional Hop-1 layout (`LayoutConfig` or bare `Layout` JSON) |
| `IX_WIDE_EXPORT`, `IX_WIDE_EXPORT_CACHE` | Lean `wide_export` binary and cache |

Without either artifact variable, the outer package is the recursive verifier
artifact pinned in `tools/formal-aiur.keys`. A package named by an environment
variable without its `_DIGEST` variable is unpinned (a warning is printed); a
pin that is set must match. The prover and `ix verify` resolve packages and
lowering identically, so both must see the same environment.

## Wire format (142-byte header)

```text
Offset  Size  Field
  0       9   magic = "IXSTARK6\0"
  9       2   envelope_version = 3
 11       2   protocol_version = 6
 13       2   extension_degree = 3
 15       1   mode (1 = v6, 2 = v6-zk)
 16       1   fri_batching = 1 (Tensor)
 17       1   payload_codec (0 = bincode, 1 = compact-v1)
 18       1   hops (1 or 2)
 19       1   lowering (1 = lean-wide-v1, 2 = compiled-trace-v1, 3 = reserved)
 20      18   9 x u16: lb, cap_height, lfp, mla, q, cpow, qpow, zk_randomizer_width, min_log_degree
 38      32   shrinker_vk_digest
 70      32   inner_vk_digest
102      32   claim_digest
134       8   proof_len (exact remaining length)
142      ..   proof bytes
```

## Benchmarking

```bash
(cd MultiStark && lake build stark-export wide_export)
MultiStark/.lake/build/bin/stark-export export-trace .lake/aiur/compress-wrap.ixa --compress-wrap
MultiStark/.lake/build/bin/stark-export export-trace .lake/aiur/stark-shrink.ixa --stark-shrink

export IX_WIDE_EXPORT=$PWD/MultiStark/.lake/build/bin/wide_export
export IX_WIDE_EXPORT_CACHE=$PWD/.lake/aiur/wide-export-cache
export IX_COMPRESS_WRAP_ARTIFACT=$PWD/.lake/aiur/compress-wrap.ixa
export IX_STARK_SHRINK_ARTIFACT=$PWD/.lake/aiur/stark-shrink.ixa

ix compress --stark-128-zk --gpu-device 0 <root>                  # Plonkish v2 baseline
ix compress --stark-128-zk --aiur-shrinker --gpu-device 0 <root>  # Aiur v3
ix verify --aggregate <shrunk-addr>
```
