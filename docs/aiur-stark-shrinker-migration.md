# Endpoint 1: the Lean-compiled Aiur STARK shrinker (`IXSTARK6\0` v3)

`ix compress --stark` / `--stark-zk` (aliases `--stark-128` / `--stark-128-zk`) shrink
`CheckEnv` and `Catalog` roots with the Lean-compiled Aiur shrinker (`crates/stark-shrinker/src/aiur_shrinker.rs`)
into `IXSTARK6\0` v3 envelopes, through the FFI pair `rs_stark_shrinker_shrink_aiur` /
`rs_stark_shrinker_verify_aiur`. `Catalog` roots shrink only in the pinned
configuration. `--aiur-shrinker` is accepted for compatibility,
prints a deprecation notice and changes nothing.

`ix verify` accepts v3 envelopes only. The standalone v1 shrinker (bincode
proofs, binary folding, FRI parameters `(3, 78, 20)` and `(4, 66, 20)`), which had
no Lean soundness theorem, and the Plonkish v2 shrinker are retired; `ix verify`
refuses their envelopes as no longer supported.

The transparent outer proof is one unpinned shard (`compact_codec::encode_v6`). `ix verify`
checks it with the Rust verifier, then with CertiFRI's `verifyCompactSingleBytes` and its
bundled key checker, whose soundness is proved at about 124 bits of hashing work
(`OuterCompact.outerVerify_sound`; CertiFRI's
`verifyCompactSingleBytes_soundness_ep1*_checked_plain_field_base_bits_124`); the hiding
outer proof (`--stark-zk`) is checked with `verifyCompactZkBytes`, for which no soundness-bits
theorem is stated. The inner aggregate proof is verified inside the outer circuit, under the
recursive-composition heuristic. The stage-1 pinned outer form that
`Ix.Cert.MultiStark.Ep1PureVerifier` reads is not produced by this shrinker.

## Pinned verifying keys

The v3 verifier rebuilds the outer proof system from local inputs and derives
`shrinker_vk_digest` from it. That digest is compared with a committed pin in
`tools/formal-aiur.keys`, one `shrinker` line per admitted `(mode, profile)`:

```text
shrinker <stark-128|stark-128-zk> <balanced|fast|compact> 1 compiled-trace-v1 <digest>
```

Keys are pinned for one configuration only (`PINNED_HOPS`,
`PINNED_LOWERING` in `aiur_shrinker.rs`): one hop, `compiled-trace-v1`
lowering, over the recursive verifier artifact whose identity the `verifier`
line pins. That configuration depends on nothing but the pinned package and
the Rust lowering; `lean-wide-v1` would also depend on a separately built Lean
exporter and its writable cache, and two hops on a `CompressWrap` package and
layout that the repository does not pin. Both are development-only.

Without `--dev-keys`:

- `ix compress --stark-128[-zk]` on a `CheckEnv` root shrinks in the pinned
  configuration and compares the derived key with its pin before proving.
- `ix verify` requires a v3 envelope to be a pinned-key proof of the pinned
  configuration whose header key equals the pin, and the key derived from the
  local verifier artifact to equal it too.
- A configuration without a pin fails closed. A mismatch names the
  configuration and both digests.
- `IX_STARK_SHRINK_ARTIFACT`, `IX_COMPRESS_WRAP_ARTIFACT`,
  `IX_COMPRESS_WRAP_LAYOUT`, `IX_WIDE_EXPORT` and `IX_WIDE_EXPORT_CACHE` are
  ignored (a note lists any that are set), as is the checkout's `wide_export`
  binary.

Regenerate the pins with the existing key gate, in a commit of its own once a
change is ready for review:

```sh
lake env lean --run Scripts/CheckFormalKeys.lean --update   # write
lake env lean --run Scripts/CheckFormalKeys.lean            # check (CI)
```

`lake exe formal-keys` derives the `shrinker` lines with
`rs_stark_shrinker_aiur_pins`, which builds the outer system of each of the six
profiles on the CPU (fixed tables and their preprocessed commitments, no
proving).

### Regenerating the pins

`tools/formal-aiur.keys` pins the six `shrinker` configurations and the IxVM,
verifier and aggregation keys of the current sources (the keys Lean computes from
the sources and the keys the Rust build exports are byte-equal). Until the pins
were regenerated, every pinned-key `ix compress --stark-128[-zk]` and `ix verify`
of an `IXSTARK6` proof was refused; the refusal names the missing configuration
and this section. Regenerate them whenever a program changes. The update
rebuilds the formal programs (a cold build of the IxVM, recursive verifier and
aggregation artifacts, then the outer systems of the six shrinker profiles on
the CPU) and is the maintainer's to start. Checklist:

1. Start from a clean checkout of the commit to pin (`git status` shows no
   changes to `IxVM/`, `MultiStark/`, `Aiur/` or `crates/`).
2. Run `lake env lean --run Scripts/CheckFormalKeys.lean --update`. It
   rewrites every line of `tools/formal-aiur.keys`: the `parameters` line, the
   `ixvm`, `verifier` and `aggregation` identities and keys, and one `shrinker`
   line per `(mode, profile)`: `stark-128` and `stark-128-zk`, each `balanced`,
   `fast` and `compact`, all `1 compiled-trace-v1`.
3. Review `git diff tools/formal-aiur.keys`: six new `shrinker` lines, and a
   changed identity or key only where a program changed on purpose.
4. Run `lake env lean --run Scripts/CheckFormalKeys.lean` (the CI check); it
   must pass.
5. Commit `tools/formal-aiur.keys` alone, in a commit of its own.
6. Check one pinned run: `ix verify` of an `IXSTARK6` proof made after the
   update, without `--dev-keys`.

### What binds the outer key and the claim

`ix verify` hands the outer proof to CertiFRI's Lean verifier
(`Ix/Cert/MultiStark/OuterCompact.lean`) with inputs the Rust verifier
produces after accepting the envelope (`OuterProofInputs`):

- **The outer key bytes** are derived by the Rust shrinker from the recursive
  verifier package. That package is bound by a pinned digest: its BLAKE3 must
  equal the `verifier` pin. The derived `shrinker_vk_digest` must equal the
  envelope header's and the `shrinker` pin. Both are equalities of digests
  (collision resistance of BLAKE3), not recomputations in Lean; the
  derivation from package to key is the Rust lowering.
- **The fixed traces** of the outer system come from the Rust shrinker. Lean
  recomputes their shape check and their root and requires the root to equal
  the key's commitment (`outerKeyCheck`, CertiFRI's
  `keyChecksOneShardImported`), so only the traces the key commits to pass;
  that they are the fixed tables of the recursive verifier program is the Rust
  computation.
- **The claim** is the outer circuit's claim for the entry function on the
  public arguments `[inner key digest (8 words), inner claims digest
  (8 words)]`, where the two digests are the BLAKE3 digests of the inner
  aggregate key and of the statement bytes `ix verify` recomputes from the
  local context; the envelope header must carry the same two digests. The
  claim is assembled in Rust (`backend.claim`); Lean recomputes its public
  arguments, words 2 to 17, from the two digests `ix verify` computed and
  requires them to match (`OuterCompact.outerClaimOk`). Words 0 and 1 (the
  `CALL` channel and the entry function's index) are the outer program's, which
  the shrinker key digest commits to.
- **Recomputed in Lean:** the key's decoding and checks, the numeric and
  admissibility checks, the fixed traces' shape and root, and the verifier's
  acceptance of the compact proof for that key and claim
  (`OuterCompact.outerVerify_compact_hypotheses`).
- **What is proved:** the outer proof is verified natively, so CertiFRI's
  random-oracle theorems apply to it directly. `OuterCompact.outerVerify_sound`
  (`Ix/Cert/MultiStark/OuterSound.lean`) goes from "the Lean outer verifier
  and the outer key check accepted" to the field-balance base statement of the
  outer system (the recursive verifier's circuit) with the bound
  `tightBound 1 N_T N SQ Q W`, for transparent proofs. What that says about
  the inner aggregate proof is the in-circuit verification the outer circuit
  performs, which only the recursive-composition heuristic covers
  (`docs/recursion-soundness.md` on the recursion branch). For hiding proofs, `OuterCompact.outerVerify_zk_sound`
  (`OuterZkSound.lean`) gives CertiFRI's hiding statement
  (`OneShardStatementHoldsFieldPlainFixedBaseZk`) with its bound.
- **Hiding proofs** are verified in Lean (`verifyCompactZkBytes`), and their
  keys pass CertiFRI's `zkKeyChecksSingleImported` on the same fixed traces,
  which recomputes their hiding root (`OuterCompact.outerZkKeyCheck`,
  `outerVerify_zk_hypotheses`).

### The hypotheses of an accepted shrunk proof

`ix verify` accepts a shrunk proof (`IXSTARK6\0` v3, pinned keys, Lean mode)
only when every row below passes; any check that fails or is not installed
refuses the proof. "Pinned digest" rows rely on collision resistance of BLAKE3;
"Lean" rows are recomputed in Lean; "Rust" rows are taken from the Rust
shrinker.

| Check | Where `ix verify` runs it | Kind | Transparent | Hiding |
|---|---|---|---|---|
| Outer package digest = `verifier` pin | `Ix/Cli/FormalAggregate.lean:447` → `crates/ffi/src/shrinker.rs:386` (`read_pinned_package`) | pinned digest | yes | yes |
| Envelope header: mode, profile, hops, lowering, key policy, inner key and claim digests = the caller's | `crates/stark-shrinker/src/aiur_shrinker.rs:1789` (`check_header_against`) | Rust | yes | yes |
| Derived `shrinker_vk_digest` = header's = `shrinker` pin | `crates/stark-shrinker/src/aiur_shrinker.rs:2232`, `:2263` | pinned digest | yes | yes |
| Package → outer key (the Rust lowering) | `crates/stark-shrinker/src/aiur_shrinker.rs` (`OuterCircuit::build`) | Rust | yes | yes |
| Rust verifier of the outer proof | `crates/stark-shrinker/src/aiur_shrinker.rs` (`verify_with_inputs`) | Rust (cross-check) | yes | yes |
| Claim words 2–17 = words of BLAKE3(inner aggregate key) and BLAKE3(statement bytes), digests `ix verify` computes (`Ix/Cli/FormalAggregate.lean:427-428`) | `Ix/Cli/BatchVerifier.lean:210` (`OuterCompact.outerClaimOk`) | Lean | yes | yes |
| Claim words 0–1 (`CALL` channel, entry index), depth word if any | committed to by the `shrinker_vk_digest` preimage | Rust, pinned digest | yes | yes |
| Lean verifier of the compact proof: `verifyCompactSingleBytes` / `verifyCompactZkBytes` | `Ix/Cli/BatchVerifier.lean:216` (`OuterCompact.outerAccepts`) | Lean | yes | yes |
| Fixed-table CONTENT of the outer system | `OuterProofInputs.fixed_bytes` | Rust | yes | yes |
| Key checks and fixed-trace shape and root = the key's commitment: `keyChecksOneShardImported` / `zkKeyChecksSingleImported` (field balance, plain) | `Ix/Cli/BatchVerifier.lean:230` (`OuterCompact.outerKeyChecks`, cached) | Lean | yes | yes |
| Soundness of the outer STARK: `OuterCompact.outerVerify_sound` (`tightBound 1 N_T N SQ Q W`), `OuterCompact.outerVerify_zk_sound` (CertiFRI's hiding bound, no tight form) | proved (`Ix/Cert/MultiStark/OuterSound.lean`, `OuterZkSound.lean`) | theorem | yes | yes |
| The inner aggregate proof verifies (what the outer statement means for it) | in-circuit, in the recursive verifier the outer proof executes | heuristic (recursive composition, `docs/recursion-soundness.md`) | yes | yes |

### Development keys (`--dev-keys`)

`ix compress`, `ix prove --compress` and `ix verify` accept `--dev-keys`. Each
prints one warning line. With it the pins are not read, the variables above
and the checkout's `wide_export` are honoured, and the packages they name are
not checked against any digest. The envelope's `key_policy` byte is set to
development; the byte is hashed into `shrinker_vk_digest`, so a development key
never equals a pinned key for the same circuits, and changing the byte changes
the key the verifier derives. `ix verify` without `--dev-keys` refuses such a
proof, saying it was made with unpinned development keys. `ix verify --dev-keys`
also accepts pinned-key proofs. `--dev-keys` does not apply to `Catalog` roots.

## Pipeline

- **1 hop** (`Catalog`; `CheckEnv` with pinned keys, or with `--dev-keys` and
  no `CompressWrap` package configured): the outer circuit verifies the inner
  Protocol `v6` proof directly.
- **2 hops** (`CheckEnv` with `--dev-keys` and `IX_COMPRESS_WRAP_ARTIFACT` or
  `IX_STARK_SHRINK_ARTIFACT` set): Hop 1 runs `CompressWrap::verify_root` under
  `Parameters::DEFAULT` (`lb=2, q=128, qpow=20, mla=1, lfp=0`) and normalizes the
  root to one shard; Hop 2 runs the outer `StarkShrink` program
  (`WideOuterBackend`) under the Endpoint 1 `OuterFriParams`.

The outer system is the standalone compiled-trace lowering
(`compiled-trace-v1`), or, with `--dev-keys`, the Lean `WideExport` lowering
(`lean-wide-v1`) when `IX_WIDE_EXPORT` / `IX_WIDE_EXPORT_CACHE` are set or the
checkout's `MultiStark/.lake/build/bin/wide_export` exists. Both use non-segmented ROMs, so `v6-zk` proofs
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

The v3 prover and verifier enforce the outer security floor
(`OUTER_SHAPE_LIMITS`, `AiurShrinkerOptions::enforce_security_floor`, on by
default).

## Profiles

The verifier admits only these `(mode, params)` pairs (`AIUR_PROFILES`); the
outer system is derived from the matching constant, not from the envelope.

| Profile | `lb` | `q` | `qpow` | `mla` | `lfp` | Selection |
|---|---:|---:|---:|---:|---:|---|
| `COMPACT_400KB_BALANCED` | 4 | 58 | 28 | 3 | 8 | default |
| `COMPACT_400KB_FAST` | 4 | 62 | 24 | 3 | 8 | `IX_AIUR_SHRINK_FAST_POW=1` |
| `ULTRA_COMPACT_400KB_ZK` | 4 | 55 | 30 | 3 | 8 | `--compact` |

Security figures for these profiles are the classical query-phase estimates in
`OuterFriParams` (`crates/stark-shrinker/src/params.rs`).

## Proof size and prover time

Not measured. Any size or latency figures for the Aiur path (including those in
earlier design notes) are projections, not results. The intended measurement is
`ProofBreakdown::summary_line()` and wall time per profile for the same root.

## Confirming a `Catalog` root shrink

`Catalog` roots shrink with the pinned 1-hop v3 configuration, the one `CheckEnv`
roots use without `--dev-keys`, in place of the retired v1 shrinker. No real
`Catalog` root has been shrunk this way yet, so whether the run fits in memory
is unconfirmed. The run is heavy (it proves the whole recursive verifier trace
over the inner aggregate proof); start it on an otherwise idle machine:

```sh
/usr/bin/env time -v ix compress --stark-128 --fresh <catalog-root>
ix verify <shrunk-proof-address>
```

`<catalog-root>` is the 64-hex-digit address of a `Catalog` aggregate root in
the ix store (or its `Ixon.Proof` file); `ix compress` prints the address of the
shrunk proof, which `ix verify` checks. Watch:

- `Maximum resident set size` in the `time -v` report: the peak memory of the
  shrink, against the machine's RAM;
- the line `Shrinking catalog aggregate root … [1-hop Aiur v3, pinned keys]`,
  which confirms the configuration, and that the derived shrinker key matches
  its pin (a mismatch fails before proving);
- that `ix verify` accepts with the `IXSTARK6\0` v3 banner.

The outer statement of a shrunk `Catalog` root differs from the v1 one: the
verifier checks the v3 envelope and its pinned shrinker key, not the v1
header.

## Artifacts

Without `--dev-keys` the outer package is the recursive verifier artifact,
whose bytes must hash to the `verifier` identity in `tools/formal-aiur.keys`.
With `--dev-keys` these variables apply (no digest variables exist; the
`*_DIGEST` variables of earlier versions are gone):

| Variable | Meaning |
|---|---|
| `IX_STARK_SHRINK_ARTIFACT` | outer `StarkShrink` `.ixa` |
| `IX_COMPRESS_WRAP_ARTIFACT` | Hop-1 `CompressWrap` `.ixa` |
| `IX_COMPRESS_WRAP_LAYOUT` | optional Hop-1 layout (`LayoutConfig` or bare `Layout` JSON) |
| `IX_WIDE_EXPORT`, `IX_WIDE_EXPORT_CACHE` | Lean `wide_export` binary and cache |

The prover and `ix verify --dev-keys` resolve packages and lowering
identically, so both must see the same environment.

## Wire format (143-byte header)

```text
Offset  Size  Field
  0       9   magic = "IXSTARK6\0"
  9       2   envelope_version = 3
 11       2   protocol_version = 6
 13       2   extension_degree = 3
 15       1   mode (1 = v6, 2 = v6-zk)
 16       1   fri_batching = 1 (Tensor)
 17       1   payload_codec (1 = compact-v1; any other tag, including 0 = bincode, is rejected)
 18       1   hops (1 or 2)
 19       1   lowering (1 = lean-wide-v1, 2 = compiled-trace-v1, 3 = reserved)
 20      18   9 x u16: lb, cap_height, lfp, mla, q, cpow, qpow, zk_randomizer_width, min_log_degree
 38      32   shrinker_vk_digest
 70      32   inner_vk_digest
102      32   claim_digest
134       1   key_policy (0 = pinned, 1 = development; hashed into shrinker_vk_digest)
135       8   proof_len (exact remaining length)
143      ..   proof bytes
```

Envelopes written before `key_policy` existed are refused.

## Benchmarking

```bash
(cd MultiStark && lake build stark-export wide_export)
MultiStark/.lake/build/bin/stark-export export-trace .lake/aiur/compress-wrap.ixa --compress-wrap
MultiStark/.lake/build/bin/stark-export export-trace .lake/aiur/stark-shrink.ixa --stark-shrink

export IX_WIDE_EXPORT=$PWD/MultiStark/.lake/build/bin/wide_export
export IX_WIDE_EXPORT_CACHE=$PWD/.lake/aiur/wide-export-cache
export IX_COMPRESS_WRAP_ARTIFACT=$PWD/.lake/aiur/compress-wrap.ixa
export IX_STARK_SHRINK_ARTIFACT=$PWD/.lake/aiur/stark-shrink.ixa

ix compress --stark-128-zk --dev-keys --gpu-device 0 <root>
ix verify --aggregate --dev-keys <shrunk-addr>
```
