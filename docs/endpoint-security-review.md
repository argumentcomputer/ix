# Endpoint security review: trusted setups, the transparent regime, and open gaps

Status: research note for review, 2026-11-25 to 2026-11-30, checked against
`jcb/ixcc` at `fea122372`. It complements `docs/stark-parameters.md`, which
remains the reference for parameters and per-endpoint derivations.

The note has three parts:

1. The two KZG ceremonies and their exposure to Cheon's attack
   ([Background](#background-what-the-attack-does) to
   [Mitigations](#mitigations)).
2. [Dropping the trusted setup](#the-transparent-regime): what a transparent
   endpoint can offer and what it costs.
3. [Other findings on `jcb/ixcc`](#other-findings-on-jcbixcc), including what
   still separates the transparent endpoint from a machine-checked 128-bit
   claim.

Figures are marked where they are estimates or come from sources that were not
independently re-checked. Material dated after mid-2026 was gathered by web
research on 2026-11-25 and is cited in [Sources](#sources).

Classical byte-ROM levels count bits of hashing work, including transcript payload words.
Counting oracle queries instead gives about 111.5 bits for one inner proof at
2^16 shards and 122.4–123.8 bits for Endpoint 1, depending on the preset.
Post-quantum levels count quantum queries to the typed ideal sponge.
A single verifier call for an aggregate or compact proof covers its circuit
statement. Deriving the root claim requires separate recursion hypotheses.
The eight-hop explicit-chain bounds (~60.0 bits full cap, ~62.5 bits under
the tighter caps) require all proofs to be output and checked. Extraction
from a single narrow outer proof assumes local `ChildKnowledge` and incurs
the additional extractor error.

The default full-cap bound is about 61.5–61.7 bits per proof.
`ix verify --qrom64` accepts only direct, nonrecursive batches meeting the
key shape, 4,096-shard limit, weighted row budget and 2^23 active and
preprocessed height caps. The compiled key has 275 circuits and passes
the updated key-shape test. The tighter theorem still requires the other
checks on each proof. The flag refuses aggregate and compact proofs.

The honest-verifier zero-knowledge result uses fixed challenges and the
Lean-model prover. The Rust prover derives salts with keyed BLAKE3 from
a 32-byte seed and has no proved hiding guarantee.

## Summary

- **Security level of each endpoint, taking the minimum over its components (updated for Release `0.5.0` pinned Protocol `v6` / `v6-zk`, CertiFRI `d2ea2677`):**

  | Endpoint | Classical level (bits of hashing work) | Post-Quantum (QROM, quantum oracle queries) | Limited by |
  |---|---|---|---|
  | Transparent Native STARK (`--stark`, pinned `v6`, default `ULTRA_COMPACT_400KB_ZK` + 1-hop `compiled-trace-v1`, 1–8 hops) | **124 bits** byte-ROM on outer circuit (`OuterCompact.outerAcceptsStrict`, `outerVerify_sound`; `127.71b` ideal-sponge hash ceiling); **123 bits** constructive 1–8-hop E2E under `ChildKnowledgeAfter` | **~61.5 bits** unconditional full-cap / **64.0 bits under separate shape and height gates** (`≤ 2^23` concrete single-proof), **~60.0 bits / ~62.5 bits** (8-hop explicit-chain union) ideal-sponge standard-QRO (`Ix.Cert.Security.SecurityAudit`, `CompiledIxVMOuterQrom`, `CompiledIxVMFullQrom`; **no unconditional quantum extractor for hidden inner proofs**) | 256-bit digest (classical); full-cap field-balance `ε_rbr ≤ (3/4)/2^128` over `Fp^3` + ideal-sponge QRO (PQ; ~85b BHT on BLAKE3-256) |
  | Hiding Native STARK (`--stark-zk`, `v6-zk`, 1–8 hops) | **123.7 bits** / **123 bits** byte-ROM on outer circuit (`OuterCompact.outerVerify_zk_sound_*`, composed constructively across 1–8-hop E2E under `ChildKnowledgeAfter`); Lean-model ROM HVZK (no hiding proof on Rust prover) | **~61.5b** full-cap (`outerCompactZk_outerZkKeyCheck{,PinnedVk}_stdQro*`) and **64.0b** (`≤ 2^21/23/18`, `stdQro64_verifySingleMultiZk_*`) ideal-sponge standard-QRO on the **1-shard outer compact verifier** (multi-shard `v6-zk` rejected; explicit-witness `CompiledIxVMShippedOuterQrom`, no unconditional quantum extractor for hidden inner proofs) | 256-bit digest + hiding PCS bounds (classical); 1-shard ideal-sponge QRO (PQ) |
  | BLS12-381 KZG (`ix legacy`) | about 113.4 bits | **0 bits** (Shor) | Cheon's attack on the Filecoin `challenge_19` setup |
  | BN254 KZG (`ix legacy`) | about 100 bits | **0 bits** (Shor) | field sieve (exTNFS) on the pairing target group |

- **Recommendation.** Make the native STARK endpoint the basis of the 128-bit
  claim and of the end-to-end formal argument. Label the two KZG endpoints as
  optional small-proof paths at about 113 and about 100 bits. No transparent
  curve-based or lattice-based scheme is a better choice today.
- The transparent endpoint costs proof size (about 361 to 405 KiB against about
  2 KB) and, on Ethereum, an estimated 5 to 10 million gas against 285,614.
- The main remaining mathematical gap for a machine-checked 128-bit claim on
  that endpoint is lookup balance in the Johnson regime (see
  [Remaining gaps](#remaining-gaps-for-a-machine-checked-128-bit-claim)).
- Both setups Ix uses are exposed to Cheon's attack to almost the same degree:
  about 113.5 bits for Aztec Ignition (BN254) and about 113.4 bits for
  Filecoin phase 1 (BLS12-381).
- Neither is attackable in practice. The exposure is a property of any
  powers-of-tau output of this size, not a flaw in how either ceremony was run.
- `docs/stark-parameters.md` should be corrected in one place (see
  [Corrections](#corrections-to-docsstark-parametersmd)). The correction does
  not change a conclusion.
- Because the two setups are equal on Cheon, the whole advantage of BLS12-381
  over BN254 is the field-sieve term. Counting Cheon, moving from BN254 to
  BLS12-381 raises the curve-side level from about 100 bits to about 113 bits,
  not to 126.
- Ix's Filecoin import authenticates the file but does not verify the ceremony's
  contribution chain. That is worth closing if BLS12-381 becomes the default.

## Background: what the attack does

A KZG setup picks a secret `τ` and publishes the curve points for
`τ, τ², …, τ^D`. Anyone who learns `τ` can open any commitment to any value and
so forge any proof.

The "one honest participant" property guarantees that nobody knows `τ` from
having generated it. It says nothing about computing `τ` from the published
points, which is a discrete-log problem anyone can attempt.

Recovering `τ` from one point costs about `√r` group operations, where `r` is
the group order (about 2^127 for both curves). Cheon (2006) showed that the
higher powers make it cheaper: if `d` divides `r − 1` and the point for `τ^d` is
published, the cost drops to about `√(r/d) + √d`. In bits:

    security ≈ ½ · (log₂ r − log₂ d)

SNARK curves are chosen so that `r − 1` is divisible by a large power of two,
because fast polynomial arithmetic needs it. That same property gives the
attacker a convenient `d`.

The attacker may use any published power, so using a shorter prefix of the
setup in Ix does not reduce the exposure.

## Exposure of each setup

### Factorizations

Computed with GNU `factor`:

    BN254      r − 1 = 2^28 · 3^2 · 13 · 29 · 983 · 11003 · 237073 · 405928799
                       · 1670836401704629 · 13818364434197438864469338081
    BN254      r + 1 = 2 · 7 · 19 · 37 · 179 · 269 · 613 · 31567 · 346501
                       · 6076493 · 6248149 · 72844297 · 31413782312933
                       · 79287328374952431757
    BLS12-381  r − 1 = 2^32 · 3 · 11 · 19 · 10177 · 125527 · 859267 · 906349^2
                       · 2508409 · 2529403 · 52437899 · 254760293^2

`r + 1` for BLS12-381 did not factor within the 60-second limit and is not
analysed here.

### Usable divisors

| | Aztec Ignition (BN254) | Filecoin phase 1 (BLS12-381) |
|---|---|---|
| Published G1 powers | 100,800,000 points, exponents `0..=100,799,999` | exponents `0..=2^28 − 2` |
| Source for the size | `MAX_POINTS` in `crates/proof-compression/src/kzg/srs/gnark.rs`; ignition-verification README | `FILECOIN_PUBLIC_MAX_DEGREE` in `crates/proof-compression/src/kzg/srs/filecoin.rs`; perpetualpowersoftau README |
| Largest divisor of `r − 1` found | `3 · 2^25 = 100,663,296` | `2^6 · 3 · 11 · 125527 = 265,113,024` |
| `log₂ d` | 26.585 | 27.982 |
| `log₂ r` | 253.60 | 254.86 |
| Security against Cheon | about 113.5 bits | about 113.4 bits |
| Other limiting attack | field sieve (exTNFS), about 100 bits | field sieve (exTNFS), about 126 bits |

The divisors were found by hand, not by exhaustive search. That does not matter
for the result: even a divisor equal to the largest published exponent would
change either figure by less than 0.01 bits.

The variant of the attack that uses divisors of `r + 1` needs powers up to
`2d`, which halves the usable `d`. For BN254 that gives at best about 114 bits,
so it is no better than the `r − 1` variant.

### Practical feasibility

About 2^113 group operations is far out of reach. As recalled, not re-checked
for this note: the largest public elliptic-curve discrete-log computations have
solved curves of roughly 112 to 117 bits, which is about 2^56 to 2^58
operations. The basic form of Cheon's attack also needs storage on the order of
`√(r/d)` points. Lower-memory variants are believed to exist at similar time
cost; this was not checked.

No report of either ceremony being attacked this way was found.

## Corrections to `docs/stark-parameters.md`

1. **BN254 Cheon figure.** The endpoint comparison table and the Endpoint 3
   section state about 112.8 bits, computed as `½(253.60 − 28)` for "2^28
   Ignition powers". Ignition published 100.8 million points (about 2^26.6), so
   2^28 is not an available divisor. The figure should be about 113.5 bits,
   using `d = 3 · 2^25`. The same sections describe the Ignition setup as
   `2^28`; that is the two-adicity of the BN254 scalar field, not the size of
   the ceremony.
2. **BLS12-381 Cheon figure: already correct on `jcb/ixcc`.** The table there
   states about 113.44 bits with the maximal divisor
   `2^6 · 3 · 11 · 125527`, matching this note. Older branches state 113.6 to
   113.9 bits from `d = 2^27` or `3 · 2^26`.

BN254 remains limited by the field sieve at about 100 bits, so the first
correction does not change its headline level. Both corrections, and the
BLS12-381 headline in the CLI help and `docs/aiur-bls12-381-migration.md`,
have been applied.

## The ceremonies compared

| | Aztec Ignition | Filecoin phase 1 |
|---|---|---|
| Curve | BN254 | BLS12-381 |
| Size | 100.8 million G1 points | 2^27, publishing G1 powers up to `2^28 − 2` |
| Participants | 176 | 15 response folders in the repository; 19 rows in its participant table |
| Dates | 25 Oct 2019 to 2 Jan 2020 | not stated on the pages read |
| Software | Aztec's own setup tooling | the `powersoftau` code of the Zcash lineage (`compute_constrained`) |
| Final randomness beacon | not stated on the pages read | none; Filecoin's attestation page says it deliberately did not use one |
| Published verification | each participant's signature over the SHA-256 of their transcript; pairing checks on the transcript | per-contribution attestations in the ceremony repository |
| Output Ix uses | gnark-format Ignition SRS | `challenge_19`, the output after the final (Golem) contribution |

Two differences matter for the trust assumption, independently of Cheon:

- **Participant count.** Both rely on at least one honest contributor. Ignition
  has roughly ten times as many. Filecoin's list does include independent
  organisations (Aztec, QEDIT, Loopring, SECBIT, Golem among them).
- **No beacon on Filecoin.** A final beacon prevents the last contributor from
  biasing the output. Filecoin's attestation page gives its reasoning for
  omitting one. As recalled, later analysis supports ceremonies without a
  beacon; that was not re-checked for this note.

## Gap in Ix's Filecoin import

`crates/proof-compression/src/kzg/srs/filecoin.rs` authenticates
`challenge_19` against the published BLAKE2b-512 digest and checks canonical
coordinates, curve and subgroup membership, and the power progression of the
retained G1 prefix against the G2 anchors. Its module documentation says it
"does not repeat the ceremony transcript".

So Ix trusts that `challenge_19` is the product of the listed contributions. It
does not check each contribution's proof of knowledge or the chain between
responses.

Proposed follow-up, if BLS12-381 becomes the default pairing curve:

1. Verify the contribution chain once with the ceremony's own verifier, or cite
   an independent verification.
2. Record the result and how to reproduce it alongside the digest pin.

## Mitigations

### BN254: nothing to mitigate

The field sieve limits BN254 to about 100 bits, below the Cheon figure of
113.5. Removing the Cheon exposure entirely would not change BN254's level.

### BLS12-381: the loss is set by the stage size

The loss is `½ · log₂ N` bits, where `N` is the number of powers published
under the secret Ix relies on. As recalled, Boneh and Boyen's generic-group
bound for q-SDH is `Ω(√(r/N))`, which Cheon's attack meets. So on a fixed curve
the only lever is `N`, and each bit gained costs a fourfold reduction in `N`.

| Powers published | BLS12-381 level against Cheon |
|---|---|
| 2^28 (Filecoin as published) | about 113.4 bits |
| 2^27 | about 113.9 bits |
| 2^25 (Ix's terminal stage) | about 114.9 bits |
| 2^24 (Ix's first KZG stage partition) | about 115.4 bits |
| 2^20 | about 117.4 bits |
| 2^16 | about 119.4 bits |
| about 7 | about 126 bits, the field-sieve ceiling |

Three ways to lower `N`, none of which reaches 120 bits:

1. **Add a fresh contribution and publish a truncated setup.** A new
   contribution on top of `challenge_19` gives a new secret `τ' = τ · s`. If
   only the powers Ix needs are published for `τ'`, an attacker has no higher
   powers of `τ'` to use, and recovering the old `τ` does not help without `s`.
   Gain: about 0.5 to 1.5 bits, depending on whether Ix needs 2^27 or 2^25
   powers. If the new contribution is dishonest the level falls back to the
   original 113.4 bits, so this is never worse. It costs the use of a setup
   that others have already verified.
2. **Shrink the KZG stages.** The first KZG stage is large because it verifies
   a Goldilocks FRI proof in a foreign field. Fewer FRI queries in the wrap
   stage would reduce it, but a 16-fold reduction buys only 2 bits.
3. **Commit in chunks.** Splitting each polynomial into pieces of lower degree
   reduces `N` at the cost of proportionally more commitments and openings.
   Same exchange rate.

### What does reach 128 bits

- The STARK-only endpoint, which has no setup and no pairing.
- A pairing curve with a group order near 2^281 or larger, so that the loss
  from 2^25 powers still leaves 128 bits. No such curve has an Ethereum
  precompile.

### What cannot be changed

The exposure of the existing secrets cannot be reduced. The transcripts are
public, so every published power is available to an attacker regardless of how
many Ix loads.

## The transparent regime

A transparent endpoint has no secret setup, so neither Cheon's attack nor the
one-honest-participant assumption applies. Three families exist.

### Options

| Regime | Classical bits | Proof size | Verifier | Ethereum |
|---|---|---|---|---|
| Hash-only, Ix today (FRI, rate 1/16, 58 queries, 28 bits of grinding) | 127.7, limited by the 256-bit digest | about 361 KiB (405 KiB with zero knowledge) | about 4 ms on CPU | not built; needs a Keccak final stage |
| Hash-only, peer frontier (STIR or WHIR, lower rate, narrower final circuit) | same | 200 to 300 KiB (soundcalc estimates) | milliseconds | 5 to 10 million gas (estimate) |
| Inner-product argument on a non-pairing curve | about 126 to 127 (Pollard rho) | 2 to 5 KB | one multi-scalar multiplication the size of the last circuit; seconds at 2^24 | impractical |
| Dory | at most about 126 on BLS12-381, about 100 on BN254 | tens of KB | logarithmic | no precompile for target-group arithmetic |
| Lattice schemes (Akita, Hachi, Greyhound) | parameters not published | 53 to 68 KB | sublinear | none |
| KZG on BLS12-381, for reference | about 113.4 | about 2 KB | milliseconds | 285,614 gas (measured on the BN254 PLONK) |

Why the middle three are not recommended:

- **Inner-product arguments** remove the setup and the pairing, and reach about
  127 bits on a 256-bit non-pairing curve. The verifier is linear in the last
  circuit, and a 2025 lower bound suggests that cannot be avoided. No
  machine-checked soundness proof was found. Used on BLS12-381 G1 without
  pairings, the level is still capped at about 126 bits, because the pairing
  maps the discrete log into the target field.
- **Dory** removes the Cheon exposure but keeps the pairing ceiling. Its
  verifier needs target-group exponentiations, which neither the BN254 nor the
  EIP-2537 precompiles provide. The one production user (Jolt) runs it on
  BN254, at about 100 bits.
- **Lattice schemes** are post-quantum and compact, but unaudited, with no
  published concrete security parameters and no Ethereum path.

### What hash-only costs

**Proof size.** Ix's shrinker is level with the second-to-last stage of ZisK,
which soundcalc estimates at 372 KiB for nearly the same parameters
(Goldilocks cubic extension, rate 1/16, 51 queries, 27 bits of grinding). ZisK
reaches 240 KiB with one more step, using STIR at rate 1/32 over a narrower
circuit. Four systems are estimated under 300 KiB at 128-bit provable security:
ZisK (240), Venus (268), zkDTVM (200) and Pico (292); the last two mix
unique-decoding and Johnson stages. These are estimates from the Ethereum
Foundation's soundcalc tool, not measured proofs. For a single polynomial, the
WHIR paper reports 104 KiB and a 0.8 ms verifier at 2^18 and rate 1/16 in the
Johnson regime.

**Cheapest lever in Ix.** Lower the rate of the final stage only. A linear
estimate from the current 58 queries:

| Final-stage rate | Queries for 128 bits (28 bits of grinding) | Estimated proof size |
|---|---|---|
| 1/16 (today) | 58 | about 361 KiB |
| 1/32 | about 41 | about 255 KiB |
| 1/64 | about 34 | about 215 KiB |

Both lower rates need new CertiFRI theorems and a wider floor table:
`LOG_BLOWUP_RANGE` in `crates/stark-key/src/security.rs` is `1..=4`. STIR and
WHIR would go further but are not formalized in CertiFRI.

**Ethereum.**

- No 128-bit provable hash-based verifier has been measured on Ethereum. At
  100-bit provable security, measured WHIR verifiers cost 2.5 to 5.6 million gas
  for 38 to 54 KB, and a zkVM-scale proof cost 10.7 million gas for 99 KB.
- The estimate for 128 bits is 5 to 10 million gas for 60 to 150 KB, against
  285,614 for the pairing verifier. That fits under the per-transaction cap of
  2^24 gas (EIP-7825).
- BLAKE3 has no precompile and costs an estimated 0.2 to 0.4 million gas per
  Merkle path in contract code. The outermost proof would need Keccak Merkle
  trees, which adds Keccak to that endpoint's assumptions.
- The next fork's calldata floor of 64 gas per byte (EIP-7976) makes proof size
  the binding cost. An on-chain proof should stay at or under about 100 KB.
- EIP-8288 (draft) would have Ethereum verify aggregated hash-based proofs
  natively. It is aimed past the next two forks.

### Why this suits the 128-bit claim

- **Level.** The BLS12-381 endpoint ends at about 113 bits whatever is proved
  about it. The native STARK ends at 127.7.
- **Proof burden.** The hash-only argument needs FRI soundness, the STARK
  reduction, Fiat–Shamir in the random-oracle model, and recursion. The KZG
  path needs all of that plus KZG binding in the algebraic group model, the
  PLONK stages, pairing accumulation, and literature estimates for the field
  sieve that cannot be machine-checked.
- **Assumptions.** The only cryptographic assumption is the hash function.
- **Direction of the field.** The Ethereum Foundation's bar for zkEVM proofs is
  128-bit provable security, at most 300 KiB, and no trusted-setup wrappers,
  with a deadline of December 2026. "Provable" there means unique decoding or
  the Johnson regime; the up-to-capacity conjectures were disproven in
  November 2025.

### A stricter mode

For users who want margin against cryptanalytic advances over the next few
months:

1. **No curve.** Use the native STARK endpoint only.
2. **Two hash functions.** Commit with the concatenation of BLAKE3-256 and
   Keccak-256. The combination is collision-resistant if either function is. It
   also raises the digest to 512 bits, though the classical level stays near
   128 because BLAKE3's internal chaining value is 256 bits.
3. **Unique decoding only.** Size the queries so the claim does not depend on
   list-decoding bounds: 160 queries at rate 1/4 instead of 128. The shipped
   shrinker shape gives about 81 bits in this regime.

None of this is implemented. The 64-byte BLAKE2b-512 profile is a Lean
specification; no prover or verifier uses it.

## Historical findings on `jcb/ixcc` before the 0.5 fixes

### Defaults and labels

- **BN254 is the default in three places:** `Curve::default` in
  `crates/proof-compression/src/kzg/curve.rs`, `resolveCurve` in
  `Ix/Cli/CompressCmd.lean`, and `manifestCurve` in `Ix/Cli/AiurStages.lean`
  when a manifest has no `curve` field. The default endpoint is therefore the
  weakest one, at about 100 bits.
- **Aiur compression rejects BLS12-381** (`preflight` in
  `Ix/Cli/CompressCmd.lean`), and BLS12-381 has no bundled release key.
- **The BLS12-381 headline overstates.** The endpoint table in
  `docs/stark-parameters.md` gives "~126–128 bits" as the headline while its
  own Cheon row gives 113.44. The CLI help for `--bls12-381` repeats
  "~126–128b". The headline should be the minimum.
- **Stale CertiFRI revision in the docs.** `docs/stark-parameters.md` cites
  CertiFRI `e815d47` throughout; the pin at review time was `4f563b7`, which adds the
  Johnson-regime tensor STARK theorems. The doc understates what is proved.

### How the levels combine

An attacker needs to break only one component, so the level of an endpoint is
the minimum over its components. Probabilities add, which costs a fraction of a
bit when two components are close. Classical and quantum minima are separate.

Unique decoding and the Johnson bound matter only for the FRI stages. The KZG
stages rest on the curve and the setup instead.

| Shape | Unique decoding | Johnson (m = 16 estimate) |
|---|---|---|
| Default (rate 1/4, 128 queries, 20 bits) | 106.79 | 142.32 |
| Strict (rate 1/4, 160 queries, 20 bits) | 128.49 | 172.90 |
| Shrinker (rate 1/16, 58 queries, 28 bits) | 80.90 | 141.39 |

### What is machine-checked

At CertiFRI `4f563b7`, over the cubic extension with 32-byte BLAKE3:

- tensor-batched opening soundness with no proximity hypothesis, for shapes
  with `kCol + kOpen ≤ 32` and `logMaxHeight ≤ 32`;
- 2-, 4- and 8-ary folding;
- STARK soundness up to the unique-decoding radius, including lookup balance;
- Johnson-regime STARK soundness at the shipped profiles
  (`compact400KBBalanced`, `ultraCompact400KBZk`, and the rate-1/4 default),
  with error `(3/4)/2^128` per round plus a collision term `3N²/(2·2^256)`.

In Ix, the Lean verifier model is proved to refine CertiFRI's tensor batch
verifier under two explicit residual hypotheses, C1 (`shapeOk`) and C6 (the
opening check) (`Ix/Cert/MultiStark/VerifierRefinement`).

### Scope of the release 0.5 results

Release `0.5.0` (`CertiFRI` `d2ea2677`, **121-root** `Ix/Cert/Security/{SecurityAudit,GuardedField,GuardedCounts,GuardedArity,GuardedPerChannel,ClosureManifest}.lean` [`11,374` constants, `47197fbc...`], **466-root** `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMClosureManifest.lean` [`59,789` constants, `55bc3105...`], `Ix/Cert/MultiStark/OuterCompact.lean`, and `Ix/Cert/MultiStark/PinnedProductionVerifier.lean`) has the following results and limitations for Protocol `v6` + Stage-1 pinning and Endpoint 1 (`--stark` / `--stark-zk`):

1. **Inner multi-shard LogUp.** Stage-1 pinning gives field balance at `ε_rbr ≤ (3/4)/2^128` (`θ = 569/1024`, `L = 5`). Linked programs use the checked lookup-row budget to recover integer memo counts. Fixed-trace batches passing the full `verifyBatchBytesPinnedWithLogDeg23` shape, degree, shard and row checks get `ε_rbr ≤ (3/4)/2^133` (`θ = 553/1024`, `L = 7`) via `guardedField_soundness_133`. Compact EP1 uses an unpinned single shard at `ε_rbr ≤ (3/4)/2^128` for all presets (compact default, balanced and fast).
2. **Shape bounds.** The numerical ceilings in `Ix/Cert/Security/SecurityAudit.lean` apply to systems meeting the stated bounds. Both pinned compiled keys fail the generic integer-balance check. Run [CheckPinnedProfile.sh](../Scripts/CheckPinnedProfile.sh) to reproduce the distinction.
3. **Endpoint 1.** Strict outer verification checks fixed-table activity and public claims. The transparent and hiding verifier results cover about 124 and 123.7 bits of classical hashing work respectively under their key and fixed-root assumptions. The six published shrinker keys cover one-hop `compiled-trace-v1` proofs. The separate narrow-circuit refinements do not instantiate a shipped tiling ladder. Establishing an aggregate's root claim still requires the corresponding witness tree or extraction premises, child knowledge, and the compiled leaf simulation.
4. **Pure Lean verification.** With `--ixvm-vk` or `--aggr-vk`, Lean decides batch verification. The caller supplies the key and this path omits the program's fixed-trace check. The [Route D checker](../IxCC/docs/ep1-bridge.md) covers the separate balanced EP1 ELF under external key and claim checks.
5. **Single-verifier ideal-sponge post-quantum standard-QRO soundness is machine-checked** (Zhandry compressed oracle + standard-QRO equivalence, zero custom axioms, in quantum oracle queries): `~61.5b` full-cap (`Pinned.keyOk` / `OuterCompact.outer{,Zk}KeyCheck{,PinnedVk}`) and `64.0b` (`≤ 2^23` concrete inner/EP1; `≤ 2^21/23/18` 1-shard hiding outer compact) single-proof in `Ix.Cert.Security.SecurityAudit`, plus ~60.0b/62.5b 8-hop explicit-chain union / 4-circuit `Frontend+IxVM+Aggr+EP1` / zero-loss `ShardedTopo` transparent QRO in `CompiledIxVMOuterQrom` and `CompiledIxVMFullQrom` (**Single-outer QRO composition for narrow recursion assumes local `ChildKnowledge`**).
6. **Remaining honest scope boundaries:** 32-byte `BLAKE3-256` is hash-limited at `127.71b` classical hashing work (never `128.0b`) and `~84–85b` BHT QROM (`Goldilocks^3` `< 100b` QROM); QROM theorems hold in the concrete finite ideal-sponge + Merkle standard QRO under pre-adversary honest classical keygen (not yet lifted to multi-block byte-level BLAKE3 QROM), with explicit-witness multi-hop/multi-circuit extraction (no unconditional quantum extractor for hidden inner proofs); classical ROM recursion rests on `ChildKnowledgeAfter`; hiding `--stark-zk` ROM HVZK is proved on CertiFRI's Lean model only (no hiding proof on the Rust prover), and multi-circuit QRO composition is transparent-only; legacy pairing Endpoints 2 & 3 (`0b` PQ, `~113.4b` / `~100b` classical) are grouped under `ix legacy` and refused without `--allow-legacy`; Rust provers/verifiers, the 31 hand-bound chip specs, and Solidity verifiers remain differential/CI-tested rather than extracted from Lean.

### Remaining gaps (historical `jcb/ixcc` baseline before Release `0.5`)

In order of importance, from CertiFRI's `TODO.md` and Ix's own docs:

1. **Lookup balance in the Johnson regime is not proved.** The Johnson
   theorems conclude constraint satisfaction only. Balance is proved up to
   unique decoding, where the shipped shrinker shape gives about 81 bits.
   CertiFRI lists the single-circuit, single-shard case (the shrinker) as a
   feasible next step.
2. **System-size hypotheses are unchecked.** The Johnson instances assume
   bounds on `L · constraintBound` and `L · zetaBound + cosetBound` that are
   not verified for IxVM or the shrinker.
3. **Ix states no shrinker soundness theorem.** The former schemas
   `starkShrinker_v6_sound_128` and `starkShrinker_v6zk_sound_128` assumed
   round-by-round soundness and extraction and a 64-byte digest, could not be
   instantiated at the shipped shrinker, and are removed. The aggregation
   theorem (`monolithic_aggrTree_rom_sound`) has that schematic form.
4. **The Rust verifier is not the Lean verifier.** The two are connected by
   tests. There is no decoder for the production proof format, and
   `validate_preamble` is not modelled.
5. **Byte-level primitives are idealised.** The hashers and the challenger are
   modelled as oracles on field elements; the byte encodings and the
   rejection-sampling challenger are not proved close to the model. The keyed
   `derive_key` BLAKE3 modes are tested against vectors, not proved equal to a
   specification.
6. **No theorem considers a quantum adversary.**

## Formal status of the pairing endpoints

This section records what the Lean development proves about the pairing
endpoints, and which assumptions remain. Every assumption is a named `Prop`
taken as a hypothesis; there are no axioms.

### Probability model

`Ix/Cert/Crypto/Extraction.lean` fixes the experiment: a finite sample space
whose points fix the setup trapdoor, with the uniform distribution. An
adversary sees only the published setup.

Every verifier in the chain evaluates a concrete hash: the native terminal runs
SHA-256, and each stage program runs BLAKE3 (`KzgWire.blake3Hash`,
`Blake3.Pure`) inside the next stage's circuit. An adversary that evaluates the
concrete hash itself makes no oracle queries, so an error indexed by a number of
oracle queries is refuted for it. The assumptions about these verifiers are
therefore stated as `KnowledgeSoundAgainst K 𝒜 ε`: for an abstract adversary
class `𝒜` (read: a running-time bound, which is not definable for Lean
functions) and a fixed error `ε`, every algebraic adversary in `𝒜` (it outputs
each group element with its coefficients over the setup) has an extractor that
fails on an accepted proof with probability at most `ε`. These are heuristic
assumptions about the concrete-hash verifiers, not consequences of an idealised
model. The random-oracle form `KnowledgeSound K Budget ε`, indexed by time and
queries, is kept for a native verifier whose hash is the oracle of the sample
point; nothing in the chain uses it.

Each such assumption has a non-vacuity and a refutability lemma: it holds with
error `1` for every class and with error `0` for its honest provers, and with
the class of all adversaries and an error below `1` it fails as soon as one
accepted proof without a witness exists (`not_knowledgeSoundAgainst_alwaysAccept`
for the never-reject verifier; `IxCCAiur/IxCCAiur/Compression/ChainModels.lean` for each
chain assumption). `Blake3CollisionResistant` with the class of all adversaries
is false outright, because a collision exists
(`ChainAudit.not_blake3CollisionResistant_all`).

### The terminal the code ships

The native terminal proves `CompressFinalNarrow::verify_v1` (the default) or
`CompressFinal::verify_v1`. It refuses deferred outputs and both accumulator
entries. The PLONK statement is the two little-endian 128-bit halves of the
32-byte statement digest `S`.

`Ix/Cert/AiurCompression/TerminalRelation.lean` models this contract:

- `terminalPublicLimbs` is the Rust split `derive_l3_public_limbs`. It is proved
  equal to the limb packing the stage programs use and to
  `StatementPolicy.terminalLimbs`.
- It is proved injective.
- `aiur_scs_terminal_binds_statement` proves that a satisfying assignment
  carries the limbs of `S` on wires 0 and 1.

The deferred-output model (`aiur_scs_outer_sound`) is kept only because older
modules still use it. It does not describe the shipped code.

### Named assumptions

| Assumption | Where | Extracts | Model |
|---|---|---|---|
| `PlonkBsb22KnowledgeSound` | `TerminalRelation.lean` | a wire assignment satisfying the pinned SCS on `terminalPublics S` | heuristic assumption about the native verifier with its concrete SHA-256, against an adversary class `𝒜` with error `ε`; AGM over the BN254 setup of the terminal's degree; setup with at least one honest contributor |
| `QDlogHard` | `Ix/Cert/Crypto/KzgAgm.lean` | nothing; this is the hardness of finding `τ` from the published setup | `q`-DLOG for the setup degree |
| `OptimalAteBilinearBN254`, `OptimalAteBilinearBLS12381` | `IxCCAiur/IxCCAiur/Compression/PairingBilinear.lean` | nothing; see below | bilinearity of the executable reduced optimal Ate map in the `G1` argument, and the nonvanishing of its Miller value |
| `HonestAnchors` | `IxCCAiur/IxCCAiur/Compression/ShplonkAgm.lean` | nothing; see below | `e(P, [τ]₂) = e(P, [1]₂)^τ` and `e(G, [1]₂) ≠ 1` for the pinned anchors |

The two pairing residuals need the divisor of the Miller function and Weil
reciprocity, which are not in Mathlib.

### Proved

**KZG evaluation binding in the AGM** (`kzg_agm_binding`,
`kzg_agm_binding_prob`, `kzg_agm_binding_qdlog`):

- Suppose the verifier accepts an algebraic opening that disagrees with the
  extracted polynomial.
- Then `τ` is a root of a nonzero polynomial of degree at most `D + 1`.
- An explicit root-finding reduction then outputs `τ`.
- The batched form used by SHPLONK is `kzg_agm_linear_extract`.

**Packed-SHPLONK extraction** (`ShplonkCurve.shplonkPolyOf_root`, curve-generic,
instantiated for BN254 and BLS12-381): the terms of the deferred pair of an
accepted `verifyPacked` run are computed from the key, proof and claims
(`ShplonkTerms.verifyPackedTerms`, `verifyPacked_terms_sound`); with honest
anchors and algebraic representations, `τ` is a root of the resulting SHPLONK
polynomial. Either that polynomial is nonzero (`rootReduction_correct`: the
reduction outputs `τ`, a `q`-DLOG solution) or the SHPLONK opening is an exact
polynomial identity among the extracted polynomials. The step from that identity to the claimed evaluations and the
circuit witness is not proved.

**Pairing arithmetic** (`millerLoop2_factor`, `millerLoop2Binary_factor`):

- The joint two-pair Miller loop is the product of two single-pair loops. This
  covers the negative-seed conjugation and the BN Frobenius lines.
- `ateBilinearPairing` and `ateBilinearPairingBls` are `BilinearPairing`
  instances built from the executable code. They take the residual above as a
  hypothesis.
- `pairingCheckAffineBN254_ate_product` and its BLS12-381 analogue show that an
  accepted pairing check gives `e(P₀, Q₀) · e(P₁, Q₁) = 1` for the executable
  pairing. They do not use the bilinearity residual.

**Transcript** (`IxCCAiur/IxCCAiur/Compression/PlonkTranscript.lean`):

- The Fiat–Shamir transcript is defined byte for byte.
- Each challenge input is proved injective in what it hashes, with chained
  binding up to explicit collisions.
- `beta` hashes only the raw `gamma` digest. This is sound because no prover
  message comes between them.
- The BSB22 challenge hashes only the commitment. The commitment row ties
  `L` to it, and `L` is hashed into `gamma`.
- No exploitable weakness was found.

**Reduction bias.** Reducing a 256-bit digest modulo `r` makes a challenge at
most `6r/2^256` (BN254, a factor of about 1.14) or `3r/2^256` (BLS12-381, about
1.36) times likelier than uniform. That costs at most 0.19 and 0.45 bits per
challenge.

### Endpoint statements

`Ix/Cert/AiurCompression/EndpointSecurity.lean`:

- **BN254, `bn254_terminal_endpoint_sound`.** Under the heuristic assumption
  `PlonkBsb22KnowledgeSound` for a class `𝒜` with the error estimate
  `t/2^100 + (t+1)n/r`: an algebraic adversary in `𝒜` gets the verifier to
  accept a statement `S` for which no satisfying assignment carries the limbs of
  `S` with probability at most that estimate.
- **The second term is negligible** (`bn254_terminal_sz_term_le`): it is at
  most `2^-160` for `n ≤ 2^28` gates and `t ≤ 2^64`.
- **KZG binding, `bn254_kzg_endpoint_binding` and
  `bls12381_kzg_endpoint_binding`.** These are bounded by `t'/2^100` and
  `t'/2^113` under `QDlogHard` at those levels.
- **The levels are estimates.** 100 bits comes from the field sieve and about
  113 bits from Cheon's attack (see above); they are literature figures, not
  theorems. They enter only through the error functions of the named
  assumptions.

### End-to-end run-indexed chain

`IxCCAiur/IxCCAiur/Compression/RunChain.lean` and `RunChainBls.lean` compose the shipped
`verify_v1` terminal with the stage chain down to the root aggregation
statement.

- **What the deployment verifies.** The natively verified layer is the
  terminal PLONK only (`ix verify`, `l3_verifier.rs`, `IxL3PlonkVerifier.sol`).
  Every other verification (stage 4 checking stage 3, 3 checking 2, 2 checking
  1, and the root STARK) runs inside a circuit. The theorems therefore read:
  the native terminal verifier accepts the statement digest `S` of root claims
  `c` ⇒ (except with the bound below) stage 4, 3, 2 (and 1) executions exist
  ⇒ an accepted aggregation tree whose root statement `c` binds exists.
- **What the theorems bound.** `l3_run_chain_sound_bn254`,
  `l3_run_chain_sound_bls12381` and their `_bits` forms bound the probability
  that the terminal verifier accepts while the run's chain conclusion
  (`L3RunConclusionBN254`, `L3RunConclusionBLS12381`) fails.
- **Failure events.** Every failure event is an event of the run: an extractor
  failure on a composed adversary's output, a collision among the values the
  run produced, or the run's fold challenge landing in the bad set.
- **Reduction to `q`-DLOG.** At stages 4 → 3 and 3 → 2, for BN254 and for BLS12-381, the
  AGM pairing step of the packed-SHPLONK opening reduces to `q`-DLOG. What is proved:
  the reduction `rootReduction` is a definition whose output is determined by the setup, the
  adversary's output and its representation (computable opening terms; `kzgRootFinder` is
  uniquely specified, `kzgRootFinder_unique`); it is correct (`rootReduction_correct`) and
  the extractor's failure probability is at most its success probability plus the IOP event
  (`shplonk_stage_fail_le`), with no running-time hypothesis. What is assumed: `QDlogHard`
  for the setup of each curve, and the budget statement `hRed43`/`hRed32` that the
  reductions run within `tA + tET + rc43.total (D + 1)` and
  `tA + tET + tE43 + rc32.total (D + 1)` (adversary and extractor budgets plus the
  reduction's own work). Lean has no model of running time; this is the only statement
  about it. The terms `εQ(budget43 …)`, `εQ(budget32 …)` are therefore not proved figures
  (`docs/recursion-soundness.md` §12, "The `q`-DLOG terms").
- **Heuristic assumptions**, each a `Prop` with an adversary class `𝒜`, an
  extractor class `ℰ` (`KnowledgeSoundWith`; intended reading: extractors efficient given the
  adversary) and a fixed error `ε`, about a verifier that evaluates a concrete hash:
  `PlonkBsb22KnowledgeSoundWith` / `PlonkBsb22KnowledgeSoundBls` (native terminal, SHA-256),
  `ShplonkIopKnowledgeSound` (IOP step at 4 → 3 and 3 → 2, both curves),
  `Stage21KnowledgeSound`, `RootKnowledgeSound`, `KzgBlake3CollisionResistant`,
  `Blake3CollisionResistant`, `FoldChallengeBound{BN254,BLS12381}`.
- **Closure.** Each composed adversary is defined as the top adversary followed by
  the previous crossings' extractors and a fixed post-processing (`adv43 A ET`, `adv32 A ET E43`,
  …); none picks a witness by `Classical.choice`. The closure hypotheses
  (`ChainClosureBN254`, `ChainClosureBLS12381`) ask that the composition with extractors *of the
  classes* lies in the next class, never with every function: with every function the
  hypotheses are contradictory below error `1` (`ChainModels.not_closure_all_extractors_43_bn254`).
  Consistency: with every class `fun _ => True` and `ε = 1` all hypotheses hold
  (`bn254_chain_assumptions_consistent`, `bls12381_chain_assumptions_consistent`); with honest
  extractor classes every assumption holds with `ε = 0` for the class of adversaries whose run is
  honest (`bn254_chain_assumptions_honest`, `bls12381_chain_assumptions_honest`). These classes
  contain no cheating adversary; that the intended class of real adversaries satisfies the
  assumptions is the heuristic.
- **Open compiler bridges**, separate from the cryptographic assumptions:
  `CompilerBridgesBN254.terminalToStage4` and
  `CompilerBridgesBLS12381.terminalToStage4` (correctness of the PLONK export
  of the stage-4 program, and the readout `dec4` of stage 4's key and input
  bytes from the export's wires).

The `_bits` theorems state

| Endpoint | Bound (`_bits`) |
|---|---|
| BN254 | `(budget43 tA tET rc43 D + budget32 tA tET tE43 rc32 D)/2^100 + (εT + εI43 + εI32 + ε21 + εR) + (εK + εB + εF)` |
| BLS12-381 | `(budget43 tA tET rc43 D + budget32 tA tET tE43 rc32 D)/2^113 + (εT + εI43 + εI32 + ε21 + εR) + (εK + εB + εF)` (`l3_run_chain_sound_bls12381_bits`; the pipeline theorem has no `_bits` form for BLS12-381) |

Per term:

| Term | Proved (model) | Assumed heuristic level |
|---|---|---|
| `εQ(budget43 …)`, `εQ(budget32 …)`: KZG/SHPLONK pairing step at stages 4 → 3, 3 → 2 | AGM: reduction to `q`-DLOG and its correctness proved, both curves | `q`-DLOG hardness (`QDlogHard`; estimate `t/2^100` BN254, `t/2^113` BLS12-381) and the budget statement `hRed43`, `hRed32` |
| `εT`: native terminal PLONK | — | `t/2^100` (BN254), `t/2^113` (BLS12-381) |
| `εI43`, `εI32`: SHPLONK IOP step, in-circuit | — | `(t+1)·d/r` |
| `ε21`: stage-2 STARK verification of stage 1, in-circuit (two-layer policy) | — | the CertiFRI single-proof figure, `(3/4)·t/2^128 + (3/2)·t²/2^256` (about 127.3 bits at 32-byte BLAKE3) |
| `εR`: root STARK verification, in-circuit | — | as `ε21` |
| `εL`: IxVM children accepted by the root circuit's own child check (`ixvm_pipeline_consumer_sound_*` only) | — | none stated: CertiFRI's `5t/2^128` is the figure for a natively verified proof; for the circuit's check it is an estimate only if keyed BLAKE3 behaves as the oracle and the checks the circuit does not make are irrelevant to soundness (argued, not proved; `docs/recursion-soundness.md` §12) |
| `εK`, `εB`: BLAKE3 collisions (in-circuit and pure) | — | `t²/2^256` each |
| `εF`: fold challenge | — | `t/r` |

Here `t` is the adversary's running time, `d` the constraint degree times the
domain size and `r` the scalar-field order. The heuristic column gives the
value each `ε` would have if the concrete hash behaved as the idealisation; each
entry is a heuristic estimate, not a theorem. The 100- and 113-bit levels in
both columns are cryptanalytic estimates (field sieve for BN254, Cheon's attack
for BLS12-381).

What this means:

- CertiFRI's random-oracle theorem covers only a natively verified proof. No
  STARK proof in this chain is natively verified.
- Nothing proved crosses an in-circuit verification. The `q`-DLOG terms of the
  SHPLONK pairing steps (both curves) rest on a proved reduction plus two
  assumptions, `q`-DLOG hardness and the budget statement; no term of the wrapped bound is a proved figure.
- The truth of the root statement comes only from `RootKnowledgeSound`, and in
  the two-layer policy also from `Stage21KnowledgeSound`.

**Down to the IxVM leaves.**
`IxCCAiur/IxCCAiur/Compression/PipelineConsumer.lean` composes the chain up to the root
(`l3_run_chain_to_root_sound_*`) with the root step that exposes the
aggregation children (`RootChildrenKnowledgeSound`) and the recursive-composition
assumption for the IxVM children (`KnowledgeSoundAgainst (ksLeaf … (ChildAcceptedInCircuit dV dA))`,
`Ix/Cert/Aggr/RecursionChain.lean`: children accepted by the circuit's own check have true
statements, base-field statement and runtime facts, except with probability `εL`). `ixvm_pipeline_consumer_sound_bn254`
(`_bits`) and `ixvm_pipeline_consumer_sound_bls12381` bound the probability that
the native terminal verifier accepts while a stage conclusion fails, the root
relation fails, or some IxVM child under the extracted root fails its consumer
statement, by the bounds of the table above plus one more heuristic term `εL`
(IxVM children, in-circuit; no figure is stated, see the table). The root error `εR` is counted once. No CertiFRI
random-oracle term appears: CertiFRI's root theorem applies only where the
aggregation root STARK is verified natively (`ix verify` on the root,
`ix_aggregation_consumer_sound_pcd_tight`). The hypothesis classification,
controls and the comparison of the two deployments are in
`docs/recursion-soundness.md` §12.

**Hypotheses that are neither enforced by a verifier nor evaluated on a real
fixture:**

- the manifest pin (`ManifestPinned`; only a toy manifest inhabits it);
- the compiler bridges `CompilerBridgesBN254`, `CompilerBridgesBLS12381`;
- the adversary and extractor classes and their closure, and the `q`-DLOG
  budget statement `hRed43`, `hRed32` (both curves);
- `ClaimsBindingPinned` (root claims bytes and aggregation statements determine each other);
- the AGM representation hypotheses;
- `HonestAnchors`, `HonestAnchorsBls` (setup honesty);
- the heuristic assumptions above and `QDlogHard`.

The verifier enforces the statement digest and its limbs, the SHA-256 pin of
the verifying key, and the anchor bytes.

**Superseded deterministic chains.** `EndToEndChain.l3_loweredStark_chain_sound_bn254`
and `Ix.Cert.AiurCompression.aiur_compression_l3_bn254_sound` take hypothesis
bundles (`L3LoweredStarkChainBN254`, `Bn254AiurCompressionTcbGaps`) with fields
stating that every accepted stage proof has a witness. Those fields are false
for any argument that is computationally sound but not perfectly knowledge
sound (`ChainAudit.perfectExtraction_false_of_computationally_sound`). Both
theorems are kept as statements about toy models only and are no longer
headline theorems, audit roots or manifest roots.

### Finding: vacuous escape clauses

`L3IxccCompiledEscapeBN254` and `L3IxccCompiledEscapeBLS12381`
(`IxCCAiur/IxCCAiur/Compression/EndToEndChain.lean`) contain the disjunct "some BLAKE3
collision exists". A BLAKE3 collision exists by pigeonhole
(`exists_blake3Collision`). So the escape holds unconditionally, and the chain
theorems `l3_ixcc_compiled_chain_sound_*` that conclude "escape or soundness"
say nothing.

Escape clauses have to name the values the run produced, and be bounded as
events of the experiment. The binding lemmas below are stated that way:

- `CompressWrapSpec.lean`: `computeStatementDigest_injective_or_collision` and
  `compressWrapAccepted_statement_unique_or_collision` escape through
  `StatementDigestCollision k₁ c₁ k₂ c₂`, a collision among the statement
  preimages, key bytes or claims bytes of the two pairs hashed.
- `KzgPairingSpec.lean`: `blake3Hash_eq_prefix_binds` escapes through a
  collision between its two hashed inputs, and
  `computePackedKeyDigest_binds_vk_and_fixed` through a collision between
  `packedKeyDigestPreimage c cs₁ fx₁` and `packedKeyDigestPreimage c cs₂ fx₂`.
- `IxCCAiur/IxCCAiur/EvalAbi.lean`: the escape is a collision between the
  committed input constant and the input stream the accepted wrapper read
  (`EvalAbiWitnessStreams`); `evalAbi_deterministic_output` takes the streams of
  both runs and names them.
- `Ix/Cert/AiurCompression/EndToEnd.lean`: `Bn254AiurEscape` is indexed by a
  run `Bn254AiurRun acc gaps` (the stage executions extracted from the outer
  witness); `Bn254AiurRun.nonempty` shows runs exist. The theorem using it,
  `aiur_compression_l3_bn254_sound`, is superseded (see above).
- `IxCCAiur/IxCCAiur/Compression/EndToEndChain.lean`: `L3LoweredStarkEscapeBN254` is
  indexed by a run `L3LoweredStarkRunBN254 acc ch` in the same way;
  `L3LoweredStarkRunBN254.nonempty` shows runs exist. The theorem using it,
  `l3_loweredStark_chain_sound_bn254`, is superseded (see above).

## Open items

- Run soundcalc, or the reference WHIR implementation, on Ix's exact
  parameters to replace the linear size estimates above.
- Measure, not estimate, the gas of a Goldilocks hash-based verifier at 128-bit
  provable security. None was found.
- Confirm the peer proof sizes against measured proofs; the figures above are
  soundcalc estimates.
- Factor `r + 1` for BLS12-381 and confirm the `r + 1` variant is no better
  there.
- Confirm the number of G2 powers each ceremony publishes. The attack as
  described needs only G1 powers.
- Confirm whether Ignition applied a final beacon.
- Confirm the memory requirements of the best known low-memory variant.

## Sources

- [AztecProtocol/ignition-verification](https://github.com/AztecProtocol/ignition-verification)
- [AztecProtocol/Setup](https://github.com/AztecProtocol/Setup)
- [arielgabizon/perpetualpowersoftau](https://github.com/arielgabizon/perpetualpowersoftau)
- [filecoin-project/phase2-attestations](https://github.com/filecoin-project/phase2-attestations)
- [Filecoin: trusted setup complete](https://filecoin.io/blog/posts/trusted-setup-complete)
- [Cheon, "Discrete logarithm problems with auxiliary inputs", ePrint 2010/215](https://eprint.iacr.org/2010/215.pdf)

Transparent regime:

- [ethereum/soundcalc](https://github.com/ethereum/soundcalc) (per-system reports)
- [EF, "Shipping an L1 zkEVM #2: The Security Foundations"](https://blog.ethereum.org/2025/12/18/zkevm-security-foundations)
- [EF, "Realtime proving"](https://blog.ethereum.org/2025/07/10/realtime-proving)
- [WHIR, ePrint 2024/1586](https://eprint.iacr.org/2024/1586) and [STIR, ePrint 2024/390](https://eprint.iacr.org/2024/390)
- Proximity gaps: [ePrint 2025/2010](https://eprint.iacr.org/2025/2010), [2025/2046](https://eprint.iacr.org/2025/2046), [2025/2055](https://eprint.iacr.org/2025/2055), [2025/2051](https://eprint.iacr.org/2025/2051)
- [EVM verification of WHIR over a 31-bit field](https://ethresear.ch/t/evm-verification-of-whir-over-a-31-bit-field/24902) and [ethereum/sol-whir-p3](https://github.com/ethereum/sol-whir-p3)
- [EIP-7825](https://eips.ethereum.org/EIPS/eip-7825), [EIP-7623](https://eips.ethereum.org/EIPS/eip-7623), [EIP-7976](https://eips.ethereum.org/EIPS/eip-7976), [EIP-8288](https://eips.ethereum.org/EIPS/eip-8288), [EIP-2537](https://eips.ethereum.org/EIPS/eip-2537)
- [Dory, ePrint 2020/1274](https://eprint.iacr.org/2020/1274); [Akita, ePrint 2026/1983](https://eprint.iacr.org/2026/1983); [SNARK lower bounds, ePrint 2025/1698](https://eprint.iacr.org/2025/1698)
- [IETF CFRG pairing-friendly curves draft](https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-pairing-friendly-curves)
- [CertiFRI](https://github.com/argumentcomputer/CertiFRI) at `4f563b7` (`README.md`, `TODO.md`)
