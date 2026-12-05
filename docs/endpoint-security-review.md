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

## Summary

- **Security level of each endpoint, taking the minimum over its components (updated for Release `0.5` pinned Protocol `v6`):**

  | Endpoint | Classical level | Post-Quantum (QROM) | Limited by |
  |---|---|---|---|
  | Transparent Native STARK (`--stark-128`, pinned `v6`) | **≥ 127.71 bits** (certified ideal sponge + keyed byte-level) | **≥ 64 bits** (machine-checked Zhandry QROM-Q1) | 256-bit digest (classical); `ε_rbr ≤ (3/4)/2^133` over `Fp^3` (QROM) |
  | Hiding Native STARK (`--stark-128-zk`, `v6-zk`) | ~127.7 bits (ROM HVZK + Johnson constraint) | Out of Release 0.5 QROM scope | Rejected by `Profile.verifyBytesPinned` (`zk = true`) |
  | BLS12-381 KZG | about 113.4 bits | **0 bits** (Shor) | Cheon's attack on the setup |
  | BN254 KZG | about 100 bits | **0 bits** (Shor) | field sieve on the pairing target group |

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
correction does not change its headline level.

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

## Other findings on `jcb/ixcc`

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
  CertiFRI `e815d47` throughout; the pin is `4f563b7`, which adds the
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

### Release `0.5` Resolution of the Gaps Above

Release `0.5` (`ap/v6-qrom-0.5`, `CertiFRI` `14f7a315bf`, `Ix/Cert/Release05/{SecurityAudit,ClosureManifest}.lean`, and `Ix/Cert/MultiStark/PinnedVerifier.lean`) resolves gaps 1, 2, 4 (on the pure-Lean verification path), 5 (byte-level keyed RO for `Profile.verifyBytesPinned`), and 6 for **transparent Protocol `v6` + Stage-1 pinning**:

1. **Multi-shard Johnson-regime integer LogUp balance is proved** via mandatory Stage-1 pinning (`stage_1_pinning = 1`) at tightened `ε_rbr ≤ (3/4)/2^133` for both inner binary `v6` (`(2, 128, 0, 20)`, `L = 7`) and transparent EP1 `compact400KBBalanced` (`(4, 58, 0, 28)`, 8-ary, `L = 13`).
2. **Concrete system-size, degree, tensor-challenge-cap, and `< p` balance ceilings are kernel-discharged** across `ixvm-2p23` (64 & 4,096 shards), `aggr-2p22` (16 shards), `rec-2p22` (1 shard), and `ep1-v6-hop4` (1 shard, 8-ary) in `Ix/Cert/Release05/SecurityAudit.lean` (zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).
3. **Pure-Lean `ix verify` and `verify-multistark` execute `CertiFri.Stark.Profile.verifyBytesPinned` directly** (zero Mathlib, zero Rust FFI) alongside Ix's `validate_preamble` policy (`MEMSEG = 16` closure pairs, `K`-lane `2^39` weighted row bound, `stage_1_pinning = 1`, security floor).
4. **Unconditional 64-bit QROM post-quantum soundness is machine-checked** (Zhandry compressed oracle `ForgePinned ≤ ((Q+Nv)/2^64)^2` + Zhandry Lemma 5 standard-QRO equivalence `stdQro64_*`), matching/beating Ethereum LeanVM's `125b / 62b`.
5. **Remaining honest scope boundaries:** 32-byte `BLAKE3-256` is hash-limited at `127.71b` classical (never `128.0b`) and `84.0b` BHT QROM; hiding `v6-zk` (`--stark-128-zk`) and pairing Endpoints 2 & 3 (`0b` PQ) remain outside Release `0.5` PQ scope; Rust provers/verifiers remain differential/CI tested rather than extracted from Lean.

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
3. **Ix's shrinker soundness theorems are schemas.**
   `starkShrinker_v6_sound_128` and its zero-knowledge counterpart assume
   round-by-round soundness and extraction, and their profile requires a
   64-byte digest, so they cannot be instantiated at the shipped shrinker. The
   aggregation theorem (`monolithic_aggrTree_rom_sound`) has the same form.
4. **The Rust verifier is not the Lean verifier.** The two are connected by
   tests. There is no decoder for the production proof format, and
   `validate_preamble` is not modelled.
5. **Byte-level primitives are idealised.** The hashers and the challenger are
   modelled as oracles on field elements; the byte encodings and the
   rejection-sampling challenger are not proved close to the model. The keyed
   `derive_key` BLAKE3 modes are tested against vectors, not proved equal to a
   specification.
6. **No theorem considers a quantum adversary.**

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
