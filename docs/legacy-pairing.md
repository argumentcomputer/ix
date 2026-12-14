# Legacy Pairing-Based Compression Endpoints (Unsupported in Production)

> **Status: Legacy academic demonstrations — NOT supported in production.**
>
> All pairing-based compression and verification endpoints (BN254 and BLS12-381
> KZG/PLONK) are **legacy** and **not post-quantum** (`0` bits against a
> quantum adversary via Shor's algorithm). They are retained only for
> reproducibility and academic comparison, grouped under `ix legacy`, and
> refused by `ix verify` unless `--allow-legacy` is explicitly passed.
>
> **Production replacement:** Use the transparent, hash-based Endpoint 1 STARK
> shrinker (`ix compress --stark` or `ix compress --stark-zk`) and, for
> margin-sized per-theorem proofs, `ix margin` (257-byte BLAKE3 Merkle inclusion
> proofs over a curated 256-constant table bound to a shared transparent STARK).

---

## 1. Complete Inventory of Legacy & Retired Pairing Endpoints

| Endpoint / Envelope | Magic / Format | Curve | Classical Security | Post-Quantum | Production Status | CLI Entry Points |
|---|---|---|---|---|---|---|
| **Aiur L3 PLONK (BN254)** | `IXL3BN1\0` + `ix-l3-verifier-v1` | BN254 | **~100 bits** (exTNFS target-group field sieve; Cheon ~113.5 bits) | **0 bits** (Shor) | Legacy / unsupported in production; no bundled release manifest | `ix legacy run-stages`, `ix legacy compress --aiur-stages`, `ix verify --allow-legacy --ixvm-a --l3-verifier` |
| **Aiur L3 PLONK (BLS12-381)** | `IXL3BL1\0` + `ix-l3-verifier-v1` | BLS12-381 | **~113.4 bits** (limited by Cheon's attack on published `2^28 − 2` Filecoin setup powers; exTNFS ~126 bits) | **0 bits** (Shor) | Legacy / unsupported in production; no bundled release manifest | `ix legacy run-stages`, `ix legacy compress --bls12-381 --aiur-stages`, `ix verify --allow-legacy --ixvm-a --l3-verifier` |
| **Aiur CompressGL KZG** | `IXACG…` | BN254 | **~100 bits** (exTNFS) | **0 bits** (Shor) | Legacy / unsupported in production | `ix legacy aiur-key`, `ix legacy aiur-check`, `ix compress --ixvm-a --aiur-gl`, `ix verify --aggregate --allow-legacy --ixvm-a --aiur-gl` |
| **Aiur GL-to-BN Chain** | `IXAUCH…` | BN254 | **~100 bits** (exTNFS) | **0 bits** (Shor) | Legacy / unsupported in production | `ix legacy aiur-chain-key`, `ix legacy aiur-check`, `ix compress --ixvm-a --aiur-chain`, `ix verify --aggregate --allow-legacy --ixvm-a --aiur-chain` |
| **Recursive KZG (retired)** | `IXCMP…`, `IXBN…` | BN254 | ~100 bits (historical) | 0 bits | **Retired & unconditionally refused** by `ix verify` | None — re-compress with `ix compress --stark` / `--stark-zk` |
| **Groth16 wrapper (retired)** | `IXGR…` / Plonkish v2 `IXSTARK6` v2 | BN254 | ~100 bits (historical) | 0 bits | **Retired & unconditionally refused** by `ix verify` | None — re-compress with `ix compress --stark` / `--stark-zk` |

For comparison, the **supported production endpoint**:

| Endpoint / Envelope | Magic / Format | Cryptography | Classical Security | Post-Quantum (QROM) | Status |
|---|---|---|---|---|---|
| **Endpoint 1 Transparent STARK (`--stark`)** | `IXSTARK6\0` v3 (default 1-hop `compiled-trace-v1` + `ULTRA_COMPACT_400KB_ZK`; a 4-hop `lean-tiling2-v1` ladder is also pinned) | Goldilocks `Fp^3` + BLAKE3-256 + FRI (no trusted setup; verified live by `OuterCompact.outerAcceptsStrict`) | **124 bits** proved byte-ROM (bits of hashing work) on outer circuit (`OuterCompact.outerVerify_sound`; `127.71b` ideal-sponge hash ceiling); **123 bits** constructive 1–8-hop E2E under `ChildKnowledgeAfter` | **~61.5 bits** unconditional full-cap / **64.0 bits** (`≤ 2^23` concrete single-proof), **~60.0b / ~62.5b** (8-hop explicit-chain union) ideal-sponge standard-QRO in quantum oracle queries (`Ix.Cert.Security.SecurityAudit`, `CompiledIxVMOuterQrom`, `CompiledIxVMFullQrom`; no unconditional quantum extractor for hidden inner proofs; ~85b BHT collision on BLAKE3-256) | **Supported production endpoint** |
| **Endpoint 1 Hiding STARK (`--stark-zk`)** | `IXSTARK6\0` v3 (`v6-zk`; 1 hop by default, 4-hop ladder also pinned) | Goldilocks `Fp^3` + BLAKE3-256 + blinded FRI (no trusted setup; verified live by `OuterCompact.outerAcceptsStrict`) | **123.7 bits** / **123 bits** proved byte-ROM (bits of hashing work) on outer circuit (`OuterCompact.outerVerify_zk_sound_*`, composed constructively across 1–8-hop E2E under `ChildKnowledgeAfter`); Lean-model ROM HVZK in CertiFRI (`d2ea2677`, **no hiding proof on Rust prover**) | **~61.5 bits** full-cap (`outerCompactZk_outerZkKeyCheck{,PinnedVk}_stdQro*`) and **64.0 bits** (`≤ 2^21/23/18`, `stdQro64_verifySingleMultiZk_*`) ideal-sponge standard-QRO on the **1-shard outer compact verifier** (plus explicit-witness `CompiledIxVMShippedOuterQrom`; no unconditional quantum extractor for hidden inner proofs; byte-level BLAKE3 QROM is post-0.5) | **Supported transparent hiding endpoint** |

---

## 2. Security Levels & Known Cryptanalytic Ceilings

The security of an endpoint is the **minimum** across every component:

1. **BN254 (~100 bits classical, 0 bits PQ):**
   - Limited by the extended tower number field sieve (exTNFS) in the pairing target group `Fq^12` (~100 bits classical).
   - Independently exposed to Cheon's attack on the Aztec Ignition powers of tau at ~113.5 bits (`log₂ r ≈ 253.60`, largest usable divisor of `r − 1` within `100,800,000` powers is `d = 3 · 2^25`, giving `½(log₂ r − log₂ d) ≈ 113.5` bits).
   - Broken in polynomial time by a cryptographically relevant quantum computer (Shor's algorithm).

2. **BLS12-381 (~113.4 bits classical, 0 bits PQ):**
   - Although the curve's target-group field sieve (exTNFS) sits near ~126 bits, the **Filecoin Phase 1 powers-of-tau setup publishes powers up to `2^28 − 2`**.
   - Because `d = 2^6 · 3 · 11 · 125527 = 265,113,024` divides `r − 1` (`log₂ r ≈ 254.86`, `log₂ d ≈ 27.982`), Cheon's attack lowers discrete-log recovery of the setup trapdoor `τ` to **~113.4 bits** (`½(254.86 − 27.982)`).
   - Because the ceremony transcript is public, truncating the prefix loaded by Ix does **not** mitigate Cheon's attack on `τ`.
   - Broken in polynomial time by Shor's algorithm (`0` bits PQ).

3. **Formal Verification Scope of Pairing Endpoints:**
   - As documented in [EndpointSecurity.lean](../Ix/Cert/AiurCompression/EndpointSecurity.lean), the pairing chain theorems (`l3_run_chain_sound_bn254`, `l3_run_chain_sound_bls12381`, `ixvm_pipeline_consumer_sound_*`) rest on multiple unproved heuristic assumptions (`PlonkBsb22KnowledgeSound*`, `QDlogHard`, `OptimalAteBilinear*`, `HonestAnchors*`, `CompilerBridges*`, and concrete-hash extraction across in-circuit verifications).
   - Neither `ix verify --allow-legacy --ixvm-a --l3-verifier` nor `ix verify --aggregate --allow-legacy --ixvm-a --aiur-gl/--aiur-chain` runs a pure-Lean verifier — verification runs through Rust FFI only (`BatchVerifier.rustOnlyNotice`) and prints `AiurCompression.legacyPairingNotice`.

---

## 3. Trusted-Setup Provenance

| Ceremony | Curve | Published Powers | Participants | Final Beacon | Verification Performed by Ix |
|---|---|---|---|---|---|
| **Aztec Ignition** (Oct 2019 – Jan 2020) | BN254 | 100,800,000 G1 points (`0..=100,799,999`) | 176 | None stated on cited pages | `ix legacy setup --bn254` downloads the gnark-format SRS (`bn254-ignition-main-197/srs.bin`, 4.3 GB) and checks its pinned SHA-256; stage loaders re-authenticate loaded powers against pinned Ignition anchors. |
| **Filecoin Phase 1 (`challenge_19`)** | BLS12-381 | Exponents `0..=2^28 − 2` | 15 response folders / 19 participant rows | **None** (deliberately omitted by Filecoin ceremony) | Local cache only (`IX_KZG_FILECOIN_CACHE` / `IX_KZG_FILECOIN_MANIFEST`); `crates/proof-compression/src/kzg/srs/filecoin.rs` checks the published BLAKE2b-512 digest, canonical coordinates, subgroup membership, and power progression against G2 anchors, but **does not re-verify the ceremony's contribution chain**. |
| **Development SRS (`--dev-kzg-srs` / `--dev-srs`)** | BN254 / BLS12-381 | Small fixed seed | Deterministic known trapdoor | N/A | **Not secure under any threat model.** Refused by `ix verify` unless `--dev-srs` is also passed. |

---

## 4. CLI Gate & Migration

### Fail-closed verification gate
`ix verify` refuses all legacy pairing flags (`--l3-verifier`, `--l3-verifier-blake3`, `--aiur-gl`, `--aiur-chain`) unless **both** `--allow-legacy` and `--ixvm-a` are passed. The pairing endpoints exist only for the hand-written IxVM-A backend, and the default backend is the compiled IxVM-C, so `--allow-legacy` alone is refused with "pass --ixvm-a (alongside --allow-legacy)":

```sh
# Refused (exit 1), with or without --allow-legacy:
ix verify <l3-proof> --l3-verifier <bundle.json> --l3-verifier-blake3 <pin>
ix verify --allow-legacy <l3-proof> --l3-verifier <bundle.json> --l3-verifier-blake3 <pin>

# Explicit opt-in for legacy academic verification:
ix verify --allow-legacy --ixvm-a <l3-proof> --l3-verifier <bundle.json> --l3-verifier-blake3 <pin>
ix verify --aggregate --allow-legacy --ixvm-a <chain-proof> --aiur-chain <manifest.json> --aiur-chain-blake3 <pin>
```

No release verifying key or stage manifest is bundled for these endpoints, so the opt-in commands need artifacts you produce yourself. `--allow-legacy` gates verification only. The pairing modes of `ix compress --ixvm-a` and the `ix legacy` setup and key commands do not ask for it. At this commit `ix compress --ixvm-a <proof> --bls12-381` stops with "--compact requires --stark or --stark-zk" although `--compact` was not passed (the compact profile is the default and is checked before the pairing options); with `IX_AIUR_SHRINK_FAST_POW=1` it reaches the pairing preflight and stops at the missing stage manifest.

### Grouped CLI namespace
All legacy pairing setup, key-preparation, and stage-execution commands are grouped under `ix legacy`:

- `ix legacy setup [--bn254 | --bls12-381]`
- `ix legacy aiur-key`
- `ix legacy aiur-check`
- `ix legacy aiur-chain-key`
- `ix legacy run-stages`
- `ix legacy compress`
- `ix legacy verify`

### Migrating to production transparent proofs
1. **Whole-environment / catalog compression (no trusted setup, post-quantum hash-based):**
   ```sh
   ix compress <aggregate-proof-addr> --stark
   # Or blinded (zero-knowledge outer STARK):
   ix compress <aggregate-proof-addr> --stark-zk
   ```
2. **Margin-sized per-theorem proofs (257 B for 256 curated constants, ≤ 262 B):**
   ```sh
   ix margin export --ixe <env.ixe> --consts-file <headline-256.txt> --out table.json
   ix margin prove --table table.json --out theorem.margin <Const.name>
   # <root-hex> must be a root you verified yourself; this form checks inclusion only.
   # A curated table cannot be bound to a whole-environment proof in 0.5 (quickstart, section 7).
   ix margin verify --root <root-hex> --leaf <const-hex> theorem.margin
   ```
3. **Whole-environment benchmark compression:**
   ```sh
   ix bench run --backend ixvm --env-mode compress --env-compression stark
   ix bench run --backend ixvm --env-mode compress --env-compression stark-zk
   ```
