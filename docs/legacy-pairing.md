# Legacy Pairing-Based Compression Endpoints (Unsupported in Production)

> **Status: Legacy academic demonstration (`BLS12-381` / `EP2`) — NOT supported in production. Legacy `BN254` (`EP3`) was removed in Ix 0.6.0.**
>
> All pairing-based compression and verification endpoints (BLS12-381 KZG/PLONK)
> are **legacy** and **not post-quantum** (`0` bits against a quantum adversary
> via Shor's algorithm). Legacy **BN254 (`EP3`)** was completely removed across
> Lean, Rust, Solidity, CLI, tests, and fixtures in Ix 0.6.0 due to its ~100-bit
> classical exTNFS pairing-curve security margin; its wire tag `IXL3BN1\0` is
> permanently reserved/retired and rejected fail-closed wherever parsed.
> **BLS12-381 (`EP2`, EIP-2537)** remains quarantined strictly under `ix legacy`
> for academic comparison and is refused by production `ix verify` and
> `ix compress`.
>
> **Production replacement:** Use the post-quantum hash-based Endpoint 1 Pure
> Protocol `v7` + bound Option D2 `CertiWHIR` `v2` (`WHIR-in-WHIR`) pipeline
> (`F9 04` `< 512,000 B` / `< 500 KiB` Transparent or `F9 05` `< 560,000 B` /
> `< 550 KiB` `m=23` `~526–530 KiB` ZK via `ix compress` / zero-FFI pure-Lean
> `ix verify` or `ix-prover whir-d2-compress` / `ix-prover whir-d2-verify`;
> standalone `m=20` PCS `482–493 KiB` via `ix-prover whir-check`) and, for
> margin-sized per-theorem proofs, `ix margin` (**513-byte `B2M16` (`BLAKE2b-512`)
> Merkle inclusion proofs**, `≤ 524 B` wire budget, over a curated 256-constant
> table bound to a shared STARK).

---

## 1. Complete Inventory of Legacy & Retired Pairing Endpoints

| Endpoint / Envelope | Magic / Format | Curve | Classical Security | Post-Quantum | Production Status | CLI Entry Points |
|---|---|---|---|---|---|---|
| **Aiur L3 PLONK (BLS12-381, `EP2`)** | `IXL3BL1\0` + `ix-l3-verifier-v1` | BLS12-381 | **~113.4 bits** (limited by Cheon's attack on published `2^28 − 2` Filecoin setup powers; exTNFS ~126 bits) | **0 bits** (Shor) | Legacy / unsupported in production; no bundled release manifest | `ix legacy setup --bls12-381`, `ix legacy compress --backend ixvm-a --bls12-381 --aiur-stages`, `ix legacy verify --backend ixvm-a --l3-verifier` |
| **Aiur L3 PLONK (BN254, `EP3` — removed)** | `IXL3BN1\0` (tag permanently reserved/retired) | BN254 | ~100 bits (historical; exTNFS target-group field sieve) | 0 bits (Shor) | **Removed in Ix 0.6.0 & unconditionally refused fail-closed** everywhere (including `Proof::get` and `ix legacy verify`) | None — re-prove with Pure `v7` + `CertiWHIR` ZK (`ix-prover e2e-prove --protocol v7 --whir-terminal zk`) |
| **Aiur CompressGL KZG & GL-to-BN Chain (removed)** | `IXACG…`, `IXAUCH…` | BN254 | ~100 bits (historical; exTNFS) | 0 bits (Shor) | **Removed in Ix 0.6.0 & unconditionally refused fail-closed** | None — re-prove with Pure `v7` + `CertiWHIR` ZK |
| **Recursive KZG (retired)** | `IXCMP…`, `IXBN…` | BN254 | ~100 bits (historical) | 0 bits | **Retired & unconditionally refused** by `ix verify` | None — re-prove with Pure `v7` + `CertiWHIR` ZK |
| **Groth16 wrapper (retired)** | `IXGR…` / Plonkish v2 `IXSTARK6` v2 | BN254 | ~100 bits (historical) | 0 bits | **Retired & unconditionally refused** by `ix verify` | None — re-prove with Pure `v7` + `CertiWHIR` ZK |

For comparison, the **supported production endpoint** (and retired `v6` STARK envelopes):

| Endpoint / Envelope | Magic / Format | Cryptography | Classical Security | Post-Quantum (QROM) | Status |
|---|---|---|---|---|---|
| **Active Endpoint 1: Pure Protocol `v7` + Bound Option D2 `CertiWHIR` `v2` (`--mode stark` / `--mode stark-zk`)** | `IXV7VM0\0` / `IXV7AG0\0` / `F9 00 00 06` (`v7`), `F9 02 00 06` (`v7-zk`), `F9 04 00 06` (`< 512,000 B` Trans), `F9 05 00 06` (`< 560,000 B` `m=23` ZK) | Goldilocks `Fp^5` + `BLAKE2b-512` (`B2M16`) + `mla=4, lfp=8` contractive `CDHZ25` FRI / bound `CertiWHIR` `v2` (no trusted setup) | **> 128 bits** | **128-bit PQ QROM** (`Fp^5` + `BLAKE2b-512`) | **Sole active production STARK protocol (Ix 0.6.0)** |
| **Retired Protocol `v6` / `v6-zk` (`IXSTARK6\0`, `IXAIUR2\0`, `IXAGGR2\0`, `F8 00 00 06`)** | `IXSTARK6\0` v3, `IXAIUR2\0`, `IXAGGR2\0`, `F8 00 00 06` | Goldilocks `Fp^3` + 32-byte BLAKE3-256 (historical Ix 0.5.0) | 124 bits byte-ROM (historical) | 61.5–64.0 bits ideal-sponge QRO (historical) | **Retired in Ix 0.6.0 & rejected fail-closed everywhere** |

---

## 2. Security Levels & Known Cryptanalytic Ceilings

The security of an endpoint is the **minimum** across every component:

1. **BN254 (removed in Ix 0.6.0 — ~100 bits classical, 0 bits PQ):**
   - Limited by the extended tower number field sieve (exTNFS) in the pairing target group `Fq^12` (~100 bits classical), failing Ix's Lean 128-bit compression profile (`negControl_bn254_fq_below_380`, `negControl_bn254_rejected_128`), and broken in polynomial time by Shor's algorithm (`0` bits PQ).
   - Removed completely in Ix 0.6.0; `IXL3BN1\0` is permanently reserved and rejected fail-closed.

2. **BLS12-381 (`EP2`, quarantined under `ix legacy` — ~113.4 bits classical, 0 bits PQ):**
   - Although the curve's target-group field sieve (exTNFS) sits near ~126 bits, the **Filecoin Phase 1 powers-of-tau setup publishes powers up to `2^28 − 2`**.
   - Because `d = 2^6 · 3 · 11 · 125527 = 265,113,024` divides `r − 1` (`log₂ r ≈ 254.86`, `log₂ d ≈ 27.982`), Cheon's attack lowers discrete-log recovery of the setup trapdoor `τ` to **~113.4 bits** (`½(254.86 − 27.982)`).
   - Because the ceremony transcript is public, truncating the prefix loaded by Ix does **not** mitigate Cheon's attack on `τ`.
   - Broken in polynomial time by Shor's algorithm (`0` bits PQ).

3. **Formal Verification Scope of Pairing Endpoints:**
   - As documented in [EndpointSecurity.lean](../Ix/Cert/AiurCompression/EndpointSecurity.lean), the pairing chain theorems (`l3_run_chain_sound_bls12381`, `ixvm_pipeline_consumer_sound_*`) rest on multiple unproved heuristic assumptions (`PlonkBsb22KnowledgeSound*`, `QDlogHard`, `OptimalAteBilinear*`, `HonestAnchors*`, `CompilerBridges*`, and concrete-hash extraction across in-circuit verifications).
   - `ix legacy verify --backend ixvm-a --l3-verifier` does not run a pure-Lean verifier — verification ran through Rust FFI only (`BatchVerifier.legacyRustOnlyNotice`) and prints `AiurCompression.legacyPairingNotice`.

---

## 3. Trusted-Setup Provenance

| Ceremony | Curve | Published Powers | Participants | Final Beacon | Verification Performed by Ix |
|---|---|---|---|---|---|
| **Filecoin Phase 1 (`challenge_19`)** | BLS12-381 | Exponents `0..=2^28 − 2` | 15 response folders / 19 participant rows | **None** (deliberately omitted by Filecoin ceremony) | Local cache only (`IX_KZG_FILECOIN_CACHE` / `IX_KZG_FILECOIN_MANIFEST`); `ix legacy setup --bls12-381` reports local cache configuration (does not re-verify the ceremony's contribution chain). |
| **Development SRS (`--dev-srs`)** | BLS12-381 | Small fixed seed | Deterministic known trapdoor | N/A | **Not secure under any threat model.** Exits `4` (`exitPartial`) on `ix legacy setup --dev-srs` and is refused by `ix legacy verify` unless `--dev-srs` is also passed. |

---

## 4. CLI Gate & Migration

### Fail-closed verification gate
Production `ix verify` and `ix compress` accept zero legacy pairing flags and refuse legacy pairing envelopes (`IXL3BL1`, `IXACG`, `IXAUCH`). The removed BN254 wire format (`IXL3BN1\0`) is rejected fail-closed everywhere, including `ix legacy verify` and `crates/ixon` `Proof::get`. Legacy BLS12-381 operations are strictly confined to `ix legacy` (with `--backend ixvm-a` and `*-digest` pins):

```sh
# Refused by production `ix verify`:
ix verify <l3-proof>

# Explicit legacy academic verification (under `ix legacy verify`, BLS12-381 only):
ix legacy verify --backend ixvm-a <l3-proof> --l3-verifier <bundle.json> --l3-verifier-digest <pin>
```

No release verifying key or stage manifest is bundled for these endpoints.

### Grouped CLI namespace
All legacy BLS12-381 pairing setup and retired command stubs are grouped under `ix legacy`:

- `ix legacy setup [--bls12-381 | --dev-srs]`
- `ix legacy aiur-key` (retired stub)
- `ix legacy aiur-check` (retired stub)
- `ix legacy aiur-chain-key` (retired stub)
- `ix legacy run-stages` (retired stub)
- `ix legacy compress`
- `ix legacy verify`

### Migrating to production post-quantum proofs (Ix 0.6.0)
1. **Whole-environment Pure `v7` + bound Option D2 `CertiWHIR` `v2` (`F9 04` `< 512,000 B` Trans / `F9 05` `< 560,000 B` `m=23` ZK, no trusted setup, 128-bit PQ QROM):**
   ```sh
   ix compress --mode stark-zk <root.f900> --out <bound.f905>
   ix verify <bound.f905>
   # Or directly via ix-prover (Hop 3->4a->4b):
   ix-prover whir-d2-compress --mode zk <root.f900> --out <bound.f905>
   ix-prover whir-d2-verify <bound.f905>
   ```
2. **Margin-sized per-theorem proofs (513 B `B2M16` for 256 curated constants, `≤ 524 B` wire budget):**
   ```sh
   ix margin export --ixe <env.ixe> --consts-file <headline-256.txt> --out table.json
   ix margin prove --table table.json --out theorem.margin <Const.name>
   # <root-128-hex> must be a 64-byte B2M16 root you verified yourself; this form checks inclusion only.
   # A curated table cannot be bound to a whole-environment proof in 0.6.0 (quickstart, section 7).
   ix margin verify --root <root-128-hex> --leaf <const-128-hex> theorem.margin
   ```
3. **Zero-FFI Pure-Lean verification of Pure `v7` `F9 00` root proofs:**
   ```sh
   lake -d MultiStark exe stark-export verify-v7 --tamper-test <v7.vk.bin> <root.claims> <root.f900>
   ```
