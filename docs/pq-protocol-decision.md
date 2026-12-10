# Post-Quantum (PQ) Protocol Decision Gate — Ix + CertiFRI (`v7`)

**Status:** **LOCKED, IMPLEMENTED (CPU), AND FORMALLY VERIFIED (Lean 4 Tier 1 + Tier 2 Zhandry QROM)**  
**Supporting Data:** [`docs/pq-experiments.md`](./pq-experiments.md) (Phase 0 QROM audit + Experiments E1–E6 on Intel Xeon 6975P-C 32C/64T)  
**Branch:** `ap/pq-security` (off `jcb/ixcc` @ `57baa8ce6`, `CertiFRI` PR #9 @ `7712efe9ea`)  
**Scope:** Transparent STARK layers only (IxVM, Recursion, Aggregation, Endpoint 1 `--stark-128` / `--stark-128-zk`), CPU-first, symmetric hashes only (zero Poseidon/Poseidon2, zero CUDA changes until CPU design & formalization are locked).

### Lock-In & Completion Summary (D1–D4)
- **D1:** **128-bit PQ in unbounded-depth QROM (Model Q1)** clearing even conservative CMS19 constants ($C_1 = 32, C_2 = 128$, $E_{\mathrm{rbr}} \ge 261$).
- **D2:** **Protocol `v7` / `v7-zk`**: Goldilocks $\mathbb{F}_p$ + $\mathbb{F}_{p^5} = \mathbb{F}_p[X]/(X^5 - 3)$ + RFC 7693 `BLAKE2b-512` (`[u64; 8]` digests, 16-byte `personal` domain separation) + chained-absorb / counter-mode-squeeze transcript + `FriBatching::Tensor` + `cap_height = 0`:
  - Inner layers: `(lb=3, q=174, cpow=0, qpow=28, mla=1, lfp=0)`
  - Endpoint 1 (`IXSTARK7`): `(lb=4, q=130, cpow=0, qpow=28, mla=3, lfp=8)`
- **D3:** Mandatory **Stage-1 Pinning + Johnson** (`stage_1_pinning = true`).
- **D4:** **Both Tier 1 AND Tier 2 Lean 4 QROM Formalization COMPLETED & VERIFIED** (`[propext, Classical.choice, Quot.sound]` only, zero `sorry`/`native_decide`/`bv_decide`/custom axioms):
  - `CertiFRI` (`ap/pq-security`): `multi-stark` CPU `v7`/`v7-zk` (`domain_blake2b.rs`, `v7_zk.rs`), `CertiFriP3/{GoldilocksExt5,V7Transcript}.lean`, `CertiFriProofs/P3/{GoldilocksExt5,GoldilocksExt5Model,V7TranscriptSound,GoldilocksExt5JohnsonPinned,GoldilocksExt5JohnsonPinnedMulti}.lean`, and `CertiFriProofs/Qrom/{BcsLiftInterface,CompressedOracle}.lean`.
  - `Ix` (`ap/pq-security`): `crates/stark-key/src/security.rs`, `Ix/Aiur/Parameters.lean` (`lean_mirror_matches`), `crates/aiur/src/trace/stark/v7.rs`, `crates/stark-shrinker/src/v7.rs`, Aiur in-circuit `Aiur/Aiur/Library/{Blake2b512,Field/GoldilocksExt5}.lean` + `MultiStark/MultiStark/{Modules/V7/Primitives,V7Program}.lean` (executed, proved & verified on CPU under `V7Backend`), and `Ix/Cert/Security/Security128PqAudit.lean` (discharging concrete Ix production shapes up to 4,096 shards + EP1 8-ary).

---

## Executive Summary

Phase 0 and Phase 1 (E1–E6) produced four decisive empirical findings that resolve the 100-bit vs. 128-bit PQ architecture choice cleanly:

1. **Both 100-bit (`P2`) and 128-bit (`P3`) unbounded-depth QROM (Model Q1) require the EXACT same cryptographic primitives:** `Goldilocks^5` ($X^5 - 3$, $\log_2 p^5 = 320$b) + RFC 7693 `BLAKE2b-512` (512-bit state, 64B digest). Staying on `Fp^3 + BLAKE3-256` (`P1`) is permanently capped at **~71–73 bits** in Model Q1 and collapses to **78.8–83.3 bits** even in Model Q2 at `MAXDEPTH = 2^64`.
2. **CPU proving cost of `Goldilocks^5 + BLAKE2b-512` is far lower than expected** once `multi-stark/src/lookup.rs` has an allocation-free stack fast-path for `d = 5`:
   - `BLAKE2b-512` is **0.83×–1.05×** the speed of `BLAKE3` for CPU Merkle tree builds (`2^20`–`2^22` rows) and **1.07×** for parallel 28-bit PoW grinding on AVX-512.
   - Combined `Fp^5 + BLAKE2b-512` at fixed FRI params costs only **`1.42×`** on real 234-circuit IxVM (`nat-add-comm.ixf`) and **`1.61×`** on $2^{20}$-row synthetic AIR, with virtually unchanged peak RSS.
3. **In-circuit Aiur recursion (`E4`) makes `BLAKE2b-512` and `lb = 3` clear winners:**
   - `BLAKE2b-512` reuses **100% of Aiur's existing $2^{16}$ `UInt8` lookup tables** (zero new fixed tables: `rotr 32/24/16` are free byte permutations, `rotr 63 ≡ rotl 1` uses the exact existing `UInt8::xor_split7_check_right` + `join7`!), beats `SHA-512` and `SHA3-512` by **~6–7×**, and costs only `1.97×` per wide leaf byte (128B vs 64B blocks).
   - **Critical `lb = 3` discovery:** At 128-bit PQ (`P3`), `lb = 2` (`q = 249`) spills 2-to-1 Aggregation of `ixvm-2p23` leaves past $2^{22}$ rows into **$2^{23}$**, whereas **`lb = 3` (`q = 165–173`) cuts recursive hashing by 31%, keeps 2-to-1 Aggregation cleanly inside $2^{22}$ (and internal Aggr nodes inside $2^{21}$!), and shrinks leaf proofs by 32% (`54.3 → 37.1 MiB`)** for only `1.41×` non-PoW leaf prover time.
4. **`CertiFRI`'s existing proof machinery (`E6`) ALREADY clears 128-bit QROM-Q1 on every production layer** — including conservative CMS19 $C_1 = 32$ and full-Goldilocks shape-independent $(H = 32, K = 32)$ — with **zero new proximity-gap proofs** needed, provided Stage-1 pinning (`CertiFRI` PR #9) is enabled.

---

## Decision Matrix (D1–D4)

### Decision D1 — Target Post-Quantum Security Level & Quantum Model

| Option | Target & Model | Primitives | Inner `ixvm-2p23` Proof | EP1 Proof (`v6` / `v6-zk`) | 2-to-1 Aggr Trace Height | Assessment |
|---|---|---|---:|---:|---:|---|
| **Option 1A (Recommended)** | **128-bit PQ in Model Q1** (unbounded-depth QROM, BHT/Zhandry $Q^3/2^{512}$ + $C_1 Q^2 \varepsilon_{\mathrm{rbr}}$) | `Fp^5` + `BLAKE2b-512` + Stage-1 Pinning | **39.1–40.0 MiB** (`lb=3`) | **1.38 / 1.51 MiB** (`lb=4`) or **1.20 / 1.31 MiB** (`lb=5`) | **$2^{22}$** (IxVM leaves) / **$2^{21}$** (Aggr nodes) | **Clear winner.** Same engineering effort as 100-bit `P2`, only +27–38% more queries than `P2`, yields a future-proof 128-bit QROM theorem without `MAXDEPTH` or non-qRAM assumptions. |
| Option 1B | 100-bit PQ in Model Q1 (`P2`) | `Fp^5` + `BLAKE2b-512` + Stage-1 Pinning | 29.7 MiB (`lb=3`) | 1.03 / 1.12 MiB (`lb=4`) | $2^{22}$ / $2^{20}$ | Requires the **exact same** `Fp^5` + `BLAKE2b-512` + Aiur + `CertiFRI` rewrite as Option 1A, saving only ~25% proof size / recursive hashing while leaving a 28-bit gap below 128-bit PQ. |
| Option 1C *(Rejected)* | 100-bit PQ in Model Q2 only (`P1`) | `Fp^3` + `BLAKE3-256` | ~32 MiB | ~550 KiB | $2^{20}$ | Fails Model Q1 (capped at 71–73b) and collapses to 78.8–83.3b at `MAXDEPTH = 2^64`. Not defensible as a long-term PQ claim. |

**Recommendation for D1:** **Lock Option 1A — 128-bit PQ in unbounded-depth QROM (Model Q1)**, parameterized to clear 128 bits under tight modern QROM constants ($C_1 = 4, C_2 = 27$) AND optionally under conservative CMS19 constants ($C_1 = 32, C_2 = 128$) for just **+5 to +8 extra queries** (`~4%` proof size!).

---

### Decision D2 — Exact Protocol `v7` Specification (Field, Hash, Transcript, FRI Parameters)

**Recommended Protocol `v7` (`protocol_version = 7`, `v7` transparent & `v7-zk` hiding):**
1. **Base field:** Goldilocks $\mathbb{F}_p$, $p = 2^{64} - 2^{32} + 1$.
2. **Extension field:** $\mathbb{F}_{p^5} = \mathbb{F}_p[X]/(X^5 - 3)$ (`Plonky3` `BinomialExtensionField<Goldilocks, 5>`, `W = 3`, `EXT_TWO_ADICITY = 32`, `EXT_GENERATOR = [2, 1, 0, 0, 0]`, $\log_2 p^5 \approx 320.00$b).
3. **Hash & Merkle:** Pure RFC 7693 `BLAKE2b-512` (512-bit internal state, 64-byte `[u64; 8]` digests matching `CertiFri.P3.Digest64`, 16-byte `personal` domain separation per role: `merkle/leaf`, `merkle/compress`, `transcript/absorb`, `transcript/squeeze`, `vk`).
4. **Fiat–Shamir Transcript Mode:** **Fixed-state chained absorb + counter-mode squeeze**:
   - $\mathrm{state}_i = \mathrm{BLAKE2b\text{-}512}_{\mathrm{absorb}}(\mathrm{round\_id}_i \parallel \mathrm{state}_{i-1} \parallel \mathrm{msg}_i)$
   - $\mathrm{out}_{i,c} = \mathrm{BLAKE2b\text{-}512}_{\mathrm{squeeze}}(\mathrm{round\_id}_i \parallel \mathrm{state}_i \parallel c)$
   - Eliminates multi-squeeze chaining (`1` squeeze = `8 × u64` ≥ `1` full $\mathbb{F}_{p^5}$ element), preserves $O(1)$ incremental hashing in Aiur, and matches CMS19's BCS QROM lifting model cleanly.
5. **FRI Batching:** `FriBatching::Tensor` (multilinear tensor batching, `cap_height = 0`).
6. **FRI Parameters — Choose Constant Safety Margin (`C1 = 4` vs. `C1 = 32`):**

| Layer | Option 2A: Tight QROM (`C1=4, C2=27`, $E_{\mathrm{rbr}} \ge 258$) | Option 2B (Recommended): Conservative CMS19 (`C1=32, C2=128`, $E_{\mathrm{rbr}} \ge 261$) | Notes |
|---|---|---|---|
| **Inner layers** (IxVM, Recursion, Aggregation; `mla=1, lfp=0`) | `(lb=3, q=165, cpow=0, qpow=28)` → `39.1 MiB` IxVM, `15.5 MiB` Aggr | **`(lb=3, q=174, cpow=0, qpow=28)`** → `41.5 MiB` IxVM, `16.4 MiB` Aggr | Both clear all 11 `CertiFRI` exact-integer hypotheses and fit 2-to-1 Aggr in $2^{22}$! Option 2B adds only **+9 queries (+5.5%)** to survive even the loosest CMS19 constants ($C_1=32$). |
| **Endpoint 1** (`--stark-128` / `--stark-128-zk`, `mla=3, lfp=8`) | `(lb=4, q=124, cpow=0, qpow=28)` → `1.36 / 1.48 MiB` *(or `lb=5, q=100`: `1.18 / 1.28 MiB`)* | **`(lb=4, q=130, cpow=0, qpow=28)`** → `1.44 / 1.56 MiB` *(or `lb=5, q=106`: `1.25 / 1.36 MiB`)* | `lb=4` keeps Hop 3/4 CPU proving fast; `lb=5` saves ~14% final proof size at ~2× Hop 4 proving time. We recommend **`lb=4, q=130, qpow=28`** (balanced) and optional compact **`lb=5, q=106, qpow=28`**. |

*(Note: Full-Goldilocks shape-independent worst case $(H=32, K=32)$ at $C_1=4$ is also feasible at `(lb=3, q=182)` / `(lb=4, q=135)` if desired, or we certify the concrete production shapes $H \le 29, K \le 24$ directly as in `CertiFRI` PR #9's `Admissible.pinningOk`.)*

---

### Decision D3 — Multi-Shard LogUp Soundness Strategy

| Option | Strategy | Real 4-Shard IxVM Proof | 4-Shard CPU Verify | Recursive Hashing vs P0 | Formal Status in `CertiFRI` PR #9 |
|---|---|---:|---:|---:|---|
| **Option 3A (Recommended)** | **Adopt Stage-1 Pinning + Johnson** (`CertiFRI` PR #9 `stage_1_pinning = true`) | **148.4 MiB** (`lb=3`) | **3.59s** | **3.22×** (fits $2^{22}$) | **Already proved** in `CertiFRI` PR #9 (`GoldilocksExt3JohnsonPinned.lean`, straight-line extraction + multi-shard integer LogUp balance) — ports directly to `Fp^5`! |
| Option 3B *(Rejected)* | Avoid pinning; use UD-level queries `(2, 340, 0, 28)` | 296.0 MiB (**2.0× larger!**) | 5.83s (**+62% slower**) | 6.25× (**spills past $2^{22}$!**) | Eliminates pinning, but doubles proof size and breaks the $2^{22}$ Aggregation trace budget. |

**Recommendation for D3:** **Lock Option 3A — Stage-1 Pinning + Johnson (`stage_1_pinning = true`)** across all multi-circuit/multi-shard layers (IxVM, Recursion, Aggregation), bumping `ix`'s `lakefile.lean` `CertiFRI` pin from `2baa404` (PR #8) to PR #9+ as part of Phase 2/3. On real 4-shard IxVM, pinning costs **0.3% prover time**, **1.0% proof size** (`+565 KiB/shard`), and **1.3% recursive-verifier hashing**.

---

### Decision D4 — QROM Formalization Scope (Lean 4)

All Lean theorems will adhere strictly to `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero `bv_decide`) and maintain honest, explicit boundaries between classical ROM theorems, QROM lifting interfaces, and Rust differential parity tests.

| Tier | Scope | Deliverable & Axiom Discipline |
|---|---|---|
| **Tier 1 (Immediate Phase 3 Milestone — Recommended first)** | Port `CertiFRI` PR #9's complete unconditional stack to **`GoldilocksExt5`** ($X^5 - 3$, irreducibility kernel-checked) + **`Digest64` (`BLAKE2b-512`)** + **chained-absorb / counter-squeeze transcript** + **Stage-1 pinning** at $E_{\mathrm{rbr}} \ge 261$ ($\varepsilon_{\mathrm{rbr}} \le \frac{3}{4} \cdot 2^{-261}$), **plus** an explicitly isolated, auditable `QromBcsLift` structure/interface (matching CMS19 / DFMS22 / Zhandry19) taking `RbrSound` + `Digest64` cardinality (`2^512`) to the concrete **128-bit QROM-Q1** soundness theorem on Ix's pinned production keys (discharging `hC`, `hZ`, `hpin`, `hβ`, `hγ`, `tensorCapOk`, `balanceKeyOk` concretely!). | Zero custom `axiom` declarations — QROM lifting is a **parametric theorem hypothesis** (`structure QromBcsLiftingModel`) documented honestly in `Security128PqAudit.lean` so no classical ROM or arithmetic inequality is ever mislabeled as a machine-checked QROM proof. |
| **Tier 2 (Follow-on Phase 3b)** | Mechanize Zhandry's compressed-oracle framework + DFMS22/CMS19 measure-and-reprogram / BCS lifting lemma in Lean 4 inside `CertiFRI` to **discharge** the `QromBcsLiftingModel` hypothesis unconditionally from standard axioms `[propext, Classical.choice, Quot.sound]`. | Full end-to-end machine-checked QROM soundness theorem in Lean 4 with zero external cryptographic assumptions beyond the QROM itself. |

**Recommendation for D4:** **Execute Tier 1 → Tier 2 sequentially** (delivering a complete, auditable, honest Tier-1 `GoldilocksExt5` + `BLAKE2b-512` + Stage-1-pinned `RbrSound` + parametric QROM lifting audit bound for shipped `v7` first, then discharging `QromBcsLiftingModel` via compressed-oracle mechanization in Tier 2).

---

## Summary of Recommended Lock-In (For Your Sign-Off)

| Decision | Recommended Choice | Alternative if You Prefer |
|---|---|---|
| **D1 (PQ Target)** | **128-bit PQ in unbounded-depth QROM (Model Q1)** | 100-bit PQ Q1 (`P2`) |
| **D2 (Protocol `v7`)** | **`Goldilocks^5` ($X^5 - 3$) + RFC 7693 `BLAKE2b-512` + chained-absorb/counter-squeeze transcript + `FriBatching::Tensor`**<br>• Inner layers: **`(lb=3, q=174, cpow=0, qpow=28)`** (`C1=32` safe; or `q=165` for `C1=4`)<br>• Endpoint 1 (`v7`/`v7-zk`, `mla=3, lfp=8`): **`(lb=4, q=130, cpow=0, qpow=28)`** (or `lb=5, q=106` compact) | Tight `C1=4` query counts (`q=165` inner, `q=124` EP1); or `lb=5` default for EP1 |
| **D3 (Multi-shard LogUp)** | **Stage-1 Pinning + Johnson (`stage_1_pinning = true`)** | *(UD-128 rejected due to $2^{23}$ Aggr spill & 2× size)* |
| **D4 (Lean QROM)** | **Tier 1 first** (unconditional `Fp^5` + `BLAKE2b-512` + pinned `RbrSound` at $E_{\mathrm{rbr}} \ge 261$ + parametric `QromBcsLiftingModel` on pinned Ix keys), **then Tier 2** (mechanize Zhandry compressed oracle to discharge the lifting hypothesis) | Go straight to Tier 2 before freezing Phase 3 |

---

## Execution Record (Completed)

1. **Phase 2 (CPU Implementation — DONE):** Implemented Protocol `v7` & `v7-zk` across `CertiFRI` (`multi-stark` with stack `d=5` fast-path, RFC 7693 `BLAKE2b-512`, chained-absorb/counter-squeeze transcript, Stage-1 pinning + ZK preprocessed commitment forwarding), `crates/stark-key`, `crates/aiur` (`v7.rs`, `u64`/`ext5` hints), `crates/stark-verifier`, `crates/stark-shrinker` (`IXSTARK7`), and Aiur's in-circuit primitives (`Aiur/Aiur/Library/Blake2b512.lean`, `Aiur/Aiur/Library/Field/GoldilocksExt5.lean`, `MultiStark/MultiStark/Modules/V7/Primitives.lean`, `MultiStark/MultiStark/V7Program.lean`), with full CPU end-to-end prove/verify tests and `lean_mirror_matches`.
2. **Phase 3 (Lean Formalization — DONE):** Synced `ix`'s `lakefile.lean` to `CertiFRI` `ap/pq-security`, formalized `GoldilocksExt5` ($X^5 - 3$) + `BLAKE2b-512` + chained-absorb/counter-squeeze transcript + Stage-1-pinned binary & 8-ary multi-arity `RbrSound` at $E_{\mathrm{rbr}} \ge 261$, formalized **both** Tier-1 (`QromBcsLiftingModel`) and Tier-2 (full unconditional Zhandry compressed-oracle `compressed_oracle_bcs_lift`), and discharged concrete Ix production shape hypotheses in `Ix/Cert/Security/Security128PqAudit.lean` (`[propext, Classical.choice, Quot.sound]` only, zero `sorry`/`native_decide`/`bv_decide`/custom axioms).
