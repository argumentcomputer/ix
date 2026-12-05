# Post-Quantum (PQ) Security Experiments for Ix + CertiFRI (Phase 0 & Phase 1)

**Status:** Phase 0 + Phase 1 empirical benchmark & feasibility report (CPU-only, transparent STARK layers)  
**Branch:** `ap/pq-security` (branched off `jcb/ixcc` @ `57baa8ce66a8f74202d9661a033d4b5183c58fa9`)  
**CertiFRI baseline:** `argumentcomputer/CertiFRI` PR #9 @ `7712efe9ea14464519723599bba080ef3a6f2ff5` (`lakefile.lean` pin: `2baa40411f32521987069a8526ac3db50c7a5154`)  
**Date:** 2026-12-03  

---

## 1. Environment & Provenance

| Property | Value |
|---|---|
| CPU | Intel(R) Xeon(R) 6975P-C (1 socket, 32 physical cores, 64 hardware threads) |
| ISA extensions | AVX-512 (`avx512f/dq/bw/vl/ifma/vbmi/vbmi2/vnni`), SHA-NI, VAES |
| RAM | 495 GiB |
| OS | Linux x86_64 |
| Rust toolchain | `rustc 1.98.1 (48a229cea 2026-09-01)` |
| Baseline `ix` SHA | `57baa8ce66a8f74202d9661a033d4b5183c58fa9` (`jcb/ixcc`) |
| Baseline `CertiFRI` SHA | `7712efe9ea14464519723599bba080ef3a6f2ff5` (PR #9) |
| Pinned 0.7 artifacts (`tools/formal-aiur.keys`) | IxVM `d3e932a7…`, Recursion `47cc1ef9…`, Aggregation `20c24276…` |
| Constraints enforced | Symmetric hashes only (no Poseidon/Poseidon2); CPU-only (no CUDA/GPU changes); transparent STARK scope only (Endpoints 2 & 3 KZG/BN254/BLS12-381 have 0 bits PQ) |

### Production Circuit Shapes Used Across E1–E6

| Layer / Shape | Source | Circuits | `pre` cols | `main` cols | `s2` cols ($\mathbb{F}_{p^3}$) | Lookups | Zeros | Heights | FRI `mla` / `lfp` |
|---|---|---:|---:|---:|---:|---:|---:|---|---|
| `ixvm-2p23` | `Tests/Fixtures/fri-security/ixvm-2p23.json` | 247 | 30 | 15,070 | 5,745 | 3,871 | 43,341 | $2^8\text{..}2^{23}$ | `1 / 0` |
| `aggr-2p22` | Pinned 0.7 `.ixa` (`20c24276…`) | 60 | 30 | 5,930 | 2,022 | 1,683 | 12,415 | $2^8\text{..}2^{22}$ | `1 / 0` |
| `rec-2p22` | Pinned 0.7 `.ixa` (`47cc1ef9…`) | 53 | 30 | 5,388 | 1,806 | 1,568 | 10,395 | $2^8\text{..}2^{22}$ | `1 / 0` |
| `ep1-v6-hop4` | `ep1_statistics` on pinned 0.7 `root-layout.ixl` | 1 | 79 | 50 | 24 | 60 | 19 | $2^{23}$ | `3 / 8` |
| `ep1-v6-zk-hop4` | `ep1_statistics` + ZK randomizer cols | 1 | 81 | 52 | 29 | 60 | 22 | $2^{24}$ | `3 / 8` |
| `ep1-v6-hop1..3` | `ep1_statistics --all-hops` | 18 / 1 / 1 | 196 / 62 / 79 | 173 / 47 / 50 | 216 / 39 / 24 | 173 / 50 / 60 | 49 / 18 / 19 | $2^{24}$ / $2^{25}$ / $2^{24}$ | `1 / 0` |

---

## 2. Phase 0: QROM Literature Audit & Estimator Upgrade

### 2.1 Exact QROM BCS / Fiat–Shamir Lifting Bounds
Compiling a round-by-round sound IOP (`RbrSound`, which `CertiFRI` proves unconditionally for tensor FRI + STARK constraints + Stage-1-pinned LogUp) via BCS / Fiat–Shamir against a $Q$-query quantum adversary yields:
$$\Pr[\text{forge}] \;\le\; C_1 \cdot (Q + N_{\mathrm{verif}})^2 \cdot \varepsilon_{\mathrm{rbr}} \;+\; C_2 \cdot \frac{(Q + N_{\mathrm{verif}})^3}{|D|}$$

Literature constants audited:
- **Unbounded-depth QROM (Model Q1 — primary conservative standard):**
  - **Tight modern constants** (CFHL21 EUROCRYPT 2021 / DFMS22 EUROCRYPT 2022 [ePrint 2021/280] for $(2Q+1)^2 \varepsilon_{\mathrm{rbr}}$; Zhandry CRYPTO 2019 [ePrint 2018/1076] compressed-oracle collision bound $27 Q^3 / |D|$): **$C_1 = 4$** (`-1.00b` penalty on $\frac{1}{2}\log_2(1/\varepsilon_{\mathrm{rbr}})$) and **$C_2 = 27$** (`-1.58b` penalty on $\frac{1}{3}\log_2 |D|$).
  - **Conservative CMS19 constants** (Chiesa–Manohar–Spooner TCC 2019 [ePrint 2019/834] Theorem 1, multi-round BCS + Merkle binding): **$C_1 = 32$** (`-2.50b`) and **$C_2 = 128$** (`-2.33b`).
  - **Asymptotic / zero-constant reference:** $C_1 = 1, C_2 = 1$.
- **Depth-bounded non-qRAM QROM (Model Q2 — sensitivity comparator only):**
  - Chailloux–Naya-Plasencia–Schrottenloher (ASIACRYPT 2017 [ePrint 2017/847]) non-qRAM collision bound: $\frac{2}{5} \log_2 |D|$ (`102.4b` for 256-bit state, `204.8b` for 512-bit state).
  - NIST `MAXDEPTH` serial-query bound ($D_{\max} \in \{2^{40}, 2^{64}\}$): caps parallel Grover amplification to $Q \cdot D_{\max} \cdot \varepsilon_{\mathrm{rbr}}$, giving $-\log_2(\varepsilon_{\mathrm{rbr}}) - \log_2(C_1 D_{\max})$ bits.

### 2.2 Subtlety Audit: Sponge vs. Stateless Fiat–Shamir Transcript in QROM
A critical requirement of CMS19 / DFMS22 QROM Fiat–Shamir lifting is clean round-by-round domain separation without hash-chain / multi-squeeze ambiguity:
1. **Why pure stateless prefix hashing is infeasible in Aiur:** On `ixvm-2p23`, OOD evaluations alone are ~1.6–1.9 MiB. Re-hashing the entire transcript prefix on every one of ~25 FRI rounds would require hashing ~40–48 MiB per shard inside the recursive verifier.
2. **Why Plonky3's current `HashChallenger` adds QROM proof friction:** `HashChallenger` chains digests and re-hashes its output buffer on multi-squeeze, requiring classical `CertiFRI` PR #9 (`ByteLinkHybrid.lean`) to track a `TranscriptBad` (`HitsDigest ∨ PrecedesAnswer`) bad event.
3. **Recommended `v7` transcript mode (fixed-state chained absorb + counter-mode squeeze):**
   - Absorb round $i$: $\mathrm{state}_i = H(\texttt{absorb\_dom} \parallel \mathrm{round\_id}_i \parallel \mathrm{state}_{i-1} \parallel \mathrm{msg}_i)$ (64-byte fixed state).
   - Squeeze counter $c$: $\mathrm{out}_{i,c} = H(\texttt{squeeze\_dom} \parallel \mathrm{round\_id}_i \parallel \mathrm{state}_i \parallel c)$.
   - **Why this wins:** On 64-byte `BLAKE2b-512`, a single counter squeeze yields $8 \times \texttt{u64}$ — enough for an entire $\mathbb{F}_{p^5}$ element ($5 \times \texttt{u64}$) in **1 compression call** (zero multi-squeeze chaining!), keeps $O(1)$ incremental hashing in Aiur, makes every absorb and squeeze call domain- and round-disjoint by construction, and matches CMS19's exact BCS state-chaining model.

### 2.3 `FriSecurity.lean` `--pq` Upgrade Verification
Updated [Ix/Aiur/FriSecurity.lean](file:///home/arthur/ix/Ix/Aiur/FriSecurity.lean) and [Scripts/FriSecurity.lean](file:///home/arthur/ix/Scripts/FriSecurity.lean) with `--pq`, `--hash-state-bits`, `--stage1-pinning`, `--qrom-c1`, `--qrom-c2`, `--max-depth-bits`, and `--pq-self-test`:
```bash
lake build Ix.Aiur.FriSecurity
lake env lean --run Scripts/FriSecurity.lean --pq-self-test
# Output:
# PQ self-test OK: P0(C1=1)=70.52b, XOF48_BHT=85.33b, P3(C1=4,C2=27) BCHKS25=131.82b, CertiFRI_Johnson=128.43b (lim=batching)
```

---

## 3. Experiment E1: Production Parameter & Proof-Size Sweep

Command executed:
```bash
python3 scratch/e1/run_e1.py > scratch/e1/e1_results.txt
```
Analytical proof-size model calibrated against `docs/stark-parameters.md` (`P0`): `ep1-v6-hop4` predicted `392.1 KiB` (actual `~390–400 KiB`), `ixvm-2p23` predicted `24.02 MiB` (real 234-circuit `nat-add-comm.ixf` measured `23.20 MiB`).

### 3.1 Baseline `P0` (`Fp^3` + BLAKE3-256, 32B) Under QROM

| Layer | `P0` params `(lb,q,cpow,qpow)` | Q1 `CertiFRI Johnson` (`C1=4,C2=27`) | Q1 `BCHKS25` (`C1=4,C2=27`) | Q2 `CNS + D=2^40` (`CertiFRI J`) | Q2 `CNS + D=2^64` (`CertiFRI J`) | Est. Size |
|---|---|---:|---:|---:|---:|---:|
| `ixvm-2p23` | `(2, 128, 0, 20)` | **66.43b** | 69.52b | 92.85b | 68.85b | 24.02 MiB |
| `aggr-2p22` | `(2, 128, 0, 20)` | **66.72b** | 69.76b | 93.44b | 69.44b | 9.39 MiB |
| `rec-2p22` | `(2, 128, 0, 20)` | **66.75b** | 69.76b | 93.51b | 69.51b | 8.55 MiB |
| `ep1-v6-hop4` | `(4, 58, 0, 28)` | **66.30b** | 68.74b | 92.61b | 68.61b | 392.1 KiB |
| `ep1-v6-zk-hop4` | `(4, 58, 0, 28)` | **66.07b** | 68.51b | 92.14b | 68.14b | 426.6 KiB |

**Key takeaway:** Shipped `v6` (`P0`) achieves only **66.1–69.8 bits** in unbounded-depth QROM (Model Q1).

### 3.2 Candidate `P1` (`Fp^3` + BLAKE3-256, Model-Q2 CNS + `MAXDEPTH` Only)

| Layer | `P1` params | Q1 `CertiFRI J` (`C1=4`) | Q1 `BCHKS25` (`C1=4`) | Q2 `D=2^40` (`CertiFRI J` / `BCHKS25`) | Q2 `D=2^64` (`CertiFRI J` / `BCHKS25`) |
|---|---|---:|---:|---:|---:|
| `ixvm-2p23` | `(2, 185, 0, 28)` | 71.38b | 72.56b | 102.40b / 102.40b (CNS cap) | **78.76b / 81.13b** |
| `aggr-2p22` | `(2, 185, 0, 28)` | 71.95b | 73.67b | 102.40b / 102.40b (CNS cap) | **79.89b / 83.34b** |
| `ep1-v6-hop4` | `(4, 90, 0, 28)` | 71.67b | 72.61b | 102.40b / 102.40b (CNS cap) | **79.34b / 81.23b** |

**Key takeaway:** `P1` is permanently capped at **~71–73b** in Model Q1 (due to $\frac{1}{2}\log_2 p^3 = 96$b algebraic ceiling and 85.3b BLAKE3 BHT cap) and **collapses to 78.8–83.3b** as soon as NIST `MAXDEPTH` is raised from $2^{40}$ to $2^{64}$.

### 3.3 Candidates `P2` (100b Q1), `P3` (128b Q1), and `UD-128` Over `Goldilocks^5` + `BLAKE2b-512` (64B) + Stage-1 Pinning

| Profile | Params `(lb,q,0,qpow)` | Q1 `CertiFRI J` (`C1=4,C2=27`) | Q1 `BCHKS25` (`C1=4,C2=27`) | Q1 `CertiFRI J` (`C1=32,C2=128`) | `ixvm-2p23` Size (pin) | `aggr-2p22` Size (pin) | `ep1-v6` Size (pin) | `ep1-v6-zk` Size (pin) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| **P2-lb2** | `(2, 185, 0, 28)` | 105.17b | 105.28b | 103.67b | 44.03 MiB | 17.26 MiB | 1.77 MiB | 1.92 MiB |
| **P2-lb3** | `(3, 120, 0, 28)` | 102.78b | 102.86b | 101.28b | 29.70 MiB | 11.76 MiB | 1.26 MiB | 1.37 MiB |
| **P2-lb4** | `(4, 90, 0, 28)` | 102.84b | 102.89b | 101.34b | 23.11 MiB | 9.24 MiB | 1.03 MiB | 1.12 MiB |
| **P3-lb2** | `(2, 244, 0, 28)` | 128.08–128.37b | 131.37–131.68b | 126.58–126.87b | 57.10 MiB | 22.32 MiB | 2.26 MiB | 2.46 MiB |
| **P3-lb3** | `(3, 162, 0, 28)` | 128.18–128.51b | 131.26–131.49b | 126.68–127.01b | 39.14 MiB | 15.49 MiB | 1.66 MiB | 1.81 MiB |
| **P3-lb3+** | `(3, 166, 0, 28)` | 129.24–129.55b | 132.61–132.98b | 127.74–128.05b | 40.03 MiB | 15.83 MiB | 1.70 MiB | 1.85 MiB |
| **P3-lb4** | `(4, 122, 0, 28)` | 128.27–128.63b | 131.41–131.68b | 126.77–127.13b | 30.31 MiB | 12.10 MiB | 1.34 MiB | 1.46 MiB |
| **P3-lb4+** | `(4, 126, 0, 28)` | 129.42–129.90b | 132.81–133.41b | 127.92–128.40b | 31.21 MiB | 12.45 MiB | 1.38 MiB | 1.51 MiB |
| **P3-lb5** | `(5, 98, 0, 28)` | 128.16–128.68b | 131.21–131.68b | 126.66–127.18b | 25.05 MiB | 10.09 MiB | 1.16 MiB | 1.26 MiB |
| **P3-lb5+** | `(5, 102, 0, 28)` | 129.45–130.05b | 133.13–133.49b | 127.95–128.55b | 25.96 MiB | 10.46 MiB | 1.20 MiB | 1.31 MiB |
| **UD-128** | `(2, 340, 0, 28)` | 128.08b (UD) | 136.56b (J) | 126.58b (UD) | 78.42 MiB | 30.59 MiB | 3.08 MiB | 3.35 MiB |

*(Note: Under Model Q2 `CNS + D=2^40`, every P3 profile hits the 204.80b CNS collision ceiling. Exact minimum query counts clearing all 11 integer `CertiFRI` proof hypotheses with `(3/4)/2^E` budget are given in Section 7 / E6.)*

---

## 4. Experiments E2, E3, and E5: CPU Benchmarks (`Goldilocks^5`, `BLAKE2b-512`, Stage-1 Pinning)

Prototype built in scratch copy of `CertiFRI` `7712efe9ea` (`ExtVal5 = BinomialExtensionField<Goldilocks, 5>`, $X^5 - 3$, RFC 7693 `DomainBlake2b512` via `blake2b_simd` with 16-byte `personal` domain separation and `[u64; 8]` digests matching `CertiFri.P3.Digest64`).  
**KAT verification:** All 6 RFC 7693 `BLAKE2b-512` KATs from `CertiFriP3/Blake2b.lean` passed bit-for-bit.

Command executed:
```bash
MULTI_STARK_PHASE_TIMERS=1 /home/arthur/ix/target/release/pq-bench
MULTI_STARK_PHASE_TIMERS=1 /home/arthur/ix/target/release/pq-bench --ixvm-only
```

### 4.1 E3a: Standalone CPU Merkle Tree Build (32 Goldilocks cols = 256B/row)

| Rows | Threads | BLAKE3-256 (leaf / tree / total) | BLAKE2b-512 (leaf / tree / total) | Ratio (B2b / B3) |
|---|---:|---|---|---:|
| $2^{20}$ | 64T | `0.0111s / 0.0102s / 0.0212s` | `0.0052s / 0.0125s / 0.0177s` | **0.83×** (B2b faster!) |
| $2^{20}$ | 1T | `0.442s` total | `0.363s` total | **0.82×** (B2b faster!) |
| $2^{22}$ | 64T | `0.0268s / 0.0242s / 0.0511s` | `0.0197s / 0.0338s / 0.0535s` | **1.05×** |

**Why BLAKE2b-512 matches or beats BLAKE3 on CPU:** `blake2b_simd` exploits AVX-512 and processes 128-byte blocks (2 compressions per 256B leaf row vs 4 compressions for BLAKE3's 64-byte blocks).

### 4.2 E3b: Standalone CPU Query PoW Grinding (64T Parallel)

| PoW bits | BLAKE3-256 Throughput & $E[2^w]$ | BLAKE2b-512 Throughput & $E[2^w]$ | Rate Ratio |
|---:|---|---|---:|
| 20b | 159.5 MH/s (`E[2^20] = 0.007s`) | 140.8 MH/s (`E[2^20] = 0.007s`) | 1.13× |
| 24b | 160.1 MH/s (`E[2^24] = 0.105s`) | 153.4 MH/s (`E[2^24] = 0.109s`) | 1.04× |
| 28b | 162.9 MH/s (`E[2^28] = 1.648s`) | 152.5 MH/s (`E[2^28] = 1.760s`) | **1.07×** |

### 4.3 E2 + E3c: Scaled Synthetic Multi-Circuit AIR ($2^{20}$ rows, degree-5 + 16 LogUp lookups)

**Critical Engineering Finding (Unoptimized vs. Stack Fast-Path `d=5`):**  
In `CertiFRI` PR #9's `multi-stark/src/lookup.rs`, `for_each_logup_constraint_value` has stack-allocated fast paths for `d ∈ {1, 2, 3}` and falls back to a heap-allocating `Vec<Vec<A>>` loop for `d ≥ 4`. On $2^{20}$ rows across 64 threads, that fallback caused a **`6.17×` quotient slowdown** (`0.487s → 3.006s`, total `4.560s` = `2.91×` P0). Adding an allocation-free stack `[A; 5]` fast path for `d = 5` eliminated the regression immediately (`quotient = 0.765s`, **`1.55×` P0**, total `2.329s` = **`1.47×` P0**):

| Config ($2^{20}$ rows, 1 shard) | `stage1` | `s2` | `quotient` | `fri` | Total Prove | vs P0 | Verify | Proof Size | RSS |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `P0`: `Fp^3 + BLAKE3` `(2,128,0,20)` | 0.177s | 0.523s | 0.494s | 0.270s | **1.585s** | 1.00× | 8.19ms | 720.1 KiB | 1,874 MiB |
| `E2-iso` (unopt heap fallback) | 0.177s | 0.720s | *3.006s* | 0.506s | *4.560s* | *2.91×* | 9.61ms | 808.2 KiB | 1,866 MiB |
| **`E2-iso`: `Fp^5 + BLAKE3` `(2,128,0,20)` (stack `d=5`)** | 0.177s | 0.719s | **0.765s** | 0.520s | **2.329s** | **1.47×** | 9.59ms | 808.2 KiB | 1,834 MiB |
| **`E3-iso`: `Fp^3 + BLAKE2b` `(2,128,0,20)`** | 0.215s | 0.555s | 0.532s | 0.396s | **1.847s** | **1.17×** | 8.03ms | 1,278.4 KiB | 1,906 MiB |
| **`E2+E3`: `Fp^5 + BLAKE2b` `(2,128,0,20)`** | 0.224s | 0.761s | 0.799s | 0.568s | **2.548s** | **1.61×** | 10.31ms | 1,353.4 KiB | 1,827 MiB |
| `P2-lb2`: `Fp^5 + BLAKE2b` `(2,185,0,28)` pin | 0.211s | 0.769s | 0.767s | 1.650s* | 3.708s | 2.34× | 15.20ms | 1,858.1 KiB | 1,963 MiB |
| `P3-lb2`: `Fp^5 + BLAKE2b` `(2,244,0,28)` nopin | 0.221s | 0.768s | 0.825s | 1.108s* | 3.116s | 1.97× | 18.60ms | 2,328.8 KiB | 1,852 MiB |
| `P3-lb2`: `Fp^5 + BLAKE2b` `(2,244,0,28)` pin | 0.217s | 0.767s | 0.815s | 1.111s* | 3.222s | 2.03× | 19.63ms | 2,330.8 KiB | 1,884 MiB |
| `P3-lb3`: `Fp^5 + BLAKE2b` `(3,162,0,28)` pin | 0.390s | 0.910s | 1.297s | 2.533s* | 5.600s | 3.53× | 14.08ms | 1,824.7 KiB | 1,980 MiB |
| `P3-lb4`: `Fp^5 + BLAKE2b` `(4,122,0,28)` pin | 0.732s | 1.181s | 2.223s | 2.378s* | 7.307s | 4.61× | 11.34ms | 1,570.1 KiB | 2,276 MiB |
| `UD128`: `Fp^5 + BLAKE2b` `(2,340,0,28)` nopin | 0.213s | 0.767s | 0.735s | 0.996s* | 2.899s | 1.83× | 25.10ms | 3,065.4 KiB | 2,148 MiB |

*\*Note: `fri` at `qpow=28` includes a random geometric draw with expected grinding time `E[2^28] = 1.76s` on 64T.*

### 4.4 E2 / E3d / E5: Real 234-Circuit IxVM Benchmark (`nat-add-comm.ixf`, 1 Shard & 4 Shards)

Fixture: `IxVM/IxVM/fixtures/nat-add-comm.ixf` on pinned 0.7 IxVM artifact `d3e932a7…` (`active_circuits = 234/247`, `max_h = 2^16`, `total_cells = 4,260,822`, `active_pre+main_cols = 14,454`).

| Config (`nat-add-comm.ixf`) | Shards | Non-PoW (`s1+s2+q`) | Total Prove* | Verify | Proof Size | Pin Bytes | RSS |
|---|---:|---:|---:|---:|---:|---:|---:|
| `P0`: `Fp^3+BLAKE3 (2,128,0,20)` | 1 | 0.718s | **1.031s** | 105.4ms | 23.20 MiB | 0 | 793 MiB |
| `E2-iso`: `Fp^5+BLAKE3 (2,128,0,20)` | 1 | 0.829s (**1.15×**) | **1.182s** (**1.15×**) | 247.7ms | 28.87 MiB | 0 | 891 MiB |
| `E3-iso`: `Fp^3+B2b512 (2,128,0,20)` | 1 | 0.953s (**1.33×**) | **1.306s** (**1.27×**) | 157.0ms | 23.55 MiB | 0 | 945 MiB |
| `E2+E3`: `Fp^5+B2b512 (2,128,0,20)` | 1 | 1.064s (**1.48×**) | **1.464s** (**1.42×**) | 568.7ms | 29.21 MiB | 0 | 1,115 MiB |
| `P2-lb2`: `Fp^5+B2b512 (2,185,0,28)` pin | 1 | 1.054s | 2.057s | 1,034.2ms | 41.83 MiB | 564.6 KiB | 1,121 MiB |
| `P2-lb3`: `Fp^5+B2b512 (3,120,0,28)` pin | 1 | 1.419s | 2.944s | 677.3ms | 28.17 MiB | 564.6 KiB | 1,595 MiB |
| `P3-lb2`: `Fp^5+B2b512 (2,244,0,28)` nopin | 1 | 1.018s | 1.919s | 1,050.6ms | 53.74 MiB | 0 | 1,536 MiB |
| `P3-lb2`: `Fp^5+B2b512 (2,244,0,28)` pin | 1 | 1.051s | 1.813s | 1,333.9ms | 54.29 MiB | 564.6 KiB | 1,408 MiB |
| **`P3-lb3`: `Fp^5+B2b512 (3,162,0,28)` pin** | 1 | **1.480s** | **4.593s** | **901.2ms** | **37.10 MiB** | **564.6 KiB** | **1,571 MiB** |
| `P3-lb4`: `Fp^5+B2b512 (4,122,0,28)` pin | 1 | 2.207s | 9.731s* | 686.9ms | 28.71 MiB | 564.6 KiB | 2,047 MiB |
| `UD128`: `Fp^5+B2b512 (2,340,0,28)` nopin | 1 | 1.008s | 1.714s | 1,449.5ms | 74.01 MiB | 0 | 2,048 MiB |
| **E5 4-shard:** `P3-lb2 nopin (2,244,0,28)` | 4 | 4.072s | 12.306s | 4,213.3ms | 214.91 MiB | 0 | 2,051 MiB |
| **E5 4-shard:** `P3-lb2 pin (2,244,0,28)` | 4 | 4.086s | 12.169s | 5,320.5ms | 217.20 MiB | 2.21 MiB | 1,508 MiB |
| **E5 4-shard:** `P3-lb3 pin (3,162,0,28)` | 4 | **5.741s** | **13.088s** | **3,585.9ms** | **148.39 MiB** | **2.21 MiB** | **2,386 MiB** |
| **E5 4-shard:** `UD128 nopin (2,340,0,28)` | 4 | 4.059s | 17.170s | 5,826.7ms | 295.97 MiB | 0 | 2,313 MiB |

*\*Note on random 28-bit PoW variance: `P3-lb4` 1-shard drew an unlucky `fri=7.45s` PoW nonce (vs `E[2^28]=1.76s`). Non-PoW time (`s1+s2+q`) isolates the true deterministic scaling: `P3-lb3` is only `1.41×` `P3-lb2`, while `P3-lb4` is `2.10×` `P3-lb2`.*

**E5 Verdict (Stage-1 Pinning vs. UD Queries):**
- On real 4-shard IxVM, Stage-1 pinning (`P3-lb2 pin` vs `nopin`) adds **0.3% non-PoW prover time** (`4.086s` vs `4.072s`) and **1.0% proof size** (`+564.6 KiB/shard`; `+604 KiB/shard` when all 247 circuits are active).
- Compared to avoiding pinning via `UD128 (2,340,0,28)`, **`P3-lb3 pin` cuts proof size in HALF (`148.4 MiB` vs `296.0 MiB`), cuts CPU verify time by 38% (`3.59s` vs `5.83s`), and cuts recursive-verifier hashing by 48% (Section 5)**.

---

## 5. Experiment E4 (CRITICAL): In-Circuit Aiur Recursive Verifier Cost

### 5.1 Aiur Gadget Calibration & Bit-for-Bit Verification
Calibrated directly against the compiled `Blake3::compress` circuit (#3 of pinned 0.7 `recursion-2p22.json`: `main = 2,382`, `lookups = 931`, `stage2(Fp^3) = 699`, `zeros = 227`, `max_degree = 5`, `group = 4`) and verified bit-for-bit in `scratch/e4/verify_aiur_gadgets.py`:

1. **`BLAKE2b-512::compress` in Aiur reuses 100% of existing `UInt8` lookup tables (ZERO new fixed tables!):**
   - Represent each 64-bit word as two 32-bit halves `(lo: U32, hi: U32)` (`8` checked bytes). Both `lo` and `hi` 3-input sums fit cleanly in Goldilocks (`< 3 · 2^32 + 2 < p`) with degree-3 carry checks (`c ∈ {0, 1, 2}`), identical to `UInt32::add3`.
   - Of BLAKE2b's four rotations `(32, 24, 16, 63)`:
     - `rotr 32`, `rotr 24`, `rotr 16` are **FREE byte permutations** fused with existing `UInt8::xor_check_right`.
     - `rotr 63 ≡ rotl 1` uses the **EXACT EXISTING** `UInt8::xor_split7_check_right` + `UInt8::join7` table (`pair_xor_parts7 = (x/128, (x%128)*2)` in `Aiur/Aiur/Library/U8.lean:114`)!
   - Verified bit-for-bit against `hashlib.blake2b` on 5 test vectors (including 16-byte `personal` domain separation): **3,216 `UInt8` lookups** and **768 degree-3 carry checks** per 128-byte compression call.
   - Splitting the 12 rounds into **4 rows of 3 rounds** keeps `mainWidth ≈ 2,050` (smaller than `Blake3::compress`'s 2,382 columns!) and max degree 5.

| In-Circuit Hash Gadget (Aiur) | Block | Lookups / Call | Trace Cells / Call (`main+s2+q`) | Calls / 2-to-1 Node | Cells / Merkle Node | Cells / 256B Leaf Row |
|---|---:|---:|---:|---:|---:|---:|
| `BLAKE3-256` (`Fp^3`, shipped) | 64 B | 931 (exact) | 3,093 | 1 | 3,093 (1.00×) | 12,372 (1.00×) |
| **`BLAKE2b-512` (`Fp^5`, 12r, U8)** | **128 B** | **3,216 (exact)** | **12,207** | **1** | **12,207 (3.95×)** | **24,414 (1.97×)** |
| `SHA-512` (`Fp^5`, 80r, U8) | 128 B* | ~10,800 | ~41,100 | 2 (17B pad!) | ~82,200 (26.6×) | ~123,300 (9.97×) |
| `SHA3-512` (`Fp^5`, 24r, 72B rate) | 72 B | ~9,600+ | ~36,600+ | 2 (rate<128B) | ~73,200+ (23.7×) | ~146,400 (11.8×) |

**Result:** `BLAKE2b-512` beats `SHA-512` and `SHA3-512` by **~6–7× in-circuit**, requires zero new lookup tables, and costs only **`1.97×` per byte of wide leaf data** (because its 128B block halves leaf compression calls!).

2. **`Goldilocks^5` ($X^5 - 3$) in Aiur:**
   - **Multiplication (`eg5_mul`):** Split-Karatsuba (`2+3` split reusing $a_4 b_4$) uses **14 base Goldilocks multiplications** (vs 6 for `Fp^3` = `2.33×`, 0 lookups; verified on 1,000/1,000 random pairs).
   - **Inversion (`eg5_inv_nonzero`):** Hinted `goldilocks.ext5_inverse` + 1 `eg5_mul(a, inv) == [1,0,0,0,0]` check costs **only 14 base multiplications** (cheaper than a 5×5 adjugate norm and identical soundness pattern to `gl_inv_nonzero`).

### 5.2 End-to-End Recursive Verifier Compression & Trace-Height Budget (`ixvm-2p23` & `aggr-2p22`)

| Profile | Verify `ixvm-2p23` Comps (Leaf / Tree / FRI / Trans) | Total Comps | Hash Cells (M) | vs `P0` | 1-Proof Hash Rows (4r/call) | 2-to-1 Aggr Rows | Fits $2^{22}$? |
|---|---|---:|---:|---:|---:|---:|:---:|
| `P0`: `Fp3+B3 (2,128)` | 398k / 9.7k / 22.5k / 18.0k | 448,660 | 1,387.7M | 1.00× | 448,660 ($2^{19}$) | 897,320 ($2^{20}$) | Yes |
| `P2`: `Fp5+B2b (2,185)` pin | 336k / 13.7k / 30.7k / 21.9k | 402,552 | 4,913.9M | 3.54× | 1,610,208 ($2^{21}$) | 3,220,416 ($2^{22}$) | Yes |
| `P2`: `Fp5+B2b (3,120)` pin | 218k / 9.7k / 23.6k / 21.9k | 273,340 | 3,336.7M | 2.40× | 1,093,361 ($2^{21}$) | 2,186,722 ($2^{22}$) | Yes |
| `P3`: `Fp5+B2b (2,249)` pin | 453k / 17.9k / 39.4k / 22.0k | 531,826 | 6,492.0M | 4.68× | 2,127,305 ($2^{22}$) | **4,254,610 ($2^{23}$)** | **NO!** |
| **`P3`: `Fp5+B2b (3,165)` pin** | **300k / 13.0k / 31.0k / 21.9k** | **365,833** | **4,465.7M** | **3.22×** | **1,463,333 ($2^{21}$)** | **2,926,666 ($2^{22}$)** | **YES!** |
| `P3`: `Fp5+B2b (4,124)` pin | 225k / 10.5k / 26.7k / 21.9k | 284,581 | 3,473.9M | 2.50× | 1,138,325 ($2^{21}$) | 2,276,650 ($2^{22}$) | Yes |
| `UD`: `Fp5+B2b (2,340)` nopin | 618k / 23.8k / 51.2k / 17.2k | 710,049 | 8,667.6M | 6.25× | 2,840,196 ($2^{22}$) | 5,680,392 ($2^{23}$) | **NO!** |

Verifying `aggr-2p22` child proofs (internal tree nodes):
- `P0 (2,128)`: `182,802` comps → 2-to-1 Aggr = `365,602` rows ($2^{19}$).
- **`P3 (3,165)` pin**: `156,264` comps → 2-to-1 Aggr = **`1,250,112` rows ($2^{21}$)** (`3.37×` P0 hash cells, fits cleanly in $2^{21}$ — half of the $2^{22}$ ceiling!).
- Stage-1 pinning overhead inside the recursive verifier: only **`4,719` BLAKE2b compressions** on `ixvm-2p23` (`1.3%` of total compressions) and **`1,862`** on `aggr-2p22` (`1.2%`).

**CRITICAL E4 DISCOVERY:** Under 128-bit PQ (`P3`), **`lb = 2` spills 2-to-1 Aggregation of `ixvm-2p23` leaves past $2^{22}$ into $2^{23}$**, doubling aggregation cost and RAM. **Switching inner layers to `lb = 3` (`q = 165–173`) cuts recursive hashing by 31%, keeps 2-to-1 Aggregation cleanly inside $2^{22}$ (and internal Aggr nodes inside $2^{21}$!), cuts leaf proof size by 32%, and adds only `1.41×` non-PoW prover time on leaf proofs.**

---

## 6. Experiment E6: Exact-Integer `CertiFRI` $\mathbb{F}_{p^5}$ Proof-Machinery Feasibility

Command executed:
```bash
python3 scratch/e6/check_certifri_fp5.py
python3 scratch/e6/find_min_q.py
```

Evaluated all 11 exact integer hypotheses from `CertiFRI` PR #9 (`GoldilocksExt3Soundness.lean`, `GoldilocksExt3MultiAritySoundness.lean`, `GoldilocksExt3JohnsonPinned.lean`, `CertiFri/Stark/Admissible.lean`) ported to $p^5 = (2^{64} - 2^{32} + 1)^5 \approx 2^{320.00}$, using `CertiFRI`'s **existing** `curveListRatioBound` with zero new proximity-gap theorems.

Recall that `CertiFRI`'s per-round budget $\varepsilon_{\mathrm{rbr}} \le \frac{3}{4} \cdot 2^{-E_{\mathrm{rbr}}}$ gives QROM-Q1 soundness:
- $E_{\mathrm{rbr}} = 202 \implies \mathbf{100.21\text{b}}$ Q1 at $C_1=4$; $E_{\mathrm{rbr}} = 205 \implies \mathbf{100.21\text{b}}$ Q1 at $C_1=32$.
- $E_{\mathrm{rbr}} = 258 \implies \mathbf{128.21\text{b}}$ Q1 at $C_1=4$; $E_{\mathrm{rbr}} = 261 \implies \mathbf{128.21\text{b}}$ Q1 at $C_1=32$.

### 6.1 Runtime Cap & Balance Checks (`tensorCapOk` & `balanceKeyOk`)
- **`tensorCapOk` (`Kmax ≤ 32 ∧ Hmax ≤ 32`):** PASSES on all 5 shapes + all 4 EP1 hops across all `lb ∈ {2,3,4,5}` (`ixvm-2p23` has `Kmax = 24`, `Hmax = 25..28`; `ep1-hop2` has `Kmax = 11`, `Hmax = 27..30`).
- **`balanceKeyOk` (`boundsMax < p`):** PASSES on `ixvm-2p23` even up to **4,096 shards** (`rowItemBound = 1.33 × 10^{14} ≪ p = 1.84 × 10^{19}`).

### 6.2 Minimum Queries Where ALL 11 Exact-Integer `CertiFRI` Hypotheses Pass (`margin ≥ 0` on every term)

| Case | $E_{\mathrm{rbr}}$ | `lb` | `qpow` | Min `q` | Optimal $\theta$ | $L$ | `mA` (batch) | `mB` (commit) | `mZ` (OOD) | `mPin` ($z_0$) | `mGam` (LogUp) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `P2-lb3 ixvm (64sh)` | 202 | 3 | 28 | **117** | `363/1024` | 346 | +28.94b | +32.52b | +80.0b | +64.8b | +68.5b |
| `P2-lb4 ep1 (1sh)` | 202 | 4 | 28 | **88** | `257/1024` | 386 | +31.21b | +33.67b | +79.6b | +78.4b | +84.7b |
| `P3-lb2 ixvm (64sh, C1=4)` | 258 | 2 | 28 | **249** | `539/1024` | 11 | +0.05b | +3.64b | +25.6b | +18.9b | +12.5b |
| `P3-lb2 ixvm (64sh, C1=32)` | 261 | 2 | 28 | **263** | `553/1024` | 7 | +0.17b | +3.76b | +22.6b | +17.3b | +9.5b |
| **`P3-lb3 ixvm (64sh, C1=4)`** | **258** | **3** | **28** | **165** | `388/1024` | **14** | **+0.33b** | **+3.92b** | **+24.6b** | **+18.1b** | **+12.5b** |
| **`P3-lb3 ixvm (64sh, C1=32)`** | **261** | **3** | **28** | **173** | `401/1024` | **10** | **+0.27b** | **+3.86b** | **+21.6b** | **+16.2b** | **+9.5b** |
| `P3-lb3 aggr (16sh, C1=4)` | 258 | 3 | 28 | **163** | `384/1024` | 16 | +0.08b | +3.54b | +27.5b | +22.8b | +16.7b |
| **`P3-lb4 ep1-hop4 (C1=4)`** | **258** | **4** | **28** | **123** | `277/1024` | **20** | **+0.22b** | **+2.68b** | **+27.8b** | **+31.0b** | **+28.7b** |
| **`P3-lb4 ep1-hop4 (C1=32)`** | **261** | **4** | **28** | **128** | `287/1024` | **14** | **+0.05b** | **+2.51b** | **+25.3b** | **+29.1b** | **+25.7b** |
| `P3-lb4 ep1-zk (C1=4)` | 258 | 4 | 28 | **124** | `280/1024` | 18 | +0.14b | +2.60b | +27.1b | +30.3b | +27.7b |
| `P3-lb5 ep1-hop4 (C1=4)` | 258 | 5 | 28 | **99** | `201/1024` | 23 | +0.07b | +2.53b | +27.5b | +30.6b | +28.7b |
| `P3-lb5 ep1-hop4 (C1=32)` | 261 | 5 | 28 | **104** | `214/1024` | 15 | +0.12b | +2.58b | +25.1b | +28.9b | +25.7b |
| `P3-lb3 FULL-GL (H=32,K=32)` | 258 | 3 | 28 | **182** | `425/1024` | 7 | +0.04b | +4.04b | +24.6b | +20.3b | +12.5b |
| `P3-lb4 FULL-GL (H=32,K=32)` | 258 | 4 | 28 | **135** | `312/1024` | 8 | +0.03b | +4.03b | +29.0b | +33.8b | +28.7b |

**E6 Verdict:** `CertiFRI`'s existing `curveListRatioBound` + `BatchedLineListCA` + Stage-1-pinned LogUp proof machinery **already closes 128-bit QROM-Q1 on every production Ix layer — including conservative CMS19 $C_1=32$ and full-Goldilocks shape-independent $(H=32, K=32)$ — with zero new proximity-gap proofs required!** Furthermore, `ixvm-2p23` retains positive margins (`mGam = +3.5b`, `mPin = +11.7b`) even at **4,096 shards**.

---

## 7. Summary of Experimental Artifacts

All raw benchmark outputs and reproduction scripts are archived in the conversation scratch directory and can be re-run directly:
- `scratch/e1/e1_results.txt` (complete E1 sweep across 5 shapes × 3 QROM constant regimes)
- `scratch/pq_bench_results.txt` & `scratch/pq_bench_timers.err` (E2/E3a–c before `d=5` stack fast-path)
- `scratch/pq_bench_v2_results.txt` & `scratch/pq_bench_v2_timers.err` (E2/E3a–c after `d=5` stack fast-path)
- `scratch/pq_bench_ixvm_results.txt` & `scratch/pq_bench_ixvm_timers.err` (E2/E3d/E5 real 234-circuit `nat-add-comm.ixf`, 1 & 4 shards)
- `scratch/e4/e4_results.txt` & `scratch/e4/verify_aiur_gadgets.py` (E4 Aiur recursive verifier & bit-exact gadget verification)
- `scratch/e6/e6_results.txt` (E6 exact-integer `CertiFRI` $\mathbb{F}_{p^5}$ feasibility margins)

---

## 8. Post-Implementation End-to-End CPU Benchmarks (`V7Backend` / `V7ZkBackend`)

Measured on the final shipped CPU implementation (`multi-stark` `ap/pq-security` @ `0cea460`, `crates/aiur/src/trace/stark/v7.rs`, `crates/stark-verifier/examples/v7_bench.rs`, `--release --features parallel`) on Intel Xeon 6975P-C (32C/64T), with each mode executed in its own process for uncontaminated `VmHWM` peak RSS.

### 8.1 Real 247-Circuit IxVM (`IxVM/IxVM/fixtures/nat-add-comm.ixf` on pinned `ixvm-d3e932a7…ixa`)

| Mode | Protocol & Params `(lb, q, cpow, qpow, mla, lfp)` | Setup | Witness | Prove | Verify | Proof Size | Peak RSS (`VmHWM`) | vs `v6` Prove / Size |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| **`v6`** (baseline) | `Fp^3` + BLAKE3-256 `(2, 128, 0, 20, 1, 0)` | 0.449s | 0.013s | **1.067s** | 105.70ms | **23.20 MiB** (`24,322,226 B`) | 801.4 MiB | `1.00× / 1.00×` |
| **`v7-same`** (primitive Δ) | `Fp^5` + BLAKE2b-512 + pin `(2, 128, 0, 20, 1, 0)` | 0.447s | 0.024s | **1.358s** | 274.16ms | **29.74 MiB** (`31,182,275 B`) | 1021.1 MiB | **`1.27× / 1.28×`** |
| **`v7-inner-nopow`** | `Fp^5` + BLAKE2b-512 + pin `(3, 174, 0, 0, 1, 0)` | 0.453s | 0.024s | **1.753s** | 360.29ms | **38.77 MiB** (`40,653,555 B`) | 1546.8 MiB | **`1.64× / 1.67×`** |
| **`v7-inner`** (**128b PQ**) | `Fp^5` + BLAKE2b-512 + pin `(3, 174, 0, 28, 1, 0)` | 0.456s | 0.027s | **3.099s** | **359.43ms** | **38.76 MiB** (`40,640,371 B`) | 1547.1 MiB | **`2.90× / 1.67×`** |

### 8.2 Real Aiur In-Circuit `v7` Primitives (`MultiStark/V7Program.lean`, `V7Entry::verify_v7_roundtrip`)

Exercises RFC 7693 `BLAKE2b-512` (`UInt8` table reuse), `GoldilocksExt5` Karatsuba mul & hinted inverse, `v7_merkle_step`, `v7_batch_sample_ext5`, and `v7_deep_accum` inside Aiur, proved and verified end-to-end on CPU:

| Mode | Protocol & Params `(lb, q, cpow, qpow, mla, lfp)` | Setup | Witness | Prove* | Verify | Proof Size | Peak RSS (`VmHWM`) |
|---|---|---:|---:|---:|---:|---:|---:|
| **`v6`** (baseline) | `Fp^3` + BLAKE3-256 `(2, 128, 0, 20, 1, 0)` | 0.034s | 0.003s | 0.127s | 20.85ms | 5.56 MiB (`5,831,929 B`) | 262.4 MiB |
| **`v7-same`** | `Fp^5` + BLAKE2b-512 + pin `(2, 128, 0, 20, 1, 0)` | 0.031s | 0.005s | 0.190s | 59.11ms | 6.58 MiB (`6,900,113 B`) | 389.8 MiB |
| **`v7-inner-nopow`** | `Fp^5` + BLAKE2b-512 + pin `(3, 174, 0, 0, 1, 0)` | 0.040s | 0.006s | 0.265s | 77.43ms | 8.54 MiB (`8,959,201 B`) | 699.6 MiB |
| **`v7-inner`** (**128b PQ**) | `Fp^5` + BLAKE2b-512 + pin `(3, 174, 0, 28, 1, 0)` | 0.042s | 0.006s | 0.621s | 77.79ms | 8.54 MiB (`8,951,585 B`) | 702.7 MiB |
| **`v7-ep1`** (**128b PQ 8-ary**) | `Fp^5` + BLAKE2b-512 + pin `(4, 130, 0, 28, 3, 8)` | 0.063s | 0.006s | 5.677s | 60.23ms | 6.32 MiB (`6,624,109 B`) | 1607.4 MiB |
| **`v7-zk-ep1`** (**128b PQ ZK 8-ary**) | `v7-zk` (`256b` salts, $W_R=8$, `2×` coset) `(4, 130, 0, 28, 3, 8)` | 0.122s | 0.006s | 4.205s | 61.94ms | 6.93 MiB (`7,264,653 B`) | 5777.6 MiB |

*\*Note: 28-bit query PoW grinding (`qpow=28`) follows an exponential runtime distribution (mean ~2–3s on 64 threads), which dominates total prove time on small programs like `aiur-v7-primitives` (`0.36s–5.4s` variance) and adds ~1.35s on `ixvm-nat-add-comm` (`1.753s` non-PoW → `3.099s` total).*

Reproduce with:
```bash
cargo build --release --offline -p stark-verifier --features parallel --example v7_bench
for m in v6 v7-same v7-inner-nopow v7-inner; do
  target/release/examples/v7_bench "$m" --ixvm .lake/aiur/ixvm-d3e932a73b0f3d1cabdba511bd5e313bbfcaa2f502dd4a17856bf70c1de18790.ixa IxVM/IxVM/fixtures/nat-add-comm.ixf
done
```
