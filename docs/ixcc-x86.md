# IxCC x86-64: Features, Soundness, Architecture Profiles & Performance

`ixcc` is Ix's certified Lean-to-x86-64 compiler, implemented in Lean 4 (`4.34.1`) with zero native externs. It compiles content-addressed Lean kernel terms (`Ixon v5`) directly to Linux x86-64 ELF64 executables (`ET_EXEC`) and relocatable objects (`ET_REL`) with **no external assembler, linker, or C library (`as`, `ld`, `libc`)**, producing self-verifying proof-carrying binaries anchored to the certified Lean kernel (`IxCK`).

This document gives a high-level overview of what IxCC x86-64 compiles today, what its machine-checked theorems guarantee (and what remains in the TCB), how its x86-64 target profiles are structured, and how its certified binaries perform against CompCert, CakeML, Lean 4, OCaml, Koka, Rust, Clang, and GCC.

For authoritative specifications and raw evidence, see:
- **Formal claim & theorem inventory:** [IxCC/docs/release-0.5-claim.md](../IxCC/docs/release-0.5-claim.md)
- **Top-down auditor roadmap:** [IxCC/docs/reviewer-guide.md](../IxCC/docs/reviewer-guide.md)
- **Compiler internals:** [IxCC/docs/compiler-design.md](../IxCC/docs/compiler-design.md)
- **Full per-fixture benchmark tables:** [docs/ixcc-bench-results.md](ixcc-bench-results.md)

---

## 1. Architecture & Pipeline

IxCC uses a **Produce-and-Recheck** (translation-validation-first) architecture: untrusted optimization and allocation heuristics emit compact certificates/hints, and small, total, kernel-proved validators replay and verify every step from the committed `Ixon` environment down to raw ELF64 machine bytes.

```
Ixon v5 closure + IxCK kernel acceptance
  │
  ▼  Src.KernelFront (canonical relevance + equation theorems)
Src ─► Lam ─► Anf (P0–P8 closed-world defunctionalisation & specialisation)
  │
  ▼  Fir ─► Own (Perceus RC, uniqueness, borrowing, cell reuse / FBIP)
Cfg ─► Lir (Lir.Opt: GVN, LICM, BCE, 4× strip-mine unroll, structural inlining, if-conv)
  │
  ▼  Xv ─► Xl (14-GPR IRC allocation + validator, CarryChain ADX/BMI2, RegSimd SSE2)
X86 (345-row table, RelaxShortK rel8, 16B loop alignment, StreamCompact)
  │
  ▼  ELF64 writer + self-contained .ix.cert trailer (zero as / ld / libc)
Static ET_EXEC (--exe / --stdin / --machine) or ET_REL (-o)  ──►  ixcc verify-exe / check-cert
```

---

## 2. Features

### What Compiles Today (Release 0.5)

- **Language & types:**
  - First-order and closed-world higher-order Lean 4 programs (via P8 defunctionalisation, inlining, and specialisation).
  - `Nat` (unified arbitrary-precision counted-cells Mode `0x03`, combining 63-bit tagged fixnum fast paths with the certified pure-Lean `IxMP.Nat` numeric library for Karatsuba, Toom-3, Burnikel-Ziegler division, and Lehmer GCD).
  - Fixed-width machine words (`UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize`).
  - General inductive types (constructors up to 254 scanned fields), monomorphic unboxed scalar arrays, and `ByteArray`.
  - Recursion and library replacements through kernel-checked equation theorems (`ix/compile-equations/2`).
- **Memory management & ownership:**
  - **Certified Perceus-style RC + FBIP (`--rc on`, `--rc auto`):** Deterministic, pause-free single-threaded reference counting with in-place cell reuse, O1 written contracts, O2 deep-unique count-free static deallocation (`freeDeep`/`freeLeaf`/`resetD`), and Pareto cost-gate dispatch.
  - **Counted-cells (`Mode 0x03`):** Self-contained grounded counted-cells verifier with `below63` RC count-marker elision, `CellsAsserts`, and unconditional `OutsideSegments` trailer preservation (`IxCC.Exe.Cells.Kept`).
- **Verified optimizations & x86-64 code generation:**
  - `Lir.Opt` (certified via `OptReplay`): GVN, LICM, loop bounds-check elimination (BCE), post-BCE 4× strip-mine unrolling, if-conversion (`cmov`), helper/tail/self inlining, and odd-loop versioning.
  - 14-GPR iterated register coalescing (`allowRbp`), multi-block shrink-wrapping, 16-byte loop alignment, and compact `rel8` jump relaxation (`RelaxShortK`).
  - Register-resident 128-bit SSE2 vectorization (`VecReg`/`RegSimd`/`RegSimdMulti`) with lane canonicalization (`pshufd`).
  - 345-row x86-64 instruction table covering baseline x86-64 + SSE2, SSSE3 (`pshufb`), SSE4.2 (`popcnt`), ABM/BMI1 (`lzcnt`/`tzcnt`), BMI2 (`mulx`, `rorx`, `shlx`, `shrx`, `sarx`), windowed ADX dual-carry chains (`adcx`, `adox`), AES-NI, and `pclmulqdq` (plus a verified 17-instruction 256-bit AVX2 encoder/semantics module in `IxCC.X86.Avx2`).
- **Output formats & verification:**
  - **Standalone static Linux ELFs (`--exe`):** Zero-libc, zero-dynamic-linker binaries with embedded Mode `0x03` (grounded counted-cells) `.ix.cert` trailers checked by `ixcc verify-exe` (earlier Modes `0x01`/`0x02` have been removed).
  - **Root interfaces:** Up to 5 `Nat` argv arguments (plain `--exe`), arbitrary `ByteArray` on standard input (`--exe --stdin`), or relocatable `.o` objects (`-o`, checked by `ixcc check-cert` or direct-object grounding gates; first-order data and `String` results).
  - **Ring-0 PCC (`IxCC.Ring0`):** Base-tier portable proof-carrying code admission with definition assertions (`@[no_alloc]`, `@[no_rc]`, `@[bounded_stack]`).

### Explicitly Refused or Outside the 0.5 Claim

- **Refused at CLI (exit 2):** Retired `--rc off`, `--shape-only`, `--cert-mode`, `--machine`, `--dump-ir fir`, `--bignat` / `--bignat-lib` (superseded by built-in certified `IxMP.Nat`), `thread-exe` / `--threads`, and `--isa avx512 --exe` without `--no-embed-cert` (the `.ix.cert` trailer currently encodes `x86_64-base` and `x86_64-modern` only).
- **Root / type boundaries:** Direct `String` parameters are refused at the binary entry boundary (no x86-64 shell UTF-8 validator to justify `String`'s erased `IsValidUTF8` proof), **however UTF-8 string input works end-to-end at `--grounded`** by taking `ByteArray` on `--exe --stdin` and calling standard Lean `String.fromUTF8?` (which `ix compile --equations` backs with the kernel-checked `IxStringEquations.ByteArray_validateUTF8` equation). `String` and general constructor-tree results are grounded for `.o` objects only (refused for `--exe`); arbitrary host IO remains outside the certified fragment.
- **Experimental / advisory (outside the claim):** `--experimental --check-ct` (constant-time taint checker; no constant-time claim is made for IxCC or IxMP) and `--experimental --split-recheck`.
- **1.0 Crypto & ZK library (`sb/ixmp-crypto` branch):** An optional companion branch adds `IxMP.Crypto` — 60 verified, axiom-fenced Lean modules (Goldilocks/Fp5 STARKs & FRI, Poseidon2, SHA-2, Keccak/SHA-3, BLAKE3, X25519/Ed25519, secp256k1/BIP-340, BLS12-381 pairings/KZG10/Groth16/aggregate signatures, ChaCha20-Poly1305, AES-GCM, RFC 9180 HPKE, FrodoKEM-1344, ML-KEM-768, ML-DSA-44) built on `IxMP`.

---

## 3. Soundness, Certification Levels & TCB

### Trust Hygiene

- **Zero trust escapes:** `0 sorry`, `0 admit`, `0` custom `axiom`, `0 unsafe`, `0 native_decide`, `0 bv_decide`, `0` native `@[extern]` / `@[implemented_by]` across the compiler, grounding, and verifier codebase (`IxCC/docs/trusted-externs.json`, checked by `check-trusted-externs --hygiene` and `nm` link audits refusing native BLAKE3).
- **Standard Lean axioms only:** Every headline theorem depends strictly on `[propext, Classical.choice, Quot.sound]`, pinned by **9,446 proof + 641 grounding + 342 target-statement `#print axioms` fences** (`IxCCCorrect/Fence.lean`, `IxCCTests/Fences/`, `nix/ci-coverage.json`).

### Certification Levels

| Level | Flag | Primary File Theorem | What Is Proved About the Shipped ELF Bytes |
|---|---|---|---|
| **Grounded** *(default)* | `--grounded` | `cellsGrounded_shipped_sound_unconditional` (`IxCCCorrect/CellsGroundedSound.lean`), `correctCellsGroundedShippedStdin_unconditional` (`IxCCCorrect/CellsGroundedBytesSound.lean`) | **`LayoutIs ∧ Tier1 ∧ Tier2 ∧ NeverTraps`** on Mode `0x03` counted-cells ELFs (`IxCC.Exe.Cells.Kept`): `IxCK` admits the committed environment (`HasModel`); on every loader state and finite trace, stdout is empty or a prefix of the unique answer that has `SameDenotation` with the kernel term in every set-theoretic model; exit `0` implies the full answer was written; every syscall is in `SysAllowed`; no `Unspecified` CPU state is reached; bytes outside zero-filled segments are `Kept`; and the root never traps. No `SrcEval` or "source goes wrong" escape appears in the statement. |
| **Replay-only** | `--replay-only` | `correctToday_of_verifyExeBytes` (`IxCCCorrect/Today.lean`) | Replay soundness against `SrcEval`, retaining the `goesWrong` escape on stuck inputs. (The earlier `--shape-only` / `ShapedT.lean` and Mode `0x01`/`0x02` routes have been removed.) |

### Honest TCB & Open Soundness Boundaries

Every formal claim is **partial correctness and safety only** (`tiers.total := false`): no theorem claims termination or absence of bounded resource failures (`.heap`, `.stack`).

| TCB Component | Current Status | Notes / Retirement Path |
|---|---|---|
| **Lean 4.34.1 kernel & set-theory universe** | Trusted | Standard kernel soundness + existence of a set-theoretic universe chain (required by `IxCK`'s consistency theorem). |
| **x86-64 ISA semantics (`x86-v0-local-semantics`)** | **Primary technical TCB gap** | IxCC's 345-row instruction model defines `ByteEval` and `Unspecified`. 288 rows are mapped by source inspection to pinned Sail-x86 entry points (`IxCC/docs/x86-reference-model.json`); 57 newer rows (BMI2, ADX, SSSE3, POPCNT, LZCNT, AES-NI, PCLMULQDQ) are unmapped; **no formal Sail-x86 / LNSym equivalence proof is completed yet**. Hardware fidelity is validated empirically by **80,408 / 80,408 differential tests** against live Intel Xeon 6975P-C silicon and LLVM 21.1.2 `llvm-mc`. |
| **Linux ELF loader & syscall envelope** | Modeled (`Loaded`, `Syscall`, `Step`) | Captures single-threaded static `ET_EXEC` startup and minimal syscalls; assumes Linux kernel ABI fidelity. |
| **W^X segment layout** | Shared RX `PT_LOAD[0]` | `.rodata`, `.note.ixcc`, and shell data share read+execute `PT_LOAD[0]` (never writable+executable). Splitting headers/`.rodata` into a `PF_R`-only `PT_LOAD` is planned. |
| **Host `ixcc` binary (Gen-0)** | Untrusted for compilation; trusted only to run `verify-exe` | Compilation is translation-validated on Mode `0x03` (Modes `0x01`/`0x02` have been removed). Retiring Gen-0 host trust waits on a future self-hosted or cryptographically proved verifier. |

---

## 4. Published x86-64 Architecture Profiles

Rather than exposing the 2020 psABI levels (`x86-64-v1`..`v4`) — whose feature boundaries do not match real silicon (e.g., psABI `x86-64-v3` omits 2010-era `AES-NI` and `PCLMULQDQ`, while `x86-64-v4` stops at early Skylake-X AVX-512; see Daniel Lemire's [*The x86-64 levels do not match the hardware*](https://lemire.me/blog/2026/12/09/the-x86-64-levels-do-not-match-the-hardware/)) — IxCC (`--isa base|modern|avx512`, [IsaTarget.lean](../IxCC/IxCC/Xv/Select/IsaTarget.lean), [CellsGrounded.lean](../IxCC/IxCC/Exe/Cert/CellsGrounded.lean)), [flake.nix](../flake.nix#L125), and CI ([action.yml](../.github/actions/setup-rust-toolchain/action.yml)) publish **three hardware-aligned profiles** backed by an instruction-level feature bitmask (`IsaTarget.programFeatures`):

| Profile | Hardware Floor | Feature Bundle | Primary Ix / IxCC / IxMP Acceleration |
|---|---|---|---|
| **`x86_64-base`** *(default / Ring-0 / Valgrind)* | Any 64-bit x86-64 CPU (2003+) | Baseline x86-64 + SSE2 | Universal zero-`SIGILL` portability, Ring-0 PCC, 128-bit SSE2 (`RegSimd` ChaCha20/BLAKE3) |
| **`x86_64-modern`** *(desktop / laptop / Nix portable)* | Intel Broadwell (2014+) / AMD Zen 1 (2017+) | `SSSE3`, `SSE4.2`, `POPCNT`, `LZCNT`, `BMI1`, `BMI2`, `AVX2`, `FMA`, **`ADX`, `AES-NI`, `PCLMULQDQ`** | 256-bit AVX2 (Goldilocks/Poseidon2/NTT/BLAKE3/ChaCha20), `mulx`/`adcx`/`adox` (`IxMP` & ECC), hardware `AES-GCM` (`aesenc`+`pclmulqdq`), fast CRC32/GHASH/JSON (`pshufb`+`pclmulqdq`) |
| **`x86_64-avx512`** *(prover / server / CI `r7i`/`r8i`/`r7a`/`r8a`)* | Intel Ice Lake / Sapphire Rapids & AMD Zen 4 / Zen 5 | `x86_64-modern` + `AVX-512{F,CD,BW,DQ,VL}` + **`VBMI`, `VBMI2`, `BITALG`, `VPOPCNTDQ`, `VNNI`, `IFMA`, `GFNI`, `VAES`, `VPCLMULQDQ`, `SHA-NI`** | 512-bit STARK/FRI proving (Goldilocks/BabyBear/Poseidon2/NTT), 52-bit `IFMA` multi-way ECC/bignums, 4×-wide `VAES`+`VPCLMULQDQ` AES-GCM, `GFNI` bit-matrix ops, `SHA-NI` SHA-256 |

*(Keeping `SHA-NI` in `x86_64-avx512` rather than `x86_64-modern` preserves compatibility with 2015–2020 Intel Skylake–Comet Lake CPUs. Both `--isa base` and `--isa modern` carry full grounded `--exe --embed-cert` shipped-file theorems via `.ix.cert` trailer replay; `--isa avx512 --exe` requires `--no-embed-cert`.)*

---

## 5. Performance Summary

All measurements below are from [docs/ixcc-bench-results.md](ixcc-bench-results.md) on Release `0.5.0` unified Mode `0x03` (`1f917e75` / benchmark snapshot `c4a3bcaaef`), measured on a dedicated idle AWS `r8i.16xlarge` (Intel Xeon 6975P-C, isolated pinned core `CPU 2`, `6,470 / 6,470` valid Suite 1 samples, `0` disturbed attempts, `80,408 / 80,408` live silicon hardware tests PASS) with certified `ixcc compile --rc on --opt --embed-cert` (**`34 / 34` built & verified**: `28 / 34` full grounded Mode `0x03` including all `6 / 6` K5 arbitrary-precision `Nat` benchmarks, `6 / 34` `--replay-only`). Values are geometric means of **`peer time / IxCC time`** (`> 1.00×` means certified IxCC is faster; `sum-loop` is excluded from Clang/GCC/Rust geomeans).

### Headline Comparison vs. Certified & Unverified Compilers (28 Non-GMP RC + 6 K5 Arbitrary-Precision `Nat`)

| Workload Category | Fixtures | vs **CakeML v3479** *(verified ML)* | vs **Lean 4** *(`leanc -O3`)* | vs **OCaml 5.4** | vs **OxCaml 5.4** | vs **Koka 3.2.2** | vs **CompCert 3.16** *(C99 + RC)* | vs **Rust `-O3`** | vs **Clang 21 `-O3`** | vs **GCC 14 `-O3`** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **K1: Scalar & Loops** *(entry, 20 blks)* | 9 | **3.04×** | **3.18×** | **1.61×** | **1.62×** | — | **1.57×** | 0.96× | **1.01×** | 0.86× |
| **K2: Lists & Reuse** *(process, 10 blks)* | 5 | **1.86×** | **1.66×** | **2.82×** | **1.60×** | 0.83× *(4/5)* | 0.94× | 0.97× | 0.87× | 0.85× |
| **K3: Trees & Rewriting** *(process, 10 blks)* | 8 | **1.35×** | 0.84× | 0.91× | 0.79× | **1.05×** *(3/8)* | 0.99× *(6/8)* | **1.19×** | 0.87× | 0.77× |
| **K4: Arrays & Crypto** *(process, 10 blks)* | 6 | **2.71×** | **1.00×** | 0.58× | 0.56× | — | 0.42× | 0.21× | 0.20× | 0.22× |
| **All 28 Non-GMP RC Combined** | **28** | **2.16×** | **1.51×** | **1.22×** | **1.05×** | 0.91× *(7; 1.05× proc.)* | 0.95× *(26)* | 0.73× *(27)* | 0.66× *(27)* | 0.61× *(27)* |
| **K5: Arbitrary-Precision `Nat`** *(pure `NatLib`)* | 6 | **14.72×** *(4/6\*)* | 0.15× | 0.13× | 0.13× | — | 0.11× | 0.11× | 0.11× | 0.11× |
| **All 34 Rungs Combined** | **34** | **2.74×** *(32)* | **1.00×** | 0.82× | 0.73× | 0.91× *(7)* | 0.63× *(32)* | 0.52× *(33)* | 0.48× *(33)* | 0.45× *(33)* |

*\*CakeML timed out past 600 s on `big-fib` and `factorial` (IxCC: `399.8 ms` and `521.2 ms`); K5 peers below `1.00×` FFI-call hand-written `libgmp 6.3.0` assembly.*

### Key Performance Highlights

- **Certified compilers:** Across 28 non-GMP RC workloads, certified zero-`libc` Mode `0x03` IxCC beats **CakeML v3479 by `2.16×`** (and **`14.72×`** across 4/6 completed arbitrary-precision `Nat` workloads, `2.74×` across all 32/34 combined) and lands within **`~5%` of CompCert 3.16 (`0.95×`)** while beating CompCert `1.57×` on K1 scalar recursion and tying `0.99×` on K3 symbolic trees.
- **Unverified functional & systems peers:** Beats **Lean 4 (`1.51×`)**, **OCaml 5.4 (`1.22×`)**, and **OxCaml (`1.05×`)** across all 28 non-GMP benchmarks, ties **Lean 4 (`1.00×`)** across all 34 benchmarks combined without linking `libc` or `libgmp`, beats **Rust `-O3` (`1.19×`)** on K3 symbolic trees and **Clang `-O3` (`1.01×`)** on K1 scalars, and places **`#1` overall across all 11 peers** on `deriv` (`18.09 ms`) and `foldl` (`2.077 s`).
- **Hardware-aligned `--isa modern` uplift:** All `34 / 34` fixtures emit distinct `.o` under `--isa modern` (BMI2/ADX/LZCNT/POPCNT in `NatLib`), accelerating **all `6 / 6` K5 bignum benchmarks (`1.0267×` geomean**, led by `big-mul` `+5.4%` and `big-fib` `+4.3%`) as well as `rbmap` (`+6.1%`), `boyer` (`+3.9%`), and `deriv` (`+2.5%`).
- **Certified `IxMP` word primitives & multi-core `ThreadShell`:** Grounded Mode `0x03` `ixmp-word` outruns Lean 4 by **`56–121×`** (`subBorrowLo` `121.3×`, `addCarryLo` `112.6×`, `mulWideLo` `87.9×`). Across 24 cores, grounded zero-`libc` `ThreadShell` (`6 / 6` PASS, `648 / 648` parity, `Seccomp: 2`, `0.5 MiB` RSS on 4/6) scales **`22.7–23.8×`** on 5/6 kernels and beats **OCaml 5 (`1.23×`)** and **Lean 4 (`1.21×`)** (`mt_nqueens` `#1` overall at `283.2 ms`; `mt_prime_count` ties Clang/Rust `1.00×`; `mt_binarytrees` `2.82–3.34×` faster than C/Rust/OCaml).
- **Standalone zero-`libc` verifier ELF (`OuterCompiled`):** Mode `0x03`-compiled `ep1-claim-tiling2-compact.elf` verifies 4-hop `<500 KiB` Mathlib and frontier proofs in **`40–53 ms`** (`23–30 MiB` RSS) — **`55–72×` faster** than in-process Lean `outerAcceptsStrict` (`2,860.2 ms`).
- **Startup & footprint:** Standalone static zero-`libc` ELFs run in `~530 KiB` baseline RSS on scalar workloads (vs. `8.5–14.5 MiB` for `leanc` and `1.6–2.1 MiB` for dynamic C/Rust).

### Where the Remaining Performance Gap Lives

Unifying onto tagged arbitrary-precision counted-cells `Nat` eliminates 64-bit `Nat` overflow unsoundness and unlocks grounded K5 bignums, while adding tag/overflow checks in tight `Nat`-indexed byte/array loops (K4 `0.20–0.22×` vs. C/Rust `-O3`, K5 `0.11–0.15×` vs. hand-written `libgmp` assembly). Closing this gap toward 1.0 maps onto three concrete levers tracked in [docs/roadmap-0.5-to-1.0.md](roadmap-0.5-to-1.0.md):
1. **Statically bounded `Nat` loop-index unboxing & range elimination** to remove per-iteration tag/overflow checks in K4 byte/array loops and multi-core kernels.
2. **Verified `x86_64-modern` & `x86_64-avx512` vector/crypto codegen** (AVX2, AES-NI, PCLMULQDQ, AVX-512) plus BMI2/ADX limb-loop specialization for `NatLib` / `IxMP`.
3. **K4 scalar/array codegen & code-size hygiene:** Stack-SROA for fixed small states, immutable-load LICM, broader BCE, and sharing specialized `dec`/`reset`/`reuse` routines.

---

## Post-0.5 Roadmap & In-Progress Work

### 1. `.ix.cert` Trailer ISA Encoding Upgrade

Today, `--isa avx512` is formally proved through instruction selection, optimization, and object verification (`check-cert --isa avx512`), and emits the same proved instruction set as `--isa modern`. However, `--isa avx512 --exe --embed-cert` is refused because the `.ix.cert` header currently packs the replay ISA into a single boolean bit (`isaV3 : Bool` in [Cert.lean](../IxCC/IxCC/X86/Exe/Cert.lean#L378-L379)), which can only distinguish `x86_64-base` from `x86_64-modern`.

- [ ] **Widen trailer ISA field (`isaV3 : Bool` → `IsaTarget` / `FeatureSet` tag)** in [X86/Exe/Cert.lean](../IxCC/IxCC/X86/Exe/Cert.lean) and [CellsGrounded.lean](../IxCC/IxCC/Exe/Cert/CellsGrounded.lean) so `base`, `modern`, and `avx512` (or an explicit feature bitmask) all round-trip cleanly.
- [ ] **Update trailer roundtrip and verifier proofs** in [CellsGrounded.lean](../IxCC/IxCC/Exe/Cert/CellsGrounded.lean) and [X86/Exe/Cert/TrailerProof.lean](../IxCC/IxCC/X86/Exe/Cert/TrailerProof.lean) (removing the `.avx512` refusal branch in `CellsGrounded.lean` and `Cli.lean`).
- [ ] **Remove the CLI refusal** in [Cli.lean](../IxCC/IxCC/Cli.lean) and add grounded `--isa avx512 --exe --embed-cert` / `verify-exe` end-to-end tests.

### 2. Verified `x86_64-modern` & `x86_64-avx512` Instruction Lowering

- [ ] **`x86_64-modern` crypto & 256-bit SIMD (building on `IxCC.X86.Avx2`):**
  - Formal `X86.Sem` semantics, VEX encode/decode roundtrip proofs, and `X86.ByteAgree` frame lemmas for **AVX2** 256-bit YMM operations (`vpaddd`, `vpxor`, `vpslld`/`vpsrld`, `vpshufb`, `vpmuludq`, `vmovdqu`) and **AES-NI / PCLMULQDQ** (`aesenc`, `aesenclast`, `aeskeygenassist`, `pclmulqdq`).
  - Gate each op in `IsaTarget.allowsOp` ([IsaTarget.lean](../IxCC/IxCC/Xv/Select/IsaTarget.lean)) under `.modern` and wire into `RegSimd` / `Select.selectFor`.
- [ ] **`x86_64-avx512` EVEX / ZMM & crypto extensions:**
  - Extend `X86.State` and `X86.ByteAgree` with ZMM vector registers and opmask registers (`k0`–`k7`).
  - Formal semantics and 4-byte **EVEX** encode/decode roundtrip proofs for priority prover and crypto instructions:
    - **Prover / NTT / Poseidon2 / BLAKE3:** `vpaddd`, `vpsubd`, `vpmuludq`, `vprold`, `vpxord`, `vpermd`, `vternlogd` (`AVX-512{F,DQ,BW,VL}`), and `vpermb` (`VBMI`).
    - **52-bit multi-way bignum / ECC:** `vpmadd52luq`, `vpmadd52huq` (`AVX-512 IFMA`).
    - **Hashing & symmetric crypto:** `vaesenc`, `vpclmulqdq` (`VAES`/`VPCLMULQDQ`), and `sha256rnds2`, `sha256msg1`, `sha256msg2` (`SHA-NI`).
  - Gate every EVEX and `SHA-NI` op strictly on `.avx512` in `IsaTarget.allowsOp` so `requiredIsaOf` automatically reports `requires: x86_64-avx512` and `verify-exe --isa modern` fails closed.
  - Extend `RegSimd` / vectorization passes to emit verified 512-bit loops under `.avx512`.

### 3. In-Progress Certified Cryptography & Prover Primitives (`IxMP.Crypto`, 1.0 Target)

While **0.5** ships the certified x86-64 compiler and verified multi-precision `IxMP` arithmetic (keeping the Rust prover outside the TCB), pure-Lean verified cryptography and ZK/prover primitives are actively in progress toward **1.0** on top of `IxMP` (currently staged on a companion branch outside the 0.5 release cut). Once paired with the `x86_64-modern` and `x86_64-avx512` lowering work above, these libraries target certified native performance for:

- **Hashes & Merkle commitments:** BLAKE3, SHA-256/SHA-512, Keccak/SHA-3, Poseidon2, and Merkle trees.
- **AEAD & protocols:** AES-GCM, ChaCha20-Poly1305, and HPKE.
- **Elliptic curves, pairings & signatures:** Curve25519 / Ed25519, secp256k1, and BLS12-381 ($\mathbb{F}_q$, $\mathbb{F}_{q^{12}}$, $G_1$, pairings, BLS signatures, KZG/Groth16), backed by specialized fixed-width 256/384-bit arithmetic.
- **Post-quantum lattice cryptography:** ML-KEM and ML-DSA.
- **STARK / FRI components:** NTT and Coset NTT, STARK polynomials, FRI verifier, and MiniSTARK.
