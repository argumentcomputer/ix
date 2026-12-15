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
  - `Nat` (63-bit tagged fixnums on default routes; arbitrary-precision arithmetic through the certified pure-Lean `IxMP` numeric library with Karatsuba, Toom-3, Burnikel-Ziegler division, and Lehmer GCD).
  - Fixed-width machine words (`UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize`).
  - General inductive types (constructors up to 254 scanned fields), monomorphic unboxed scalar arrays, and `ByteArray`.
  - Recursion and library replacements through kernel-checked equation theorems (`ix/compile-equations/2`).
- **Memory management & ownership:**
  - **Certified Perceus-style RC + FBIP (`--rc on`, `--rc auto`):** Deterministic, pause-free single-threaded reference counting with in-place cell reuse, O1 written contracts, O2 deep-unique count-free static deallocation (`freeDeep`/`freeLeaf`/`resetD`), and Pareto cost-gate dispatch.
  - **Counted-cells (`Mode 0x03`):** Self-contained grounded counted-cells verifier with `below63` RC count-marker elision, `CellsAsserts`, and unconditional `OutsideSegments` trailer preservation (`IxCC.Exe.Cells.Kept`).
  - **Immortal bump arena (`--rc off`):** Zero-free region allocation for short-lived pure workloads.
- **Verified optimizations & x86-64 code generation:**
  - `Lir.Opt` (certified via `OptReplay`): GVN, LICM, loop bounds-check elimination (BCE), post-BCE 4× strip-mine unrolling, if-conversion (`cmov`), helper/tail/self inlining, and odd-loop versioning.
  - 14-GPR iterated register coalescing (`allowRbp`), multi-block shrink-wrapping, 16-byte loop alignment, and compact `rel8` jump relaxation (`RelaxShortK`).
  - Register-resident 128-bit SSE2 vectorization (`VecReg`/`RegSimd`/`RegSimdMulti`) with lane canonicalization (`pshufd`).
  - 345-row x86-64 instruction table covering baseline x86-64 + SSE2, SSSE3 (`pshufb`), SSE4.2 (`popcnt`), ABM/BMI1 (`lzcnt`/`tzcnt`), BMI2 (`mulx`, `rorx`, `shlx`, `shrx`, `sarx`), windowed ADX dual-carry chains (`adcx`, `adox`), AES-NI, and `pclmulqdq` (plus a verified 17-instruction 256-bit AVX2 encoder/semantics module in `IxCC.X86.Avx2`).
- **Output formats & verification:**
  - **Standalone static Linux ELFs (`--exe`):** Zero-libc, zero-dynamic-linker binaries with embedded `.ix.cert` trailers (`Mode 0x01` full replay, `Mode 0x02` succinct/ZK envelope, `Mode 0x03` grounded counted-cells) checked by `ixcc verify-exe`.
  - **Root interfaces:** Up to 5 `Nat` argv arguments (plain `--exe`), arbitrary `ByteArray` on standard input (`--exe --stdin`), numeric state machines (`--exe --machine`), or relocatable `.o` objects (`-o`, checked by `ixcc check-cert`, including first-order data and `String` results).
  - **Ring-0 PCC (`IxCC.Ring0`):** Base-tier portable proof-carrying code admission with definition assertions (`@[no_alloc]`, `@[no_rc]`, `@[bounded_stack]`).

### Explicitly Refused or Outside the 0.5 Claim

- **Refused at CLI (exit 2):** Retired `--bignat` / `--bignat-lib` (superseded by certified `IxMP`), `thread-exe` / `--threads`, and `--isa v3 --exe` without `--no-embed-cert` (the `.ix.cert` trailer does not yet encode a non-base ISA tier).
- **Root / type boundaries:** `String` parameters are refused (no UTF-8 entry check); `String` and general constructor-tree results are grounded for `.o` objects only (refused for `--exe`); arbitrary host IO and general strings remain outside the certified fragment.
- **Experimental / advisory (outside the claim):** `--experimental --check-ct` (constant-time taint checker; no constant-time claim is made for IxCC or IxMP) and `--experimental --split-recheck`.
- **1.0 Crypto & ZK library (`sb/ixmp-crypto` branch):** An optional companion branch adds `IxMP.Crypto` — 60 verified, axiom-fenced Lean modules (Goldilocks/Fp5 STARKs & FRI, Poseidon2, SHA-2, Keccak/SHA-3, BLAKE3, X25519/Ed25519, secp256k1/BIP-340, BLS12-381 pairings/KZG10/Groth16/aggregate signatures, ChaCha20-Poly1305, AES-GCM, RFC 9180 HPKE, FrodoKEM-1344, ML-KEM-768, ML-DSA-44) built on `IxMP`.

---

## 3. Soundness, Certification Levels & TCB

### Trust Hygiene

- **Zero trust escapes:** `0 sorry`, `0 admit`, `0` custom `axiom`, `0 unsafe`, `0 native_decide`, `0 bv_decide`, `0` native `@[extern]` / `@[implemented_by]` across the compiler, grounding, and verifier codebase (`docs/trusted-externs.json`, checked by `check-trusted-externs --hygiene` and `nm` link audits refusing native BLAKE3).
- **Standard Lean axioms only:** Every headline theorem depends strictly on `[propext, Classical.choice, Quot.sound]`, pinned by **9,446 proof + 641 grounding + 342 target-statement `#print axioms` fences** (`IxCCCorrect/Fence.lean`, `IxCCTests/Fences/`, `nix/ci-coverage.json`).

### Certification Levels

| Level | Flag | Primary File Theorem | What Is Proved About the Shipped ELF Bytes |
|---|---|---|---|
| **Grounded** *(default)* | `--grounded` | `correctGroundedShipped_of_verifyExeBytesGrounded` / `…A_of_verifyExeBytesGroundedT` / `…Bytes` (`IxCCCorrect/VerifySoundShipped.lean`) + `Mode 0x03` (`IxCC.Exe.Cells.Kept`) | **`LayoutIs ∧ Tier1 ∧ Tier2 ∧ NeverTraps`**: `IxCK` admits the committed environment (`HasModel`); on every loader state and finite trace, stdout is empty or a prefix of the unique answer that has `SameDenotation` with the kernel term in every set-theoretic model; exit `0` implies the full answer was written; every syscall is in `SysAllowed`; no `Unspecified` CPU state is reached; bytes outside zero-filled segments are `Kept`; and the root never traps (`NeverTraps`). No `SrcEval` or "source goes wrong" escape appears in the statement. |
| **Shaped** | `--shape-only` | `correctTodayShippedNoWrongAt_of_verifyExeBytesShaped` (`IxCCCorrect/Trailer.lean`) / `…NoStuckAt…` (`ShapedT.lean`) | Refinement against IxCC's source evaluator (`SrcEval`) with an empty `goesWrong` escape (or trap-reporting on array/stdin routes) and unconditional `Kept`. Does not discharge `SrcEval`-to-kernel adequacy. |
| **Replay-only** | `--replay-only` | `correctToday_of_verifyExeBytes` (`IxCCCorrect/Today.lean`) | Replay soundness against `SrcEval`, retaining the `goesWrong` escape on stuck inputs. |

### Honest TCB & Open Soundness Boundaries

Every formal claim is **partial correctness and safety only** (`tiers.total := false`): no theorem claims termination or absence of bounded resource failures (`.heap`, `.stack`, `.natOverflow` at $\ge 2^{63}$ on default fixnum routes).

| TCB Component | Current Status | Notes / Retirement Path |
|---|---|---|
| **Lean 4.34.1 kernel & set-theory universe** | Trusted | Standard kernel soundness + existence of a set-theoretic universe chain (required by `IxCK`'s consistency theorem). |
| **x86-64 ISA semantics (`x86-v0-local-semantics`)** | **Primary technical TCB gap** | IxCC's 345-row instruction model defines `ByteEval` and `Unspecified`. 288 rows are mapped by source inspection to pinned Sail-x86 entry points (`IxCC/docs/x86-reference-model.json`); 57 newer rows (BMI2, ADX, SSSE3, POPCNT, LZCNT, AES-NI, PCLMULQDQ) are unmapped; **no formal Sail-x86 / LNSym equivalence proof is completed yet**. Hardware fidelity is validated empirically by **78,416+ differential tests** against live Ryzen 9 7900 silicon and LLVM 21.1.2 `llvm-mc`. |
| **Linux ELF loader & syscall envelope** | Modeled (`Loaded`, `Syscall`, `Step`) | Captures single-threaded static `ET_EXEC` startup and minimal syscalls; assumes Linux kernel ABI fidelity. |
| **W^X segment layout** | Shared RX `PT_LOAD[0]` | `.rodata`, `.note.ixcc`, and shell data share read+execute `PT_LOAD[0]` (never writable+executable). Splitting headers/`.rodata` into a `PF_R`-only `PT_LOAD` is planned. |
| **Host `ixcc` binary (Gen-0)** | Untrusted for compilation; trusted only to run `verify-exe` | Compilation is translation-validated; running `verify-exe` inside a self-hosted or ZK-proved verifier (Mode `0x02`) retires Gen-0 host trust. |

---

## 4. x86-64 Target Profiles: Current State & Hardware-Aligned Plan

### Current Mismatch With Real Silicon

Today IxCC exposes only `--isa base|v3` ([IsaTarget.lean](../IxCC/IxCC/Xv/Select/IsaTarget.lean#L23-L56), [Cert.lean](../IxCC/IxCC/Exe/Cert.lean#L309-L326)), inheriting the well-known misalignment of the 2020 psABI x86-64 levels (summarized by Daniel Lemire's [*The x86-64 levels do not match the hardware*](https://lemire.me/blog/2026/12/09/the-x86-64-levels-do-not-match-the-hardware/)):

1. **psABI `x86-64-v3` omits `AES-NI` and `PCLMULQDQ`** (even though both shipped in 2010 Westmere / 2011 Bulldozer), and **our `IsaTarget.v3` currently allows `adx` (2014+ Broadwell / Zen 1) while disabling `aesni`, `pclmulqdq`, and `avx2`**. As a result, `RequiredIsa.render` literally classifies 2010-era AES-NI and `pclmulqdq` instructions as `"beyond x86-64-v3"`.
2. **psABI `x86-64-v4` is anchored to early Skylake-X AVX-512** (missing the Ice Lake / Zen 4+ extensions that make AVX-512 a consistent win), which already forced our Rust CI fleet to invent an ad-hoc `-Ctarget-cpu=x86-64-v4 -Ctarget-feature=+avx512vbmi2,+gfni` target ([docs/ci.md](ci.md#L26-L33)), while [flake.nix](../flake.nix#L125) still pins plain `-Ctarget-cpu=x86-64-v3`.

### Proposed Published Architecture Profiles

Replace the coarse `base | v3 | beyondV3` enum with a **CPU feature bitmask** (`FeatureSet`, persisted directly in `.ix.cert` trailers and checked by `verify-exe`) paired with **three hardware-aligned published profiles** shared across IxCC, `flake.nix`, and CI:

| Profile | Hardware Floor | Feature Bundle | Primary Ix / IxCC / IxMP Acceleration |
|---|---|---|---|
| **`x86_64-base`** *(default / Ring-0)* | Any 64-bit x86-64 CPU (2003+) | Baseline x86-64 + SSE2 | Universal zero-`SIGILL` portability, Ring-0 PCC, 128-bit SSE2 (`RegSimd` ChaCha20/BLAKE3) |
| **`x86_64-modern`** *(desktop / laptop / general cloud)* | Intel Broadwell (2014+) / AMD Zen 1 (2017+) | `SSSE3`, `SSE4.2`, `POPCNT`, `LZCNT`, `BMI1`, `BMI2`, `AVX2`, `FMA`, **`ADX`, `AES-NI`, `PCLMULQDQ`** | 256-bit AVX2 (Goldilocks/Poseidon2/NTT/BLAKE3/ChaCha20), `mulx`/`adcx`/`adox` (`IxMP` & ECC), hardware `AES-GCM` (`aesenc`+`pclmulqdq`), fast CRC32/GHASH/JSON (`pshufb`+`pclmulqdq`) |
| **`x86_64-avx512`** *(prover / server / Zen 4+ / Ice Lake+)* | Intel Ice Lake / Sapphire Rapids (`r7i`/`r8i`) & AMD Zen 4 / Zen 5 (`r7a`/`r8a`) | `x86_64-modern` + `AVX-512{F,CD,BW,DQ,VL}` + **`VBMI`, `VBMI2`, `BITALG`, `VPOPCNTDQ`, `VNNI`, `IFMA`, `GFNI`, `VAES`, `VPCLMULQDQ`, `SHA-NI`** | 512-bit STARK/FRI proving (Goldilocks/BabyBear/Poseidon2/NTT), 52-bit `IFMA` multi-way ECC/bignums, 4×-wide `VAES`+`VPCLMULQDQ` AES-GCM, `GFNI` bit-matrix ops, `SHA-NI` SHA-256 |

*(Keeping `SHA-NI` in `x86_64-avx512` and as an individual feature bit avoids breaking 2015–2020 Intel Skylake–Comet Lake CPUs under `x86_64-modern`.)*

---

## 5. Performance Summary

All measurements below are from [docs/ixcc-bench-results.md](ixcc-bench-results.md) on AMD Ryzen 9 7900 (Zen 4, pinned core, Linux x86-64) with certified `ixcc compile --rc on --opt --embed-cert` (**100% `verify-exe` / `check-cert` pass**). Values are geometric means of **`peer time / IxCC time`** (`> 1.00×` means certified IxCC is faster).

### Headline Comparison vs. Certified & Unverified Compilers (28 Standard RC Fixtures + 6 K5 Bignums)

| Workload Category | Fixtures | vs **CompCert 3.16** *(C99 + RC)* | vs **CakeML v3479** *(verified ML)* | vs **Lean 4** *(`leanc -O3`)* | vs **OCaml 5.4** | vs **Koka 3.2.2** | vs **Rust `-O3`** | vs **Clang 21 `-O3`** | vs **GCC 14 `-O3`** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **K1: Scalar & Loops** *(entry)* | 9 | **1.57× faster** | **3.44× faster** | **2.88× faster** | **1.62× faster** | — | 1.04× slower | 1.03× slower | 1.11× slower |
| **K2: Lists & Reuse** *(process)* | 5 | **1.43× faster** | **3.42× faster** | **2.81× faster** | **4.63× faster** | **1.46× faster** | **1.38× faster** | **1.27× faster** | **1.21× faster** |
| **K3: Trees & Rewriting** *(process)* | 8 | **1.94× faster** | **2.12× faster** | **1.59× faster** | **1.38× faster** | **1.18× faster** | **1.98× faster** | **1.38× faster** | **1.15× faster** |
| **K4: Arrays & Crypto** *(process)* | 6 | 1.20× slower | **5.57× faster** | **1.94× faster** | **1.16× faster** | — | 2.50× slower | 2.50× slower | 2.33× slower |
| **All Certified RC Combined** | **28** | **1.39× faster** | **3.32× faster** | **2.22× faster** | **1.74× faster** | **1.33× faster** | **1.05× faster** | 1.08× slower | 1.15× slower |
| **K5: Bignums (Pure vs Pure)** | 6 | *(uses GMP)* | **62.0× faster** | *(uses GMP)* | *(uses GMP)* | — | *(uses GMP)* | *(uses GMP)* | *(uses GMP)* |

### Key Performance Highlights

- **Certified compilers:** Beats **CompCert 3.16** by **1.39×** overall (sweeping K1 `1.57×`, K2 `1.43×`, K3 `1.94×`, and `aes` `1.88×`; trailing only on flat C array loops in K4) and **CakeML v3479** by **3.32×** across K1–K4 (27/28 wins) and **62.0×** (up to `345×`) on pure verified bignums.
- **Unverified peers:** **28/28 clean sweep over Lean 4 (`2.22×`)**, **4/4 category sweep over OCaml 5.4 (`1.74×`)**, beats **Rust `-O3` (`1.05×`)** overall, and beats **Clang `-O3` and GCC `-O3`** on both K2 (`1.21–1.27×`) and K3 (`1.15–1.38×`), landing within 3–4% of Clang/Rust on K1 scalar loops.
- **#1 overall across all 9–10 compilers on 9 fixtures:** `even-odd`, `prime-count`, `nqueens`, `queue`, `foldl`, `rbmap_fbip`, `const_fold`, `boyer`, and `msg-loop` (`43.45 ms`, `396 KiB` flat RSS — `1.81×` faster than Clang and `2.79×` faster than Rust).
- **Certified `IxMP` vs. hand-tuned GMP 6.3.0 assembly:** With BMI2 `mulx`, hardware `adc`/`sbb` carry chains, proof-indexed loops, and 4× strip-mining, certified pure-Lean `IxMP` reaches **1.76–3.73× of GMP assembly** (`mul-2to1` 16-limb `1.76×`, `cmp-full` `1.97×`, `divRem1` `2.38×`, `subMul1` `2.68×`) while beating Lean 4 + GMP on `cmp-full` (`2.7×`), `subMul1` (`5.6×`), `addMul1` (`1.54×`), and `toDecimal` (`~80×`).
- **Live verified SIMD:** `RegSimd` emits 62 verified `user_xmm` SSE2 instructions with optimal `pshufd` count (`6`) in `chacha20` (`2.08×` speedup, `1.40×` faster than Lean 4).
- **Startup & footprint:** Standalone static zero-libc ELFs start in ~0.2–0.4 ms with ~400 KiB baseline RSS (4–5× lower than dynamic C/Rust binaries and 10–50× smaller than `leanc`).

### Where the Remaining Performance Gap Lives

Almost the entire remaining gap vs. Clang/GCC/Rust sits in **K4 arrays & crypto (`2.33–2.50×` slower)** — specifically `aes` (`4.6–4.9×` slower), `stark-key-validate` (`3.6–5.2×`), and `blake3` (`2.2–2.5×`). Closing this gap maps directly onto three concrete levers:
1. **Shipping the `x86_64-modern` and `x86_64-avx512` profiles** (`FeatureSet` bitmask in `.ix.cert` trailers) to unlock verified **AES-NI**, **PCLMULQDQ**, **256-bit AVX2** (already modeled in `IxCC.X86.Avx2`), and **AVX-512** for crypto and STARK/NTT loops.
2. **K4 scalar/array codegen:** Stack-SROA for fixed small states (e.g., `blake3` `st[16]`), immutable-load LICM, broader BCE, and multi-value `Prod` returns in `rax:rdx`.
3. **Code-size hygiene under RC:** Pruning/sharing specialized `dec`/`reset`/`reuse` routines (which currently inflate `.text` on heavy tree workloads like `rbmap_checkpoint` and `deriv`).
