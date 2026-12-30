# IxCC x86-64: Features, Soundness, Architecture Profiles & Performance

`ixcc` is Ix's certified Lean-to-x86-64 compiler, implemented in Lean 4 (`4.37.1`) with zero native externs. It compiles content-addressed Lean kernel terms (`Ixon v5`) directly to Linux x86-64 ELF64 executables (`ET_EXEC`) and relocatable objects (`ET_REL`) with **no external assembler, linker, or C library (`as`, `ld`, `libc`)**, producing self-verifying proof-carrying binaries anchored to the certified Lean kernel (`IxCK`).

This document gives a high-level overview of what IxCC x86-64 compiles today, what its machine-checked theorems guarantee (and what remains in the TCB), how its x86-64 target profiles are structured, and how its certified binaries perform against CompCert, CakeML, Lean 4, OCaml, Koka, Rust, Clang, and GCC.

For authoritative specifications and raw evidence, see:
- **Formal claim & theorem inventory:** [IxCC/docs/release-0.5-claim.md](../IxCC/docs/release-0.5-claim.md)
- **Top-down auditor roadmap:** [IxCC/docs/reviewer-guide.md](../IxCC/docs/reviewer-guide.md)
- **Compiler internals:** [IxCC/docs/compiler-design.md](../IxCC/docs/compiler-design.md)
- **Full per-fixture benchmark tables:** [docs/ixcc-bench-results.md](ixcc-bench-results.md)
- **Lean 4 version:** `v4.37.1` (upgraded from `v4.34.1` in Wave 2.0 `W2-0a`; zero native externs).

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

### What Compiles Today (Release 0.6.0)

- **Language & types:**
  - First-order and closed-world higher-order Lean 4 (`v4.37.1`) programs (via P8 defunctionalisation, inlining, and specialisation).
  - `Nat` (63-bit tagged fixnums on default routes; arbitrary-precision arithmetic through the certified pure-Lean `IxMP` numeric library with Karatsuba, Toom-3, 3-prime radix-4 Shoup NTT, `mulmod_bnm1` Barrett division, Burnikel-Ziegler division, Lehmer GCD, and standalone certified ADX/BMI2 & AVX-512 `.o` kernels beating `libgmp 6.3.0`).
  - Deterministic IEEE-754 floating-point (`IxFP`) and batch-invariant neural network kernels (`IxNN`, including the `41,432 B` static `ELF64 || E9 09` Mini-Transformer with `fpContract = 0x01`).
  - Fixed-width machine words (`UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize`).
  - General inductive types (constructors up to 254 scanned fields), monomorphic unboxed scalar arrays, and `ByteArray` (including zero-copy `DR3 StreamShell` `ByteArray → ByteArray` streaming).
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
  - **Standalone static Linux ELFs (`--exe`):** Zero-libc, zero-dynamic-linker binaries with embedded Mode `0x03` (`--isa base` / `--isa modern`) or Mode `0x04` (`--isa avx512`, carrying `IsaTarget` + `requiredFeatures` bitmask) grounded counted-cells `.ix.cert` trailers checked by `ixcc verify-exe` (`verifyCellsExeBytesGrounded{,Bytes}` and `verifyCellsExeBytesGrounded{,Bytes}V4`; earlier Modes `0x01`/`0x02` have been removed).
  - **Multi-core static Linux ELFs (`ixcc thread-exe`):** Standalone, zero-libc, zero-pthread, cBPF `seccomp`-confined multi-core executables (`IxCC/IxCC/Cli/Thread.lean`, `IxCC/IxCC/X86/Exe/ThreadShell.lean`) supporting `--threads 1..64`, unmapped 4 KiB MMU guard pages, and optional C2 read-only shared input (`PF_R` at `sharedInputBase = 0x0200_0000_0000`, `1 TiB` window).
  - **Unified `Ix 0.6` trailer (`E9 09 [0x00, 0x06]`):** `UnifiedBinaryCertV1` (`IxCC/IxCC/Recheck/BinaryCert.lean`) binds the 5-tuple (`coreB2m16Root`, `publicPropertyClaim`, `isaFeatureMask`, `ctVerified`, `StackSeccompBounds`), the `fpContract` discriminator (`0x00 = noHwFp`, `0x01 = ieeeRne1f80Det`, `>= 0x02` fail-closed), optional `0xE1` `CommV1` private commitment, and inner payload (`RecheckCert`, `F9 00` transparent, or `F9 02` ZK). **Runtime-guarded fields:** `StackSeccompBounds.maxStackBytes` is checked dynamically at verification time against `policy.maxStackBytes` (`IxCC/IxCC/Verifiers/ExeArgVerify.lean:106-107`) rather than proved by a static whole-program stack bound.
  - **Kernel-Only Bootstrap Ladder 3 (`IxCC/IxCC/Bootstrap/`):** Pure kernel `Eq.refl` (`∅` axioms, zero `native_decide`) **`3,235 B`** static W^X `a1.elf` (`IxCC.Bootstrap.a1_elf_eq`, dual-checked by Lean `v4.37.1` and `IxCK` `2,969/2,969`) compiling live Stage-2 native binaries (`fib40`, `hash10m`, `sum10m`).
  - **Zero-TCB x86-64 Proof Tactics (`IxCC.X86.Proof`, `fbb589a01e`):** Separation logic (`Sep`, `SepMem`), `O(n)` `ecancel` (`SeparationTactics`), `SymM` symbolic execution (`SymStep`, `@[kstep]`/`@[kspec]`/`@[ksimp]`), compositional slicing (`LabelSet`, `Monotonicity`, `CallSpec`, MIT-attributed to Kraken), and Doppio-derived `X86WP` + `FastFileHash` (`1024 B`-`Nat` kernel-fast file hashing bridged to `IxCC.Crypto.B2M16`).
  - **Root interfaces:** Up to 5 `Nat` argv arguments (plain `--exe`), arbitrary `ByteArray` on standard input (`--exe --stdin`), or relocatable `.o` objects (`-o`, checked by `ixcc check-cert` or direct-object grounding gates; first-order data and `String` results).
  - **Ring-0 PCC (`IxCC.Ring0`):** Base-tier portable proof-carrying code admission with definition assertions (`@[no_alloc]`, `@[no_rc]`, `@[bounded_stack]`).

### Explicitly Refused or Outside the 0.5 Claim

- **Refused at CLI (exit 2):** Retired `--bignat` / `--bignat-lib` (superseded by certified `IxMP`). *(Note: `--isa avx512 --exe --embed-cert` is now admitted via Mode `0x04` carrying `IsaTarget` + `requiredFeatures`, and `ixcc thread-exe` / `--threads` is wired in `IxCC/IxCC/Cli.lean:1101` via `IxCC.Cli.Thread.runThreadExe`.)*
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

Every formal claim is **partial correctness and safety only** (`tiers.total := false`): no theorem claims termination or absence of bounded resource failures (`.heap`, `.stack`, `.natOverflow` at $\ge 2^{63}$ on default fixnum routes).

| TCB Component | Current Status | Notes / Retirement Path |
|---|---|---|
| **Lean 4.37.1 kernel & set-theory universe** | Trusted | Standard kernel soundness + existence of a set-theoretic universe chain (required by `IxCK`'s consistency theorem). |
| **x86-64 ISA semantics (`x86-v0-local-semantics`)** | **Intel SDM XML formal + differential coverage (`415/415`) & live silicon fuzzing (`84,287/84,287`)** | IxCC's 345-row `Table/Op.rows` plus `Avx2` (30 ops), `Avx512` (32 ops), and `Avx512.Ext` (8 NTT ops) define `ByteEval` and `Unspecified` (288 of the 345 base rows were previously mapped by inspection to Sail-x86 in `IxCC/docs/x86-reference-model.json`). The off-TCB quarantined Intel SDM XML oracle in [`tools/ixcc-sdm/`](../tools/ixcc-sdm/report.md) (`bcd1dbc430`, MIT-attributed to `AeneasVerif/kraken @ 0ed346cb`, Intel SDM XML `@ 35eface1`) **retires all 57 previously Sail-unmapped rows (`57/57 exact`, `385` cases)** and verifies **`415/415`** instructions (`6,442` differential cases, `0` `not_in_sdm_xml`: `345` `Table/Op.rows` [`304 exact`, `41 audited refinements`, `0` mismatches], `30/30` `Avx2`, `32` `Avx512`, `8/8` `Avx512.Ext` NTT), backed by **`135` machine-checked formal Lean 4 equivalence theorems** in `tools/ixcc-sdm/IxCCSdm/Proofs/` (compile-time audited in `IxCCSdm/Axioms.lean` strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`native_decide`/`bv_decide`). Commit `ec1beddf1b` fixed the `VZEROUPPER` `zmm16..31` upper-bits semantics bug surfaced by the SDM audit and expanded live x86-64 silicon differential fuzzing (`check-x86-hardware` + `tools/x86-model-diff/hw_diff_harness.c --stream` covering full 32×512-bit ZMM state, 32-bit MXCSR rounding/FTZ/DAZ/sticky flags, and Kraken-style `UndefFlags`) to **`84,287 / 84,287` PASS** (`0` mismatches; up from `80,408`), while `IxCC.X86.Proof` (`fbb589a01e`) adds Kraken-derived separation logic / `SymM` / `CallSpec` and Doppio `X86WP` / `FastFileHash` tactics. **`GAP-12` closed (`a0d305cc90` / `76fc526c11`):** `LDMXCSR` reserved bits `[31:16]` `#GP(0)` checking is now enforced in `IxCC/IxCC/X86/Fp/Semantics.lean` and formally proved (`execFpInstr_ldmxcsr_reserved_fault`, `exact` in `tools/ixcc-sdm/report.md`, `415/415`, `0` `sdm_mismatch_found`). Full in-TCB Sail-x86/SDM equivalence for the remaining rows beyond the 135 proved theorems remains tracked for `0.7+`. |
| **Multi-core `ThreadShell` (`thread-exe`)** | `78/78` `ByteEval` proved; OS/TSO modeled | `IxCC/IxCC/X86/Exe/Thread/Proof.lean:4596` proves `all_78_blocks_byteEval_verified` (zero `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`, plus `shellCallEdge_rank_decreases` and `shellStackBytes_lt_guardGap`); note that `ThreadShell.lean:50-56`'s docstring (`2/78` proved / `76` remaining) is stale. `LocalThread` instantiation over `X86.LinkedAt`, the Linux `clone`/`futex` synchronization contract, and x86-TSO remain the unproved boundary. |
| **Linux ELF loader & syscall envelope** | Modeled (`Loaded`, `Syscall`, `Step`) | Captures single-threaded static `ET_EXEC` startup and minimal syscalls (and `ThreadShell` `seccomp`/`clone`/`futex` layout); assumes Linux kernel ABI fidelity. |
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

*(Keeping `SHA-NI` in `x86_64-avx512` rather than `x86_64-modern` preserves compatibility with 2015–2020 Intel Skylake–Comet Lake CPUs. `--isa base` and `--isa modern` emit Mode `0x03` `.ix.cert` trailers; `--isa avx512 --exe --embed-cert` is admitted via Mode `0x04` carrying `IsaTarget` + `requiredFeatures` bitmask, verified by `verifyCellsExeBytesGrounded{,Bytes}V4`.)*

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
1. **Verified `x86_64-modern` & `x86_64-avx512` vector/crypto codegen** to unlock **AES-NI**, **PCLMULQDQ**, **256-bit AVX2**, and **512-bit AVX-512** for crypto and STARK/NTT loops.
2. **K4 scalar/array codegen:** Stack-SROA for fixed small states (e.g., `blake3` `st[16]`), immutable-load LICM, broader BCE, and multi-value `Prod` returns in `rax:rdx`.
3. **Code-size hygiene under RC:** Pruning/sharing specialized `dec`/`reset`/`reuse` routines (which currently inflate `.text` on heavy tree workloads like `rbmap_checkpoint` and `deriv`).

---

## Post-0.6 Roadmap & In-Progress Work

### 1. `.ix.cert` & `E9 09` Trailer Convergence

Mode `0x04` (`modeCellsGroundedV4 = 0x04` in [CellsGrounded.lean](../IxCC/IxCC/Exe/Cert/CellsGrounded.lean)) now carries an explicit `IsaTarget` + `requiredFeatures` bitmask so `--isa avx512 --exe --embed-cert` round-trips and fails closed when `requiredFeatures` exceeds `isaTarget` (`verifyCellsExeBytesGrounded{,Bytes}V4`), and `fpContract` (`0x00 = noHwFp`, `0x01 = ieeeRne1f80Det`) has landed in `UnifiedBinaryCertV1` (`E9 09 [0x00, 0x06]`). Remaining trailer follow-ups:

- [x] **Mode `0x04` `IsaTarget` + `requiredFeatures` payload and CLI admission** in [CellsGrounded.lean](../IxCC/IxCC/Exe/Cert/CellsGrounded.lean) and [Cli.lean](../IxCC/IxCC/Cli.lean).
- [x] **`fpContract` (`0x00 = noHwFp`, `0x01 = ieeeRne1f80Det`)** inside `UnifiedBinaryCertV1` (`E9 09 [0x00, 0x06]`), exercised end-to-end by `IxNN` Mini-Transformer capstones (`16/16` `.strictProved`).
- [ ] **Replace runtime-guarded `StackSeccompBounds.maxStackBytes`** (`ExeArgVerify.lean:106-107`) with a static whole-program stack-depth proof where applicable (currently `shellMaxCallDepth` covers the `ThreadShell` wrapper only, not arbitrary recursive worker code).
- [x] **Closed `GAP-12` (`LDMXCSR` reserved bits `[31:16]` `#GP(0)` check)** surfaced by `tools/ixcc-sdm/` (enforced and proved in `a0d305cc90` / `76fc526c11` via `execFpInstr_ldmxcsr_reserved_fault`, `415/415`, `0` `sdm_mismatch_found`).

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
