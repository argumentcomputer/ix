# `sb/ixcc` Verification Status & Release-Readiness Summary (`eef7cd3de`)

All Phase 1–7 & Wave 1–4 tracks on branch **`sb/ixcc` (`eef7cd3de`)** — including the clean merge of `origin/jcb/ixcc` (`67d4f1b33`) at `ddb8fa38f` — are **independently audited & verified green** (**0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `unsafe`, 0 `opaque`, 0 `native_decide`, 0 `bv_decide`, 0 `partial`, 0 new `@[extern]`/`@[implemented_by]`**, and **0 fixture-specific hacks**).

> **Shared-host RAM rule:** Wrap heavy `lake` / `cargo` builds with `systemd-run --user --scope -p MemoryMax=28G <cmd>` (`44G` on dedicated host) and run strictly one heavy build at a time.

---

## 1. Verified Green on `sb/ixcc` (`eef7cd3de`)

- **IxCC Certified x86-64 Compiler (`IxCC/`, Waves 1–4 — Review Gates #1, #2, #3 PASSED):**
  - **Ledgers & Trust Surface:** `check-build-graph --root IxCC` **PASS** (`1,268` production modules, `8,357` exact axiom assertions, `3` runtime failure assertions); `check-trusted-externs --root IxCC` **PASS** (`0` native interfaces, `0` foreign symbols, `0` Cargo packages, `2` pure Lean dependencies, `1` proof-only).
  - **Soundness & Test Suites:** `IxCCCorrect` + `IxCCGrounding` + `IxCCTranslate` (30/30) + `Fences.{X86Codegen,X86PerfW3,RtRcInline,Erase}` + `tests-lir-opt` (25/25 mutants rejected, 100/100 fuzz) + `tests-array --require-ix` (`3,370` assertions incl. adaptive packed `.w8`/`.w32`/`.boxed` Test 10 & `107` `FirOptTest`) + `tests-bignat-slowpath` (`18,488` checks) + `tests-anf` (`393,780` assertions) + `tests-rc-certificate` + `tests-cfg-rc` + `tests-rt-rc` + `tests-own-plain` + `tests-exe --run` (`10,685` live Linux assertions) + `check-x86-hardware` (`71,375` silicon cases) + `check-x86-streams` + `check-steps` (`9/9`): **ALL PASS**.
  - **Major Certified Compiler Passes Landed (Waves 1–4):**
    - *Wave 1 (`846710f06`):* `VersionFunc` odd-fixnum entry versioning (`Sem.Sim Eq id`), `MergeJump` jump coalescing, `Gvn` dead-branch parity pruning, flat `"seq"` RC cert JSON (fixing `blake3` >13 min hang), `arrSig`-aware `Own.Plain.Live`, inline unique `arrPush`, nested/mutual `casesOn` + `Lam.ModesOk` propagation (`boyer`, `knuth-bendix`), `NatSet`-backed `Anf.Specialize` (`stark-key-validate`), `Fir.Rep` BigNat fix, `WireTests.testBigNatLimbArray` fix.
    - *Wave 2 (`e3610d50c`):* End-to-end certified native `Array`/`ByteArray` primitive erasure (`Lam/Erase` + 85 proof files + `IxCCGrounding`), `Lir.Opt.SinkLoad` (`Sem.Sim Eq id`), `boyer --rc on --opt` scaling, BigNat Stage 1–3 carry/mulAddCarry64 fusion + `LowerRepBigProof` Sections 7–9, 34/34 idiomatic `rustc 1.98.1` peer twins + `Peers.lean:312` fix.
    - *Wave 3 (`fd7da10a1`):* Certified `Own.Plain.FirOpt` (`CafHoist`, `UnboxProd`, `SpecInline`, `NatDemand`, `AlphaRename` + full proofs), single-branch inline `dec`, sole-predecessor `MergeJump`, shifted-equality interval refinement, `Licm` large-imm64 hoisting, `Xv/Select` LEA, `Xv/Alloc` cold-block downweighting, general ABI-boundary BigNat limb compaction + `LowerRepBigProof` Sections 10–13.
    - *Wave 4 (`eef7cd3de`):* Certified adaptive packed `.w8`/`.w32`/`.boxed` RC arrays (`Rt/Rc/Array/Wrappers`, `UnifiedAdaptive{,Ops}`, inline fast paths, 8× RSS cut on `nsieve` & 7.2× on `blake3`), DFS natural loop-header alignment in `RelaxShort`/`RelaxShortK` (cutting 90–99.8% of false alignment NOPs), cold `.alloc` slow paths, certified low-bit mask elim & counter-sum loop invariants, and `Lir.Opt.Check` K4 `arrSet` plan-inference fixes.
- **Unified 34-Fixture × 10-Compiler Paired Benchmark (`docs/ixcc-bench-results.md`):**
  - **351/351** built, **702/702** checks passed (**100%** `verify-exe`/`check-cert` + exact bench oracles, 0 failures, 0 disturbed attempts).
  - Certified `ixcc-rc-opt` beats **every functional/certified compiler** on K1 (`2.44×` vs Lean, `1.37×` vs CompCert, `2.88×` vs CakeML, `1.41×` vs OCaml) and beats **every single compiler** on K2 (`1.10×` vs GCC `-O3`, `1.15×` vs Clang `-O3`, `1.27×` vs Rust `-O3`, `1.25×` vs CompCert, `1.04×` vs Koka, `2.34×` vs Lean, `2.96×` vs CakeML, `4.10×` vs OCaml); beats Lean/CompCert/CakeML/Rust on K3; beats CakeML `1.71×` on K4 and `27.60×` on K5 pure bignums (`168×` on `factorial`, `102×` on `big-fib`, `91×` on `big-gcd`).
- **Upstream `origin/jcb/ixcc` (`67d4f1b33`) Merged Cleanly (`ddb8fa38f`):**
  - Integrated `IxCCTranslate`, S3/S4 IxVM soundness (`IxVMCertChain`, `ClosureManifest` SHA-256 verified), `Aiur`/`MultiStark` perf, and Rust/CUDA prover fixes (`CertiFRI@90b0ead1a8`, `aiur_shrinker` ROM sizing fix, `cargo check --workspace` 0 warnings, `stark-key` 27/27, `stark-shrinker` 21/21, `ix-ffi` 8/8, `CheckCiFilters` `12,738` path checks PASS) while preserving all `sb/ixcc` `IxCC` Waves 1–4, pure-Lean `ix verify` (`PureStarkVerifier`), and `Compression/` BLS12-381 proof strengthenings.

---

## 2. Clean Follow-Up Items (Post-Release-Candidate)

- **Soundness / Security Hardening:**
  - Re-port Shape 17 in-circuit `MultiStark/Modules/SystemDeserialize.lean` hardening (`v6_vk_cv` + degree/blowup checks) onto upstream's Batch-5b keys in a dedicated PR (re-pinning `tools/formal-aiur.keys` + closure manifests).
  - Split `PT_LOAD[0]` (`PF_R` vs `PF_R|PF_X`) in `X86/Exe/{Write,Cert}.lean` so `.rodata` is not mapped RX.
  - Complete `Rt/BigNat/LowerRepBigProof.lean` end-to-end `Cfg → Lir` BigNat refinement (and move `Link.lean`'s carry/fusion passes into proved `Lir/Opt`) to retire `uncertifiedPolicyBit` on `--bignat`.
  - Prove `stream_shell_sound` for `StreamShell.lean` and extend `VerifySoundShipped` Mode `0x02` to cover `OptReplay` (`--opt`).
  - Discharge `x86-v0-local-semantics` Waves 1–5 against AWS LNSym / `sail-x86`.
- **Next-Gen Performance (Clean General Passes):**
  - Place packed `.w8`/`.w32` inline blocks hot (or specialize statically known array kinds) in `Cfg/Rc/ArrayInline.lean` for another ~2×–4× on L1-resident K4 workloads (`fannkuch`, `aes`, `array-qsort`, `stark-key-validate`).
  - Add proved scalar `rol`/`ror` rotate instruction to `IxCC/X86` (`blake3`, `stark-key-validate`) and compact `push`/`pop` prologues / `rax:rdx` multi-value returns.
  - Optional Phase 2 certified SIMD primitive slice (`Vec4U32`/`Vec8U32`) if targeting AVX2/SSE2 parity on `aes`/`blake3`/NTTs.
- **Note on `/home/sam/repos/ix.sb-ixcc`:** Earlier local CI edits remain preserved untouched on branch `sb/ixcc-gpu-ci-wip` (`114e1401f`).
