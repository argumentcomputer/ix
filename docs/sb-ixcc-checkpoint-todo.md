# `sb/ixcc` Verification Status & Release-Readiness Summary (Lean Wave 6 — Surgical Prune PASSED)

All Phase 1–7 & Wave 1–6 (Lean) tracks on branch **`sb/ixcc`** (on top of `e2866f04d`, including the clean merge of `origin/jcb/ixcc` (`67d4f1b33`) at `ddb8fa38f`) are **independently audited & verified green** (**0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `unsafe`, 0 `opaque`, 0 `native_decide`, 0 `bv_decide`, 0 `partial`, 0 new `@[extern]`/`@[implemented_by]`**, and **0 fixture-specific hacks / 0 benchmark names in production code or comments**).

> **Shared-host RAM rule:** Wrap heavy `lake` / `cargo` builds with `systemd-run --user --scope -p MemoryMax=16G <cmd>` (or `28G`/`44G` on dedicated host) and run strictly one heavy build at a time.

---

## 1. Verified Green on `sb/ixcc` (Waves 1–5 + Lean Wave 6 — 12/12 Gates PASSED)

- **IxCC Certified x86-64 Compiler (`IxCC/`, Waves 1–5 + Lean Wave 6 — 12/12 Gates PASSED):**
  - **Ledgers & Trust Surface:** `check-build-graph --root IxCC` **PASS** (`1,268` production modules, `8,357` exact axiom assertions, `3` runtime failure assertions); `check-trusted-externs --root IxCC` **PASS** (`0` native interfaces, `0` foreign symbols, `0` Cargo packages, `2` pure Lean dependencies, `1` proof-only) + `--linked .lake/build/bin/ixcc` **PASS** (`358,762` symbols, none of a Blake3 native backend).
  - **Soundness & 12/12 Gate Executables:** `IxCCCorrect` (incl. `VerifySoundShipped`, `289` exact assertions) + `IxCCGrounding` + `IxCCTranslate` + `Fences.{RtRcInline,LirOpt,OwnPlain,OwnReuse,StackingProof,VerifySound,VerifySoundShipped,ArrayElf,ExeCert}` + `tests-lir-opt` (`25/25` mutants rejected, `100/100` fuzz) + `tests-array --require-ix` (`233` Lir/.rodata + `2,248` native Xeon + `441` WireTests + `395` RcLowerTests incl. 11 & 12 + `107` `FirOptTest`) + `tests-bignat-slowpath` (`18,762` checks) + `tests-rc-certificate` (incl. `Closures.stateLoop` `129`) + `tests-cfg-rc` + `tests-own-plain` (`9` complete-value + `83` clock + `88` list controls) + `tests-exe --run` (`10,685` live Linux assertions) + `check-x86-hardware` (`71,375` silicon cases) + `check-x86-streams` + `check-steps` (`9/9`): **12/12 PASS**.
  - **Major Certified Compiler Passes Landed (Waves 1–5):**
    - *Wave 1 (`846710f06`):* `VersionFunc` odd-fixnum entry versioning (`Sem.Sim Eq id`), `MergeJump` jump coalescing, `Gvn` dead-branch parity pruning, flat `"seq"` RC cert JSON (fixing `blake3` >13 min hang), `arrSig`-aware `Own.Plain.Live`, inline unique `arrPush`, nested/mutual `casesOn` + `Lam.ModesOk` propagation (`boyer`, `knuth-bendix`), `NatSet`-backed `Anf.Specialize` (`stark-key-validate`), `Fir.Rep` BigNat fix, `WireTests.testBigNatLimbArray` fix.
    - *Wave 2 (`e3610d50c`):* End-to-end certified native `Array`/`ByteArray` primitive erasure (`Lam/Erase` + 85 proof files + `IxCCGrounding`), `Lir.Opt.SinkLoad` (`Sem.Sim Eq id`), `boyer --rc on --opt` scaling, BigNat Stage 1–3 carry/mulAddCarry64 fusion + `LowerRepBigProof` Sections 7–9, 34/34 idiomatic `rustc 1.98.1` peer twins + `Peers.lean:312` fix.
    - *Wave 3 (`fd7da10a1`):* Certified `Own.Plain.FirOpt` (`CafHoist`, `UnboxProd`, `SpecInline`, `NatDemand`, `AlphaRename` + full proofs), single-branch inline `dec`, sole-predecessor `MergeJump`, shifted-equality interval refinement, `Licm` large-imm64 hoisting, `Xv/Select` LEA, `Xv/Alloc` cold-block downweighting, general ABI-boundary BigNat limb compaction + `LowerRepBigProof` Sections 10–13.
    - *Wave 4 (`eef7cd3de`):* Certified adaptive packed `.w8`/`.w32`/`.boxed` RC arrays (`Rt/Rc/Array/Wrappers`, `UnifiedAdaptive{,Ops}`, inline fast paths, 8× RSS cut on `nsieve` & 7.2× on `blake3`), DFS natural loop-header alignment in `RelaxShort`/`RelaxShortK` (cutting 90–99.8% of false alignment NOPs), cold `.alloc` slow paths, certified low-bit mask elim & counter-sum loop invariants, and `Lir.Opt.Check` K4 `arrSet` plan-inference fixes.
    - *Wave 5 (`0f583e1f4` + `29dc8d8cf` — Gate #4 PASSED):*
      - **Track A (`Cfg/Rc/ArrayInline.lean` + `Cfg/Rc/Proof/Array/Inline.lean`):** Inter-procedural element-kind specialization with hot-path inline `.w8`/`.w32`/`.boxed` fast paths and O(1)-pruned canonical `FieldTree.mkNode` (`29dc8d8cf`, cutting `rbmap_checkpoint --rc on --opt` to 22.88s).
      - **Track B (`Lir/Opt/{Gvn,Check,Sym,Licm,MergeJump,Unroll,Driver}` + `Lir/Proof/Opt/{Arith,Mem,Seg,Sim}`):** Certified tagged `ror.32` rotate peephole, array bounds-check elimination (BCE), loop-invariant load/CSE & `memEq` strengthening, bitmask/shift folding, large-imm hoisting.
      - **Track C (`Own/Plain/{Live,Sink,SpecInline,UnboxProd,FirOpt}` + proofs):** Moved-vs-kept interprocedural borrow inference, pure-binding constructor sinking, leaf-ctor `SpecInline`, and non-self helper `UnboxProd`.
      - **Track D (`Rt/BigNat/{Link,LowerBig,LowerBigProof,LowerRepBigProof}` + `Recheck/BigNatReplayCore`):** 10 direct `NatVal` 1-limb/4×-unrolled fast wrappers, structural BigNat LIR passes (`U=4` unroll, double-BCE, prealloc push loops), pure tail-loop + divide-and-conquer arena compaction (2×+ K5 speedup & 24×–1,440× RSS reduction), Section 14 soundness lemmas, and Mode `0x02` `memEq` BigNat cert replay fix.
      - **Track E ([ixcc-sse2-simd-plan.md](file:///home/sam/repos/ix.jcb-ixcc/docs/ixcc-sse2-simd-plan.md)):** End-to-end disassembly-grounded scalar vs SSE2 attribution and minimal-TCB certified baseline SSE2 (`x86-64-v1`) architecture blueprint.
    - *Lean Wave 6 (Surgical Prune — **`-12,115` net LOC vs `2842d6a7f`**, **`-785` net LOC vs Wave 5**):*
      - **Kept High-ROI Zero-Proof-Churn Gems (~290 LOC total, 0 proof lines):**
        - **`Cfg/Rc/ArrayInline.lean`** (`+RcLowerTest` 11 & 12): Dual-channel `FieldTree` (scalar + array kinds, 100% outside TCB) and single-kind `.u32` dispatch for `wideU32`.
        - **`Xv/Alloc/{GraphColor,Interference}.lean`:** Cold-block call clobber isolation (prevents cold slow-path calls from forcing hot-loop live ranges into callee-saved spills).
      - **Surgically Pruned Bloat & Dead/Narrow Cruft:** Reverted low-ROI Wave 6 subsystems (`Cfg/Rc/Inline` fused-reset-reuse, `Own/Plain` TRMC/`SpecConstCtor`/`DedupFun`, `Lir/Opt` peel-split, `Xv/Stacking` two-mode shrink-wrapping) plus Wave 5 `Xv/Stacking` `topSaves`, disabled `Own/Plain/FirOpt.unTailBorrow`, and `sfib`-only `matchOddMulAddSelf`/`tryEmitPairedOddMulStep`.
- **Wave 5 → Lean Wave 6 K4 Paired Delta & 34-Fixture × 10-Compiler Baseline ([ixcc-bench-results.md](file:///home/sam/repos/ix.jcb-ixcc/docs/ixcc-bench-results.md)):**
  - **Lean Wave 6 K4 IxCC-Only Paired (6/6 K4 fixtures, pinned CPU 2, 6/6 `verify-exe`/`check-cert` + 12/12 oracle PASS):** **`1.0524×`** K4 geomean (+5.24% from ~290 LOC / 0 proof lines: `stark-key-validate` **`1.110×`**, `fannkuch` **`1.100×`**, `blake3` **`1.079×`**, `array-qsort` **`1.048×`** flipping ahead of CakeML, `aes` `1.002×`, `nsieve` `0.982×`).
  - **Wave 5 34-Fixture × 10-Compiler Baseline:** **351/351** built, **702/702** checks passed. All-28 RC geomeans: **Lean 4 `1.62×`**, **CompCert `1.03×`**, **CakeML `2.30×`**, **OCaml `1.29×`**, **Koka `1.15×`** faster; within `1.27×` Rust `-O3`, `1.45×` Clang `-O3`, `1.61×` GCC `-O3` (with K4 improving another `+5.24%` in Lean Wave 6).
  - **Per-Rung Headlines:**
    - **K1 (entry):** Beats every functional/certified compiler (`2.49×` Lean, `1.36×` CompCert, `2.96×` CakeML, `1.41×` OCaml).
    - **K2 (process — #1 overall):** Beats **every single compiler** (`1.04×` GCC `-O3`, `1.14×` Clang `-O3`, `1.21×` Rust `-O3`, `1.25×` CompCert, `1.19×` Koka, `2.24×` Lean, `2.95×` CakeML, `4.02×` OCaml).
    - **K3 (process — Wave 5 triple flip!):** Now beats **Clang `-O3` (`1.05×`)**, **OCaml (`1.06×`)**, and **Koka (`1.01×`)** in addition to **Lean (`1.26×`)**, **Rust (`1.50×`)**, **CompCert (`1.52×`)**, and **CakeML (`1.64×`)** (`boyer` beats Lean/CompCert/CakeML/Clang/GCC; `knuth-bendix` beats Lean/CakeML; `binarytrees` beats Lean/OCaml/Koka/CakeML/Rust; `const_fold` remains #1 overall).
    - **K4 (process):** Beats CakeML `1.88×` overall; `nsieve` flipped to beat Lean (`1.20×`) and CakeML (`1.15×`).
    - **K5 (process — 2.0–2.2× faster & up to 1,440× lower RSS):** Pure IxCC beats CakeML **`57.2×`** geomean (`358×` `factorial`, `216×` `big-fib`, `98.8×` `big-gcd`), cuts the GMP assembly gap in half (`4.65×–6.65×`), and **beats BOTH Lean+GMP (`1.26×`) and OCaml+GMP (`1.09×`) on `pi-digits 5000`** (`1.3 MiB` RSS vs `1.83 GiB` in Wave 4!).
- **Upstream `origin/jcb/ixcc` (`67d4f1b33`) Merged Cleanly (`ddb8fa38f`):**
  - Integrated `IxCCTranslate`, S3/S4 IxVM soundness (`IxVMCertChain`, `ClosureManifest` SHA-256 verified), `Aiur`/`MultiStark` perf, and Rust/CUDA prover fixes (`CertiFRI@90b0ead1a8`, `aiur_shrinker` ROM sizing fix, `cargo check --workspace` 0 warnings, `stark-key` 27/27, `stark-shrinker` 21/21, `ix-ffi` 8/8, `CheckCiFilters` `12,738` path checks PASS) while preserving all `sb/ixcc` `IxCC` Waves 1–5, pure-Lean `ix verify` (`PureStarkVerifier`), and `Compression/` BLS12-381 proof strengthenings.

---

## 2. Clean Follow-Up Items (Post-Wave-6 / Wave 7 Roadmap)

- **Soundness / Security Hardening:**
  - Re-port Shape 17 in-circuit `MultiStark/Modules/SystemDeserialize.lean` hardening (`v6_vk_cv` + degree/blowup checks) onto upstream's Batch-5b keys in a dedicated PR (re-pinning `tools/formal-aiur.keys` + closure manifests).
  - Split `PT_LOAD[0]` (`PF_R` vs `PF_R|PF_X`) in `X86/Exe/{Write,Cert}.lean` so `.rodata` is not mapped RX.
  - Complete `Rt/BigNat/LowerRepBigProof.lean` end-to-end `Cfg → Lir` BigNat refinement (and move `Link.lean`'s carry/fusion passes into proved `Lir/Opt`) to retire `uncertifiedPolicyBit` on `--bignat`.
  - Prove `stream_shell_sound` for `StreamShell.lean` and extend `VerifySoundShipped` Mode `0x02` to cover `OptReplay` (`--opt`).
  - Discharge `x86-v0-local-semantics` Waves 1–5 against AWS LNSym / `sail-x86`.
- **Wave 7 Performance (Clean General Certified Passes):**
  - **Unboxed Fixed-Width Scalars, Static `ByteArray`/Typed Arrays, FIR Small-Helper Inlining & Hoisted `ensureUnique`:** Implement the 3-pillar net-negative-LOC (~−6,000 LOC) certified K4 architecture specified in [ixcc-unboxed-scalar-array-plan.md](file:///home/sam/repos/ix.jcb-ixcc/docs/ixcc-unboxed-scalar-array-plan.md).
  - **Certified Baseline SSE2 (`x86-64-v1`) SIMD:** Implement the dual-bank `VReg`/`XReg` architecture (`Vec4U32`/`Vec16U8` + unaligned `movdqu`, zero `#GP(0)` traps, zero new axioms) specified in [ixcc-sse2-simd-plan.md](file:///home/sam/repos/ix.jcb-ixcc/docs/ixcc-sse2-simd-plan.md).
- **Note on `/home/sam/repos/ix.sb-ixcc`:** Earlier local CI edits remain preserved untouched on branch `sb/ixcc-gpu-ci-wip` (`114e1401f`).
