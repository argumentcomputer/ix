# `sb/ixcc` Verification Status & Next-Milestone Roadmap

All Phase 1–6 tracks on branch **`sb/ixcc`** are **verified green** (zero `sorry`, custom `axiom`, `unsafe`, `opaque`, `native_decide`, `bv_decide`, or new `@[extern]`/`@[implemented_by]`; `-1` Rust FFI `@[extern]` removed).

> **RAM rule:** Wrap heavy `lake` / `cargo` builds with `systemd-run --user --scope -p MemoryMax=44G <cmd>` and run only one heavy build at a time.

---

## 1. Verified Green on `sb/ixcc`

- **Rust (`cargo clippy --workspace --all-targets -- -D warnings`, 0 warnings):**
  - `crates/ffi` (`11/11`, dead `rs_stark_key_validate_v6` removed), `crates/stark-key` (`27/27`), `crates/stark-shrinker` (`19/19`, incl. live v3 roundtrip), `crates/proof-compression` (`172/172`, incl. `build.rs` auto-derived pins from repo-root `formal-aiur.keys` + drift-guard test), `crates/ixvm` (`7/7` + `5/5` bin).
- **Pure-Lean `ix verify` Cutover (Section 2A — GREEN):**
  - All `Ix/Cli/PureStarkVerifier*`, `Ix/Cli/*`, `Tests/Ix/PureVerifyCli`, `Tests/FormalPins`, `ix`, `IxTests`, `formal-checks`, `formal-aiur-tests`, `formal-aggregate-tests`, `formal-keys`, and all 4 root closure manifests built `--wfail` clean (0 errors, 0 warnings).
  - `IxTests pure-verify-cli` (95 ms, positive + 16 tamper + `below_floor` + `nonzero_cpow` + `two_shard` + `deEnvVerifiedLazy`), `IxTests pure-verify-live` (27.1 s — live `ix prove` + pure-Lean `ix verify --ixvm-vk <vk> --aiur-artifact <absent>`, proving zero `.ixa` loading and zero `rs_formal_system_verify` FFI, 5/5 tamper rejected), `formal-aiur-tests pins` (7/7 rejected), `formal-entry-pin`, `claim-policy`, `claim-policy-cli`, `formal-keys --self-test`/`--check`: **ALL PASS**.
- **Aiur / MultiStark Soundness Gates & Keys:**
  - `formal-aiur.keys` at repo root (`CheckFormalKeys --self-test`/`--check`, `CheckCiFilters` 12,198 path checks).
  - Gate 1A (`t2-ixvm-soundness` + B1 `FieldLower.lean` `stripCheckU56 := false` preserved) & Gate 1B (Shape 17 in-circuit `SystemDeserialize.lean` unconditional `vk_digest` + `Pcs.lean` `tensorCapOk`, live `formal-package-tests multistark-verifier` passed in 487 ms).
- **Certified x86-64 Backend, `IxCCCorrect`, & `ArrayInline` (Section 2B — GREEN):**
  - P0 `IxCCCorrect/{Today,Trailer,VerifySound}.lean` + `X86/Exe/Validate.lean` (`programHeadersFor_mem_iff` / `programHeadersFor_zeroFilled_filter`) green.
  - P1 `Cfg.Rc.ArrayInline` (`arr_inlined_eval_sim`, `arr_inlined_entry_eval_sim`, `arr_inlined_object_call_sound`) wired into `ArrayPublic.lower` / `lowerUnified` + `UnifiedSound` + `OptReplayCore` (`layout.arrEnv`) green; `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.
  - `check-build-graph --root IxCC` (exit 0: 8,357 exact axiom assertions, 1,248 production modules), `check-trusted-externs --root IxCC` (exit 0: 0 native interfaces, 0 foreign symbols, 0 Cargo packages), `tests-exe --run` (10,792 live Linux assertions), `tests-rc-certificate`, `RcLowerTest` (9/9, 306 assertions), `check-x86-hardware` (71,375 cases), `check-steps` (9/9): **ALL PASS**.
- **SOTA Peer Benchmarks (Section 2C — GREEN):**
  - All 6 fairness fixes verified (`rbmap.c` genuine `rc == 1` reuse, `deriv.c` 64-entry stack worklist, `Nsieve.lean` packed `ByteArray` + fuel `m`, `Fannkuch.lean` early-exit `resetCount`, `Measure.lean` `valid := gate.isNone || quiet`, `Peers.lean` default `--rc-twins`/`--fair-big-div`/`ixcc-rc-opt`/`-O3`/common-intersection geomeans).
  - All 4 new SOTA benchmarks (**`knuth-bendix`**, **`boyer`**, **`aes`** FIPS-197 Appendix C.1, and self-hosted **`stark-key-validate`**) registered in `IxCC/benchmarks/comparisons/extra-fixtures.json` with Lean 4 + C99 + OCaml + CakeML twins; `bench-peers` & `bench-k45` built clean; all 8 modified/new C99 twins compiled with `cc -Wall -Wextra -Werror -std=c99 -O2` (0 warnings) and exact test & bench oracle parity against Lean 4.

---

## 2. Open Follow-Up & Next-Milestone Items

- **Pre-existing test note to investigate:** `IxCC/IxCCTests/Array/WireTests.lean` (`testBigNatLimbArray`, `BigNat mode 2` `.natOverflow` via `compileWireFromInput -> Rt.lowerRep`) triggers when `../.lake/build/bin/ix` is present (unrelated to `ArrayInline`/`UnifiedSound`; inspect `Rt.lowerRep` BigNat limb wiring from `4c19f9eaf`).
- **Soundness / Security:**
  - Split `PT_LOAD[0]` (`PF_R` vs `PF_R|PF_X`) in `X86/Exe/Write.lean` + `X86/Exe/Cert.lean` so `.rodata` and shell data are not mapped RX.
  - Prove `stream_shell_sound` for `StreamShell.lean` (mirroring `Plain/Proof/Shell.lean`), enforce `ArgRep.word` in `StreamShell.writeChecked`, and add `memory.writable` to `IoSyscall.read`.
  - Complete `Rt/BigNat/LowerRepBigProof.lean` end-to-end `Cfg → Lir` BigNat refinement to retire `uncertifiedPolicyBit` on `--bignat`.
  - Extend `VerifySound` / `VerifySoundShipped` / Mode `0x02` to cover `OptReplay` (`--opt`).
  - Discharge `x86-v0-local-semantics` Waves 1–5 against AWS LNSym / `sail-x86`.
- **Zero-FFI Verifier Completion:**
  - Add pure-Lean `compact-v1` + multi-arity FRI (`mla=3, lfp=8`) + `v6-zk` salted-Merkle verifier for Endpoint 1 (`IXSTARK6` v1/v3) to drop `rs_stark_shrinker_verify{,_aiur}`.
  - Add executable pure-Lean BN254/BLS12-381 pairing + PLONK/PackedShplonk verifier to drop `rs_l3_verify_bundle` / `rs_aiur_{compression,chain}_verify`.
- **x86 Performance & Structural Cleanup:**
  - Unify DR3 packed `ElemKind` + `Raw.withLayout` + `liveMapFull` with certified RC (2–6× K4 + 4–8× RSS cut).
  - Inline leaf RC drops + constructor scalar tails (`nscalar > 0`); multi-value `Prod` returns in `rax:rdx`; cross-join FBIP `reset`/`reuse`; `BigNat.NatEntry` + RC reclamation; immutable-load LICM + BCE; `push`/`pop` prologues + shrink-wrapping + `movsx` + `add`/`sub`-fused carry chains.
  - Consolidate the 6 parallel lowering pipelines in `Rt/` + `Cfg/` and split monolithic >3 KLOC proof files.
- **Note on `/home/sam/repos/ix.sb-ixcc`:** Earlier local CI edits (`bench-gpu-compress.yml`, `FormalAiur.lean`, `flake.nix`) remain preserved untouched on branch `sb/ixcc-gpu-ci-wip` (`114e1401f`).
