# IxCCAiur

`IxCCAiur` is the certified compiler bridge from [IxCC](../IxCC/README.md)'s
first-order intermediate representation (`IxCC.Fir`) to [Formal Aiur](../Aiur/Aiur/Modules.lean)
(`Aiur.Program`), enabling pure annotated Lean 4 programs to compile directly to
multi-STARK, single-circuit STARK, and legacy KZG/PLONK circuits without per-circuit
refinement proofs and without expanding the trusted computing base.

It is a standalone Lake package (`ix-cc-aiur`) so that `IxCC` and `IxCK` remain
strictly Mathlib-free while `IxCCAiur` composes `IxCC` with `Aiur` (which uses
Mathlib's algebraic field hierarchy). Nothing in `Ix`, `IxCK`, or `IxCC`
imports `IxCCAiur`.

For the soundness chain, optimization architecture, and multi-endpoint
compression overview, see [IxCCAiur.lean](IxCCAiur.lean) and [docs/claims.md](../docs/claims.md).

## Compilation pipeline

```text
Pure Lean 4 (+ open scoped Ix.Circuit)
  ─ix compile --circuit-schedule-out --circuit-guesses-out→
    CLOSURE.ixe + SCHEDULE.json + GUESSES.json (Ixon addresses unchanged)
  ─IxCC.Recheck.ingress / frontAuto + Recheck.produceFir + Recheck.runFir→
    IxCC.Fir.Program (rechecked front-half certificate)
  ─IxCCAiur: GuessLower → TypedLower + Peephole → InlineFuse →
             PartialEval → FieldLower / CompressionIntrinsics / WitnessIO→
    Aiur.Modules.Program (Goldilocks | BN254 Fr | BLS12-381 Fr)
  ─Aiur.Modules.prepare + TypedWorld.check + Aiur.Optimized (+ DegreeBudget)→
    PACKAGE.ixa (v3) + PACKAGE.ixa.pin.json (+ optional ADVICE.ixa)
  ─Provers & Exporters (100% Pure Ix: Lean + Rust + Ix-CUDA)→
    • Single-Source IxVM Claims:    ixvm-proof (--pin, --advice, --controls)
                                    → ix-prover wrap-check (CompressWrap)
                                    & Endpoint 1 single_circuit_prove --ixvm-io
    • Multi-chip Goldilocks STARK:  crates/aiur/examples/ixcc_prove.rs
    • Endpoint 1 Single-Circuit:    wide_export / tiling_export2 --single-circuit
                                    → crates/aiur/examples/single_circuit_prove.rs
    • Endpoint 2 BLS12-381 PLONK:   plonk_export --bls12-381 (legacy demonstration)
                                    → plonk::native (Rust + Ix-CUDA + EIP-2537 Solidity)
    • Endpoint 3 BN254 L3 Stages:   wide_export / tiling_export2 / plonk_export (legacy demonstration)
                                    → plonk::native (Rust + Ix-CUDA + EIP-196/197 Solidity)
    • Fermat 256-Byte Groth16 Demo: aiur_backend::groth16 (Rust/CUDA/Solidity)
                                    ↔ Compression/Groth16X86.lean (IxCC standalone x86-64 ELF)
```

## Package layout

### Core lowering, simulation, and certification (`IxCCAiur/IxCCAiur/`)

| Module(s) | Role |
|---|---|
| `FirFacts.lean`, `Lower.lean`, `Gadgets.lean`, `Backward.lean` | Base `IxCC.Fir` → `Aiur.Generic.Program` lowering, `UInt8`/`UInt64` and `wDivmod` (`ixcc.divmod64`) gadget soundness, and backward simulation. |
| `World.lean`, `Compose.lean`, `Claim.lean`, `Progress.lean`, `Instance.lean` | World check (`World.checkWorld`), composition with `IxCC.Recheck.runFir`, source-progress elimination (`Progress.checkShape`), and public claim theorems. |
| `CompiledCert.lean` | Composes `IxCCAiur` soundness with Formal Aiur's `Aiur.Audit` into self-contained `Cert`, `TypedCert`, and `AliasedTypedCert` (`--entry-name ... --assert-ok`) compiled-artifact certificates. |
| `Schedule.lean`, `ScheduleJson.lean`, `Hints.lean` | Ingests `"ixcc/circuit-schedule/1"` JSON sidecars (inline, noinline, group, unroll, lanes, budget, range-table, static, repr, intrinsic, split-fastpath, guess metadata) and Lean evaluator hint dispatch. |
| `TypedRep.lean`, `TypedLower.lean`, `TypedGadgets.lean`, `TypedWorld.lean`, `Peephole.lean` | Shape-directed unboxed lowering (`Field`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, flat tuples/enums), 30-function `.u32`/`.u64` body checker (`checkU32Functions`), and verified peephole rewrites (`add3`, `rotr8`/`16`, `xor_rotr7`/`12`, byte shifts). |
| `TypedBackward.lean`, `TypedClaim.lean` | Full backward simulation (`typed_backward_sound`, `typed_circuit_sound_goldilocks`) and source-level claim theorems (`typed_accepted_nat`, `typed_accepted_enum`) for typed unboxed lowering. |
| `InlineFuse.lean`, `InlineFuseProof.lean` | Sharing-aware function inlining, let-flattening, peephole, and dead-function pruning with full backward simulation. |
| `PartialEval.lean`, `PartialEvalProof.lean` | Heap-dereferencing compile-time partial evaluation collapsing static verifier keys and DAGs into straight-line arithmetic with backward simulation. |
| `FieldLower.lean`, `FieldLowerProof.lean` | Native ambient `Field` intrinsic lowering (`field.{add,sub,mul,neg,inv,div,is_zero,eq}`) over Goldilocks, BN254 `Fr`, and BLS12-381 `Fr`, downgrading pure-field circuits to `TableTier.none` (0 fixed rows). |
| `GuessLower.lean`, `GuessLowerProof.lean` | Tier-2 non-deterministic `guess f c θ [θc]` lowering to checked `"ixcc.guess.<fn>"` hint calls with backward soundness. |
| `Blake3Spec.lean` | Standalone Tier-1 `Aiur.Library.Blake3` world specification (24 `EvalFn` contracts, zero `IxVM` imports). |
| `WitnessIO.lean` | Checked `StarkIO` (`stark.io.*`), `KzgIO` (`kzg.io.*`), and `IxVMIO` (`ixvm.io.{claim,info,read,tag}` + `Prog::D<id>` ↔ `Bytes::Stream` adapters) witness-stream ingress modules with existential NP backward soundness (`witness_stream_exists`, `witness_wrapper_sound`, `witness_wrapper_assertOk_sound`, `ixvmIOWorld_of_check`, `ixvmIOWorld_of_blake3`). |
| `CompressionIntrinsics.lean` | Multi-field compression and IxVM intrinsics (`goldilocks.*` native/emulated with BLS12-381/BN254 no-wrap bounds, `blake3.{compress_init,hash,hash_words,pack_digest}`, `stark.io.*`, `kzg.io.*`, `ixvm.io.*`), custom `--entry-name` / `--assert-ok` ABI aliasing (`aliasEntry_sound`, `aliasEntry_sound_of_check`), and deduplicated 3-field linker (`linkedProgramWith`). |
| `Fib.lean`, `Gcd.lean`, `Roots.lean` | Kernel-discharged `Instance.accepted_nat` end-to-end instances (`fib`, `gcd`, `evenOdd`, `sfib`, `tak`). |
| `Driver.lean`, `Main.lean` | Executable driver (`ixcc-aiur`), BLAKE3 pin JSON generator (`PACKAGE.ixa.pin.json`), tunable `.ixe`/ANF budgets (`--max-ixe-bytes`, `--max-back-work`, `--anf-*`), and cross-evaluator agreement checks. |
| `Audit.lean` | Complete `#guard_msgs` theorem-signature and `#print axioms` audit surface (including `IxVMIO`, `AliasedTypedCert`, and `IxCCAiur.IxVM.Soundness`, verified by `leanchecker IxCCAiur.Audit IxCCAiur.IxVM.Soundness`). |

### Single-source `IxCK` → `IxVM::verify_claim` circuit (`IxCCAiur/IxCCAiur/IxVM/`)

Compiles the certified `IxCK` kernel (preserving the unmodified host admission
pipeline `Ix.Kernel.Admission.checkBytes` / `Ix.Kernel.Cached.checkDecls` /
`Ix.Kernel.Audit.Roots`, backed by additive certified fast-checker modules in
`IxCK/Kernel/{Env,Checker,Verify,Audit}/` with 5 standalone `leanchecker`
audits: `RebaseAudit`, `SilentAudit`, `IndexedAudit`, `TrieAudit`, `FinalAudit`)
directly into a Formal Aiur `IxVM::verify_claim` circuit (8 flat Goldilocks
`Field` public inputs `d0..d7`, unit `()` output) using out-of-band
`Ix.Circuit` annotations so Ixon content addresses stay strictly invariant:

| Module | Role |
|---|---|
| `IxVM/Wire.lean` | Pure monomorphic `ByteList`/`NatList`/`DigestWords` ADTs, exact Ixon v5 `TagN` and `IxVM` claim header decoders (rejecting retired variant `9`), and `ixvm.io.*` / `blake3.*` intrinsic stubs. |
| `IxVM/IxonWire.lean` | Pure first-order Ixon v5 constant decoder/serializer, list-based `RoleTable` validator, `AssumptionTree` Merkle verifier, and lowering to `Ix.Kernel` types (zero `EStateM`, `Std.HashMap`, or `USize`). |
| `IxVM/ClaimVerify.lean` | Full claim verifier covering `Eval` (3), `Check` (4), `CheckEnv` (5), `Reveal` (6), `Contains` (7), and `Binding` (10) over certified `Ix.Kernel` trie/final fast-checker and pure reference entrypoints. |
| `IxVM/Entry.lean` | 8-word `IxVM::verify_claim` ABI entrypoints (`entryCheckSlice`, `entryCheckCoreSlice`, and the `verify` alias `verifyPure`) importing zero `Ix.Compile.CircuitContract`, `Aiur`, or `Mathlib`. |
| `IxVM/PureVerify.lean` | Pure parameter-taking `IxCCAiur.IxVM.verify` over `VerifyParams` with real `Blake3.Pure` (zero IO placeholders), closing `D2′` orphan recursors, `V1`–`V5` assumed-edge/unsafe/inert-role checks, `D2` `seedsStored`, `D5` 111-role `allRolesBoundB` + `checkRoleEquationsStrictFO`, `D6` strict `exprEqFO`, and `K1`–`K5` assumed-block coherence. |
| `IxVM/VerifySemantics.lean`, `IxVM/AxiomsTreeSemantics.lean`, `IxVM/PartitionGlue.lean` | Non-vacuous byte-tied semantic soundness of `IxCCAiur.IxVM.verify = 1`, run-hashed `ByteArray` `no-False` corollaries, unconditional `Binding` `PrimEqnEnv`/`PrimEnableValid`, and `TopoShardOrdered` sharded multi-leaf gluing (`Ix.Cert.Aggr.CompiledLeaf`). |
| `IxVM/CompiledVerifyBridge.lean`, `IxVM/CompiledChain.lean`, `IxVM/CompiledDriverBridge.lean`, `IxVM/CompiledEndToEnd.lean` | Zero-`hDepth` certified `--params-entry` compiler bridges (`--preset ixvm` default `fuel_erase_min = 2^61` at `rowCap = 2^39`), `.ixa`/VK pinning, and CertiFRI probabilistic 124b single-run / 123b two-run `VSet.{u}` `no-False` theorems. |
| `IxVM/Schedule.lean` | Out-of-band `open scoped Ix.Circuit` `@[circuit_inline]`, `@[circuit_noinline]`, and `@[circuit_intrinsic]` bindings on `IxCCAiur.IxVM.*` and `Ix.Kernel` (0 Ixon address mutation; omitted from `IxCCAiur`'s default Lake `roots` and built on demand as `IxCCAiur.IxVM.Schedule`). |
| `IxVM/Soundness.lean`, `IxVM/RuntimeAudit.lean` | Diagnostic-slice soundness theorems and compiled-IR runtime-closure audit (`partial`/`unsafe`/`@[extern]`/`implemented_by`/`@[csimp]` = zero project FFI; `[propext, Classical.choice, Quot.sound]` only). |
| `IxVM/Fixtures.lean` | Real `IxCK.Fixtures.IxonFixtures` + pure-Lean BLAKE3 82-test `#guard` suite across `Check`, `CheckEnv`, `Eval`, `Reveal`, `Contains`, `Binding`, forged `False` rejection, tampered BLAKE3 rejection, and retired variant `9` rejection (built automatically on every `lake -d IxCCAiur build`). |

### Certified Frontend circuits (`IxCCAiur/IxCCAiur/Frontend/`)

Compiles all **4/4** pure `VerifyParams` frontend verifiers (`verifyParsePure`, `verifyElabPure`,
`verifyElabStxPure`, and `verifyElabIxonLitePure`) under the exact 9-argument certified
`--params-entry` ABI, with end-to-end 124-bit single-run and 123-bit `Frontend → IxonLite → Compiled IxVM → VSet.{u}` soundness in `IxCCAiur/IxCCAiur/Frontend/CompiledEndToEnd.lean` (zero `sorry`, standard axioms only).

### End-to-end compression & multi-hop refinement (`IxCCAiur/IxCCAiur/Compression/Refine/`)

The 202-root SHA-256 definitional closure manifest `Refine.EndToEnd.CompiledIxVMClosureManifest`
(`Tests/Fixtures/compiled-ixvm-e2e-closure-manifest.txt`, `54,518` lines / `54,515` constants, pinned digest
`aa927aaf...`, strictly `[propext, Classical.choice, Quot.sound]`) pins end-to-end soundness
across:

- **`Refine.EndToEnd.{CompiledIxVM128,CompiledIxVMAggrE2E,CompiledIxVMOuterE2E}`**: 124b/123b leaf & two-run `VSet.{u}` `no-False`, 123b arbitrary-depth aggregation PCD (both `handwritten_aggr` and `fixed_ixvm_aggr` across `sharded_topoOrdered`, Shape-16 `Catalog`, Shape-17 `DynamicLink`, and Shape-18 `LinkedCheckEnv`), and 3-stage transparent & pinned-VK `--stark-zk` outer STARK compression.
- **`Refine.Outer.{StarkShrinkNarrowRefines,StarkShrinkNarrowCompressWrapRefines,StarkShrinkNarrowFixedHopRefines}`**: constructive refinement of `MultiStark.StarkShrinkNarrow.recursionProgram`, `compressWrapProgram` (`CompressWrap::verify_root`), and `FixedHopKey.program` (`FixedHop::verify_root` / `FixedHop::verify_pinned`), aligned with `Blake3::compress_channel_carrier`.
- **`Refine.EndToEnd.{ConstructiveMultiHopE2E,ConstructiveMultiHopAllShapesE2E}`**: constructive, bridge-free 3-stage multi-hop `LeanTiling2V1` E2E (`120` all-shapes capstones across all 4 production root shapes × 2 aggregators × `{multihop, 4hop, 8hop}` up to `MAX_AIUR_HOPS = 8` × 5 modes including heterogeneous transparent + pinned-VK `--stark-zk` chains).
- **`Refine.EndToEnd.{FrontendOuterE2E,FrontendTiling2E2E,FrontendMultiHopE2E}`**: 4-stage `Frontend (verifyElabIxonLitePure) → IxonLite → Compiled IxVM → Aggregation → Outer STARK` E2E (`72` multi-hop 4-stage capstones in `FrontendMultiHopE2E` across all 4 shapes, up to `MAX_AIUR_HOPS = 8`).
- **`Refine.EndToEnd.{CompiledIxVMDlcOuterE2E,CompiledIxVMDlcWitness}`**: 48 3- & 4-stage Shape-17 `DynamicLink` & Shape-18 `LinkedCheckEnv` outer capstones plus the concrete, non-vacuous Shape-17 DLC witness backed by `FibCert` (`K1.fib`).
- **`Refine.EndToEnd.{CompressWrapMultiHopE2E,ShippedCompressWrapMultiHopE2E}`**: shipped `"ix/compress-wrap/v1\0"` statement-root multi-hop 3- & 4-stage E2E (`72 + 72` capstones across `CompressWrap::verify_root` & `FixedHop::verify_root` up to `MAX_AIUR_HOPS = 8`, plus live `outerClaimOkTiling2Checked = true` shipped capstones across all 4 production root shapes).
- **`Refine.EndToEnd.{CompiledIxVMQrom,CompiledIxVMOuterQrom,CompiledIxVMFullQrom}`**: single-shared-QRO post-quantum standard-QRO soundness (`40` multi-circuit headlines in `CompiledIxVMOuterQrom` plus 4-circuit full-stack `Frontend + IxVM + Aggr + EP1`, zero-loss `ShardedTopo`, explicit `no-False`, and explicit-chain `k`-hop/`4`-hop/`8`-hop QROM in `CompiledIxVMFullQrom`, in the ideal-sponge standard QRO without quantum rewinding).

### Pure annotated Lean 4 examples and compression verifiers

All files in `IxCCAiur/IxCCAiur/Examples/` and `IxCCAiur/IxCCAiur/Compression/` import **only**
`Ix.Compile.CircuitContract` (plus their sibling wire module) — zero `MultiStark`,
`Aiur`, `IxCC`, or `Mathlib` imports — and preserve 100% identical Ixon content
addresses with or without `Ix.Circuit` attributes.

| File | Description |
|---|---|
| `Examples/Blake3Block.lean` | Zero-annotation pure Lean 4 BLAKE3 compression function (`UInt32` arithmetic). |
| `Examples/MmcsPure.lean` | Batched MMCS Merkle opening verifier. |
| `Examples/KzgAlgebraPure.lean` | KZG algebraic OOD/LogUp frame verifier demonstrating `--partial-eval --field-lower` static VK specialization. |
| `Examples/CurveOpsPure.lean` | Single-source multi-curve BN254 (`4×80b`) and BLS12-381 (`5×80b`) `Fq`/`G1` arithmetic with 5 kernel-admitted `checked def` guesses. |
| `Examples/FriPure.lean` | Protocol `v6` cubic extension $\mathbb{F}_p[X]/(X^3-X-1)$ and multi-arity FRI verifier. |
| `Examples/MultiStarkV6Pure.lean` | Unified 4-pillar Protocol `v6` Multi-STARK verifier (keyed BLAKE3/compact transcript, MMCS, AIR+LogUp OOD, cubic FRI + 3 Tier-2 guesses). |
| `Compression/StarkWire.lean`, `Compression/CompressWrapPure.lean` | Full-modulus 64-bit Goldilocks ($p = 2^{64} - 2^{32} + 1$) `CompressWrap` / `CompressGL` wire decoder and verifier (`"ix/compress-wrap/v1\0"`). |
| `Compression/KzgWire.lean`, `Compression/KzgPackedPure.lean` | Single-source BN254 and BLS12-381 production packed-SHPLONK KZG verifier (`CompressNarrowFixed::step_v1`, `CompressFinalNarrow::verify_accumulator_v1`, 18/22 affine-u80 terminal words). |
| `Compression/PairingPure.lean` | Single-source BN254 and BLS12-381 optimal Ate 2-pairing `PairingCheck` (zero-inversion residue-witnessed final exp $f^{q^6-1} = c^\lambda$ + inversion-free BLS12 subgroup check), exporting self-contained `outputs = 0` `ix-aiur-scs-v1` circuits. |
| `Compression/Groth16X86.lean` | Standalone 0-import pure Lean 4 BN254 Groth16 prover & verifier (`9 × 29-bit` `< 2^63` CIOS Montgomery limbs, full optimal Ate pairing + exact final exp) compiled directly via certified `IxCC` (`ixcc compile --exe [--machine]`) into a ~215 KiB static x86-64 ELF (standalone native binary, zero Rust/C/libc). |

## `ixcc-aiur` CLI reference

```sh
lake -d IxCCAiur exe ixcc-aiur CLOSURE.ixe [EQUATIONS.json | --equations EQUATIONS.json] \
  [--preset ixvm] [--uncertified] [--root NAME|ADDR|NAME=ADDR] [--args N,N,...] [-o PACKAGE.ixa] [--advice-out ADVICE.ixa] \
  [--exec] [--typed] [--params-entry | --recursive-entry | --aggr-envelope-entry | --aggr-range-entry | --aggr-wrap-entry KIND | --aggr-pair-entry KIND] [--inline-fuse] [--partial-eval] [--field-lower] [--goldilocks-limb-fast] [--goldilocks-limb-add] \
  [--field goldilocks|bn254|bls12-381] [--degree-budget] [--log-blowup N] [--fuel-erase-min N] \
  [--enable-guesses] [--skip-aiur-eval] [--schedule SCHEDULE.json] \
  [--entry-name NAME] [--assert-ok] [--emulate-goldilocks] [--link-blake3] [--witness-io] \
  [--max-ixe-bytes N] [--max-back-work N] [--anf-inline-size N] \
  [--anf-inline-rounds N] [--anf-max-specs N] [--no-inline] [--pair-table] [--stats]
```

| Flag | Effect |
|---|---|
| `CLOSURE.ixe` | Anonymous Ixon closure emitted by `ix compile`. If `EQUATIONS.json` is omitted, `Driver.frontAuto` auto-discovers equations via `Src.AutoHints`. |
| `--preset ixvm` | Certified-by-default IxVM preset (`--params-entry`, default fuel floor `2^62 - 1`, row cap `2^39`, certified inline fusion and constant folding, balanced grouping, `certifiedWordPrimsOnly = true`, passthrough `IxVM::verify_claim` alias). Combine with `--uncertified` for the legacy uncertified benchmark preset. |
| `--uncertified` | Opts out of fail-closed certified-by-default mode (required for wide fields `--field bn254\|bls12-381`, `--enable-guesses`, `--partial-eval`, `--field-lower`, and `--auto-vectorize`; stamps `"certified_build": false` on `PACKAGE.ixa.pin.json`). |
| `--root SPEC` | Selects the root declaration (`NAME`, hex `ADDR`, or `NAME=ADDR`). Export `0` of the selected root becomes the circuit entry. |
| `--params-entry` | Selects the certified `VerifyParams` entry (`Prog::params_main<i>(d0..d7)` reading records from `ixvm.params.*` channels); enabled by default under `--preset ixvm` and `--certified-build` (the earlier `--params-stream-entry` ABI is retired and rejected fail-closed). |
| `--recursive-entry` | Selects a root with two `StarkWire.Digest32Words` and three `StarkWire.ByteList` arguments. Its public entry takes two eight-word arrays, reads key, claims and proof from STARK channels 1, 2 and 0, and asserts that the verifier returned one. Use `--entry-name MultiStark::verify_multi_stark_proof` for the existing Rust executor. |
| `--aggr-envelope-entry` | Selects `AggrEnvelope.verify`, the complete dispatcher for shapes 0 through 18. |
| `--aggr-range-entry` | Selects shape 10 at `MultiStark::ix_aggr_range_leaf` with six keyed byte streams. |
| `--aggr-wrap-entry ixvm` or `--aggr-wrap-entry aggregate` | Selects shape 0 at `MultiStark::ix_aggr_wrap_ixvm` or shape 1 at `MultiStark::ix_aggr_wrap_aggregate`. Each reads five keyed streams and checks the corresponding inner claim. |
| `--args N,N,...` | Concrete `Nat` arguments used for FIR vs. Aiur cross-evaluation agreement and (with `--exec`) baked into the execution package. |
| `-o PACKAGE.ixa` | Writes an `.ixa` package (`IXAIURP\0` program package by default, or `IXAIURX\0` with `--exec`) plus `PACKAGE.ixa.pin.json` (`"ixcc-aiur-pin/1"`). |
| `--advice-out ADVICE.ixa` | Emits the unmodified pre-guess bytecode package so `ixvm-proof --advice`, `ixcc_prove --advice`, and `single_circuit_prove --advice` can answer all `"ixcc.guess.<fn>"` channels generically. |
| `--typed` | Enables shape-directed unboxed lowering (`TypedLower` + `Peephole`). |
| `--inline-fuse` | Enables certified `InlineFuse` (sharing-aware inlining, let-flattening, peephole, dead-function pruning). |
| `--partial-eval` | Enables certified `PartialEval` (compile-time specialization of static heap/VK inputs). |
| `--field-lower` | Enables certified `FieldLower` (`@[circuit_intrinsic "field.*"]` → native ambient `Field` ops, downgrading pure-field circuits to `TableTier.none`). |
| `--goldilocks-limb-fast` | Enables a checked single-limb path for multiplication modulo the Goldilocks order with `--field-lower`. The compiler checks the exact source operation and limb signature. Zero and canonical single-word operands use native field arithmetic. Other operands use the original arbitrary-precision body. |
| `--goldilocks-limb-add` | Independently enables the same checked path for addition modulo the Goldilocks order. Both limb options default to off and require native Goldilocks. |
| `--field TARGET` | Target prime field: `goldilocks` (default), `bn254`, or `bls12-381`. |
| `--degree-budget` | Enables quotient-aware `Aiur.Optimized.DegreeBudget` using `--log-blowup N` (default `2`) to select the optimal optimizer `maxDegree`. |
| `--enable-guesses` | Rewrites kernel-verified Tier-2 `checked def` / `@[circuit_guess]` functions to checked `"ixcc.guess.<fn>"` hint calls. |
| `--schedule SCHEDULE.json` | Loads `"ixcc/circuit-schedule/1"` JSON sidecar produced by `ix compile --circuit-schedule-out`. |
| `--entry-name NAME` | Exports a custom qualified ABI alias (e.g. `IxVM::verify_claim`, `CompressWrap::verify_root`, `CompressNarrowFixed::step_v1`) wrapping `Prog::main0`. |
| `--assert-ok` | Used with `--entry-name`: asserts `Prog::main0(...) == 1` and returns unit `()`. |
| `--emulate-goldilocks` | Links `Aiur.Library.Field.Goldilocks.Emulated` for `goldilocks.*` intrinsics over BN254 or BLS12-381. |
| `--link-blake3` | Explicitly links `Aiur.Library.Blake3` (`Blake3Spec`) and enables `blake3.{compress_init,hash,hash_words,pack_digest}` intrinsic lowering. |
| `--witness-io` | Explicitly links `WitnessIO` (`StarkIO` / `KzgIO` / `IxVMIO`) and enables `stark.io.*`, `kzg.io.*`, and `ixvm.io.*` intrinsic lowering. |
| `--max-ixe-bytes N` | Overrides the `.ixe` anonymous-closure decode byte cap (default `134,217,728` = `128 MiB`). |
| `--max-back-work N` | Overrides the certified `IxCC` ANF defunctionalization / back-end work budget (default `2^36`). |
| `--anf-inline-size N`, `--anf-inline-rounds N`, `--anf-max-specs N` | Overrides certified `IxCC` ANF inlining node threshold, inline round cap, and specialization cap. |
| `--skip-aiur-eval` | Skips Lean-side Aiur fuelled evaluation (keeps FIR evaluation) for large circuits where execution is delegated directly to the Rust prover. |
| `--no-inline`, `--pair-table`, `--stats` | Disables auto-inlining, forces the 65,536-row byte-pair table, and prints per-chip `(columns, calls, memory)` statistics. |

### Measuring IxVM-C function rows

Build `ix`, `ixck` and the release `ix-prover` binary from the same tree.
Use an IxVM-C training package compiled from the target verifier export
without `--profile-rows`. The training package can use a smaller row cap.
The release build still checks its full row cap, fuel and call depth.

From the repository root, run

```sh
bash Scripts/ProfileIxvmC.sh training.ixa work
```

The script exports a small Lean module with the default bindings and
checks the resulting environment. It splits the environment into 31 shards
and measures the compiled verifier on each nonempty typing shard and one
separate binding run. Shard ID 999 identifies the binding run. A rejected
execution stops profile generation. The profiler counts distinct queries
for each program function. Lookup tables occupy separate slots.

Review `work/profile.json` before updating `tools/ixvm-c-pgo.json`.
The compiler checks the function names in this file. A new verifier may
require fresh measurements even when its public interface is unchanged.

### Aggregation inputs

All three aggregation modes expose two arrays of eight public UInt32 words. They commit to the allowed-key blob and to the output claim. The full dispatcher uses the existing public name `MultiStark::ix_aggr` with its own package and verification key. Its private channel 0, key 0 carries one version-1 envelope. Convert an ordinary aggregation invocation to a separate file, preserving the public words and the original input.

```sh
lake -d IxCCAiur exe ixcc-aiur aggr.ixe --equations aggr.ixe.equations.json \
  --root AggrEnvelope.verify --schedule aggr.schedule.json --aggr-envelope-entry \
  --inline-fuse --field-lower --link-blake3 -o aggr.ixa
target/release/stark-verifier aggr-envelope ordinary.ixi envelope.ixi
target/release/stark-verifier execute aggr.ixa envelope.ixi
```

The specialized entries read the ordinary keyed streams directly. `stark-verifier range-invocation` encodes a shape-10 input. `stark-verifier aggr-wrap-invocation ixvm|aggregate` encodes the child key, claims and raw Multi-STARK proof for a wrap. The full and specialized packages have separate pins.

The fixture corpus exercises Rust conversion and the complete Lean verifier for all 19 shapes using nonempty Rust-generated STARK proofs under production FRI parameters. The small child circuits use stand-in verification keys. The specialized Rust CPU runs cover shapes 0, 1 and 10, including wrong public digests and malformed or misrouted private inputs.

The same 6,428-chip full dispatcher accepted a genuine input for every shape from
0 through 18. Its package BLAKE3 is
`791c95a258c01075c0ae76f9c123ca3220e1c49a4de186bee3a0eb4a3f549243`.
One 55-case CPU run accepted 12 inputs and rejected 43 controls at the verifier's
acceptance assertion. It covered structural pairing, cross-binding, catalog joins,
external proofs with and without bridge certificates, and equality and dynamic-link
evaluation discharge. The negative controls included a genuinely attested direct
Eval claim for disabled Mode 1.

The nonempty range measurements use shard zero of existing Rust batch proofs.
Times cover honest bytecode execution. Peaks for successful runs include loading
the package and running wrong-digest, swapped-slot and wrong-count controls.

| Fixture | Shard-proof vector | Full dispatcher | Scope peak |
|---|---:|---|---:|
| Endpoint 1 compact | 13,924 bytes | Accepted in 3.074 s | 9.6 GiB |
| Ix grouped, stage-1 pinned | 32,399 bytes | Accepted in 7.694 s | 11.9 GiB |
| Three-shard balanced, stage-1 pinned | 86,446 bytes | Reached the process memory limit | 16 GiB |

The specialized range package accepted the 86,446-byte vector in 36.588 s.

## Build, audit, and example commands

Build the library, `IxCCAiur.IxVM.Fixtures` `#guard` suite, and CLI, and verify
both axiom audit roots via `leanchecker` (after the root workspace dependencies
are present):

```sh
lake -d IxCCAiur build IxCCAiur IxCCAiur.IxVM.Fixtures IxCCAiur.IxVM.Schedule ixcc-aiur
lake -d IxCCAiur env leanchecker IxCCAiur.Audit IxCCAiur.IxVM.Soundness
```

Compile and prove a single-source `IxVM::verify_claim` circuit (zero Ixon
address mutation), run `--pin` + `--controls`, and verify `CompressWrap`
compatibility:

```sh
# 1. Compile out-of-band schedule + pure IxVM entry to Ixon closure + schedule sidecar
LEAN_PATH=IxCCAiur/.lake/build/lib/lean:$LEAN_PATH \
  lake exe ix compile --no-build IxCCAiur/IxCCAiur/IxVM/Schedule.lean \
  --consts IxCCAiur.IxVM.Entry.entryCheckSlice \
  --out /tmp/entryCheckSlice.ixe \
  --circuit-schedule-out /tmp/entryCheckSlice.schedule.json

# 2. Lower & link IxVMIO + Blake3 to Formal Aiur (.ixa + .ixa.pin.json)
lake -d IxCCAiur exe ixcc-aiur /tmp/entryCheckSlice.ixe \
  --root IxCCAiur.IxVM.Entry.entryCheckSlice \
  --typed --inline-fuse --link-blake3 --witness-io \
  --entry-name IxVM::verify_claim --assert-ok \
  --schedule /tmp/entryCheckSlice.schedule.json \
  -o /tmp/entryCheckSlice.ixa --stats

# 3. Prove, verify with artifact pin + negative controls, and check CompressWrap
cargo run --release -p ixvm --features parallel --bin ixvm-proof -- \
  prove /tmp/entryCheckSlice.ixa /tmp/case.ixi /tmp/case.proof \
  --pin /tmp/entryCheckSlice.ixa.pin.json --controls
cargo run --release -p ix-prover --features parallel --bin ix-prover -- \
  wrap-check /tmp/case.proof.vk /tmp/case.proof.claims /tmp/case.proof
```

Compile and prove a standalone compression verifier example end-to-end:

```sh
# 1. Compile pure Lean to Ixon closure + sidecar schedule
lake exe ix compile --no-build IxCCAiur/IxCCAiur/Examples/MultiStarkV6Pure.lean \
  --out /tmp/v6.ixe \
  --circuit-schedule-out /tmp/v6.schedule.json

# 2. Lower & optimize to Formal Aiur (.ixa + .ixa.pin.json + advice package)
lake -d IxCCAiur exe ixcc-aiur /tmp/v6.ixe \
  --root MultiStarkV6Pure.entryVerifyV6Compact \
  --args 1 \
  --typed --inline-fuse --enable-guesses --degree-budget \
  --schedule /tmp/v6.schedule.json \
  --exec -o /tmp/v6.ixa --advice-out /tmp/v6.advice.ixa --stats

# 3. Prove, verify, and run wrong-claim / wrong-hint negative controls
cargo run --release -p aiur --features parallel --example ixcc_prove -- \
  /tmp/v6.ixa --advice /tmp/v6.advice.ixa --pin /tmp/v6.ixa.pin.json
```

> **Note on `Compression/*.lean` with `ix compile --no-build`:**
> `CompressWrapPure.lean` imports `IxCCAiur.Compression.StarkWire` and
> `KzgPackedPure.lean` imports `IxCCAiur.Compression.KzgWire`. When invoking
> `ix compile --no-build`, first compile the wire module `.olean` into
> `IxCCAiur/.lake/build/lib/lean/IxCCAiur/IxCCAiur/Compression/` (`lake env lean -o ...`)
> and prepend `IxCCAiur/.lake/build/lib/lean` to `LEAN_PATH`.
