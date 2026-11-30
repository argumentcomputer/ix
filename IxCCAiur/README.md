# IxCCAiur

`IxCCAiur` is the certified compiler bridge from [IxCC](../IxCC/README.md)'s
first-order intermediate representation (`IxCC.Fir`) to [Formal Aiur](../Aiur/README.md)
(`Aiur.Program`), enabling pure annotated Lean 4 programs to compile directly to
multi-STARK, single-circuit STARK, and KZG/PLONK circuits without per-circuit
refinement proofs and without expanding the trusted computing base.

It is a standalone Lake package (`ix-cc-aiur`) so that `IxCC` and `IxCK` remain
strictly Mathlib-free while `IxCCAiur` composes `IxCC` with `Aiur` (which uses
Mathlib's algebraic field hierarchy). Nothing in `Ix`, `IxCK`, or `IxCC`
imports `IxCCAiur`.

For the full soundness chain, optimization architecture, multi-endpoint
compression design, and CPU benchmark tables, see
[docs/ixcc-aiur-compiler.md](../docs/ixcc-aiur-compiler.md).

## Compilation pipeline

```text
Pure Lean 4 (+ open scoped Ix.Circuit)
  ─ix compile (embeds unhashed Ixon §7 CircuitMeta; optional JSON sidecars)→
    CLOSURE.ixe (+ §7 [0xE8, 0x10] binary schedules & guesses; Ixon addresses unchanged)
  ─IxCC.Recheck.ingress / frontAuto + Recheck.produceFir + Recheck.runFir→
    IxCC.Fir.Program (rechecked front-half certificate)
  ─IxCCAiur: FuelErase → DeadFieldErase → SplitFastpath → PolyFunSpecialize →
             PolyShapeInfer → PtrEqReflect → GuessLower → TypedLower / BigNatLower
             + Peephole → InlineFuse → PartialEval → FieldLower /
             CompressionIntrinsics / {Kernel,Bytes,Codec,Container}PrimLink / WitnessIO→
    Aiur.Modules.Program (Goldilocks | BN254 Fr | BLS12-381 Fr)
  ─Aiur.Modules.prepare + TypedWorld.check + Aiur.Optimized (+ DegreeBudget / --group-plan)→
    PACKAGE.ixa (v3) + PACKAGE.ixa.pin.json (+ optional ADVICE.ixa)
  ─Provers, Audits & Exporters (100% Pure Ix: Lean + Rust + Ix-CUDA)→
    • Single-Source IxVM Claims:    ixvm-proof (prove/verify/vk-audit/bench-compare)
                                    → ix-prover wrap-check (CompressWrap)
                                    → ix-prover fft-compare (MultiSTARK v6 FFT/LDE)
                                    & Endpoint 1 single_circuit_prove --ixvm-io
    • Multi-chip Goldilocks STARK:  crates/aiur/examples/ixcc_prove.rs
    • Endpoint 1 Single-Circuit:    wide_export / tiling_export2 --single-circuit
                                    → crates/aiur/examples/single_circuit_prove.rs
    • Endpoint 2 BLS12-381 PLONK:   plonk_export --bls12-381
                                    → plonk::native (Rust + Ix-CUDA + EIP-2537 Solidity)
    • Endpoint 3 BN254 L3 Stages:   wide_export / tiling_export2 / plonk_export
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
| `Schedule.lean`, `ScheduleJson.lean`, `IxonSchedule.lean`, `Hints.lean` | Decodes native Ixon §7 binary `CircuitMeta` (`TagN(4, 0xE, 24)` = `[0xE8, 0x10]`, bit-exact with `Ix/Ixon/CircuitMeta.lean` and `crates/ixon/src/circuit_meta.rs`) and legacy `"ixcc/circuit-schedule/1"` JSON sidecars (inline, noinline, group, unroll, lanes, budget, range-table, static, repr, intrinsic, split-fastpath, fuel/nofuel, guess metadata), plus Lean evaluator hint dispatch. |
| `FuelErase.lean`, `DeadFieldErase.lean`, `SplitFastpath.lean`, `PolyFunSpecialize.lean`, `PolyShapeInfer.lean`, `PtrEqReflect.lean` | Zero-TCB certified FIR-to-FIR & shape passes: termination-fuel erasure (`evalCall_fuelErase_{exact,erased}`), unread-field / `Squash` erasure (`evalCall_deadFieldErase`), fast-path/cold-path `case` arm outlining (`evalCall_splitFastpath`), polyvariant function specialization (`evalCall_polyFunSpecialize`), Union-Find polyvariant `ShapeInfer` re-checked by `IxCC.Fir.Shape.check`, and certified reflexive equality O(1) pointer-equality short-circuiting (`evalCall_refl_of_checkReflEq`). |
| `TypedRep.lean`, `TypedLower.lean`, `TypedGadgets.lean`, `TypedWorld.lean`, `Peephole.lean` | Shape-directed unboxed lowering (`Field`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, flat tuples/enums), 30-function `.u32`/`.u64` body checker (`checkU32Functions`), fast `u8`/`divmod_256_56` gadgets, and verified peephole rewrites (`add3`, `rotr8`/`16`, `xor_rotr7`/`12`, byte shifts). |
| `BigNatLower.lean`, `BigNatProof.lean` | Flow-selective arbitrary-precision multi-limb `Nat` lowering (`BigRep.bigNat` → `Lists::List<UInt64::U64>`) with zero overhead on bounded `< 2^56` `Nat`s and full operational soundness (`bigNatLower_sound_of_check`, `eval_bigPtrEq_wrapper_sound`). |
| `TypedBackward.lean`, `TypedClaim.lean` | Full backward simulation (`typed_backward_sound`, `typed_circuit_sound_goldilocks`, `eval_ptrEqWrapperBody_sound`) and source-level claim theorems (`typed_accepted_nat`, `typed_accepted_enum`) for typed unboxed lowering. |
| `InlineFuse.lean`, `InlineFuseProof.lean` | Sharing-aware function inlining, let-flattening, peephole, and dead-function pruning with full backward simulation. |
| `PartialEval.lean`, `PartialEvalProof.lean` | Heap-dereferencing compile-time partial evaluation collapsing static verifier keys and DAGs into straight-line arithmetic with backward simulation. |
| `FieldLower.lean`, `FieldLowerProof.lean` | Native ambient `Field` intrinsic lowering (`field.{add,sub,mul,neg,inv,div,is_zero,eq}`) over Goldilocks, BN254 `Fr`, and BLS12-381 `Fr`, downgrading pure-field circuits to `TableTier.none` (0 fixed rows). |
| `GuessLower.lean`, `GuessLowerProof.lean` | Tier-2 non-deterministic `guess f c θ [θc]` lowering to checked `"ixcc.guess.<fn>"` hint calls and word-folding (`evalRhs_foldWord64Rhs`) with backward soundness. |
| `Blake3Spec.lean`, `Blake3KeyedSpec.lean` | Standalone Tier-1 `Aiur.Library.Blake3` world specifications: 24 base `EvalFn` contracts plus field-polymorphic keyed (`KEYED_HASH`), two-pass `derive_key`, and all 11 Protocol `v6`/`v6-zk` domain contracts across Goldilocks, BN254 `Fr`, and BLS12-381 `Fr`. |
| `KernelPrimSpec.lean`, `KernelPrimLink.lean` | Standalone 62-chip `KernelPrim` Formal Aiur library & certified `@[circuit_intrinsic "ixvm.prim.*"]` linker covering 36 verified primitives (multi-limb `Nat`, signed `Int`, arbitrary-width `BitVec`, UTF-8 / `Bytes::Stream`) with demand-driven 3-field linking and backward soundness. |
| `BytesPrimSpec.lean`, `BytesPrimLink.lean` | Standalone `BytesPrim` Formal Aiur library & certified `@[circuit_intrinsic "ixvm.bytes.*"]` / `"blake3.hash_*"` linker covering 16 bulk-byte, 32-byte address/digest equality & conversion, crumb decomposition, and fixed-width BLAKE3 ops with demand-driven 3-field linking and backward soundness. |
| `CodecPrimSpec.lean`, `CodecPrimLink.lean` | Standalone `IxCodec` Formal Aiur library & certified `@[circuit_intrinsic "ixvm.codec.*"]` linker covering generic binary stream and TagN varint decoding into native 1-column `Field` scalars (`lo56 < 2^56`, `hi8 < 256`) with zero new fixed tables and backward soundness. |
| `ContainerPrimSpec.lean`, `ContainerPrimLink.lean` | Standalone `ContainerPrim` Formal Aiur library & certified monomorphic-per-value-rep `@[circuit_intrinsic "ixvm.{table,map}.*"]` linker covering 12 pure immutable container ops (`IdxTable`, 16-way static radix `Idx16Table`, and 16-way address-keyed `FlatRadixMap`) with zero new fixed tables and backward soundness. |
| `WitnessIO.lean` | Checked `StarkIO` (`stark.io.*`), `KzgIO` (`kzg.io.*`), and `IxVMIO` (`ixvm.io.{claim,info,read,tag}` + word-keyed readers + `Prog::D<id>` ↔ `Bytes::Stream` adapters) witness-stream ingress modules with existential NP backward soundness (`witness_stream_exists`, `witness_wrapper_sound`, `witness_wrapper_assertOk_sound`, `ixvmIOWorld_of_check`, `ixvmIOWorld_of_blake3`). |
| `CompressionIntrinsics.lean`, `CompressionIntrinsicsProof.lean` | Multi-field compression and IxVM intrinsics (`goldilocks.*` native/emulated with BLS12-381/BN254 no-wrap bounds, `blake3.{compress_init,hash,hash_words,pack_digest}`, `stark.io.*`, `kzg.io.*`, `ixvm.io.*`), custom `--entry-name` / `--assert-ok` ABI aliasing (`aliasEntry_sound`, `aliasEntry_sound_of_check`), deduplicated 3-field linker, and complete backward soundness (`lowerCompressionOps_backward`, `CompressionCert`). |
| `Fib.lean`, `Gcd.lean`, `Roots.lean` | Kernel-discharged `Instance.accepted_nat` end-to-end instances (`fib`, `gcd`, `evenOdd`, `sfib`, `tak`). |
| `Driver.lean`, `Main.lean` | Executable driver (`ixcc-aiur`), BLAKE3 pin JSON generator (`PACKAGE.ixa.pin.json`), tunable `.ixe`/ANF/fuel/grouping options (`--max-ixe-bytes`, `--max-back-work`, `--anf-*`, `--auto-group`, `--group-plan`, `--no-fuel-erase`, `--no-dead-field-erase`, `--no-embedded-meta`), and cross-evaluator agreement checks. |
| `Audit.lean` | Complete `#guard_msgs` theorem-signature and `#print axioms` audit surface across every lowering pass, spec, verified precompile package, `IxVMIO`, `AliasedTypedCert`, and `IxCCAiur.IxVM.Soundness` (replayed by `leanchecker`). |

### Single-source `IxCK` → `IxVM::verify_claim` circuit (`IxCCAiur/IxCCAiur/IxVM/`)

Compiles the certified `IxCK` kernel directly into a Formal Aiur
`IxVM::verify_claim` circuit (8 flat Goldilocks `Field` public inputs `d0..d7`,
unit `()` output) while leaving the audited host admission pipeline
(`IxCK.Kernel.Admission.checkBytes`, `IxCK.Kernel.Cached.checkDecls`, and
`IxCK.Kernel.Audit.Roots`) untouched. Circuit-friendly zero-closure / indexed /
growing-trie / shard-immutable `FinalEnv` kernel variants live in **additive
certified modules** under `IxCK/Kernel/{Env,Checker,Verify,Audit}/` (guarded by
5 standalone `leanchecker` roots: `RebaseAudit`, `SilentAudit`, `IndexedAudit`,
`TrieAudit`, `FinalAudit`), and out-of-band `Ix.Circuit` scheduling keeps Ixon
content addresses strictly invariant:

| Module | Role |
|---|---|
| `IxVM/Wire.lean` | Pure monomorphic `ByteList`/`NatList`/`DigestWords` ADTs, exact Ixon v5 `TagN` and `IxVM` claim header decoders (rejecting retired variant `9`), and `ixvm.io.*` / `blake3.*` intrinsic stubs. |
| `IxVM/IxonWire.lean` | Pure first-order Ixon v5 constant decoder/serializer, list-based `RoleTable` validator, `AssumptionTree` Merkle verifier, and lowering to `Ix.Kernel` types (zero `EStateM`, `Std.HashMap`, or `USize`). |
| `IxVM/ClaimVerify.lean` | Full first-order claim verifier covering `Eval` (3), `Check` (4), `CheckEnv` (5), `Reveal` (6), `Contains` (7), and `Binding` (10) over certified `IxCK` (`checkDeclsTrieFinal`, `checkDeclsTrie`, compositional frontier interleaving, and `checkDeclsPure`). |
| `IxVM/Entry.lean` | 8-word `IxVM::verify_claim` ABI entrypoints (`entryCheckSlice`, `entryCheckCoreSlice`, `verifyContains`, `verifyReveal`, `verifyClaim`) importing zero `Ix.Compile.CircuitContract`, `Aiur`, or `Mathlib`. |
| `IxVM/Schedule.lean` | Out-of-band `open scoped Ix.Circuit` `@[circuit_inline]`, `@[circuit_noinline]`, `@[circuit_group]`, `@[circuit_guess]`, and `@[circuit_intrinsic]` bindings on `IxCCAiur.IxVM.*` and `Ix.Kernel` (0 Ixon address mutation; omitted from `IxCCAiur` Lake `roots` and compiled from the root workspace). |
| `IxVM/Soundness.lean` | End-to-end compositional soundness theorems composing `CompiledCert.{TypedCert, AliasedTypedCert}` + `aliasEntry_sound_of_check` with `IxCK`'s `AcceptsRef` / `SilentRef` / `TrieRef` / `FinalRef` capstones (`StrongModel`, `ValueClauses`, `no_proof_of_False`, `no_proof_of_Empty`) (`[propext, Classical.choice, Quot.sound]` only; pinned in `IxCCAiur.Audit` and checked by `leanchecker IxCCAiur.IxVM.Soundness`). |
| `IxVM/Fixtures.lean` | Real `IxCK.Fixtures.IxonFixtures` + pure-Lean BLAKE3 `#guard` suite (82 `#guard` checks covering `Check`, `CheckEnv`, `Eval`, `Reveal`, `Contains`, `Binding`, 108/108 `roleEqnsSpec?` parity, forged `False` rejection, tampered BLAKE3 rejection, and retired variant `9` rejection; built automatically on every `lake -d IxCCAiur build`). |

### Pure annotated Lean 4 examples and compression verifiers

All files in `IxCCAiur/Examples/` and `IxCCAiur/Compression/` import **only**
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
  [--root NAME|ADDR|NAME=ADDR] [--args N,N,...] [-o PACKAGE.ixa] [--advice-out ADVICE.ixa] \
  [--exec] [--typed] [--inline-fuse] [--partial-eval] [--field-lower] \
  [--field goldilocks|bn254|bls12-381] [--degree-budget] [--log-blowup N] \
  [--enable-guesses] [--skip-aiur-eval] [--skip-shape-check] \
  [--auto-group] [--auto-group-max-members N] [--group-plan PLAN.json] \
  [--schedule SCHEDULE.json] \
  [--entry-name NAME] [--assert-ok] [--emulate-goldilocks] [--link-blake3] [--witness-io] \
  [--max-ixe-bytes N] [--max-back-work N] [--anf-inline-size N] \
  [--anf-inline-rounds N] [--anf-max-specs N] \
  [--no-fuel-erase] [--fuel-erase-min N] [--no-dead-field-erase] \
  [--no-embedded-meta] [--no-inline] [--pair-table] [--stats]
```

| Flag | Effect |
|---|---|
| `CLOSURE.ixe` | Anonymous or named Ixon closure emitted by `ix compile`. Embedded Ixon §7 binary `CircuitMeta` is decoded automatically (disable via `--no-embedded-meta`). If `EQUATIONS.json` is omitted, `Driver.frontAuto` auto-discovers equations via `Src.AutoHints`. |
| `--root SPEC` | Selects the root declaration (`NAME`, hex `ADDR`, or `NAME=ADDR`). Export `0` of the selected root becomes the circuit entry. |
| `--args N,N,...` | Concrete `Nat` arguments used for FIR vs. Aiur cross-evaluation agreement and (with `--exec`) baked into the execution package. |
| `-o PACKAGE.ixa` | Writes a v3 `.ixa` package (`IXAIURP\0` program package by default, or `IXAIURX\0` with `--exec`) plus `PACKAGE.ixa.pin.json` (`"ixcc-aiur-pin/1"`). |
| `--advice-out ADVICE.ixa` | Emits the unmodified pre-guess bytecode package so `ixvm-proof --advice`, `ixcc_prove --advice`, and `single_circuit_prove --advice` can answer all `"ixcc.guess.<fn>"` channels generically. |
| `--typed` | Enables shape-directed unboxed lowering (`TypedLower` / `BigNatLower` + `Peephole`). |
| `--inline-fuse` | Enables certified `InlineFuse` (sharing-aware inlining, let-flattening, peephole, dead-function pruning). |
| `--partial-eval` | Enables certified `PartialEval` (compile-time specialization of static heap/VK inputs). |
| `--field-lower` | Enables certified `FieldLower` (`@[circuit_intrinsic "field.*"]` → native ambient `Field` ops, downgrading pure-field circuits to `TableTier.none`). |
| `--field TARGET` | Target prime field: `goldilocks` (default), `bn254`, or `bls12-381`. |
| `--degree-budget` | Enables quotient-aware `Aiur.Optimized.DegreeBudget` using `--log-blowup N` (default `2`) to select the optimal optimizer `maxDegree`. |
| `--enable-guesses` | Rewrites kernel-verified Tier-2 `checked def` / `@[circuit_guess]` functions to checked `"ixcc.guess.<fn>"` hint calls. |
| `--schedule SCHEDULE.json` | Loads an explicit `"ixcc/circuit-schedule/1"` JSON sidecar (merged/overriding embedded Ixon §7 binary metadata). |
| `--auto-group`, `--auto-group-max-members N` | Enables automatic chip grouping (default cap `24` members per group) to reduce active circuit count while preserving Protocol `v6` VK wire limits. |
| `--group-plan PLAN.json` | Applies an explicit profile-guided chip grouping plan (`[[groupName, [chip1, ...]], ...]`, e.g. emitted by `Aiur/Examples/GroupingSearch.lean --shard-profile`) certified through `Aiur.Optimized.Grouping.preparePlan`. |
| `--no-fuel-erase`, `--fuel-erase-min N` | Disables certified `FuelErase` (enabled by default) or overrides its minimum external fuel bound (default `FuelErase.depthRowBound = 2^39`). |
| `--no-dead-field-erase` | Disables certified `DeadFieldErase` (enabled by default). |
| `--no-embedded-meta` | Ignores embedded Ixon §7 binary `CircuitMeta` in `CLOSURE.ixe`. |
| `--entry-name NAME` | Exports a custom qualified ABI alias (e.g. `IxVM::verify_claim`, `CompressWrap::verify_root`, `CompressNarrowFixed::step_v1`) wrapping `Prog::main0`. |
| `--assert-ok` | Used with `--entry-name`: asserts `Prog::main0(...) == 1` and returns unit `()`. |
| `--emulate-goldilocks` | Links `Aiur.Library.Field.Goldilocks.Emulated` for `goldilocks.*` intrinsics over BN254 or BLS12-381. |
| `--link-blake3` | Explicitly links `Aiur.Library.Blake3` (`Blake3Spec` / `Blake3KeyedSpec`) and enables `blake3.{compress_init,hash,hash_words,pack_digest}` intrinsic lowering. |
| `--witness-io` | Explicitly links `WitnessIO` (`StarkIO` / `KzgIO` / `IxVMIO`) and enables `stark.io.*`, `kzg.io.*`, and `ixvm.io.*` intrinsic lowering. |
| `--max-ixe-bytes N` | Overrides the `.ixe` anonymous-closure decode byte cap (default `134,217,728` = `128 MiB`). |
| `--max-back-work N` | Overrides the certified `IxCC` ANF defunctionalization / back-end work budget (default `2^36`). |
| `--anf-inline-size N`, `--anf-inline-rounds N`, `--anf-max-specs N` | Overrides certified `IxCC` ANF inlining node threshold, inline round cap, and specialization cap. |
| `--skip-aiur-eval`, `--skip-shape-check` | Skips Lean-side Aiur fuelled evaluation or source-shape checking for large circuits where execution is delegated directly to the Rust prover. |
| `--no-inline`, `--pair-table`, `--stats` | Disables auto-inlining, forces the 65,536-row byte-pair table, and prints per-chip `(columns, calls, memory)` statistics. |

## Build, audit, and example commands

Build the library, `IxCCAiur.IxVM.Fixtures` `#guard` suite, and CLI, and replay
every certified proof root via `leanchecker` (after the root workspace
dependencies are present):

```sh
lake -d IxCCAiur build IxCCAiur IxCCAiur.IxVM.Fixtures ixcc-aiur
lake -d IxCCAiur env leanchecker \
  IxCCAiur.Audit IxCCAiur.IxVM.Soundness \
  IxCCAiur.FuelErase IxCCAiur.DeadFieldErase IxCCAiur.SplitFastpath \
  IxCCAiur.PolyFunSpecialize IxCCAiur.PtrEqReflect IxCCAiur.BigNatProof \
  IxCCAiur.KernelPrimSpec IxCCAiur.KernelPrimLink \
  IxCCAiur.BytesPrimSpec IxCCAiur.BytesPrimLink \
  IxCCAiur.CodecPrimSpec IxCCAiur.CodecPrimLink \
  IxCCAiur.ContainerPrimSpec IxCCAiur.ContainerPrimLink \
  IxCCAiur.CompressionIntrinsicsProof IxCCAiur.Blake3KeyedSpec
```

Compile and prove a single-source `IxVM::verify_claim` circuit (zero Ixon
address mutation; schedules embedded automatically in Ixon §7 binary metadata),
audit Protocol `v6` VK wire limits, run `--pin` + `--controls`, verify
`CompressWrap` compatibility, and compare exact MultiSTARK v6 FFT/LDE cost:

```sh
# 1. Compile out-of-band schedule + pure IxVM entry to .ixe (embeds §7 CircuitMeta)
LEAN_PATH=IxCCAiur/.lake/build/lib/lean:$LEAN_PATH \
  lake exe ix compile --no-build IxCCAiur/IxCCAiur/IxVM/Schedule.lean \
  --consts IxCCAiur.IxVM.Entry.verifyReveal \
  --out /tmp/verifyReveal.ixe

# 2. Lower & link IxVMIO + Blake3 + KernelPrim to Formal Aiur (.ixa + .ixa.pin.json)
lake -d IxCCAiur exe ixcc-aiur /tmp/verifyReveal.ixe \
  --root IxCCAiur.IxVM.Entry.verifyReveal \
  --typed --inline-fuse --link-blake3 --witness-io \
  --entry-name IxVM::verify_claim --assert-ok \
  -o /tmp/verifyReveal.ixa --stats

# 3. Audit VK wire limits, prove with fail-closed pin + controls, check CompressWrap,
#    and compare exact MultiSTARK v6 FFT/LDE cost against hand-written IxVM
cargo run --release -p ixvm --features parallel --bin ixvm-proof -- \
  vk-audit /tmp/verifyReveal.ixa
cargo run --release -p ixvm --features parallel --bin ixvm-proof -- \
  prove /tmp/verifyReveal.ixa /tmp/case.ixi /tmp/case.proof \
  --pin /tmp/verifyReveal.ixa.pin.json --controls
cargo run --release -p ix-prover --features parallel --bin ix-prover -- \
  wrap-check /tmp/case.proof.vk /tmp/case.proof.claims /tmp/case.proof
cargo run --release -p ix-prover --features parallel --bin ix-prover -- \
  fft-compare /tmp/verifyClaim.ixa /path/to/ixvm.ixa --ixe InitStd.ixe --manifest InitStd.ixes
```

Compile and prove a standalone compression verifier example end-to-end:

```sh
# 1. Compile pure Lean to Ixon closure + sidecar schedule
lake exe ix compile --no-build IxCCAiur/Examples/MultiStarkV6Pure.lean \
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
> `IxCCAiur/.lake/build/lib/lean/IxCCAiur/Compression/` (`lake env lean -o ...`)
> and prepend `IxCCAiur/.lake/build/lib/lean` to `LEAN_PATH`.
