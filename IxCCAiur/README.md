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
| `IxVM/Entry.lean` | 8-word `IxVM::verify_claim` ABI entrypoints (`entryCheckSlice`, `entryCheckCoreSlice`, `verifyContains`, `verifyReveal`, `verifyClaim`) importing zero `Ix.Compile.CircuitContract`, `Aiur`, or `Mathlib`. |
| `IxVM/Schedule.lean` | Out-of-band `open scoped Ix.Circuit` `@[circuit_inline]`, `@[circuit_noinline]`, and `@[circuit_intrinsic]` bindings on `IxCCAiur.IxVM.*` and `Ix.Kernel` (0 Ixon address mutation; omitted from `IxCCAiur`'s default Lake `roots` and built on demand as `IxCCAiur.IxVM.Schedule`). |
| `IxVM/Soundness.lean` | End-to-end soundness theorems composing `CompiledCert.{TypedCert, AliasedTypedCert}` + `aliasEntry_sound_of_check` with `Ix.Kernel.Cached.AcceptsRef.{strongModel, model_values, no_proof_of_False}`, `no_proof_of_Empty_pure`, and `verifyCheckCircuit_selfContained_sound` (`[propext, Classical.choice, Quot.sound]` only; pinned in `IxCCAiur.Audit` and checked by `Scripts/KernelReplay.lean` & `leanchecker IxCCAiur.IxVM.Soundness`). |
| `IxVM/Fixtures.lean` | Real `IxCK.Fixtures.IxonFixtures` + pure-Lean BLAKE3 82-test `#guard` suite across `Check`, `CheckEnv`, `Eval`, `Reveal`, `Contains`, `Binding`, forged `False` rejection, tampered BLAKE3 rejection, and retired variant `9` rejection (built automatically on every `lake -d IxCCAiur build`). |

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
| `Compression/Groth16X86.lean` | Standalone 0-import pure Lean 4 BN254 Groth16 verifier (`9 × 29-bit` `< 2^63` CIOS Montgomery limbs, full optimal Ate pairing + exact final exp; currently `#guard`-tested only, not formally proved) compiled via `IxCC` (`ixcc compile --exe [--machine]`) into a static x86-64 ELF (standalone native binary, zero Rust/C/libc). |

## `ixcc-aiur` CLI reference

```sh
lake -d IxCCAiur exe ixcc-aiur CLOSURE.ixe [EQUATIONS.json | --equations EQUATIONS.json] \
  [--root NAME|ADDR|NAME=ADDR] [--args N,N,...] [-o PACKAGE.ixa] [--advice-out ADVICE.ixa] \
  [--exec] [--typed] [--inline-fuse] [--partial-eval] [--field-lower] \
  [--field goldilocks|bn254|bls12-381] [--degree-budget] [--log-blowup N] \
  [--enable-guesses] [--skip-aiur-eval] [--schedule SCHEDULE.json] \
  [--entry-name NAME] [--assert-ok] [--emulate-goldilocks] [--link-blake3] [--witness-io] \
  [--max-ixe-bytes N] [--max-back-work N] [--anf-inline-size N] \
  [--anf-inline-rounds N] [--anf-max-specs N] [--no-inline] [--pair-table] [--stats]
```

| Flag | Effect |
|---|---|
| `CLOSURE.ixe` | Anonymous Ixon closure emitted by `ix compile`. If `EQUATIONS.json` is omitted, `Driver.frontAuto` auto-discovers equations via `Src.AutoHints`. |
| `--root SPEC` | Selects the root declaration (`NAME`, hex `ADDR`, or `NAME=ADDR`). Export `0` of the selected root becomes the circuit entry. |
| `--args N,N,...` | Concrete `Nat` arguments used for FIR vs. Aiur cross-evaluation agreement and (with `--exec`) baked into the execution package. |
| `-o PACKAGE.ixa` | Writes a v3 `.ixa` package (`IXAIURP\0` program package by default, or `IXAIURX\0` with `--exec`) plus `PACKAGE.ixa.pin.json` (`"ixcc-aiur-pin/1"`). |
| `--advice-out ADVICE.ixa` | Emits the unmodified pre-guess bytecode package so `ixvm-proof --advice`, `ixcc_prove --advice`, and `single_circuit_prove --advice` can answer all `"ixcc.guess.<fn>"` channels generically. |
| `--typed` | Enables shape-directed unboxed lowering (`TypedLower` + `Peephole`). |
| `--inline-fuse` | Enables certified `InlineFuse` (sharing-aware inlining, let-flattening, peephole, dead-function pruning). |
| `--partial-eval` | Enables certified `PartialEval` (compile-time specialization of static heap/VK inputs). |
| `--field-lower` | Enables certified `FieldLower` (`@[circuit_intrinsic "field.*"]` → native ambient `Field` ops, downgrading pure-field circuits to `TableTier.none`). |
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
  --consts IxCCAiur.IxVM.Entry.verifyReveal \
  --out /tmp/verifyReveal.ixe \
  --circuit-schedule-out /tmp/verifyReveal.schedule.json

# 2. Lower & link IxVMIO + Blake3 to Formal Aiur (.ixa + .ixa.pin.json)
lake -d IxCCAiur exe ixcc-aiur /tmp/verifyReveal.ixe \
  --root IxCCAiur.IxVM.Entry.verifyReveal \
  --typed --inline-fuse --link-blake3 --witness-io \
  --entry-name IxVM::verify_claim --assert-ok \
  --schedule /tmp/verifyReveal.schedule.json \
  -o /tmp/verifyReveal.ixa --stats

# 3. Prove, verify with artifact pin + negative controls, and check CompressWrap
cargo run --release -p ixvm --features parallel --bin ixvm-proof -- \
  prove /tmp/verifyReveal.ixa /tmp/case.ixi /tmp/case.proof \
  --pin /tmp/verifyReveal.ixa.pin.json --controls
cargo run --release -p ix-prover --features parallel --bin ix-prover -- \
  wrap-check /tmp/case.proof.vk /tmp/case.proof.claims /tmp/case.proof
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
