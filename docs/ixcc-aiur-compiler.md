# Certified Lean-to-Formal-Aiur Compiler (`IxCCAiur`), Single-Source `IxVM` & Multi-Endpoint Compression

Status: current, 2026-12-02 (compiled `IxVM` is shipped as an experimental,
non-default target; hand-written `IxVM` remains the default certified verifier —
see §6 *Current Verification Status & Known Gaps*).

This document describes the architecture, soundness chain, frontend contract,
certified optimization passes, single-source `IxCK` → `IxVM::verify_claim`
compilation, multi-endpoint compression pipeline, and measured CPU performance
of `IxCCAiur` and its certified `SingleCircuit` (Endpoint 1) and `BLS12-381`
(Endpoint 2) extensions.

Package-level CLI and module reference: [IxCCAiur/README.md](../IxCCAiur/README.md).
Existing L3 BN254 pipeline architecture: [aiur-compression-architecture.md](aiur-compression-architecture.md).

---

## 1. Architecture overview

Hand-writing zk circuits in a separate DSL (`Aiur`) and maintaining external
refinement proofs back to a Lean specification scales poorly as verifier and
VM circuits grow. `IxCCAiur` eliminates per-circuit refinement proofs by
certifying the compiler pipeline itself:

1. **Ordinary Lean 4 source** (annotated via `open scoped Ix.Circuit`) is
   compiled by `ix compile` into an anonymous Ixon v3 closure (`.ixe`) plus
   deterministic sidecar JSON files (`--circuit-schedule-out`,
   `--circuit-guesses-out`). Because all `Ix.Circuit` attributes live in a
   persistent sidecar environment extension, **Ixon content addresses are
   strictly invariant** under circuit annotations.
2. **IxCC front-half recheck** (`IxCC.Recheck.ingress` / `frontAuto`,
   `produceFir`, canonical relevance check with `classifyDomain` depth `64`,
   certified `Anf.Specialize.Def.pap` partial-application tracking, configurable
   `Recheck.Config.maxBackWork`, and `Recheck.runFir`) compiles the closure to
   `IxCC.Fir.Program` and checks its front-half certificate.
3. **IxCCAiur certified lowering & optimization** lowers `IxCC.Fir.Program` to
   `Aiur.Modules.Program` over Goldilocks, BN254 `Fr`, or BLS12-381 `Fr` via a
   chain of proved passes (`GuessLower`, `TypedLower` + `Peephole`,
   `InlineFuse`, `PartialEval`, `FieldLower`, `CompressionIntrinsics`,
   `WitnessIO`), verifies the prepared world (`TypedWorld.check`), and compiles
   the circuits with `Aiur.Optimized` (+ optional `DegreeBudget`).
4. **Formal Aiur certified backends (100% Pure Ix: Lean + Rust + Ix-CUDA)** lower the exported `.ixa` program to:
   - **Single-source `IxVM::verify_claim` STARK** (`ixvm-proof --pin --advice --controls`,
     `ix-prover wrap-check` for `CompressWrap`, and Endpoint 1 `single_circuit_prove --ixvm-io`),
   - **Multi-chip Goldilocks STARK** (`ixcc_prove`),
   - **Endpoint 1: Single-circuit (`num_circuits == 1`) Goldilocks STARK**
     (`Aiur.Tiling.SingleCircuit`, optional `Aiur.Tiling.VectorRom`,
     `single_circuit_prove`),
   - **Endpoint 2: BLS12-381 KZG / PLONK / SCS** (`Aiur.Plonk.BLS12381`,
     `Aiur.Tiling.BLS12381`, `plonk_export --bls12-381`, pure-Rust + Ix-CUDA
     `plonk::native` + Prague EIP-2537 `Bls12381PlonkVerifier.sol`),
   - **Endpoint 3: BN254 L3 compression stages** (`ix-aiur-stages-v1` with
     `plonk::native` + EIP-196/197 `PlonkVerifier.sol`, plus optional `"entry"`,
     `"advice"`, and `"field"` manifest overrides),
   - **256-Byte Groth16 Fermat Demo** (`aiur_backend::groth16` Rust/CUDA/Solidity
     + `IxCCAiur/Compression/Groth16X86.lean` compiled via certified `IxCC` to a
     ~215 KiB standalone static Linux x86-64 ELF).

`IxCC` and `IxCK` remain 100% Mathlib-free; `IxCCAiur` sits in its own package
importing both `IxCC` and `Aiur`.

---

## 2. End-to-end soundness chain and trust surface

Core lowering, optimizer, `WitnessIO`, `CompiledCert`, and `IxCCAiur.IxVM.Soundness`
headline theorems are pinned in `IxCCAiur/IxCCAiur/Audit.lean` via `#guard_msgs`
signature checks and `#print axioms` checks, while the compiled-`IxVM` end-to-end
chain and bridge modules (`IxVMCertChain`, `BigNatWholeProof`, `BigNatChainBridge`,
`BoundSound`, `CodecBytesBoundSound`, `ParamsEntrySound`, `InlineFuseDriverBridge`,
`IxVM.EvalSound`, `IxVM.PrimEqnsBridge`, `IxVM.WireLift`, `IxVM.RuntimeAudit`, and
`Translate.PureVerifyBridge`) pin their own headline theorems via `#guard_msgs`
`#print axioms` fences in-file. Every such module is built as a root in
`IxCCAiur/lakefile.toml`, and the `ixcc-aiur` CI job (`.github/workflows/ci.yml`)
is configured to replay the full transitive project import closure of `IxCCAiur`,
`IxCCAiur.Compression`, and `IxCCAiur.Examples` through Lean's kernel via:

```sh
lake -d IxCCAiur env lean --run Scripts/KernelReplay.lean --jobs 8 \
  --tree IxCCAiur/IxCCAiur:IxCCAiur \
  --tree IxCCAiur/Compression:IxCCAiur.Compression \
  --tree IxCCAiur/Examples:IxCCAiur.Examples
```

The additive certified `IxCK` fast-checker, binding, UTF-8, and partition audits
(all 11 `IxCK` audit roots listed in `.github/workflows/ci.yml`, including
`RebaseAudit`, `SilentAudit`, `IndexedAudit`, `TrieAudit`, `FinalAudit`,
`DeclWeakenAudit`, `PartitionAudit`, `Utf8NatAudit`, and `Binding.Audit`) are
independently replayed and checked with `leanchecker` in the `certified-kernel`
CI job.

| Layer | Proved theorems (Lean 4 standard axioms only) |
|---|---|
| Front-half compilation & checked-table discharge | `IxCC.Recheck.runFir` (`IxCC.Recheck.sound`, `IxCC.Fir.Proof.*`, `IxCC.Anf.Proof.Spec.*` with `Def.pap`, `IxCC.Src.Relevance.Proof.ModeEq`, `IxCC.Recheck.{ofCert_withTable,frontTableRefines_of_ofCert,runFir_checkedTable,runFir_backward_to_checked_table,allRelTerms_of_check}`, `Compose.{frontTableRefines_of_empty_resolve,frontTableRefines_of_validated_tableCert,typed_circuit_input_structured_sound_firChain_validatedTable_goldilocks,typed_circuit_checked_table_structured_sound_firChain_goldilocks}`) |
| General certified driver & grounded `ixcc-aiur` | `CertifiedBuild.{generalCertifiedChecks_implies_hyps,groundCheckFront,groundCheckFront_spec}`, `GroundCompose.grounded_driver_frontGrounded_nat_VSet`, `GeneralDriverSound.{generalCertified_big_accepted_nat,generalCertified_big_accepted_nat_firChain,generalCertified_fieldNat_accepted_firChain,generalCertified_big_accepted_grounded_nat_VSet,generalCertified_big_accepted_grounded_nat_firChain_VSet,generalCertified_frontGrounded_big_accepted_nat_firChain_VSet,generalCertified_forward_sq1_to_sq5_VSet,generalCertified_forward_sq1_to_sq5_checkRunSub}` (connecting default fail-closed `ixcc-aiur` certified mode, `Driver.frontGrounded` / `Driver.frontAutoGrounded` with `IxCC.Correct.groundCheck`, `GeneralCertifiedReport`, `Aiur.Optimized.ModulesArtifact`, and `checkStaticHfuel55` into `BigNatClaim`, `GroundCompose`, and `Sq5Forward`) |
| Base lowering & gadgets | `Backward.eval_code_sound`, `Gadgets.{pAdd,pSub,pMul,divmod,pDiv,pMod,pPred,pLand,pLor,pXor,pBeq,wDivmod}_sound`, `Compose.accepted_nat_backward`, `Progress.accepted_nat`, `Instance.accepted_nat` |
| Typed unboxed lowering & peephole | `TypedWorld.{u8ByteSpec_of_check,u32Contracts_of_check}`, `TypedGadgets.U32Contracts.ofCheck`, `Peephole.evalExpr_*_sound`, `TypedBackward.{typedLoweredWorld_of_check_all,typed_backward_sound,typed_circuit_sound,typed_circuit_sound_goldilocks}`, `TypedClaim.{typed_accepted_nat,typed_accepted_enum}` |
| Certified optimizers | `InlineFuseProof` (sharing-aware inlining, let-flattening, peephole, dead-fn pruning), `PartialEvalProof` (heap-dereferencing partial evaluation), `FieldLowerProof` (native `Field` intrinsic lowering across Goldilocks / BN254 / BLS12-381), `GuessLowerProof` (Tier-2 non-deterministic witnesses) |
| Compression & IxVM I/O / ABI | `Blake3Spec` (24 standalone `EvalFn` contracts), `WitnessIO.{starkIo_read_channel_sound,kzgIo_read_stream_sound,ixvmIOWorld_of_check,ixvmIOWorld_of_blake3,ixvmIo_read_claim_sound,ixvmIo_read_info_sound,ixvmIo_read_tag_sound,ixvmIo_read_stream_sound,streamToDataByteList_sound,dataByteListToStream_sound,witness_stream_exists,witness_wrapper_sound,witness_wrapper_assertOk_sound}`, `CompressionIntrinsics.{bls12381_emulated_product_bound,bls12381_emulated_reduction_bound,lowerCompressionOps_plain,aliasEntry_sound,aliasEntry_sound_of_check}` |
| Artifact certificates | `CompiledCert.{Cert,TypedCert,AliasedTypedCert}` (`AliasedTypedCert.{evalFn_alias_of_checkMemo,accepted_assertOk_nat}`) composing `IxCCAiur` with `Aiur.Audit` |
| Single-source `IxCK` → `IxVM` bridge (experimental) | `IxCCAiur.IxVM.Soundness.{entryCheckSlice_acceptsRef,entryCheckSlice_strongModel,entryCheckSlice_no_proof_of_False,entryCheckSlice_no_proof_of_Empty,typedCert_ixvm_slice_sound,aliasedTypedCert_ixvm_slice_sound}` (diagnostic-slice bridges over `CompiledCert` + `IxCK`; provisional full `verifyClaim` scaffolds do not yet bind `env` to the public claim digest `d` and are tracked in §6 *Current Verification Status & Known Gaps*) |
| Circuit-level passes | `Aiur.Optimized.{DegreeBudget,Split,Vectorize}`, `Aiur.Tiling.{SingleCircuit,VectorRom,BLS12381}`, `Aiur.Plonk.BLS12381` |

### Certified-by-default `ixcc-aiur` CLI (`B-3`, `B-5`)

`ixcc-aiur` runs in **fail-closed certified mode by default** (`certifiedBuild = true`):
- General (non-`--params-entry`) builds evaluate `CertifiedBuild.groundCheckFront`
  (`IxCC.Correct.groundCheck`, enforced fail-closed under `--grounded-front` /
  `Driver.frontGrounded` / `Driver.frontAutoGrounded`), forbid `opaqueByValue`/`.csimp`/`.guess`/
  `.array`/`.limb`/uncertified `.word` entries, evaluate `CertifiedBuild.evaluateGeneralCertifiedChecks`,
  and compile with `Aiur.Trace.compileAndReplayParCertified` (`ArtifactValid`) + `checkStaticHfuel55`.
- `--preset ixvm` also runs certified by default (`--params-entry`, `--fuel-erase-min >= 2^55`,
  unfused, `constFold=false`, `certifiedWordPrimsOnly=true`, passthrough `IxVM::verify_claim` alias).
- Every pin JSON (`PACKAGE.ixa.pin.json`, format `"ixcc-aiur-pin/1"`) records `certified_build`,
  `certified_artifact`, `ground_check_ok`, `shape_ok`, `shape_canon_ok`, `package_blake3`, and
  `program_blake3`.
- Benchmarks, wide fields (`--field bn254|bls12-381`), `--inline-fuse`, `--const-fold`,
  `--enable-guesses`, `--partial-eval`, `--field-lower`, `--auto-vectorize`, and experimental
  structured stream entries require passing **`--uncertified`** explicitly (stamping
  `"certified_build": false` on the pin JSON).

### What stays outside the Lean proof boundary

- **Rust `.ixa` → multi-stark circuit & verifying-key lowering (DECLARED TRUSTED for general
  `ixcc-aiur` packages, `B-9`):** For general `ixcc-aiur` outputs, the Rust artifact loader and
  verifying-key derivation (`crates/aiur/src/artifact.rs`, `crates/aiur/src/trace/stark.rs`,
  `crates/ixvm/src/lib.rs`, `crates/ix-prover/src/system.rs`) are **declared trusted** outside
  the Lean proof boundary. `PACKAGE.ixa.pin.json` binds `package_blake3`, `program_blake3`,
  `certified_build`, `certified_artifact`, and `ground_check_ok`, and host `--dynamic-vk` checks
  key invariants via `stark_key::from_bytes`, but does **not** formally prove equivalence between
  Lean's serialized `.ixa` AST and the Rust-derived verifying key. By contrast, fixed release keys
  in `tools/formal-aiur.keys` (hand-written `IxVM`, recursive `verifier`, `aggregation`,
  `shrinker`) **are** cross-checked against Lean's `programKeyCheckCore` via `lake exe key-parity`.

- **Cryptographic proof systems & setups (0% Go):** `multi-stark`
  STARK/FRI/LogUp/PCS, packed SHPLONK, pure-Rust (+ Ix-CUDA `sppark`)
  `plonk::native` (`BN254` and `BLS12-381`) and `groth16` (BN254 dev setup),
  Solidity verifiers, and trusted SRS ceremonies (Ignition for BN254;
  Filecoin/Powers-of-Tau for BLS12-381).
- **Prover-only components (not soundness-relevant):** host hint / advice
  computation (`ixcc.divmod64`, `"ixcc.guess.<fn>"`, `StarkIO`/`KzgIO` streams),
  two-phase parallel SCS witness solving (`plonk/native/solver.rs`), GPU
  kernels, and caching. Any wrong hint or witness fails circuit constraints or
  proof verification.
- **Native driver evaluation of certified-build checks:** `ixcc-aiur` executes
  `CertifiedBuild.groundCheckFront` (`IxCC.Correct.groundCheck`), `TypedWorld.checkTypedWorld`,
  `CertifiedBuild.evaluateGeneralCertifiedChecks`, and `checkStaticHfuel55` natively before
  writing `.ixa` and `PACKAGE.ixa.pin.json` (the same decidable checks can be discharged inside
  the Lean kernel for concrete pinned instances as in `Fib.lean`, `Gcd.lean`, and `Roots.lean`).

---

## 3. Zero-TCB `Ix.Circuit` frontend contract

Defined in `Ix/Compile/CircuitContract/{Basic,Attr,Emit}.lean` and activated
strictly inside `open scoped Ix.Circuit`:

- **Zero `TokenTable` pollution:** Every attribute name, representation tag,
  and `checked def` keyword uses `nonReservedSymbol`, adding zero global parser
  tokens.
- **Zero Ixon address mutation & out-of-band schedules:** Attributes write only
  to `Ix.Compile.CircuitContract.circuitAttrExtension`
  (`SimplePersistentEnvExtension`) without modifying any `Lean.ConstantInfo`.
  Removing `open scoped Ix.Circuit` and all `@[circuit_*]` attributes produces
  bit-for-bit identical Ixon addresses (verified on `MultiStarkV6Pure`:
  5,409/5,409; `CompressWrapPure`: 380/380; `KzgPackedPure`: 270/270). Post-hoc
  `attribute [circuit_*]` directives can also be placed in a separate sidecar
  module (such as `IxCCAiur/IxCCAiur/IxVM/Schedule.lean`) to schedule
  unmodified libraries (`IxCK/**`) with zero source edits and zero Ixon
  address mutation.
- **Deterministic sidecars:** `ix compile --circuit-schedule-out SCHEDULE.json`
  emits `"ixcc/circuit-schedule/1"` keyed by Ixon content address, and
  `--circuit-guesses-out GUESSES.json` emits Tier-2 guess metadata.

### Attribute & declaration surface

| Construct | Meaning |
|---|---|
| `@[circuit_inline]` / `@[circuit_noinline]` | Controls inlining in `InlineFuse` (and preserves boundaries across ANF inlining). |
| `@[circuit_group "name"]` | Assigns chip grouping hint. |
| `@[circuit_unroll N]` | Bounded loop/recursion unroll hint. |
| `@[circuit_lanes K]` | Requests `K`-lane horizontal chip vectorization (`Aiur.Optimized.Vectorize`). |
| `@[circuit_budget maxChips maxCols maxCalls maxMem [maxTotalCols]]` | Optional compile-time chip/column budget ceilings (`_` leaves a ceiling unchecked). |
| `@[circuit_range_table small\|pair\|auto]` | Selects 256-row `U8Byte` table, 65,536-row `UInt8` pair table, or automatic selection. |
| `@[circuit_static]` | Explicitly forces compile-time partial evaluation of a function (see §5 ergonomics note). |
| `@[circuit_repr(field\|u32\|u64\|limbs k b\|flat_array n\|word_stream)]` | Advisory data-representation directive. |
| `@[circuit_intrinsic "name"]` | Binds a pure Lean reference function to a certified backend intrinsic (`field.*`, `goldilocks.*`, `blake3.*`, `stark.io.*`, `kzg.io.*`, `ixvm.io.*`). `Driver.intrinsicAddresses` automatically shields intrinsic definitions from ANF inlining so `FieldLower` / `CompressionIntrinsics` match them cleanly. |
| `@[circuit_split_fastpath]` | Marks a function for `C3` fast-path / cold-path chip splitting (`Aiur.Optimized.Split`). |
| `@[circuit_guess checker soundThm [completeThm]]` | Post-hoc Tier-2 non-deterministic witness linkage matching `IxCC.Src.Table.Guess.checkGuess`. |
| `checked def f (x : T) : R := hint body where check pred by <soundness> [complete by <completeness>]` | Desugars to ordinary `def f`, `def f.check`, `theorem f.check_unique`, optional `theorem f.check_complete`, and registers a `CircuitGuessSpec` sidecar. |

---

## 4. Tier-2 guesses, universal host advice, and existential NP `WitnessIO`

### Tier-2 non-deterministic `guess` witnesses

Expensive inverse/division/modular-reduction computations (e.g., $\mathbb{F}_{p^3}$
inversion, multi-limb `Fq` reduction/inverse, scalar division) can be specified
as total Lean functions with a `checked def` verification predicate. Under
`ixcc-aiur --enable-guesses --advice-out ADVICE.ixa`:

1. `GuessLower` replaces calls to the hinted function `f` with a non-deterministic
   hint read on channel `"ixcc.guess.<fn>"` followed by the compiled checker
   `f.check` and `assert_eq!(ok, 1)`.
2. `GuessLowerProof` proves that any accepted Aiur derivation satisfying the
   checker produces the exact unique value of `f` (using `f.check_unique`).
3. `ADVICE.ixa` captures the unmodified pre-guess bytecode. Both `ixcc_prove`
   and `single_circuit_prove` accept `--advice ADVICE.ixa` and execute the
   original function in the Aiur interpreter to answer **every**
   `"ixcc.guess.<fn>"` channel automatically — **zero per-function Rust
   hardcoding**.
4. Passing `--tamper-hint CHANNEL` intentionally corrupts advice on that
   channel to verify constraint rejection end-to-end.

### Existential NP `WitnessIO` (`IxCCAiur.WitnessIO`)

Production compression verifiers receive proof, key, and claims bytes as
prover-supplied witness streams rather than public inputs. `WitnessIO` adds:

- Plain Formal Aiur ingress modules `StarkIO` (`stark.io.info`, `stark.io.read1`,
  `stark.io.read8`), `KzgIO` (`kzg.io.length`, `kzg.io.read4`,
  `kzg.io.read1`, `kzg.io.div`), and `IxVMIO` (`IxVMIO::{read_byte_stream,
  read_stream, read_claim, read_info, read_tag, stream_nil, stream_cons,
  stream_step}` over the production IxVM channels `ixvm.io.{claim, info, read,
  tag}`), validating every byte/word through `UInt8::from_field` /
  `UInt8::from_fields` / `UInt32::from_fields` and 56-bit `bytes_le` checks.
- Certified `Prog::D<id>` (`ByteList`) ↔ `Bytes::Stream` conversion adapters
  (`streamToDataByteList_sound`, `dataByteListToStream_sound`,
  `ixvmIOWorld_of_check`, `ixvmIOWorld_of_blake3`) bridging pure Lean byte
  lists cleanly to `IxVMIO` and `Aiur.Library.Blake3`.
- **Existential NP soundness** (`witness_stream_exists`, `witness_wrapper_sound`,
  `witness_wrapper_assertOk_sound`, `ixvmIo_read_{claim,info,tag,stream}_sound`):
  independent of the untrusted host oracle, any finite `EvalFn` derivation of a
  wrapper entry accepting public input `pub` implies the existence of finite,
  valid byte streams `ws : List (List UInt8)` satisfying the inner
  backward-sound verifier predicate.

### Compression & IxVM intrinsics and `--entry-name` / `--assert-ok` ABI (`IxCCAiur.CompressionIntrinsics`)

To avoid unintended intrinsic rewriting on ordinary programs, non-field
intrinsics in `Driver.lean` are strictly opt-in via explicit CLI flags:

- `--field-lower`: lowers `@[circuit_intrinsic "field.*"]`
  (`add`, `sub`, `mul`, `neg`, `inv`, `div`, `is_zero`, `eq`) to native ambient
  `Field` operations over Goldilocks, BN254 `Fr`, or BLS12-381 `Fr`.
- `--emulate-goldilocks`: links `Aiur.Library.Field.Goldilocks.Emulated` and
  enables `goldilocks.{add,sub,mul,neg,inv,is_zero,eq,ext_add,ext_sub,ext_mul,ext_inv}`
  over BN254 or BLS12-381 (backed by `bls12381_emulated_product_bound` and
  `bls12381_emulated_reduction_bound` proving zero ambient wrap-around).
- `--link-blake3`: links `Aiur.Library.Blake3` (certified by `Blake3Spec`) and
  enables `blake3.{compress_init,hash,hash_words,pack_digest}`.
- `--witness-io`: links `WitnessIO` (`StarkIO`, `KzgIO`, and `IxVMIO`) and
  enables `stark.io.*`, `kzg.io.*`, and `ixvm.io.{read_claim,read_channel,read_tag,read_stream}`.
- `--entry-name NAME [--assert-ok]`: exports `Prog::main0` under an exact
  stage- or IxVM-compatible entry name (e.g., `IxVM::verify_claim`,
  `CompressWrap::verify_root`, `CompressNarrowFixed::step_v1`,
  `CompressFinalNarrow::verify_accumulator_v1`), optionally asserting
  `result == 1` and returning unit `()`, certified by
  `aliasEntry_sound` / `aliasEntry_sound_of_check` and
  `CompiledCert.AliasedTypedCert`.

---

## 5. Certified optimization and backend passes

1. **Shape-directed unboxed lowering (`TypedLower` + `Peephole` + `TypedWorld`):**
   Unboxes `Nat`, `UInt8`, `UInt32`, `UInt64`, flat records, and enumerations;
   replaces tagged `Obj` heap allocations with direct field/tuple/byte-word
   operations; fuses multi-input `UInt32` additions and BLAKE3 rotations
   (`add3`, `rotr8`, `rotr16`, `xor_rotr7`, `xor_rotr12`, byte shifts).
   `TypedWorld.checkU32Functions` checks all 30 `UInt8`/`UInt32` library ASTs
   and feeds `TypedBackward.typedLoweredWorld_of_check_all`.
2. **Inline & fuse (`InlineFuse` + `InlineFuseProof`):**
   Sharing-aware function inlining, let-flattening, peephole simplification,
   and unreachable-function pruning.
3. **Compile-time partial evaluation (`PartialEval` + `PartialEvalProof`):**
   Specializes functions over statically known inputs (including dereferencing
   immutable heap DAGs such as fixed predecessor verification keys), collapsing
   interpreter loops and fixed ROM tables into straight-line field arithmetic.
   > **Compiler ergonomics note (`@[circuit_static]` vs. auto-specialization):**
   > Setting `@[circuit_static]` populates `PartialEval.Config.staticFns`, which
   > bypasses the dynamic-argument guard (`!dynFns.contains nm && svArgs.any SVal.hasStatic`)
   > and can self-unroll recursive DAG evaluators on dynamic inputs. For
   > recursive evaluators such as `evalAt` or `KzgAlgebra` helpers, omit
   > `@[circuit_static]` (use `@[circuit_inline]` / `@[circuit_noinline]`
   > instead) so `PartialEval` auto-specializes strictly when static VK
   > arguments are present.
4. **Native ambient field lowering (`FieldLower` + `FieldLowerProof`):**
   Replaces modular arithmetic reference helpers annotated with
   `@[circuit_intrinsic "field.*"]` with direct ambient `Field` operations
   (Goldilocks, BN254 `Fr`, or BLS12-381 `Fr`). When no byte/word lookups
   remain after partial evaluation and field lowering, the lowered program
   automatically downgrades to `TableTier.none` (0 fixed table rows).
5. **Quotient-aware degree budgeting (`Aiur.Optimized.DegreeBudget`, C7b):**
   Matches `Aiur.MultiStarkSpec.retune`, proving free polynomial constraint
   degree slack whenever LogUp lookup groups already determine quotient degree.
   Exposed via `--degree-budget --log-blowup N`.
6. **Chip splitting (`Aiur.Optimized.Split`, C3) & horizontal vectorization
   (`Aiur.Optimized.Vectorize`):**
   Certified fast-path / cold-path splitting across mutually exclusive boolean
   selectors on a shared LogUp channel, and `K`-lane horizontal chip
   vectorization preserving exact polynomial constraint degree.
7. **Certified vectorized ROM (`Aiur.Tiling.VectorRom`, C6):**
   Packs `K` consecutive ROM entries per physical row in `wide_export --vector-rom K`,
   cutting ROM height and preprocessed address storage by `K×`.

---

## 6. Single-source `IxCK` → `IxVM::verify_claim` circuit

Rather than maintaining a separate hand-written Aiur circuit alongside an
external multi-layer refinement proof, `IxCCAiur` compiles the certified `IxCK`
kernel directly to the exact `IxVM::verify_claim` ABI:

### Out-of-band zero-TCB architecture (`IxCCAiur/IxCCAiur/IxVM/`)

- **Unmodified core admission + additive certified fast-checker (`IxCK/Kernel/`):**
  The host admission pipeline (`Ix.Kernel.Admission.checkBytes`,
  `Ix.Kernel.Cached.checkDecls`, `Ix.Kernel.Audit.Roots`) is untouched; all
  `Std.HashMap`, `USize`, `withPtrEq`, and `Squash.lift` fast-paths remain
  behind `@[csimp]`. Purely additive helper lemmas (`getAppArgsFast`,
  `Key.isTrustCompiler`, `Role.toIdx`) plus additive radix-trie/final-env
  fast-checker, UTF-8 decoding, binding, and partition-coherence modules
  (`IxCK/Kernel/{Env,Checker,Verify,Binding,Model}/`) are proved sound
  back to the reference kernel under `[propext, Classical.choice, Quot.sound]`
  only and verified by `lake run check-kernel --with-model` plus all 11
  `IxCK` `leanchecker` audit roots listed in `.github/workflows/ci.yml`
  (`Roots`, `RebaseAudit`, `SilentAudit`, `IndexedAudit`, `TrieAudit`,
  `FinalAudit`, `DeclWeakenAudit`, `PartitionAudit`, `Utf8NatAudit`,
  `Binding.Audit`, and `Admission.Audit`).
- **Out-of-band `Schedule.lean` (0 Ixon address mutation):**
  `IxCCAiur/IxCCAiur/IxVM/Schedule.lean` applies `open scoped Ix.Circuit`
  post-hoc `attribute [circuit_inline]`, `attribute [circuit_noinline]`, and
  `attribute [circuit_intrinsic "ixvm.io.*" | "blake3.*"]` directives to
  `IxCCAiur.IxVM.*` and `Ix.Kernel`. `Schedule.lean` is omitted from
  `IxCCAiur/lakefile.toml`'s default `roots` (and built explicitly as
  `IxCCAiur.IxVM.Schedule` in CI for full-closure `Scripts/KernelReplay.lean`),
  leaving every Ixon content address bit-for-bit invariant.
- **First-order wire & claim decoder (`Wire.lean`, `IxonWire.lean`, `ClaimVerify.lean`, `Entry.lean`):**
  Pure monomorphic ADTs (`ByteList`, `NatList`, `DigestWords`, `WConstant`,
  `WExpr`, `WUniv`) decode canonical Ixon v5 constants, list-based `RoleTable`s,
  and Merkle `AssumptionTree`s without `EStateM`, `Std.HashMap`, or `USize`.
  `ClaimVerify.lean` implements all 6 valid claim variants (`3 = Eval`,
  `4 = Check`, `5 = CheckEnv`, `6 = Reveal`, `7 = Contains`, `10 = Binding`),
  unconditionally rejects retired variant `9`, and delegates typing/reduction
  directly to certified `Ix.Kernel` fast-checker and reference entrypoints.
  `Fixtures.lean` (built automatically in CI via `IxCCAiur/lakefile.toml`
  `roots`) exercises 82 positive and negative `#guard` tests on real
  `IxCK.Fixtures.IxonFixtures` constants sealed under pure-Lean BLAKE3
  (including forged proofs of `False`, tampered BLAKE3 digests, and retired
  variant `9`).
- **Soundness scaffolds & end-to-end chain modules (`Soundness.lean`, `IxVMCertChain.lean`):**
  `IxCCAiur.IxVM.Soundness` (pinned in `IxCCAiur.Audit`) composes
  `CompiledCert.TypedCert` / `CompiledCert.AliasedTypedCert`
  (`accepted_assertOk_nat`), `CompressionIntrinsics.aliasEntry_sound_of_check`,
  and `TypedClaim.typed_entry_source_sound_checked` with `IxCK` capstones
  (`Ix.Kernel.Cached.AcceptsRef.{strongModel, model_values, no_proof_of_False}`,
  `Ix.Kernel.Model.no_proof_of_Empty_pure`, `AcceptsRefUnder`,
  `runCertifiedKernelTrie_bundle`, `runInterleavedCircuit_bundle`, and
  `verifyCheckCircuit_selfContained_sound`) into `KernelAcceptedBundle` /
  `KernelModelBundle` for diagnostic slices, while `IxCCAiur.IxVMCertChain`
  (pinned in-file via `#guard_msgs #print axioms`) connects the pure
  parameter-taking verifier `IxCCAiur.IxVM.verify` (`PureVerify.lean`) through
  `ParamsEntrySound`, `BigNatChainBridge`, `BoundSound`, `CodecBytesBoundSound`,
  `InlineFuseDriverBridge`, and `Ix.Cert.Aggr.CompiledLeaf`. Every theorem
  depends strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorry`)
  and is configured for full-closure Lean kernel replay in CI via
  `Scripts/KernelReplay.lean` (CI runs `Scripts/KernelReplay.lean` rather than
  `leanchecker` on `IxCCAiur`; `lake -d IxCCAiur env leanchecker` can also be
  run manually). Remaining soundness-chain and driver-alignment gaps are tracked
  in §6 *Current Verification Status & Known Gaps*.

### Certified `IxCC` middle-end extensions

Compiling the real certified kernel required three small, fully proved
extensions in `IxCC/` (verified under `IxCCCorrect`, `IxCCTests.Proofs`,
`IxCCTests.Recheck.Hostile`, and `check-build-graph` with 7,934 exact axiom
assertions across 1,199 production modules):

- **`IxCC.Anf.Specialize.Def.pap`:** tracks under-saturated partial applications
  during certified specialization (`P4`) with full simulation proofs in
  `IxCC/IxCC/Anf/Proof/Spec/*`, allowing higher-order combinators (`List.foldlM`)
  and monad dictionaries to specialize without defunctionalization blowup.
- **`IxCC.Src.Relevance.Check.classifyDomain`:** raised domain sort/type-former
  inference depth from `16` to `64` (matching `Src/Relevance/Proof/ModeEq.lean`)
  for deeply nested kernel inductive signatures.
- **Configurable `Recheck.Config.maxBackWork` & safe `Init` pins:** threads a
  configurable ANF defunctionalization/back-end work cap (`--max-back-work`,
  default `2^36` in `ixcc-aiur`) through `Anf.Pipeline`/`Anf.Defun`/`Recheck.RunFir`
  alongside safe `Init` opaque-by-value pins in `IxCC/IxCC/Src/Pinned.lean`.

### Drop-in Rust ABI, pin checking, controls & `CompressWrap`

- **Exact wire-for-wire ABI:** Export `IxVM::verify_claim` takes 8 flat
  Goldilocks `Field` inputs (`d0..d7` = LE `u32` words of `BLAKE3(claim_bytes)`),
  returns unit `()` (`--entry-name IxVM::verify_claim --assert-ok`), and emits
  claim row `[1, fn_idx, d0..d7]`.
- **`crates/ixvm` & `crates/ix-prover` integration:** `crates/ixvm/src/{lib,pin,proof}.rs`
  and `crates/ix-prover/src/system.rs` register `ixcc.divmod`, `ixcc.divmod64`,
  and Tier-2 `"ixcc.guess.*"` advice channels alongside `ixvm.io.{claim,info,read,tag}`
  (exercised in `crates/ixvm/tests/compiled_abi.rs`). `ixvm-proof` adds:
  - `--pin PACKAGE.ixa.pin.json` (`"ixcc-aiur-pin/1"` integrity check of
    `package_blake3`, `program_blake3`, byte lengths, embedding, and entry for
    local artifact testing; production `ix verify` and aggregation release keys
    remain pinned to the hand-written `IxVM` in `tools/formal-aiur.keys` and
    `verifying_keys.rs`),
  - `--advice ADVICE.ixa` (`--tamper-hint CHANNEL`) and `--args w0,...,w7`,
  - `--controls` (perturbs all 8 public digest words, tampers exact queried
    witness-stream offsets recorded by `ReadChannelObserver` across multi-entry
    channels while marking unqueried channels `skipped_unqueried`, tampers guess
    advice, and injects `divmod64` lies).
- **`CompressWrap` & Endpoint 1 compatibility:** `ix-prover wrap-check KEY.bin
  CLAIMS.bin PROOF.bin` validates compiled `IxVM` proofs and `.vk`/`.claims`
  sidecars directly through `stark_verifier::compress_wrap::Input::from_bytes`
  (plus tampered-claim, wrong-key-pin, and tampered-proof negative controls).
  `single_circuit_prove --ixvm-io INPUT.ixi --pin --controls` proves and
  verifies compiled `IxVM` artifacts exported via `wide_export --goldilocks
  --single-circuit --pow2-rows`.

### Current Verification Status & Known Gaps (Compiled `IxVM`)

Hand-written `IxVM` (`IxVM/` + `IxVMRefinement.Endpoint.ComposedResidual.circuitComposed`)
remains the **default certified verifier** (`tools/formal-aiur.keys`,
`verifying_keys.rs`). Single-source compiled `IxVM` (`IxCCAiur/IxCCAiur/IxVM/`)
is shipped **opt-in / non-default** while the following verified soundness,
behaviour-parity, and performance gaps are closed:

- **What is proved and hardened today:**
  - The additive `IxCK` fast-checker, binding witness, pure-Nat UTF-8 decoder,
    and partition-coherence theory (`IxCK/Kernel/{Env,Checker,Verify,Binding,Model}/`)
    carry top-level soundness theorems under `[propext, Classical.choice, Quot.sound]`
    only — including `checkDeclsTrieFinalWithFinal_envModelT`
    (`IxCK/Kernel/Verify/Cached/FinalRef.lean`), `partition_glued_model_sound`
    (`IxCK/Kernel/Model/PartitionCoherence.lean`), and the synthetic 108-role
    `Binding` witness (`IxCK/Kernel/Binding/Witness.lean`) — guarded by all 11
    `IxCK` `leanchecker` audit roots in the `certified-kernel` CI job
    (`.github/workflows/ci.yml`: `Roots`, `RebaseAudit`, `SilentAudit`,
    `IndexedAudit`, `TrieAudit`, `FinalAudit`, `DeclWeakenAudit`,
    `PartitionAudit`, `Utf8NatAudit`, `Binding.Audit`, `Admission.Audit`).
  - Individual `IxCC` and `IxCCAiur` compiler passes (`BigNatWholeProof`,
    `BigNatChainBridge`, `ParamsEntrySound`, `BoundSound`,
    `CodecBytesBoundSound`, `InlineFuseDriverBridge`, `IxVMCertChain`), `Aiur`
    optimizer rewrites (including `Builtin.ptrEq` soundness and per-chip
    `ArtifactValid` degree budgets), compiled-leaf aggregation theorems
    (`Ix.Cert.Aggr.CompiledLeaf`, `IxVMCertChain.ixvmC_aggregated_root_sharded_model`),
    and precompile chip contracts are proved and fenced with `#guard_msgs`
    `#print axioms`, and configured for full-closure `Scripts/KernelReplay.lean`
    in CI.
  - **Verifier-boundary hardening:**
    - `Scripts/VerifyMultiStark.lean` calls the proved zero-residual entrypoint
      `Ix.Cert.MultiStark.verifyBatchBytesTensorCapped`
      (`Ix/Cert/MultiStark/Verifier.lean:425`, proved at
      `Ix/Cert/MultiStark/VerifierRefinement/Batch.lean:510`) on its default
      CLI path and enforces `shardTensorChallengeCapOk` (`kCol + kOpen ≤ 32`)
      even when explicit test-harness waivers (`--allow-below-floor`,
      `--allow-inactive-prep`) are passed.
    - `IxCCAiur.IxVM.RuntimeAudit` (`IxCCAiur/IxCCAiur/IxVM/RuntimeAudit.lean`,
      built as a library root in `IxCCAiur/lakefile.toml`) enforces compiled-IR
      runtime-closure audits (`partial`/`unsafe`/`@[extern]`/`implemented_by`/
      `@[csimp]`) rooted at `IxCCAiur.IxVM.verify` (`PureVerify.lean`),
      `IxCCAiur.IxVM.Entry.{verifyContains, verifyReveal, verifyClaim}`, and
      `IxCC.AiurBackend.Driver.lowerTyped` (zero project `@[extern]`, zero
      `Blake3.Rust`/`Aiur.Trace.FFI`/`Aiur.Execution.FFI`, zero `assumed`
      substitutions), plus module-level axiom bounds across all five compiled-`IxVM`
      source modules (`Wire`, `IxonWire`, `ClaimVerify`, `PureVerify`, `Entry`).
- **Open verifier soundness & behaviour-parity gaps (in `IxCCAiur/IxCCAiur/IxVM/ClaimVerify.lean` & `PureVerify.lean` vs. hand-written `IxVM`):**
  - *Orphan recursor under assumption trees (D2′ — production soundness gap):*
    `isAssumedOrOrphanRecCircuit` routes an owned standalone, `muts`, or inline
    recursor whose major inductive block lies in `st.assumedSet` through
    `stepAssumedAtCircuit`, installing it from its own stored type and rules
    (`buildAssumedStandaloneRecCisCircuit`) without comparing it against the
    recursor generated by the assumed inductive (unlike hand-written
    `IxVM/IxVM/Source/KernelCheck.lean` `check_recursor_member`). Because an
    orphan recursor is not in `st.assumedSet`, it can even be accepted as the
    claim's own target, breaking the partition theorem until checked against the
    generated recursor or rejected.
  - *Unenforced edges out of checked constants (`V1`–`V4`, D1):* "assumed" is
    decided as outside the owned/advice sets, and assumption-tree membership is
    consulted only on enforced edges. Four edge classes out of checked
    constants currently bypass enforcement — (`V1`) implicit dependencies under
    `CheckEnv`, (`V2`) dependencies of evidence proofs, (`V3`) dependencies of
    the advice-named recursor family record, and (`V4`) dependencies of
    Channel-7 advice records themselves — allowing checked constants (including
    modelled-recursor justifications) to depend on unchecked non-leaf
    constants.
  - *`Binding` role-table completeness & equation bridge (D5):* `ClaimVerify.lean`
    and `PureVerify.lean` now enforce `allRolesBoundB rt` (verifying that all
    108 roles are bound in `rt.bound`), and `IxCK.Kernel.Binding.Witness` proves
    non-vacuity of the 108-role binding fold. Wiring `allRolesBoundB` plus
    `checkRoleEquationsPure` unconditionally to `PrimEqnEnv` / `PrimEnableValid`
    without residual side conditions remains tracked.
  - *`Eval` congruence proof (D6):* `checkEvalEnvPair` now compares types and
    normal forms with strict `exprEqFO` (`IxCK/Kernel/Checker/EqFast.lean`)
    rather than annotation-erasing `exprErasePwEqFO`; the semantic congruence
    proof connecting `evalNfFuel` to kernel `DefEq` remains tracked.
  - *Standalone recursor without assumption tree (D2) and owned projections:*
    an owned standalone recursor emits no declaration at its own position and
    is checked only if picked up by its inductive block, with no post-run check
    that every claim seed was stored in the environment; owned projections of
    assumed blocks similarly emit no check of the projection member itself.
  - *Partition coherence — circuit-to-kernel alignment (`K1`–`K5`) & assumed
    safety:* `IxCK.Kernel.Model.PartitionCoherence` (`partition_glued_model_sound`,
    audited in `IxCK.Kernel.Audit.PartitionAudit`) establishes the kernel-side
    theorem-blind partition coherence and multi-leaf gluing theory, but the
    circuit-side assumed-constant builders in `ClaimVerify.lean` / `PureVerify.lean`
    still need full alignment on five-kind store coherence, assumed safety /
    inert-role checks (`collectAssumedNodeCircuit`), leaf-local modelled-block
    keys, and a theorem gluing circuit leaf acceptance to `PartitionCoherence`.
  - *Validators, native-op equations, and unspecified claim fields:* validators
    3 and 4 are treated alike (native-op `Int`/`BitVec`/`String` equations are
    not yet derived unconditionally from `verifyBindingStore` in the semantic
    bridge), and axioms-tree leaves / `eval_root` (validators 10 and 11) are
    not yet validated or explicitly rejected.
- **Open soundness-chain & compiler-pipeline gaps (relative to hand-written `ComposedResidual`):**
  - *Theorem subject vs. compiled production entry:* `PureVerify.lean` now
    defines the pure parameter-taking verifier `IxCCAiur.IxVM.verify` over
    `VerifyParams` using real `Blake3.Pure`, and `IxVMCertChain` is stated over
    `PureVerify.verify` (with `IxCCAiur.Translate.PureVerifyBridge` providing
    the translator agreement bridge). However, `Wire.lean` still retains the
    placeholder `blake3Hash := id` / one-byte IO stubs for the older streaming
    `Entry.verifyClaim` path, `IxCCAiur.IxVM.Soundness`'s diagnostic-slice
    `verifyClaim` scaffold still does not bind `env` to the public claim digest
    `d`, and the production `--preset ixvm` driver still compiles
    `Entry.verifyClaim` rather than `PureVerify.verify` behind `ParamsEntrySound`.
  - *End-to-end semantic & driver-pass composition:* individual pass theorems
    now exist (`BigNatWholeProof`, `BigNatChainBridge`, `ParamsEntrySound`,
    `BoundSound`, `CodecBytesBoundSound`, `InlineFuseDriverBridge`,
    `IxVMCertChain`), and the direct Lean-to-`IxCC.Src` translator
    (`IxCC/IxCCTranslate/` + `IxCCAiur.Translate.PureVerifyBridge`) closes the
    front-end agreement bridge on `PureVerify.verify`. Remaining integration
    gaps include discharging the semantic step from `PureVerify.verify = 1` to
    claim acceptance (`VerifySemantics`), wiring the production driver's exact
    pass chain (removing uncertified passes or proving them, composing
    `BigNat` + precompile + `InlineFuse` + `compileAndReplayPar` checks into a
    single certified build path with an emitted manifest), and closing the
    remaining `Eval`/`Binding`/`PartitionCoherence` hypotheses.
  - *Completeness, key derivation, and aggregation:* six `Aiur` completeness
    statements remain narrowed to `ptrEqFree` programs. Compiled-leaf
    aggregation theorems now exist in `Ix.Cert.Aggr.CompiledLeaf` and
    `IxVMCertChain.ixvmC_aggregated_root_sharded_model`, while production
    verifying-key pins (`tools/formal-aiur.keys`, `verifying_keys.rs`) and the
    default 128-bit CI fixture remain pinned to hand-written `IxVM`.
- **Open performance & full-corpus measurement gaps:**
  - Single-variant targets (`verifyContains.ixa`, `verifyReveal.ixa`) demonstrate
    ABI, `CompressWrap`, and negative-control wiring, but full-corpus
    `verifyClaim` sweeps are currently slower than hand-written `IxVM`
    (approximately `1.7×` on Init+Std and `2.1–2.2×` on Mathlib in eager mode,
    with `~1.76×` prove time plus execution overhead on initial GPU runs, driven
    by eager loading, higher Mathlib unfolding counts, `Std.Time` `Int`/`Rat`
    cliffs, and `~2.7×` circuit count) and still have remaining Mathlib
    completeness failures (`Muts` recursor synthesis and shard-level edge cases)
    plus `Std.Time` RSS cliffs.
  - Switching compiled `IxVM` to default is gated on closing the soundness
    chain above, restoring full behaviour parity, and passing interleaved
    full-corpus Init+Std (153 shards) and Mathlib (1,024 shards) GPU wall-clock
    and RSS benchmarks with zero compiled-only rejections and single-pass
    production execution.

---

## 7. Multi-endpoint compression architecture

### Endpoint 1: Single-circuit (`num_circuits == 1`) Goldilocks STARK

- **Formal certification:** `Aiur.Tiling.SingleCircuit` (`pack airs rows`)
  merges multiple row-local `WideStage.Air` circuits horizontally into one
  uniform-height circuit (`num_circuits == 1`) with zero row overhead on
  full-height tables (`wide_single_circuit_sound_goldilocks`,
  `wide_vector_rom_single_circuit_sound_goldilocks`,
  `narrow_compact_single_circuit_sound_goldilocks`).
- **Exporters:**
  - `wide_export --goldilocks --single-circuit --pow2-rows [--vector-rom K]`
    (`ix-wide-layout-1`),
  - `tiling_export2 --goldilocks --single-circuit --pow2-rows`
    (`ix-tiling-v2-layout-1`).
- **Live prover:** `crates/aiur/examples/single_circuit_prove.rs` auto-detects
  both layout formats and supports `--advice ADVICE.ixa`, `--tamper-hint CHANNEL`,
  `--pin PIN.json`, `--stark-io KEY CLAIMS PROOF`, `--stark-128`, and
  `--controls`.

### Endpoint 2 & Endpoint 3: Zero-Go Pure-Rust (+ Ix-CUDA) PLONK-SCS & Solidity (`BN254` & `BLS12-381`)

All Go (`tools/gnark/**`), CGo, and `bindgen` build dependencies have been
completely removed (**0 `.go` files** in the repository):

- **Formal certification:**
  - `Aiur.Library.Field.BLS12381.Prime` — pure Lean 4 Lucas primality
    certificates for the BLS12-381 scalar prime `r` (zero primality oracles or
    extra axioms),
  - All 28 modules under `Aiur/Aiur/Plonk/` generalized over arbitrary prime
    `p`, instantiated in `Aiur.Plonk.BLS12381`,
  - End-to-end tiling and single-circuit corollaries in `Aiur.Tiling.BLS12381`.
- **Exporters:** `tiling_export2`, `wide_export`, and `plonk_export` (with
  `O(n)` linear-time hint generation — 685–784× faster on ~1M-gate circuits)
  support both BN254 and `--bls12-381`, including self-contained `outputs = 0`
  circuits (when `PairingPure.lean` verifies the pairing in-circuit).
- **Zero-Go Native Rust + Ix-CUDA PLONK-SCS (`crates/proof-compression/src/aiur_backend/plonk/native/`):**
  - Parses and validates Lean's `ix-aiur-scs-v1` (`ixscs001`) directly
    (`outputs = 0` or `outputs = 18/22`), runs a parallel two-phase witness
    solver (Montgomery batch inversion for LogUp quotients + chain segments),
    runs ZK-blinded PLONK + BSB22 (`DST = "BSB22-Plonk"`) over **both BN254
    and BLS12-381**, and dispatches MSM & FFT directly to Ix's CUDA libraries
    (`libix_bn254_cuda.so` and `libix_bls12_381_cuda.so`) under
    `#[cfg(feature = "cuda")]` — enabling GPU PLONK on **both** curves!
  - Emits compact native proofs (`589 B` BN254 / `749 B` BLS12-381), exact
    EVM `MarshalSolidity` proofs (`864 B` BN254 / `1,184 B` BLS12-381), and
    deterministic Solidity verifiers (`PlonkVerifier.sol` EIP-196/197 and
    `Bls12381PlonkVerifier.sol` Prague EIP-2537) directly in pure Rust.
  - Wired unconditionally into `stages/terminal.rs` (`ix-aiur-stages-v1`,
    optional `"entry"`, `"advice"`, `"field"`) and standalone CLI
    `crates/proof-compression/examples/native_plonk_prove.rs`.
- **Rust BLS12-381 runtime (`crates/proof-compression/src/aiur_backend/bls12_381.rs`):**
  Provides `Bls12381` (`FieldBackend` over `ark_bls12_381::Fr`), canonical
  `encode_fq`/`decode_fq`/`encode_g1`/`decode_g1`/`encode_g2_coordinates`, and
  `WidePackage` execution helpers.

### Pure annotated Lean 4 production compression & pairing verifiers

- **`IxCCAiur/Compression/{StarkWire,CompressWrapPure}.lean`**: Complete
  full-modulus 64-bit Goldilocks ($p_{\mathrm{GL}} = 2^{64} - 2^{32} + 1$)
  Protocol `v6` `CompressWrap` / `CompressGL` verifier (exact keyed BLAKE3
  transcript, batched MMCS frontier sort/merge/fold, AIR + LogUp OOD, multi-arity
  FRI over $\mathbb{F}_{p^3}$, `"ix/compress-wrap/v1\0"` 84-byte statement
  digest, trailing-byte rejection). 61 `#guard`s, 380/380 identical Ixon
  addresses.
- **`IxCCAiur/Compression/{KzgWire,KzgPackedPure}.lean`**: Single-source
  multi-curve (parameterized by `CurveParams` for both **BN254** and
  **BLS12-381**) packed-SHPLONK KZG verifier (`KzgAlgebra`, `KzgPackedShape`,
  `KzgPcsPacked`, `KzgPackedVerifier`, `CompressBNPacked`,
  `CompressNarrowFixed.stepV1`, `CompressFinalNarrow.verifyAccumulatorV1`
  emitting 18 or 22 affine-u80 words). 104 `#guard`s, 270/270 identical Ixon
  addresses.
- **`IxCCAiur/Compression/PairingPure.lean`**: Single-source BN254 and
  BLS12-381 optimal Ate 2-pairing `PairingCheck` (`Fp2`/`Fp6`/`Fp12` tower,
  zero-inversion residue-witnessed final exp $f^{q^6 - 1} = c^\lambda$,
  inversion-free Jacobian BLS12 prime-order subgroup check $[x^2]P = -\psi(P)$).
  The historical export benchmarks below use small pairing-friendly curves inside
  PLONK. The real 381-bit terminal has a Lean implementation. Its last recorded
  export stopped in the compiler before producing a constraint system.
  The measurement script uses the 147-word `entryTerminalPairingBLS12381Flat` input.
  The release stage passes two public statement limbs and supplies the narrow proof
  through witness channels. A release test must verify a fresh aggregate under an
  independently pinned Filecoin verifier bundle.
  [Release regression](../Tests/Fixtures/Compression/PROVENANCE.md#bls12-381-release-regression) ·
  [Terminal measurement script](../scripts/bls12_381_terminal_measure.sh)

#### Reproducing the Filecoin terminal compiler result

The source entry `PairingPure.verifyTerminalBLS12381Filecoin` consumes
the narrow proof, policy, claims, fixed configuration, key and pairing
witness. The commands below exercise that entry through the public compiler.

```sh
work=.lake/filecoin-terminal
mkdir -p "$work"
lake build ix
lake -d IxCCAiur build IxCCAiur.Compression.KzgPackedPure ixcc-aiur
lake -d IxCCAiur env "$PWD/.lake/build/bin/ix" compile --no-build \
  IxCCAiur/Compression/PairingPure.lean --consts PairingPure.verifyTerminalBLS12381Filecoin \
  --out "$work/terminal.ixe" --equations-out "$work/equations.json" \
  --circuit-schedule-out "$work/schedule.json" --circuit-guesses-out "$work/guesses.json"
IxCCAiur/.lake/build/bin/ixcc-aiur "$work/terminal.ixe" \
  --root PairingPure.verifyTerminalBLS12381Filecoin --field bls12-381 \
  --typed --inline-fuse --field-lower --enable-guesses --equations "$work/guesses.json" \
  --schedule "$work/schedule.json" --link-blake3 --witness-io \
  --entry-name CompressFinal::verify_v1 --assert-ok --skip-aiur-eval \
  -o "$work/terminal.ixa" --advice-out "$work/advice.ixa" --stats
```

Previously (at `fea122372`), the closure export produced 7,523 constants and
`ixcc-aiur` exited at `anf: defun.budget` with 10 dispatchers of 2,326
alternatives. With the `Anf` producer fixes (`recStarUnfoldRound`, active
specialization candidate filtering with duplicate-key guard), exhaustive
two-arm matches in `KzgPackedPure`/`KzgWire`, and the polynomial-time
`TypedRep`/`TypedLower` fixes (visited-set reachability, non-unrolling
data coercion, and deduplicated `freeCodeNames`), the closure export (`7,498`
constants) now clears the entire `IxCC` certified front half (`235` FIR
functions, `207` constructors, `1` export in `~35.5 s`) and fails fast in
`TypedLower` (`< 1 s`) at `literal 52435875175126190479447740508185965837690552500527637822603658699938581184513 ≥ 2^56`
(`bls12381FrModulus`). It still produces no circuit because
`PairingPure.verifyTerminalBLS12381Filecoin` is a pure-Lean specification
entry containing arbitrary-precision `Nat` constants (`≥ 2^56`) and structured
inputs rather than a `< 2^56` witness-IO circuit entry; a deployable entry
also needs to fix the reviewed key and configuration and obtain its private
inputs from the stage witness channels, leaving only the two statement limbs
public (for the measured `2^21`-domain direct native-`Fr` BLS12-381 terminal
pairing PLONK circuit, see `scripts/bls12_381_terminal_measure.sh`).

### Fermat's Margin Note 256-Byte Groth16 Demo (Pure Rust + Certified `IxCC` x86-64 ELF)

- **Pure-Rust (+ Ix-CUDA `sppark`) BN254 Groth16 (`crates/proof-compression/src/aiur_backend/groth16/` + `examples/groth16_fermat_demo.rs`):**
  Deterministic dev/unsafe setup (no ceremony), exact **256-byte uncompressed
  EVM proof** (`256 < 262`-byte 1670 Diophantus Latin margin note!) and
  128-byte compressed proof, plus deterministic `Groth16Verifier.sol` matching
  `contracts/groth16/src/IxGroth16Verifier.sol` (live Foundry EVM verified in
  `195,418` raw / `199,785` facade gas, 9/9 negative controls rejected).
- **Pure-Lean Certified `IxCC` Standalone x86-64 ELF (`IxCCAiur/Compression/Groth16X86.lean`):**
  0-import pure Lean 4 BN254 Groth16 prover + verifier using certified
  `9 × 29-bit` (`< 2^63`) CIOS Montgomery limbs, full optimal Ate pairing,
  exact final exponentiation, and `G2` subgroup check (34/34 `#guard`s).
  Compiles directly via certified `ixcc compile --rc off --exe [--machine] --embed-cert`
  into a **~203–215 KiB** static stripped Linux x86-64 ELF (`ixcc verify-exe`
  verified; 0% Rust, 0% Go, 0% C, 0% libc) that runs full BN254 Groth16
  setup + prove + verify in **210 ms** and **cross-verifies the live 256-byte
  Rust+EVM Fermat proof in 40 ms**!

---

## 8. Measured CPU benchmarks & relative comparisons

All figures below were measured on the 64-core Linux CPU host (no GPU attached;
full GPU pipeline benchmarks for compiled vs. hand-written L3 stages are
pending GPU host availability).

### Single-source `IxCK` → `IxVM::verify_claim` vs. hand-written `IxVM` (live CPU STARK)

All multi-chip runs use identical `claims.ixt` `.ixi` witness inputs at 276-bit
security (1 shard) with `ixvm-proof --pin --controls` and `ix-prover wrap-check`
(`CompressWrap`, `claim_rows: 1`, `claim_words: 10`).

| Target & Workload | Active / Total Circuits | Active S1 Cols | S1 Words | Exec / Tracegen | Prove / Verify (CPU) | Proof Size / Peak RSS | Parity, `CompressWrap` & Controls |
|---|---|---:|---:|---|---|---|---|
| **`Entry.verifyContains`** (`verifyContains.ixa`, `claims.ixt` `"Claim Contains (synthetic 3-leaf)"`) | 41 / **45** | **2,841** *(3,225 tot)* | **573,592 (-6.1%)** | 2.79 / **6.42 ms** | **164.4 / 20.7 ms** *(-3.8% verify)* | **4.95 MB (-7.1%)** / **300.9 MB (-45.6%)** | `CompressWrap` PASS, wrong-pin rejected, `--controls` ch0+ch1 rejected |
| Hand-written `IxVM` baseline (`ixvm-e902...ixa`, same `contains.ixi`) | 33 / 243 | 3,157 *(13,402 tot)* | 610,570 | 1.56 / 6.60 ms | 149.7 / 21.5 ms | 5.33 MB / 553.2 MB | Baseline |
| **`Entry.verifyContains` Endpoint 1 Single-Circuit** (`wide_export --goldilocks --single-circuit --pow2-rows`, `single_circuit_prove --ixvm-io`) | **1** *(42 tables → 131,072 × 2,736 main, 6,161 constr, 848 lkp, `q_deg=4`)* | 2,736 main *(66 fixed, 1,272 S2)* | — | — | **10,232.9 / 22.75 ms** | **4.87 MB (`4.64 MiB`)** / 16.49 GB | `verified: true`, `--pin` PASS, `--controls` PASS (`forged_output`, `tampered_main`, `tampered_fixed`, 2/2 ch0+ch1 streams) |
| **`Entry.verifyReveal`** (`verifyReveal.ixa`, `case_16`: `Claim Reveal Defn (kind+safety+asserts)`, initial `560`-chip export; `Def.pap` compiler pass reduced chip count to `319–383` chips) | 145 / 573 | 22,245 | 1,164,908 | 51.96 / 6.75 ms | **381.9 / 85.4 ms** | 28.53 MB / 952.2 MB | **11/11 `claims.ixt` parity** (7/7 accept, 4/4 reject), `CompressWrap` PASS, `--pin` PASS, `--controls` PASS (8/8 claims, ch0 off `0` + ch2 off `1,054,817`) |
| Hand-written `IxVM` baseline (same `case_16.ixi`) | 62 / 243 | 4,529 | 633,818 | 2.11 / 6.61 ms | 175.3 / 30.2 ms | 7.56 MB / 573.6 MB | Baseline (`--controls` PASS at exact same ch0 `0` + ch2 `1,054,817` offsets) |
| **`Entry.verifyClaim`** (experimental non-default full all-variant `IxCK` kernel verifier, `verifyClaim.ixa`) | ~636–658 *(vs. ~224–247 hand-written)* | — | ~1.7× Init+Std / ~2.1–2.2× Mathlib *(eager diagnostic)* | — | ~1.76× GPU prove *(initial single-claim)* | — | `IxCCAiur.IxVM.Fixtures` 82/82 `#guard`s, `Scripts/KernelReplay.lean` configured in CI; full-corpus production parity & GPU wall-clock gate tracked in §6 |

### Pure Lean compiled circuits vs. hand-written baselines & optimizer impact

| Target & Configuration | Active Circuits / Chips | Rows or Columns | S1 Words | Prove / Verify (CPU) | Proof Size | Controls & Pin |
|---|---|---|---:|---|---|---|
| `Blake3Block` (0-annot pure Lean) vs. hand-written `Aiur.Library.Blake3` | multi | max **547 cols** *(vs. 819)* | — | **76.9 / 8.64 ms** *(vs. 79.7 / 9.08 ms)* | **1.48 MB** *(vs. 1.82 MB)* | 34/34 rejected |
| `Blake3Block` Endpoint 1 Single-Circuit (`tiling_export2 --single-circuit --pow2-rows`) | **1** | 16 main cols, 2 constr | — | **633 / 2.47 ms** | **318.7–323.1 KB** | 100% rejected |
| `KzgAlgebraPure.entryFullFrame` (`--typed --inline-fuse --partial-eval --field-lower`) | **8** *(was 24)* | 515 (`259/256/0`) | **3,541 (-85.5%)** | **17.1 / 3.45 ms** (`3.5×` faster) | **596.6 KB (-64.9%)** | 5/5 wrong claims, `--pin` OK |
| `MultiStarkV6Pure.entryVerifyV6Compact` (multi-chip + 3 guesses + `--degree-budget`) | 58 | 3,663 (`3385/256/22`) | 59,940 | **66.9 / 19.5 ms** | 5,634 KB | 8/8 claims, 3/3 hints, `--pin` OK |
| `MultiStarkV6Pure.entryVerifyV6Blake3` (7-round keyed BLAKE3 + 4 pillars + 3 guesses) | 61 | 69,537 (`2699/66816/22`) | 559,103 | **180.6 / 27.1 ms** | 7,748 KB | 8/8 claims, 3/3 hints |
| `MultiStarkV6Pure.entryVerifyV6Compact` **Endpoint 1 Single-Circuit** (`tiling_export2`, `--stark-128`) | **1** | 65,536 × 32 main (`4` constr, `25` lkp) | — | **281.8 / 4.11 ms** *(w/ `--advice`: `572.8 KB` / `4.28 ms`)* | **434.4 KB** | 100% `--controls`, 3/3 hints |
| `MultiStarkV6Pure` **VectorRom (`C6`)** (`wide_export --single-circuit --vector-rom 4` vs. `K=1`) | **1** | **2.0× fewer ROM rows**, `-48.4%` cells | — | **1.86× faster prove** | single-circuit | `--controls` OK |
| `CompressWrapPure.entryCompressWrapSmoke` (`--entry-name CompressWrap::verify_root --assert-ok --field-lower`, full 64-bit `> 2^56` GL args) | multi | — | — | **172.5 / 54.3 ms** (`output: []`) | multi-chip | 7/7 wrong claims, `--pin` OK |

### `KzgPackedPure` static specialization (`--partial-eval --field-lower`) & BN254 vs. BLS12-381 comparison

| Comparison | BN254 | BLS12-381 | Relative Delta |
|---|---:|---:|---|
| `KzgPackedPure.entryAlgebraStatic*` baseline (`--typed --inline-fuse`) | 35 chips, 1,103 cols, 302 calls, `byte256` | 35 chips, 1,103 cols, 302 calls, `byte256` | identical baseline |
| `KzgPackedPure.entryAlgebraStatic*` optimized (`--partial-eval --field-lower`) | **3 chips, 139 cols (`7.9×↓`), 2 calls (`151×↓`), 0 ROM, `TableTier.none`** | **3 chips, 139 cols (`7.9×↓`), 2 calls (`151×↓`), 0 ROM, `TableTier.none`** | **0.0%** (`tiling_export2 --bls12-381 --single-circuit`: `512 × 32` main in `659 ms`) |
| `KzgPackedPure.entryNarrowStep*` (full narrow step + 2/2 `Fq` guesses) | 2,608 cols (`4×80b` `Fq`) | 2,620 cols (`5×80b` `Fq`) | **+0.46% cols** |
| **Historical small-curve `PairingPure` benchmark** (inner BN field modulus 103, inner BLS12 field modulus 727). Column headings identify the outer PLONK curves. | **1,008,840 SCS constraints @ `2^20`**, `7.96 s` CPU prove, `2.57 ms` verify, `864 B` Sol proof, **`292,118` EVM gas** | **803,547 SCS constraints @ `2^20`**, `11.94 s` CPU prove, `5.16 ms` verify, `1,184 B` Sol proof, **`374,413` Prague EIP-2537 EVM gas** | **0% Go**, 5/5 neg controls + EVM wrong-input rejected |
| **Zero-Go Real Lean 37k-gate `OS01-plain` → `plonk_export` → `plonk::native` → Foundry EVM** | `653 ms` CPU prove @ `2^16`, `2.55 ms` verify, **`270,205` EVM gas** | `1.11 s` CPU prove @ `2^16`, `5.15 ms` verify, **`349,563` Prague EIP-2537 EVM gas** | **0% Go**, live EVM verified |

### Fermat's Margin Note 256-Byte Groth16 Demo (Zero-Go Rust + Certified `IxCC` x86-64 ELF)

| Implementation | Binary / Proof Size | Prove / Verify | EVM / Cross-Verification |
|---|---|---|---|
| Pure Rust `aiur_backend::groth16` (`groth16_fermat_demo`, dev setup) | **256 B** EVM proof (`< 262 B` margin note!) / **128 B** compressed | **`1.37–1.91 ms`** prove / **`2.17 ms`** verify | **`195,418` gas** raw / **`199,785` gas** via `IxGroth16Verifier.sol`, 9/9 EVM controls rejected |
| Certified `IxCC` Standalone x86-64 ELF (`Groth16X86.lean`, `--rc off --exe --machine --embed-cert`, 0% Rust/C/libc) | **219 KB** static stripped ELF (`ixcc verify-exe` VERIFIED) | **`210 ms`** full dev setup + prove + verify / **`40 ms`** verify | **Live cross-verified the exact 256 B Rust+EVM Fermat proof (`40 ms`, 5/5 neg controls rejected)** |
