# Certified Lean-to-Formal-Aiur Compiler (`IxCCAiur`), Single-Source `IxVM` & Multi-Endpoint Compression

Status: current, 2026-11-30.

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
   compiled by `ix compile` into an Ixon v5 closure (`.ixe`) with operational
   schedules and Tier-2 guesses embedded automatically in the unhashed **Ixon §7
   binary `CircuitMeta` trailer** (`TagN(4, 0xE, 24)` = `[0xE8, 0x10]`, decoded
   by `IxCCAiur.IxonSchedule`; legacy JSON sidecars `--circuit-schedule-out` /
   `--circuit-guesses-out` remain supported). Because all `Ix.Circuit`
   attributes live in a persistent sidecar environment extension and §7 sits
   strictly outside the hashed constant sections, **Ixon content addresses are
   strictly invariant** under circuit annotations.
2. **IxCC front-half recheck** (`IxCC.Recheck.ingress` / `frontAuto`,
   `produceFir`, canonical relevance check with `classifyDomain` depth `64`,
   certified `Anf.Specialize.Def.pap` partial-application tracking, configurable
   `Recheck.Config.maxBackWork`, and `Recheck.runFir`) compiles the closure to
   `IxCC.Fir.Program` and checks its front-half certificate.
3. **IxCCAiur certified lowering & optimization** transforms `IxCC.Fir.Program`
   through certified FIR-to-FIR & shape passes (`FuelErase`, `DeadFieldErase`,
   `SplitFastpath`, `PolyFunSpecialize`, `PolyShapeInfer`, `PtrEqReflect`) and
   lowers to `Aiur.Modules.Program` over Goldilocks, BN254 `Fr`, or BLS12-381
   `Fr` (`GuessLower`, `TypedLower` / `BigNatLower` + `Peephole`, `InlineFuse`,
   `PartialEval`, `FieldLower`, `CompressionIntrinsics`,
   `{Kernel,Bytes,Codec,Container}PrimLink`, `WitnessIO`), verifies the
   prepared world (`TypedWorld.check`), and compiles the circuits with `O(N)`
   batched `Aiur.Optimized` (+ `Builtin.ptrEq`, optional `DegreeBudget`, and
   profile-guided `--group-plan` grouping).
4. **Formal Aiur certified backends (100% Pure Ix: Lean + Rust + Ix-CUDA)** lower the exported `.ixa` program to:
   - **Single-source `IxVM::verify_claim` STARK** (`ixvm-proof` with
     `prove`/`verify`/`vk-audit`/`bench-compare`, `--pin`, `--advice`,
     `--controls`; `ix-prover wrap-check` for `CompressWrap`; `ix-prover
     fft-compare` for exact MultiSTARK v6 FFT/LDE profiling; and Endpoint 1
     `single_circuit_prove --ixvm-io`),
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

Every headline theorem in `IxCCAiur` (including `IxCCAiur.IxVM.Soundness`) is
pinned in `IxCCAiur/IxCCAiur/Audit.lean` via `#guard_msgs` signature checks and
`#print axioms` checks, and independently replayed by Lean's standalone
`leanchecker` across all 18 `IxCCAiur` proof roots (`IxCCAiur.Audit`,
`IxCCAiur.IxVM.Soundness`, `IxCCAiur.FuelErase`, `IxCCAiur.DeadFieldErase`,
`IxCCAiur.SplitFastpath`, `IxCCAiur.PolyFunSpecialize`, `IxCCAiur.PtrEqReflect`,
`IxCCAiur.BigNatProof`, `IxCCAiur.KernelPrimSpec`, `IxCCAiur.KernelPrimLink`,
`IxCCAiur.BytesPrimSpec`, `IxCCAiur.BytesPrimLink`, `IxCCAiur.CodecPrimSpec`,
`IxCCAiur.CodecPrimLink`, `IxCCAiur.ContainerPrimSpec`,
`IxCCAiur.ContainerPrimLink`, `IxCCAiur.CompressionIntrinsicsProof`,
`IxCCAiur.Blake3KeyedSpec`), while the additive certified `IxCK` fast-checker
audits (`IxCK.Kernel.Audit.{RebaseAudit, SilentAudit, IndexedAudit, TrieAudit,
FinalAudit}`) are independently replayed in the `certified-kernel` CI job.

| Layer | Proved theorems (Lean 4 standard axioms only) |
|---|---|
| Front-half compilation | `IxCC.Recheck.runFir` (`IxCC.Recheck.sound`, `IxCC.Fir.Proof.*`, `IxCC.Anf.Proof.Spec.*` with `Def.pap`, `IxCC.Src.Relevance.Proof.ModeEq`) |
| Certified FIR & shape passes | `FuelErase.{evalCall_fuelErase_exact,evalCall_fuelErase_erased}`, `DeadFieldErase.{evalCall_deadFieldErase,evalCall_deadFieldErase_lit,evalCall_deadFieldErase_nullary}`, `SplitFastpath.evalCall_splitFastpath`, `PolyFunSpecialize.{evalCall_polyFunSpecialize,evalCall_polyFunSpecialize_export}`, `PolyShapeInfer` (re-checked fail-closed by `IxCC.Fir.Shape.check`), `PtrEqReflect.evalCall_refl_of_checkReflEq` |
| Base lowering & gadgets | `Backward.eval_code_sound`, `Gadgets.{pAdd,pSub,pMul,divmod,pDiv,pMod,pPred,pLand,pLor,pXor,pBeq,wDivmod}_sound`, `Compose.accepted_nat_backward`, `Progress.accepted_nat`, `Instance.accepted_nat` |
| Typed unboxed & `BigNat` lowering | `TypedWorld.{u8ByteSpec_of_check,u32Contracts_of_check}`, `TypedGadgets.{U32Contracts.ofCheck,eval_sub_borrow_u8,eval_divmod_u8,eval_divmod_256_56,eval_divmod_small_56}`, `Peephole.evalExpr_*_sound`, `TypedBackward.{typedLoweredWorld_of_check_all,typed_backward_sound,typed_circuit_sound,typed_circuit_sound_goldilocks,TVR_heapValueEq_inj,eval_ptrEqWrapperBody_sound}`, `BigNatProof.{evalExprN_bigNatLit_sound,bigNatLower_sound_of_check,RepLimbsC_heapValueEq_inj,eval_bigPtrEq_wrapper_sound}`, `TypedClaim.{typed_accepted_nat,typed_accepted_enum}` |
| Certified optimizers | `InlineFuseProof` (sharing-aware inlining, let-flattening, peephole, dead-fn pruning), `PartialEvalProof` (heap-dereferencing partial evaluation), `FieldLowerProof` (native `Field` intrinsic lowering across Goldilocks / BN254 / BLS12-381), `GuessLowerProof` (Tier-2 non-deterministic witnesses & word-folding `evalRhs_foldWord64Rhs`) |
| Verified precompile packages (`KernelPrim`, `BytesPrim`, `CodecPrim`, `ContainerPrim`) | `KernelPrimSpec`/`KernelPrimLink` (62 chips, 36 `"ixvm.prim.*"` ops: multi-limb `Nat`, `Int`, `BitVec`, UTF-8), `BytesPrimSpec`/`BytesPrimLink` (16 `"ixvm.bytes.*"` / `"blake3.hash_*"` bulk-byte, 32-byte address/digest & fixed-width BLAKE3 ops), `CodecPrimSpec`/`CodecPrimLink` (`"ixvm.codec.*"` `IxCodec::*` binary stream & TagN varint 1-col decoders), `ContainerPrimSpec`/`ContainerPrimLink` (12 `"ixvm.{table,map}.*"` `IdxTable`, 16-way `Idx16Table`, & address-keyed `FlatRadixMap` ops); all demand-linked across Goldilocks / BN254 / BLS12-381 with zero new fixed tables |
| Compression & IxVM I/O / ABI | `Blake3Spec` (24 standalone `EvalFn` contracts), `Blake3KeyedSpec` (keyed, two-pass `derive_key`, all 11 Protocol `v6`/`v6-zk` domains over Goldilocks / BN254 / BLS12-381), `WitnessIO.{starkIo_read_channel_sound,kzgIo_read_stream_sound,ixvmIOWorld_of_check,ixvmIOWorld_of_blake3,ixvmIo_read_claim_sound,ixvmIo_read_info_sound,ixvmIo_read_info_words_sound,ixvmIo_read_tag_sound,ixvmIo_read_tag_words_sound,ixvmIo_read_stream_sound,ixvmIo_stream_cons{2,4}_sound,streamToDataByteList_sound,dataByteListToStream_sound,witness_stream_exists,witness_wrapper_sound,witness_wrapper_assertOk_sound}`, `CompressionIntrinsics` + `CompressionIntrinsicsProof.{lowerCompressionOps_backward,CompressionCert}` (`aliasEntry_sound`, `aliasEntry_sound_of_check`) |
| Artifact certificates | `CompiledCert.{Cert,TypedCert,AliasedTypedCert}` (`AliasedTypedCert.{evalFn_alias_of_checkMemo,accepted_assertOk_nat}`) composing `IxCCAiur` with `Aiur.Audit` |
| Additive `IxCK` audits & `IxVM` bridge | `IxCK.Kernel.Audit.{RebaseAudit,SilentAudit,IndexedAudit,TrieAudit,FinalAudit}` (`checkDecls{Silent,Indexed,Trie,TrieFinal}_{strongModel,model_values,no_proof_of_False,no_proof_of_Empty}`) composed with `CompiledCert` in `IxCCAiur.IxVM.Soundness.{entryCheckSlice_*,runCertifiedKernelTrie_bundle,runInterleavedCircuit_bundle,verifyClaim_kernel_sound,verifyClaim_selfContained_sound,typedCert_ixvm_{general,slice}_sound,aliased_ixvm_entry_sound,aliasedTypedCert_ixvm_{general,slice,verifyClaim}_sound}` |
| Circuit-level passes | `Aiur.Generic.Builtin.ptrEq`, `O(N)` batched `Aiur.Optimized.{Propagation,ConstraintElimination,Grouping.Compile}`, `Aiur.Optimized.{DegreeBudget,Split,Vectorize}`, `Aiur.Tiling.{SingleCircuit,VectorRom,BLS12381}`, `Aiur.Plonk.BLS12381` |

### What stays outside the Lean proof boundary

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
- **Native driver evaluation of world checks:** `ixcc-aiur` executes
  `World.checkWorld` / `TypedWorld.check` natively before writing `.ixa` and
  `PACKAGE.ixa.pin.json` (the same check can be discharged in the Lean kernel
  for concrete pinned instances as in `Fib.lean`, `Gcd.lean`, and `Roots.lean`).

---

## 3. Zero-TCB `Ix.Circuit` frontend contract

Defined in `Ix/Compile/CircuitContract/{Basic,Attr,Emit,IxonMeta}.lean` and
activated strictly inside `open scoped Ix.Circuit`:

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
  module (such as `IxCCAiur/IxCCAiur/IxVM/Schedule.lean`) to schedule libraries
  without mutating any constant's Ixon content address.
- **Native Ixon §7 binary metadata (`CircuitMeta` / `IxonSchedule`) & optional JSON sidecars:**
  When `ix compile` encounters `Ix.Circuit` attributes or Tier-2 guesses, it
  automatically appends an unhashed **Ixon §7 binary `CircuitMeta` trailer**
  (`TagN(4, 0xE, 24)` = `[0xE8, 0x10]`, schema version `1`, omitted completely
  when absent so plain `.ixe` files remain byte-for-byte identical; see
  [docs/Ixon.md](Ixon.md)). The wire codec is maintained in bit-exact lockstep
  across `Ix/Ixon/CircuitMeta.lean`, `crates/ixon/src/circuit_meta.rs`, and
  `IxCCAiur/IxCCAiur/IxonSchedule.lean`. `ixcc-aiur` decodes embedded §7
  metadata automatically (disable with `--no-embedded-meta`) and also continues
  to accept explicit JSON sidecars (`--circuit-schedule-out`,
  `--circuit-guesses-out`).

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
| `@[circuit_repr(field\|u32\|u64\|limbs k b\|flat_array n\|word_stream)]` | Advisory data-representation directive (`limbs` also seeds `BigNatLower`). |
| `@[circuit_intrinsic "name"]` | Binds a pure Lean reference function to a certified backend intrinsic (`field.*`, `goldilocks.*`, `blake3.*`, `stark.io.*`, `kzg.io.*`, `ixvm.io.*`, `ixvm.prim.*`, `ptr_eq`). `Driver.intrinsicAddresses` automatically shields intrinsic definitions from ANF inlining so downstream linkers match them cleanly. |
| `@[circuit_split_fastpath]` | Marks a function for fast-path / cold-path `case` outlining (`SplitFastpath`) and chip splitting (`Aiur.Optimized.Split`). |
| `@[circuit_fuel [paramName]]` / `@[circuit_nofuel]` | Nominates a termination-fuel parameter for certified `FuelErase` (default `"fuel"`) or opts a recursive SCC out when its zero arm is a reachable base case. |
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

1. **Certified FIR-to-FIR & polyvariant shape passes (zero TCB):**
   - **Fuel erasure (`FuelErase`):** eliminates termination-fuel parameters
     (`fuel : Nat`) from recursive SCCs and forwarding wrappers (honoring
     `@[circuit_fuel]` / `@[circuit_nofuel]`, validated fail-closed by
     `eraseProgram?` with `evalCall_fuelErase_{exact,erased}` discharged from
     Formal Aiur's `rows.length ≤ 2^39` bound), enabling cross-depth Aiur trace
     memoization.
   - **Dead-field & `Squash` erasure (`DeadFieldErase`):** replaces unread
     constructor fields (such as `Squash BinderDisplay` and `Squash Name`
     metadata) with `Arg.erased` (`0` field words), proved by
     `evalCall_deadFieldErase`.
   - **Fast-path / cold-path outlining (`SplitFastpath`):** outlines cold
     `case` arms under `@[circuit_split_fastpath]` into dedicated zero-param
     join-point chips capturing only live free variables (`evalCall_splitFastpath`),
     keeping hot dispatch chips narrow.
   - **Polyvariant specialization & shape inference (`PolyFunSpecialize` + `PolyShapeInfer`):**
     clones polymorphic container helpers (`List.*`, `Option.*`, `Except.*`) per
     concrete caller signature (`evalCall_polyFunSpecialize`) and partitions
     polluted `DataDecl`s via Steensgaard Union-Find flow unification,
     independently verified fail-closed by `IxCC.Fir.Shape.check`.
   - **Certified reflexive equality short-circuiting (`PtrEqReflect`):**
     decidable symbolic reflexivity checker (`checkReflEqProgram`,
     `evalCall_refl_of_checkReflEq`) enabling O(1) pointer-equality fast paths
     on pointer-boxed `&D<d>` data (`TypedBackward.eval_ptrEqWrapperBody_sound`,
     `BigNatProof.eval_bigPtrEq_wrapper_sound`).
2. **Shape-directed unboxed & arbitrary-precision `BigNat` lowering (`TypedLower`, `BigNatLower`, `BigNatProof`, `Peephole`, `TypedWorld`):**
   Unboxes `Nat`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, flat records, and
   enumerations; replaces tagged `Obj` heap allocations with direct
   field/tuple/byte-word operations; fuses multi-input `UInt32` additions and
   BLAKE3 rotations (`add3`, `rotr8`, `rotr16`, `xor_rotr7`, `xor_rotr12`, byte
   shifts). `BigNatLower` selectively promotes unbounded `Nat` flows (literals
   `≥ 2^56`, `@[circuit_repr(limbs ...)]`, recursive growth ops) to
   `KernelPrim`'s `Lists::List<UInt64::U64>` while keeping bounded indices,
   lengths, and bytes as 1-column `Field`s (`bigNatLower_sound_of_check`).
3. **Verified kernel primitive linking (`KernelPrimSpec` + `KernelPrimLink`):**
   Links 62 strictly plain `KernelPrim` chips (`36` `@[circuit_intrinsic
   "ixvm.prim.*"]` operations across multi-limb `Nat`, signed `Int`, `BitVec`,
   and UTF-8 / `Bytes::Stream`) on demand across Goldilocks, BN254 `Fr`, and
   BLS12-381 `Fr` with proved `TypedRep` adapters (`lowerKernelPrimOps_backward`).
4. **Inline & fuse (`InlineFuse` + `InlineFuseProof`):**
   Sharing-aware function inlining, let-flattening, peephole simplification,
   and unreachable-function pruning.
5. **Compile-time partial evaluation (`PartialEval` + `PartialEvalProof`):**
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
6. **Native ambient field lowering (`FieldLower` + `FieldLowerProof`):**
   Replaces modular arithmetic reference helpers annotated with
   `@[circuit_intrinsic "field.*"]` with direct ambient `Field` operations
   (Goldilocks, BN254 `Fr`, or BLS12-381 `Fr`). When no byte/word lookups
   remain after partial evaluation and field lowering, the lowered program
   automatically downgrades to `TableTier.none` (0 fixed table rows).
7. **Quotient-aware degree budgeting (`Aiur.Optimized.DegreeBudget`) & chip grouping:**
   Matches `Aiur.MultiStarkSpec.retune`, proving free polynomial constraint
   degree slack whenever LogUp lookup groups already determine quotient degree
   (`--degree-budget --log-blowup N`). Combined with `--auto-group` /
   `@[circuit_group "..."]` and `Aiur.Optimized.Grouping.Certificate`, this
   packs related chips into balanced circuits within Protocol `v6` VK wire
   limits.
8. **Chip splitting (`Aiur.Optimized.Split`) & horizontal vectorization
   (`Aiur.Optimized.Vectorize`):**
   Certified fast-path / cold-path splitting across mutually exclusive boolean
   selectors on a shared LogUp channel, and `K`-lane horizontal chip
   vectorization preserving exact polynomial constraint degree.
9. **Certified vectorized ROM (`Aiur.Tiling.VectorRom`):**
   Packs `K` consecutive ROM entries per physical row in `wide_export --vector-rom K`,
   cutting ROM height and preprocessed address storage by `K×`.

---

## 6. Single-source `IxCK` → `IxVM::verify_claim` circuit

Rather than maintaining a separate hand-written Aiur circuit alongside an
external multi-layer refinement proof, `IxCCAiur` compiles the certified `IxCK`
kernel directly to the exact `IxVM::verify_claim` ABI:

### Additive certified `IxCK` modules & zero-TCB architecture

- **Unmodified audited admission pipeline + additive certified `IxCK` fast-checker modules:**
  The audited host entry (`IxCK.Kernel.Admission.checkBytes`), cached kernel
  (`IxCK.Kernel.Cached.checkDecls`), and `IxCK.Kernel.Audit.Roots` remain
  untouched (`lake run check-kernel --with-model` stays green). Alongside them,
  additive certified Mathlib-free modules under `IxCK/Kernel/{Env,Checker,Verify,Audit}/`
  provide zero-closure, radix-trie-indexed, and `fvar`-rebased pure checkers
  (plus two tiny proved helpers: O(k) `Expr.getAppArgsFast` in `ExprOps.lean`
  and `Role.toIdx`/`Key.isTrustCompiler` in `Key.lean`):
  - `Env/{KeyTrie,Indexed,FinalEnv}.lean`: 7-bit radix trie, indexed, and
    shard-immutable `FinalEnv` lookups (zero `Std.HashMap` / `USize`).
  - `Checker/{Rebase,Silent,SubstFast,EqFast,EvidencePure,LevelFast,CoreFast,CoreFinal,NativeFast,Indexed,TrieCheck,FinalCheck}.lean`
    with matching proofs in `Verify/*` and `Verify/Cached/{SilentRef,IndexedRef,TrieRef,FinalRef}.lean`:
    zero-closure `SilentM` monad, structural first-order substitution/equality
    (zero `DecidableEq` dictionaries), `fvar` rebasing for closed/open
    memoization, and compositional growing-trie (`checkDeclsTrie` /
    `checkDeclsTrieFrom`), indexed (`checkDeclsIndexed`), and shard-immutable
    (`checkDeclsTrieFinal` / `checkDeclsTrieFinalFrom`) declaration checkers.
  - Five dedicated `leanchecker` audit roots (`IxCK.Kernel.Audit.{RebaseAudit,
    SilentAudit, IndexedAudit, TrieAudit, FinalAudit}`) verifying import fences
    and standard-axiom-only `StrongModel`, `ValueClauses`, `no_proof_of_False`,
    and `no_proof_of_Empty` capstones.
- **Out-of-band `Schedule.lean` + Ixon §7 `CircuitMeta` (0 Ixon address mutation):**
  `IxCCAiur/IxCCAiur/IxVM/Schedule.lean` applies `open scoped Ix.Circuit`
  post-hoc directives (`@[circuit_inline]`, `@[circuit_noinline]`,
  `@[circuit_group]`, `@[circuit_split_fastpath]`, `@[circuit_fuel]` /
  `@[circuit_nofuel]`, `@[circuit_guess]`, `@[circuit_intrinsic]`) to
  `IxCCAiur.IxVM.*` and `Ix.Kernel`. `Schedule.lean` is omitted from
  `IxCCAiur/lakefile.toml`'s `roots` and compiled from the root workspace
  (`LEAN_PATH=IxCCAiur/.lake/build/lib/lean:$LEAN_PATH lake exe ix compile --no-build ...`),
  embedding schedules in unhashed Ixon §7 binary metadata with **zero Ixon
  content-address mutation**.
- **First-order wire & claim decoder (`Wire.lean`, `IxonWire.lean`, `ClaimVerify.lean`, `Entry.lean`):**
  Pure monomorphic ADTs (`ByteList`, `NatList`, `DigestWords`, `WConstant`,
  `WExpr`, `WUniv`) decode canonical Ixon v5 constants, list-based `RoleTable`s,
  and Merkle `AssumptionTree`s without `EStateM`, `Std.HashMap`, or `USize`.
  `ClaimVerify.lean` implements all 6 valid claim variants (`3 = Eval`,
  `4 = Check`, `5 = CheckEnv`, `6 = Reveal`, `7 = Contains`, `10 = Binding`),
  unconditionally rejects retired variant `9`, and delegates typing/reduction
  directly to certified `Ix.Kernel` (`checkDeclsTrie` + compositional frontier
  interleaving). `Fixtures.lean` (built automatically in CI via
  `IxCCAiur/lakefile.toml` `roots`) runs 82 `#guard` tests on real
  `IxCK.Fixtures.IxonFixtures` constants sealed under pure-Lean BLAKE3
  (including 108/108 `roleEqnsSpec?` parity, forged proofs of `False`, tampered
  BLAKE3 digests, `CheckEnv` overlap/frontier controls, and retired variant `9`).
- **End-to-end compositional soundness (`Soundness.lean` pinned in `IxCCAiur.Audit`):**
  Composes `CompiledCert.{TypedCert, AliasedTypedCert}` (`accepted_assertOk_nat`),
  `CompressionIntrinsics.aliasEntry_sound_of_check`, and
  `TypedClaim.typed_entry_source_sound_checked` directly with `IxCK`'s
  `AcceptsRef` / `SilentRef` / `TrieRef` capstones (`runCertifiedKernelTrie_bundle`,
  `runInterleavedCircuit_bundle`, `verifyClaim_kernel_sound`,
  `verifyClaim_selfContained_sound`, `aliasedTypedCert_ixvm_verifyClaim_sound`).
  Every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`
  (zero `sorry`) and is independently replayed by `leanchecker`.

### Certified `IxCC` middle-end extensions

Compiling the certified kernel required three small, fully proved extensions in
`IxCC/` (verified under `IxCCCorrect`, `IxCCTests.Proofs`,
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

### Drop-in Rust ABI, VK audit, FFT comparison & `CompressWrap`

- **Exact wire-for-wire ABI:** Export `IxVM::verify_claim` takes 8 flat
  Goldilocks `Field` inputs (`d0..d7` = LE `u32` words of `BLAKE3(claim_bytes)`),
  returns unit `()` (`--entry-name IxVM::verify_claim --assert-ok`), and emits
  claim row `[1, fn_idx, d0..d7]`.
- **`crates/ixvm` & `crates/ix-prover` integration:** `crates/ixvm/src/{lib,pin,proof,fft}.rs`
  and `crates/ix-prover/src/{main,system,fft_compare}.rs` register `ixcc.divmod`,
  `ixcc.divmod64`, and Tier-2 `"ixcc.guess.*"` advice channels alongside
  `ixvm.io.{claim,info,read,tag}` (exercised in `crates/ixvm/tests/compiled_abi.rs`):
  - `ixvm-proof prove|verify`: `--pin PACKAGE.ixa.pin.json` (`"ixcc-aiur-pin/1"`
    fail-closed check of `package_blake3`, `program_blake3`, byte lengths,
    embedding, and entry), `--advice ADVICE.ixa` (`--tamper-hint CHANNEL`),
    `--args w0,...,w7`, and `--controls` (all 8 perturbed digest words, exact
    queried witness-stream offsets recorded by `ReadChannelObserver` across
    multi-entry channels while marking unqueried channels `skipped_unqueried`,
    tampered guess advice, and `divmod64` lies).
  - `ixvm-proof vk-audit ARTIFACT.ixa [--top N] [--json]`: audits every circuit
    against Protocol `v6` `stark-key` `u16`/`u8` wire-format limits (`main_width`,
    `nodes`, `zeros`, `lookup_prefix_len`, `lookups`, `max_constraint_degree`),
    failing closed on any overflow.
  - `ixvm-proof bench-compare`: side-by-side parity, pin, control,
    `CompressWrap`, and optional Endpoint 1 single-circuit benchmark harness
    across `claims.ixt` and `.ixf` fixtures.
  - `ix-prover fft-compare COMPILED.ixa HANDWRITTEN.ixa --ixe ENV.ixe [...]`:
    executes compiled vs. hand-written `.ixa` artifacts across all non-empty
    shards of an `.ixe` environment (e.g. `InitStd.ixe` + `.ixes` manifest),
    verifying 100% parity and computing exact MultiSTARK v6 FFT/NTT butterfly
    counts (`S1`, `S2`, `Q`, full-domain `H log2 H + L log2 L`, LDE + FRI
    Merkle cells, per-circuit breakdown via `crates/ixvm/src/fft.rs`), VK wire
    overflow checks (`--dump-vk-overflow`), corpus grouping profile export
    (`--dump-profile PATH` emitting `ixvm-grouping-profile/1` consumed by
    `Aiur/Examples/GroupingSearch.lean --shard-profile` and fed back via
    `ixcc-aiur --group-plan PLAN.json`), and optional `--prove-sample K`
    wall-clock calibration.
  - **Fail-closed CLI pin & layout overrides (`Ix/Cli/{FormalKeys,Compression}.lean`):**
    `IX_FORMAL_KEYS` and `IX_ROOT_LAYOUT` optionally override the bundled
    `tools/formal-aiur.keys` and release root layout `.ixl` with strict
    fail-closed digest verification (defaulting strictly to the committed
    release keys when unset).
- **`CompressWrap` & Endpoint 1 compatibility:** `ix-prover wrap-check KEY.bin
  CLAIMS.bin PROOF.bin` validates compiled `IxVM` proofs and `.vk`/`.claims`
  sidecars directly through `stark_verifier::compress_wrap::Input::from_bytes`
  (plus tampered-claim, wrong-key-pin, and tampered-proof negative controls).
  `single_circuit_prove --ixvm-io INPUT.ixi --pin --controls` proves and
  verifies compiled `IxVM` artifacts exported via `wide_export --goldilocks
  --single-circuit --pow2-rows`.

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
  71 `#guard`s matching `ark-bn254 0.5.0` & `ark-bls12-381 0.5.0` bit-for-bit,
  100% Ixon address-invariant (`2,313` constants), exporting self-contained
  `outputs = 0` `ix-aiur-scs-v1` circuits on both curves!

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
| **`Entry.verifyClaim`** (full all-variant `IxCK` kernel verifier, `verifyClaim.ixa`, `claims.ixt` + `nat-add-comm.ixf`) | *pending final measurement* | *pending* | *pending* | *pending* | *pending* | *pending* | `IxCCAiur.IxVM.Fixtures` (82 `#guard`s), `IxCK` additive audits, & `leanchecker` PASS; live full-circuit numbers pending final benchmark run |

### Full-environment `InitStd` MultiSTARK v6 FFT/LDE & GPU Arm A vs. Arm B comparison (`ix-prover fft-compare` + `vk-audit`)

| Metric | Compiled `IxCK` (`verifyClaim.ixa`, Arm A) | Hand-written `IxVM` (`ixvm.ixa`, Arm B) | Ratio / Notes |
|---|---:|---:|---|
| `vk-audit` (`stark-key` v6 wire overflows) | *pending* | `0` | Must be `0` overflowing circuits |
| `InitStd` shard parity (`CheckEnv`) | *pending* | `153/153` | Exact verdict parity across all 153 shards |
| Exact Total FFT butterflies (`S1 + S2 + Q`) | *pending* | *pending* | Measured by `ix-prover fft-compare` |
| LDE + FRI Merkle cells | *pending* | *pending* | Measured by `ix-prover fft-compare` |
| Active circuits / grouped circuits | *pending* | *pending* | With profile-guided `Grouping.Certificate` (`--group-plan`) |
| Calibrated `--prove-sample` CPU wall-clock | *pending* | *pending* | `ms / G-bfly` & projected full-env time |
| End-to-end GPU proving (`InitStd` / L3, Arm A vs. Arm B) | *pending* | *pending* | Full GPU wall-clock & peak RSS comparison |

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
| **Zero-Go Live E2E `PairingPure` (`outputs = 0`) → `plonk_export` → `plonk::native` → Foundry EVM** | **1,008,840 SCS constraints @ `2^20`**, `7.96 s` CPU prove, `2.57 ms` verify, `864 B` Sol proof, **`292,118` EVM gas** | **803,547 SCS constraints @ `2^20`**, `11.94 s` CPU prove, `5.16 ms` verify, `1,184 B` Sol proof, **`374,413` Prague EIP-2537 EVM gas** | **0% Go**, 5/5 neg controls + EVM wrong-input rejected |
| **Zero-Go Real Lean 37k-gate `OS01-plain` → `plonk_export` → `plonk::native` → Foundry EVM** | `653 ms` CPU prove @ `2^16`, `2.55 ms` verify, **`270,205` EVM gas** | `1.11 s` CPU prove @ `2^16`, `5.15 ms` verify, **`349,563` Prague EIP-2537 EVM gas** | **0% Go**, live EVM verified |

### Fermat's Margin Note 256-Byte Groth16 Demo (Zero-Go Rust + Certified `IxCC` x86-64 ELF)

| Implementation | Binary / Proof Size | Prove / Verify | EVM / Cross-Verification |
|---|---|---|---|
| Pure Rust `aiur_backend::groth16` (`groth16_fermat_demo`, dev setup) | **256 B** EVM proof (`< 262 B` margin note!) / **128 B** compressed | **`1.37–1.91 ms`** prove / **`2.17 ms`** verify | **`195,418` gas** raw / **`199,785` gas** via `IxGroth16Verifier.sol`, 9/9 EVM controls rejected |
| Certified `IxCC` Standalone x86-64 ELF (`Groth16X86.lean`, `--rc off --exe --machine --embed-cert`, 0% Rust/C/libc) | **219 KB** static stripped ELF (`ixcc verify-exe` VERIFIED) | **`210 ms`** full dev setup + prove + verify / **`40 ms`** verify | **Live cross-verified the exact 256 B Rust+EVM Fermat proof (`40 ms`, 5/5 neg controls rejected)** |
