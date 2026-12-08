# Wave 18 Handoff Specification (`ap/ixcc`)

> **Delete this file in the final Wave 18 commit** once Stages 2 & 3, key rotation, closure-manifest refreshes, and full CI gates are green.

---

## 1. Repository State & Branch Rules

- **Branch:** `ap/ixcc` (linearly rebased onto `origin/jcb/ixcc` @ `8306d7c6e`).
  - **NEVER push to `jcb/*` or `main`** — push **ONLY** to `origin/ap/ixcc`.
  - **Ignore:** `IxVMRefinement/` and documented Tier-3 cryptographic/host-TCB limits (`ChildKnowledgeAfter`, ideal-sponge vs byte-level BLAKE3 QROM, Rust prover HVZK, Rust-host vs Lean-spec operational parity).
- **Previous milestone:** Wave 17 (`7b898950f`) is committed, audited, and pushed on `origin/ap/ixcc` (all 10 closure manifests green with zero new `A`/`O`/`Q` axioms; full `tools/formal-aiur.keys` + `tools/ixvm-c.pin.json` + `ixvm-c-2p23.json` rotation verified Lean↔Rust byte-equal).
- **This commit (Wave 18 Stage 1 — FROZEN):**
  All 3 foundational Stage 1 packets passed independent zero-cheating audit, Rust tests (`aiur` 219/219, `stark-key` 41/41, `stark-verifier` 28/28 + `multi_stark_fixtures`, `ix-ffi` 16/16, `ix-proof-compression` 175/175), **66/66 `IxTests`**, `Tests.Ix.MultiStarkNative`, `Tests.Ix.ResourceModes`, `IxCC` `check-trusted-externs` + `--hygiene`, `CheckTcbDisjointness`, `SourceHygiene` (6,680 files), and `CheckVerifierLinkage --self-test`. Upstream `.olean`s for `IxCK/Kernel/*`, `IxCK/Resource/*`, `IxCC/*`, and `Ix/Cert/MultiStark/*` are now **FROZEN**.

### What Is Already Done & Frozen in Stage 1
1. **Move 1 Foundation (`IxCK/Kernel/*` — 20 files):**
   - **F43 (P1):** First-order `declAnchorOkFO` / `indBlockAnchorsOkFO` in `IxCK/Kernel/Env/Indexed.lean` gating `FinalCheck.lean`, `Indexed.lean`, and `TrieCheck.lean` at entry (rejects compiler-trust roles `103..107` everywhere, rejects `sorryAx` `58` outside `.axiomDecl`, validates `installAnchorPin?` on `sorryAx`/`Bool.rec`/`And*`; 15 kernel-checked controls).
   - **F44 Gap 1 (P1):** `ProjTable.canonNonPropGuards`, `EnvCohEquiv`, `EnvExtCoherent`, and mutual `Rules` invariance via `fireSem_nonProp_guards_irrel` in `IxCK/Kernel/Model/PartitionCoherence.lean` + `IxCK/Kernel/Verify/CompositionalPrim.lean` (plus `k2c_projInfo_nonProp_guards_coherent` exported for Stage 2; `Prop` structures still require verbatim `guards`).
   - **P0 F55 + P0 F60 (`IxCK` half):** Added `PrimEnable.natOps`/`natAssumed` (`PrimEqn.lean`), gated ALL 4 native `Nat`-op sites in `CoreFinal.lean` & `CoreFast.lean` via `FinalEnv.natOps` (`natOpStoredFinal`, `natAddTyOkFinal`), threaded `natOps : Bool` through all 24 `NativeFast.lean` `mkFinalEnvAt0With` sites and `FinalCheck.lean` (`.indDecl`, `advanceAssumedListFinal`, `checkDeclsTrieFinal{,Under}FromWithFinal`), and proved weakened `*_natOpt` soundness theorems requiring ONLY `ctx.natOps = true → NatOpGuardInv env` (16 kernel-checked F55/F60 controls).
2. **Resource-Mode & BigNat Fixes (`IxCK/Resource/*`, `Ix/ModeCheck.lean`, `IxCC/*` — 15 files):**
   - **F45 (P1):** Removed `allDefault = .ok true` short-circuits and seed-dropping (`readingSeeds`/`modeCheckSeeds`) in `Ix/ModeCheck.lean`, `IxCC/IxCC/Src/KernelFront/Accept.lean`, `IxCC/IxCC/CompileClaim/Closure.lean`; enforced `checkTierRecordDefault` on Tier-2 `partial`/`unsafe`; enforced `d.asserts == {}` in `IxCK/Resource/Read.lean::stuckDefAt` + `checkDefAssertsPlacement`; refused `.trap`-lowered annotated defs (`assert.trap`) in `DefAsserts.lean`.
   - **F50 (P1):** Flagged non-immortal `.imm w` RC header stores in `DefAsserts.stmtWritesRcHeader`; added `bigNatProcIds`/`ctxOfBigNatFront` in `BigNatReplayCore.lean` populating full BigNat + array `rcProcs`/`allocProcs`; checked BOTH deterministic pre-opt (`checkAllocOnly`) and post-opt (`check`) in `checkBigNatWithReading` (114/114 `tests-soundness`, 89+19 `tests-pipeline`, `IxCC/docs/trusted-externs.json` updated & passing `check-trusted-externs` + `--hygiene`).
3. **Move 2 Single-Source Admission Spec + Rust Unified Guards (17 files):**
   - **New canonical spec:** `Ix/Cert/MultiStark/AdmissionSpec.lean` mirrored 1-for-1 in `crates/aiur/src/trace/stark/batch.rs`:
     - Exact canonical `rom.rs` scalar & vectorized `<ROM:w>` check (columns + bijective lookup ASTs + exact AIR `zeros`, `Neg`-unwrapping parity).
     - Fail-closed non-constant channel tags, `BoolAnalysis` + `provenNonnegUpperBound?` (`MAX_NONNEG_SEND_BOUND = MAX_ROW_SEND_SUM = 2^24`), proved `batch_send_sum_no_wrap` / `weighted_batch_send_sum_no_wrap` (`2^39 * 2^24 = 2^63 < p`), overflow-weighted `circuitRowWeight` without `preprocessedHeight != 0` bypass, and field-sound match-tag disjointness.
     - Unconditional `systemHasForbiddenMemseg` (`hasCanonRom` split) across `AdmissionSpec`, `StarkKey` (`validateSystem` + `validateSystemPinnedEp1`), `Preamble`, `PinnedVerifier`, `PinnedProductionVerifier`, `batch.rs`, and `v7.rs`.
     - Defense-in-depth `circuitHasDynamicVkUnsafeWeight` (F61 V1 + F62 fixed: allows honest read-only fixed tables `ph ≤ 65536, wt ≤ 16` and grouped-chip single boolean `sel` pulls with `wt == 1`; blocks `rowSendSum > 2^24`, `Sub(0, Var)`, `Add(0, 1)`, inert `[16, _, _]`, `> 16` pulls).
     - **0/1,135 false positives** across all real shipped circuits (`grouping`, `memory`, `depth`, `fixed-tables`, `ixvm`, `ixvm-c`, `stark-export`) + **19 Rust↔Lean differential parity vectors (`V1..V19`)**.
   - **F33-Rust (P2):** `crates/proof-compression/src/aiur_backend/kzg/verifier.rs` (`main_width > 0`, `lookupsPlainOk`, `constraintsPlainOk`, `quotient_fits`).
   - **F38-Host (P1):** `BatchLogDeg23.lean` `hpreH` (`preprocessedHeight ≤ 2^23`) + proofs; `VerifyCmd.lean` rejects `--qrom64` with `--dev-keys`/`--allow-uncertified-ixvm`/`--dev-srs`; `BatchVerifier.lean` fails closed on recursive `IXAGGR2`/`IXSTARK6` under `--qrom64` until Stage 2 lands in-circuit `log_degree` caps.
   - **F40 partial dedup & fixture alignment:** Delegated `Preamble`, `PinnedVerifier`, `PinnedProductionVerifier`, `PureStarkVerifierKernel`, and `compress_wrap.rs` to `AdmissionSpec` / `batch.rs`; updated `Tests/Fixtures/MultiStark/memseg_two_shard` (`multi_stark_fixtures.rs`) to canonical scalar `<ROM:1>` layout, `StarkKey.sampleValidV6Vk` to constant `CALL_CHANNEL = 1` / multiplicity `1`, and `Tests/Ix/MultiStarkNative.lean` `unpinned_two_shard` `#guard` to reflect multi-shard unsegmented `ROM = 2` rejection.

> **Note:** Closure manifests (`Tests/Fixtures/*-closure-manifest.txt`) were intentionally **NOT** regenerated yet in Stage 1 to avoid wasting 35+ minutes regenerating them twice; regenerate all impacted manifests ONCE at the end of Wave 18 (after Stage 3).

---

## 2. Optimal Execution & `lane` Build-Isolation Playbook

**Core Lesson:** `lane` excels at **parallel theorem proving** because it isolates workers and lets them compile independent leaf modules concurrently — **but it bottlenecks severely when shared upstream dependency files keep changing**, causing every isolated worker to rebuild hundreds of downstream `.olean`s repeatedly.

Therefore, execute the remainder of Wave 18 in **TWO STRICTLY FROZEN STAGES**:

```
Stage 1 [ALREADY FROZEN IN THIS COMMIT]
  IxCK/Kernel/*, IxCK/Resource/*, IxCC/*, Ix/Cert/MultiStark/*, Rust admission crates
        │
        ▼
Stage 2 [MID-STACK: 3 FILE-DISJOINT PACKETS → 1 FREEZE BUILD → 1 SINGLE KEY ROTATION]
  ├── Packet 2A (IxCCAiur/IxVM/*)           — Move 1 + P0 F51/F52-Ch7/F57/F60 + F42/F43-Bind/F44
  ├── Packet 2B (MultiStark/* + Aggr/CLI)   — P0 F52-DAG + P0 F55/F57-Aggr + F31/F34/F35/F38/F33/F46/F61-V2
  └── Packet 2C (CertifiedBuild + pin.rs)   — F47 + F40/F59-V4 (FormalAiur.lean & pin.rs dedup)
        │
        ├── BARRIER 2: Audit all 3 packets → ONE clean build (root + IxCCAiur sequential!)
        │              → ONE single key rotation (ixvm-c, verifier, aggregation, 6 shrinker keys)
        ▼              → Freeze ALL Stage 2 .oleans!
Stage 3 [TOP-OF-DAG PROOF FAN-OUT — MAXIMUM `lane` PARALLELISM, ZERO UPSTREAM CHURN!]
  ├── Lane 3A: IxCCAiur/Compression/Refine/SysDes/* + Refine/StarkVerifier/*
  ├── Lane 3B: IxCCAiur/Compression/Refine/Outer/*  + Refine/Aggr/* + Refine/Range/*
  ├── Lane 3C: F48 (CompiledIxVMAggrE2E.lean + CompiledIxVMDlcWitness.lean)
  ├── Lane 3D: F49 (CompiledIxVMOuterExtract.lean)
  └── Lane 3E: Move 3 (F53/F54/F56: hBindFids 22-binding + unfused constFold/DeadJp/ptr_slope=1
                        E2E chain + Sq8ConcreteArtifactWitness + mandatory wire-grounded Nonempty CI gate)
        │
        ▼
Final Wave 18 Freeze:
  All Rust tests → All 10 closure manifests (ZERO_NEW_AOQ) → IxTests → All CI scripts → Holistic Audit → Delete docs/wave18-handoff.md → Push origin/ap/ixcc
```

### Hard Lake / `lane` / Hygiene Rules
1. **NEVER run root `lake build` and `lake -d IxCCAiur build` concurrently.** They share `.lake` subpackages and concurrent runs cause transient `.olean` read corruption. Always serialize root vs `IxCCAiur` builds (e.g., via `flock /tmp/ix-lake.lock`).
2. **During Stage 2:**
   - Do **NOT** touch `MultiStark/*` from two workers at once — Packet 2B owns ALL `MultiStark/*` changes in **one single pass**, so `MultiStark` and downstream `Refine/*` rebuild **ONCE**, and keys rotate **ONCE**.
   - Workers build ONLY their targeted modules (never blanket `lake build ix` inside every worker).
   - Once Packets 2A, 2B, 2C finish and pass audit, run **ONE** sequential build (`lake build --wfail MultiStark Ix.Cert.Aggr.Shapes ...`, then `lake -d IxCCAiur build IxCCAiur.IxVM.PartitionGlue IxCCAiur.IxVM.Schedule ixcc-aiur`) to freeze every Stage 2 `.olean` before launching Stage 3 `lane`s!
3. **During Stage 3 (use `lane` at full parallelism!):**
   - ZERO files in `IxCK/`, `IxCC/`, `Ix/Cert/MultiStark/`, `MultiStark/`, or `IxCCAiur/IxCCAiur/IxVM/` are modified during Stage 3.
   - Fan out **5 independent `lane` workers simultaneously** (Lanes 3A–3E above) — each lane inherits the warm, frozen Stage 2 `.olean`s and proves its leaf theorems in complete isolation!
4. **Zero-Cheating & Axiom-Fence Contract (Every Packet & Final Commit):**
   - Zero `sorry`, `admit`, custom `axiom`, `native_decide`, `bv_decide`, `unsafe`, `implemented_by`, `#[ignore]`, or Lean compiler warnings (`--wfail` on root targets; zero warnings in edited `IxCC`/`IxCCAiur` files).
   - Every `#guard_msgs in #print axioms` fence strictly `⊆ [propext, Classical.choice, Quot.sound]`; never weaken or remove an existing fence.
   - Zero new `A`/`O`/`Q` entries across all 10 closure manifests (`Tests/Fixtures/*-closure-manifest.txt`).
   - Run an independent red-team / auditor pass before committing Stage 2 and before final push.

---

## 3. Stage 2 — Exact Packet Briefs (3 File-Disjoint Packets)

### Packet 2A — `w18-move1-ixvm` (Move 1: `VerifiedPartition → PartitionOrderedCoherent` + P0 F51, P0 F52-Ch7, P0 F57, P0 F60-ClaimVerify, F42, F43-Binding, F44)

- **Exclusive File Ownership:**
  - `IxCCAiur/IxCCAiur/IxVM/IxonWire.lean`
  - `IxCCAiur/IxCCAiur/IxVM/ClaimVerify.lean`
  - `IxCCAiur/IxCCAiur/IxVM/PureVerify.lean`
  - `IxCCAiur/IxCCAiur/IxVM/ConditionalSound.lean`
  - `IxCCAiur/IxCCAiur/IxVM/PartitionGlue.lean`
  - `IxCCAiur/IxCCAiur/IxVM/Schedule.lean` (only if schedule metadata needs a new helper)
  - `IxCCAiur/IxCCAiur/IxVM/Soundness.lean` / `VerifySemantics.lean` / `WireLift.lean` (only as needed for Move 1 proofs)
  - **DO NOT touch** `IxCK/`, `MultiStark/`, `IxCCAiur/IxCCAiur/CertifiedBuild.lean`, or `Ix/Cli/`.

- **Exact Bugs & Formalization Requirements:**
  1. **P0 Finding 51 (Soundness Collapse #5 — Modeled `.muts` Inline-`.recr` Drop + `.containerRec` Smuggling):**
     - **Owned drop:** Reject `mutsHasRecr ms = true` on all modeled blocks (both `mutsIndcCount ≥ 2` and 1-inductive nested-modeled) in `loadModelAdviceCircuit` (`ClaimVerify.lean:8654-8752`), `loadModelAdvicePure` (`:11516-11609`), `loadModelAdviceStore` (`PureVerify.lean:443-540`), and `convertMutsIndBlock{Circuit,}` (`ClaimVerify.lean:4272-4320, 4428-4475`).
     - **Assumed blind trust:** Reject assumed `.rPrj idx blockAddr` targeting any modeled block (checked fail-closed via `blockIsModeledWithPreload*`) in `collectAssumedNode{Circuit,Store}` (`ClaimVerify.lean:9057-9089`, `PureVerify.lean:782-814`) and `buildAssumedInlineRecCis{Circuit,}` (`ClaimVerify.lean:5497-5581, 7788-7866`).
     - **`.containerRec` smuggling:** Reject `.containerRec` on any modeled `iblock` in `verifyOneModelWitness{Circuit,Pure,Store}` (`ClaimVerify.lean:9669-9702, 12333-12359`, `PureVerify.lean:1335-1368`).
  2. **P0 Finding 52 Defense-in-Depth (Unhashed Channel-7 Model Advice):**
     - In `loadModelAdvice*` (`ClaimVerify.lean:8654-8752, 8822-8830, 11516-11609`, `PureVerify.lean:443-542, 576-584`), restrict owned Channel-7 advice definitions (`model_*`, `iota_*`) so they cannot pull arbitrary `asmSet` constants outside `B`'s authenticated hash closure + pinned basis roles (primary DAG enforcement is in Packet 2B `Aggregation.lean`).
  3. **P0 Finding 57 (Soundness Collapse #8 — Unchecked `basisKindOfKey?` / `.quot` / `isQuotSoundKey` Substitution on Assumed Basis Blocks):**
     - In `buildAssumedMutsIndCis{Circuit,}` (`ClaimVerify.lean:5344-5355, 7642-7652`), `buildAssumedSingletonCis{Circuit,}` (`:6470-6475, 8031-8036`), and `collectAssumedNode{Circuit,Pure,Store}` (`:9015-9066, 9161-9170, 11809-11815`; `PureVerify.lean:886-895`):
       - NEVER blindly return `some bKind.declsA` or `some BasisKind.quotK.declsA`!
       - Enforce exact `basisPinHitFO` / `quotPinHitFO` (verifying the actual assumed constant block matches the canonical basis/quotient declaration structure & role pin) — reject non-canonical assumed basis/quotient blocks (e.g. `FakeEq` rebound to `Role.eq=8, eqRefl=9, eqRec=10`).
  4. **P0 Finding 60 (`ClaimVerify.lean` `natOps` & `primEnableForPlan` sites):**
     - Thread `natOps : Bool` (disabled when `!prim.natAssumed` and assumed tries contain any `Nat` op role `41..55`) into ALL bare `mkFinalEnvAt0`/`checkNativeFast`/`checkModeledFO` sites in `ClaimVerify.lean` (`:4785, 4881, 4933, 5875, 5881, 5884, 6953`, AND `planDeclCisFinal` at `:7061-7063`!).
     - In `primEnableForPlan` (`ClaimVerify.lean:7462-7468`), set `natAssumed := allowNativePrims` so `Binding`-backed validators `4`/`11` keep native `Nat` ops enabled on assumed genuine `Nat` ops while `validator = 3`/`10` stay fail-closed!
  5. **Finding 42 (P1 — Cross-Shard `WBinderBlock` `.never`-Poisoning):**
     - Locations: `IxonWire.lean:5036, 5047, 5060`, `ClaimVerify.lean:4405, 4421, 4556, 4572, 4737-4743, 4776-4787, 7122-7330`.
     - Never allow `annotateFinal ... false 0` to silently heal a `WBinderBlock`-supplied `.okPre` expression containing forged `.never`! Either keep per-slot/per-decl `preAnnotated` (never downgraded by sibling slots, other decls in `buildDeclsFromLoaded*`, `tryProjRewriteDefn*`, or `effPreForDecls`), OR enforce that any `WConstant` with non-empty `c.binders` verifies every `.okPre` slot directly under `preAnnotated = true`.
  6. **Finding 43 (`IxCCAiur` `Binding` Verifiers & Planner):**
     - Locations: `ClaimVerify.lean:6986-7079` (`planDeclCisFinal`), `:10178-10212` (`roleEqnsSpec?`), `:10573-10579` (`checkBindingRoleShapesFO`), `:10631-10684` (`roleBindingKindOkCircuit`), `:11288-11339` (`verifyBindingCircuit`), `PureVerify.lean:1837-1885` (`verifyBindingStore`).
     - Gate `planDeclCisFinal` with `IxCK`'s new `declAnchorOkFO` (from Stage 1!).
     - In `checkBindingRoleShapesFO`, `roleBindingKindOk*`, and `verifyBindingStore`: enforce `propext`/`Classical.choice` (`56, 57`) are `.axiomInfo` matching `stdAxiomOkIdx`; enforce `sorryAx` (`58`) and compiler-trust roles `103..107` are never installed (`finalFind? = none`) and bound as `.axio`/`.opaq` matching `installAnchorPin?`; enforce `True` (`18`), `True.intro` (`19`), `And` (`20`), `And.intro` (`21`), `And.rec` (`22`), `Bool.rec` (`7`) match their exact `Role.spec` shapes/pins.
  7. **Finding 44 (Gaps 2–4 — Owned-vs-Assumed Native Inductive & Recursor Normalization):**
     - Locations: `ClaimVerify.lean:5128-5207, 5380-5489, 5558-5580, 7579-7783` vs `IxCK/Kernel/Checker/NativeFast.lean` (Stage 1 already exposed all `NativeFast` helpers and generalized `ConstCoherent` via `ProjTable.canonNonPropGuards` + `k2c_projInfo_nonProp_guards_coherent`!).
     - Normalize assumed native inductive types (`checkSumTeleFast` / `normCtorValFast`) and canonicalize assumed native recursors (`structRecTyRFast` / `structRecRhsRFast`) in `buildAssumedMutsIndCis*` / `buildAssumed{Inline,Standalone}RecCis*` (fast-pathing canonical Lean-emitted blocks so circuit size stays lean while closing `def`-aliased blocks!).
  8. **MOVE 1 HEADLINE THEOREM (`PartitionGlue.lean`):**
     - **Discharge `PartitionOrderedCoherent` from `VerifiedPartition`!** Eliminate `PartitionOrderedCoherent` as an external unproved assumption in `IxCCAiur/IxCCAiur/IxVM/PartitionGlue.lean` (using Stage 1's `EnvExtCoherent` / `k2c_projInfo_nonProp_guards_coherent` + the fixes above for F42/F43/F44/F51/F52/F57/F60), AND add positive coherence `#guard`/theorem witnesses on real non-`Prop` structures (`Prod`, `def`-aliased inductive) + negative `#guard` controls for F42, F43-Binding, F51, F57!

- **Build & Verification:**
  - `lake -d IxCCAiur build IxCCAiur.IxVM.IxonWire IxCCAiur.IxVM.ClaimVerify IxCCAiur.IxVM.PureVerify IxCCAiur.IxVM.ConditionalSound IxCCAiur.IxVM.PartitionGlue IxCCAiur.IxVM.Schedule`
  - **IMPORTANT:** Check `IxCCAiur.IxVM.verify` still compiles cleanly with `ixcc-aiur --preset ixvm --certified-build` (all certified checks `true`, `ArtifactValid = true`, `staticHfuelParametric = true`, `groupedCallDepthCap = true`, `circs ≤ 910`)!

---

### Packet 2B — `w18-move2-circuits` (Single Coordinated `MultiStark` Pass: P0 F52-DAG + P0 F55/F57 `aggr_cross_binding` + F31/F34/F35/F38/F33/F46/F61-V2)

- **Exclusive File Ownership:**
  - `MultiStark/MultiStark/Modules/SystemDeserialize.lean`
  - `MultiStark/MultiStark/Modules/Pcs.lean`
  - `MultiStark/MultiStark/Modules/PcsMultiArity.lean`
  - `MultiStark/MultiStark/Modules/StarkVerifier.lean`
  - `MultiStark/MultiStark/Modules/StarkVerifierOuterHop.lean`
  - `MultiStark/MultiStark/Modules/FixedIxvmKey.lean`
  - `MultiStark/MultiStark/Modules/Aggregation.lean`
  - `MultiStark/MultiStark/BN/{KzgDeserialize,KzgPackedDeserialize,KzgPackedTerminal}.lean`
  - `MultiStark/MultiStark/BLS/{KzgDeserialize,KzgPackedDeserialize,KzgPackedTerminal}.lean`
  - `IxCCAiur/Compression/KzgWire.lean` (F33 pure-Lean `readPackedCircuits`)
  - `Ix/Aggr/Verification.lean`, `Ix/Cert/Aggr/{Shapes,CompiledLeaf,EndToEnd,HashAcyclicity}.lean`
  - `Ix/Cli/ClaimPolicy.lean`, `Ix/Cli/BatchVerifier.lean` (re-enable recursive `--qrom64` once in-circuit `log_degree` caps land, or keep aligned with in-circuit caps!)
  - `crates/stark-verifier/src/aggregation/` (including `envelope/eval_discharge.rs` & DAG-ordered pair/structural/cross-binding advice!)
  - `Tests/Ix/ClaimPolicy.lean`
  - **DO NOT touch** `IxCCAiur/IxVM/*`, `IxCCAiur/Compression/Refine/*` (Stage 3!), or `Ix/Cli/FormalAiur.lean`.

- **Exact Bugs & Requirements (ALL landed in ONE coordinated `MultiStark` pass!):**
  1. **P0 Finding 52 Primary Fix — Unidirectional DAG-Ordered Shard Discharge (`Aggregation.lean` + Rust prover + `Ix/Aggr/Verification.lean` + `Ix/Cert/Aggr/{Shapes,HashAcyclicity}.lean`):**
     - In `MultiStark/MultiStark/Modules/Aggregation.lean:404-505, 742-819` (`aggr_assert_difference`, `aggr_discharge_choice`, `aggr_assert_structural_difference`, `aggr_pair`, `aggr_pair_structural`):
       - Forbid discharging `left_assumptions` from `right_subjects`! Only `right_assumptions` may be discharged against `left_subjects` (`out_assumptions = left_assumptions ∪ (right_assumptions \ left_subjects)`), directly enforcing `PartitionGlue.TopoShardOrdered` / `ClosedShardPartition.dagClosed` in-circuit!
     - Update the Rust aggregation prover (`crates/stark-verifier/src/aggregation/`) to emit DAG-ordered pairs (left = earlier dependency shard, right = dependent shard) and update `Ix/Aggr/Verification.lean` (`JoinRel`), `Ix/Cert/Aggr/Shapes.lean`, and retire/replace `HashAcyclicity.lean`'s false `hDepEq` with direct DAG well-foundedness!
  2. **P0 Finding 55 & P0 Finding 57 (`aggr_cross_binding` Closed-`asm` Enforcement):**
     - In `MultiStark/MultiStark/Modules/Aggregation.lean:854-964` (`aggr_cross_binding`): enforce `left_asm = None ∧ right_asm = None ∧ output_asm = None` (matching honest `Ix/Aggr/CatalogPlan.lean:97-100` — NEVER discharge assumptions across two different role tables `RT_L ≠ RT_R` under 13-role `literalClass`!). Update `Ix/Aggr/Verification.lean`, `Ix/Cert/Aggr/Shapes.lean`, and Rust `aggr_cross_binding` prover.
  3. **Finding 46 (P1 — Shape 18 Mode 2 `@Eq` Smuggling into Validator `12`/`13` `LinkedClaim`):**
     - In `MultiStark/MultiStark/Modules/Aggregation.lean:1652-1681, 1988-2026` + `crates/stark-verifier/src/aggregation/envelope/eval_discharge.rs:41-49, 113-130` + `Ix/Aggr/Verification.lean` + `Ix/Cert/Aggr/Shapes.lean` + `Ix/Cli/ClaimPolicy.lean`:
       - Segregate Mode 2 (`@Eq` equality reflection) from Mode 3a validator `12`/`13` (`LinkedClaim`) so Mode 2 can NEVER be laundered past `--allow-eval-claim` into validator `12`/`13` (forbid Mode 2 on `12`/`13` and forbid Mode 3a from Mode-2-tainted eval claims, OR route mixed Mode 2+3a to dedicated validators gated on BOTH `--allow-linked-circuit` AND `--allow-eval-claim` with honest `theorem: none`).
  4. **Finding 35 + Finding 31/34/40/58/59/61-V2 (In-Circuit `SystemDeserialize` + `Pcs*` + `StarkVerifier*` + `FixedIxvmKey` Parity with Move 2 `AdmissionSpec`):**
     - `SystemDeserialize.lean`:
       - Vector A: `node_not_plain` rejects BOTH `Var(2, _, _)` AND `Public(_)` in `zeros` (and `z < plainPrefixLen`), matching Stage 1 `AdmissionSpec`/`StarkKey`!
       - Vector D: enforce `raw > 0xFFFF` on `ConstBig`, `idx < 12` on `Public`, `idx < pw/mw/s2w` on `Var`, `preprocessed_height ≤ 2^(32 - log_blowup)` (`heightOk`).
       - Vector E: enforce `5 * zetaBound ≤ ROUND_BUDGET` (`pinningOk`).
     - `Pcs.lean:963-977` & `PcsMultiArity.lean:1085-1099`:
       - Vector B: enforce `k_col + k_open ≤ 32`!
     - `StarkVerifier.lean`, `StarkVerifierOuterHop.lean`, `FixedIxvmKey.lean`:
       - Vector C (`preambleCoveredOk`): accumulate actual `total_claims = sum(h.claims.length)` into `items` and compute `eff_len = max(message_len_max(circuits, 3), max_claim_len(headers))` for both `assert_row_budget` and `assert_unpinned_shards`.
       - Sync `lookup_memseg_width`, `circuit_has_unsegmented_rom`, `system_has_forbidden_memseg`, and `circuit_row_weights` to Stage 1's `AdmissionSpec` (canonical `<ROM:w>` check with `ph == 0`, `lookups.len == k + 2`, exact paired `MEMSEG` push/pull + AIR `zeros`, unconditional forbidden `MEMSEG = 16` rejection, fail-closed dynamic channel tags, `rowSendSum ≤ 2^24` / overflow weight, no `ph != 0` bypass, `Sub(0, Var)` parity)!
  5. **Finding 38 (In-Circuit `--qrom64` Trace Caps — Optional/Recommended):**
     - Enforce `log_degree ≤ 23` in `StarkVerifier`/`FixedIxvmKey` (or commit `max_log_deg` / `qrom64_ok` bit in the aggregation/outer-hop statement checked by `BatchVerifier.lean` under `--qrom64`) so recursive `IXAGGR2` / `IXSTARK6` proofs can satisfy `64.0b` QROM honestly; if kept fail-closed on recursive proofs in `BatchVerifier.lean` (already landed in Stage 1!), document clearly.
  6. **Finding 33 (Lean/In-Circuit KZG Admission):**
     - Reject `generator == INFINITY` in `MultiStark/MultiStark/{BN,BLS}/{KzgDeserialize,KzgPackedDeserialize,KzgPackedTerminal}.lean`.
     - Enforce `seedBindsPackedKey` in runtime in-circuit `{BN,BLS}/KzgPackedDeserialize::key`.
     - Add full circuit DAG admission checks (`m1`/`m7` degree recomputation, `lookupsPlainOk`, `constraintsPlainOk`, `quotient_fits` with `IsTransition` deg 0, `main_width > 0`) to `IxCCAiur/Compression/KzgWire.lean::readPackedCircuits` and `{BN,BLS}/{KzgDeserialize,KzgPackedTerminal::parseKey}`.

- **Build & Verification:**
  - `lake build --wfail MultiStark Ix.Cert.Aggr.Shapes Ix.Cert.Aggr.CompiledLeaf Ix.Cert.Aggr.EndToEnd Ix.Cli.ClaimPolicy`
  - `cargo test --release --locked --offline -p stark-verifier --lib -p ix-prover`
  - `lake -d IxCCAiur build IxCCAiur.Compression.KzgWire IxCCAiur.Compression.KzgPairingSpec`

---

### Packet 2C — `w18-f47-certbuild` (Finding 47 Certified-Build Content-Addressed Auth + F40/F59-V4 `FormalAiur`/`pin.rs` Dedup)

- **Exclusive File Ownership:**
  - `IxCCAiur/IxCCAiur/CertifiedBuild.lean`
  - `IxCCAiur/IxCCAiur/Main.lean`
  - `IxCCAiur/IxCCAiur/Driver.lean` (only if pin emission needs fields)
  - `Ix/Cli/FormalAiur.lean`
  - `crates/ixvm/src/pin.rs`
  - `Tests/Ix/FormalEntryPin.lean`
  - **DO NOT touch** `IxCCAiur/IxVM/*`, `MultiStark/*`, or `Ix/Cert/MultiStark/*`.

- **Exact Bugs & Requirements:**
  1. **Finding 47 (P1 — Unauthenticated `.ixe` §4/§5 Name Metadata Spoofing in `ixcc-aiur --certified-build`):**
     - Locations: `CertifiedBuild.lean:1836-1921, 2101-2299, 2755-2825, 3237-3260, 3439-3591`, `Main.lean:189-223, 607-610, 1062-1159, 1306-1504`, `FormalAiur.lean:281-431, 658-704`, `crates/ixvm/src/pin.rs:370-595`.
     - Authenticate the 22/23 audited intrinsic bindings and the `IxCCAiur.IxVM.verify` root by **canonical content-addressed Ixon constant hash** (pinned in compiled-in Lean constants / `tools/ixvm-c.certified-bindings.json` + `--expected-root-address` — NEVER trusting unauthenticated `.ixe` §4/§5 `extractNamedMap` names as a security boundary!).
     - Parse, surface, and enforce `root_address`, `certified_bindings_allowlist_count`, and `certified_bindings_allowlist_blake3` in BOTH `Ix/Cli/FormalAiur.lean` (`parseCompiledIxvmPinJson` / `checkCompiledIxvmPinBytes`) and `crates/ixvm/src/pin.rs` (`check_pin_bytes_with_policy`), pinning the canonical `ixvm-c` allowlist digest (`426e819c...` from `tools/ixvm-c.certified-bindings.json`) and root address!
     - Add negative regression tests rejecting: (a) wrong-bodied `evilAdd` tagged `"Ix.Kernel.primIntAdd"` in §4/§5, (b) trivial `acceptAll` tagged `"IxCCAiur.IxVM.verify"` in §4/§5, (c) tampered `root_address` or `certified_bindings_allowlist_blake3` in `.pin.json` (both Lean `FormalEntryPin.lean` and Rust `pin.rs`).
  2. **Finding 40 + Finding 59 Vector 4 (Stale `circuit_row_weight` Clones in `FormalAiur.lean` & `pin.rs`):**
     - Delete the stale local `sysCircuitMemsegWidth?` / `sysCircuitRomWidthFull?` / `sysIsCallPullLookup` / `sysCircuitRowWeightFull` at `Ix/Cli/FormalAiur.lean:1873-1951` and delegate directly to Stage 1's `Ix.Cert.MultiStark.AdmissionSpec.circuitRowWeight`!
     - Delete the stale local `circuit_rom_width` / `circuit_row_weight` at `crates/ixvm/src/pin.rs:793-910` and delegate directly to Stage 1's `aiur::trace::stark::batch::circuit_row_weight`!

- **Build & Verification:**
  - `cargo test --release --locked --offline -p ixvm --features stark`
  - `lake build --wfail Ix.Cli.FormalAiur IxTests && HOME=/tmp .lake/build/bin/IxTests formal-entry-pin claim-policy`
  - `lake -d IxCCAiur build IxCCAiur.CertifiedBuild ixcc-aiur`

---

### Stage 2 Freeze Barrier & Single Key Rotation (MANDATORY BEFORE STAGE 3!)

Once Packets 2A, 2B, 2C all pass independent audit:
1. Run ONE sequential root build (`lake build --wfail MultiStark ix-compile formal-keys key-parity IxTests`), then ONE `IxCCAiur` build (`lake -d IxCCAiur build IxCCAiur.IxVM.Schedule IxCCAiur.IxVM.PartitionGlue ixcc-aiur`).
2. **Single Wave 18 Key Rotation:**
   ```bash
   set -euo pipefail
   tmp=$(mktemp -d)
   trap 'rm -rf "$tmp"' EXIT
   ixcc_lean_path=$(lake -d IxCCAiur env printenv LEAN_PATH)
   root_lean_path=$(lake env printenv LEAN_PATH)
   LEAN_PATH="${ixcc_lean_path}:${root_lean_path}" .lake/build/bin/ix-compile --no-build \
     IxCCAiur/IxCCAiur/IxVM/Schedule.lean \
     --consts IxCCAiur.IxVM.verify \
     --equations --word-equations \
     --out "$tmp/pureVerify.ixe" \
     --equations-out "$tmp/pureVerify.eq.json"
   mkdir -p .lake/aiur
   lake -d IxCCAiur env IxCCAiur/.lake/build/bin/ixcc-aiur \
     "$tmp/pureVerify.ixe" --equations "$tmp/pureVerify.eq.json" \
     --preset ixvm --certified-build \
     --certified-bindings-allowlist "$PWD/tools/ixvm-c.certified-bindings.json" \
     --root IxCCAiur.IxVM.verify \
     -o .lake/aiur/ixvm-c.ixa
   pkg=$(python3 -c 'import json; print(json.load(open(".lake/aiur/ixvm-c.ixa.pin.json"))["package_blake3"])')
   cp .lake/aiur/ixvm-c.ixa ".lake/aiur/ixvm-c-${pkg}.ixa"
   cp .lake/aiur/ixvm-c.ixa.pin.json ".lake/aiur/ixvm-c-${pkg}.ixa.pin.json"
   cp .lake/aiur/ixvm-c.ixa.pin.json tools/ixvm-c.pin.json
   cargo run --release --locked --offline -p aiur --features stark --example artifact_statistics -- .lake/aiur/ixvm-c.ixa 23 > Tests/Fixtures/fri-security/ixvm-c-2p23.json
   IX_IXVM_COMPILED_ARTIFACT="$PWD/.lake/aiur/ixvm-c.ixa" IX_REQUIRE_IXVM_C_PARITY=1 \
     lake env lean --run Scripts/CheckFormalKeys.lean --update
   lake env lean --run Scripts/CheckFormal.lean --self-test
   ```
   *(Remember: keep `tools/ixvm-c.pin.json` byte-identical to raw `ixcc-aiur` output — do NOT hand-stamp `vk_blake3`, because `FormalAiur.lean`'s `loadEmbeddedCompiledIxvmPin` binds `cp.key` via `ixvm-c` + `ixvm-c-pin` while keeping CI `ensure-ixvm-c` / `formal-codegen` byte-identical!)*
3. Verify `IxCCAiur.Compression.Refine.AggrTreePinned` (`pinnedAggregateDigest` / `AggregateProgramAstPinned`) is updated to Packet 2B's new `MultiStark::ix_aggr` digest before fanning out Stage 3 `lane`s!

---

## 4. Stage 3 — Parallel `lane` Theorem-Proving Fan-Out (ZERO Upstream Churn!)

With ALL Stage 1 & Stage 2 `.olean`s completely frozen, spin up **5 isolated `lane` workers in parallel**:

### Lane 3A — `Refine/SysDes/*` + `Refine/StarkVerifier/*` Sync
- **Owns:** `IxCCAiur/Compression/Refine/SysDes/*`, `IxCCAiur/Compression/Refine/StarkVerifier/*`, `IxCCAiur/Compression/WireBridge/*`.
- **Goal:** Sync all `SysDes` & `StarkVerifier` refinement proofs and `WireBridge` acceptance bridges to Packet 2B's updated `SystemDeserialize`, `Pcs`, `StarkVerifier`, and `FixedIxvmKey` circuits, proving the in-circuit validators refine Stage 1's `AdmissionSpec.KeyAdmitted` / `PreambleAdmitted`!

### Lane 3B — `Refine/Outer/*` + `Refine/Aggr/*` + `Refine/Range/*` Sync
- **Owns:** `IxCCAiur/Compression/Refine/Outer/*`, `IxCCAiur/Compression/Refine/Aggr/*`, `IxCCAiur/Compression/Refine/Range/*`, `IxCCAiur/Compression/Refine/AggrTreePinned.lean`, `IxCCAiur/Compression/{AggregatePure,AggregateSpec,CompressWrapPure,CompressWrapSpec}.lean`.
- **Goal:** Sync `StarkShrinkNarrow*`, `Aggr/*`, `AggrTreePinned`, and `AggregatePure`/`AggregateSpec` to Packet 2B's DAG-ordered `Aggregation.lean` (P0 F52), closed-`asm` `aggr_cross_binding` (P0 F55/F57), segregated Mode-2/3a (F46), and updated `StarkVerifierOuterHop`/`PcsMultiArity`!

### Lane 3C — Finding 48 (`CompiledIxVMAggrE2E` & `CompiledIxVMDlcWitness`)
- **Owns:** `IxCCAiur/Compression/Refine/H3/CompiledIxVMAggrE2E.lean`, `IxCCAiur/Compression/Refine/H3/CompiledIxVMDlcWitness.lean`.
- **Goal:**
  - Eliminate ALL disconnected `∨ False` disjuncts in `PcdDynamicLinkVSetFails` (`:3427-3493`), `PcdLinkedCheckEnvVSetFails` (`:3519-3578`), and `PcdFibDlcVSetFails` / `FrontendPcdFibDlcVSetFails` (`CompiledIxVMDlcWitness.lean:905-987`).
  - Eliminate unlinked universal `t : PinnedAcceptedAggrTree` quantifiers in `PcdCatalogVSetFails` (`:3285-3397`) and `PcdCompiledLeafShardedTopoFails` (`:3075-3200`) — extract a concrete `PinnedAcceptedAggrTree` / `Derivation19` directly from the adversary's verified root `n₀` and extracted child tree `ch`, tying `t`'s root statement to `n₀.2.1` and leaves to `nodeAt ch l n₀ p`.

### Lane 3D — Finding 49 (`CompiledIxVMOuterExtract`)
- **Owns:** `IxCCAiur/Compression/Refine/H3/CompiledIxVMOuterExtract.lean`.
- **Goal:**
  - Bind ALL dead parameters across Sections 3 & 4 (`:1614, 1759, 1889-1890, 2479, 2749-2942`): bind `hops 0 .. hops (m - 1)` to `pins 0 .. pins (m - 1)`, bind `kA` to `progA` & `(pins 0).innerVkDigest` / `keyChecksPinnedImported`, and bind `vkV = encodeKey kV` in `hprog`.
  - Strengthen `OuterExtractedInnerFails` (`:875-886`) and `MultiHopExtractedChainValid` (`:1168-1195`) to preserve BOTH `Valid l (.inner rootInner)` AND `IsAggrNode kA kV rootInner` (binding `rootInner.1 = encodeKey kA`, blocking `AggrWitnessedRelFor`'s vacuous `¬ IsAggrNode` disjunct!), and compose with Lane 3C's root-linked `AggrTree` extraction.

### Lane 3E — Move 3: Findings 53, 54, 56 + Mandatory Wire-Grounded `Nonempty` Witness CI Gate
- **Owns:**
  - `IxCCAiur/IxCCAiur/CertifiedBindings23.lean`
  - `IxCCAiur/IxCCAiur/IxVM/CompiledDriverBridge.lean`
  - `IxCCAiur/IxCCAiur/IxVM/CompiledVerifyBridge.lean`
  - `IxCCAiur/IxCCAiur/IxVM/CompiledEndToEnd.lean`
  - `IxCCAiur/IxCCAiur/Sq8ConcreteArtifactWitness.lean`
  - `IxCCAiur/IxCCAiur/Sq8IxVMCert.lean`
  - `IxCCAiur/IxCCAiur/Translate/PureVerifyBridge.lean`
  - `IxCCAiur/Compression/Refine/H3/{CompiledIxVMShippedOuterQrom,CompiledIxVMFullQrom,CompiledIxVMOuterQrom,CompiledIxVMQrom,CompiledIxVM128,CompiledIxVMOuterE2E,ShippedCompressWrapMultiHopE2E,CompressWrapMultiHopE2E,ConstructiveMultiHopE2E,ConstructiveMultiHopAllShapesE2E,FrontendMultiHopE2E,FrontendOuterE2E,FrontendTiling2E2E,CompiledIxVMDlcOuterE2E}.lean` (updating `hBindFids` & unfused `constFold`/`DeadJpErase` hypotheses)
  - New/updated CI witness gate script (e.g. `Scripts/CheckNonVacuityWitnesses.lean` wired into `Scripts/CheckFormal.lean`!).
- **Goal:**
  1. **Finding 54 (P1 — `hBindFids` 22 vs 23 Vacuity):** Generalize `CertifiedBindings23Cert` so `bBlake3Hash` is optional / list-or-subset based (`∀ fid ∈ l.boundFunIds, ∃ chip, ...`) instead of hardcoded 23-element ordered-list equality `c.bindings23.map Prod.fst = l.boundFunIds`, matching the actual 22 shipped bindings in `tools/ixvm-c.certified-bindings.json`!
  2. **Findings 53 & 56 (P1 — Shipped `ixvm-c` `(inlineFuse=false, constFold=true, deadJpErase=true, ptr_slope=1)` Uncovered):**
     - Route all unfused headline capstones through `certifiedIxVMLinkedBelow_of_driverCertifiedOpt` (with parameterized `constFold : Bool`, `deadJpEraseEnabled := true`, and `constFold` passed to `checkStaticHfuelParametric` for `+1024` `constFoldFuelSlack`).
     - Generalize `Sq8ConcreteArtifactWitness.lean` & `Sq8IxVMCert.lean` from `hPtrZero` to live parametric `(ptrSlope, ptrSlack, romDepth, romDepthPerRow)`, and refresh `Translate.s6PureVerifyCertManifest` to match the freshly rotated live `tools/ixvm-c.pin.json` & `tools/formal-aiur.keys` (`ixvm-c`, NOT handwritten `ixvm`!).
  3. **Move 3 — Mandatory Wire-Grounded `Nonempty` Inhabitation Witness Gate in CI:**
     - Add kernel-checked `Nonempty` inhabitation witness theorems for every headline capstone family in the closure manifests (instantiating real shipped `tools/ixvm-c.pin.json`, `tools/ixvm-c.certified-bindings.json`, and `tools/formal-aiur.keys` values, verifying every theorem parameter binds the actual root statement with zero dead params / zero `∨ False` disjuncts!).
     - Wire an automated check into `Scripts/CheckFormal.lean` (`--self-test`) verifying the witness module matches live `tools/ixvm-c.pin.json` & `tools/formal-aiur.keys` so future drift fails CI immediately!

---

## 5. Final Wave 18 Verification & Push Checklist

Run these **sequentially** (never root `lake` + `IxCCAiur` `lake` concurrently!):

1. **All 9 Rust crate suites:**
   ```bash
   cargo test --release --locked --offline -p ixvm --features stark
   cargo test --release --locked --offline -p stark-key -p stark-shrinker --lib
   cargo test --release --locked --offline -p aiur --features stark --lib
   cargo test --release --locked --offline -p ix-prover -p ix-ffi -p stark-verifier --lib
   cargo test --release --locked --offline -p ixon --lib
   cargo test --release --locked --offline -p ix-proof-compression --lib
   ```
2. **Refresh impacted root closure manifests (4–6) & verify `ZERO_NEW_AOQ`:**
   ```bash
   IX_STATEMENT_CLOSURE_MANIFEST_WRITE="$PWD/Tests/Fixtures/statement-closure-manifest.txt" \
   IX_SECURITY128_CLOSURE_MANIFEST_WRITE="$PWD/Tests/Fixtures/security-128-closure-manifest.txt" \
   IX_AIUR_COMPRESSION_CLOSURE_MANIFEST_WRITE="$PWD/Tests/Fixtures/aiur-compression-closure-manifest.txt" \
   IX_RELEASE05_CLOSURE_MANIFEST_WRITE="$PWD/Tests/Fixtures/release-05-closure-manifest.txt" \
   lake build Ix.Cert.StatementClosureManifest Ix.Cert.Security128ClosureManifest Ix.Cert.AiurCompressionClosureManifest Ix.Cert.Release05.ClosureManifest || true
   # (Also check Ix.Cert.ClosureManifest and IxCK.Kernel.Admission.ClosureManifest; update pinnedDigest if changed.)
   git diff Tests/Fixtures/*closure-manifest*.txt | grep -E "^\+[AOQ] " || echo "ZERO_NEW_AOQ"
   # Update pinnedDigest in the corresponding *ClosureManifest.lean files, then:
   lake build --wfail Ix.Cert.ClosureManifest IxCK.Kernel.Admission.ClosureManifest \
     Ix.Cert.StatementClosureManifest Ix.Cert.Security128ClosureManifest \
     Ix.Cert.AiurCompressionClosureManifest Ix.Cert.Release05.ClosureManifest ix IxTests
   HOME=/tmp .lake/build/bin/IxTests claim-policy formal-entry-pin key-check-cache pure-verify-cli cli-surface
   ```
3. **Refresh the 3 `IxCCAiur` closure manifests & verify `ZERO_NEW_AOQ`:**
   ```bash
   IXVM_C_CLOSURE_MANIFEST_WRITE="$PWD/Tests/Fixtures/ixvm-c-closure-manifest.txt" \
   IX_PIPELINE_CLOSURE_MANIFEST_WRITE="$PWD/Tests/Fixtures/pipeline-closure-manifest.txt" \
   IX_COMPILED_IXVM_E2E_CLOSURE_MANIFEST_WRITE="$PWD/Tests/Fixtures/compiled-ixvm-e2e-closure-manifest.txt" \
   lake -d IxCCAiur build IxCCAiur.ClosureManifest IxCCAiur.Compression.PipelineClosureManifest IxCCAiur.Compression.Refine.H3.CompiledIxVMClosureManifest || true
   git diff Tests/Fixtures/*closure-manifest*.txt | grep -E "^\+[AOQ] " || echo "ZERO_NEW_AOQ"
   # Update pinnedDigest in the 3 IxCCAiur *ClosureManifest.lean files, then:
   lake -d IxCCAiur build IxCCAiur.ClosureManifest IxCCAiur.Compression.PipelineClosureManifest IxCCAiur.Compression.Refine.H3.CompiledIxVMClosureManifest
   ```
4. **All CI & Hygiene Gates:**
   ```bash
   lake env lean --run Scripts/CheckTcbDisjointness.lean
   lake env lean --run Scripts/SourceHygiene.lean
   lake env lean --run Scripts/CheckVerifierLinkage.lean --self-test
   lake env lean --run Scripts/CheckFormal.lean --self-test
   lake env lean --run Scripts/CheckCiFilters.lean
   IX_IXVM_COMPILED_ARTIFACT="$PWD/.lake/aiur/ixvm-c.ixa" IX_REQUIRE_IXVM_C_PARITY=1 \
     lake env lean --run Scripts/CheckFormalKeys.lean --check
   (cd IxCC && lake exe check-trusted-externs && lake exe check-trusted-externs --hygiene)
   ```
5. **Final Cleanup & Push:**
   - Run an independent red-team + zero-cheating holistic audit on `origin/jcb/ixcc..HEAD`.
   - Delete `docs/wave18-handoff.md`.
   - Commit cleanly and push ONLY to `origin/ap/ixcc`.
