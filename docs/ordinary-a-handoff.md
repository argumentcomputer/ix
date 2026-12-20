# IxVM-A Channel-7 Removal & Model-Free Unification (`w9-ordinary-a`) — Handoff Guide

## 1. Objective & Scope

This branch removes channel 7 (`read_payload`, `check_witnesses`, `FamilyAlias`, `.model` companions, and `HasModel`) from **IxVM-A** and unifies the refinement proof onto a single model-free invariant (`UniformEnvInv` / `Decl.UniformPrefixInv` over `Core.Ctx.stored` / `Core.Ctx.stagedOver`, with `claimedEnv env = env` everywhere).

### Hard Scope Guarantees (Preserved)
- **Untouched:** `IxCK/Kernel/Checker/BlockFastInds.lean`, `IxCK/Kernel/Verify/BlockFastInds.lean`, `IxCK/Kernel/Inductives/BlockInstallF.lean`, `IxCK/Kernel/Verify/Inductives/BlockInstallFEq.lean`, `IxCK/Kernel/Semantics/Inductives/DeclBlock.lean`, `IxVM-C` (`pass9`), and `IxVM_A/IxVM_A/ObsNames.lean`.
- **Rust perf cleanup already verified (491/491 Rust tests passing):** kept low-risk wins (`R5`, `R3`, `R2`, `R1` `peek_muts_first_tag`); reverted `R4` and `R1` `par_iter`. No circuit-level perf optimizations (`C1`–`C6`) are included.
- **Note on legacy files:** Legacy model-7 files (`FamilyAlias/*`, `Binding/Payload*`, `TwinFamily/*`, and old `Endpoint/ComposedResidual.lean` imports) still exist on disk and are expected not to build against the channel-7-free `IxVM_A` circuit until `Endpoint/ComposedResidual.lean`, `Endpoint/EvalSound.lean`, and `Endpoint/ConditionalShards.lean` are snapped onto `OrdinaryFinal.lean` (Section 6).

---

## 2. Circuit Soundness Fixes Landed in `IxVM_A`

`IxVM_A/IxVM_A/Source/KernelModeled.lean` was reduced from ~3,349 LoC to ~1,525 LoC (channel 7 / payload advice removed) and **five genuine missing soundness checks** caught by the formalization were patched. Current pinned program digest in `IxVM_A/IxVM_A/CompiledCert.lean:60`:

```
b7aaa93de66b50dd4d2a7451c2218b900bb1e787d2883f7ebe725cd6388eeb14
```

1. **`check_auxiliary_classes` (`KernelModeled.lean:1350-1356`):** added three missing auxiliary-container checks matching Lean 4 `inductive.cpp:293` and `IxCK` `nestInstType`/`targetMajorOf`:
   - `KernelCheck::former_is_tele(former_ty, np + ni) == 1`
   - `KernelCheck::expr_mentions_block(former, [block]) == 0`
   - `KernelLevels::level_equal(level, block_level) == 1`
2. **`check_modeled_pos_fields` (`KernelModeled.lean:520-528`):** added `non_ord` return bit on `check_modeled_pos_aug` and enforced `KernelSubst::expr_has_bvar_at(body, 0) == 0` (`structUsedLater = false`, matching `KernelCheck::check_positivity_fields:550`).
3. **`check_modeled_positivity` (`KernelModeled.lean:544`):** added `KernelCheck::list_any_mentions_block(ptypes, blocks) == 0` so leading parameter domains cannot smuggle block references past `check_uniform_occs`'s binder-depth counter (`piDomsOcc = false` unconditionally).
4. **`check_modeled_pos_aug` (`KernelModeled.lean:495-498`):** closed a **concrete closed-`False` exploit** (0 axioms, 0 `unsafe`):
   - **Exploit:** Given `inductive Box (X : Type 0) : Type 0 | mk : X → Box X` and `def Alias (X : Type 0) : Type 0 := Box (X → False)`, a mutual block `{T, U}` with `T.mk : Alias T → T` previously passed because `check_modeled_pos_aug` unfolded `Alias T` via `KernelWhnf::whnf` to `Box (T → False)` without checking `(Box, [T → False], []) ∈ classes`, while `occ_scan` used `collect_spine_zeta` (no delta unfolding) so `Box` was never added to `classes` and `check_auxiliary_classes` never checked `Box`'s constructor.
   - **Fix:** Both `check_modeled_positivity` and `check_auxiliary_ctors` pass `np` and `classes = reconstruct_flat(block, 0)` into `check_modeled_pos_fields` → `check_modeled_pos_aug`, which now asserts:
     ```
     let cparams = occ_params_lower(Lists::take(args, cnp), Lists::length(types) - np);
     assert_eq!(aux_entry_in(classes, caddr, cparams, us), 1, ...);
     ```
     (`check_family`, `block_elim`, `peers_agree`, `check_modeled_ctor_guards`, and `check_auxiliary_classes` signatures were kept unchanged to avoid unnecessary churn across `Obs` matches.)

---

## 3. Core, IxCK, and Model-Free Unification Landed

### `IxCK` (builds cleanly: `lake -d IxCK build --wfail`, 0 errors/warnings)
- `IxCK/Kernel/Model/Inductives/NativeLfp.lean:1491`: `private theorem nestOcc_mkAppN`.
- `IxCK/Kernel/Model/Cover.lean`, `ContSem.lean`, `NativeCover.lean`: added `ConstantVal.HasInstSort` guard on `LfpCover`/`ContCover` and exposed `NativeFamOk` (`declNativeBlockNoRecJ_cover_empty_reg`, `declNativeNoRecJ_alias_cover_empty_reg`), so all 3 native inductive routes preserve `LfpCover mp []` (`EnvModelUT`).
- Fuel/level-polymorphic `DeclBlockRunJ` (`*At` wrappers with `semanticEqLvl`, `rootFuel`, `seedFuel`), relational `BlockIndsRunJ`/`DeclCtorRunJ`/`BlockCtorsRunJ`, and `StoredRecsRun` in `DeclBlockRunJ`.

### `Core` (`IxVM_A_Refinement/Core/CallScope.lean`, `Core/ProjFire.lean`, `Core/Specs/Whnf.lean`, `Whnf/{Proj, Norm}.lean`, `Iota/Eta.lean`, `DefEq/Rescue.lean`)
- Added `c.allowedTop` and `ProjPermitted c.κ (iprjAddr (ixAddr b) (ZMod.val i))` to `ScopedLoadBase.projTablesAt` (matching `projTables`, with `ProjPermitted` threaded through `Specs.Whnf.red_proj` / `whnf_struct_core_proj`).
- Added `((∃ k cvR mI rP rl, c.env.find? k = some (.recInfo cvR mI rP [rl]) ∧ rl.eta = true ∧ rl.ctor = cv.name) ∨ FewInductives c.toCtx b)` to `ScopedLoadBase.ctorIndPerm` (discharged at its only two callers: `Iota/Eta.lean:418` and `DefEq/Rescue.lean:1113`).
  - **Note for 1-member nested blocks (`Tree | node : List Tree → Tree`):** On a 1-member nested block, `FewInductives` holds (`1 ≤ 1`), whereas `NotModeled` (`KernelModeled::block_is_modeled = 0`) is false. `DefEq/Rescue.lean:1121` already has `NotModeled` (`ev378`) in scope, so tightening the right disjunct of `ctorIndPerm` in `Core/CallScope.lean:471` from `FewInductives c.toCtx b` to `NotModeled c.toCtx b` (1-line change) allows `StagedOverLifts.stagedLoadsPerm_consBlockCtors` to discharge `Core.ScopedLoadFacts` directly for both mutual AND 1-member nested blocks.
- Together, these make `Core.Ctx.stored` → `Core.Ctx.stagedOver env₁ env` → `Core.Ctx.stagedOver env_ctors env` satisfy full `Core.ScopedLoadFacts` across modeled blocks with `allowed := fun _ => True` (eliminating the unsatisfiable `TableKeyed` / `ScopedCtx.unrestricted` `getCI` issue).

### Model-Free `Decl/` & `Ordinary/` Modules (0 `sorry`, 0 `admit`, standard axioms `[propext, Classical.choice, Quot.sound]`)
| Module | Purpose |
|---|---|
| `Decl/UniformFold.lean`, `Decl/UniformTwin.lean` | Model-free `UniformStoreInv`, `EnvModelUTReg`/`InvReg`, `UniformEtaExtra.etaStable` |
| `Decl/UniformNative.lean` | Preserves `UniformEnvInv` + `NativeCapsRegComplete` + `Reg` across all 3 native routes |
| `Decl/UniformPrefixInv.lean` | `UniformCoreCompanions` + `UniformPrefixInv` (`scopedCoreFacts`, `ctor_ind_stored`, `empty`, `cons_value`) |
| `Ordinary/OrdinaryOpCertObs.lean` | Channel-7-free `eqObs_of_validateRole` & `certObs_of_validateRole` |
| `Ordinary/OrdinaryPlainTyping.lean`, `OrdinaryPlainRoles.lean` | All 6 plain unit kinds, `otherBlock` refusal, `OrdinaryOpRoleStep`, `OrdinaryAxiomRoleStep`, `UniformPrefixInv` preservation |
| `Ordinary/OrdinaryGraphsClosure.lean` (~10.8k LoC, 19 axiom guards) | Unconditional closure of `CheckFamilyCallAt`, `WalkTop` + `minWalkSize` acyclicity, `OrdinaryTopBridgeFacts`, `OrdinaryGroupBridgeFacts`, `OrdinaryTwinSlotObsPerm`, `ordinaryTwinStep_uncond`, `ordinaryTwinStored_uncond` |
| `Ordinary/OrdinaryTopAssembly.lean` (~8.7k LoC, 6 axiom guards) | Full top-level binding + typing + composed assembly: proves `ordinary_circuitComposed_of_hooks : OrdinaryAssemblyHooks.{u} → IxVM.Consistency.CircuitComposed.{u}` (plus `ordinary_bindingSpecPrefix_of_hooks`, `ordinary_typingStepsPrefix_of_hooks`) |
| `Ordinary/StagedOverLifts.lean` (~6.9k LoC, 17 axiom guards) | `Core.Ctx.stored` / `Core.Ctx.stagedOver` lifts for `consBlockInds` and `consBlockCtors`, unconditional Stage 1 (`stage1_stagedOver_uncond`) & Stage 2 (`stage2_stagedOver_uncond`), and `uniformPrefixInv_of_ordinaryBlock` |
| `Ordinary/Stage3Unconditional.lean` (~4.2k LoC, 22 axiom guards) | `StagedKeying` (no `TableKeyed`), `stage3_uniformOccs_uncond` (eliminates `hdepBnd`/`hlvlsBnd`), observed-only `PosAugBridgeObs` + `obsWhnfPin` (fixes non-deterministic `Red` contradiction), `NoLetHeap`-free `posFieldOk_of_posAugTrace_obs`, `form ≠ 2` & `form = 2` `recSlots`, `bestSortInfPinTotal`/`bestSortSrtPinTotal` (eliminates `hsortUniq`), `stage3_auxClassEntry_majorOk_staged` |
| `Ordinary/Stage4Unconditional.lean` (~6.2k LoC, 37 axiom guards) | `stagedOver`-compatible Stage 4+5 (`declaredBlock_reads_rec_uncond`, `classesNfs`, `classesCtors`, `prefixBinders`, `classRecTysOk`, `classRecsRulesOk`, `tgtStoredRules_fire_ne_inert`, `ordinaryStage4_storedRaw_scoped`, `ordinaryStage4_checkBlockTables_uncond`, `stage4_unconditional`) |

### `Endpoint/` Modules Already Pre-Rewired
- `Endpoint/NativeReplay.lean`, `RecordGate.lean`, `TheoremConsumer.lean`, `Companions.lean`, `FamilyOrder.lean`, `DisplayedFidelity.lean`, `ComposedResidualAudit.lean` (all channel-7-free; `RecursorDispatch` and `SingleWalk` pass unchanged).
- `Endpoint/EvalSound.lean`: already defines `model_eval_eq_of_uniformInv`, `ordinaryFold_with_uniformInv`, and `UniformEnvInv`-based `run_eval_sound` (awaiting 10-line drop-in swap of `verify_claim_eval_sound`).
- `Endpoint/ConditionalShards.lean`: already defines `ordinaryTop_of_closedPartition`, `sourceShardedComposed_of_ordinary_full`, `circuitShardedComposed_of_ordinary_full` (awaiting swap onto `OrdinaryPrefixFacts` / `OrdinaryTypingStepsPrefix` from `OrdinaryTopAssembly`).

---

## 4. Remaining Proof Gaps (Exact 4 Hooks in `OrdinaryTopAssembly.lean`)

`IxVM_A.Ordinary.ordinary_circuitComposed_of_hooks` (`IxVM_A_Refinement/Ordinary/OrdinaryTopAssembly.lean:8680`) proves `IxVM.Consistency.CircuitComposed.{u}` unconditionally from **`OrdinaryAssemblyHooks.{u}`** (`OrdinaryTopAssembly.lean:727-731`), which has exactly **4 hooks**:

### Hook 1: `OrdinaryGroupShapesHook` (`OrdinaryTopAssembly.lean:655-666`) — Smallest
- **Goal:** Prove `Binding.Shapes (· < g + 1) env₁` at shape groups only (`ShapeGroupTop g`: `{6, 16, 17, 41..45}` and equation-block groups `46..79`; all other groups already widen via `shapes_widen_top`).
- **Recipe:** Port the existing shape proofs from `Binding/GroupWithoutRoleUnit.lean`, `Binding/ShapeIffNonemptyPins.lean`, and `Binding/GroupStores.lean` onto `OrdinaryBindingRun'` + `Decl.UniformPrefixInv`, using `Ordinary/OrdinaryOpCertObs.lean` for the equation-block certificates at groups `46..79`.

### Hook 2: `OrdinaryNativeBlockHook` (`OrdinaryTopAssembly.lean:692-720`) — Small
- **Goal:** 1-member native inductive block prefix-step extension (Route 1 telescope-former + Route 2 alias-former) delivering `(new, Reg')` with `UniformEnvInvReg`, `NativeCapsRegComplete`, `HashKeyed`, `Reads`/`StoredAs`, `UniformNativeReg` extension, and store-polymorphic `Decl.UniformPrefixInv` preservation.
- **Recipe:** Combine `OrdinaryTopAssembly.plainNativeTele_run_uncond` + `OrdinaryPlainTyping.uniformPrefixInv_of_nativeBlockNoRec_loads` (Route 1) and `Assembly/NativeAlias*` + `OrdinaryPlainTyping.uniformPrefixInv_of_aliasInstallOut` (Route 2), plus `Decl/UniformNative.lean` (`UniformNativeReg` extension).

### Hook 3: `OrdinaryTwinSlotsHook` (`OrdinaryTopAssembly.lean:522-565`) — Medium
- **Goal:** Extract `ScopedTwinSlotBridge`, `ScopedMajorFacts` (`hmajBind`), and store-polymorphic `Decl.UniformPrefixInv` preservation for `⟨twinRecs ws ++ env.consts⟩` from `CheckFamilyCallAt`.
- **Recipe:** Extract `check_generated_recs` slots from `CheckFamilyCallAt` using `Stage4Unconditional.ordinaryStage4_slotHeader_scoped` and `OrdinaryStage4Final.ordinaryStage4_majorRaw_from_slot_final`, wire `OrdinaryTwinStep` / `OrdinaryGraphsClosure`, and prove `Decl.UniformPrefixInv` preservation via `Decl.uniformEnvInv_of_declRecTwin` + `UniformCoreCompanions.of_declRecTwin` + `Typing.storedLoads_append` (using `ReloadsAs` for recursor slots).

### Hook 4: `OrdinaryFamilyStepHook` (`OrdinaryTopAssembly.lean:467-510`) — Largest (Critical Path)
- **Goal:** Wire Stages 1–5 for a modeled inductive family block `(A, c)` + `(rb, crb)` into `BlockRouteJ`, `Reads`/`StoredAs`, `StoredOrdinaryFamData`, and store-polymorphic `Decl.UniformPrefixInv` preservation.
- **Recipe (split into 3 small files for fast `lake env lean` iteration):**
  1. **Stage 3 closure (`FamStepStage3.lean`):**
     - Discharge `hdomainsFree` in `Stage3Unconditional.stage3_uniformOccs_uncond` in ~10 lines from the newly extracted `list_any_mentions_block(ptypes, blocks) == 0` check in `ExtractPositivityAndClasses.PositivityTrace` via `Stage3Unconditional.list_any_mentions_block_zero_any_staged`.
     - Discharge `hcont` in `Stage3Unconditional.posFieldOk_of_posAugTrace_obs` from the newly extracted `occ_params_lower` + `aux_entry_in(classes, caddr, cparams, us) == 1` check in `ExtractPositivityAndClasses.PosAugTrace.contApp` + `Stage3Unconditional.stage3_auxClassEntry_majorOk_staged`.
     - Instantiate `PosAugBridgeObs` with `T.wh := Stage3Unconditional.obsWhnfPin calls cS₁ ctx rc` using `Core.Det` on observed `KernelWhnf::whnf` calls.
  2. **Post-block `NewLoads` & `StoredOrdinaryFamData` (`FamStepPostBlock.lean`):**
     - Construct `hnewMajor`, `hnewRules`, and `Typing.NewLoads (Core.Ctx.stored ⟨E, ⟨new ++ env.consts⟩, t, lim⟩) new` (reloads for formers, constructors, recursors, and `projTables`/`projTablesAt` for projectable modeled structures from `ExtractRecsAndTables.checkBlockTables_of_ordinary`) to feed `StagedOverLifts.uniformPrefixInv_of_ordinaryBlock`.
     - Construct `StoredOrdinaryFamData t R₁ ⟨new ++ env.consts⟩ A c rb crb` from the `check_family` trace (`RecordFlat`, `BlockDerivedFlat`, `RFormS`, `StoredOrdinaryFamilyRecs`).
  3. **Assemble `OrdinaryFamilyStepHook` (`FamStepAssemble.lean`):**
     - Compose `StagedOverLifts.stage1_stagedOver_uncond` → `StagedOverLifts.stage2_stagedOver_uncond` → `FamStepStage3` → `Stage4Unconditional.stage4_unconditional` (note: discharge the remaining auxiliary `hinertAux` in `ordinaryStage4_hnfs_and_classesNfs_uncond` via `Stage4Closure.infer_targetAbs_env_ctors`) → `BlockRouteJ` + `FamStepPostBlock`.

---

## 5. Final Cutover Checklist (Once All 4 Hooks Are Closed)

1. **Create `IxVM_A_Refinement/Ordinary/OrdinaryFinal.lean`:**
   - Instantiate `ordinaryAssemblyHooks : OrdinaryAssemblyHooks.{u}` with the 4 closed hooks.
   - Export `ordinary_circuitComposed_final : IxVM.Consistency.CircuitComposed.{u}` (plus `ordinary_bindingSpecPrefix_final` and `ordinary_typingStepsPrefix_final`), guarded by `#guard_kernel_axioms ... [propext, Classical.choice, Quot.sound]`.
2. **Snap `Endpoint/` onto `OrdinaryFinal.lean`:**
   - `IxVM_A_Refinement/Endpoint/ComposedResidual.lean`: replace legacy imports with `import IxVM_A_Refinement.Ordinary.OrdinaryFinal` and define `circuitComposed_residual := IxVM_A.Ordinary.ordinary_circuitComposed_final` and `circuitComposed := circuitComposed_residual`.
     > **Important (TCB Fence 2d, `Scripts/CheckTcbDisjointness.lean:287-291`):** Keep `Ix/Cert/IxVMBridge/EndToEnd.lean` importing `IxVM_A_Refinement.Endpoint.ComposedResidual` (do not bypass it). Also keep `IxVM_A_Refinement/Ordinary/*` free of any `IxCC*`/`IxCCAiur*` imports (Fence 1).
   - `IxVM_A_Refinement/Endpoint/EvalSound.lean`: swap `verify_claim_eval_sound` onto `OrdinaryFinal` + `ordinaryFold_with_uniformInv` + `run_eval_sound` (remove legacy `familyFold_with_prefixInv`).
   - `IxVM_A_Refinement/Endpoint/ConditionalShards.lean`: wire `sourceShardedComposed` / `circuitShardedComposed` onto `OrdinaryFinal` (`OrdinaryPrefixFacts` / `OrdinaryTypingStepsPrefix`).
3. **Build `Endpoint/*` & `IxCCAiur`:**
   ```bash
   lake build \
     IxVM_A_Refinement.Endpoint.ComposedResidual \
     IxVM_A_Refinement.Endpoint.ComposedResidualAudit \
     IxVM_A_Refinement.Endpoint.ClosureAudit \
     IxVM_A_Refinement.Endpoint.EvalSound \
     IxVM_A_Refinement.Endpoint.ConditionalShards \
     Ix.Cert.IxVMBridge.EndToEnd \
     Ix.Cert.Aggr.IxVMAAggregateSpec \
     IxCCAiur.IxBackendAgreement \
     IxCCAiur.IxBackendBinders.Unified
   ```
4. **Regenerate codegen, binaries, and formal verifying keys (leaving `ixvm-c` untouched):**
   ```bash
   lake build formal-codegen formal-keys key-parity ix ixvm-proof
   # Regenerate Rust/CUDA executors if needed by formal-codegen, then build Rust binaries (--offline --locked):
   cargo build --release --offline --locked
   # Rotate IxVM-A verifying keys & verify Lean<->Rust key parity:
   lake env lean --run Scripts/CheckFormalKeys.lean --update --with-aggr-c --with-aggr-a
   lake env lean --run Scripts/CheckFormalKeys.lean --check
   ```
5. **Refresh all 4 closure manifests, `docs/claims.md:380-385`, and `docs/claim-binders.md`:**
   ```bash
   IXVM_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/circuit-composed-closure-manifest.txt \
     lake env lean IxVM_A_Refinement/Endpoint/ClosureManifest.lean
   IX_PIPELINE_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/pipeline-closure-manifest.txt \
     lake -d IxCCAiur env lean IxCCAiur/IxCCAiur/Compression/PipelineClosureManifest.lean
   IX_STATEMENT_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/statement-closure-manifest.txt \
     lake env lean Ix/Cert/StatementClosureManifest.lean
   IX_SECURITY128_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/security-128-closure-manifest.txt \
     lake env lean Ix/Cert/Security128ClosureManifest.lean
   # Update pinnedDigest in each of those 4 manifest .lean files and docs/claims.md:380-385, then:
   IX_CLAIM_BINDERS_WRITE=docs/claim-binders.md \
     lake -d IxCCAiur env lean Scripts/CheckClaimTheorems.lean
   ```
6. **Run full CI gates, test suites, and `--release` benchmark:**
   ```bash
   lake env lean --run Scripts/SourceHygiene.lean
   lake env lean --run Scripts/CheckCiFilters.lean
   lake env lean --run Scripts/CheckTcbDisjointness.lean
   lake env lean --run Scripts/CheckDocs.lean --check-claim-policy
   lake -d IxCCAiur env lean Scripts/CheckClaimTheorems.lean
   lake env lean --run Scripts/CheckNonVacuityWitnesses.lean --check
   lake build Tests.Ix.IOIngress Tests.FormalAiur
   cargo test --offline --locked
   # Compare --release benchmark on /home/sam/repos/truthlib-build/diag/bench-ordinary-a/bench.ixe
   # against baselines in /home/sam/repos/truthlib-build/diag/bench-perf/
   ```
