# R12-a-vs-c: IxVM-A against IxVM-C, mechanism by mechanism

Tree: `/home/sam/repos/ix.e2e-soundness`, HEAD `fcd722b1a` (includes the C1 fix `1f109ec44`).
Read-only. Nothing was built or run.

**The tree changed while I was reading it.** Another session has uncommitted edits that delete the
`*Circuit`/`*Pure` twins (D1b B1/B2): `ClaimVerify.lean` shrinks from 14,717 to 8,205 lines, and
`Entry`, `Schedule`, `RuntimeAudit` and `Fixtures` also change.

- Every `CV:` citation below is to **HEAD**. To see that text: `git show HEAD:IxCCAiur/IxCCAiur/IxVM/ClaimVerify.lean`.
- `PureVerify`, `IxonWire`, `IxVM_A/` and the IxCK files are unchanged against HEAD.

Abbreviations:

| Short | File |
|---|---|
| KC | `IxVM_A/IxVM_A/Source/KernelClaim.lean` |
| KM | `IxVM_A/IxVM_A/Source/KernelModeled.lean` |
| KK | `IxVM_A/IxVM_A/Source/KernelCheck.lean` |
| KR | `IxVM_A/IxVM_A/Source/KernelRoles.lean` |
| IG | `IxVM_A/IxVM_A/Source/Ingress.lean` |
| PV | `IxCCAiur/IxCCAiur/IxVM/PureVerify.lean` |
| CV | `IxCCAiur/IxCCAiur/IxVM/ClaimVerify.lean` (HEAD) |
| IW | `IxCCAiur/IxCCAiur/IxVM/IxonWire.lean` |
| FC | `IxCK/Kernel/Checker/FinalCheck.lean` |
| TV | `Ix/IxVM_A/Consistency/TableValid.lean` |
| SB | `Ix/Cert/Aggr/IxVMAConditionalShardBridge.lean` |
| VS | `IxCCAiur/IxCCAiur/IxVM/VerifySemantics.lean` |
| CC | `IxCCAiur/IxCCAiur/IxVM/CompiledChain.lean` |
| PG | `IxCCAiur/IxCCAiur/IxVM/PartitionGlue.lean` |

## 0. Summary

- **The structural difference.** IxVM-A has no environment.
  - Every constant is read on demand from its own hash-checked record, under its own address. This happens in one function, `Ingress::get_ci` (IG:90-140), whether the constant is owned or assumed and whether the run is sharded or not.
  - A per-constant kernel (`KernelCheck::check_const`, KK:3990-4140) checks what the walk visits.
  - IxVM-C translates records into IxCK `Declaration`s. It does so under a key function that channel-7 advice can override (`keyOfAddrWith`, IW:4437-4441).
  - The IxCK kernel installs whole blocks, so IxVM-C needs every recursor and model present as a declaration. This is why it remaps universes, synthesizes recursors, rewrites projection values, promotes assumed blocks, keeps three declaration builders and two kernel drivers, and needs the partition-consistency hypotheses.
  - Almost every IxVM-C-only mechanism follows from that one design choice.
- **Is IxVM-A exposed to C1?** No, structurally:
  - its models must be advice (KM:1825);
  - each model must have exactly its member's level count (KM:1834);
  - each model's type is compared structurally with the member's type after an address renaming used only for the comparison (KM:1835-1836, 1852-1898);
  - a model is never installed in place of, or beside, a public constant.
  - The route is one byte-derived function, `block_is_modeled` (KM:92-110), which every route site calls (KK:4049, 4094, 4121; KM:3340; `KernelDefEq.lean:689`; `KernelWhnf.lean:1618`).
- **The disagreement between the two is already on record:**
  - `Tests/Ix/IxVM/MustReject.lean:169-177`: on `eta/iPos`, IxVM-C accepts, while Lean and IxVM-A reject. This is the concrete case from R11 §6.
  - On `eta/control-iLone`, IxVM-A rejects and IxVM-C accepts, as Lean does.
  - `docs/claims.md:165-171`: IxVM-C rejects shards that IxVM-A executes.
- **No gate runs both backends and compares their verdicts** (§C).

## 1. The differential, mechanism by mechanism

"Stronger" means: rejects more, assumes less, or has the stronger theorem.

### 1. Claim parsing, claim kinds, digest binding

- **IxVM-A** (`run_claim`, KC:1863-1961):
  - Reads the claim bytes from the `ixvm.io.claim` hint and checks `Blake3::hash` against the public digest (KC:1866-1871).
  - Header checks: TagN flag 14, a single-byte variant, format 4.
  - Variants:

    | Variant | Kind | Validators | Where |
    |---|---|---|---|
    | 3 | eval | 3 | |
    | 4 | check | 3, 4, 10, 11 | |
    | 5 | checkEnv | 3, 4, 10, 11 | |
    | 6 | reveal | 0 | |
    | 7 | contains | 0 | |
    | 9 | resource | refused | |
    | 10 | binding | 3 | spec digest pinned, KC:1954 |

  - Every branch ends with `let Nil = rest`.
- **IxVM-C** (`verify` → `verifyClaimStore`, PV:2124-2145):
  - `readClaim` compares `blake3PureWords claim` with the digest (PV:131-134).
  - `parseClaimHeader` dispatches six kinds; `retired` and `unknown` give 0.
  - Check validators are 3, 4, 10, 11 (CV:11876); eval is validator 3 only (PV:1948).
  - Trailing-byte check: `checkTrailingEvalRootStore`.
- **Comparison.** Equivalent.
- **Why they differ.** They do not: IxVM-C copies IxVM-A's layout.

### 2. Record loading

**IxVM-A.**
- **Fetch and hash.** `load_verified_constant` (IG:13-23): channel 2 bytes, `verify_bytes_against(addr)`, exact decode with no trailing bytes. Blobs come from channel 4 (IG:46-54) and role tables from channel 6 (KR:52-53). Trees come from channel 1, with the Merkle root recomputed (KC:382-397).
- **Order.** Lazy: the kernel calls `get_ci` when it meets a reference (`KernelInfer.lean:82`).
- **What "loaded" means.** "Hashed by some call".
- **Deduplication.** By Aiur call memoization.
- **Absence.** An absent record makes the IO read fail, so no trace exists.

**IxVM-C.**
- **Index.** `VerifyParams` lists are indexed into tries with no hashing (PV:104-111). `Store.readAuth` hashes on lookup (PV:114-120).
- **Worklist collectors.** `collectOwnedSetEnvStoreFuel` (PV:1000) runs as a pre-pass, and its state is partly discarded (PV:1886-1890). Then `collectStoreFuel` (PV:1407) and `promoteAssumedModeledLoopStore` (PV:1684, fuel 8) run.
- **Result.** A `LoadedEnv` (consts trie, `order`, `assumedSet`, `adviceSet`, `modelKeys`, `modelRecBlocks`). From it, declarations are built and the kernel is run.
- **Absence.** An assumed constant may be absent (`Store.absent`, PV:152). It is then skipped and never installed.

**Comparison.**
- Simpler: IxVM-A.
- Stronger: equal on authentication. IxVM-A gives the prover less freedom, because "absent" is not an option. In IxVM-C, absence changes some classification paths, e.g. `checkProjTargetAssumedModeledStore`, PV:1507; R1 judged these neutral.

**Why they differ.** IxVM-C must build the whole declaration list before IxCK runs.

### 3. Unauthenticated advice inputs

| Input | IxVM-A | IxVM-C | What constrains it | Theorem coverage |
|---|---|---|---|---|
| IO position and length | `ixvm.io.info` / `ixvm.io.read` hints (`IxVMCompat.lean:32`, `IxByteStream.lean:21-39`) | none: lists in `VerifyParams` | A: the hash check after the read | A: `SourceSound.run`, "every hint provider" (`Ix/IxVM_A/Refinement/Statement.lean:210-217`) |
| Reducibility hint | channel 3, definitions only (IG:24-43) | `hints`, below 2^56, definitions only (PV:145-149, 316-322) | heuristic only in both | A: `SameReading` up to the hint (`StatementRel.lean`). C: IxCK theorems hold for every hint |
| Model payload | channel 7 per block (KM:482-494). It can **differ per call**, so `check_family` re-reads it and validates the whole family (KM:18-21, 1117-1194) | `advice` per block, one value (PV:141). It is consumed only if `blockIsModeled = some true` (PV:839-842) | A: `check_family` in full. C: `loadModelAdviceStore` (PV:831-974) plus the kernel's `checkModeledFO` | A: covered by `circuitComposed` (payload bytes are hints). C: `p.advice = []` is a hypothesis of the CheckEnv no-False corollary (`ConsistencyCorollary.lean` `verify_checkEnv_no_False_VSet`) |
| Slot addresses and keys | none: no keys. The slots are comparison targets only (`members_val`, KM:1801-1838) | `modelKeys` override map with aux keys, `remapLarge` and `indLvls` (CV:4063-4105) | C after `1f109ec44`: slots ∈ advice, ∉ asm, ≠ block or recBlock, no overwrite (`modelSlotsValid`, CV:4247-4255); remap only when `lvls = indLvls+1` (IW:5394); `.axio`, `.quot`, `.opaq` refused (IW:5413-5442) | C: `ModelKeysOnlyAux` (shape only); the partition theorems assume `PartitionChannelConsistent` (PG:14948) |
| Recursor family (`recBlock`) | first payload field. Checked against the block: complete, canonical, rules syntactic (KM:1912-1973) | same field; `collectRecBlockMeta` plus the kernel's comparison with the generated recursor | both canonical | covered by each backend's kernel theorem |
| Witnesses (outside references, kinds 0-3) | `check_witnesses` (KM:548-620); no user-axiom witness | `verifyModelWitnessesStore` (PV:737), a port of IxVM-A's | equivalent | |
| Advice closure (advice refs ∈ advice ∪ witnesses ∪ projections of advice) | **always** (KM:873-996; `assert_inner_refs_safe`, `assert_used_not_block`, KM:1003-1025) | **only when asm ≠ ∅** (`advDisjoint`, `closureOk`, PV:902-935) | C self-contained: relies on the kernel's install order (`indBlockHasPriorModelsInTrie`, CV:4257) | |
| Projection models (`proj_i`, `proj_i.iota`) | `check_projs` (KM:2447-2604); the projection **type** comes from the public constructor (`KernelInfer.lean:115`, 237-298) | `insertProjModelsIfPresent`; the `ℓ` artifact feeds `tryProjRewriteDefn` (CV:6581) | C: advice can switch the rewrite on or off (R11 §1) | C: `DeclMatchesSingleton` has the `valE`/`valR` disjunct and no relation between them (VS:4442-4451) |
| Binder blocks / pre-annotation | record bytes, therefore authenticated. Checked by datum assertions (`KernelInferOnly::forall_datum_ok`) | record bytes. Checked by IxCK `preAnnotated` mode or `checkOwnedPreSlotsAt` (CV:7840) | authenticated in both | |
| Skip hints | none | none (channel 8 replaced by `Store.absent`) | | |
| Schedules, ordering | none: the walk order is fixed by the claim | `st.order` from the collector, deterministic from the params | | |
| Pointer-equality results | Aiur `ptr_eq` may return 0 for equal values (`docs/claims.md:173-176`) | compiled Aiur, the same semantics | sound-direction use only | |

### 4. Address to kernel key; universe handling

- **IxVM-A.** The key is the address. Roles are a lookup beside it (`role_index_of`, KR:687).
  - No universe remap anywhere: records, recursors and models all use Ixon numbering, where the elimination level comes first.
  - The level link is checked natively ("universe-parameter count is not its block's plus the elimination parameter", MustReject's `levelLink`).
  - Models must have the member's own level count (KM:1834).
- **IxVM-C.** `keyOfAddrWith rt modelKeys` (IW:4437-4441). A model-key entry overrides the role table.
  - Public recursors are permuted to IxCK order by a level-parameter list only (`recLevelParams`, CV:3006-3008).
  - Model records are remapped in their **bodies** (`mapWUnivsLargeIxon`, IW:4978-4989), applied in `wSingletonToDeclPreWith` (IW:5381-5401) and again in `checkOwnedPreSlotsAt` (CV:7801, 7859).
  - **The `lvls = indLvls+1` guard added by the C1 fix is in IW:5394 only. The pre-slot copy has no guard.** It is unreachable for a bad record, because building the declaration fails first. It is still the "one decision, two copies" pattern that produced C1.
- **Simpler and stronger: IxVM-A.**
- **Why they differ.** IxVM-C installs models as IxCK declarations, and IxCK numbers a large eliminator's levels `[block…, motive]`. IxVM-A only compares models, so it never needs IxCK's numbering.

### 5. Inductive blocks

**Classification.**
- IxVM-A: one function, `block_is_modeled` (KM:92-110), called at every site.
- IxVM-C, three decisions:
  1. `blockIsModeled` (CV:3623) decides whether the payload is consumed;
  2. FinalCheck takes the modeled route if `auxKey T .model` is present (FC:509-516);
  3. since `1f109ec44`, `indBlockHasPriorModelsInTrie` / `declsHavePriorModels…` (CV:4257-4300) force (2) to agree with (1).
- D1b ("Route choice") recommended **against** a one-decision design.

**Positivity.**
- IxVM-A native: syntactic `check_positivity` (KK:4102).
- IxVM-A modeled: `check_modeled_positivity` (KM:1283).
- IxVM-C native: whnf-normalised field domains (`normPosDomFast`, `NativeFast.lean:1339-1359`).
- IxVM-C modeled: IxCK `checkModeledFO`.

**Nested and mutual blocks.**
- IxVM-A derives the auxiliary members from the constructors and requires the family record to equal them as a set (`check_nested_aux`, KM:1345-1612).
- IxVM-C leaves this to IxCK's modeled checker.

**Which public constants exist.**
- IxVM-A: no environment; each constant is its record's reading (`get_ci`).
- IxVM-C installs:
  - block readings under recomputed projection keys;
  - models at aux keys;
  - synthesized recursors when a block has none (`synthRecIfMissing`, CV:3375-3400, with a whnf-based fallback at CV:3350);
  - projection tables;
  - `valR` in place of `valE` (§6).

**Capability flags (eta, unit-like).**
- IxVM-A: only for non-recursive native blocks, computed at the use site from bytes (`KernelDefEq.lean:689-697`, `KernelWhnf::struct_is_rec`).
- IxVM-C: owned blocks get the kernel's caps from `checkNativeFast`. Assumed blocks get caps **re-derived** by the assumed builder (`buildAssumedMutsIndCis`, CV:8616). That is a second copy of a kernel decision, which R1 spot-checked.

**Recursor rules.**
- IxVM-A: `check_recursor_canonical_at`, every rule syntactically the reconstruction (KM:1902-1973; KK `check_recursor_member`).
- IxVM-C: IxCK's comparison with the generated recursor.
- Equivalent.

**Verdict.**
- Simpler: IxVM-A.
- Stronger:
  - Route: IxVM-A.
  - Completeness: IxVM-C, on whnf-hidden native shapes and def-hidden telescopes (`synthRecIfMissingFallback`).

### 6. Projections

**IxVM-A.**
- `.proj` is typed natively, from the constructor telescope (`KernelInfer.lean:115`, 237-298; `proj_ctor`, KM:295-301).
- It is allowed on native blocks, and on modeled members that have one constructor, zero indices, a never-zero sort, at least one field and no negative occurrence (`modeled_proj_eligible`, KM:3308-3333; `proj_allowed_at`, KM:3338-3346).
- There is no rewrite, and the refinement covers it (`IxVM_A_Refinement/FamilyAlias/ProjEligible.lean`).

**IxVM-C.**
- `.proj` on a modeled `T` is declined (D6; caps `{}`).
- Projection **definitions** are rewritten to recursor applications (`tryProjRewriteDefn`, CV:6581; `wProjDefnTarget?`, CV:6185; `isModeledProjDefn`, CV:6837; `projRecValueFO`, CV:6363), with advice-dependent firing and twin owned/assumed sites (CV:8869-8887 vs 8137-8155).

**Verdict.**
- Simpler, stronger (faithful to Lean) and more complete for `.proj` used outside projection definitions: IxVM-A.
- IxVM-C accepts `eta/iPos`, which Lean rejects; `MustReject.lean:176-177` labels this a known divergence and calls it "sound".

**Why they differ.** Mirroring IxCK's `ProjRec` frontend. Correctness and completeness, not performance (R11 §5).

### 7. Definitions, theorems, opaques, axioms, quotients

**IxVM-A** (`check_const`, KK:3990-4045).
- **Definitions, theorems, opaques.** Well-scoped, `ensure_sort`, safety, `k_check(val, ty)`. A theorem's type must be `Prop`.
- **Axioms.** A non-standard axiom must be in `ctx.axioms` (`axiom_standing`, KR:1671).
- **Quotients.** `check_quot`.
- **Hints.** Channel 3.
- **Values.** Plain reading, never rewritten (`DefnReads`: `mr.read d.value`, `ConsistencyAudit.lean:615-624`).
- **Unsafe declarations.** Checked in unsafe mode (the `u` flag). Seeds must be safe (`assert_claimable`, KC:748-780). Safe sources may not reference unsafe records (KC:631-689).

**IxVM-C.**
- `wSingletonToDeclPreWith` (IW:5373-5444): definition, theorem, opaque, axiom, quotient.
- Every loaded unsafe or partial record is refused (`wConstIsUnsafe`; R1 point 6).
- Owned non-standard axioms are refused (FC:469-500).
- **Assumed theorems are installed theorem-blind.**
- The projection-definition rewrite of §6 applies.

**Verdict.**
- Values, and no erasure of owned declarations: IxVM-A stronger.
- Unsafe handling and owned axioms: IxVM-C stronger and simpler.

### 8. Assumptions and sharding

**IxVM-A** (`env_walk`, KC:416-471).
- An assumed address ends the walk. Its record is still read lazily, by `get_ci`, if the kernel uses it.
- `assert_not_block_ref` is skipped for assumed addresses (KC:486-490). It is unconditional on the unassumed walk (KC:313, 935) and on the advice inner records (KM:1003-1015).
- An owned member of an assumed block is still checked against its block, including `check_family` (KC:445-450, KK:4049-4072). No promotion machinery is needed.
- Leaf conclusion: `ConsistentReadOver` over all shards (SB:182-221).
- **The aggregator needs:**
  - `ClosedShardPartition` (SB:152-160);
  - `NoBlockAssumedRef` (SB:167-175).

**IxVM-C.**
- Assumed nodes are built by `stepAssumedAt` and the `buildAssumed*Cis` family (CV:8433-9235), a builder separate from the owned ones.
- Promotion: `promoteAssumedModeledLoopStore` (PV:1684), `blockPromotedToOwned` (CV:9113).
- Raw `muts` references dangle, because nothing is ever keyed by a block address. So there is no `NoBlockAssumedRef`.
- **The leaf conclusion has `ShardedLeafContract` as an antecedent inside it** (CC:181-190).
- The partition theorems need `PartitionChannelConsistent` (PG:14948) and `PartitionCanonicalPreAnnot` (PG:15234), the latter false on honest runs (D5 (b)).

**Verdict.**
- Simpler: IxVM-A.
- Stronger theorem: IxVM-A, which has no channel or canonical-pre-annotation hypotheses.
- Stronger on raw-block references: IxVM-C (B1).

### 9. Primitives and literals

**IxVM-A.**
- `KernelNatPrim.lean` has Nat, String, Char, Int and BitVec natives.
- Gating is by the role context and its group-order limit (`walk_ctx`, KR:837-903; `assert_op_reached_in_order`; `group_validation_limit`, KR:759-777). It is the same in every mode.

**IxVM-C.**
- Nat ops: IxCK `natOpGuard` and `natOpStored`.
- Int, BitVec, String:
  - only on the **compositional** path, and only for validators 4 and 11 (`validatorAllowsNativePrims`, CV:8399; `primEnableForPlan`, CV:8386; `runInterleavedWith`, CV:9375-9393);
  - the self-contained path never enables them (`runCertifiedKernelTrie` → `mkFinalEnvWith`, FC:610; prim = `PrimEnable.none`);
  - `PrimEnableValidND` is a seam (D5 (d)).

**Verdict.**
- Simpler: IxVM-A.
- Stronger:
  - IxVM-C for validator 3, because it trusts fewer native paths;
  - IxVM-A on uniformity, because IxVM-C's extended natives appear only on its least-covered path.

### 10. The kernel core

**IxVM-A.**
- A hand-written Aiur kernel (`KernelInfer`, `KernelDefEq`, `KernelWhnf`, `KernelSubst`, `KernelLevels`): 25,113 Aiur lines in total.
- No fuel; it is bounded by trace rows (≤ 2^39).
- Caches: Aiur memoization.
- The kernel is used only in-circuit, so a second kernel exists beside IxCK.

**IxVM-C.**
- IxCK's `checkDeclsTrieFinal` / `checkNativeFast` / `checkModeledFO` (`FinalCheck.lean` 664, `NativeFast.lean` 2,063).
- These are the same functions behind `ixck`.
- Explicit fuel (`claimKernelFuel`, `claimWalkFuel`; 2^61 per `docs/security.md:114`).
- Two drivers: `runCertifiedKernelTrie` (CV:11103) and `runInterleavedWith` (CV:9375).

**Verdict.**
- Simpler kernel story ("one kernel, out-of-circuit and in-circuit"): IxVM-C.
- Simpler pipeline: IxVM-A.

### 11. The theorems

**IxVM-A, single run.** `IxVM.Refinement.Endpoint.circuitComposed : CircuitComposed` (`IxVM_A_Refinement/Endpoint/ComposedResidual.lean:367`).
- **Hypotheses:** none beyond the `CircuitSound` conditions of the compiled artifact (`Ix/IxVM_A/Refinement/Statement.lean:240-267`): depth-certified, bits ≤ 24, well-formed plan, valid ROM ≤ 2^39, rows ≤ 2^39, memo check, decodes.
- **Conclusion** (TV:750-752, 601-614, 504-523). Either a hashed collision, or:
  - ∃ `tb t R envT`, with `Hashed tb`, `admitBinding = ok t`, `AllBound t`, `LoadedBy`, `TableShape`;
  - ∧ `ConsistentReadOver` (TV:504-523): "every constant of the claimed sub-environment is a projection table, a pinned basis constant, or stores what an authentic record declares (`KeptIn`)";
  - every seed is stored at `keyOf t a'`;
  - `∀ W [SetTheory W], Nonempty (Model W (claimedEnv env))`.
- **Scope** (`InScopeTyping`, TV:543-546): `axioms = none ∧ asm = none ∧ literalClass = false`, plus a binding run.
- The CLI cites it (`Ix/Cli/ClaimPolicy.lean:625-632`).

**IxVM-A, sharded.** `circuitShardedComposed` (`IxVM_A_Refinement/Endpoint/ConditionalShards.lean:3586`), the same conclusion over the union of shards.
- **Antecedents:** `ClosedShardPartition` and `NoBlockAssumedRef` (SB:207-221).

**IxVM-C, single run.** `ixvmCompiledConclusion_of_verify_eq_one` (CC:208).
- **Hypotheses:** `ParamsByteListOk`, `verify = 1`.
- **Conclusion** (CC:173-203):
  - `(∀ rt st, frontier = some → ShardedLeafContract) → VerifyKernelSemantic ∧ ∃ env ≠ [], KernelModelBundle ∧ Model ∧ Consistent`;
  - `CheckSelfContainedSemantic` (VS:4961-5000) gives `SeedStoredInEnv` and `ConstOriginInLoaded`: **consistency, not fidelity**.
- **No-False corollaries:** literal-`False` singletons only, 10 hypotheses (`ConsistencyCorollary.lean:166-186`). The CheckEnv variant needs `p.advice = []`.
- **To the circuit:** `CompiledDriverBridge … _of_checkLinked` takes `hFrontDrv`, `hLinkDrv`, `hStrict`, `hBind`, `hRunTrans` (`docs/claims.md:160`). The CLI prints `theorem: none` (`ClaimPolicy.lean:448-495`).

**IxVM-C, partition.** `gluePartition_move1_VSet_canonical` takes `hΩ hPart hChan hDag hCanon` (D1b).

**What each leaves assumed.**
- IxVM-A: `ChildKnowledgeAfter` and partition extraction (sharded); `NoBlockAssumedRef`.
- IxVM-C: the link hypotheses, `ShardedLeafContract`, channel consistency, canonical pre-annotation, `PrimEnableValidND`, and fidelity across the model-key renaming and the projection rewrite.

### 12. Code volume (approximate lines)

| Mechanism | IxVM-A executed | IxVM-C executed (HEAD) |
|---|---|---|
| Claim parse, Reveal, Contains | KC:952-1800 ≈ 850 | `Wire.lean` 1,399 + CV §1-2 ≈ 1,840 (includes Reveal twins at CV:1578+) |
| Record read and convert | IG 285 + `IxonDeserialize` 1,023 + `Convert` 712 | `IxonWire` 5,756 + PV collectors ≈ 1,000 |
| Model advice and modeled route | KM 3,349 (includes projections and the nested derivation) | CV:3402-4978 ≈ 1,580 + PV:534-975 ≈ 440 + IxCK `Modeled.lean` 839 + `NativeFast` modeled part |
| Projections | KM:2373-3349 ≈ 980 + `KernelInfer` ≈ 60 | CV:6185-6860 ≈ 680 + IxCK `ProjRec.lean` 366 |
| Assumed and sharding | KC:416-515 ≈ 100 | CV:8433-9235 ≈ 800 + PV:1104-1730 ≈ 620 |
| Duplicate families | none | `*Circuit` (120 defs) and `*Pure` (37 defs), ≈ 6.5k lines; being deleted in the working tree |
| Kernel | ≈ 8k (Infer, DefEq, Whnf, Subst, Levels, NatPrim, Check) | IxCK `Checker/` 14,367 (shared with `ixck`) |
| Proofs | `IxVM_A_Refinement` 487,984 + `Ix/IxVM_A` 23,155 | `IxCCAiur/IxVM` ≈ 108k + IxCK `Verify/` 133,739 (shared) |

The proof weight is the cost of IxVM-A: half a million lines for a second kernel.

## A. Where IxVM-A is stronger or simpler, ordered by soundness risk in IxVM-C

1. **Keys equal addresses, and models are compared, never installed** (§3, §4).
   - **IxVM-C to adopt.** Check models against members structurally, as KM:1819-1838 does, or install them only at keys that no record reference can name, and never rename a loaded address.
   - **Deletes:**
     - `modelKeys`, `keyOfAddrWith`, `AddrModelTrie`;
     - `remapLarge` and `mapWUnivsLargeIxon` (both copies);
     - `noRoleBoundInModelKeys`;
     - the `seedsStored` remap guard;
     - `ModelKeysOnlyAux`, `ModelAdviceRemapsAddr`;
     - the channel-7 half of `PartitionChannelConsistent`;
     - the "with `mk`" carve-outs in `DeclMatchesSingleton` / `DeclFromLoaded`.
   - **Performance:** no evidence in the tree.
   - **Coverage:** C1, R9-2, L25. D1b instead keeps `remapLarge` and confines slots to unreachable records (§C.1, inventory item 8).
   - **NEW:** IxVM-A shows the remap is unnecessary, not merely confinable. Also, the remap copy in `checkOwnedPreSlotsAt` (CV:7801, 7859) lacks the C1 guard that was added at IW:5394.
2. **One route classifier** (§5).
   - **IxVM-C to adopt.** Make the kernel's route a function of the block's bytes, as IxVM-A's `check_const` calls `block_is_modeled`.
   - **Deletes:** the payload-presence route test (FC:509-516), the prior-models agreement checks (CV:4257-4300), `RouteAgree.lean`.
   - **Performance:** none cited.
   - **Coverage:** C1 and D1b, but D1b's "Route choice" section recommends **against** this, on the grounds that it would change IxCK's interface.
   - **NEW in substance:** IxVM-A is a working counterexample to D1b's cost argument.
3. **Native modeled `.proj`; no value rewrite** (§6).
   - **Adopt:** R11's and D6's recommendation. IxVM-A already implements it, with the type from the public constructor and an eligibility test.
   - **Deletes:** `tryProjRewriteDefn`, `projRecValueFO`, `findRecForStruct*`, `isModeledProjDefn`, IxCK `ProjRec`, the `valR` disjuncts, and `wProjDefnTarget? = none` in `PartitionCanonicalPreAnnot`.
   - **Performance:** none (R11 §5).
   - **Coverage:** R11, D6, D1b. Not new. The `eta/iPos` disagreement is already recorded as a "known divergence" in `MustReject.lean:176-177`. It should be re-labelled a fidelity defect, not "sound".
4. **One reader, one driver, no promotion** (§2, §8).
   - IxVM-A reads every constant through `get_ci` (owned or assumed, sharded or not) and checks an owned member even when its block is assumed.
   - IxVM-C has:
     - three declaration builders: `buildDeclsFromLoaded` (CV:8118), `buildOwnedDeclsAt` + `checkOwnedPreSlotsAt` (CV:9236, 7840), and `stepAssumedAt` + `buildAssumed*Cis` (CV:9141, 8433-9112), the last of which re-derives caps and rules;
     - two kernel drivers (CV:11103 vs 9375);
     - promotion (PV:1684, CV:9113).
   - **Adopt:** one builder used for every mode, and one interleaved driver (the self-contained case is the empty frontier).
   - **Deletes:** the self-contained/compositional split, promotion, and the assumed-builder lemma family that D5 (b) plans.
   - **Coverage:** D5 (b) covers assumed versus owned only.
   - **NEW:** the self-contained/compositional *owned* twin, the twin driver, and the fact that IxVM-A needs no promotion at all.
5. **Native-primitive gating is mode-independent** (§9).
   - **IxVM-C fact:** extended Int/BitVec/String natives are enabled **only** on the compositional path (validators 4 and 11), never self-contained (FC:610, CV:9384-9386). The riskiest fast path therefore lives on the path that has `theorem: none` and the `PrimEnableValidND` seam.
   - **Adopt:** either disable them on the compositional path too (D5 (d) fallback; self-contained runs already do without them, so this is a known-feasible configuration), or gate them identically in both modes.
   - **Performance:** no measurement in the tree.
   - **Coverage:** D5 (d) covers the seam.
   - **NEW:** the mode asymmetry.
6. **Advice-closure checks are unconditional** (KM:873-1025).
   - **IxVM-C fact:** they run only when asm ≠ ∅ (PV:902-935). Self-contained soundness then rests on the kernel's install order.
   - **Adopt:** run them always. This is cheap.
   - **NEW (low).**
7. **No recursor synthesis.**
   - **IxVM-C fact:** `synthRecIfMissing` and its whnf fallback (CV:3326-3400) exist because an IxCK `indDecl` needs a recursor. IxVM-A checks an inductive without one.
   - The kernel re-checks the synthesized recursor, so the risk is low. It is still a declaration not read from any record.
   - **NEW (low).**
8. **Fidelity theorem; covered regardless of advice** (§11).
   - IxVM-A states `KeptIn`/`StoredAs` for every claimed constant, for every hint and payload.
   - IxVM-C states consistency, and needs `p.advice = []` for its CheckEnv no-False corollary.
   - **Coverage:** D1, D1b, IX-19, M9, L15. Not new.
9. **Partition statement without channel hypotheses** (§8).
   - **Coverage:** D5 (b), R9-2, L25. Not new.
   - It follows from item 1: with address keys there is no channel to agree on.
10. **Deterministic absence** (§2).
    - IxVM-C's `Store.absent` and the lenient `checkProjTargetAssumedModeledStore` (PV:1507) give the prover a choice that IxVM-A does not offer.
    - **Coverage:** R1, which judged it neutral.
    - **Candidate deletion:** fail closed when an assumed record that the run consults is absent.

## B. Where IxVM-C is stronger

1. **Raw block references.**
   - IxVM-C never keys anything by a `muts` address, so its theorem needs no `NoBlockAssumedRef`.
   - IxVM-A skips the assertion for assumed addresses (KC:486-490); this is L17.
   - **NEW refinement of L17's fix.** `NoBlockAssumedRef` (SB:167-175) quantifies over **every record the run hashed**. Making the KC:487-490 assertion unconditional does not cover:
     - records hashed lazily by `get_ci` during inference, such as assumed constants (`KernelInfer.lean:82`), whose references `env_walk` never visits;
     - references skipped as `walk_covered` (KC:484, 492).
   - I could not settle by reading whether the proof of `circuitShardedComposed` needs the hypothesis for those records.
   - If it does, either restate the hypothesis over walked records only, or reject a `Muts` reference at conversion time.
   - Note that IxVM-A already asserts unconditionally for advice inner records (KM:1003-1015), so its own policy is inconsistent.
2. **Unsafe and partial records.** IxVM-C refuses every loaded one. IxVM-A carries unsafe-mode checking (the `u` flag in KK `check_const`) for walks that start from an unsafe origin.
3. **Owned user axioms.** IxVM-C refuses them (FC:469-500). IxVM-A admits them (KR:268-282; KC:854-880), but no theorem covers them (`InScopeTyping` excludes `axioms ≠ none`). IxVM-A carries a feature its theorem does not cover.
4. **Deterministic advice.** IxVM-C reads one payload per block (PV:141). IxVM-A must defend against a payload that changes per call (KM:18-21).
5. **Validator 3 and 10 natives.** IxVM-C uses no non-Nat natives under these validators (CV:8396-8400). IxVM-A relies on group-ordered validation.
6. **One kernel with `ixck`.** IxCK's theorems serve both the out-of-circuit and the in-circuit checker. IxVM-A is a second kernel, with ≈ 511k proof lines.
7. **Completeness.**
   - IxVM-C accepts `eta/control-iLone` and whnf-hidden native shapes.
   - IxVM-A accepts the `String`/`String.ofList` shard fixtures that IxVM-C rejects (`docs/claims.md:165-171`), and modeled `.proj` outside projection definitions.
8. **Testability.** IxVM-C's verifier is a pure Lean function; `Fixtures.lean` has 127 `#guard`s on `verify`. IxVM-A needs an Aiur interpreter or the Rust host.

## C. Differential oracle

**What exists today.**

| Run | What it compares |
|---|---|
| `ci.yml:1757-1777` | Runs the full `ci:ixvm` tier on IxVM-A. Seven suites (`ixvm-must-reject`, `exploits-full`, `arena-full`, `decision-roles`, `io-ingress`, `claim-safety`, `codec`) also run on IxVM-C via `IX_IXVM_HARNESS_BACKEND=ixvm-c` (`Tests/Ix/IxVM/Harness.lean:56-73, 521-528`). Both are compared with **fixed expected verdicts**, not with each other. |
| `ixvm-differential` (`Tests/Ix/IxVM/Differential.lean`, manual) | IxVM against Lean's kernel on honest corpora only |
| `Scripts/CheckIxckDifferential.lean` | Lean against `ixck` |

**Not cross-run.**
- IxVM-A suites never run on IxVM-C: `ixvm-exploits` (the PR tier), `arena`, `model-advice`, `modeled-proj`, `shape-guards`, `synthetic-regressions`, `user-axioms`, `eval`, `safe-references`, `recursor-parent-route`, `kernel-checks`, `primitive-chips`, `field-reduction`, `binding-*`, `definition-dependencies`, `tagn`, `circuit-verdict`, `pw-circuit`.
- Fixtures never run on IxVM-A: IxVM-C's `Fixtures.lean`, including the C1 regression controls.
- Known divergences are written in two separate places (`MustReject.knownDivergences`, `docs/claims.md:165-171`), and neither is checked against the other.

**Cheapest gate: no proving, no circuit.**

1. **Common input.** IxVM-A's `ClaimWitness` IO buffer maps one-to-one onto IxVM-C's `Fixtures.Frames` / `VerifyParams`:

   | IxVM-A channel | IxVM-C field |
   |---|---|
   | 0 | claim |
   | 1 | trees |
   | 2 | consts |
   | 3 | hints |
   | 4 | blobs |
   | 6 | roles |
   | 7 | advice |

   (`Fixtures.lean:62-82`; `Ix/IxVM/ClaimHarness.lean:424`.) Write the two converters once, in `Tests`.
2. **Execution.**
   - IxVM-C: native `IxCCAiur.IxVM.verify` (`Fixtures.runVerifyOn`, :93), seconds per claim.
   - IxVM-A: `ixvm-proof test` in execution mode (`IX_AIUR_CIRCUIT_VERDICT=0`), or the Lean Aiur source runner (`IxVM_A.source.run verifyClaim`, `Statement.lean:213`).
   - Compare the accept/reject bits.
3. **Inputs, on PR:**
   - every case of every `Tests/Ix/IxVM` suite;
   - every `Frames` in `Fixtures.lean`;
   - a mutation pass on each honest model-advice case:
     - permute or swap slots;
     - change `lvls` by ±1;
     - point slots at loaded non-advice records;
     - drop or duplicate payload entries;
     - drop assumed records;
     - add a dead sharing reference to an assumed `muts`;
     - flip `isLarge`.
4. **Inputs, nightly:** a per-constant corpus (`Init`/`Std`, then sharded with `ix shard split`).
5. **Divergence register.** One named list replaces both current lists. Any disagreement not on it fails the gate. Each entry has a direction, a reason, and a link to `docs/claims.md`.

   | ID | Divergence | Disposition |
   |---|---|---|
   | D-1 | `eta/iPos`: C accepts, A and Lean reject | defect, to be removed |
   | D-2 | `eta/control-iLone` and the `Lone`/`LU` eta family: A rejects (no eta at a mutual block) | |
   | D-3 | Owned user axioms: C rejects | |
   | D-4 | Unsafe records reachable only from an unsafe origin: C rejects | |
   | D-5 | `String`/`String.ofList` synthesized dependencies: C rejects | |
   | D-6 | Modeled `.proj` outside projection definitions: C rejects | |
   | D-7 | whnf-hidden native shapes and def-hidden telescopes: A rejects | |
   | D-8 | Resource limits: C's fuel against A's 2^39 rows | completeness only |
   | D-9 | Validators 3 and 10 with non-Nat natives | verdicts should agree; times differ |

## D. Recommendation on roles (the decision is the owner's)

**Converge IxVM-C on IxVM-A's structure, mechanism by mechanism, in the order of list A.**
- Items A1-A3 and A5-A6 are each a deletion from IxVM-C, together with its hypotheses. None has a measured performance justification in the tree:
  - `docs/benchmarking.md` has no IxVM-A against IxVM-C comparison;
  - the in-tree reasons are IxCK's interface (D1b) and completeness, not cost.
- A4 (one builder, one driver) is the largest and most valuable.
- Where IxCK's block-granular interface blocks convergence (route choice, models as declarations), IxVM-A shows the interface is what has to change. That is an owner decision, not a proof obligation.

**Keep IxVM-A's sharded path and fix it, rather than disabling it** (contrary to D5 (e)). Reasons:
1. It is the only backend with an instantiated circuit-level capstone that the CLI cites.
2. Its partition statement needs none of the hypotheses that D5 found false or unenforced on IxVM-C.
3. The fix is small:
   - an unconditional `assert_not_block_ref`;
   - plus the lazily-hashed-record point of B1, or a restated hypothesis;
   - plus the same `ClosedShardPartition` extraction that IxVM-C's partition capstone needs anyway (D5 §0).
4. Above all, a second independent verifier is only worth its audit cost if it serves as the oracle of §C. Disabling its sharded path removes exactly the inputs (assumption frontiers, cross-shard advice) where C1 lived.

**Tension with the rules.** AGENTS.md's "no twin verifiers" rule argues for one backend in the long run. The evidence here says the survivor's *design* should be IxVM-A's, while IxVM-C's one-kernel-with-`ixck` property (B6) is worth keeping.
