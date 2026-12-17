# R1-ixvm-boundary: what a sharded IxVM leaf establishes, and lead A9-3

Tree: `/home/sam/repos/ix.audit-694` @ `3772dda3b`. Static review only; nothing was built or run.

Scope: one question. What does a LEAF proof of the in-circuit kernel establish about constants whose dependencies sit in other shards? And is every way a leaf can lean on something outside itself either re-checked in-circuit or exposed in the leaf claim?

Backends covered:
- **IxVM-C**, the default. The compiled root is `IxCCAiur.IxVM.verify` (`IxCCAiur/IxCCAiur/IxVM/PureVerify.lean:2141`). It runs the `*Store` collectors in `PureVerify.lean` plus the shared `ClaimVerify` builders and the IxCK `CoreFinal`/`FinalCheck` kernel.
- **IxVM-A**, handwritten Aiur: `IxVM_A/IxVM_A/Source/KernelClaim.lean`, `Ingress.lean`, `KernelInfer.lean`, `KernelCheck.lean`, `KernelRoles.lean`.

## Verdict on A9-3

**Not exploitable on either backend.** A crafted `.ixe` can make the host partition list another shard's raw `Muts` block address `B` as a leaf assumption. But no leaf proof can then be produced for a constant that actually uses `const B` (or `.proj B …`).

- **IxVM-C.** No `ConstantInfo` is ever installed under a key derived from a `.muts` address.
  - Block members are installed only under recomputed projection keys:
    - `mutMemberProjAddr` / `mutCtorProjAddr`: `ClaimVerify.lean:4556-4557, 4592-4593, 4654-4655, 4306-4307, 8723-8724`.
    - `buildAssumedMutsIndCis`: `ClaimVerify.lean:8477-8478`.
  - The only self-address install of a record is for standalone `.recr` (`:4293`) and singletons.
  - So the reference converts to `.const (.id B)` (`IxonWire.lean:4426-4441`), and `inferFinal` returns `.error ()` when `finalFind?` misses (`IxCK/Kernel/Checker/CoreFinal.lean:2093-2095`). `runInterleavedWith` then yields `none`, and `verifyCheckEnvStore` returns 0 (`PureVerify.lean:1935-1941`).
- **IxVM-A.** `env_walk_refs` does skip `assert_not_block_ref` for addresses in `asm` (`KernelClaim.lean:486-490`). But type inference of `Const(B)` calls `Ingress::get_ci(B)` (`KernelInfer.lean:81-88`; projections: `KernelWhnf.lean:137-139`).
  - `get_ci` has no `Muts` arm (`Ingress.lean:90-138`).
  - Aiur semantics on a missing arm is `throw .noMatchingArm` / `emit (.fail "no matching arm")` (`Aiur/Aiur/Eval.lean:52`, `Aiur/Aiur/Execution/Compile.lean:302`). So no satisfying trace exists.
- **Residual (Info, R1-1).** The theorem hypothesis `NoBlockAssumedRef` is still not discharged. It can be literally false on an accepted run, but only through references the kernel never resolves. Nothing false is accepted.

## Findings

### R1-1: `NoBlockAssumedRef` can be false on accepted IxVM-A runs, but only for kernel-dead references; no false statement results
- Severity: Info. Tag: DISCLOSED (the hypothesis is listed in `docs/claims.md:159` and in the policy text `Ix/Cli/ClaimPolicy.lean:615`).
- Confidence: confirmed for the rejection path. The "dead reference" witness is plausible: I did not check whether the Ixon decoder rejects unreferenced sharing entries.
- Locations:
  - `Ix/Cert/Aggr/IxVMAConditionalShardBridge.lean:161-175`
  - `IxVM_A/IxVM_A/Source/KernelClaim.lean:158-193`: `const_idxs_of` merges the refs of **every** sharing entry (`shared = const_idxs_exprs(sharing)`, line 162).
  - `KernelClaim.lean:473-499`
- What is wrong:
  - The hypothesis quantifies over every hashed record and every index in `usedRefIdxs`, and `usedRefIdxs` counts sharing-table refs whether or not any expression reaches them.
  - Example: an owned record carries an unreferenced sharing entry `Ref(i)` with `refs[i] = B`, where `B` is a `Muts` block in `asm` and is hashed because some live projection into `B` is used.
  - That record walks (`B ∈ asm`, so the assertion is skipped). The kernel never infers the dead entry, the run accepts, and `NoBlockAssumedRef` is false. `circuitShardedComposed` then does not apply to that run.
  - Any **live** use of `B` is rejected (see verdict), so the gap is "theorem not instantiable", not "false accept".
  - IxVM-C has the same over-approximation (`usedRefIdxsOfWConst` includes all sharing entries, `ClaimVerify.lean:2242-2254`). Its sharded theorem has no such hypothesis.
- Refutation attempts:
  - I looked for a block-ref assertion on assumed refs in IxVM-A: none.
  - I looked for an IxVM-A path where `Const(addr)` is typed without `get_ci`: `k_infer` (`KernelInfer.lean:81`) and the whnf, defeq and proj sites all call `get_ci`.
- Fix direction: assert `assert_not_block_ref` unconditionally in `env_walk_refs` (it costs one record load, and `B` is hashed anyway when it is a live projection owner). Then prove the hypothesis from the circuit instead of assuming it.

### R1-2: `--allow-custom-binding` silently disables the IX-7 literal-support and trust-anchor pins, even when a binding proof is supplied
- Severity: Low (non-default flag). Tag: DOC-MISMATCH. This confirms an observation A2 made in passing, with the exact control flow.
- Confidence: confirmed.
- Locations:
  - `Ix/Cli/ClaimPolicy.lean:758-760`: `checkPinnedLiteralRoles` returns early when `pol.customBinding` is set.
  - `Ix/Cli/ClaimPolicy.lean:836-841`: it is called only when `!pol.customBinding`.
  - `Ix/Cli/ClaimPolicy.lean:381-387`: with a verified `--binding-proof`, the role-table line prints "discharged by the verified binding proof for this table".
  - In-circuit, a Check/CheckEnv run checks `String.ofList`, `Char.ofNat` and the list constructors by **type only** (`IxCK/Kernel/Env/Indexed.lean:241-249`, `strLitSupportedIdx`).
  - `Ix/Cli/Options.lean:135`: the flag's help text.
- What is wrong:
  - Without the flag, a custom table with a verified binding proof is still pinned: `admitPinnedRoles .committed` rejects a moved literal-support role, or `--allow-custom-literal-support` warns and keeps `True`/`True.intro` pinned.
  - Adding `--allow-custom-binding` to the same invocation skips both checks and the warning. The output still says "discharged by the verified binding proof".
  - The binding proof checks role specifications, and those fix literal roles only by type. So string and character literals can then denote something other than Lean's `String.ofList`/`Char.ofNat`. `True`/`True.intro` are also no longer pinned on this path, unlike `ixck`'s `bindingGate` (A2).
- Scenario: `ix verify --binding-proof B --allow-custom-binding P`, where table T moves `String.ofList` to a same-typed definition. The proof verifies with no custom-literal warning. A theorem about string literals is accepted relative to non-Lean literal semantics.
- Refutation: the flag's help text mentions "custom literal class", but that is the separate `ctx.literalClass` bit. The default binding (`ctx.binding == default`) is unaffected.
- Fix direction: in `checkPinnedLiteralRoles`, drop `pol.customBinding` from the early return, or at least emit the same warning.

### R1-3: The IxVM-C circuit never uses the claim's `axioms` tree beyond Merkle authentication; axiom accounting rests on IxCK's owned-axiom gate plus discharge
- Severity: Info.
- Confidence: confirmed.
- Locations:
  - `IxCCAiur/IxCCAiur/IxVM/PureVerify.lean:223-226` (`axiomsTreeOkStore`, only `loadAssumptionTreeStore …).ok`), called at `:1748, 1851, 1967`. No other use of `pCtx.axiomsAddr`.
  - Owned-axiom gate: `IxCK/Kernel/Checker/FinalCheck.lean:469-500`. It accepts only `Quot.sound` (canonical), pinned `propext`/`Classical.choice` (`stdAxiomOkIdx`, `IxCK/Kernel/Env/Indexed.lean:614`) and `sorryAx` (installed **nothing**). Anything else is `.error`.
  - Assumed axioms: `ClaimVerify.lean:8799-8820` installs any authenticated `.axio` record as `axiomInfo`. The honest-scope note in `PartitionGlue.lean` header §5 says this is not cross-checked against the axioms tree.
- Effect:
  - An IxVM-C leaf can never own a user axiom. Its claim's `axioms` field is a prover-supplied, merely authenticated tree, so it can over-report but cannot hide one.
  - A user axiom can enter an IxVM-C leaf only as an assumption, and no IxVM-C leaf can discharge it. A root with `assumptions = none` therefore cannot depend on a user axiom unless an IxVM-A leaf owns it. IxVM-A requires every owned non-standard axiom to be in `ctx.axioms` (`KernelCheck.lean:3994-4007`, `KernelRoles.lean:1672-1688`; `validate_user_axioms` at `:268-282`, `assert_axiom_roles_bound` at `:348-356`), and joins union the trees.
- Answer to the brief's Q5: the in-circuit exclusion of inert constants is real on both backends (see "Answers"). Without `--ixe/--ixes`, a closed root cannot contain a `sorryAx` or native-eval user, so the "standard three only" line is not falsified by that route. A9-1 (silent exclusion from the subject set) remains a host and statement-wording issue only.

## Answers to the sub-questions

### Q1. How a leaf obtains a dependency's type; what each reference kind evaluates to
- **IxVM-C.** Every constant the run installs comes from bytes in `VerifyParams.consts` read via `Store.readAuth`, which hashes them and compares with the key (`PureVerify.lean:114-123`). Types and definition bodies of assumed constants are therefore authentic. Only their well-typedness is assumed: they are installed by `advanceAssumedListFinal`, and pre-annotated types are not re-inferred (`ClaimVerify.lean:4888-4899`).
  - Assumed theorems are installed thm-blind with a placeholder value (`:8850`, `:8676`). This is consistent with IxCK's theorem-blind kernel, and the IxCK checker rejects a placeholder.
  - Per kind, when **assumed** (`collectAssumedNodeStore`, `PureVerify.lean:1134-1351`; `stepAssumedAt`, `ClaimVerify.lean:8957-9011`):
    - `defn`: type and value, so delta-unfolding uses the authentic body.
    - `thm`: type only.
    - `opaque`: becomes `axiomInfo`.
    - `axiom`: `axiomInfo`; `Quot.sound` must pass `verifyAssumedQuotSoundPin`.
    - `quot`: pinned `quotK.declsA` (`verifyAssumedQuotPin`).
    - `iPrj`/`cPrj`: nothing for the projection itself. The owner block is entered and, if loaded, installed by `buildAssumedMutsIndCis` under recomputed keys. Basis kinds must match canonical blocks.
    - `rPrj`: inline recursor via `buildAssumedInlineRecCis`. Allowed only for a non-modeled one-inductive block with no definitions (`:1190-1229`).
    - `dPrj`: member `idx` of the block must be a `.defn`, and the block must be all-definitions (`:1230-1287`, `ClaimVerify.lean:8633-8705`).
    - `recr`: authentic rules, with a basis pin where applicable.
    - raw `muts`: members only, under projection keys. A direct reference does not resolve (see verdict).
  - When **owned**: `buildOwnedDeclsAt` (`ClaimVerify.lean:9052-9142`) emits declarations that the IxCK kernel checks.
    - An owned projection whose block is assumed is rejected (`:9090-9102`) unless the block is a one-inductive non-modeled block promoted to owned and fully checked by `checkNativeFast` (`blockPromotedToOwned`, `:8929-8938`).
  - **Neither owned nor assumed:**
    - Strict CheckEnv: rejected by `collectOwnedSetEnvStoreFuel` (`PureVerify.lean:1013-1025`) and by `collectStoreFuel`'s `ownedOk` (`:1433-1441`).
    - Check, or a non-strict edge: the record is loaded and checked as owned.
  - **Not loaded:**
    - An owned node that is absent fails (`readConst` returns none, `:1464-1477`).
    - An assumed node that is absent is skipped (`isAssumed0 && s.absent`, `:1454-1457`) and never installed, so any kernel use fails at `inferFinal`.
- **IxVM-A.** Assumed constants are not walked (`env_walk`, `KernelClaim.lean:420-424`). The kernel obtains every referenced constant on demand through `Ingress::get_ci` → `load_verified_constant`, which reads channel 2 and checks the bytes with `Blake3::verify_bytes_against` (`Ingress.lean:13-23`). Types and bodies are authentic, and omission is impossible because the IO read fails.
  - `get_ci_dprj` / `get_ci_iprj` / `get_ci_cprj` / `get_ci_rprj` select member `idx` and match only the right kind (`Ingress.lean:143-228`). A wrong kind or index has no matching arm and fails.
  - "Neither owned nor assumed": a CheckEnv walk with assumptions asserts membership in the owned set (`KernelClaim.lean:426-431`). A Check walk checks the record.

### Q2. Prover-chosen loading (`VerifyParams`, shard scoping)
Every kernel decision that depends on loaded content fails closed or stays neutral when the content is absent (IxVM-C):

| Decision | Behaviour when absent |
|---|---|
| Constant lookup (infer) | error |
| Delta unfolding | stuck, so fewer defeqs; can only reject |
| Struct eta, unit-like, K, projection tables | caps exist only on an installed `indInfo`; absent means not eta, so it can only reject |
| Recursor iota | no rules, stuck |
| `Nat` literal acceleration | requires `natOpStored` (role-keyed `defnInfo` present, `IxCK/Kernel/CoreDefs.lean:968-971`); absent means no acceleration |
| `natOps` with assumed `Nat` ops | disabled unless validator 4/11 (`ClaimVerify.lean:9157-9159`, `IxCK/Kernel/Rules/PrimEqn.lean:123-138`) |
| Nested-container / modeled checks (`preloadBlockRefsStore`, `blockIsModeledWithPreloadStore`, `preloadIndRefsStore`) | fail on absence (`PureVerify.lean:459-467, 506-530, 973-995`) |
| `checkProjTargetAssumedModeledStore` | treats an absent target as "not modeled" (`:1506-1507`). Neutral: no promotion occurs, so an owned recursor or projection definition over an assumed modeled block is then rejected by `buildOwnedDeclsAt` (`:9080-9089`), or `tryProjRewriteDefn` returns `none` and the original value is checked |

Two prover-controlled inputs are not hashed:
- Reducibility `hints` (`PureVerify.lean:145-149`, capped below 2^56): heuristic only. The IxCK theorems hold for every hint function (A2).
- Model `advice` (`:141`): the advice blocks become owned and are kernel-checked.

The Rust shard scoping in `lazy_assumed.rs` only changes which entries are supplied, so the circuit bounds it.

### Q3. Assumption set
- The set is **supplied in the claim** (host frontier) and **Merkle-authenticated in-circuit** (`loadAssumptionTreeStore`, `PureVerify.lean:201-220`; IxVM-A `KernelClaim.lean:381-397`).
- Completeness is **enforced in-circuit**: under CheckEnv with assumptions, every used reference, owner block and literal implicit dependency of an original subject must be in `asm`, in the subjects, or in checked advice. Otherwise the run fails (IxVM-C) or the reference is walked and must be owned (IxVM-A).
- Not listed, but read:
  - transitive dependencies of assumed constants (IxVM-C `fromAssumed` edges, `mkAssumedWorkItems` at `ClaimVerify.lean:9268-9271`; IxVM-A lazy `get_ci`);
  - checked non-subject extras: implicit literal and evidence dependencies, advice blocks. These are owned and checked, not assumed.
- This is sound by induction, using F52 one-directional discharge (A9-4) plus content-address acyclicity. Each assumed `a` is a subject of some leaf, which lists or checks `a`'s own dependencies.

### Q4. Blocks, projections and recursors
- IxVM-C recomputes every member key from (block, position, kind[, cidx]), so a projection reference resolves only if its address equals the canonical projection hash of a member of the right kind.
  - A non-canonical assumed `dPrj` record installs an alias with the same type and value under its own key (`ClaimVerify.lean:8636`), which is harmless.
- Mixed ownership:
  - Owned projection, assumed block: rejected unless the block is promoted and checked as a unit.
  - Owned block, assumed projection: the projection installs nothing (`:8985`), and the block's own declarations serve.
  - Owned `rPrj`/`dPrj` into an assumed block: always rejected.
  - Modeled (≥2-inductive or nested) assumed blocks become owned only through `promoteAssumedModeledLoopStore`, which re-verifies witnesses (`PureVerify.lean:1681-1726`).
- IxVM-A checks `Muts` blocks as a unit (`check_muts_all`) when the block itself is walked. An owned projection with an assumed block only `run_check`s the member, and the block is listed in `asm`.

### Q5. Inert constants (in-circuit)
- **IxVM-C:**
  - an inert seed is refused (`anyAddrIsInertRole`, `PureVerify.lean:1865`; Check `:1754`);
  - an inert record reached as an assumption is refused (`collectAssumedNodeStore`, `:1139`; `stepAssumedAt`, `ClaimVerify.lean:8964, 9009`);
  - an owned `sorryAx` is accepted by `checkDeclTrieFinal` but installs nothing (`FinalCheck.lean:499`), so every user fails at `inferFinal`;
  - an assumed inert constant that is absent is not installed;
  - compiler-trust keys are refused in `thmDecl`/`opaqueDecl`/`axiomDecl` (`FinalCheck.lean:446-487`).
- **IxVM-A:** `assert_claimable` (`KernelClaim.lean:748-780`), and `assert_ref_allowed` on every walked reference (`KernelRoles.lean:1721-1728`).
- In both backends, a transitive `sorry` user can only be assumed, and its owner leaf cannot accept, so a closed root cannot contain it. Native-eval `_native.*.ax` axioms are ordinary user axioms in-circuit (see R1-3); the host's name-based classification (A14-3) only fails closed here.

### Q6. Role binding
- The role table is authenticated from the claim's binding digest (`loadRoleTableStore`, `PureVerify.lean:254-263`; `checkWRoleTable` rejects duplicate addresses, `IxonWire.lean:3793-3802`). `keyOfAddr` renames bound addresses to role keys.
- Content pins in-circuit:
  - basis blocks: `isCanonicalBasisMutsBlock` / `basisBlockMatchesKind`;
  - quotient: `verifyAssumedQuotPin`, `quotPinHitFO`;
  - standard axioms: `stdAxiomOkIdx`;
  - owned `Nat` ops: the IxCK `natOpGuard` at install;
  - assumed `Nat` ops: acceleration off for validator 3/10;
  - Int, BitVec and String primitives: off for validator 3/10 (`validatorAllowsNativePrims`).
- Literal-support roles are pinned **only** by host policy (R1-2).
- The full role equations and shapes are checked only on Binding claims (`verifyBindingStore`, `PureVerify.lean:2054-2102`).

### Q7. IxVM-C entry and differences from `ixck`
- Entry chain: `verify` → `verifyClaimStore` → `verifyCheckEnvStore` → `prepareCheckEnvStore`, then either `runInterleavedWith` (with assumptions) or `runCertifiedKernelTrie` (without), then `seedsStored` (`PureVerify.lean:1831-1941`; `ClaimVerify.lean:9144-9204, 10910-10919, 12038-12057`).
- The kernel itself is IxCK's (`checkDeclsTrieFinalLoop`, `checkNativeFast`, `checkModeledFO`).
- Differences from `Ix.Kernel.Admission.checkBytesWith`:
  1. A separate Ixon wire reader and converter. Fidelity for mutual members is the disclosed IX-19.
  2. Assumed installs with authentic but unchecked content, and prover-omittable absent assumptions.
  3. Theorem-blind assumed theorems.
  4. Channel-7 model advice and `modelKeys` renaming.
  5. `tryProjRewriteDefn` and `synthRecIfMissing` (aux-key recursor), both mirrors of IxCK frontend code whose results the kernel re-checks.
  6. Every loaded unsafe or partial-definition record is refused, owned or assumed (`wConstIsUnsafe`, `ClaimVerify.lean:2575-2615`). This is stricter than IxVM-A.
  7. User axioms are never admitted as owned (R1-3).
- I found no difference that makes the circuit accept a single self-contained check that `ixck` rejects. I did not prove the absence of such a difference for the model-advice path (see Coverage).

## Boundary assumptions
- The aggregation circuit enforces F52 one-directional discharge, equal binding/spec/validator, and axiom-tree union at joins (`MultiStark/MultiStark/Modules/Aggregation.lean:403-499, 755-800`; A9, A14). Leaf soundness for dependencies that are read but not listed depends on it.
- The Aiur semantics for a missing match arm (failure) carries over to the compiled IxVM-A circuit. IxVM-A relies on it pervasively for kind and index validation.
- The `ConditionalSound` / `PartitionGlue` proofs (assumed-builder coherence, including inductive caps, projection guards and `Nat`-op guards) are kernel-checked. I spot-checked `buildAssumedMutsIndCis` caps and guards against `checkNativeFast` (`IxCK/Kernel/Checker/NativeFast.lean:1304-1336, 1508-1526`). The all-zero guards for result sorts that are not identically zero are justified by the field-sort ≤ result-sort rule for non-Prop sorts (`levelIsZeroFO`, `EqFast.lean:218`).
- The default role table binds `sorryAx` and the compiler-trust roles (inert detection is by role).

## Verified sound
- Raw-`Muts` references are rejected on both backends (verdict).
- Projection kind and index validation against block bytes: by recomputed key in IxVM-C, by single-arm match in IxVM-A.
- Absent assumed constants are never installed, and absent owned ones fail.
- The assumption tree is Merkle-checked with trailing bytes rejected, and a subject must not appear in `asm`.
- Strict CheckEnv dependency enforcement, and no owned-to-assumed downgrade: `ownedSet` is precomputed before the second pass, and `ownerInAdvice` keeps advice projections owned.
- Owned projections never install from an assumed block unless the block is promoted and fully checked.
- `seedsStored` uses the unmodified `keyOfAddr`, so a subject remapped by model keys fails closed.
- Unsafe and partial records are refused (IxVM-C: all loaded records).
- Inert constants are refused in-circuit on both backends.
- `Nat` acceleration is gated, and Int/BitVec/String primitives are off for validator 3/10.
- An IxVM-C owned axiom must be a pinned standard axiom. An IxVM-A owned axiom must be standard or in `ctx.axioms`.

## Coverage
- **Read in depth:**
  - `PureVerify.lean` lines 1-560 and 831-2142;
  - `ClaimVerify.lean`: `stepAssumedAt`, `buildOwnedDeclsAt`, `planInterleavedLoop`, `runInterleavedWith`, `buildAssumedSingletonCis`, `buildAssumedOneMutsDefnCis`, `buildAssumedMutsDefnCis`, `buildAssumedMutsIndCis`, `convertMutsIndBlock`, `convertMutsDefnBlock`, `convertModelRecBlock`, `tryProjRewriteDefn`, `synthRecIfMissing`, unsafe and inert helpers, `seedsStored`;
  - `IxonWire.keyOfAddr*` and `checkWRoleTable`;
  - IxCK `inferFinal` (const case), `checkDeclTrieFinal`, `stdAxiomOkIdx`, `natOpStoredOk`, `ProjTable`, `checkStructFieldSortsIFast`;
  - IxVM-A `KernelClaim.lean` lines 1-900, `Ingress.lean` in full, `KernelInfer` const case, `check_const` axiom case, `axiom_standing`, `walk_covered`, `assert_ref_allowed`;
  - `IxVMAConditionalShardBridge.lean` lines 1-260;
  - `ClaimPolicy` `refusal`, `typingConditions`, `checkPinnedLiteralRoles`, `admit`.
- **Skimmed:** the headers of `ConditionalSound`/`PartitionGlue` (proofs not reviewed); `loadModelAdviceStore`; `verifyOneModelWitnessStore`.
- **Not reviewed:**
  - the channel-7 `modelKeys` remapping in depth (whether a payload can map a non-advice address to a model key in a harmful way). `insertSimpleModels` does not require model addresses to be in `pHead.advice`; only `noRoleBoundInModelKeys` and the closure checks constrain it. This is a candidate for a follow-up review.
  - the `*Circuit` twins in `ClaimVerify.lean`, which are not on the compiled `verify` path per A6;
  - Rust `lazy_assumed.rs`;
  - `buildAssumedStandaloneRecCis` / `buildAssumedRecRules` bodies;
  - IxVM-A `KernelCheck` inductive and recursor checks;
  - whether the Ixon decoder rejects unreferenced sharing entries (R1-1's witness).
