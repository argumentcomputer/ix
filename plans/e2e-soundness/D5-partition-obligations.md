# D5: Partition obligations (a)–(f) for the sharded/aggregated accept path

Tree: `/home/sam/repos/ix.e2e-soundness` @ `bd5dc3815` (05f10abcd + 3; untracked `RouteAgree.lean`,
`ModeledProjProbe.lean`). Read-only review: nothing was built or executed.

Abbreviations:

| Short | Path |
|---|---|
| `AGG` | `MultiStark/MultiStark/Modules/Aggregation.lean` (executed `ix_aggr` circuit body) |
| `PG` | `IxCCAiur/IxCCAiur/IxVM/PartitionGlue.lean` |
| `PC` | `IxCCAiur/IxCCAiur/PartitionCoherence.lean` |
| `CS` | `IxCCAiur/IxCCAiur/IxVM/ConditionalSound.lean` |
| `CIA` | `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMAggrE2E.lean` |
| `FAE` | `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMFixedAggrE2E.lean` |
| `PV` | `IxCCAiur/IxCCAiur/IxVM/PureVerify.lean` |
| `CV` | `IxCCAiur/IxCCAiur/IxVM/ClaimVerify.lean` |
| `AV` | `Ix/Aggr/Verification.lean` |

This builds on D1b and D4:

- From D1b: plain readings over `reachEnv`, hints erased from meaning, and the executed
  `slotsUnreachableB` check. D1b's partition target is `hΩ hPart hDag` with `hChan` deleted.
- From D4's ledger: P-3, P-4, P-5, P-6, G-12, and REPORT L15/L17/L25.

---

## 0. Main finding: acyclicity is positional and already executed

The aggregation circuit already enforces a left-to-right discharge discipline, and this does not
depend on content addressing. Every partition hypothesis about "DAG order" can therefore be derived
from the executed `ix_aggr` accept.

**What the executed code does.**

- `aggr_next_assumption` (`AGG:374`) merges the left and right assumption lists. It tags each
  candidate with its source: 0 = left only, 1 = in both, 2 = right only.
- Flat pair (`aggr_pair`, `AGG:737`), via `aggr_assert_difference` (`AGG:404`):
  - only a source-2 candidate that `aggr_seek_subject` finds in the **left** subjects may be dropped;
  - every source-0 and source-1 candidate must appear in the output assumptions;
  - so right subjects never discharge left assumptions.
  - The same function also checks:
    - `disjoint(Sl, Al)`;
    - `disjoint(Sr, Ar)`;
    - `disjoint_union(Sl, Sr, Sout)`.
- Structural pair (`aggr_pair_structural`, `AGG:777`), via `aggr_discharge_choice` (`AGG:448`):
  - choice 1 (discharge) requires `source == 2`;
  - it requires a Merkle path from `aggr_leaf_hash(candidate)` (`AGG:158`, domain byte `0x00`) whose
    final step has side 1 with sibling `right_root`;
  - so the candidate is proven to lie in the **left** subtree of
    `output_root = aggr_node_hash(left_root, right_root)` (`AGG:152`, domain byte `0x01`);
  - choice 0 carries the candidate forward;
  - shared and left-only candidates are always carried.
- Other shapes do not touch assumptions:
  - `aggr_discharge_binding` (`AGG:816`) changes only the validator (4 → 3) and keeps the root and
    assumptions;
  - cross-binding, catalog, and Shape 18 Mode 2 (`AGG:920,962,978,2003`) require `asm == None`;
  - the range shapes (`AGG:1190-1270`) split one IxVM STARK proof and output the same 10-word
    `verify` claim, so they act as a leaf.

**Invariant.** It is proved by induction over the aggregation tree, using only the facts above.

> For a node covering in-order leaves ℓᵢ..ℓⱼ:
> - `S(node) = ⋃ S(ℓₖ)`;
> - `A(node) ⊆ ⋃ A(ℓₖ)`;
> - for every `a ∈ A(ℓₖ) \ A(node)` there is an `m` with `i ≤ m < k` and `a ∈ S(ℓₘ)`.

Proof of the step for pair(L, R) and `a ∈ A(ℓₖ) \ A(out)`:

- If ℓₖ ∈ L: `A(L) ⊆ A(out)` (left-preserved), so `a ∉ A(L)`, and the induction hypothesis on L
  gives the `m`.
- If ℓₖ ∈ R and `a ∉ A(R)`: the induction hypothesis on R gives the `m`.
- Otherwise `a ∈ A(R) \ A(out) ⊆ S(L)`. Every leaf of L is left of every leaf of R.

This is exactly `AV:115` `JoinRel` (`left_preserved`, `discharge_right`) plus in-order leaves. **No
`WellFounded Dep` is needed (P-6).** The leaf contract "A valid ⇒ S valid" composes by `JoinRel`
alone:

- `AL ⊆ Aout` gives SL;
- `AR \ Aout ⊆ SL` gives SR.

**Cyclic input.** Take A = (S={Y}, A={X}) and B = (S={X}, A={Y}).

- `pair(A,B)` gives S={X,Y}, A={X}: Y is discharged by A, but X is shared-direction and carried.
- `pair(B,A)` gives S={X,Y}, A={Y}.
- Neither order yields an unconditional root.
- The conditional root is sound under the conditional meaning (§3).

**Minor finding.** No check enforces `disjoint(Sout, Aout)` at the flat or structural output.

- It is not exploitable: the next pair rejects it via `disjoint(Sl, Al)`, and a root with S∩A ≠ ∅ is
  still conditionally sound.
- It is cheap hygiene. It is optional, and it rotates the aggregation key.

**Duplicate subjects across structural children are allowed** (no subject-disjointness check at
`AGG:777`). They are harmless: the same address means the same bytes unless BLAKE3 collides, and the
glue uses the idempotent install `LeafStep.ownedIdemp`.

**What is missing in Lean is extraction, not a check.**

- `Refine/Aggr/FixedPair.lean` `Pair` (`:96`) discards the set-level facts (the `_ _ …` binders at
  `:153` for pair and `:163` for structural).
- `FixedTraversal.TreeSummaryValid` (`:517`) holds no subject/assumption relations.
- `TreeSummary.leaves` (`:507`) is already in-order (`sum1.leaves ++ sum2.leaves`).
- Refinement lemmas already exist for:
  - `aggr_assert_difference` (`Refine/Aggr/ShapesDiff.lean:232,317`);
  - `disjoint`, `disjoint_union` (`ShapesUnion`);
  - `load_canonical_tree`, `parse_check_env`, `node_hash`.
- I found **no refinement of `aggr_assert_structural_difference` / `aggr_discharge_choice`**. This is
  by grep only; see §7.
- The mirror `AggregateSpec.structuralJoinRel_of_checks` (`:4732`) exists over `AggregatePure`.

---

## 1. Per-obligation analysis

### (a) `PartitionDagClosed` and the hidden `TopoShardOrdered`

**Definitions.**

- `PG:14973` `ShardDagClosedAt` covers:
  - owned-decl freshness against `OwnerLeafBefore` (`PG:14916`: the owner is the binding leaf or some
    `j < i`);
  - for assumed steps:
    - `ConstResolvesIn`;
    - projection-table first arrival;
    - owner provenance (`∃ stOwn envOwn, OwnerLeafBefore ∧ envOwn.find? c.name isSome`);
    - projection-table sync;
    - Nat-op deps.
- `PG:15021` `ExecDagClosed` and `PG:15027` `PartitionDagClosed`.
- `PC:694` `TopoExecDAG` and `PC:820` `TopoShardOrderedCore := ∃ X_fin, TopoExecDAG …`. This
  *assumes the glued environment exists*.
- `PC:832` `TopoShardOrdered`.

**Consumers.**

- `PC:770, 1386, 1422, 1463, 1519, 1542, 1591, 1688, 1785` and the move1 bridges at `PC:1822-2275`.
- `PG:16624` `partitionMove1DAG_of_dagClosed`, `16639`, `16655`, `16672`, `16709`, `16755`,
  `16802`, `16853` `gluePartition_move1_VSet_canonical`.
- `CIA:2427` `PcdTreeClosedPartition.dag_closed` (`:2448`).
- `CIA:2651/2680` (`hTopo`), `2696`, `2720`.
- `CIA:3266` `shardedPartitionMove1CanonicalOutcome_of_not_fullFails` (`hDag :3278`).
- **The failure event `CIA:3834` `PcdCompiledLeafShardedTopoFails`** has `(∀ … TopoShardOrdered)` as
  a conjunct. That is a hypothesis hidden in a failure event, which AGENTS.md §2 forbids (P-5).
- `CIA:3614, 3734` (`…CoherentRootFails`, `…TopoRootFails`).
- The sharded capstone family at `CIA:5901, 6048, 6215, 6439, 6609, 6741, 7765-8472`.

**Real-world fact.** Every assumption of leaf i is owned by an earlier leaf (or by the binding), and
the owned decls of leaf i are not yet installed.

**Who controls it.** The prover chooses the leaf set, their order, and the tree shape.
`CIA:2427 entries` is a free list of leaves found anywhere in the PCD tree. It is not tied to the
root's in-order leaves. `PG:5994` `VerifiedPartition.shards` is likewise an arbitrary list.

**Already enforced in executed code.** All of the following, but it is not extracted:

- the positional discharge (§0);
- per leaf, `owned ∩ asm = ∅` (`PV:1879`) and `owned ∩ assumedSet = ∅` (`PV:1910`);
- Nat-role implicit deps loaded for assumed consts (`PV:1129` `implicitDepsForAssumedConst`);
- `ConstResolvesIn` follows from the assumed-closure walk (`PV:1407 collectStoreFuel`: children of
  assumed nodes are `fromAssumed`, i.e. loaded and installed).

**Fix: class (i).** Derive it from executed checks.

1. Extend `FixedPair.Pair` with `rel : JoinRel` (flat) / `StructuralJoinRel` (structural) on the
   decoded claim bytes. Use the existing `assert_difference_refines`, the `disjoint*` lemmas, and a
   **new** `assert_structural_difference_refines` for `AGG:448`.
2. Add to `TreeSummaryValid` the field
   `discharged : ∀ k a, a ∈ A(leaves[k]) → a ∉ A(root) → ∃ m < k, a ∈ S(leaves[m])`, proved by the
   §0 induction.
3. Replace `PcdTreeClosedPartition.entries` and `dag_closed` with `TreeSummary.leaves` from
   `FixedTraversalRooted.extract_tree_rooted`. `VerifiedPartition.shards` then *is* that list.
4. Owner provenance becomes: `m < k` and `a ∈ S(leaves[m])`, so `a` is installed in `X_{m}` by the
   glue fold.
5. Freshness is **unnecessary**:
   - glue with `installIdempSpec`, which uses `LeafStep.ownedIdemp`;
   - the same address means the same bytes, short of `PartitionLoadedCollision`;
   - the same bytes mean the same plain reading under D1b.
6. Projection-table first-arrival/sync becomes a property of the single deterministic builder
   (see (b)).

`TopoShardOrdered` and `TopoExecDAG` are **deleted**. The glue `X_final` is *constructed* by the
fold over in-order leaves; it is not assumed.

### (b) `PartitionCanonicalPreAnnot`

**Definition.** `PG:15234`. Every non-basis assumed step must satisfy all of:

- it is `.defn` with `wd.kind = .defn`;
- `wProjDefnTarget? = none` (`:15258`);
- `addrModelLookup = none` (`:15259`);
- an `OwnerLeafBefore` owner loaded it;
- every ref is loaded in both leaves;
- `stOwn.blobs = st.blobs` (`:15265`);
- either F42 `checkOwnedPreSlotsAt` holds in the owner (`CV:7840`), or a hasLet-free pre-annotated
  form exists in `envOwn`.

Related: `PG:15142 checkOwnedPreSlotsAt_defn_eq`, which needs `hNoMod :15151` and
`hNoProj :15152`.

**Consumers.**

- `PG:15293 crossEnvKernelEvalAgree_of_canonical`, `16655`, `16853`.
- `CIA:2720` and `3266` (`hCanon :3283`).

**Finding: the hypothesis is false for honest runs.** It requires *every* non-basis assumed step to
be a plain `.defn`. Any leaf that assumes any of the following falsifies it:

- an inductive block, ctor, or recursor (e.g. a user `structure`, or `List` when it is not basis);
- a theorem, axiom, or opaque;
- a projection-shaped defn.

So `gluePartition_move1_VSet_canonical` and the canonical outcome are vacuous on typical sharded
runs.

**Real-world fact.** The decl a leaf *assumes* (built by the assumed-path builder from the bytes) is
the decl the *owner* leaf installed after checking.

**Who controls it.** The bytes are hash-bound, but some inputs are not:

- **Channel 7 model advice**: `recBlock` and the `ℓ` artifact. R11 §1 shows the assumed path installs
  `valE` unchecked while the owned path may install `valR`, depending on this advice
  (`CV:8869-8887`).
- The load order.
- Unauthenticated hints (`PV:1127 constHintTagStore`, `PV:146 readHint`).

**Already enforced in executed code.**

- Blob reads are authenticated (`PV:113 Store.readAuth`, `PV:324 loadBlobsStore`).
- Const reads are authenticated.
- Assumed nodes reject unsafe or inert roles (`PV:1142`).
- Quotient and basis assumed kinds are pinned (`PV:1146-1205`).
- Nothing executed ties the assumed-builder output to the owned-builder output.

**Fix: class (ii), plus (i) lemmas.**

- `stOwn.blobs = st.blobs`, class (i). Replace it with agreement on looked-up keys: two `readAuth`
  hits under the same key are equal, short of a BLAKE3 collision. No equality of whole tries is
  needed.
- F42 owner tie and the pre-annotated alternative, class (i) under D1b. Meaning is the plain reading
  with hints erased (`eraseHint`, hint-blind `canonCoherent`), so this reduces to: the same bytes and
  the same role table give the same plain reading. It is one lemma about one function.
- `wProjDefnTarget? = none` and `addrModelLookup = none`, class (ii). These exist because the assumed
  and owned paths are **twin builders** that can diverge for modeled projection defns, which is
  advice-dependent (R11 §1, §4).
  - Smallest executed change: route the assumed path through the *same* decl builder as the owned
    path, with any rewrite decided only by authenticated bytes and the role table, never by channel-7
    presence.
  - Alternatively, decline the rewrite on the assumed path and *reject* assumed modeled-projection
    defns (fail closed). That is a completeness cost only.
  - Either change touches the **IxVM-C circuit** (`CV:8864-8887, 8937-8969, 9045-9069`). It rotates the
    `ixvm-c` pin and VK digest and therefore the pinned `allowed` blob for `ix_aggr`. The aggregation
    VK itself is unchanged, because `allowed_digest` is a public input.
  - R11 says `valR` and `valE` are pointwise equal. If the meaning were stated modulo that equality,
    the change could become class (i). That needs a conversion-invariance lemma on IxCK, which does
    not exist; see §7.
- The kind restriction goes away. The replacement is a **per-kind lemma family** "assumed builder
  output = owned installed decl":
  - defn, thm, opaque, axiom, quot;
  - inductive block, ctor, recursor;
  - each `*Prj`;
  - projection tables.
  - CS §5 `stepAssumedAt_coherent_of_builders` (`CS:3144`) already has the right shape: one premise
    per kind, `hDefn hThm hOpaq hAxio hQuot hRecr hDPrj …`. Its premises must become theorems on
    `stepAssumedAt` rather than inputs.

### (c) `ShardedLeafContract` and `InterleavedLeafCoherent`

**Definitions.**

- `CS:591` `InterleavedLeafCoherent := ∃ X', InterleavedStepsGlue … X₀ steps X'`.
- `CS:4552` `ShardedStepsSound`: the assumed constructor **requires** `EnvModelT V .verified env1`
  after the assumed batch, i.e. it assumes a model of the assumed decls.
- `CS:4596` `ShardedLeafContract`.
- `CS:379` `AssumedBatchCoherent`.

**Consumers.**

- `CS:1075` `runInterleavedWith_conditional_sound` (`:1084, :1112`), `1441, 1479, 1506`.
- `CS:4693` `runInterleavedWith_sound`.
- `CS:5130` `verify_check_sharded_semantic` and `:5291`.
- **`IxVM/CompiledChain.lean:172` `IxVMCompiledConclusion`** has
  `∀ rt st, claimStoreFrontier … = some (rt, st) → ShardedLeafContract …` as an antecedent *inside the
  conclusion*. That is a carve-out.
  - It is consumed by `ixvmCompiledConclusion_of_verify_eq_one` (`:240`).
- The CLI admits it: `Ix/Cli/ClaimPolicy.lean:462` prints "theorem: none; … requires
  ShardedLeafContract".

**Real-world fact.** The leaf's assumed decls have a model, because earlier leaves checked them.

**Who controls it.** The prover controls which leaves exist (see (a)).

**Already enforced.** Per leaf:

- the interleaved run checks every owned decl against `envLeaf = installIdempSpec … assumed`;
- assumed decls are installed unchecked (by design);
- `seedsStored` holds.

**Fix: class (i).** Restate the leaf theorem *relative to an outer environment*:

> `verifyCheckEnvStore … = accept` →
> `∀ X, Model X → CoherentAssumed envLeaf X cis_assumed → ∃ X', X ⊑ X' ∧ Model X' ∧ owned ⊆ X'`.

- The assumed-model premise of `ShardedStepsSound` becomes a *derived* fact: restrict `Model X` to
  `installIdempSpec env cis`. This is closed under deps by the `resolves` field
  (`CS:379 AssumedBatchCoherent.resolves`, supplied by the executed closure walk).
- `CoherentAssumed envLeaf X …` is supplied by the per-kind lemma of (b) together with the (a)
  discharge fact: each assumption is a subject of an earlier leaf, so it is in `X_{k-1}`.
- `InterleavedLeafCoherent`'s `∃ X'` becomes the fold step's output.
- Delete the `ShardedLeafContract` antecedent from `IxVMCompiledConclusion`. The single-leaf
  conclusion becomes the relative statement above. For `asm = none` leaves it specialises to
  `X = ∅`, which is the current self-contained conclusion.

### (d) The `PrimEnableValidND ctx.prim envLeaf` seam

**Definitions.**

- `CS:33-39` (header).
- `CS:379/391` `AssumedBatchCoherent.primValid : PrimEnableValidND prim envLeaf → PrimEnableValidND
  prim (installIdempSpec envLeaf cis)`.
- `CS:408` `AssumedBatchCoherentGlued` drops that field.
- `CS:422` `of_glued_none`.
- `CS:438` `of_glued_binding` needs `PrimEqnEnv envB.eraseThmVals` and
  `EnvExtThmBlind envB (installIdempSpec envLeaf cis)`.
- `CS:3349 assumedBatchCoherent_of_singleton_prim`.

**Executed gate.**

- `CV:8399` `validatorAllowsNativePrims v := v = 4 ∨ v = 11`. Native prims run only for validators
  4/11, which assume the role binding.
- Validators 3/10 force `PrimEnable.none` (`CV:8402-8406`).

**Real-world fact.** The Nat/String primitive acceleration agrees with the env's Nat decls.

**Who controls it.**

- The role table is hash-bound in the claim.
- Whether the *binding* (role → decl correctness) holds is itself a claim. It is discharged in
  aggregation by `aggr_discharge_binding` (shape 13/14, `AGG:816`), which turns validator 4 into 3
  only when a verified binding child is present.

**Fix: class (i) when the root has validator 3, and conditional-by-claim when the root has validator 4.**

- New lemma `bindingDischarge_primEqnEnv`: an executed shape-13/14 accept with a verified binding
  child gives `PrimEqnEnv envB.eraseThmVals` for the binding's env. The role table identifies
  `envB`'s Nat decls by address.
- Gluing makes `installIdempSpec envLeaf cis` extend `envB` theorem-blindly, because the Nat decls are
  assumed by address and the same address gives the same reading. This is `of_glued_binding`'s
  premise, so `primValid` is discharged.
- A root still at validator 4 carries "binding assumed" *in its claim*. The capstone's meaning for
  validator 4 is "if the binding holds then …". That is a statement about the claim, not a prover
  hypothesis. The CLI already reports it this way (`Ix/Cli/FormalAggregate.lean:786-789`).
- **Fallback, class (ii).** If the binding lemma slips, gate compositional leaves
  (`asm ≠ none`) to `allowNativePrims = false` in `runInterleavedCircuitWith`. This is an IxVM-C
  circuit change and rotates the `ixvm-c` pin. It is a performance cost only.

### (e) `NoBlockAssumedRef` and the DAG hypothesis on the IxVM-A side

**Definitions.** In `Ix/Cert/Aggr/IxVMAConditionalShardBridge.lean`:

- `:152` `ClosedShardPartition`, with field `dagClosed`: each assumption of entry k is a seed of some
  j < k;
- `:167` `NoBlockAssumedRef`;
- `:207` `ShardedComposedSpec`, which takes both as antecedents;
- `:259` `CircuitShardedComposed`;
- `:276` `shardedModelConclusion_of_shardedComposedSpec`.

`Ix/Cert/Aggr/IxVMAAggregateSpec.lean:333` `acceptedAggrTree_sharded_yields_kernel_model`:

- takes `hPart : ClosedShardPartition` as a hypothesis (`:360`);
- has `NoBlockAssumedRef →` as an antecedent in its conclusion (`:374`);
- its docstring admits that `shardRuns` are not extracted from the tree.

`ClaimPolicy.lean:615` mentions `NoBlockAssumedRef`. REPORT L17: the executed
`assert_not_block_ref` is conditional (`KernelClaim.lean:486-490`).

**Who controls it.** The prover controls the leaf list and order, and whether an assumed reference
points into a block.

**Route status (CLI).**

- `Ix/Cli/Options.lean:274-282, 342`: `IxvmBackend` defaults to `.ixvmC`.
- `Ix/Cli/FormalAiur.lean:921-930`: `ixvmASelected` is true only for an explicit
  `--backend ixvm-a`, and is strictly flag-driven.
- `Ix/Cli/FormalAggregate.lean:245-248`: `verifyContextCore` has three IxVM-A aggregate branches
  (`--aggr-vk` with `pinnedAllowedForIxvmAAggr`, `--fixed-ixvm-vk`, and the bare branch).
- `Ix/Cli/VerifyCmd.lean:249-253, 331` and `FormalAggregate.lean:1472, 1498` also route to
  `ix legacy verify --backend ixvm-a`.
- So IxVM-A sharded aggregation is a **shipped, non-default accept path**.

**Recommendation: remove the IxVM-A sharded path from 0.5's shipped accept paths.**

- Make every IxVM-A aggregate branch in `verifyContextCore` fail closed whenever the root or any leaf
  claim carries `asm ≠ none`, or drop IxVM-A aggregation entirely.
- Keep single-constant IxVM-A only if it has its own capstone.

The changes it would otherwise need:

- the same (a)/(c) extraction;
- a separate per-kind builder lemma family for the IxVM-A leaf;
- making `assert_not_block_ref` unconditional (an IxVM-A circuit change that rotates the `ixvm-a` pin
  and its `allowed` blob).

That duplicates the largest piece of work for a backend nobody selects by default. "One verifier, no
twins" points the same way.

### (f) `linkA : DigestLink` and `InnerAggrKeyBound`

**Definitions.**

- `Compression/WireBridge/CompiledVerifierIngress.lean:45`
  `DigestLink := ProgramLink source entry key sys T index …`.
- It is taken as the binder `linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA` in
  `FAE:186` (`observations_of_deployed_fixed`), flowing into `FAE:276` and `FAE:317`, and into their
  rooted versions (`CompiledIxVMFixedAggrRootedE2E.lean:67,100,139`).
- `Refine/EndToEnd/CompiledIxVMOuterExtract.lean:836` `InnerAggrKeyBound` is a conjunction of:
  - `prepA`;
  - `buildExportedOf`;
  - `exportExecution`;
  - `formalKeyOfCertOf … = .ok kA`;
  - `decodeKey ∘ encodeKey`;
  - `keyChecksPinnedImported`.
- It is consumed at `LadderExtractE2E.lean:450, 652, 746, 819, 1155`.

**Real-world fact.** The pinned aggregation key is the key of the `ix_aggr` program compiled from
this source.

**Who controls it.** Nobody at run time. It is a fact about pinned constants (class O). REPORT L15
notes it is *unevaluated*: only ixvm-c has the `checkChipEnables` / `Shaped.check` closure.

**Fix: class (i), by construction.**

- Produce a closed theorem `ixAggrLinked : DigestLink s "MultiStark::ix_aggr" kAggrPinned …`, built
  the same way as the ixvm-c `checkLinked`: `decide`/kernel evaluation of the key build on the
  pinned source.
- Produce a closed theorem `innerAggrKeyBound_pinned` the same way.
- Instantiate both inside the capstone so neither is a binder.
- No circuit change. The cost is kernel evaluation time on the aggregation build. Gate it as a
  separate `lake` target if it is slow.

---

## 2. Acyclicity: verdict

**It is enforced by executed checks, by tree position.** The checks are `aggr_assert_difference`
(`AGG:404`) and `aggr_discharge_choice` (`AGG:448`, which needs `source == 2` and a left-subtree
Merkle path). Discharge is from the left child only. This gives a strict in-order owner for every
discharged assumption (§0 invariant).

- Content addressing is needed only for **coherence**: the same address gives the same reading. It
  is not needed for ordering.
- Cycles yield conditional roots. They never yield unconditional roots.
- `WellFounded Dep` (P-6), `TopoShardOrdered` (P-5), and `PartitionDagClosed` are all replaced by
  the extracted invariant.

---

## 3. Capstone for the aggregated accept path (IxVM-C, fixed and dynamic)

```
theorem verify_aggregate_sound
    (hV : FormalAggregate.verifyAccepts pinnedAggrKey pinnedAllowed proofBytes claimBytes = true) :
    StarkBreak proofBytes ∨ Blake3Collision (hashedOf proofBytes claimBytes) ∨
    AggrClaimMeaning (parseClaim claimBytes)
```

- `hV` is the executed outer verify, the one function the CLI calls. In the fixed variant,
  `pinnedAggrKey` is the fixed key.
- `StarkBreak` is the named FRI/Poseidon2 ROM soundness event already used by the ladder.
- `Blake3Collision` merges `PartitionLoadedCollision`, `RunHashedCollision`, and the `TreeCovered`
  disjunct of `FixedTraversalRooted`.

`AggrClaimMeaning (checkEnv ctx S A v)` is a single definition:

- `A = none`, `v = 3`: `∃ X`, with
  - `X = reachEnv(plain readings of S)`;
  - `Model X`;
  - `Consistent X`;
  - every `s ∈ S` checks in `X` (D1b fidelity form, hints erased).
- `A = some T`, `v = 3`:
  `∀ X₀`, `Model X₀ ∧ X₀ ⊒ reachEnv(plain readings of leaves T)` → `∃ X ⊒ X₀` with the same
  conclusion. This is needed because `acceptSlot` (`FormalAggregate.lean:782-797`) ships acceptance
  of conditional slot claims.
- `v = 4`: the same, with an added premise `BindingHolds ctx.binding`.

**Hypothesis count: 1.** It is `hV`. D1b's `hΩ` (target/statement) is absorbed because the statement
is `claimBytes`, which is bound by `out_claim_digest`. `hPart` and `hDag` are gone. There are 2 named
assumption disjuncts: STARK and BLAKE3.

**Delete or merge.**

- `PC:694` `TopoExecDAG`, `:820` `TopoShardOrderedCore`, `:832` `TopoShardOrdered`, and all
  consumers `PC:770-2275`.
- `PG:14916-15063`:
  - `OwnerLeafBefore`, `DeclNonBasisFreshIn`, `LoadedChannelsAgree`;
  - `PartitionChannelConsistent` (P-3; it already went in D1b);
  - `ShardDagClosedAt`, `ExecDagClosed`, `PartitionDagClosed`;
  - `CrossEnvKernelEvalAgree(Exec)`;
  - `PG:15234` `PartitionCanonicalPreAnnot` (P-4);
  - `PG:15142` `checkOwnedPreSlotsAt_defn_eq`'s `hNoProj` path;
  - move1 theorems `PG:16624-16853`: keep one fold theorem over in-order leaves.
- `CIA:2427` `PcdTreeClosedPartition`, replaced by `TreeSummary.leaves`.
- `CIA:2614-2754` builders.
- `CIA:3205/3266`.
- Failure events `CIA:3614, 3734, 3834`.
- The `compiled_ixvm_driver_aggr_*sharded*` family (`CIA:5901-6741`, `7765-8472`), collapsed into the
  capstone.
- `CS:4552` `ShardedStepsSound` (assumed-model premise) and `CS:4596` `ShardedLeafContract`.
- `CS:391` `primValid`, merged with the glued variant `CS:408`.
- The `IxVMCompiledConclusion` antecedent (`CompiledChain.lean:172`).
- `AV:214` `aggrDerivation_sound`'s `WellFounded` premise.
- `FAE:186` `linkA` binder.
- `InnerAggrKeyBound` as a hypothesis at its five consumer sites.
- The IxVM-A `ClosedShardPartition` / `NoBlockAssumedRef` / `ShardedComposedSpec` /
  `acceptedAggrTree_sharded_yields_kernel_model` (on removal).
- `ClaimPolicy.lean:462, 615` text.

---

## 4. Circuit changes

| Circuit | Change | Needed? | Rotates |
|---|---|---|---|
| IxVM-C | One decl builder for the assumed and owned paths, with no channel-7-dependent divergence; otherwise reject assumed modeled-proj defns | Yes, for (b) | `ixvm-c` pin and VK digest, pinned `allowed` blobs |
| IxVM-C | `allowNativePrims = false` when `asm ≠ none` | Only as the fallback for (d) | Same |
| `ix_aggr` | `disjoint(Sout, Aout)` in `aggr_pair` / `aggr_pair_structural` | Optional hygiene | `aggregation` and `aggregation-c` keys |
| IxVM-A | Unconditional `assert_not_block_ref` | Only if IxVM-A sharding is kept | `ixvm-a` pin |

Bundle the IxVM-C changes into one pin rotation.

---

## 5. Order of work (tree builds after every step)

1. **Abstract composition.** Add `aggrDerivation_sound'` without `WellFounded` and the in-order
   discharge invariant over `JoinRel` / `StructuralJoinRel`. These are pure additions in `AV`.
2. **Structural refinement.** Add `assert_structural_difference_refines` / `discharge_choice_refines`
   in `Refine/Aggr/`.
3. **Extraction.** Add `PairRel` alongside `FixedPair.Pair` and the `discharged` field to a new
   `TreeSummaryValidRel`. Prove `extract_tree_rooted_rel`. Leave the old definitions as projections.
4. **Relative leaf theorem.** Add the (c) statement next to `ShardedLeafContract`, then switch
   `IxVMCompiledConclusion` to it.
5. **IxVM-C builder change and pin rotation**, with the fixtures in §6. Prove the per-kind
   assumed = owned lemmas. These discharge the premises of `stepAssumedAt_coherent_of_builders`.
6. **Prim.** Add `bindingDischarge_primEqnEnv`, or the fallback gate in step 5.
7. **Closed link theorems** `ixAggrLinked` and `innerAggrKeyBound_pinned`.
8. **Capstone**, as one fold over `TreeSummary.leaves`.
9. **Delete** the §3 list. Update the `ClaimPolicy` theorem lines. Make the IxVM-A aggregate branches
   fail closed.

**Size.**

- Steps 1–4 and 6–8: roughly 5–7k added Lean lines.
- Step 5: roughly 4–6k lines (the per-kind lemmas, with inductive blocks and recursors the largest)
  plus a small circuit diff.
- Deletions: roughly 12–18k lines.
- About 4–6 engineer-weeks.

---

## 6. Fixtures

**Adversarial**, all expected to be rejected or left conditional.

1. **Cyclic.** A=(S={Y},A={X}) and B=(S={X},A={Y}), in both orders, flat and structural.
   - The root claim must keep a non-empty A.
   - Any proof claiming `A = none` must fail at `aggr_assert_difference` /
     `aggr_discharge_choice`.
   - Full `accept` coverage must reject.
2. **Unresolved assumption.** A leaf with A={Z} where no leaf owns Z.
   - The root keeps Z.
   - `accept` (`FormalAggregate.lean:1022` path) rejects.
   - A forged structural discharge path for Z must fail the Merkle check.
3. **Two owners, different contents for one address.**
   - (a) A store entry under address X with bytes not hashing to X: `readAuth` returns `none` and the
     leaf rejects.
   - (b) Two flat-pair leaves both listing X: `disjoint_union` rejects.
   - (c) The structural overlap is accepted, but only with identical bytes; check that the glue uses
     `ownedIdemp`.
4. **Discharge from the right.** Left assumes X, right owns X. The output must keep X.
5. **Modeled-projection divergence** (R11). The owner installs `valR` and the assumer installs `valE`
   for the same address. After step 5 this must be impossible (the same builder) or rejected.
6. **Prim.** A validator-4 compositional leaf whose root is not discharged by shape 13/14. The
   claim must stay at validator 4.

**Honest**, expected to be accepted.

7. **Two-shard run.** ℓ₁ owns `d₁`. ℓ₂ assumes `d₁` and owns `d₄ := d₁`, mirroring CS §6 witness 4.
   - Under flat and structural pairs, `pair(ℓ₁, ℓ₂)` gives a root with `A = none` and `accept`
     reports full coverage.
   - The capstone instantiates on it.
   - Add a variant where the assumed decl is an inductive plus recursor, which falsifies today's
     `PartitionCanonicalPreAnnot`.
8. **Reversed order** `pair(ℓ₂, ℓ₁)`. The root keeps `{d₁}`. `acceptSlot` accepts it as conditional.

---

## 7. Open questions

1. Shape 17 (`aggr_dynamic_link`, `AGG:1272+`) was not read end to end. Confirm that it neither
   alters assumption sets nor admits `asm ≠ none` children.
2. Is there really no refinement for `aggr_assert_structural_difference`? My only evidence is a grep.
   If one exists, step 2 shrinks.
3. Does IxCK have kernel weakening along `installIdempSpec` extensions (typing in `envLeaf` implies
   typing in `X ⊒ envLeaf`)? The relative leaf theorem (c) needs it. `EnvExtCoherent` suggests yes,
   but I did not trace it to a lemma.
4. Can R11's pointwise `valR = valE` be lifted to conversion invariance of `Model`/checking? That
   would turn the (b) circuit change into a class (i) lemma.
5. What is the official meaning of conditional roots? `acceptSlot` ships acceptance of them. The
   capstone's `A = some T` clause must match what the CLI prints.
6. Do projection tables (`projTableName`) and Nat-op auxiliaries have deterministic builders from
   block bytes? If so, the projection-table first-arrival/sync parts of `ShardDagClosedAt` are
   covered by the step-5 lemmas. If not, they need their own executed check.
