# R15: verifying D5's three load-bearing claims about aggregation

Tree: `/home/sam/repos/ix.e2e-soundness` @ `29e4825e0`. Read-only; nothing built or run.
`AGG` = `MultiStark/MultiStark/Modules/Aggregation.lean`, `CV` = `IxCCAiur/IxCCAiur/IxVM/ClaimVerify.lean`,
`PG` = `IxCCAiur/IxCCAiur/IxVM/PartitionGlue.lean`, `VER` = `Ix/Aggr/Verification.lean`.

| Claim | Verdict |
|---|---|
| 1. Cycles cannot give an unconditional root (tree position) | **CONFIRMED for the circuit.** The shipped soundness theorems do **not** use tree position; they rely on `WellFounded Dep`/`hAcyc`. |
| 2. `PartitionCanonicalPreAnnot` is false for honest runs | **CONFIRMED.** The non-vacuity gate never instantiates it. |
| 3. Assumed and owned values can diverge | **CONFIRMED (divergence)**. I found **no false proposition**. The consequence is "outside every theorem's hypotheses" and Lean-infidelity, not a false statement. |

## Claim 1: circular assumptions

### Executed join logic

The dispatch is in `Modules/Aggregate.lean:39-77`. A 1-byte shape hint selects one of 19 shapes. The relevant shapes:

- **Shapes 2-5, `aggr_pair` (`AGG:737-775`).**
  - Loads the two child claims and the output `CheckEnv`.
  - Checks `aggr_assert_disjoint(L_S, L_A)` and `(R_S, R_A)` (`AGG:769-770`).
  - Checks that output subjects are the disjoint union (`AGG:338-357,771`).
  - Calls `aggr_assert_difference(L_A, R_A, L_S, O_A)` (`AGG:404-429`):
    - It merges the sorted assumption lists with `aggr_next_assumption` (`AGG:374-389`; source 0 = left-only, 1 = both, 2 = right-only).
    - Only a source-2 candidate can be dropped, and only if `aggr_seek_subject` finds it in `L_S` (`AGG:411-415`).
    - Every other candidate must equal the next output element (`AGG:417-426`).
    - At `Done` the output must be `Nil` (`AGG:407-408`).
  - So `O_A = L_A ∪ (R_A \ L_S)` exactly.
- **Shapes 6-9, `aggr_pair_structural` (`AGG:777-814`).**
  - Output root = `nodeHash(L_root, R_root)`, with `L_root ≠ R_root`.
  - `aggr_discharge_choice` (`AGG:448-480`) can drop a candidate only if:
    - `source == 2` (`:470`);
    - a Merkle path from `leafHash(candidate)` reaches `L_root`;
    - the last step is `nodeHash(L_root, R_root)`, with side 1 and sibling `R_root` (`:472-477`).
  - So `L_A ∪ (R_A \ L_S) ⊆ O_A ⊆ L_A ∪ R_A`: the prover may leave a dischargeable assumption open, never the reverse.
  - Unlike flat mode, this shape **does not** check that subjects are disjoint or that `S ∩ A = ∅`.
- **Other shapes do not change typing assumptions:**
  - wrap 0-1 (`AGG:729-735`) and range root 12 are pass-throughs;
  - shapes 13-14 copy `asm` (`AGG:844`);
  - shape 18 copies `asm` (`AGG:~1640` "output typing assumptions differ from child 0");
  - shapes 15 and 16 require `asm = None` for children and output (`AGG:953-958, 971`).
- **Fixed-key variant.** `aggregateSourceFixedTemplate` (`MultiStark/MultiStark/FixedIxvmKey.lean:832-840`) overrides only `aggr_child_check_env_digest` and the range functions (`Modules/FixedIxvmKey.lean:964-1042`). The pair and difference code is shared, so the checks are the same.
- **Recursion-wrapped children.** A kind-1 child must carry the same `allowed` digest (`AGG:722-725`). `allowed` is the verifier's `ctx.allowed` (`Ix/Cli/FormalAggregate.lean:681`), so a foreign self-key cannot be substituted.

### Invariant

For any accepted node over in-order leaves `1..n`:

`O_A ⊇ ⋃_i (A_i \ ⋃_{j<i} S_j)`, with equality when every join is flat.

This follows by induction:
- Left-only and shared candidates are always kept.
- A right-only candidate is dropped only against left (earlier) subjects.

Hence `O_A = ∅` implies every `A_i ⊆ ⋃_{j<i} S_j`, and in particular the first leaf has `A_1 = ∅`.

### Attacks

- **(a) A = ({X},{Y}), B = ({Y},{X}).**
  - `pair(A,B)`: X is source 2 and in `L_S`, so it is dropped; Y is source 0, so it is kept. Root = `({X,Y},{Y})`.
  - `pair(B,A)` gives `({X,Y},{X})`. The structural pairs give the same result, or a superset.
  - wrap, 13/14 and 18 cannot drop assumptions. 15 and 16 refuse conditional children.
  - Any deeper tree must at some join place A and B (or their ancestors) in some order. The later one's surviving assumption cannot be dropped against the earlier one, and the earlier one's assumption can never be dropped at all, because its owner is later.
  - No tree yields `{X,Y}` with an empty assumption set.
- **(b) X owned and assumed.**
  - The outputs of flat joins can have `S ∩ A ≠ ∅` (left assumes X, right owns X): nothing checks the output.
  - This is harmless:
    - such a node used as a child of a later flat join is rejected by `aggr_assert_disjoint` (`AGG:769-770`);
    - as a root it is conditional, because `asm` is `Some`.
  - `ix verify --aggregate` refuses a conditional root unless `--allow-assumptions` is passed (`Ix/Cli/ClaimPolicy.lean:334-337`, reached from `FormalAggregate.lean:1515`).
  - With `--ixe`, the expected root has `assumptions := none` (`FormalAggregate.lean:1444,1493`).
  - X can never be discharged against itself: a node's own subjects only discharge right-sibling assumptions.
- **(c) Duplicates and empty sets.**
  - `pair(L,L)` is rejected, because subject sets are non-empty (`AGG:291`) and overlap (`AGG:350`). `pair_structural(L,L)` is rejected because `L_root ≠ R_root` (`AGG:802`).
  - Two distinct leaves with overlapping subjects pass only in structural mode. They still discharge only left to right.
  - An empty set is `None`. `Some` requires a non-empty sorted tree (`AGG:291,301-306`), so the empty set has exactly one representation.
- **(d) Set representation.**
  - The tree bytes are not hashed. Instead:
    - leaves are parsed from any shape (`AGG:235-247`);
    - they must be strictly sorted (`AGG:221-233`);
    - the canonical Merkle root is recomputed and compared (`AGG:294-297`).
  - Leaf, node and padding are domain-separated: `0x00‖a`, `0x01‖l‖r`, zero padding (`AGG:152-161,263`).
  - Under BLAKE3 collision resistance:
    - the root fixes the leaf list;
    - unsorted or duplicate lists are rejected;
    - non-canonical body shapes are harmless.
  - The IxVM leaf commits to the same Merkle root (`Ix/AssumptionTree.lean:59-62`).
- **(f) Multi-level trees.** The invariant holds at every level, including when the left child is conditional, because left assumptions are never dropped.
- **(g) Fixed and recursion variants.** The same join code runs (above).

### Theorems

- **Executed-to-model.** `aggr_assert_difference` refines `aggrAssertDifferenceFuel` (`IxCCAiur/.../Refine/Aggr/ShapesDiff.lean:232`), which in turn gives:
  - `aggrAssertDifferenceFuel_sound` (`IxCCAiur/IxCCAiur/Compression/AggregateSpec.lean:1049`);
  - `JoinRel` from the flat-pair checks (`AggregateSpec.lean:1133-1145`) and `StructuralJoinRel` (`:4732`);
  - `verifyAggregateRoot_to_acceptedAggrTree` (`IxCCAiur/.../Refine/AggrTreePinned.lean:533-575`), which yields `AggrDerivation19`.
- **`JoinRel` captures the order** (`VER:115-123`: `left_preserved`, `discharge_right`).
- **The soundness theorems do not use it:**
  - `aggrDerivation_sound` (`VER:214-227`) and `aggrDerivation19_checkEnv_sound` (`VER:1031`) take `WellFounded (fun y x => Dep x y)` and `hStep`;
  - the `_of_finite_acyclic` variants (`VER:1224,1246`) take `hAcyc` on `S`;
  - `HashAcyclicity` bounds the probability that `WellFounded` fails.
  - Their proofs use only closure: `aggrDerivation_closed_union`.
- **So the theorem-level guarantee rests on hash-DAG acyclicity, not on tree position.** Tree position is a real executed guarantee for *cross-leaf* cycles, but no theorem states or uses it. `AcceptedAggrTree`'s `JoinRel` is weaker than the positional invariant, because `left_preserved` plus `discharge_right` is the whole content.
- **Other hypotheses the circuit does not enforce:**
  - `TopoShardOrdered`, `PartitionDagClosed` and `OwnerLeafBefore` (`PG:14916`) are stated over the `shards` **list index**, not the tree's in-order leaf sequence. No theorem ties the two.
  - These are taken as hypotheses (e.g. `CompiledIxVMAggrE2E.lean:2651-2659,2696-2760`). Nothing executed establishes them.
- **Off-circuit partition route.** `ix verify --ixe --ixes` (`Ix/Cli/FormalAiur.lean:2857,2880`) sets `assumptionsDischarged` once every manifest shard is verified, with no order at all. Its soundness relies purely on address-level acyclicity.
  - Shard-level cycles that are address-acyclic (S1 = {X,W}, S2 = {Y}, with X→Y→W) are accepted there.
  - The in-circuit aggregator cannot close them. That is a completeness gap, not a soundness one.

**No counterexample found.**

## Claim 2: `PartitionCanonicalPreAnnot`

Definition `PG:15234-15288`. It applies to every assumed step `addr` of every shard that:
- has `isAssumedStepNode`;
- emits `cis ≠ []`;
- is not a basis package (the basis packages are Nat/Eq/PUnit/Empty/False/Quot, `CV:3955-3990`).

Every such step requires:
- `lc.c.info = .defn wd`;
- `wd.kind = .defn`;
- `wProjDefnTarget? = none`;
- `addrModelLookup = none`;
- an earlier owner (`OwnerLeafBefore`).

`stepAssumedAt` (`CV:6468-6522`) emits non-empty `cis` for:
- `.axio` (`CV:6331-6336`);
- `.defn` with kind `.thm`/`.opaq` (`CV:6340-6366`);
- `.recr`, `.rPrj`, `.dPrj`;
- `.muts` containing inductives.

Every one of these violates `lc.c.info = .defn ∧ kind = .defn`. Projection-shaped defns violate `wProjDefnTarget? = none`.

**Simplest falsifying honest run.**
- Shard 0 owns `inductive MyBool | a | b`.
- Shard 1 owns `def g : MyBool := .a`.
- Shard 1 assumes the `MyBool` `.muts` block. It owns no member, so `blockPromotedToOwned = false` (`CV:6452-6466`).
- `buildAssumedMutsIndCis` therefore emits non-empty, non-basis `cis`, and the hypothesis fails.
- An alternative: shard 1 owns `def h := t`, where `theorem t : True` sits in shard 0.

Every capstone taking `hCanon` is vacuous on such runs:
- `crossEnvKernelEvalAgree_of_canonical` (`PG:15293`);
- `partitionMove1Closed_of_canonical` and `gluePartition_move1_of_canonical` (`PartitionCoherence.lean:1824-1880` and siblings `1965-2275`);
- `pcdCompiledPartitionCoherence_move1_canonical` (`CompiledIxVMAggrE2E.lean:2720`);
- `shardedPartitionMove1CanonicalOutcome_of_not_fullFails` (`:3266`).

**What covers that run.** Only the variants with unchecked hypotheses:
- `pcdCompiledPartitionCoherence_of_topoOrdered` (`:2680`, `TopoShardOrdered`);
- `_move1_of_verifiedPartition` (`:2696`, `PartitionDagClosed` + `CrossEnvKernelEvalAgree`);
- `pcdCompiledPartitionCoherence` (`:2662`, `PartitionOrderedCoherent`).

Whether those hypotheses hold on the run is unproved.

**Gate.** `PartitionCanonicalPreAnnot`, `*_canonical` and `move1_canonical` appear in neither `Scripts/CheckNonVacuityWitnesses.lean` nor `IxCCAiur/.../NonVacuityWitnesses.lean`. The only partition witnesses are the synthetic `topoExecDAG_*_witness` (`PartitionCoherence.lean:1097`).

## Claim 3: owned vs assumed divergence

- **Owned path** (`CV:5548-5562`):
  - when `isModeledProjDefn`, it runs `tryProjRewriteDefn`;
  - `some valR` installs `valR`;
  - `none` falls back to `d`, i.e. `valE`.
  - `checkPreSlotDefVal` (`CV:3381-3396`) accepts either.
- **Assumed path** (`buildAssumedSingletonCis`, `CV:6380-6408`):
  - it tries `tryProjRewriteDefn` on the assuming leaf's own trie;
  - on `none` it installs `convertRootUnannotFallback` = `valE` **unchecked**.
- **Whether the rewrite fires is leaf-local.** It depends on:
  - `st.modelRecBlocks`, which comes from that leaf's untrusted channel-7 advice;
  - whether `T.rec` is already in the planned trie, which depends on loading order.
- So the owner leaf can hold `g := valR` while an assuming leaf holds `g := valE`.
- The aggregator discharges by **address only** (`AGG:396-398`). It joins them without complaint.

**Consequence.**
- `valR` and `valE` agree on constructor applications. Propositionally, `∀x, valR x = valE x` (cases on the structure).
- I could not build a theorem that type-checks only under the mixed assignment and states a false proposition. Each leaf's accepted constants are true propositions.
- What breaks is fidelity. The owner leaf (`valR`) can accept `theorem tA (x : T) : g x = T.rec M m x := rfl` for a recursive modeled structure (no eta-in-iota). The Lean kernel, where `g := valE`, rejects it (R11 §6). That is single-leaf, not partition-specific.
- The partition-specific effect is that no single environment makes every leaf's installed `g` true:
  - the glued `X_final` cannot contain both values;
  - `PartitionCanonicalPreAnnot` (`wProjDefnTarget? = none`) and, presumably, `CrossEnvKernelEvalAgree`'s `ConstCoherent` exclude exactly this run.
  - The root is therefore *unjustified*, not shown false.

**UNDETERMINED: whether a false proposition can result.**

**Fixture to settle it.**
- `structure Tree where kids : List Tree` (modeled: nested).
- Shard 0 owns `Tree` and `Tree.kids` with rewrite on.
- Shard 1 assumes `Tree.kids` with the channel-7 `recBlock` advice omitted, giving `valE`. It owns:
  - `theorem t1 (x) : Tree.kids x = Tree.kids' x := rfl`, where `kids'` is a second projection-shaped defn owned in shard 1 and therefore rewritten;
  - plus a probe that elaborates only under `valE`.
- Run `ix prove --aggregate` and check whether the root verifies with `assumptions = none`.
- A positive result shows leaf-inconsistent acceptance. The check still needed is whether any `rfl` that typechecks in shard 1 is false under Lean.

## Other findings

- **Structural shapes 6-9 skip disjointness.** They have no subject-disjointness check and no child `S ∩ A` check (`AGG:777-814`).
  - Overlapping owners of one address are accepted.
  - Combined with Claim 3, two leaves can *both own* X with different installed values. Ownership is not unique, as it is in flat mode.
  - Not unsound by itself.
- **`EndToEnd.lean:31-34` is stale.** It says extraction of `AcceptedAggrTree` "is not proved", but `AggrTreePinned.lean:533` proves it for the pure mirror `verifyAggregateRoot`. One of the two documents needs updating.
- **The off-circuit route prints a "discharged" statement before coverage is complete.** It prints each shard's statement with "owned by the partition verified with it" (`FormalAiur.lean:2878`) before the coverage check at `:2880`. The exit code is correct; the text is premature.
