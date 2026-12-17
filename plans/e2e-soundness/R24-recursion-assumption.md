# R24: The recursion assumption (`ChildKnowledgeAfter`): what it says, whether it holds, and what the release can claim

Tree: `/home/sam/repos/ix.e2e-soundness` at `29e4825e0`. Read-only review: no builds. Every statement cited below was read in source. Nothing was elaborated, so I could not check the pretty-printed forms of statements; where I depend on a long statement I say so.

## Verdict

- **As used, the assumption is not justified.** It holds in Lean only in degenerate forms. (a) At error `κ = 1`, given `AcceptedSound`, it holds for every class, but then the bound is at least 1. (b) For an empty or unspecified adversary class, the capstone then says nothing about any real prover. (c) For toy "closed-tree" systems (`κ = 0`), its `hclosed` premise is false for the deployed system.
- **For the natural class, it is expected to be false below error ≈ 1.** The natural class is all `Q`-query adversaries (`allAdversaries`). The tree's own argument (`RecursionPcd.lean:52-59`, `not_childSound_all_of_constant` `:512`) explains why. With the in-circuit hash fixed to BLAKE3, an accepting proof of a false child exists by counting. An adversary can honestly prove the root (by querying the oracle) and hard-wire that child, and then no extractor can make the child valid.
  - The tree does not formalize this for the deployed system, but nothing in the tree contradicts it.
  - "Efficient adversaries" cannot be expressed in this model: `OracleComp` counts oracle queries, not computation. So no `Class` in the current framework both excludes this attack and includes real provers.
- **The child half of every recursive capstone is carried entirely by the hypothesis.**
  - The core engine `parametric_aggr_pcd_depth_tight_core_capped_of` (`MultiStarkAggrPcd.lean:1351-1415`) holds for **every** `R : RecSystem`.
  - It reads the shipped circuit only through (i) the root's knowledge error, which is a real theorem, and (ii) `ChildKnowledgeAfter`.
  - If the aggregation or shrink circuit's in-circuit child check were replaced by one that accepts everything, every capstone's proof would go through unchanged, under the same hypothesis. Nothing about the shipped child-verifier circuit is used below the root.
- **The prior finding (iv) needs a correction.**
  - `not_childExtraction_leafChild` (`RecursionPcdDepth.lean:229`) refutes `ChildExtractionAfter` only for the toy system `leafChild`: an accept-all verifier whose valid root carries a false leaf (`:184-189`).
  - It is a falsifiability control. It is not a refutation of the deployed instance.
  - The real obstacle is the concrete-hash and unbounded-adversary argument above, which the tree states only in docstrings and in generic lemmas that take the attack as a premise.

## 1. Definitions (exact)

All of these are in the byte random-oracle model `OracleComp Y`. The probability space is the lazily sampled random oracle, starting from the empty log.

| Name | Location | What it says |
|---|---|---|
| `RomVerifier` | `Recursion.lean:168-178` | A verdict against every oracle `G`, plus an oracle computation of that verdict with at most `queries` queries. |
| `Accepts V l n` | `:197` | `∃ G` agreeing with log `l`, `V.verdict G n = true`. |
| `KnowledgeSound V Good κ` | `:213` | For every adversary of type `OracleComp` making at most `Q` queries (**any function** between queries; only queries are counted), `Pr[Accepts ∧ ¬Good] ≤ κ Q`. The extractor is implicit in `Good l n` ("the witness read off the log is valid"). It is a classical choice function, with no efficiency bound (C1-6). |
| `RecSystem` | `:222-230` | `verifier`, `Good : Log → Node → Prop`, `children`, and `calls` (the circuit's hash table for each child). In the deployed instance (`twoKeyRecSystem`, `RecursionPinned.lean:212-221`), **`children` and `calls` are free parameters**. `Good = twoKeyGood`, which is CertiFRI's `ExtractedFieldPlainBaseValidBytes` at θ = 569/1024 (`:111`). |
| `InCircuitHashesAreOracleQueries R δ` | `:242` | `Pr[accepted ∧ Good ∧ some child's circuit table is not logged] ≤ δ Q`. Refuted only for the toy `unloggedCall` (`:348`: `δ 0 ≥ 1`). |
| `AdversaryClass` | `RecursionPcd.lean:60` | An **arbitrary predicate** on `(A, adv, root)`. No class is defined for the deployed system. The only defined class is `allAdversaries` (`:64`). |
| `ChildSoundAfter` | `:74` | For each adversary in `Class` with at most `Q` queries: `Pr[root accepted ∧ Good ∧ ∃ child ¬Holds] ≤ κ Q`. |
| `ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ` | `:118-134` | For every adversary in `Class` with at most `Q` queries, **`∃ (Valid, children)`**: an existentially quantified, adversary-dependent extractor that is not named. Its clauses: (1) a valid leaf has `Holds`; (2) a valid inner node satisfies `Witnessed n (children l n)`; (3) every node that is `Accepts ∧ Good` is `Valid`, with `children = R.children`; (4) for every level `k`, `Pr[root accepted ∧ Good ∧ all nodes at depth ≤ k valid ∧ some node at depth k+1 invalid] ≤ κ k Q`. The error is per level and per query budget. It is additive over levels, not per node. |
| `AcceptedSound R Leaf Holds Witnessed` | `:271-276` | Deterministic, with no probability. Every node that is `Accepts ∧ Good` and is a leaf has `Holds`. Every such inner node has `Witnessed n (R.children l n)`. |
| `ChildExtractionAfter` | `:286-303` | `ChildKnowledgeAfter` with clauses (1) and (2) restricted to nodes that are **not** `Accepts ∧ Good`. |
| `AggregateExecutionRelFor preparedA isAggr R argsOf execChildren` | `MultiStarkAggrPcd.lean:75-85` | Deterministic. (a) A node outside the aggregation key has `R.children = []`. (b) An aggregation node that is `Accepts ∧ Good` has an accepting `ObsFn ixAggrEntry` execution whose calls relate to `R.children` by `execChildren`. In the capstones, `preparedA`, `argsOf`, `execChildren`, `children` and `calls` are **all universally quantified and chosen by the caller**. |
| `RootKnowledgeAfter`, `RootKnowledgeAfterLoad` | `RecursionPcd.lean:150`; used at `MultiStarkAggrPcd.lean:1360` | The root's knowledge error. This is a theorem (CertiFRI's keyed bound, 123 bits per unit of work, `twoKeyTightErr_sum_bits_123` `:260`). |
| Outer and multi-hop systems | `CompiledIxVMOuterExtract.lean:154-232` | The verifier accepts **only** the `.outer` / `.finalHop` node, and `Good` is `False` on every inner and mid-hop node. So the aggregation root and the whole tree below it are reached only through the level clause of `ChildKnowledgeAfter`. |

## 2. Satisfiability and refutations

These are proved:
- `childKnowledge_iff_extraction` (`RecursionPcd.lean:357-366`) and `childKnowledge_satisfiable_iff` (`:394-402`). For a non-empty class, `ChildKnowledgeAfter` is equivalent to `ChildExtractionAfter ∧ AcceptedSound`, and `∃κ, ChildKnowledgeAfter` is equivalent to `AcceptedSound`. So the hypothesis **silently includes a correctness claim about the circuit** (`AcceptedSound`), alongside the cryptographic part.
- `childExtraction_one` (`:372`): every system satisfies `ChildExtractionAfter` at `κ = 1`.
- `not_childExtraction_leafChild` (`RecursionPcdDepth.lean:229`), `not_childKnowledge_leafChild` (`:194`) and `not_childKnowledge_acceptAll_badLeaf` (`RecursionPcd.lean:576`) are all about toy accept-all systems. They are controls showing the definition is not a tautology. They say nothing about the deployed system.
- `not_childSound_all_of_constant` (`:512`) is generic. Its premise `hev` (a query-free adversary whose every outcome is an accepted root carrying a false child) cannot be met by the deployed system with a *query-free* adversary, because the root is verified against the random oracle.
  - The adapted attack is: query the oracle to prove the root honestly, and hard-wire the false child. It gives failure probability ≈ completeness ≈ 1, not exactly 1.
  - This adapted form is not formalized.

**Is any form of the assumption in the tree both (a) not refuted and (b) quantitatively below 1 for a stated, non-empty, natural adversary class? No.**

The only `κ < 1` instances in the tree are listed below. None applies to the deployed system with a real adversary class.
- Closed-tree controls at `κ = 0`: `childKnowledge_of_forall`, `ixChildKnowledge_of_closed`, `parametric_childKnowledge_of_closed` (`MultiStarkAggrPcd.lean:1168`). Their `hclosed` requires every child of every `Accepts ∧ Good` node to be `Accepts ∧ Good` *in the log*, for all logs. For the deployed system this is false: a child's Merkle preimages are never oracle queries, so `Good l c` fails.
- `soundBoolSystem_childKnowledge` (`RecursionPcd.lean:555`), which is a toy system.

**Do the docs match?**
- `docs/security.md:132` says the assumption is "not proved for the shipped aggregation or outer verifier".
- `docs/claims.md:303-317` says "`ChildKnowledgeAfter` is an assumption in every one of these statements".
- `docs/stark-parameters.md:683` and `ClaimPolicy.lean:601` say "heuristic per-level error".
- None of them says:
  - that the assumption is satisfiable only at error 1 or for an unnamed class;
  - that for all query-bounded adversaries it is expected false below ≈ 1;
  - that it includes `AcceptedSound`;
  - that the child half of the capstones does not use the shipped child-check circuit.
- `docs/security.md:116` ("123-bit arbitrary-depth `d` … two-key PCD") **overclaims**. The 123 bits is only the root term. The `∑ κ` term is free and has no proved value.
- `docs/claims.md:84` and `docs/security.md:132` say "the model verifier … does not check the batch policy". This is stale: `batchPolicyOk_of_twoKey_accepts` (`RecursionPinned.lean:226`) shows the verifier's gate does check it.

## 3. What the capstones conclude

All three capstones below share these features.
- **Hypotheses** (beyond key, pin and driver facts, which are deterministic and mostly CI-evaluated):
  - `∀ Class κ, ChildKnowledgeAfter … Class … κ →`; this is the only recursion-kind hypothesis;
  - the free `preparedA / argsOf / execChildren / children / calls`;
  - the free `L`/`linkA` program links (R8-1 / L15);
  - for the 4-hop chain, `ShippedHopsBindPins`.
- **Conclusion:** `∃ (Valid, ch)` with clauses, such that `Pr[accept ∧ Fails over ch-tree at depth ≤ d] ≤ work/2^123 + ∑_{k<D} κ k Q`. Here `D = d` for aggregation, `1 + d` for one hop, and `(m+1) + d` for `m+1` hops.
- The extractor in the conclusion is a bare `∃`. AGENTS.md §2 forbids exactly this. It is constrained only at nodes that are `Accepts ∧ Good`: below the root (and, in the outer system, below the outer node) it is whatever the hypothesis supplied.

| Capstone | Location | Recursion hypothesis | Bound |
|---|---|---|---|
| (a) Aggregated root | `MultiStarkAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123` (`:849`); `handwritten_aggr_compiledIxVM_pcd_depth_bits_123` (`:933-1011`, read in full); IxCCAiur `compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_…` (`CompiledIxVMAggrE2E.lean:10906`, `ChildKnowledgeAfter` at `+40`) | `ChildKnowledgeAfter` on `twoKeyRecSystem` with `VmChildStatementWithCap rowCap` and `AggrWitnessedRel(For)` | `work/2^123 + ∑_{k<d} κ k Q` |
| (b) EP1 one hop | `compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip` (`CompiledIxVMOuterExtract.lean:3115`), conclusion `SingleHopTransparentExtractConclusion` (`:1869-1925`) | `ChildKnowledgeAfter specO.setupO (outerExtractRecSystem …)` | `workO/2^124 + ∑_{k<1+d} κ k Q` |
| (c) Four-hop chain | `compiled_ixvm_shipped_4hop_extract_fixed_ixvm_aggr_vset_no_False_e2e` (`:4287`), conclusion `MultiHopExtractConclusion` (`:3853-3914`) | `ChildKnowledgeAfter specFinal.setupO (multiHopExtractRecSystem …)` | `workFinal/2^124 + ∑_{k<4+d} κ k Q`. `docs/security.md:137` notes the hop links have no instance at the pinned keys. |

**Status of each instantiation of the hypotheses:**
- **κ = 1:** satisfiable, given `AcceptedSound`, which is half-proved for (a) and plausibly true for (b) and (c) with a suitable `children`. The bound is ≥ 1, so the capstone is trivially true.
- **Empty class:** vacuous.
- **`allAdversaries`, κ < 1:** the hypothesis is expected false, so the capstone is meaningless.
- **Some other class:** no such class is defined.

So **no known instantiation makes these capstones meaningful.**

For (b) and (c) it is worse than for (a):
- Even the *root* of the aggregation tree is a child.
- In (a), the IxVM leaves that the root verifier might itself accept get `VmChildStatement` for free (`vmChildStatement_of_accepted_good`, `RecursionPcdIx.lean:115`).
- In (b) and (c), the verifier never accepts an inner node. So every IxVM leaf statement comes from the hypothesis's leaf clause, and **all** inner content is assumed.

**Count of capstones taking `ChildKnowledgeAfter`:**
- R23's figure of 77 covers IxCCAiur `Refine/EndToEnd` plus `StrictGap`.
- Over the whole claim scope, using `docs/claim-binders.md` (22 binder rows that mention `ChildKnowledgeAfter`, mapped through the theorem index), I count **159 of 507** claim theorems with a `ChildKnowledgeAfter` binder:

| Module | Theorems |
|---|---|
| CompiledIxVMOuterE2E | 37 |
| CompiledIxVMAggrE2E | 30 |
| CompiledIxVMOuterExtract | 19 |
| CompressWrapMultiHopE2E | 11 |
| ShippedCompressWrapMultiHopE2E | 10 |
| FrontendOuterE2E | 10 |
| ConstructiveMultiHopE2E | 7 |
| CompiledIxVMDlcOuterE2E | 6 |
| FrontendTiling2E2E | 6 |
| FrontendMultiHopE2E | 5 |
| ConstructiveMultiHopAllShapesE2E | 4 |
| CompiledIxVMDlcWitness | 4 |
| MultiStarkAggrPcd | 3 |
| StreamDriverFixedE2E | 3 |
| CompiledIxVMOuterAggrExtract | 2 |
| RecursionPcdDepth | 1 |
| CompiledIxVMAggrExtract | 1 |

- None takes `ChildExtractionAfter`.
- A source-level grep (with a heuristic for where a statement ends) finds 251 theorem statements mentioning it, including library lemmas.

**Mechanical restatement to `ChildExtractionAfter ∧ AcceptedSound`:**
- It is possible today only for the two-key system, through `parametric_childKnowledge_of_extraction_max` (`:1279`). Even there it trades the hypothesis for `ChildExtractionAfter` plus `AggregateExecutionRelFor`, and only at `rowCap = MAX_BATCH_ROWS`. The capstones take an arbitrary `rowCap`, and below the maximum the leaf half "asks more than the verifier checks" (`:1214`).
- For the outer and multi-hop systems there is no `AcceptedSound` lemma at all. It would need a chosen `children` that selects the `rootInner` from `exists_outerCompactStepWitnessed_of_mirrorLenient` (`:535`).
- More importantly, the restatement does not remove the problem: `ChildExtractionAfter` is exactly the part that is expected false below 1.

## 4. `AcceptedSound`

- **Leaf half.** It is proved for the IxVM key, unconditionally (`vmChildStatement_of_accepted_good`; `parametric_acceptedSound_max` `MultiStarkAggrPcd.lean:1248`). It is deterministic: CertiFRI validity gives the base-field statement, and acceptance plus the batch-policy gate give the rest.
- **Inner half.** It is `AggregateExecutionRelFor`: an accepted aggregation node with a valid extracted AIR witness implies an accepting `ix_aggr` source execution whose child calls decode to `R.children`.
  - This is a **deterministic circuit-refinement fact**, the same kind as the leaf half. It needs no cryptography.
  - Most of the machinery exists for the compiled aggregator: `compiledAggrStepWitness_of_checkedBatch` via `DigestLink` and `CompiledAggrEntrySound` (`CompiledPcd.lean:109-124`), and `compiledAggrEntrySound_of_certified` (`:65`).
  - Missing pieces:
    - `Accepts ∧ twoKeyGood` on `kA` ⇒ `CheckedBatch`, the analogue of the leaf lemma;
    - an evaluated `DigestLink` for aggregation-c (R8-1 / L15: nothing evaluates it);
    - a concrete `children`/`execChildren` decoder pinned to the shipped child-check bytes (`execChildrenDec`, per the `NativeRootConsumerV2.lean:24` doc);
    - for the handwritten `MultiStark.aggregateProgram`, an AIR-to-`ObsFn` refinement. I did not find one.
  - Estimate: 1–3 weeks for the compiled `fixed_ixvm_aggr`; more for the handwritten aggregator. I have low confidence in this estimate.
- **Proving it fixes vacuity at `κ = 1` only.** It does not supply any error below 1.

## 5. A correct assumption, and the literature

**What the literature does:**
- PCD from SNARKs (BCCT13) assumes knowledge soundness *with an efficient extractor* against *efficient* adversaries. Depth must be O(1) for rewinding or non-black-box extractors.
- Hash-based recursion (Fractal, COS20; Chiesa–Guan–Samocha–Yogev, TCC'24) proves security in a model where the circuit is **relativized**: the in-circuit hash *is* the oracle. Straight-line ROM extraction then composes with a depth-independent loss. The step that replaces the in-circuit oracle by a concrete hash is a separately named, non-falsifiable heuristic.
- Khovratovich–Rothblum–Soukhanov (2025) give practical attacks on Fiat–Shamir when the circuit can evaluate the hash. So this heuristic is known to fail for some protocols and needs per-protocol confidence.

**Why the current definition cannot be repaired by choosing a class:**
- `OracleComp` has no cost model, so a uniform or efficient class cannot be defined.
- An arbitrary `Class` predicate that excludes hard-wired false children also excludes the honest prover. In the model, the honest prover computes BLAKE3 without querying `G`, so its children are no different from hard-wired ones.

**Proposal: the relativized ROM theorem plus one prose heuristic.** Replace the hypothesis with a *theorem* about an idealized `RecSystem` whose circuit hash table is the oracle. Sketch against the existing definitions:

```lean
/-- In the relativized model, the circuit of a valid witness evaluates its hash on the oracle:
every child's verification table is in the log, and a child whose table is logged and which the
circuit verified is accepted by the verifier from the log. -/
structure Relativized (R : RecSystem Y Node) : Prop where
  logged : ∀ l n, R.Good l n → ∀ c ∈ R.children l n, CallsLogged (R.calls l n c) l
  stays  : ∀ l n, R.Good l n → ∀ c ∈ R.children l n,
    CallsLogged (R.calls l n c) l → Outcome (R.verifier.verifyM c) l true l

theorem childExtraction_relativized (R : RecSystem Y Node) (hR : Relativized R)
    (hKS : KnowledgeSoundAfter setup R.verifier R.Good κ₁) (B : ℕ)
    (hB : ∀ l n, (R.children l n).length ≤ B)
    (hS : AcceptedSound R Leaf Holds Witnessed) :
    ChildKnowledgeAfter setup R (allAdversaries _ _) Leaf Holds Witnessed
      fun k Q => (B ^ (k + 1) : ℝ) * κ₁ (NS + (Q + (B ^ (k + 1) + 1) * R.verifier.queries))
-- named extractor: Valid := Accepts ∧ Good, children := R.children (the log-reading extractor);
-- proof: level-k event ⇒ some node at depth k+1 is accepted from the log but ¬Good; union bound
-- over ≤ B^(k+1) paths, each reduced by `prob_le_experiment_logged`.
```

This version passes the three checks:
- **Class:** all `Q`-query adversaries, the natural class.
- **Error:** explicit, and below 1 for realistic parameters. Per node it is 2^-123 per unit of work, multiplied by the number of nodes N.
- **Refutations:** none applies. `leafChild` fails `hKS`. The hard-wired attack fails, because a fixed string is accepting against a random `G` only with negligible probability.

The release could then state:
- **classical ROM, relativized:** ≈ 123 − log2(work) − log2(N) bits, where N is the total number of verified nodes (leaves plus aggregation nodes plus hops). The loss grows with the number of nodes, not as a per-level rewinding blowup.
- **the one named heuristic, in prose:** "replacing the in-circuit oracle by keyed BLAKE3 preserves this".

What is required: an idealized (oracle-calling) semantics for the aggregation and shrink circuits' child checks; `Relativized` proved for them from the circuit refinement; the inner half of `AcceptedSound`; and the union-bound theorem. This is a multi-week project.

**Today this formulation does not exist in the tree, so no reformulated assumption meets checks (1)–(3).** I do not offer one as safe.

## 6. Release wording

**(i) Under today's theorems:**

> "Each verifier call is proved sound: 124 bits byte-ROM for one proof, 123 bits for two runs. This covers the root of an aggregation tree and the outer proof of a shrunk proof. Soundness of the proofs verified *inside* those circuits (aggregation children, shrink hops) is **not proved**. The end-to-end statements are conditional on `ChildKnowledgeAfter`, a knowledge assumption about circuits that evaluate concrete BLAKE3. No adversary class and no error below 1 are known for which it holds. Composition is conjectural, by the standard heuristic used by deployed recursive STARKs, with no stated security level. For aggregated and shrunk proofs we claim no bit security beyond the outermost verifier."

**(ii) After the relativized theorem lands:**

> "In the random-oracle model with the circuits' hash evaluations modelled as oracle calls, an accepted aggregated or shrunk proof implies every leaf statement except with probability ≤ (N+1)·work/2^123, where N is the number of verified nodes. Instantiating the in-circuit oracle by keyed BLAKE3 is a heuristic, which is not falsifiable and is known to fail for some protocols."

**Unaffected paths:**
- A direct single-batch IxVM-C proof verified natively (`ix verify --ixvm-vk`, the CompiledIxVM128 124-bit and 123-bit leaf theorems, `compiled_ixvm_leaf_sound_driver_…`).
- Native verification of one aggregation or outer proof, for the statement *of that circuit* (`outerVerify_sound`, `fixedCheckOf` knowledge). This covers the circuit's own statement only, not the inner claims.

## Earlier treatment in the audit

- `REPORT.md:17` explicitly does not re-report `ChildKnowledgeAfter` ("already disclosed").
- `A10-recursion.md:86` marked it out of scope.
- `C1-certifri-theory.md:58-66` (C1-6): CertiFRI's extractor is classical and non-constructive, with no knowledge-after-prefix result. Documented only.
- `R8-logup-budget.md:38-46,137`: the aggregator `DigestLink` is unevaluated. Documented as a fix direction; not answered.
- `R23-verify-external-review.md:44-63`: confirms the iff lemmas and the count of 77, and reads :229 as a refutation "at every κ < 1". That reading over-generalizes a toy control.
- **None of these concerns was answered in code**; all were only documented.
- New in this note:
  - the core engine is independent of the child circuit (accept-all substitution);
  - the outer system never accepts inner nodes;
  - the expected falsity at `allAdversaries`;
  - `docs/security.md:116` overclaims 123 bits;
  - the stale batch-policy sentence in the docs.

## Confidence and limits

- **High:** the definitions, the iff and refutation statements, the core engine's independence from `R`, and the outer system's acceptance of inner nodes. All were read in source.
- **Medium:** that the deployed instance fails below ≈ 1 for `allAdversaries`. This is an informal argument (existence of a BLAKE3-accepting false child, completeness of the honest root prover), and it is not formalized.
- **Not checked:**
  - the 159 count is from the generated binder index, not from elaboration;
  - the full long statements of most IxCCAiur capstones (I read three in full);
  - CertiFRI's knowledge-theorem internals;
  - whether a `Relativized` semantics can be stated cheaply for Aiur's BLAKE3 gadget.
