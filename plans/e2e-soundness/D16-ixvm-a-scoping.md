# D16: IxVM-A under the 0.5 kernel plan (K1), scoped

Read-only study, 2026-12-17, tree `e2e-soundness-upstream` (toolchain v4.34.1). Nothing was built
or run apart from `grep`, `wc`, `awk` and a line-matching script. Tags: **[read]** means file:line
was read; **[measured]** gives the command (run from the repo root unless it says otherwise);
**[estimate]** is mine. Upstream con-leche was read with `git show 7efab414:<path>` only.

## Recommendation

**Option (iii-a): port IxVM-A to the one checked route by reusing its own reconstruction, and
delete its model advice.** IxVM-A already runs most of the checked route's executed side:
recursor generation over the flattened family, syntactic comparison with the stored recursors,
derivation of auxiliary members, positivity on the block's own constructors, and Lean's
large-elimination rule (§1.2). What it lacks are Lean's checks on the auxiliary members
(positivity and universes) and gate G's pins. Without those it is more permissive than Lean for
any block that has a model. The port:

- deletes channel 7 and the advice checks;
- adds the missing checks;
- keeps IxCK's native record as a proof-level special case, so IxVM-A's 108 native files keep
  their target;
- retargets the family proofs to the new block record over `Judgements`.

**Size [estimate]:**

| Where | Removed | Added or changed |
|---|---|---|
| Executed Aiur | 1.5k to 1.9k lines | 0.4k to 1.0k lines |
| IxVM-A proofs | 80k to 120k lines (advice and family-alias layers) | 45k to 95k lines |
| IxCK | — | 2k to 6k lines for the bridge from the native record to the block record |

The proof figure is the dominant cost. It is of the same order as all of K3 on the IxCK side
(26k to 48k lines, D13 §7.1).

**Place in the stage order.** It starts after K3 step 2 (the block record over `Judgements` is
fixed) and runs alongside K3 steps 3 to 6 and K2. It must land before K3 step 6 deletes IxCK's
modeled route, and before K5 and K6. Its first step goes into K0 (§7).

**What it means for K4.** IxVM-A adds 20k to 60k proof lines and 0.3k to 0.8k executed lines to
K4's cost (§5). K4's go or no-go must be decided **before** IxVM-A's K3 port is written. If not,
the port is done twice: once over the annotated `rulesJ` and once over the annotation-free rules.
If K4 is not done, IxVM-A stays annotated and nothing below changes.

## 1. What IxVM-A is today

### 1.1 Sizes

**IxVM-A package sizes [measured]**

| Package | Files | Lines | Command |
|---|---:|---:|---|
| `IxVM_A/` | 149 | 64,742 | `find IxVM_A -name '*.lean' \| xargs wc -l` |
| Executed Aiur source (`IxVM_A/IxVM_A/Source/`) | — | 25,113 | same command on that directory |
| `IxVM_A_Refinement/` | 810 | 487,984 | same command on that directory |
| `Ix/IxVM_A/` (statements, table validity, deserialiser proofs) | — | 23,155 | same command on that directory |
| `Ix/Cert/IxVMBridge/` | — | 7,874 | same command on that directory |

- `ObsNames.lean` (37,449 lines) is a generated name table and accounts for most of `IxVM_A/`.
- The executed source has 1,080 `aiur_fn⟦` functions [measured: `grep -c 'aiur_fn⟦' IxVM_A/IxVM_A/Source/*.lean`, summed].

**Executed kernel files** [measured: `wc -l` for lines; functions with `grep -c '^def .*aiur_fn'`]

| File | Lines | Functions |
|---|---:|---:|
| KernelCheck | 4,300 | 186 |
| KernelModeled | 3,349 | 128 |
| KernelRoleSpec | 2,891 | 63 |
| KernelClaim | 1,965 | 93 |
| KernelRoles | 1,769 | 87 |
| KernelWhnf | 1,640 | 64 |
| KernelDefEq | 1,489 | 61 |
| KernelNatPrim | 1,368 | 62 |
| KernelLevels | 1,088 | 52 |
| IxonDeserialize | 1,023 | 59 |
| Convert | 712 | 31 |
| IxonSerialize | 673 | 49 |
| KernelSubst | 472 | 25 |
| KernelInfer | 415 | 23 |
| KernelKlimbs | 379 | 22 |
| Ingress | 285 | 15 |
| KernelGuard | 231 | 15 |
| KernelInferOnly | 223 | 11 |

**Refinement proofs by directory** [measured: `find <dir> -name '*.lean' | xargs wc -l`]

| Directory | Files | Lines |
|---|---:|---:|
| Binding | 137 | 91,930 |
| Assembly | 208 | 80,114 |
| Decl | 61 | 69,316 |
| FamilyAlias | 82 | 55,625 |
| Ingress | 34 | 24,532 |
| Claim | 31 | 22,708 |
| RoleVal | 27 | 21,929 |
| TwinFamily | 20 | 20,367 |
| FamilyGraph | 25 | 17,534 |
| Core | 37 | 12,923 |
| Endpoint | 10 | 11,107 |
| StatementRel | 25 | 10,909 |
| Nat | 12 | 9,399 |
| Iota | 11 | 5,522 |
| others | — | under 7k each |

**Other packages, for scale [measured, same commands]**

| Package | Files | Lines |
|---|---:|---:|
| IxCK | 811 | 474,403 |
| IxCCAiur | 789 | 1,063,062 |
| IxCC | 3,117 | 1,220,144 |
| Aiur | 710 | 226,955 |

### 1.2 Inductive handling

**Two routes.** `block_is_modeled` (`KernelModeled.lean:92-110`) [read] sends a block to the
modeled route if it has two or more types or a syntactic nested occurrence. Otherwise the block
takes the native route.

**Native route.** It is in `check_const` (`KernelCheck.lean:3990-4137`) [read]:

- Inductive: `check_inductive_shape` and `check_block_peer_param_agreement`.
- Constructor: `check_param_agreement`, `check_field_universes` and `check_positivity`.
- Recursor: `n_mot = 1`, then `check_recursor_member`.
- The K flag is recomputed by `compute_k_target` (`KernelCheck.lean:1034-1063`) [read]. That
  function is Lean's rule: solo, result level syntactically zero, one constructor with zero
  fields. It is asserted equal to the record's flag at `KernelCheck.lean:3757-3759` [read].
- The native recursor is regenerated "as the reference kernel generates it" by the `nat_*`
  functions (`KernelCheck.lean:1981-2440`, `nat_rec_check` at 2400) [read].
- Large elimination uses `is_large_eliminator` (`KernelCheck.lean:918`) [read], which is Lean's
  rule including the single-constructor case.

**Modeled route.** At the inductive (`KernelCheck.lean` in `check_const`) [read]:

- no role;
- a syntactic former telescope (`former_is_tele`);
- `check_modeled_ctors`;
- `check_modeled_block`.

At a recursor: `k_flag = 0` (`KernelCheck.lean:4132`) [read], safe, then `check_family`
(`KernelModeled.lean:1117-1194`) [read]. `check_family` does the following:

- reads the payload of `rec_block` from channel 7;
- `check_witnesses` and `check_advice_records`;
- `members_val`: each member's type is structurally equal, under the address rename, to an
  advice model's type (`KernelModeled.lean:1801-1838`) [read];
- `block_elim` (1202-1212) [read]: level count, result universe, and
  `univ_offset = level_is_not_zero(lvl)`;
- `build_flat_block` and `check_nested_aux`: the auxiliary members are derived from the
  constructors and compared with the payload's as a set with counts (1345-1355) [read];
- `n_recs = |flat|`;
- `family_refs_ok`;
- `check_recs` (1912-1973) [read]: no K, safe, `rnp = np`, motive and carrier positions, then
  per member `check_recursor_canonical_at` (`KernelCheck.lean:2740-2800`) [read], then rules
  against the advice iota theorems (`check_iota_rule`, 2101 onward);
- `check_projs`: projection models (2611-3210) [read].

**The recursor comparison is syntactic.** `canonical_rules_at_pos` (`KernelCheck.lean:2802-2866`)
[read] compares types with `kexpr_struct_eq` or by `wrap_rel` "full consumption". The comment at
that site says "up to definitional equality", but the code is syntactic. `populate_rules` and
`compare_rules` are syntactic too. So IxVM-A already has R30's G6 (recursors compared
syntactically with the generated ones) and G7 (one recursor per class, through `n_recs = |flat|`)
for modeled blocks, and enforcing.

**Positivity on modeled blocks.** `check_modeled_pos_aug` (`KernelModeled.lean:1214-1265`) [read]
is a whnf-based check on the block's own constructors. At a head that is an outside inductive it
checks only that the head is fully applied and that the indices do not mention the block
(1243-1248) [read]. Lean instead translates the nested occurrence into an auxiliary member and
checks that member's constructors (`elim_nested_inductive` in `inductive.cpp`). IxVM-A has no
such check.

**Universes on modeled blocks.** `peers_agree` (1314-1331) [read] and `block_elim` read only the
block's own types. Auxiliary members get no universe or elimination check (R22 M5, D9 §3.1).

**Why the D9 fixtures are rejected today.** They are rejected for lack of a model, not by a check
Lean makes. `Tests/Ix/IxVM/MustReject.lean:181` [read] pins these cases to "no model advice for a
mutual or nested block" (the pins are at 197-206) [read]:

- `nonempty-nest/*`: `T | mk : Nonempty T → T` (422-430);
- `peer-negative/*`: a negative occurrence behind a mutual container's peer (449-458).

Each is inconsistent, so no model exists. A block that Lean rejects but that has a model would be
accepted. That is an unnamed superset of Lean.

### 1.3 Projections, annotations, certificates

**Data types.** In `KernelTypes.lean` [read], `Lam(KExpr, KExpr, KLevel)` and
`Forall(KExpr, KExpr, KLevel)` carry a datum level per binder.

**Projections.** `red_proj` (`KernelWhnf.lean:130-178`) [read]:

- fires on a sort that is never zero;
- needs `certs_licensed` on a sort that may be nonzero, and otherwise stays stuck;
- is gated by `proj_allowed_at`, which for modeled blocks reads the projection models.

**Beta.** `peel_beta` gates on `level_is_not_zero(bl)`. The certificate path `peel_beta_cert`
(94-128) [read] runs `k_infer_only` and `k_is_def_eq` against the domain.

**Three normalisers.**

- `whnf`: `whnf_proj_head` (267-280) [read] returns the reduced scrutinee when stuck.
- `whnf_struct_core`, with no delta: `whnf_struct_core_proj` (1423-1432) [read] returns the
  original term when stuck. This is Lean's cheap-projection behaviour.
- `whnf_nd`: `whnf_nd_proj_head` (1507-1520) [read] returns the reduced scrutinee.

**Definitional equality.** `k_is_def_eq` (`KernelDefEq.lean:115`) → `k_is_def_eq_slow_nd`
(365-377) [read] runs these steps in order:

1. `whnf_struct_core` on both sides;
2. `whnf_nd`;
3. `de_rescue_tier`: proof irrelevance, unit-like, structure eta both ways, Nat offsets;
4. `lazy_delta_loop(…,16)`;
5. a structure tree with credit 8;
6. an eager fallback.

`pw_eq` is used in λ and ∀ congruence (581, 596) [read]. The algorithm differs structurally from
Lean's and from IxCK's cores. That only affects completeness, because what is proved is that each
step is an instance of a `Rules` judgement.

## 2. What is proved today

**The headline theorem.** `theorem circuitComposed : CircuitComposed` has no hypotheses and uses
only the standard axioms. It is assembled in `IxVM_A_Refinement/Endpoint/ComposedResidual.lean:330-420`
[read] from four telescopes: binding, family (`FamilyAlias.familyBlockCheckRow_of_run`), twin
(`TwinFamily.familyTwinWF_closed`) and native block.

**What `CircuitComposed` says.** It is `CircuitSound (fun callsB dB => CircuitSound (fun callsA dA
=> ComposedSpec …))` (`Ix/IxVM_A/Consistency/TableValid.lean:750-752`) [read].

**The tier of `CircuitSound`.** It is the Aiur compiled-artifact tier
(`Ix/IxVM_A/Refinement/Statement.lean:240-276`) [read]. Every artifact meeting these conditions
has an observed source run of `verify_claim` whose calls are in the ROM:

- depth-certified, `bits ≤ 24`;
- a well-formed plan;
- a valid ROM of at most 2^39 entries and at most 2^39 rows;
- `checkMemo` returns ok.

**What `ComposedSpec` says.** Under the scope `InScopeTyping` (601-614 and 543-546) [read], it
yields a BLAKE3 collision or `ConsistentReadOver` (504-516). The scope is no user axioms, no
assumptions and no literal class; the standard axioms are in scope (245) [read].
`ConsistentReadOver` is: the table is valid and the claimed environment has a `Model` in every
`SetTheory`.

**How the proofs reach IxCK.** The proofs are about the executed function: the Aiur source
semantics of the code that is compiled. They target IxCK's **rules tier**:

- `rulesJ` appears in 94 files and 562 lines;
- `IndRoutesJ` in 33 files and 118 lines;
- `Judgements` in 46 files.

They do not target IxCK's executed cores: `CoreFast`, `CoreFinal`, `Silent` and `whnfFast` appear
in no file. Command [measured]: `grep -rlE '<pat>' IxVM_A_Refinement | wc -l`.

The native route goes through `DeclRunJ rulesJ (IndRoutesJ rulesJ env)`
(`Assembly/NativeBlockRegister.lean:213`) [read]. The modeled route goes through IxCK's
`declIndRenJ` (`IxCK/Kernel/Model/DeclIndRen.lean:111`) [read], with advice models installed at
`auxKey … .model` inside the proof (`FamilyAlias/Step.lean`; `IxCK/Kernel/Key.lean:535`) [read].

**Import surface.** 153 distinct IxCK modules [measured:
`grep -rh '^import IxCK' IxVM_A_Refinement Ix/IxVM_A | sort -u | wc -l`].

**The gap to "accept implies claim"** [read, R20 and `Ix/Cli/ClaimPolicy.lean:600-631`].

Direct runs:

- `circuitComposed` speaks of circuit runs. No theorem joins `ixVerifyOnce` acceptance to such
  runs; the CLI says so itself ("that this verifier's acceptance implies such circuit runs is not
  proved", 616-621).
- Without a binding proof the CLI prints "theorem: none" (622-624).
- The key-to-program link is the structure `IxVMLink` (`Ix/Cert/IxVMBridge/Final.lean:83-121`)
  [read]. Its `cert : IxVM_A.CompiledCert` is never constructed in the kernel
  (`IxVM_A/IxVM_A/CompiledCert.lean` header) [read]. So that link is an execution fact.
- `ixvm_two_run_soundness_end_to_end` (`Ix/Cert/IxVMBridge/EndToEnd.lean`) [read] still assumes
  the link, the key checks and the random-oracle model.

Sharded runs:

- `circuitShardedComposed` (`IxVM_A_Refinement/Endpoint/ConditionalShards.lean:3586`) [read]
  needs `ClosedShardPartition` and `NoBlockAssumedRef`
  (`Ix/Cert/Aggr/IxVMAConditionalShardBridge.lean:262-275`) [read].
- It also needs the shards' ROM entries combined to be at most 2^39 (259-266) [read].

Aggregated runs rest on `ChildKnowledgeAfter`, which the CLI calls a heuristic (ClaimPolicy 601)
[read].

All routes conclude "the environment has a model", not "Lean's kernel accepts" (IX-46). That gap
is also IxVM-C's.

## 3. What K2, K3 and K4 touch, measured

Scope of every count: `IxVM_A_Refinement` and `Ix/IxVM_A`, with `grep -rlE '<pattern>' … | wc -l`
for files and `xargs wc -l` for those files' lines.

| Set | Pattern (abbreviated) | Files | Lines in those files |
|---|---|---:|---:|
| Native records (K3 step 5) | `DeclNativeRunJ\|nativeParts?\|NativeParts\|checkNative\|DeclNativeNoRecRunJ\|nativePartsNoRec` | 62 | 48,758 |
| Modeled, IxCK side (K3 step 6) | `DeclIndRunJ\|auxKey\|isModelAux\|KeptKey\|claimedEnv\|IotaThm\|iotaThm\|IndMembersRunJ\|IndRecsRunJ\|MemberValRunJ\|ProvisionRecsRunJ` | 100 | 99,542 |
| Modeled, circuit side | `check_family\|member_val\|members_val\|check_iota_rule\|check_projs\|check_proj_pure\|read_payload\|check_witness\|check_advice\|nested_walk\|check_nested_aux\|block_is_modeled\|fire_ok\|modeled_proj_eligible\|proj_allowed_at\|KernelModeled` | 143 | 148,184 |
| Routes | `IndRoutesJ\|DeclRecTwin` | 46 | 55,563 |
| **Union of the four** | | **284** | **248,755** |
| Annotations and certificates (K4) | `BinderMeta\|\.pw\b\|PropWhen\|betaGate\|Certs\b\|EtaProjCerts\|preAnnot\|iotaCert\|lamPW\|appSkip\|Annot\b\|AnnotTerm\|denoteMeta\|J\.annot\|\.annot\b` | 218 | 220,285 |
| Executed cores (K2) | `CoreFast\|CoreFinal\|Silent\|whnfFast` | 0 | 0 |

Notes on these sets:

- D13's native pattern gives 60 files and 47,561 lines; K1 risk 3 quotes that figure.
- D13's broad `DeclIndRunJ|Modeled|modeled` gives 229 files and 216,294 lines, comments included.
- The union is broken down by directory (Assembly 80, FamilyAlias 63, Binding 40, Decl 36,
  FamilyGraph 14, TwinFamily 12) [measured, same pipeline with `cut -d/ -f2 | sort | uniq -c`].

**Proof groups by role** [measured: `find`/`ls <glob> | xargs wc -l`]

| Role | Groups | Files | Lines |
|---|---|---:|---:|
| Serve the advice route only | FamilyAlias | 82 | 55,625 |
| | TwinFamily | 20 | 20,367 |
| | Decl/Modeled* | 10 | 19,203 |
| | Iota | 11 | 5,522 |
| | Decl/Family* | 6 | 2,359 |
| | advice payload and witness files in Binding | 5 | 953 |
| | **Total** | **134** | **104,029** |
| Reusable under option (iii-a) | Binding/FamilyRecon* (the recursor reconstruction mirrored function by function) | 18 | 25,791 |
| | FamilyGraph (flattening) | 25 | 17,534 |
| Native route | `Assembly/Native*` and `Decl/Native*` | 108 | 56,338 |

The FamilyRecon header is at `Binding/FamilyRecon.lean:1-55` [read].

**IxCK's modeled-route proofs.** 22 IxCK files reference `DeclIndRunJ`, `DeclIndRenRunJ` or
`declIndRenJ`: 21,593 lines [measured]. `IxCK/Kernel/Model/Ind*.lean` and `Iota*.lean` total
21,591 lines [measured]. K3 step 6 deletes them. Any option that keeps advice must keep them.

**K2 needs nothing of IxVM-A.** It edits executed cores that IxVM-A does not refine (0 files). The
only exposure is if K2 changes `Rules.Red`. D15 §3 and K1 §3 describe K2 as a strategy flag in the
cores, not a rules change.

## 4. Design options

**Rules applied to each option.** Fully sound; never more permissive than Lean v4.34.1 unless the
divergence is named; proofs about the executed function; no hidden hypotheses.

### (i) Hand-port upstream's checked route as new Aiur code

This means writing a new installer in Aiur that mirrors con-leche's `Inductives/*`. Those files
total 5,838 lines at `7efab414`, of which Positivity is 1,672, StructParts 686, RecCheck 619 and
GenRec 595 [measured: `git show 7efab414:<f> | wc -l` over `git ls-tree` of
`ConLeche/Kernel/Inductives`]. Then refine it.

- Executed: +2k to +4k lines and −2k to −3.5k lines [estimate; KernelModeled plus the native
  `nat_*` family, replaced].
- Proof: 90k to 160k lines [estimate]. The native ratio is about 56k proof lines for about 2k
  executed lines (`Assembly/Native*`, `Decl/Native*` against `check_inductive_shape`,
  `check_positivity`, `nat_*`). On top of that, all 284 files of the inductive surface are
  restated.
- Basis: the new block record and the model-existence theorem from K3.

It meets every rule. It throws away the reconstruction IxVM-A already runs and has proved
(FamilyRecon, 25.8k lines). **Not recommended.**

### (ii) Keep models as advice, made faithful to Lean

Keep channel 7, `member_val`, the iota and projection models. Add aux-member positivity and
universes and gate G (G1 to G7) so the route is no more permissive than Lean.

- Executed: +0.5k to +1.0k lines; nothing deleted [estimate; R30's G sizes total 490 to 670
  lines, minus G6 and G7, which IxVM-A already has, plus aux-member checks].
- IxVM-A proof: +15k to +35k lines [estimate].
- What must be kept alive for IxVM-A only:
  - IxCK's modeled-route soundness (about 21.6k lines [measured above]);
  - `auxKey`, `claimedEnv` and `KeptKey` (inside the 100-file set);
  - the producer's model generator and channel 7 in the prover;
  - R22 M5's exposure.

Judged against the rules:

- Soundness holds; the models are untrusted advice checked against the record.
- It can be made Lean-faithful only with the same G checks as (iii-a).
- The cost is **two inductive metatheories in IxCK** (the checked route plus the modeled route),
  which K1 §1 was written to remove. Independence does not improve (below).
- Using K3's model-existence theorem instead of `declIndRenJ` makes the advice redundant, which
  collapses (ii) into (iii-a).

It is cheapest in new proof lines. Its standing cost is about 22k lines of IxCK metatheory, plus
the generator, kept for one consumer. **Not recommended** unless K3 slips past 0.5.

### (iii-a) Reuse IxVM-A's reconstruction, drop the advice (recommended)

Executed, in `KernelModeled` and `KernelCheck`:

1. Delete the advice path. The candidate functions span 1,832 of KernelModeled's 3,290 function
   lines [measured: `awk` over each `def … aiur_fn` span; my classification of which functions
   serve only the advice]. They are:
   - `read_payload`, `check_witnesses`, `check_advice_records` and the projection-of-advice walk;
   - `members_val`, `member_val` and `rename*`;
   - `check_rules`, `check_iota_rule` and their telescope helpers;
   - `check_projs`, `check_proj_pure*` and `check_unpack_*`.

   Some helpers may be shared, so −1.5k to −1.9k lines [estimate].
2. Add Lean's `elim_nested_inductive` view. After `build_flat_block`, the auxiliary members'
   constructors, with the outer parameters instantiated, are checked:
   - positivity, by the existing `check_positivity` and `check_valid_ind_app`
     (`KernelCheck.lean:477-500`) [read], reused;
   - field universes, by `check_field_universes`, reused;
   - elimination level, by `block_elim` over all members.
3. Add the G checks IxVM-A lacks:
   - G2: uniform occurrences before `let` is inlined;
   - G3: the auxiliary list in Lean's discovery order, where today it is a set
     (`check_nested_aux` 1345-1355);
   - G5: Lean's elimination rule in both directions, including small-for-large;
   - G1: the remaining pins on modeled records.
   - The modeled K flag is already pinned to 0, which is Lean's value for mutual blocks: Lean
     requires a solo inductive for K.
4. Projections in modeled blocks: `proj_allowed_at` reads the constructor arity from the record
   instead of a projection model.

Steps 2 to 4 total +0.4k to +1.0k lines [estimate, from R30's G1-G7 sizes, discounting reuse].

Proof:

- Retarget the family telescope from `declIndRenJ` and advice to K3's block record over
  `Judgements`, with IxVM-A supplying the run's normal-form table. IxVM-A's `whnf` steps
  already refine `Rules.Red`, so the table is built from proved steps.
- Reuse FamilyRecon and FamilyGraph.
- Delete the 134 advice-only files (104k lines) and the advice layers in Assembly and Binding.
- Native route: if K3 step 5 deletes IxCK's native pair, IxCK keeps `DeclNativeRunJ` as a
  definition and proves once that a native run is an instance of the block record (2k to 6k lines
  [estimate]). IxVM-A's 108 native files are then untouched apart from the endpoint.
- New and changed proof: 45k to 95k lines; deleted: 80k to 120k lines [estimate]. The range is
  wide because the cost of the normal-form-table design inside IxVM-A is untested (K1 risk 1).

It meets every rule. It closes the over-acceptance named in §1.2 without naming a divergence.

### (iii-b) Refuse mutual and nested blocks (the floor, not recommended)

Delete KernelModeled and its about 104k to 150k proof lines. Rejecting is always sound and never
more permissive. But 552,670 of Mathlib's 661,304 definition records reach a modeled block (E2,
via K1 §2) [read]. Many of IxCC's, IxCCAiur's and Aiur's own types are nested too: 31, 13 and 21
inductives whose constructors mention `List`, `Array`, `Option` or `×` of themselves [measured: a
line-matching script over `inductive` bodies; heuristic, undercounts mutual blocks]. So
IxVM-A could check almost no real environment, and bootstrapping (§6) becomes impossible.

### Independence

What is independent:

- Under (iii-a), IxVM-A is independent of IxVM-C in its executed code: hand-authored Aiur against
  CoreFinal compiled by IxCCAiur.
- It is independent in its refinement proofs: Aiur source semantics to `Rules`, against IxCCAiur's
  compile proofs to CoreFinal.
- It is independent in its compile chain: `Aiur.Optimized` with `CompiledCert`, against IxCCAiur.

What is shared, under every option:

- IxCK's statement objects: `Model`, `SetTheory`, `Rules`, the block record and the
  model-existence theorem;
- the STARK layer and its random-oracle model;
- Lean's kernel, which checks all the proofs.

Option (ii) does not buy real diversity, because its advice metatheory is in IxCK too and is
checked by the same Lean kernel.

### Can a differential gate be a theorem?

Agreement on accepted inputs, "IxVM-A accepts if and only if IxVM-C accepts", would need
completeness proofs of both. That is infeasible, so agreement stays a test: differential CI over
Init, Std and Mathlib shards. Two parts can be theorems:

1. Both backends' accept theorems conclude the same Prop. They already do: `ConsistentReadOver`.
2. If gate G is stated once as a Prop predicate in K0's statement-lock module (R31 item 7), each
   backend can prove "accept implies G(block)". "Never more permissive than G" then becomes a
   theorem for both. G's faithfulness to Lean v4.34.1 stays a test against the conformance
   battery (K0 item 2).

The cost of item 2 is about 1k to 3k lines per backend [estimate].

## 5. K2 and K4 in IxVM-A

### K2

Nothing is required (§3). IxVM-A already uses a cheap, delta-free normaliser at defeq entry that
keeps a stuck projection unchanged (`whnf_struct_core_proj`). Its `whnf` and `whnf_nd` return the
reduced scrutinee (§1.3), which `Rules` allows.

Aligning IxVM-A's strategy with Lean's cheap mode would cost 50 to 150 executed lines and 0.5k to
2k proof lines [estimate]. It is worth doing only if K0's counters show a row saving. It does not
affect soundness or Lean-faithfulness, only completeness and cost.

### K4: what IxVM-A uses today

- binder datum levels in `KExpr` (`KernelTypes.lean`);
- `peel_beta` gating and `peel_beta_cert`;
- `certs_licensed` in `red_proj` and the iota certificates;
- `pw_eq` in congruence;
- proof irrelevance read from the datum.

These appear on 157 lines in 10 executed files [measured: `grep -cE` with the annotation pattern
over `IxVM_A/IxVM_A/Source/*.lean`]: KernelCheck 54, KernelWhnf 31, KernelModeled 21, Convert 17,
KernelInferOnly 14, KernelDefEq 10. The wire reader's proof is
`Ix/IxVM_A/Refinement/DeserializeBinders.lean` (1,280 lines) [measured].

### K4 cost range for IxVM-A [estimate]

| Choice | Executed lines | Proof lines | Effect on IxCK |
|---|---:|---:|---|
| (a) IxVM-A goes annotation-free with IxCK | 0.3k to 0.8k changed, plus inference at λ congruence and eta | 20k to 60k changed, over the 218-file surface (D14's range, re-measured here) | none |
| (b) IxVM-A keeps the datum as a summary it checks itself | — | small | the annotated rules (`J.annot`, `Rules.Annot`, `PropWhen`) stay alive as a library, which shrinks K4's IxCK deletions; needs D14 wire option (i), a compile-side annotator that keeps the bytes |
| (c) IxVM-A computes the datum in-circuit | +0.5k to +1.5k | 5k to 15k | unknown row cost |

**Drivers of the range:**

1. Whether IxCK's `Expr` keeps a `BinderMeta` field that is ignored. `BinderMeta` alone is in 155
   files and 675 lines [measured], and its plumbing survives if the field stays.
2. The wire decision (K1 decision 3).
3. How much of `PropWhen` (46 files), `betaGate` (13 files) and `Certs` (26 files) leaves `Rules`
   [measured].
4. The λ-body-type rule in `KernelInferOnly`.
5. Ordering. IxVM-A's K3 port written over annotated `rulesJ`, then redone, adds 10k to 25k lines
   [estimate, by analogy with K1's 15k to 17k rework of K3 for IxCK].

**The performance condition** for K4 must be measured on IxVM-A as well, in rows per function
through `bench-ixvm --mode execute` (`Benchmarks/IxVM.lean:12`) [read]. K0 item 4 counts only on
`CoreFinal`.

## 6. Bootstrapping trust in IxCC

**What IxVM-A would check.** A `checkEnv` claim over the Ixon compilation of a Lean environment
holding IxCCAiur's correctness theorems for the pinned IxVM-C program, together with every
dependency and proof:

- IxCCAiur (1.06M lines), IxCK (474k), Aiur (227k);
- CertiFRI;
- the root `ix` package, which pulls in a Mathlib slice (IxCCAiur depends on `ix`, which depends
  on Mathlib, per the lakefiles) [read];
- Lean core and Std.

**Size.**

| Closure | Constants | Source |
|---|---:|---|
| Definitional closures without proofs | 9k to 60k | `docs/claims.md:94-124` [read]: `ixvm-c-closure-manifest` 43,226; `compiled-ixvm-e2e` 60,000; `circuit-composed` 9,076 |
| Full proof closure of one Mathlib-based CertiFRI theorem (an analogue) | 44,349 | `IxCC/docs/ep1-bridge.md:560-590` [read]; 98.4 MB `.ixe` |
| IxCCAiur's theorems | 0.3M to 1.5M | [estimate, from about 120k top-level declarations across IxCC, IxCCAiur and IxCK (60.7k, 39.5k, 20.3k) times 3 to 10 kernel constants each, plus Mathlib] |

The CertiFRI closure checked on the IxCK host in 1m16s on 16 workers [read].

**What blocks it.**

1. **Mutual and nested blocks.** IxCC's own ASTs are nested (§4 (iii-b)). Every block needs either
   advice (ii) or the checked route (iii-a). Under (iii-b) bootstrapping is impossible.
2. **Proving cost.** IxVM proving costs 0.39 to 126.8 billion FFT units for closures of 52 to
   3,638 constants (`docs/benchmarking.md:104-163`) [read]. That is the default backend; the doc
   also mentions `--ixvm-a` (`Benchmarks/IxVM.lean:55`) [read]. Scaling to 10^5 to 10^6 constants
   is 10^2 to 10^3 times the largest measured run [estimate]. It must be sharded.
   - The sharded theorem needs a closed partition and `NoBlockAssumedRef`. It caps the shards'
     combined ROM at 2^39 entries [read, §2]. That cap is about 5×10^11 and is not binding at
     about 10^9 bytes [estimate].
   - Recursive aggregation rests on `ChildKnowledgeAfter`, which is not proved (W8).
3. **Kernel-reduction proofs.** `decide +kernel` appears in 114 IxCCAiur, 69 IxCC and 10 IxCK
   files [measured: `grep -rl 'decide +kernel' <pkg> | wc -l`]. These are heavy kernel
   reductions inside IxVM-A rows, at unmeasured cost.
   - `native_decide` (the `Lean.ofReduceBool` axiom) is outside IxVM-A's scope. `grep -rl` finds
     121 IxCCAiur files mentioning it, but the uncommented uses I sampled were none.
     IxCCAiur's headline theorems print `[propext, Classical.choice, Quot.sound]`
     (e.g. `IxCCAiur/IxCCAiur/BigNatClaim.lean:49`) [read].
   - It has to be audited per root.
4. **Scope.** The standard axioms are in scope (`TableValid.lean:245`) [read]. User axioms,
   assumed leaves and literal classes are not (543-546) [read]. IxCK has 6 `axiom` declarations,
   IxCC 2 and Aiur 1 [measured: `grep -rhE '^\s*(private )?axiom '`]. Any of these in the closure
   puts the claim out of scope.

**The trust statement it would give.** Assume no BLAKE3 collision and no STARK failure (random
oracle). Then the environment at root `R`, which contains the theorem `T` "IxVM-C's compiled
circuit run implies CircuitSound for CoreFinal's spec", has a model in every set theory. So `T`
holds in the model.

It replaces "Lean's kernel on a developer's machine checked IxCCAiur" with "IxVM-A's circuit
checked it". The trust in IxVM-A is then its refinement proofs, which Lean checked once, and its
own compile certificate.

**Assumptions that remain:**

1. IxVM-A's own key link: `IxVMLink`, whose `CompiledCert` is built at run time, not in the
   kernel.
2. IxVM-C's key link. W7: 2,436 functions and 317 circuits, with no feasible kernel theorem
   (`ShippedIxvmCLinked`). A bootstrap through IxVM-A cannot remove this, because the compile run
   is an execution fact, not a theorem in `R`.
3. Statement faithfulness: that `T`'s address is the intended statement. This is the statement
   lock, K0 item 1.
4. Model-to-truth adequacy for `T` (IX-46 again).
5. Lean as the Gen-0 seed (`IxCC/docs/compiler-design.md:1399-1414`) [read].

**Verdict.** The bootstrap is possible in principle after 0.5, on top of (iii-a), aggregation
soundness and a measured large-environment run. It is not a 0.5 deliverable. Its one requirement
on 0.5 is that IxVM-A be **complete on honest mutual and nested blocks**, which rules out
(iii-b), and that the closure be audited for `ofReduceBool` and user axioms.

## 7. Order and the smallest first step

**Order.**

- **K0** gets four IxVM-A items:
  - (a) A report-only run of IxVM-A's existing reconstruction (G3 order and G6 comparison) over
    Init and Std, logging differences from Lean's auxiliary order.
  - (b) Two must-reject fixtures that are consistent but rejected by Lean, so IxVM-A's model
    route accepts them today. For example: a nested occurrence inside a non-positive container
    that has a set model; or a nested auxiliary whose field universe exceeds the block's in
    `Prop`, with large elimination. They are pinned report-only. The existing `nonempty-nest`
    and `peer-negative` cases are inconsistent, so they do not exercise the gap.
  - (c) IxVM-A row counters for K4's measurement.
  - (d) In the go/no-go week (K0 item 6), restate one native single block
    (`Assembly/NativeBlockRegister.lean:213`) against the draft block record.
- **K1** does not touch IxVM-A.
- **K2** runs in parallel. IxVM-A needs no change.
- **K3** order:
  1. Steps 1 and 2 first.
  2. Then IxVM-A's executed changes (delete advice, add the aux checks and G) and their proofs,
     alongside IxCK's steps 3 and 4.
  3. The IxCK bridge from native to block record goes in with step 5.
  4. Step 6 (deleting IxCK's modeled route) waits for IxVM-A's family proofs to stop importing
     `declIndRenJ`.
- **K4** is decided before IxVM-A's K3 proofs are written (§5). If it goes ahead, IxVM-A's K3
  port is written once, against the final rules.
- **K5** applies to IxVM-A's capstone too: the same restatement over the decoded input.
- **K6** includes the `ixvm-a` key pin (`tools/formal-aiur.keys:19`) [read].

**What can run in parallel.** IxVM-A's executed changes (+0.4k to +1.0k) and the G-as-Prop
statement can run with IxCK's K3 steps 3 and 4. The deletions of the 134 advice files wait for
the retarget.

**Smallest first step** [estimate, about 1 to 2 weeks]: K0 item (b), the two consistent-but-Lean-
rejected fixtures, which turn §1.2's named over-acceptance into a red pin. Then (a), which needs
no proof and tests whether IxVM-A's reconstruction matches Lean's order before anyone relies
on it.

## Top risks

1. **Proof surface.** 284 files (249k lines) of IxVM-A's proofs depend on records K3 deletes. The
   retarget, 45k to 95k lines, is the largest single item. It also rests on the untested
   normal-form-table design (K1 risk 1).
2. **Aux-member checks in Aiur.** No Aiur version of Lean's `elim_nested_inductive` exists. Until
   it does, IxVM-A is an unnamed superset of Lean wherever a model exists.
3. **K4 ordering.** Without an early K4 decision, IxVM-A's port is done twice (+10k to +25k).
   Keeping IxVM-A annotated also keeps IxCK's annotated rules alive.

## What I did not read

- The bodies of most of IxVM-A's 810 refinement files. The sizes by role in §3 come from file
  names, headers and pattern counts; the advice-only classification is by name.
- `KernelRoleSpec`, `KernelClaim`, `KernelRoles`, `KernelNatPrim` and the deserialiser source.
- `check_modeled_ctors`, `check_inductive_shape` and `check_positivity` in full.
- Whether every honest mutual or nested block in Mathlib has a model from the producer's
  generator, i.e. whether option (ii) is complete today.
- con-leche `7efab414`'s files beyond their line counts. The model-existence theorem's
  hypotheses were taken from D13.
- IxCK's `Rules.Red` statement for projections, so I have not checked that K2 leaves it unchanged
  (I took D15 and K1 at their word).
- The `--ixvm-a` benchmark numbers, the `.ixe` size of IxCCAiur's closure, and each of the
  `native_decide` hits in IxCCAiur.
- The Rust prover's channel-7 producer and its size.
