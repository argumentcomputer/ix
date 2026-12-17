# D9: where the models of mutual and nested blocks come from

Tree `/home/sam/repos/ix.e2e-soundness` @ `29e4825e0`. Read-only; nothing built, nothing run. Every
cost figure below is an estimate from operation counts in the code, not a measurement; §8 names the
experiments. Abbreviations: KM = `IxVM_A/IxVM_A/Source/KernelModeled.lean`, KC = `…/KernelCheck.lean`,
PV/CV/IW = `IxCCAiur/IxCCAiur/IxVM/{PureVerify,ClaimVerify,IxonWire}.lean`, MOD =
`IxCK/Kernel/Inductives/Modeled.lean`, GEN = `IxCK/Kernel/Frontend/InModel/`.

Scope was re-weighted by the coordinator mid-study: verifier-generated models (B) is kept short; the
main comparison is today's design hardened (A) against an IxVM-A-style family check (A′); the
no-models option (C) is the long-term simplification. Hard constraint: IxVM-C must not get slower.

## 0. Bottom line

- **Item 4: confirmed.** `ixck` and IxCC get models from `InModel.generate`, run inside the function
  the IxCK capstones name (`checkBytes`). Generated models are the reference behaviour; the advice
  channel is the deviation, and IxVM-A shares it.
- **Recommend A′ now, C later, B only if measured.** A′ is not a new design: it is D7's dual reading
  plus D8's S3, with D8's S2 (global disjointness, isolation) replaced by IxVM-A's payload-local rules
  and one family function. It removes rows 26 and 27 and R22 B4 by deleting global advice state
  instead of adding a check.
- **A′ is not free.** The structural checks (positivity, auxiliary set, canonical recursors) are new
  per-block work, estimated at 3 to 15% of the modeled-block step, zero on native blocks. They are the
  price of "never more permissive than Lean" under any option that keeps prover models. Under the
  no-slower rule the owner must either accept that or record the divergence.
- **IxVM-A has the same class of gap, narrower.** It checks positivity and field universes on the
  block's own constructors and checks canonical recursors, but not positivity or universe of the
  flattened auxiliary members. "Port IxVM-A's checks" therefore needs two additions (§4.3).
- **Only C makes modeled blocks faster** (no model records hashed, parsed or type-checked). It needs a
  metatheorem that does not exist; its size is comparable to the native fixpoint development
  (16.4k lines in `IxCK/Kernel/Model/Inductives/Fix*.lean`).

## 1. How `ixck` and IxCC get models (item 4)

- `Ix.Kernel.Admission.checkConstantsWith` (`IxCK/Kernel/Admission.lean:304-311`) is `readStream`
  followed by `Cached.checkDecls`. `readStream` (`:197-207`) calls `Reader.readRecords`, which for an
  inductive block reaches `lowerInductiveDecls`, and that calls `InModel.generate ctx b` when
  `InModel.wants b` (`IxCK/Kernel/Ixon/Reader.lean:1733-1742`). The generated declarations are pushed
  ahead of the block's `indDecl` and checked by the fold like any other declaration.
- `checkBytes` is byte admission followed by that (`Admission.lean:293-297`), and
  `checkBytes_has_model` (`IxCK/Kernel/Admission/Theorems.lean:197`) is stated on it. So a theorem
  already ties `ixck`'s accept to a run that includes the generators. No theorem says the generators
  are correct or complete, and none is needed: a wrong record is rejected by the fold
  (`GEN/../InModel.lean:19-24`).
- The `ixck check` drivers call the same reader (`Ix/KernelCheck/Step.lean:606`). IxCC states its
  accept on `Admission.checkBytes` (`IxCC/IxCC/Exe/Cert/Proof.lean:519`, `IxCC/IxCC/CompileClaim.lean:409`).
- The model-free reading exists as a separate entry: `prepareBare` / `readRecordsBare` /
  `lowerInductiveBare` (`Admission.lean:252-262`, `Reader.lean:1761-1826, 2301`), "so an external check that
  brings its own model advice supplies the model declarations separately". Its only user is IxVM-A's
  statement (`Ix/IxVM_A/Consistency/Statement.lean:335`).
- One thing `ixck` has that a lazy verifier lacks: the recursor family is found by indexing the whole
  input batch (`buildIndex`, `blockShapeOf`, `Reader.lean:1837-1850`; a multi-type block with no
  indexed recursor is declined). An Ixon inductive block does not name its recursor record. This is
  the origin of `recBlock`, and no option removes the need to locate that record.

## 2. The generators (item 1, short)

| | |
|---|---|
| Entry | `generate : Ctx md → BlockRec md → Except String (List (Declaration md))` (`InModel.lean:82-85`) |
| Kind | Pure and total. No `MetaM`, no `partial`, no `unsafe`. Fuel in the syntactic inferer (`Kit.lean:412`). One `while` (`Nested.lean:958`), total in Lean 4.34 through `Loop.forIn_eq_of_monadTail` (`Verify/Frontend/InModelGenNested.lean:44-56`) |
| Size | `Kit` 649, `Mutual` 603, `Nested` 1858, `InModel` 130, and `Frontend/ProjRec.lean` 366: 3.6k lines. Proofs about them (renaming parametricity, scope): 7.0k lines in `Verify/Frontend/InModel*.lean` |
| Not circuit-ready | Five `Std.HashMap` memo walks (`Kit.lean:173, 267, 320, 604`; `Nested.lean:255`). Memo-free twins with equality proofs exist (`Verify/Frontend/InModelMemo.lean`). `String` errors, `mergeSort`, the `while` |
| Inputs | The block **and its recursor family** (`BlockRec.recs`, `Mutual.lean:119-123`): `genMutual` reads recursive fields off the first recursor's minors (`minorIH?`, `:181-200`) and types the recursor models at the claimed recursor types (`:466`); `genNested` reads the auxiliary members off the motives (`Nested.lean:11-13, 832-840`). Plus `Ctx` (`Mutual.lean:127-135`): declared types of earlier constants, definitional heights, earlier inductive blocks (the containers, with their recursors), definition values |
| Deterministic in | Block bytes, recursor family bytes, the block's dependency closure, and **heights**. Heights come from reducibility hints, which IxVM-C reads unauthenticated per leaf (R22 B1), so generated models are a function of the bytes only up to hints |
| Output, mutual | tag enumeration (native inductive), auxiliary indexed family (native inductive), one `_model` definition per type, constructor and recursor, one `iota_j` theorem per rule proved by `Eq.refl`, projection models and their iotas (`Mutual.lean:384-600`) |
| Output, nested | the same, plus `unpack`, and per container group `pack_j`, `unpackPack_j`, `congrPack_j`, `packUnpack`, `_impl.rec`; iota theorems are `Eq.refl` where no field is packed, otherwise one `Eq.rec` per packed field over a generalised copy of the statement, with function extensionality from `Quot` at reflexive fields (`Nested.lean:1019-1858`) |
| Proof terms the kernel checks | every `iota_j`, `unpackPack_j`, `packUnpack`, `proj_i.iota` |
| Size against the block | Each iota statement binds the recursor's whole prefix (`nP + M + n` binders, `n` minors), so the iota theorems alone are `n × |recursor type|`: quadratic in the constructor count. A nested iota with `p` packed fields carries `p` nested copies of its statement. No sizes are recorded in the tree. Measured record counts (I2 §3): 117 advice addresses and 58 slots for five small blocks plus `Lean.Syntax`, about 20 records per block after pruning |

The IxVM producer does not ship the generator's output as is. `Ix/IxVM/Model.lean:730-1090` compacts
it (β, `tag.rec` ι, `Eq.rec` ι at `Eq.refl`, helper inlining; `compactExpr` is `partial`) and prunes
unreachable declarations; `:1462-1527` re-normalises generated recursors for IxVM-A's syntactic
checks. The compaction exists to cut circuit work on the model check. A verifier that generates
would check the uncompacted form or would have to execute the compaction too.

## 3. What IxVM-A does (item 2)

IxVM-A takes the **entire model as advice**, in the same payload IxVM-C reads (KM:30-54; one producer,
`IxVM.Model.attach`, feeds both). It generates nothing. What it computes itself is the *public*
side: the route, the auxiliary member set, positivity and universes of the block's own constructors,
and the canonical recursor family. The header states the consequence: "The advice decides no
reduction: a second payload for the block could only witness another model of the same canonical
family" (KM:1909-1910). It has no environment: every constant is its address, the "rename" is a pair
of address lists local to one call, and nothing is installed.

### 3.1 `check_family`, item by item, against IxVM-C today

| # | IxVM-A check | Where | IxVM-C today |
|---|---|---|---|
| 1 | Route is a function of the block alone: ≥ 2 types, or a syntactic nested occurrence | `block_is_modeled`, KM:92-110 | Three predicates that disagree (D8 §2.8): wire `blockIsModeled` (CV:2959-2975), kernel route by model presence (`FinalCheck.lean:512`), and this one |
| 2 | One payload per family: `check_family(block, rec_block)` asserts the payload names `rec_block`; a recursor is accepted only through the call for its own family record | KM:1117-1127, KM:16-19 | `recBlock` is read once in `loadModelAdviceStore` (PV:861-891) and kept in global `st.modelRecBlocks`; types, constructors and recursors are then built in other functions |
| 3 | Witnessed outside references, four kinds: basis role from a fixed list; member of the block's dependency closure by a path; native recursor of a block in the closure; type or constructor of a block in the closure. No witness is a user axiom | `check_witnesses`, `check_witness`, `basis_role_allowed`, KM:525-624 | Same four kinds (`verifyOneModelWitnessStore`, PV:581-736). Present |
| 4 | Advice records: no duplicate; none is also a witness; each is a safe definition, a theorem, a native inductive block, a recursor of a native block, or a projection of an earlier advice block; each is kernel-checked with user axioms stripped | `check_advice_records`, `check_advice_record`, KM:873-950 | Kind and safety test only inside `closureOk`, which runs only when the assumed set is non-empty (PV:913-926). Advice is checked later as ordinary owned declarations |
| 5 | Every used reference of an advice record is **earlier advice of this payload**, a witness, or a projection of an advice block | `advice_refs_ok`, KM:972-1001 | `checkAdviceRefListStore` (PV:784-803): same shape, but against the *accumulated global* advice set, unordered, and only when the assumed set is non-empty |
| 6 | Each model is an advice definition with the member's level count whose type is the member's type under the rename, structurally; a member's type names no member stored after it | `member_val`, KM:1819-1838 | In the kernel: `checkMemberVal` (MOD:385-404), by lookup at `auxKey name .model` |
| 7 | Block-wide: one level count, one result universe, the elimination offset from that universe; field universes and whnf-based positivity on the block's own constructors | `block_elim`, `peers_agree`, `check_modeled_ctor_guards`, `check_modeled_pos_aug`, KM:1202-1331 | **Absent** (PLAN rows 10, 20; R22 §9 #2) |
| 8 | The family's auxiliary members are exactly the constructors' nested occurrences, as a set | `check_nested_aux`, `nested_walk`, `occ_scan`, KM:1345-1500 | **Absent** in the verifier. The same function exists in the generator (`nestedAuxOk`, `Nested.lean:786-800`) |
| 9 | Recursors: safe, no K, parameter count, complete family (`nmot = n_recs = |flat|`), motive `k` at position `k`, carriers are the block's types, type names no family member, **canonical**: type against the reconstruction, every rule syntactically the reconstruction's | `check_recs`, KM:1912-1975; `check_recursor_canonical_at`, `canonical_rules_at_pos`, KC:2740-2866 | **Absent** (PLAN rows 8, 19; R22 §9 #1). Only the carrier test exists (`allIndOwnedRecsMatchBlock`, CV:3640-3650) |
| 10 | The family record references only what the block's own walk checks | `family_refs_ok`, KM:1620-1635 | Absent as such |
| 11 | No family recursor and no block type is bound to a role | `assert_no_role`, `assert_no_type_role` | Different test: no role key among the model keys (`noRoleBoundInModelKeys`, PV:436) |
| 12 | Each rule against its `iota_j` theorem: head, arity, prefix, major, index tuple, telescopes, right side definitionally the rule applied, both sides typed at the slot | `check_iota_rule`, KM:2101-2198 | In the kernel: `checkIotaThm` / `checkIotaThmN` (MOD:68-321). Present |
| 13 | Projections: eligibility from the block (one constructor, no index, never-zero sort, no syntactic negative occurrence); projection model type and iota statement pinned structurally; **the model's shape is pinned** (the type model unfolds to `aux p (tag_c p)`, the projection computes the field through `aux.rec`) | `modeled_proj_eligible`, KM:3308-3336; `check_projs`, KM:2447-2609; `check_proj_pure`, KM:2611-3210 | Projection functions installed as degenerate recursors justified by `proj_i.iota` (MOD:573-587), only when the artifact is present (MOD:720-724). No shape pin, and none needed: reduction goes through the checked rule |
| 14 | Iota at a modeled recursor compares the constructor's levels and parameters with the recursor's pins | `fire_ok`, `fire_compare`, KM:317-358 | In the kernel (`paramsBlind := false`, MOD:363-364). Present |
| 15 | Eta and unit-like conversion never granted on modeled blocks | KM:21-27 | Same in effect: the payload has no slot for the `eta` / `unitlike` theorems `indBlockCaps` looks for (MOD:727-737), and the generators emit none |

Item 13 is the one place where IxVM-A's approach costs more than IxVM-C's: because IxVM-A reduces
`.proj` natively on the public constructor, it must pin the generator's output shape in 600 lines of
circuit code. IxVM-C should not copy that.

### 3.2 Two leaves, canonical recursors, positivity

- **Two leaves, two payloads.** IxVM-A has nothing to reconcile. A leaf that owns the block validates
  it against whatever payload it is given; a leaf that assumes it reads the block and the recursor
  record from bytes and never reads a payload. Since every public fact (route, rules, pins,
  projection eligibility) is a function of the bytes, two payloads cannot make two leaves disagree
  on anything a later step reads. The models exist only inside the proof: IxVM-A's statement
  concludes a model of `claimedEnv`, the environment with model-family constants filtered out
  (`Ix/IxVM_A/Consistency/Statement.lean:523-535`), and its refinement builds the environment with
  models installed as a proof object.
- **Canonical recursors.** Checked in executed code (item 9). PLAN row 8 and row 19 do not apply to
  IxVM-A.
- **Positivity.** Checked on the block's own constructors after whnf (item 7). The row-20 input
  (`A : Prop | mk : ((A → False) → False) → A` with `B`) is rejected at KM:1227-1228.
- **Is IxVM-A as permissive as Lean or more?** More, in two places, both by reading and neither
  confirmed by a run:
  1. *Auxiliary constructors are not positivity-checked.* `peers_agree` ranges over the block's own
     types only (KM:1314-1331), and a field `I As` whose head is an outside inductive passes
     `check_modeled_pos_aug` whatever `I`'s constructors do with the parameter (KM:1243-1249).
     `nested_walk` scans the instantiated container constructors for further occurrences but asserts
     nothing about them. Input: `inductive Bad (α : Prop) : Prop | mk : ((α → False) → False) → Bad α`,
     `inductive T : Prop | mk : Bad T → T`. Lean rejects (the auxiliary `Bad T` constructor is
     non-positive). A model exists (`T_m := True`, recursors by proof irrelevance), so IxVM-A should
     accept.
  2. *Universe of the flattened family* (R22 M5): `block_elim` reads the block's types only
     (KM:1202-1212). Input: `inductive T : Type | mk : Nonempty T → T`.
  Both need a fixture on IxVM-A before anything is concluded.

## 4. The options

- **A.** Today's design hardened per D8 with R22's fixes: global `adviceSet` / `modelKeys`, dual
  reading, S2 replaced by the slot-reachability walk (I2 V2), S3 admissibility, unique-in-leaf.
- **A′.** IxVM-A-style family check behind a thin adapter (§4.1).
- **B.** The verifier runs `InModel.generate`; channel 7 deleted; models still kernel-checked.
- **C.** No models in the verifier: the structural check of §3.1 items 7 to 9 (with the two
  additions) and a once-proved metatheorem.

### 4.1 A′ precisely

One function per family, `checkFamily(block, recBlock, payload)`, run at the block's step, doing in
order:

1. The witness and advice rules of §3.1 items 3 to 5, unconditionally, with "advice" meaning this
   payload's list. No `st.adviceSet`.
2. The structural checks of items 7 to 9 on the public block and family (D8's `modeledAdmissibleFO`),
   plus auxiliary-constructor positivity and flat-family universe.
3. The model reading: each slot of this payload is read at its auxiliary key with a rename map that is
   local to the call (slot address to auxiliary key; every other reference plain). This is D7 §1(b).
   No `st.modelKeys`, no `keyOfAddrWith` in any public converter.
4. IxCK's `checkModeled`, unmodified.

The public reading of every record, slot or not, is plain and never consults a payload. Assumed
modeled blocks are installed from bytes with no payload and no promotion.

Why the adapter and not "compare, never install": IxCK's modeled route looks models up by name, and
its semantics reads them by name (`cvalModeled`, `IxCK/Kernel/Semantics/Decl.lean:73`). Counted at
this commit: `auxKey` occurs 541 times in 98 files of IxCK (the earlier 538 in 97 is right to within
edits). On the executed checking path: MOD 23, `DeclCheck.lean` 18, `Checker/NativeFast.lean` 6, one
each in `TrieCheck`, `Indexed`, `FinalCheck`, `Cached/CheckerC`, `CoreDefs`, two in `Env.lean`, three
in `TwinInstall.lean`: about 57 in 10 files. In proofs: `Verify/` 211 in 36 files, `Model/` 133 in
27, `Semantics/` 48 in 13: 392 in 76 files. The rest is `Key.lean` (48, the definition and its
lemmas) and the generators (33 in 4). Passing models by content would restate those 392 uses and
changes the kernel that `ixck` and IxCC share, for no gain: an auxiliary key cannot be named by a
public reading (`keyOfAddr` yields only `.id` and role keys, IW:4430-4434).

What A′ changes against D8 as written:

| D8 | A′ |
|---|---|
| S2: disjointness against "every loaded non-advice record", plus per-block isolation | Deleted. With a call-local slot map and plain public readings there is no global set to be disjoint from. The only advice rule is IxVM-A's item 5, which the shared producer already satisfies on IxVM-A |
| I2 V2: slot-reachability walk over all loaded records | Not needed |
| `adviceSet`, `modelKeys`, `modelRecBlocks`, `modelSlotsValid`, `noRoleBoundInModelKeys`, promotion loop (PV:1553-1730) | Deleted |
| S3 in IxCK, called from `checkModeledFO` | Same checks. Where they live is an owner decision (§9) |
| Capstone over the whole environment with model keys exempted | Conclude over public keys, as IxVM-A's `claimedEnv` does |

### 4.2 Comparison

Line counts are estimates from the functions read. "Modeled step" is the per-block work on a modeled
block today: hashing and parsing about 20 advice records, the witness walks, kernel-checking the
advice declarations, and `checkModeled`.

| | A | A′ | B | C |
|---|---|---|---|---|
| Executed lines added | S3 1.2 to 2k; V2 walk 60 to 100; unique-in-leaf 30 | S3 1.2 to 2k plus 150 to 300 for the two additions; adapter 150 to 250 | Generators made circuit-ready 3 to 5k (R22's figure; memo-free twins exist); `Ctx` from the running environment 200 to 400. No S3 | S3 plus the two additions, 1.4 to 2.3k |
| Executed lines deleted | about 300 (conditionals, fall-backs, `synthRec`) | about 700 to 900: global advice state, slot validity, promotion loop, `synthRec`, `keyOfAddrWith` in public converters | about 1.6k: all of channel 7 (PV:506-968 and 1507-1730, CV:2913-2980, 3101-3620, IW:576-680, 4441-4497) | about 1.6k, plus the modeled arm of the kernel on IxVM-C's path (`checkModeledFO` and its callees, about 1k in `NativeFast.lean`) |
| Per modeled block, against today | + S3 (3 to 15%) + duplicate reading of slots that helpers reference (small) | same as A | − hashing, parsing, witness walks; + generation; + checking uncompacted models. 0.8× to 2×, low confidence | − everything but S3: roughly 7× to 30× cheaper |
| Per run, against today | + V2 walk over every loaded record's references | none. Faster in sharded leaves: no promotion re-collection, no model for an assumed block | none | none |
| Native blocks | unchanged | unchanged | unchanged | unchanged |
| Proof work reused | IxCK modeled-route soundness as is; `VerifySemantics` advice lemmas repaired | same, with `ModelKeysOnlyAux`, `ModelAdviceRemapsAddr`, the `mk` carve-outs deleted | same kernel proofs; advice lemmas deleted | native-route soundness only |
| New proofs | disjointness and isolation lemmas; cross-leaf redundancy (R22 B2) | "public installs of a modeled block are a function of block and family bytes" and "no step outside the block's own reads a model key" | determinism of generation up to hints | the metatheorem (§6) |
| Hardest lemma | the V2 walk implies every reachable record converts plainly | cross-leaf: two owners' public installs coincide, so the second is idempotent | none hard | nested: the container at the fixpoint is the auxiliary member |
| Prover freedom left | which records are models, `recBlock` (confined by canonicity and uniqueness), witnesses, hints, omission of assumed records | the same list, but none of it reaches a public key or outlives the call | `recBlock`, hints, omission | hints, omission; `recBlock` becomes "which record is being checked" |
| Completeness risk | S3 on honest recursors (E4); V2 on honest stores | S3 (E4); the ordered-advice rule, already exercised by IxVM-A | every block the generators decline is rejected, as on `ixck`; no change from today since the producer is the same generator | S3 only; widens coverage to blocks the generators decline (for example `Lean.Elab.InfoTree`) |
| Sharding: does an assuming leaf need the model | no after D8; today yes when a projection targets the block | no | no | no |
| `ixck`, IxCC | unchanged unless S3 is put in IxCK | same | IxVM-C becomes what they already are | they keep generating until they adopt the metatheorem too |

### 4.3 Findings

"gone" means no check and no lemma is needed; "check" means an executed check closes it; "proof"
means a lemma remains; "same" means the option does not bear on it.

| Finding | A | A′ | B | C |
|---|---|---|---|---|
| Row 8: `recBlock` selects public recursors | check (canonical, complete, unique) | check, as IxVM-A items 2 and 9 | check still needed for uniqueness; the generated model forces the family to be canonical up to definitional equality | check; the family is validated when its own record is loaded, no advice names it |
| Row 10: route is not Lean's nested rule, no positivity | check (S3) | check (S3 plus the two additions) | gone: the auxiliary family is a native inductive, positivity-checked; `nestedAuxOk` runs in the generator | check, this is all C is |
| Row 16: three classifiers | one predicate (D8 §2.8) | same | same | same; the kernel route is shape only |
| Row 19: recursors not canonical | check | check | mostly gone: rules must be definitionally the model's, which is not more permissive than Lean; syntactic canonicity would still need the check | check |
| Row 20: non-positive mutual `Prop` pair | check | check | gone (`classifyCtor` declines, `Mutual.lean:245-249`) | check |
| Row 23 / R22 B1: exact equality fails on theorem bodies and hints | same | same | same | same |
| Row 24 / R22 B2: two owners, two models | proof | proof, simpler: conclusion over public keys | gone up to hints | gone |
| Row 25 / R22 B3: recursor record not in `st.order` | same | same | same | same |
| Row 26 / R22 B4: S2 cannot be implemented | replaced by V2 | gone | gone | gone |
| Row 27: isolation rejects honest payloads | reworded | gone (IxVM-A's rule) | gone | gone |
| I2: advice records equal to `Bool`, `Ordering` | V2 must tolerate | gone: advice status is local to a call | gone | gone |
| R22 M5: universe over the flat family | add to S3 | add to S3 | the generated `pack` cannot be typed, so rejected | add |
| R22 M6: `isModelAux` on keys | define | define | define | not needed |
| R22 M1, M2, M3, M4, M7, M8 | same | same | same | same |

## 5. Option B, short

- **Cost estimate.** Generation builds the model terms with a few passes each; kernel-checking the
  same terms costs an order of magnitude more per node. So generation should be 10 to 20% of the
  model check. B also saves hashing and parsing the advice records and the witness walks. It loses
  the producer's compaction (§2), whose effect is unknown: that is the one term that could make B
  "very slow". Estimate: 0.8× to 2× today's modeled-block cost, low confidence. Above 3× is unlikely
  but not excluded.
- **The experiment.** `ixck` already runs exactly what B would run. On the closure of `Lean.Syntax`
  and on the block with the most constructors that `IxVM.Model.generateReport` reports for Init, Std
  and Lean, time three things natively in one binary: (i) `InModel.generate` on the block; (ii) the
  fold (`Cached.checkDecls`) over the raw generated declarations and the block; (iii) the fold over
  the same declarations after `compactAndPruneGen` (`Ix/IxVM/Model.lean:1075`). B is refuted as
  "very slow" if (i) is small against (ii) and (ii) is within about 1.3× of (iii). If (ii) is
  several times (iii), B is as slow as the owner expects.
- **Not recommended now**: it adds 3 to 5k executed lines to the circuit and its cost is unmeasured.
  Its attraction is real (it removes rows 10, 20, 24, 26, 27 without S3) and it is the reference
  behaviour, so the experiment is worth its hour.

## 6. Option C: the metatheorem

Statement needed, in the form the fold's soundness uses:

> For every environment `env` with the fold's invariant (`EnvWF env` and, for every set theory `V`,
> `EnvModelT V env`), every block `b` of types and constructors, and its recursor family `rs`: if
> `modeledAdmissible env b rs = true` (auxiliary members are the constructors' nested occurrences;
> every constructor of the flattened family is strictly positive after whnf and a valid application;
> one universe across the flattened family; field universes bounded; `rs` is syntactically the
> canonical family) then `EnvModelT V (env ++ b ++ rs)`, with every recursor rule interpreted as
> stated.

Today the corresponding step lemma takes the installed models as its premise: the block's types are
interpreted as their models' interpretations, and the iota theorems supply the rule equations. C
must construct that interpretation. Three routes:

1. **Generator correctness**: admissible implies `generate` succeeds and the fold accepts its output.
   Then the existing soundness applies to a proof-only environment. This is a completeness property
   of the executed type checker on a family of terms, under fuel. Not realistic.
2. **Declarative typing of the generated terms**: show that the generator's output is well-typed in
   the declarative judgement the checker is sound for, in a proof-only extension. The generator
   becomes a proof object, never executed. Hardest part: the nested iota theorems (transport along
   `unpackPack`, function extensionality at reflexive fields, container groups) for all inputs.
3. **Direct set-theoretic construction**: extend the native fixpoint construction to a mutual family
   (an index by tag, routine) and to nesting. Hardest lemma: for a container `I` already
   interpreted, `⟦I⟧` at the fixpoint equals the auxiliary member, uniformly in `I`, including
   indexed and reflexive containers.

What exists: the native route has the general theorem for one indexed recursive family
(`IxCK/Kernel/Model/Inductives/Fix*.lean`, 30 files, 16.4k lines; the directory is 31.3k). The
modeled route's soundness (`IxCK/Kernel/Model/Ind*.lean`, `Iota*.lean`, 21.6k lines) is stated over
installed models and is not a step towards the metatheorem. `IxVM_A_Refinement/` contains nothing
close to it: its family modules (`Assembly/FamilyArm.lean`, `Binding/Family*.lean`,
`Decl/ModeledRules.lean`, `FamilyAlias/*`) relate the circuit's `check_family` calls to IxCK's
per-block checks on the advice; the model still comes from the checked advice. I did not read every
file there; a search for a model-existence statement independent of advice found none.

Size: comparable to or larger than the native fixpoint development, so tens of thousands of proof
lines. C's executed side is exactly A′ step 2, so A′ is the first half of C: once the metatheorem
lands, steps 1, 3 and 4 of `checkFamily` and the channel are deleted and nothing else moves.

## 7. Performance (items 5 and the hard constraint)

No timing or row data for modeled blocks is recorded in `docs/benchmarking.md`, `Benchmarks/` or the
tests. Everything here is from operation counts.

- **Where the modeled step's cost is today.** For a block with `M` motives and `n` constructors:
  each of the `n` iota rules runs about six telescope walks of length `nP + M + n + nF` with
  definitional comparisons, two or three inferences and one comparison of the right sides
  (MOD:68-152); each iota theorem and each recursor model is also type-checked as a declaration, with
  real reduction in the nested case. That is about `15 × n × |recursor type|` kernel operations,
  plus hashing and parsing the records. `Lean.Syntax` flattens to `M = 3`, `n = 7`. A mutual block
  with 100 constructors pays for 100 statements each carrying 100 minors.
- **What S3 adds (A, A′, C).** One reconstruction of each recursor type and a comparison
  (`M × |recursor type|` node constructions, no reduction if the comparison is syntactic), `n` rule
  right sides, one whnf per field that mentions the block, one sort inference per field, and the
  occurrence scan. Against the figure above this is `M / (15 n)` plus small terms: about 3% for
  `Lean.Syntax`, and I put the range at 3 to 15% of the modeled step because the constants are
  guesses. Confidence: medium on the direction (small against the model check), low on the number.
  Choosing syntactic comparison of recursor types (D8's O2 alternative, which R22 prefers) keeps it
  at the low end.
- **What A′ saves.** Nothing per owned block. Per run: the promotion loop restarts the whole
  collection walk once per round (PV:1684-1730) and makes an assuming leaf check a model; both go.
  The conditional closure check becomes unconditional, which is one pass over references of records
  that are loaded anyway.
- **What dual reading costs (A, A′).** Slots that helpers reference (the type models; I2 counted 30
  of 142 helpers referencing a slot) are installed twice, and a comparison between the plain copy
  and the auxiliary-key copy costs one unfolding on each side. The expensive slots, the iota
  theorems, are referenced by nothing and must not get a plain reading. D7's Q-S4 experiment
  measures this.
- **Net.** A and A′ are slower than today on modeled blocks by S3 plus the duplicate readings, and
  nowhere else. Only recording the divergence (owner decision 9) avoids S3. C is the only option
  that is faster.
- **Experiment for S3's cost, no new code**: IxVM-A already executes both halves. Run IxVM-A's
  executor (no proving) on the modeled fixtures and on `Lean.Syntax`, and compare per-function row
  counts of the structural half (`check_recursor_canonical_at` and callees, `peers_agree`,
  `check_nested_aux`) with the model half (`run_check` on advice records, `check_iota_rule`,
  `members_val`). That ratio is S3's relative cost.

## 8. What I could not settle by reading

| Question | Experiment |
|---|---|
| Does IxVM-A accept the `Bad` / `T` and `Nonempty T` inputs of §3.2 | Two must-reject fixtures on IxVM-A with a hand-built payload |
| S3's cost | The IxVM-A row-count ratio of §7 |
| B's cost | The three timings of §5 |
| Do honest runs still check under dual reading, and at what cost | D7 Q-S4: the positive modeled fixture natively before and after |
| Do honest environments carry two recursor records for one block ("twins", `Reader.lean:1882-1905`) | Host scan; decides whether unique-in-leaf rejects honest input |
| Is the ordered-advice rule satisfied by every payload the producer emits | Run IxVM-A's `check_advice_records` order test over the producer's output for Init and Std |
| How much of a real claim is modeled blocks | Count `InModel.wants` over the closure of typical subjects |

## 9. Recommendation

**A′ now; C as the proof-side goal; B only if its experiment shows no cost.** Reasons, in order:

1. *It removes freedom in code rather than confining it.* Global advice and slot state is what C1,
   I2, R22 B4 and rows 26 and 27 are about. A′ deletes that state; A keeps it and adds a
   reachability walk to make it harmless.
2. *It invents nothing.* Every rule is IxVM-A's, already executed in a circuit and already satisfied
   by the shared producer, or is D7's dual reading. The two additions are Lean's own rules.
3. *It costs no more than A* and is cheaper per run. Its only added circuit work is S3, which A has
   too.
4. *It is the first half of C.* The structural check is written once and stays.
5. *It leaves IxCK's kernel and its 392 proof uses of `auxKey` alone.*

First three steps:

1. Experiments, no circuit change: the two IxVM-A fixtures of §3.2, the row-count ratio of §7, and
   D7's Q-S4. Add B's three timings; they are cheap.
2. Write `checkFamily` steps 1 and 3 (local advice rule, local slot map, plain public readings) and
   delete `adviceSet`, `modelKeys`, `modelRecBlocks`, `modelSlotsValid` and the promotion loop.
   Fixtures: the C1 replay, a payload whose advice references another payload's slot, the I2 store
   (a block whose tag equals `Bool`, loaded with a user of `Bool`) as the honest positive.
3. Step 2 of `checkFamily`: port items 7 to 9 with the two additions, behind the corpus run D8 calls
   E4.

For the owner:

1. **S3's cost against the no-slower rule.** Accept an estimated 3 to 15% on modeled blocks only, to
   be measured in step 1, or record "accepts some blocks Lean rejects, each justified by a checked
   model" as a divergence (PLAN decision 9). There is no third way while models are prover-supplied.
2. **Where S3 lives.** In IxCK, so that `ixck` and IxCC get it too and there is one copy (D8), at the
   cost of slowing them and repairing `Verify/FinalCheck.lean`; or in IxVM-C's adapter only, leaving
   the shared kernel untouched and IxVM-C stricter than `ixck`.
3. **Recursor type comparison**: syntactic (cheaper, stricter, E4 decides whether honest) or
   definitional.
4. **Whether C is funded.** It is the only route to a faster modeled step and to deleting channel 7
   for good, and it is a large proof.
5. **Whether IxVM-A gets the two additions** or the gap is recorded there.
