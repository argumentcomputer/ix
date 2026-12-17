# E2. Inductive-block census of InitStd and Mathlib `.ixe`

Counts of real inductive blocks by class and by kernel route, for the 0.5 plan (PLAN.md experiment 4,
"host scans"; D12 §6 staging; E1 Item 7; R14/D8 §2.8 "three is-modeled predicates"). Taken 2026-12-17
on the `.ixe` files compiled by ix `ed26ff03`.

## Method

No `ix` subcommand reports per-declaration kinds or routes: `ix dev decompile` prints only counts,
`--per-const` writes timing columns, and the `out/*/logs` files carry no route information. No Lean or Rust
build of `ed26ff03` exists (`truthlib-build/ix` has no `.lake`; the `.lake/kernel` under `forks/ix` is a
different, unversioned tree that was being rebuilt at the time). So the census is a standalone Python reader of the
`.ixe` wire format, written from `crates/ixon/src/{tag,serialize,univ,constant,expr,metadata}.rs`, plus a
reimplementation of the route predicates from the Lean/Aiur sources. No build was run.

Scripts (scratch, regenerable):

- `/tmp/claude-30033/s/547012732037/scratchpad/e2/ixe.py`: reader for TagN, §1-§5 (blobs, constants, hints,
  names, named), expressions, universes and the leading fields of each name's `ConstantMeta`
  (`name`, `ctors`/`rules`, `all`).
- `/tmp/claude-30033/s/547012732037/scratchpad/e2/census.py`: classification, routes, references and `.proj`.
- `/tmp/claude-30033/s/547012732037/scratchpad/e2/report.py` and `extra.py`: the tables below.

Commands (InitStd 17 s, Mathlib 155 s, one core each):

```
cd /tmp/claude-30033/s/547012732037/scratchpad/e2
python3 -I census.py /home/sam/repos/truthlib-build/out/InitStd/InitStd.ixe initstd.json
python3 -I census.py /home/sam/repos/truthlib-build/out/Mathlib/Mathlib.ixe mathlib.json
python3 -I report.py initstd.json;  python3 -I extra.py initstd.json
python3 -I report.py mathlib.json initstd.json;  python3 -I extra.py mathlib.json
```

The reader agrees with the checker logs: InitStd has 100,399 records (ixck: "100399 checked/read
records"), 118,761 named entries, 1,060 inductive names and 1,064 recursor names. Every recursor name was
matched to its block, and every record of both files parsed without error.

### Units

- **Ixon block**: one inductive `muts` record. Inductive blocks hold only `indc` members. Recursors are
  separate `recr` records, or a recursor `muts` for a block with more than one recursor. Alpha-equivalent
  Lean blocks share one record: in InitStd, `Bool` is shared by 15 Lean enumerations and `Add` by 17
  classes. The reader lowers one `indDecl` per record, so the route is decided per record.
- **Lean block**: one distinct `all` list in the inductive names' metadata. Lean `all` sizes always equal the
  Ixon member counts (no SCC splits or merges inside a block were seen).
- Mathlib.ixe is the whole `import Mathlib` closure (Init, Std, Lean, Batteries, Aesop, ProofWidgets,
  Mathlib, ...). The "not in base" column counts Mathlib blocks whose address does not occur in InitStd.ixe.

### Classes

- **nested**: `numNested = motives(first recursor) - types > 0`, as the reader computes it
  (`lowerInductiveDecls`, `Reader.lean:1667`). A syntactic scan of the constructor types (an application
  `I a⃗` of an inductive outside the block, with an argument mentioning a member) agrees with it on every block.
- **nested in nested**: a nested block with either (a) a *deep* occurrence, where the mentioning argument
  is itself a container application (`Array (Prod _ T)`, `Array (ListItem Block)`), or (b) a
  container that takes the modeled route itself. Only `Lean.Widget.MsgEmbed` has (b), through
  `Lean.Widget.TaggedText`. All the others have (a) only.
- **containers** are the heads of the direct syntactic occurrences. They do not include the
  auxiliaries Lean adds transitively (for example `List` under `Array.mk`), which `numNested` does count.
- **structure-like**: one type, one constructor, no indices. **recursive**: a constructor field domain
  mentions a member. **reflexive**: a field domain is a Π whose body is headed by a member (the reader's
  rule). **Prop**: the sort after `nP + nIdx` binders is `Sort 0`. When the type is not a syntactic
  telescope ending in a sort, the result is "unknown" (31 Mathlib blocks). **unsafe**: an `indc` unsafe bit.
  Inductives carry no `partial` bit. Definition safety is reported under references.

### Routes

- **Kernel** (`FinalCheck.lean:500-516`): a basis pin (`Eq`, `Nat`, `PUnit`, `Empty`, `False`, matched by name)
  goes to the basis route. Otherwise `nativeParts?FO` is evaluated: exactly one type, then constructors, then exactly
  one recursor, ctor `nP` equal to the block's, no reserved basis name, and `nativeCounts?FO`. If it gives `some` and no model
  is stored, the block is native. Otherwise it is modeled. "A model is stored" is emulated by the reader's
  `InModel.wants` (`types > 1 || numNested > 0`, `Frontend/InModel.lean:36`). That is when the in-process
  modeller emits the `.model` records.
- **Wire** `blockIsModeled` (`IxCCAiur/.../ClaimVerify.lean:3623`) and **IxVM-A** `block_is_modeled`
  (`IxVM_A/Source/KernelModeled.lean:92`) both say: two or more `indc` members, or one member whose constructors
  (after `nP` Π binders) contain a syntactic nested occurrence. In a whole environment they compute the
  same function (the wire's `none` arises only from refs missing from a shard), so one evaluation serves for both.
- **Lean's parameter-only rule**: also checked on each occurrence, by whether the mentioning arguments are
  among the container's first `nparams`.

## Headline

| | InitStd Ixon | InitStd Lean | Mathlib Ixon | Mathlib Lean | Mathlib Ixon not in InitStd |
|---|---|---|---|---|---|
| inductive blocks | 871 | 1,060 | 6,133 | 6,840 | 5,262 |
| single non-nested | 868 | 1,057 | 6,082 | 6,789 | 5,214 |
| mutual non-nested | 0 | 0 | 11 | 11 | 11 |
| nested, single type | 3 | 3 | 25 | 25 | 22 |
| nested, mutual | 0 | 0 | 3 | 3 | 3 |
| nested in nested | 0 | 0 | 12 | 12 | 12 |
| kernel route basis | 5 | 5 | 5 | 5 | 0 |
| kernel route native | 863 | 1,052 | 6,077 | 6,784 | 5,214 |
| kernel route modeled | 3 | 3 | 51 | 51 | 48 |

The 1,057 InitStd Lean blocks share 868 records. Lean counts 6 "basis" blocks, but
`String.Slice.SplitIterator.PlausibleStep` shares `Empty`'s record and is not name-pinned, so it goes native.

- **Mutual blocks by size (Mathlib, non-nested)**: 2 types: 8, 3 types: 2, 7 types: 1. Among all blocks,
  member counts are 2: 9, 3: 3, 4: 1, 7: 1, 12: 1. The blocks with more than 3 members are
  `Lean.Compiler.LCNF.{Alt,FunDecl,Cases,Code}` (4, nested via `Array`),
  `Lean.Meta.Grind.Arith.Linear.{EqCnstr,…,UnsatProof}` (7, non-nested) and
  `Lean.Meta.Grind.Arith.Cutsat.{EqCnstr,…,UnsatProof}` (12, nested via `Array`/`Option`/`Prod`, deep `Prod`).
- **Who owns the modeled blocks in Mathlib.ixe**: 39 are `Lean.*`, 4 `Aesop.*`, 1 `ProofWidgets.Html`, 1 Batteries
  (`MLListImpl`, unsafe), and 5 Mathlib: `Lists.Equiv`/`Lists'.Subset` and its `.below` (mutual, Prop, indexed),
  `Mathlib.Tactic.Ring.Common.Ex{Base,Prod,Sum}` and its `Nat` twin (mutual, indexed), and
  `Mathlib.Tactic.Translate.ArgReorder` (nested). Mathlib's mathematics has no mutual or nested inductive.
- **Containers**: all direct containers take the native route except `Lean.Widget.TaggedText`. That one is nested
  (`Array`) and is used by `Lean.Widget.MsgEmbed`. Containers outside Init/Std are: `Lean.Language.SnapshotTask` (3 blocks),
  `Lean.Server.ServerTask`, `Lean.Lsp.DocumentSymbolAux`, `Lean.PersistentArray`, `Lean.Widget.TaggedText`,
  `Lean.Widget.StrictOrLazy`, `Lean.Doc.ListItem`, `Lean.Doc.DescItem`, `Lean.Language.TransformedSnap`,
  `Lean.Elab.Tactic.TacticParsedSnapshotInner`, `Aesop.{GoalData,MVarClusterData,RappData}`,
  `Lean.Elab.Term.Do.{Alt,AltExpr}` and `Lean.PersistentHashMap.Entry` (1 block each). The Init/Std containers are
  `Array` 27, `List` 6, `Prod` 4, `Option` 2, `Std.TreeMap.Raw` 2, `Except` 1 and `Thunk` 1. These count each
  block once per container. `numNested` ranges from 1 to 10.
- **Predicates (PLAN.md row 16)**: kernel-modeled, wire-modeled and IxVM-A-modeled agree on every block
  of both files (0 disagreements). `nativeParts?FO = none` holds for 56 Mathlib blocks: the 51 modeled ones
  and the 5 basis blocks (reserved names). The model-presence disjunct (`some p` with a model) never fires,
  because no honest block has one type, one recursor and `numNested > 0`. The I4 shape (one non-nested type
  with two recursors) does not occur: every non-nested block has exactly as many recursors as types, and every
  nested block has `types + numNested`. No occurrence lies outside a container's parameter arguments, so
  Lean's rule and the any-argument scan also agree.
- **Shape flags, Mathlib**: indexed 340 (4 kernel-modeled), Prop 2,187 (2 modeled), structure-like 5,362
  (12 modeled, all nested), recursive structure-like 14 (12 modeled, plus native `PSet` and `WType`,
  which are reflexive), recursive 347 (51 modeled), reflexive 49 (0 modeled), unsafe 5 (2 modeled:
  `Aesop.{GoalUnsafe,MVarClusterUnsafe,RappUnsafe}`, `MLListImpl`). No modeled block is reflexive. InitStd:
  indexed 75, Prop 267, structure-like 692, recursive 82, reflexive 4 (`Acc`, `Acc.below`,
  `Lean.Order.iterates`, `.below`), unsafe 0.

### References to modeled blocks

"Modeled addresses" are the block records, their `iPrj`/`cPrj` records, and the records of their recursors
(`recr`, recursor `muts`, `rPrj`). A definition record references them *directly* when its `refs` table
holds one of them. It references them *transitively* when it reaches a modeled block through `refs`
edges, where each projection record has an edge to its block.

| | InitStd | Mathlib |
|---|---|---|
| definition records (def / thm / opaque) | 96,259 (27,625 / 68,351 / 283) | 661,304 (182,431 / 476,751 / 2,122) |
| ... direct | 1,159 (1,073 / 64 / 22) | 19,715 (17,022 / 2,278 / 415) |
| ... transitive | 51,513 (10,037 / 41,413 / 63) | 552,670 (136,040 / 414,885 / 1,745) |
| named definitions | 113,818 | 759,558 |
| ... direct | 1,470 (259 in a modeled type's namespace) | 25,548 (4,170 in a modeled type's namespace) |
| ... transitive | 54,792 | 598,503 |
| mutual-definition `muts` records: direct / transitive / all | 3 / 9 / 9 | 96 / 166 / 169 |
| definition safety (records): safe / partial / unsafe | 95,372 / 804 / 83 | 657,527 / 3,149 / 628 |

The transitive count is large because `Lean.Syntax` is modeled (nested through `Array`) and almost every
macro, tactic and `Lean.*` API reaches it. In InitStd that is 53% of definition records. The 3 InitStd modeled
blocks are `Lean.Syntax`, `Lean.Parser.Tactic.MCasesPat` and `Lean.Parser.Tactic.MRefinePat`.

### `.proj` into a modeled structure (host scan (a))

Scan (a) counts `.prj` nodes whose type reference is the `iPrj` of a modeled-block member. Each sharing
entry is counted once per record.

- InitStd: 0 of 18,525 `.prj` nodes. No modeled block has a single constructor.
- Mathlib: 67 of 56,843 `.prj` nodes, in 67 records. All 67 are the projection functions of 23 modeled
  structures: the 12 nested structure-like blocks and 11 structure members of the Grind mutual blocks. No
  other definition contains a `.proj` into a modeled structure. The full list is below (`prj_targets`,
  `named_defs_with_modeled_prj_list` in `mathlib.json`).

## What the method cannot see, and what was not done

- **Routes are reimplemented, not executed.** No `ix` output reports the route. The kernel predicate is
  emulated from `FinalCheck.lean` and `NativeFast.lean`, and the model-presence test from `InModel.wants`. Not
  emulated: `indShapeOkIdx`/`indParamsOkFO` (rejections, not routes), the canonical-equality half of the basis
  pin (name-only match used), the `allShapeCtorsOk` level-parameter equality (always true in Ixon, where
  levels are positional), and whether the in-process modeller succeeds. A failing generator rejects; it does
  not re-route.
- **Meta mode with shared records.** Where several Lean blocks share one record, the census assumes the
  reader routes each Lean name like its record, except for the name-based basis pin. If meta mode installs
  only one representative per record, the Lean-level counts overstate the installed blocks. The Ixon-level
  counts are exact either way.
- **Syntactic scans only**: occurrences are taken from the Ixon constructor types with sharing resolved and
  no `whnf`. That matches Lean's nested detection and both circuits. `numNested`, from the recursor, is the
  authoritative count, and the two agree.
- **Pre-annotation**: scan (a) counts `.prj` nodes, but it cannot tell whether those roots arrive
  pre-annotated (`.okPre`). That state is set by the wire converter, not stored in `.ixe`.
- **"Transitive"** follows every `refs` edge (types and values), including through recursors and
  auxiliaries. It is an upper bound on what a uniform route would change.
- **Not done**: the other `out/*` environments (AlpogeAnonAbc, AnthropicFLT, ...; 2.4-4 GB each, about 3 min each
  with this script) were not scanned, because the brief named InitStd and Mathlib. Also not done: the other PLAN.md
  experiment-4 items (blocks split across shards, closure of honest `CheckEnv` roots, whether the producer
  ships recursor records). The recursor-twin count (D9 row: two recursor records for one block) is not
  measured as such. The census only shows that no block has more recursor *names* than `types + numNested`.

## Appendix A. InitStd full report (generated)

records 100399, named 118761, Ixon inductive blocks 871, Lean inductive blocks (distinct `all`) 1060, Lean inductive type names 1060
recursor names not matched to a block: 0

**Classes**

| class | Ixon blocks | Lean blocks | Ixon blocks not in the base env |
|---|---|---|---|
| single non-nested | 868 | 1057 | - |
| mutual non-nested | 0 | 0 | - |
| nested (single) | 3 | 3 | - |
| nested (mutual) | 0 | 0 | - |
| nested in nested | 0 | 0 | - |
| total | 871 | 1060 | - |

**Mutual non-nested by member count (Ixon types / Lean `all` size)**

| (Ixon, Lean) members | Ixon blocks |
|---|---|

**All blocks by Ixon member count**

| members | blocks |
|---|---|
| 1 | 871 |

Blocks whose Ixon member count differs from the Lean `all` size: 0

**Nested blocks by container (direct syntactic occurrences; a block counts once per container)**

| container | nested blocks | container route | container mutual | container nested | origin |
|---|---|---|---|---|---|
| List | 2 | native | no | no | Init/Std |
| Array | 1 | native | no | no | Init/Std |

**Nested blocks by number of auxiliary types (`numNested` = motives - types)**

| numNested | blocks |
|---|---|
| 1 | 2 |
| 2 | 1 |

**Nested blocks by container set**

| containers | blocks |
|---|---|
| ('List',) | 2 |
| ('Array',) | 1 |

**Shape flags (Ixon blocks)**

| flag | all | single | mutual | nested single | nested mutual | nested in nested | kernel-modeled |
|---|---|---|---|---|---|---|---|
| indexed | 75 | 75 | 0 | 0 | 0 | 0 | 0 |
| prop | 267 | 267 | 0 | 0 | 0 | 0 | 0 |
| prop_unknown | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| structlike | 692 | 692 | 0 | 0 | 0 | 0 | 0 |
| rec_structlike | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| recursive | 82 | 79 | 0 | 3 | 0 | 0 | 3 |
| reflexive | 4 | 4 | 0 | 0 | 0 | 0 | 0 |
| unsafe | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

**Kernel route (FinalCheck: basis pin, else nativeParts?FO and no model, else modeled)**

| route | Ixon blocks |
|---|---|
| basis | 5 |
| modeled | 3 |
| native | 863 |

Ixon blocks whose Lean blocks take different routes (name-based basis pin): 1
- Empty: basis; String.Slice.SplitIterator.PlausibleStep: native

**Kernel route, Lean blocks**

| route | Lean blocks |
|---|---|
| basis | 5 |
| modeled | 3 |
| native | 1052 |

**Predicates: nativeParts?FO = none / reader wants a model / wire+IxVM-A modeled -> blocks**

| (nativeParts none, model, wire modeled) | Ixon blocks |
|---|---|
| (False, False, False) | 863 |
| (True, False, False) | 5 |
| (True, True, True) | 3 |

Disagreements kernel-modeled vs wire/IxVM-A-modeled: 0

Syntactic nested scan disagrees with numNested: 0

Blocks with an occurrence outside the container's parameter arguments (Lean would not nest there): 0

**(types, recursors, nested)**

| shape | blocks |
|---|---|
| (1, 1, False) | 868 |
| (1, 2, True) | 2 |
| (1, 3, True) | 1 |

Non-nested blocks whose recursor count differs from the type count: 0

**Nested in nested (an occurrence inside another container's argument, or a modeled-route container)** (0)


**Nested through a non-core container** (0)


**Mutual blocks with more than 3 members** (0)


**All nested blocks** (3)

- `Lean.Parser.Tactic.MCasesPat`: types 1, numNested 1, containers List
- `Lean.Parser.Tactic.MRefinePat`: types 1, numNested 1, containers List
- `Lean.Syntax`: types 1, numNested 2, containers Array

**References**

- def_records: 96259
- def_records_by_kind: {'thm': 68351, 'def': 27625, 'opaque': 283}
- def_records_by_safety: {'safe': 95372, 'partial': 804, 'unsafe': 83}
- def_records_direct: 1159
- def_records_direct_by_kind: {'def': 1073, 'thm': 64, 'opaque': 22}
- def_records_transitive: 51513
- def_records_transitive_by_kind: {'def': 10037, 'thm': 41413, 'opaque': 63}
- mutdef_blocks: 9
- mutdef_blocks_direct: 3
- mutdef_blocks_transitive: 9
- prj_nodes_total: 18525
- prj_nodes_into_modeled: 0
- records_with_modeled_prj: 0
- def_records_with_modeled_prj: 0
- named_defs: 113818
- named_defs_direct: 1470
- named_defs_direct_in_modeled_namespace: 259
- named_defs_transitive: 54792
- named_defs_with_modeled_prj: 0
- prj_targets: {}
- named_defs_with_modeled_prj_list: []


**Mutual non-nested blocks** (0)


**Unsafe inductive blocks** (0)


**Recursive structure-like blocks (one type, one constructor, no indices, a field mentions the type)** (0)


**Kernel-modeled blocks that are structure-like** (0)


## Appendix B. Mathlib full report (generated; origin is relative to InitStd.ixe)

records 689237, named 790175, Ixon inductive blocks 6133, Lean inductive blocks (distinct `all`) 6840, Lean inductive type names 6875
recursor names not matched to a block: 0

**Classes**

| class | Ixon blocks | Lean blocks | Ixon blocks not in the base env |
|---|---|---|---|
| single non-nested | 6082 | 6789 | 5214 |
| mutual non-nested | 11 | 11 | 11 |
| nested (single) | 25 | 25 | 22 |
| nested (mutual) | 3 | 3 | 3 |
| nested in nested | 12 | 12 | 12 |
| total | 6133 | 6840 | 5262 |

**Mutual non-nested by member count (Ixon types / Lean `all` size)**

| (Ixon, Lean) members | Ixon blocks |
|---|---|
| (2, 2) | 8 |
| (3, 3) | 2 |
| (7, 7) | 1 |

**All blocks by Ixon member count**

| members | blocks |
|---|---|
| 1 | 6118 |
| 2 | 9 |
| 3 | 3 |
| 4 | 1 |
| 7 | 1 |
| 12 | 1 |

Blocks whose Ixon member count differs from the Lean `all` size: 0

**Nested blocks by container (direct syntactic occurrences; a block counts once per container)**

| container | nested blocks | container route | container mutual | container nested | origin |
|---|---|---|---|---|---|
| Array | 27 | native | no | no | Init/Std |
| List | 6 | native | no | no | Init/Std |
| Prod | 4 | native | no | no | Init/Std |
| Lean.Language.SnapshotTask | 3 | native | no | no | outside Init/Std |
| Std.TreeMap.Raw | 2 | native | no | no | Init/Std |
| Option | 2 | native | no | no | Init/Std |
| Lean.Server.ServerTask | 1 | native | no | no | outside Init/Std |
| Except | 1 | native | no | no | Init/Std |
| Lean.Lsp.DocumentSymbolAux | 1 | native | no | no | outside Init/Std |
| Lean.PersistentArray | 1 | native | no | no | outside Init/Std |
| Lean.Widget.TaggedText | 1 | modeled | no | yes | outside Init/Std |
| Lean.Widget.StrictOrLazy | 1 | native | no | no | outside Init/Std |
| Lean.Doc.ListItem | 1 | native | no | no | outside Init/Std |
| Lean.Doc.DescItem | 1 | native | no | no | outside Init/Std |
| Lean.Language.TransformedSnap | 1 | native | no | no | outside Init/Std |
| Lean.Elab.Tactic.TacticParsedSnapshotInner | 1 | native | no | no | outside Init/Std |
| Thunk | 1 | native | no | no | Init/Std |
| Aesop.GoalData | 1 | native | no | no | outside Init/Std |
| Aesop.MVarClusterData | 1 | native | no | no | outside Init/Std |
| Aesop.RappData | 1 | native | no | no | outside Init/Std |
| Lean.Elab.Term.Do.Alt | 1 | native | no | no | outside Init/Std |
| Lean.Elab.Term.Do.AltExpr | 1 | native | no | no | outside Init/Std |
| Lean.PersistentHashMap.Entry | 1 | native | no | no | outside Init/Std |

**Nested blocks by number of auxiliary types (`numNested` = motives - types)**

| numNested | blocks |
|---|---|
| 1 | 7 |
| 2 | 16 |
| 3 | 7 |
| 4 | 3 |
| 5 | 1 |
| 6 | 2 |
| 7 | 1 |
| 8 | 1 |
| 9 | 1 |
| 10 | 1 |

**Nested blocks by container set**

| containers | blocks |
|---|---|
| ('Array',) | 16 |
| ('List',) | 6 |
| ('Array', 'Prod') | 3 |
| ('Except', 'Lean.Server.ServerTask') | 1 |
| ('Array', 'Lean.Language.SnapshotTask') | 1 |
| ('Lean.Lsp.DocumentSymbolAux',) | 1 |
| ('Lean.PersistentArray',) | 1 |
| ('Array', 'Lean.Widget.StrictOrLazy', 'Lean.Widget.TaggedText') | 1 |
| ('Array', 'Lean.Doc.DescItem', 'Lean.Doc.ListItem') | 1 |
| ('Std.TreeMap.Raw',) | 1 |
| ('Array', 'Lean.Elab.Tactic.TacticParsedSnapshotInner', 'Lean.Language.SnapshotTask', 'Lean.Language.TransformedSnap') | 1 |
| ('Lean.Language.SnapshotTask', 'Option') | 1 |
| ('Thunk',) | 1 |
| ('Aesop.GoalData', 'Aesop.MVarClusterData', 'Aesop.RappData') | 1 |
| ('Array', 'Std.TreeMap.Raw') | 1 |
| ('Array', 'Lean.Elab.Term.Do.Alt', 'Lean.Elab.Term.Do.AltExpr') | 1 |
| ('Array', 'Option', 'Prod') | 1 |
| ('Array', 'Lean.PersistentHashMap.Entry') | 1 |

**Shape flags (Ixon blocks)**

| flag | all | single | mutual | nested single | nested mutual | nested in nested | kernel-modeled |
|---|---|---|---|---|---|---|---|
| indexed | 340 | 336 | 4 | 0 | 0 | 0 | 4 |
| prop | 2187 | 2185 | 2 | 0 | 0 | 0 | 2 |
| prop_unknown | 31 | 31 | 0 | 0 | 0 | 0 | 0 |
| structlike | 5362 | 5350 | 0 | 6 | 0 | 6 | 12 |
| rec_structlike | 14 | 2 | 0 | 6 | 0 | 6 | 12 |
| recursive | 347 | 296 | 11 | 25 | 3 | 12 | 51 |
| reflexive | 49 | 49 | 0 | 0 | 0 | 0 | 0 |
| unsafe | 5 | 3 | 0 | 1 | 1 | 0 | 2 |

**Kernel route (FinalCheck: basis pin, else nativeParts?FO and no model, else modeled)**

| route | Ixon blocks |
|---|---|
| basis | 5 |
| modeled | 51 |
| native | 6077 |

Ixon blocks whose Lean blocks take different routes (name-based basis pin): 1
- Empty: basis; String.Slice.SplitIterator.PlausibleStep: native

**Kernel route, Lean blocks**

| route | Lean blocks |
|---|---|
| basis | 5 |
| modeled | 51 |
| native | 6784 |

**Predicates: nativeParts?FO = none / reader wants a model / wire+IxVM-A modeled -> blocks**

| (nativeParts none, model, wire modeled) | Ixon blocks |
|---|---|
| (False, False, False) | 6077 |
| (True, False, False) | 5 |
| (True, True, True) | 51 |

Disagreements kernel-modeled vs wire/IxVM-A-modeled: 0

Syntactic nested scan disagrees with numNested: 0

Blocks with an occurrence outside the container's parameter arguments (Lean would not nest there): 0

**(types, recursors, nested)**

| shape | blocks |
|---|---|
| (1, 1, False) | 6082 |
| (1, 2, True) | 7 |
| (1, 3, True) | 14 |
| (1, 4, True) | 7 |
| (1, 5, True) | 3 |
| (1, 6, True) | 1 |
| (1, 7, True) | 2 |
| (1, 8, True) | 1 |
| (1, 9, True) | 1 |
| (2, 2, False) | 8 |
| (2, 4, True) | 1 |
| (3, 3, False) | 2 |
| (3, 13, True) | 1 |
| (4, 6, True) | 1 |
| (7, 7, False) | 1 |
| (12, 21, True) | 1 |

Non-nested blocks whose recursor count differs from the type count: 0

**Nested in nested (an occurrence inside another container's argument, or a modeled-route container)** (12)

- `Lean.AsyncList`: types 1, numNested 3, containers Except (deep), Lean.Server.ServerTask
- `Lean.Doc.Block`: types 1, numNested 8, containers Array, Lean.Doc.DescItem (deep), Lean.Doc.ListItem (deep)
- `Lean.Elab.Tactic.TacticParsedSnapshot`: types 1, numNested 7, containers Array, Lean.Elab.Tactic.TacticParsedSnapshotInner (deep), Lean.Language.SnapshotTask (deep), Lean.Language.TransformedSnap
- `Lean.Elab.Term.Do.Code`: types 1, numNested 6, containers Array, Lean.Elab.Term.Do.Alt (deep), Lean.Elab.Term.Do.AltExpr (deep)
- `Lean.Language.Lean.CommandParsedSnapshot`: types 1, numNested 3, containers Lean.Language.SnapshotTask (deep), Option
- `Lean.Language.SnapshotTree`: types 1, numNested 4, containers Array, Lean.Language.SnapshotTask (deep)
- `Lean.Meta.DiscrTree.Trie`: types 1, numNested 3, containers Array, Prod (deep)
- `Lean.Meta.Grind.Arith.Cutsat.EqCnstr, Lean.Meta.Grind.Arith.Cutsat.EqCnstrProof, Lean.Meta.Grind.Arith.Cutsat.DvdCnstr, Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred, Lean.Meta.Grind.Arith.Cutsat.CooperSplit, Lean.Meta.Grind.Arith.Cutsat.CooperSplitProof, Lean.Meta.Grind.Arith.Cutsat.DvdCnstrProof, Lean.Meta.Grind.Arith.Cutsat.LeCnstr, Lean.Meta.Grind.Arith.Cutsat.LeCnstrProof, Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr, Lean.Meta.Grind.Arith.Cutsat.DiseqCnstrProof, Lean.Meta.Grind.Arith.Cutsat.UnsatProof`: types 12, numNested 9, containers Array, Option, Prod (deep), Prod (deep)
- `Lean.PersistentHashMap.Node`: types 1, numNested 3, containers Array, Lean.PersistentHashMap.Entry (deep)
- `Lean.Widget.MsgEmbed`: types 1, numNested 4, containers Array (deep), Lean.Widget.StrictOrLazy, Lean.Widget.TaggedText (modeled), Lean.Widget.TaggedText (deep) (modeled)
- `Mathlib.Tactic.Translate.ArgReorder`: types 1, numNested 3, containers Array, Prod (deep)
- `_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie`: types 1, numNested 3, containers Array, Prod (deep)

**Nested through a non-core container** (11)

- `Aesop.GoalUnsafe, Aesop.MVarClusterUnsafe, Aesop.RappUnsafe`: types 3, numNested 10, containers Aesop.GoalData, Aesop.MVarClusterData, Aesop.RappData
- `Lean.AsyncList`: types 1, numNested 3, containers Except (deep), Lean.Server.ServerTask
- `Lean.Doc.Block`: types 1, numNested 8, containers Array, Lean.Doc.DescItem (deep), Lean.Doc.ListItem (deep)
- `Lean.Elab.InfoTree`: types 1, numNested 6, containers Lean.PersistentArray
- `Lean.Elab.Tactic.TacticParsedSnapshot`: types 1, numNested 7, containers Array, Lean.Elab.Tactic.TacticParsedSnapshotInner (deep), Lean.Language.SnapshotTask (deep), Lean.Language.TransformedSnap
- `Lean.Elab.Term.Do.Code`: types 1, numNested 6, containers Array, Lean.Elab.Term.Do.Alt (deep), Lean.Elab.Term.Do.AltExpr (deep)
- `Lean.Language.Lean.CommandParsedSnapshot`: types 1, numNested 3, containers Lean.Language.SnapshotTask (deep), Option
- `Lean.Language.SnapshotTree`: types 1, numNested 4, containers Array, Lean.Language.SnapshotTask (deep)
- `Lean.Lsp.DocumentSymbol`: types 1, numNested 4, containers Lean.Lsp.DocumentSymbolAux
- `Lean.PersistentHashMap.Node`: types 1, numNested 3, containers Array, Lean.PersistentHashMap.Entry (deep)
- `Lean.Widget.MsgEmbed`: types 1, numNested 4, containers Array (deep), Lean.Widget.StrictOrLazy, Lean.Widget.TaggedText (modeled), Lean.Widget.TaggedText (deep) (modeled)

**Mutual blocks with more than 3 members** (3)

- `Lean.Compiler.LCNF.Alt, Lean.Compiler.LCNF.FunDecl, Lean.Compiler.LCNF.Cases, Lean.Compiler.LCNF.Code`: types 4, numNested 2, containers Array
- `Lean.Meta.Grind.Arith.Cutsat.EqCnstr, Lean.Meta.Grind.Arith.Cutsat.EqCnstrProof, Lean.Meta.Grind.Arith.Cutsat.DvdCnstr, Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred, Lean.Meta.Grind.Arith.Cutsat.CooperSplit, Lean.Meta.Grind.Arith.Cutsat.CooperSplitProof, Lean.Meta.Grind.Arith.Cutsat.DvdCnstrProof, Lean.Meta.Grind.Arith.Cutsat.LeCnstr, Lean.Meta.Grind.Arith.Cutsat.LeCnstrProof, Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr, Lean.Meta.Grind.Arith.Cutsat.DiseqCnstrProof, Lean.Meta.Grind.Arith.Cutsat.UnsatProof`: types 12, numNested 9, containers Array, Option, Prod (deep), Prod (deep)
- `Lean.Meta.Grind.Arith.Linear.EqCnstr, Lean.Meta.Grind.Arith.Linear.EqCnstrProof, Lean.Meta.Grind.Arith.Linear.IneqCnstr, Lean.Meta.Grind.Arith.Linear.IneqCnstrProof, Lean.Meta.Grind.Arith.Linear.DiseqCnstr, Lean.Meta.Grind.Arith.Linear.DiseqCnstrProof, Lean.Meta.Grind.Arith.Linear.UnsatProof`: types 7, numNested 0, containers -

**All nested blocks** (40)

- `Aesop.Frontend.RuleExpr`: types 1, numNested 2, containers Array
- `Aesop.GoalUnsafe, Aesop.MVarClusterUnsafe, Aesop.RappUnsafe`: types 3, numNested 10, containers Aesop.GoalData, Aesop.MVarClusterData, Aesop.RappData
- `Aesop.IndexingMode`: types 1, numNested 2, containers Array
- `Aesop.Script.StepTree`: types 1, numNested 2, containers Array
- `Lean.AsyncList`: types 1, numNested 3, containers Except (deep), Lean.Server.ServerTask
- `Lean.Compiler.LCNF.Alt, Lean.Compiler.LCNF.FunDecl, Lean.Compiler.LCNF.Cases, Lean.Compiler.LCNF.Code`: types 4, numNested 2, containers Array
- `Lean.Data.Trie`: types 1, numNested 2, containers Array
- `Lean.Doc.Block`: types 1, numNested 8, containers Array, Lean.Doc.DescItem (deep), Lean.Doc.ListItem (deep)
- `Lean.Doc.Inline`: types 1, numNested 2, containers Array
- `Lean.Doc.Part`: types 1, numNested 2, containers Array
- `Lean.Elab.InfoTree`: types 1, numNested 6, containers Lean.PersistentArray
- `Lean.Elab.Tactic.RCases.RCasesPatt`: types 1, numNested 1, containers List
- `Lean.Elab.Tactic.TacticParsedSnapshot`: types 1, numNested 7, containers Array, Lean.Elab.Tactic.TacticParsedSnapshotInner (deep), Lean.Language.SnapshotTask (deep), Lean.Language.TransformedSnap
- `Lean.Elab.Term.Do.Code`: types 1, numNested 6, containers Array, Lean.Elab.Term.Do.Alt (deep), Lean.Elab.Term.Do.AltExpr (deep)
- `Lean.IR.Alt, Lean.IR.FnBody`: types 2, numNested 2, containers Array
- `Lean.IR.IRType`: types 1, numNested 2, containers Array
- `Lean.Json`: types 1, numNested 5, containers Array, Std.TreeMap.Raw
- `Lean.Language.Lean.CommandParsedSnapshot`: types 1, numNested 3, containers Lean.Language.SnapshotTask (deep), Option
- `Lean.Language.SnapshotTree`: types 1, numNested 4, containers Array, Lean.Language.SnapshotTask (deep)
- `Lean.Level.PP.Result`: types 1, numNested 1, containers List
- `Lean.Lsp.DocumentSymbol`: types 1, numNested 4, containers Lean.Lsp.DocumentSymbolAux
- `Lean.Lsp.Ipc.CallHierarchy`: types 1, numNested 2, containers Array
- `Lean.Lsp.Ipc.ModuleHierarchy`: types 1, numNested 2, containers Array
- `Lean.MessageData`: types 1, numNested 2, containers Array
- `Lean.Meta.DiscrTree.Trie`: types 1, numNested 3, containers Array, Prod (deep)
- `Lean.Meta.Grind.Arith.Cutsat.EqCnstr, Lean.Meta.Grind.Arith.Cutsat.EqCnstrProof, Lean.Meta.Grind.Arith.Cutsat.DvdCnstr, Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred, Lean.Meta.Grind.Arith.Cutsat.CooperSplit, Lean.Meta.Grind.Arith.Cutsat.CooperSplitProof, Lean.Meta.Grind.Arith.Cutsat.DvdCnstrProof, Lean.Meta.Grind.Arith.Cutsat.LeCnstr, Lean.Meta.Grind.Arith.Cutsat.LeCnstrProof, Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr, Lean.Meta.Grind.Arith.Cutsat.DiseqCnstrProof, Lean.Meta.Grind.Arith.Cutsat.UnsatProof`: types 12, numNested 9, containers Array, Option, Prod (deep), Prod (deep)
- `Lean.Meta.Match.Example`: types 1, numNested 1, containers List
- `Lean.Meta.Match.Pattern`: types 1, numNested 1, containers List
- `Lean.Parser.Tactic.MCasesPat`: types 1, numNested 1, containers List
- `Lean.Parser.Tactic.MRefinePat`: types 1, numNested 1, containers List
- `Lean.PersistentArrayNode`: types 1, numNested 2, containers Array
- `Lean.PersistentHashMap.Node`: types 1, numNested 3, containers Array, Lean.PersistentHashMap.Entry (deep)
- `Lean.PrefixTreeNode`: types 1, numNested 3, containers Std.TreeMap.Raw
- `Lean.Syntax`: types 1, numNested 2, containers Array
- `Lean.Widget.MsgEmbed`: types 1, numNested 4, containers Array (deep), Lean.Widget.StrictOrLazy, Lean.Widget.TaggedText (modeled), Lean.Widget.TaggedText (deep) (modeled)
- `Lean.Widget.TaggedText`: types 1, numNested 2, containers Array
- `Mathlib.Tactic.Translate.ArgReorder`: types 1, numNested 3, containers Array, Prod (deep)
- `ProofWidgets.Html`: types 1, numNested 2, containers Array
- `_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl`: types 1, numNested 1, containers Thunk
- `_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie`: types 1, numNested 3, containers Array, Prod (deep)

**References**

- def_records: 661304
- def_records_by_kind: {'thm': 476751, 'def': 182431, 'opaque': 2122}
- def_records_by_safety: {'safe': 657527, 'partial': 3149, 'unsafe': 628}
- def_records_direct: 19715
- def_records_direct_by_kind: {'def': 17022, 'thm': 2278, 'opaque': 415}
- def_records_transitive: 552670
- def_records_transitive_by_kind: {'thm': 414885, 'def': 136040, 'opaque': 1745}
- mutdef_blocks: 169
- mutdef_blocks_direct: 96
- mutdef_blocks_transitive: 166
- prj_nodes_total: 56843
- prj_nodes_into_modeled: 67
- records_with_modeled_prj: 67
- def_records_with_modeled_prj: 67
- named_defs: 759558
- named_defs_direct: 25548
- named_defs_direct_in_modeled_namespace: 4170
- named_defs_transitive: 598503
- named_defs_with_modeled_prj: 67
- prj_targets: {'Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred': 4, 'Lean.Meta.Grind.Arith.Cutsat.LeCnstr': 2, 'Lean.Meta.Grind.Arith.CommRing.EqCnstr': 4, 'Lean.Meta.Grind.Arith.Linear.DiseqCnstr': 2, 'Lean.Meta.Grind.Arith.Linear.RingDiseqCnstr': 2, 'Lean.Language.Lean.CommandParsedSnapshot': 5, 'Lean.Meta.Grind.Arith.Linear.EqCnstr': 2, 'Lean.Language.SnapshotTree': 2, 'Lean.Meta.Grind.Arith.Linear.RingIneqCnstr': 3, 'Mathlib.Tactic.Translate.ArgReorder': 2, 'Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr': 2, 'Lean.Elab.Tactic.TacticParsedSnapshot': 2, 'Lean.Meta.Grind.AC.EqCnstr': 4, 'Lean.Meta.Grind.Arith.Cutsat.CooperSplit': 3, '_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie': 5, 'Lean.Doc.Part': 5, 'Lean.Meta.Grind.Arith.Linear.IneqCnstr': 3, 'Lean.Meta.Grind.Arith.Cutsat.EqCnstr': 2, 'Lean.Meta.Grind.AC.DiseqCnstr': 3, 'Lean.Lsp.Ipc.CallHierarchy': 3, 'Lean.Lsp.Ipc.ModuleHierarchy': 2, 'Lean.Meta.Grind.Arith.Linear.RingEqCnstr': 2, 'Lean.Meta.Grind.Arith.Cutsat.DvdCnstr': 3}
- named_defs_with_modeled_prj_list: ['Lean.Doc.Part.content', 'Lean.Doc.Part.metadata', 'Lean.Doc.Part.subParts', 'Lean.Doc.Part.title', 'Lean.Doc.Part.titleString', 'Lean.Elab.Tactic.TacticParsedSnapshot.next', 'Lean.Elab.Tactic.TacticParsedSnapshot.transformed', 'Lean.Language.Lean.CommandParsedSnapshot.elabSnap', 'Lean.Language.Lean.CommandParsedSnapshot.nextCmdSnap?', 'Lean.Language.Lean.CommandParsedSnapshot.parserState', 'Lean.Language.Lean.CommandParsedSnapshot.stx', 'Lean.Language.Lean.CommandParsedSnapshot.toSnapshot', 'Lean.Language.SnapshotTree.children', 'Lean.Language.SnapshotTree.element', 'Lean.Lsp.Ipc.CallHierarchy.children', 'Lean.Lsp.Ipc.CallHierarchy.fromRanges', 'Lean.Lsp.Ipc.CallHierarchy.item', 'Lean.Lsp.Ipc.ModuleHierarchy.children', 'Lean.Lsp.Ipc.ModuleHierarchy.item', 'Lean.Meta.Grind.AC.DiseqCnstr.h', 'Lean.Meta.Grind.AC.DiseqCnstr.lhs', 'Lean.Meta.Grind.AC.DiseqCnstr.rhs', 'Lean.Meta.Grind.AC.EqCnstr.h', 'Lean.Meta.Grind.AC.EqCnstr.id', 'Lean.Meta.Grind.AC.EqCnstr.lhs', 'Lean.Meta.Grind.AC.EqCnstr.rhs', 'Lean.Meta.Grind.Arith.CommRing.EqCnstr.h', 'Lean.Meta.Grind.Arith.CommRing.EqCnstr.id', 'Lean.Meta.Grind.Arith.CommRing.EqCnstr.p', 'Lean.Meta.Grind.Arith.CommRing.EqCnstr.sugar', 'Lean.Meta.Grind.Arith.Cutsat.CooperSplit.h', 'Lean.Meta.Grind.Arith.Cutsat.CooperSplit.k', 'Lean.Meta.Grind.Arith.Cutsat.CooperSplit.pred', 'Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred.c₁', 'Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred.c₂', 'Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred.c₃?', 'Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred.left', 'Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.h', 'Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.p', 'Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.d', 'Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.h', 'Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.p', 'Lean.Meta.Grind.Arith.Cutsat.EqCnstr.h', 'Lean.Meta.Grind.Arith.Cutsat.EqCnstr.p', 'Lean.Meta.Grind.Arith.Cutsat.LeCnstr.h', 'Lean.Meta.Grind.Arith.Cutsat.LeCnstr.p', 'Lean.Meta.Grind.Arith.Linear.DiseqCnstr.h', 'Lean.Meta.Grind.Arith.Linear.DiseqCnstr.p', 'Lean.Meta.Grind.Arith.Linear.EqCnstr.h', 'Lean.Meta.Grind.Arith.Linear.EqCnstr.p', 'Lean.Meta.Grind.Arith.Linear.IneqCnstr.h', 'Lean.Meta.Grind.Arith.Linear.IneqCnstr.p', 'Lean.Meta.Grind.Arith.Linear.IneqCnstr.strict', 'Lean.Meta.Grind.Arith.Linear.RingDiseqCnstr.h', 'Lean.Meta.Grind.Arith.Linear.RingDiseqCnstr.p', 'Lean.Meta.Grind.Arith.Linear.RingEqCnstr.h', 'Lean.Meta.Grind.Arith.Linear.RingEqCnstr.p', 'Lean.Meta.Grind.Arith.Linear.RingIneqCnstr.h', 'Lean.Meta.Grind.Arith.Linear.RingIneqCnstr.p', 'Lean.Meta.Grind.Arith.Linear.RingIneqCnstr.strict', 'Mathlib.Tactic.Translate.ArgReorder.argReorders', 'Mathlib.Tactic.Translate.ArgReorder.perm', '_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie.children', '_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie.exact?', '_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie.projFn?', '_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie.struct?', '_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie.wildcard?']


**Mutual non-nested blocks** (11)

- `Lean.Meta.Grind.AC.DiseqCnstr, Lean.Meta.Grind.AC.DiseqCnstrProof` (types 2, ctors 9, indices [0, 0], prop [False, False], unsafe False, route modeled)
- `Lean.Meta.Grind.AC.EqCnstr, Lean.Meta.Grind.AC.EqCnstrProof` (types 2, ctors 18, indices [0, 0], prop [False, False], unsafe False, route modeled)
- `Lean.Meta.Grind.Arith.CommRing.EqCnstr, Lean.Meta.Grind.Arith.CommRing.EqCnstrProof` (types 2, ctors 9, indices [0, 0], prop [False, False], unsafe False, route modeled)
- `Lean.Meta.Grind.Arith.Linear.EqCnstr, Lean.Meta.Grind.Arith.Linear.EqCnstrProof, Lean.Meta.Grind.Arith.Linear.IneqCnstr, Lean.Meta.Grind.Arith.Linear.IneqCnstrProof, Lean.Meta.Grind.Arith.Linear.DiseqCnstr, Lean.Meta.Grind.Arith.Linear.DiseqCnstrProof, Lean.Meta.Grind.Arith.Linear.UnsatProof` (types 7, ctors 32, indices [0, 0, 0, 0, 0, 0, 0], prop [False, False, False, False, False, False, False], unsafe False, route modeled)
- `Lean.Meta.Grind.Arith.Linear.RingDiseqCnstr, Lean.Meta.Grind.Arith.Linear.RingDiseqCnstrProof` (types 2, ctors 3, indices [0, 0], prop [False, False], unsafe False, route modeled)
- `Lean.Meta.Grind.Arith.Linear.RingEqCnstr, Lean.Meta.Grind.Arith.Linear.RingEqCnstrProof` (types 2, ctors 4, indices [0, 0], prop [False, False], unsafe False, route modeled)
- `Lean.Meta.Grind.Arith.Linear.RingIneqCnstr, Lean.Meta.Grind.Arith.Linear.RingIneqCnstrProof` (types 2, ctors 4, indices [0, 0], prop [False, False], unsafe False, route modeled)
- `Lists.Equiv, Lists'.Subset` (types 2, ctors 4, indices [2, 2], prop [True, True], unsafe False, route modeled)
- `Lists.Equiv.below, Lists'.Subset.below` (types 2, ctors 4, indices [3, 3], prop [True, True], unsafe False, route modeled)
- `Mathlib.Tactic.Ring.Common.ExBase, Mathlib.Tactic.Ring.Common.ExProd, Mathlib.Tactic.Ring.Common.ExSum` (types 3, ctors 6, indices [1, 1, 1], prop [False, False, False], unsafe False, route modeled)
- `Mathlib.Tactic.Ring.Common.ExBaseNat, Mathlib.Tactic.Ring.Common.ExProdNat, Mathlib.Tactic.Ring.Common.ExSumNat` (types 3, ctors 6, indices [1, 1, 1], prop [False, False, False], unsafe False, route modeled)

**Unsafe inductive blocks** (5)

- `Aesop.GoalUnsafe, Aesop.MVarClusterUnsafe, Aesop.RappUnsafe` (types 3, ctors 3, indices [0, 0, 0], prop [False, False, False], unsafe True, route modeled)
- `Lean.Expr.FoldConstsImpl.State` (types 1, ctors 1, indices [0], prop [False], unsafe True, route native)
- `Lean.Expr.NumApps.State` (types 1, ctors 1, indices [0], prop [False], unsafe True, route native)
- `Lean.Expr.NumObjs.State` (types 1, ctors 1, indices [0], prop [False], unsafe True, route native)
- `_private.Batteries.Data.MLList.Basic.0.MLList.MLListImpl` (types 1, ctors 4, indices [0], prop [False], unsafe True, route modeled)

**Recursive structure-like blocks (one type, one constructor, no indices, a field mentions the type)** (14)

- `Aesop.Frontend.RuleExpr` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.Doc.Part` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.Elab.Tactic.TacticParsedSnapshot` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.Language.Lean.CommandParsedSnapshot` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.Language.SnapshotTree` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.Lsp.DocumentSymbol` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.Lsp.Ipc.CallHierarchy` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.Lsp.Ipc.ModuleHierarchy` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.Meta.DiscrTree.Trie` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.PrefixTreeNode` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Mathlib.Tactic.Translate.ArgReorder` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `PSet` (types 1, ctors 1, indices [0], prop [False], unsafe False, route native)
- `WType` (types 1, ctors 1, indices [0], prop [False], unsafe False, route native)
- `_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)

**Kernel-modeled blocks that are structure-like** (12)

- `Aesop.Frontend.RuleExpr` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.Doc.Part` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.Elab.Tactic.TacticParsedSnapshot` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.Language.Lean.CommandParsedSnapshot` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.Language.SnapshotTree` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.Lsp.DocumentSymbol` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.Lsp.Ipc.CallHierarchy` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.Lsp.Ipc.ModuleHierarchy` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.Meta.DiscrTree.Trie` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Lean.PrefixTreeNode` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `Mathlib.Tactic.Translate.ArgReorder` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)
- `_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie` (types 1, ctors 1, indices [0], prop [False], unsafe False, route modeled)

**`.proj` targets (Mathlib)**

- `Lean.Doc.Part`: 5
- `Lean.Elab.Tactic.TacticParsedSnapshot`: 2
- `Lean.Language.Lean.CommandParsedSnapshot`: 5
- `Lean.Language.SnapshotTree`: 2
- `Lean.Lsp.Ipc.CallHierarchy`: 3
- `Lean.Lsp.Ipc.ModuleHierarchy`: 2
- `Lean.Meta.Grind.AC.DiseqCnstr`: 3
- `Lean.Meta.Grind.AC.EqCnstr`: 4
- `Lean.Meta.Grind.Arith.CommRing.EqCnstr`: 4
- `Lean.Meta.Grind.Arith.Cutsat.CooperSplit`: 3
- `Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred`: 4
- `Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr`: 2
- `Lean.Meta.Grind.Arith.Cutsat.DvdCnstr`: 3
- `Lean.Meta.Grind.Arith.Cutsat.EqCnstr`: 2
- `Lean.Meta.Grind.Arith.Cutsat.LeCnstr`: 2
- `Lean.Meta.Grind.Arith.Linear.DiseqCnstr`: 2
- `Lean.Meta.Grind.Arith.Linear.EqCnstr`: 2
- `Lean.Meta.Grind.Arith.Linear.IneqCnstr`: 3
- `Lean.Meta.Grind.Arith.Linear.RingDiseqCnstr`: 2
- `Lean.Meta.Grind.Arith.Linear.RingEqCnstr`: 2
- `Lean.Meta.Grind.Arith.Linear.RingIneqCnstr`: 3
- `Mathlib.Tactic.Translate.ArgReorder`: 2
- `_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie`: 5

**Named definitions containing a modeled `.proj` (Mathlib, 67)**

- `Lean.Doc.Part.content`
- `Lean.Doc.Part.metadata`
- `Lean.Doc.Part.subParts`
- `Lean.Doc.Part.title`
- `Lean.Doc.Part.titleString`
- `Lean.Elab.Tactic.TacticParsedSnapshot.next`
- `Lean.Elab.Tactic.TacticParsedSnapshot.transformed`
- `Lean.Language.Lean.CommandParsedSnapshot.elabSnap`
- `Lean.Language.Lean.CommandParsedSnapshot.nextCmdSnap?`
- `Lean.Language.Lean.CommandParsedSnapshot.parserState`
- `Lean.Language.Lean.CommandParsedSnapshot.stx`
- `Lean.Language.Lean.CommandParsedSnapshot.toSnapshot`
- `Lean.Language.SnapshotTree.children`
- `Lean.Language.SnapshotTree.element`
- `Lean.Lsp.Ipc.CallHierarchy.children`
- `Lean.Lsp.Ipc.CallHierarchy.fromRanges`
- `Lean.Lsp.Ipc.CallHierarchy.item`
- `Lean.Lsp.Ipc.ModuleHierarchy.children`
- `Lean.Lsp.Ipc.ModuleHierarchy.item`
- `Lean.Meta.Grind.AC.DiseqCnstr.h`
- `Lean.Meta.Grind.AC.DiseqCnstr.lhs`
- `Lean.Meta.Grind.AC.DiseqCnstr.rhs`
- `Lean.Meta.Grind.AC.EqCnstr.h`
- `Lean.Meta.Grind.AC.EqCnstr.id`
- `Lean.Meta.Grind.AC.EqCnstr.lhs`
- `Lean.Meta.Grind.AC.EqCnstr.rhs`
- `Lean.Meta.Grind.Arith.CommRing.EqCnstr.h`
- `Lean.Meta.Grind.Arith.CommRing.EqCnstr.id`
- `Lean.Meta.Grind.Arith.CommRing.EqCnstr.p`
- `Lean.Meta.Grind.Arith.CommRing.EqCnstr.sugar`
- `Lean.Meta.Grind.Arith.Cutsat.CooperSplit.h`
- `Lean.Meta.Grind.Arith.Cutsat.CooperSplit.k`
- `Lean.Meta.Grind.Arith.Cutsat.CooperSplit.pred`
- `Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred.c₁`
- `Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred.c₂`
- `Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred.c₃?`
- `Lean.Meta.Grind.Arith.Cutsat.CooperSplitPred.left`
- `Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.h`
- `Lean.Meta.Grind.Arith.Cutsat.DiseqCnstr.p`
- `Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.d`
- `Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.h`
- `Lean.Meta.Grind.Arith.Cutsat.DvdCnstr.p`
- `Lean.Meta.Grind.Arith.Cutsat.EqCnstr.h`
- `Lean.Meta.Grind.Arith.Cutsat.EqCnstr.p`
- `Lean.Meta.Grind.Arith.Cutsat.LeCnstr.h`
- `Lean.Meta.Grind.Arith.Cutsat.LeCnstr.p`
- `Lean.Meta.Grind.Arith.Linear.DiseqCnstr.h`
- `Lean.Meta.Grind.Arith.Linear.DiseqCnstr.p`
- `Lean.Meta.Grind.Arith.Linear.EqCnstr.h`
- `Lean.Meta.Grind.Arith.Linear.EqCnstr.p`
- `Lean.Meta.Grind.Arith.Linear.IneqCnstr.h`
- `Lean.Meta.Grind.Arith.Linear.IneqCnstr.p`
- `Lean.Meta.Grind.Arith.Linear.IneqCnstr.strict`
- `Lean.Meta.Grind.Arith.Linear.RingDiseqCnstr.h`
- `Lean.Meta.Grind.Arith.Linear.RingDiseqCnstr.p`
- `Lean.Meta.Grind.Arith.Linear.RingEqCnstr.h`
- `Lean.Meta.Grind.Arith.Linear.RingEqCnstr.p`
- `Lean.Meta.Grind.Arith.Linear.RingIneqCnstr.h`
- `Lean.Meta.Grind.Arith.Linear.RingIneqCnstr.p`
- `Lean.Meta.Grind.Arith.Linear.RingIneqCnstr.strict`
- `Mathlib.Tactic.Translate.ArgReorder.argReorders`
- `Mathlib.Tactic.Translate.ArgReorder.perm`
- `_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie.children`
- `_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie.exact?`
- `_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie.projFn?`
- `_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie.struct?`
- `_private.Lean.Elab.ConfigEval.DeriveEvalConfigItem.0.Lean.Elab.ConfigEval.HandlerTrie.wildcard?`
