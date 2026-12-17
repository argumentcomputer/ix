# D7: converge IxVM-C on IxVM-A's structure — one ordered implementation plan

Tree: `/home/sam/repos/ix.e2e-soundness` (`sb/e2e-soundness`, HEAD `fcd722b1a`) plus the uncommitted
step-0 deletion of the `*Circuit`/`*Pure` copies. Read-only design; nothing was built or run.

**Citations.**
- `CV@HEAD:n` is `git show HEAD:IxCCAiur/IxCCAiur/IxVM/ClaimVerify.lean` line n.
- `CV@WT:n` is the working tree after step 0 (about 8,200 lines).
- `PureVerify.lean` (PV), `IxonWire.lean` (IW), `IxVM_A/` and `IxCK/` are unchanged against HEAD, so one
  number serves for both.
- Other abbreviations follow R12: KC, KM, KR, FC, SB, CS, PG, CC, CIA.

**This note supersedes** where they conflict:
- D1b §A (slot walk), §C.3 (capstone shape), Route choice, inventory item 8;
- D5 (b), (d) and (e);
- D6 §2.1 (classifier details).

It keeps:
- D1b §B (twins, now step 0), §D (hint erasure), §E (positive fixture);
- D5 §0, (a), (c) and (f), and its capstone (§3);
- D6 §2.2-§2.5 (the modeled kernel design).

**Conflicts and how they are settled:**

| Conflict | Followed | Why |
|---|---|---|
| D1b keeps `modelKeys` renaming of public references and confines it with a reachability walk; R12 says keys should equal addresses | R12, by a **dual reading** (§1) | It removes the freedom instead of proving that it is unreachable: no walk, no `slotsAreSingletonsB`, and the fidelity proof needs no reachability relation |
| D1b "Route choice": do not make the route one decision | R12/D6: one decision (§2) | D1b's objection was the cost of an IxCK interface change. D6 already changes `FinalCheck`, and IxVM-A shows the shape |
| D1b inventory 8 and R12 A1 on `remapLarge`: keep it, or delete both copies | Neither literally: one function, model readings only (§1) | Literal deletion needs IxCK to compare models up to a positional level renaming: 538 `auxKey` occurrences in 97 IxCK files, for no soundness gain once no public reading is remapped |
| D5 (e): remove IxVM-A sharding; R12: keep it and fix it | Keep it and fix it (§6, S8, P8) | The owner's lean. It is the differential oracle for exactly the inputs where C1 lived |
| D5 (d): prove `PrimEnableValidND`, with "disable" as fallback; R12 A5: gate both modes the same | Disable after a measurement (§4, S6) | Self-contained runs already run without these natives. No performance evidence exists in the tree |
| D5 (b): per-kind "assumed builder = owned builder" lemma family (4-6k lines) | One builder (S12), so the lemma is `rfl` | The lemma family is the proof cost of the twin builders |

---

## 1. Key remapping and the universe remap (question 1)

### Why IxVM-C has each piece

**IxCK installs models by name.**
- `checkMemberVal` (`IxCK/Kernel/Inductives/Modeled.lean:385-409`) looks up
  `env'.find? (auxKey cvA.name .model)`. It requires:
  - `cvm.levelParams = cvA.levelParams`, as a list equality (`:399`);
  - `cvA.type.renameConsts f == cvm.type`, syntactically, with `f n = auxKey n .model` for every block name (`:388, 401`).
- The iota theorems are looked up the same way at `auxKey (auxKey r .model) (.iota j)`. Their statement head must be
  syntactically `.const (f r) (lps.map .param)` (`:68-99`; also `:211-223`, `:528`, `:601`, `:653`).
- The semantic reading is `cvalModeled cval n := cvalWith cval n (fun ψ => cval (auxKey n .model) ψ)`
  (`IxCK/Kernel/Semantics/Decl.lean:73`).
- So the models must be declarations **installed at those names**. A model record's references to other models must
  resolve to the same aux names; this is why `keyOfAddrWith` (IW:4441-4445) is applied to references.

**IxCK names a large eliminator's levels `[n, 0..n-1]`.**
- IxCK's own Ixon reader reads a recursor's universe variable `i` as `recParam (recLps large blockLps) i`, with
  `recLps true lps = lps.length :: lps` (`IxCK/Kernel/Ixon/Reader.lean:557-562, 941`).
- The native shape test recognises a large eliminator only by `elim :: lps` with `elim ∉ lps`
  (`IxCK/Kernel/Checker/NativeFast.lean:740-744`).
- IxVM-C reads the public recursor the same way: `recLevelParams` and `mapWUnivsRec` (`CV@HEAD:2987-3008, 3083-3098`).

**The model producer is shared.**
- `IxVM.Model.attach`, called by `IxVM.ClaimHarness` for both backends, encodes an IxCK-generated model with
  `encLevel lps`: a parameter becomes its index in `lps` (`Ix/IxVM/Model.lean:88-99, 345-357`).
- So the record of a large recursor model is in Ixon positional numbering, with the motive as variable 0. This is
  exactly what IxVM-A compares: `member_val` asserts `nl = nlm` and `kexpr_struct_eq(rename(ty, src, dst), mty)` in
  positional numbering (KM:1818-1838). That is why IxVM-A needs no remap.
- Read plainly, the same record has `lps = [0..n]`, which fails IxCK's list equality against `[n, 0..n-1]`.
- `remapLarge` (IW:4978-4996, 5373-5398, and the copies at `CV@HEAD:7793-7804, 7851-7862`) is the inverse of
  `encLevel`.
- With the C1 guard `d.lvls = indLvls + 1` (IW:5394), the remap is a consistent renaming of level-parameter names:
  the `lps` list and the body move together. Without the guard (C1), only the body moved.

### Decision

**(a), literal deletion of `remapLarge`: not chosen.**
- It requires IxCK to compare models up to a positional level renaming in `checkMemberVal`, `checkIotaThm`,
  `checkIotaThmN`, `checkProjIota`, and the semantic `cvalModeled`.
- `IxCK/Kernel/Model/LevelRen.lean` would make this provable, but it means generalising the modeled route away from
  `auxKey` names (538 occurrences in 97 files).
- After (b) below, the remap touches only aux-key model readings, which no public term can name, so deleting it buys
  no soundness.
- **Partial (a), chosen.** The three copies become one function: IW's `remapLargeElimLevelIxon`, used both for public
  large recursors and for rec/iota model readings. Delete `remapLargeElimLevel` (`CV@HEAD:2987`), `mapWUnivsRec`, and
  the `checkOwnedPreSlotsAt` copy. The exact-level-count guard stays: that is IxVM-A's KM:1834 rule.

**(b), chosen, as a dual reading.** Prover-chosen slot addresses can no longer touch any public key.
1. **Public reading.** Every loaded record `a` is read exactly once, plainly, at `keyOfAddr rt a`.
   - References, block members, constructors, recursors and recur keys all go through `keyOfAddr`.
   - `keyOfAddrWith`, `buildRefKeysTreeWith` and `collectStandaloneRecs`' `modelKeys` argument are deleted from every
     public converter:
     - `convertMutsIndBlock` (`CV@HEAD:4659-4740`);
     - `convertMutsDefnBlock`;
     - `convertModelRecBlock`, whose `rKey` is now `keyOfAddr`;
     - `collectStandaloneRecs` (`CV@HEAD:3100-3130`);
     - `wSingletonToDeclPreWith`'s public call (`CV@HEAD:8134`).
   - **Slots get this plain reading too**, because honest non-slot helpers reference slots (I2 §3: 30 of 142).
2. **Model reading.** Each slot is additionally read at its aux key by one function,
   `wModelToDecl rt slots role a c` (the current `wSingletonToDeclPreWith rt modelKeys …` restricted to slot
   self-addresses).
   - Slot-to-slot references resolve to aux keys. Every other reference is plain.
   - The level reading is `remapLargeElimLevelIxon` exactly when the role is a large recursor's model or iota theorem
     and `lvls = indLvls + 1`.
   - Singletons only. `.opaq`, `.axio` and `.quot` are refused, as today at IW:5413-5442.
   - Model readings are always kernel-checked owned declarations, never assumed.
3. **Keys that public code cannot name.** `keyOfAddr` yields only `.id` and role keys (IW:4430-4434), so no public
   reading names an aux key, and `FinalCheck` refuses declarations at aux-shaped keys.
   - Lemma `keyOfAddr_not_aux : ¬ (keyOfAddr rt a).isAux`.

**Kernel lookup "by content".** This is not needed: the aux key is fixed by the block, and only the slot's record is
advice. After (b), what remains prover-chosen for a modeled block:
- which hash-authentic records serve as models, iota theorems and projection models;
- `recBlock` (with the S7 rule);
- the witnesses;
- the hints.

Each feeds only the IxCK comparisons at aux keys, or lazy-delta order. None changes any constant at a public key.

**(c) D1b's checks.**
- `slotsUnreachableB`: not needed and not built, because public readings are channel-7-free by construction.
- `slotsAreSingletonsB`: not needed. Derived projection addresses use `keyOfAddr`, and a non-singleton slot fails the
  model reading.

**Also deleted in S4:**
- `modelSlotsValid` and its loops (`CV@HEAD:4199-4255`, `CV@WT:3488`);
- `noRoleBoundInModelKeys` (PV:436), and the `roleSafe` fallback that silently drops `modelKeys` (PV:960-968);
- `ModelKeysOnlyAux`, `ModelAdviceRemapsAddr`;
- the `mk` carve-outs in `DeclMatchesSingleton` and `DeclFromLoaded`;
- `modelKeys_keyOfAddrWith_eq_keyOfAddr`;
- the channel-7 half of `PartitionChannelConsistent`.

**Open question Q-S4 (blocks S4).** Do honest modeled runs still type-check when a model reading (with
`auxKey S .model`) meets a helper whose plain reading mentions `.id S_m`? The two constants are δ-equal definitions.
- Cheapest experiment: the S2 positive fixture (a nested `PTree`, mutual `PEv`/`POd`, users of `Bool`) run natively
  before and after S4, recording time.
- Fallback if lazy delta fails: the helpers of a block also get a model reading.

---

## 2. One classifier (question 2)

### Current decision sites

1. `blockIsModeled` (`CV@HEAD:3623`, `CV@WT:2959`) gates consuming the payload (PV:839-842).
2. `FinalCheck` takes the modeled route if `auxKey T .model` is installed (FC:509-516).
3. `allModeledBlocksHavePriorModels`, `declsHavePriorModels*` and `indBlockHasPriorModelsInTrie`
   (`CV@HEAD:4257-4305, 7974`; the C1 fix) force (2) to agree with (1).
4. `modelRecBlocks` carries the result into conversion and into the projection rewrite.
5. IxVM-A has `block_is_modeled` (KM:92-110).

### The single predicate

`blockIsModeled` on the authenticated `muts` record, a port of IxVM-A's `block_is_modeled`:
- modeled iff there are ≥ 2 inductive types, or a constructor field syntactically contains an application of an external
  inductive whose arguments mention a block type;
- an unloaded head returns `none`, which **rejects**.

This is Lean's own rule: `elim_nested_inductive` replaces nested occurrences syntactically, before positivity
whnf-normalises. So C1's `(fun _ => T) (Option T)` is nested in Lean too.

### How the kernel agrees without a second decision

- **S7 (IxCK).** `FC:510-516` routes by `nativeParts?FO nP block` alone (D6 §2.1). This is the test `Checker.lean:446-448`
  and Cached already use.
- **S7 (verifier).** The builder makes the block's shape a function of (1):
  - Modeled: the recursor list comes from `recBlock`, and `loadModelAdviceStore` additionally requires ≥ 2 types or a
    `recBlock` family of ≥ 2 recursors. An honest nested block always has ≥ 2 motives, hence ≥ 2 recursors.
  - Native: the payload is ignored (PV:841, as today), and the recursor list comes from the block's own bytes and
    `recsByMajor`.
  - Lemma `builder_route_agree`:
    `blockIsModeled … = some b → buildBlock … = some (.indDecl blk nP) → ((nativeParts?FO nP blk).isNone = b ∨ kernel rejects)`.
    For `b = true`, `nativeShape?FO` needs exactly one inductive and one recursor (`NativeFast.lean:711-747`).
- So the route is one decision in code (1), and the kernel's test is a function of the block the builder emits.

**Deleted in S7:**
- (2)'s model-presence test;
- all of (3) with its proofs;
- `collectModeledTypeKeysLoop`;
- `RouteAgree.lean` (untracked; delete it in S3).

**Reduced:** (4) remains only as the block-to-`recBlock` map used by conversion. Its projection-rewrite use goes in S10.

**Still needed:** `blockIsModeled` itself, which is (1).

**IxVM-A.** `block_is_modeled` gets a refinement lemma to the same predicate in P8, which closes D6's Q4.

**Open question Q-S7.** Does any honest nested single-type block arrive with a one-recursor `recBlock`?
- Cheapest experiment: a host scan of the Init/Std `.ixe` for nested single-type blocks, counting recursors.

---

## 3. One builder, one driver (question 3)

**Today:**
- three builders:
  - `buildDeclsFromLoaded` (`CV@HEAD:8118`, `CV@WT:5529`);
  - `buildOwnedDeclsAt` plus `checkOwnedPreSlotsAt` (`CV@HEAD:9236, 7840`; `CV@WT:6563, 5422`);
  - `stepAssumedAt` plus 7 `buildAssumed*Cis` (`CV@HEAD:8433-9235`, `CV@WT:6468`), which re-derives caps and rules;
- two drivers: `runCertifiedKernelTrie` (`CV@WT:6900`) and `runInterleavedWith` (`CV@WT:6701`);
- promotion: `promoteAssumedModeledLoopStore` (PV:1684, fuel 8) and `blockPromotedToOwned`;
- two pre-slot checks: `verifyPreSlotsSelfContained` and `checkOwnedPreSlotsAt`.

**Target:**
- **One builder** `leafSteps rt st : Option (List LeafStep)` with `LeafStep := owned (d : Declaration) | assumed (d : Declaration)`.
  - Both are produced by the same `readDecl rt st a` (the public reading of §1, with hints).
  - Model readings are prepended as owned steps.
- **The owned/assumed status of a block is decided in one pass:**
  - a block is owned iff the block address or any of its member projections is owned;
  - this is IxVM-A's "an owned member of an assumed block is still checked against its block" (KC:445-450,
    KK:4049-4072);
  - the promotion loop is deleted.
- **One driver**, `runInterleavedWith` without `allowNativePrims` (S6). Self-contained claims are the empty frontier.
  - `runCertifiedKernelTrie` leaves the `verify` path.
- **One pre-slot check.**

**Deleted:**
- `buildDeclsFromLoaded`, `buildOwnedDeclsAt`, `stepAssumedAt`, all `buildAssumed*Cis`, `blockPromotedToOwned`;
- `promoteAssumedModeledLoopStore`, `collectOwnedSetEnvStoreFuel` (now that containment is one rule, §5a);
- `prepareKernelStore`'s `.selfContained`/`.compositional` split (PV:1910-1917);
- `CS` `stepAssumedAt_coherent_of_builders` (`CS:3144`) premises, which become `rfl`;
- D5 (b)'s per-kind lemma plan.

---

## 4. Native Int/BitVec/String shortcuts (question 4)

**Facts:**
- They are enabled only on the compositional path, for validators 4 and 11:
  - `validatorAllowsNativePrims` (`CV@WT:5768`);
  - `primEnableForPlan` and `runInterleavedCircuitWith` (`CV@HEAD:8386-8431`).
- The self-contained path never enables them (`mkFinalEnvWith`, FC:610).
- **No performance evidence exists in the tree.**
  - `docs/benchmarking.md` has no prim on/off or backend comparison; its native mentions are codegen (`:129-133`).
  - The docstrings justify them by the binding validators (`V1`/`R2-1`), not by cost.
- `docs/claims.md:165-171` records that IxVM-C rejects the `String`/`String.ofList` binding-reuse shards anyway.

**Decision: disable (D5 (d) fallback) in S6, after measurement M1.**
- Delete:
  - `validatorAllowsNativePrims`, `primEnableForPlan`, `primDisableBySteps`;
  - the `allowNativePrims` parameter;
  - the `PrimEnableValidND` seam (`CS:33-39`);
  - `AssumedBatchCoherent.primValid` (`CS:391`) and its `of_glued_binding` premises.
- Nat ops are unchanged.

**Exposure.** Validator 4/11 claims whose terms reduce Int, BitVec or String operations on literals fall back to
δ/ι over the Nat-native definitions:
- Int and BitVec stay near-linear, because Nat is native;
- String literal operations unfold `String.mk`/`List Char` in time linear in the length.

**M1, the cheapest measurement.**
- Run native `IxCCAiur.IxVM.verify` (the S2 exe) with prims on and off on:
  - `Tests/AggrBindingReuse.lean` shards;
  - the `HEq`/`String.append` frozen fixtures (`docs/benchmarking.md:133`);
  - a 20-shard `ix shard split` of Init.
- Compare wall time and kernel fuel. This takes minutes, solo, with no proving.
- If any shard slows by orders of magnitude, keep the natives but enable them identically in both modes, and do
  D5 (d)'s `bindingDischarge_primEqnEnv` in P6.

---

## 5. Advice references, recursor synthesis, absence (question 5)

- **Advice-closure checks** (`advDisjoint`, `closureOk`; PV:902-935) run only when `asm ≠ ∅`.
  - **Make them unconditional** in S4, as IxVM-A does (KM:873-1025). This deletes the `addrNatTrieIsEmpty asmSet`
    branches.
  - Honest self-contained runs never exercised them. Q-S4's fixture also settles their completeness.
- **Recursor synthesis** (`synthRecIfMissing`/`…Fallback`; `CV@HEAD:3350-3400`, `CV@WT:2733`). **Delete** in S9.
  - The block's canonical recursor record must be loaded. The producer (`IxVM.ClaimHarness.closureFrom`) adds the
    canonical recursor of every block in the closure.
  - Completeness cost: D-7, the whnf-hidden and def-hidden telescopes, which IxVM-A also rejects.
  - Open question Q-S9: does `closureFrom` already include recursors? Grep plus one fixture.
- **`Store.absent`** (PV:152). Kept, as a **ledger assumption** ("completeness-only advice").
  - Absence only removes unchecked assumed installs. Under the relative leaf theorem (P1), fewer assumed
    constants cannot make a wrong accept.
  - Deletion is a candidate after M1-style cost data.

### 5a. CheckEnv containment (step-0 finding)

**IxVM-A does the same as IxVM-C today.**
- With `asm = None` and no axioms, `run_check_env` calls `walk_leaves_owned` → `check_owned` → `env_walk_all`
  (KC:801-803, 836-845; `IxVMCompat.lean:23-27`; KC:883-895). That is a transitive walk with **no owned-set check**.
- With an axioms tree it calls `walk_leaves_transitive` (KC:804-806, 825-834), also unchecked.
- Only `asm = Some` uses `env_walk_leaves` → `env_walk … strict = 1` (KC:807-811, 497-509), which asserts
  "CheckEnv: walk reached a constant outside the owned set" (KC:425-429).
- So the backends agree. The `aliasIdentity` control (`Fixtures.lean:258-272`, now `#guard accepts`) is register
  entry **D-10: agree, both accept**.

**Decision: enforce containment unconditionally for CheckEnv**, in both backends (S5 for C, S8 for A).
- Rule: every address on the owned walk (references and owner-block edges) must be in owned ∪ asm, except:
  - role-bound or basis addresses, which are IxVM-A's `walk_covered` (KC:484);
  - advice records, which are already exempt at PV:1438.
- `strictOwned` is deleted as a parameter. It becomes `claim.kind = checkEnv`: `Check` and `Eval` keep the transitive
  load, because their subject set is a singleton by definition.
- `collectOwnedSetEnvStoreFuel`'s owned-set expansion (PV:1000-1104) is replaced by the plain rule.
- Open question Q-S5: does it expand owned sets in honest runs? Answer by diffing the expanded set against the leaves
  on existing fixtures.

**Honest-input risk.**
- The honest root is `envCanonicalTree env = canonical (claimableConsts env)` (`Ix/IxVM/ClaimHarness.lean:823`,
  `Ix/Cli/TreeCmd.lean:72`).
- `claimableConsts` is `inLogicConsts` minus `inertUsers` (`Ix/IxVM/ClaimSeeds.lean:321-327`).
- Closure fails only if:
  - a kept constant references a dropped one. Unsafe: Lean forbids it. Partial: IxVM-C already refuses every
    partial record. Inert: `inertUsers` is transitive per REPORT M3;
  - or the leaves omit `muts` block or projection addresses that the walk reaches.
- Cheap experiment: a host-side `lake env lean --run` scan of the Init/Std `.ixe` checking that, for every leaf,
  used refs and owner blocks lie in leaves ∪ role-bound ∪ basis.

**Meaning (M3).**
- A `CheckEnv(r, none)` accept then means: the set named by `r` is reference-closed, and every member type-checks in
  exactly that set.
- The covered count `ix verify` prints equals the checked count. The comparison with `ix tree env` (M3 step 5)
  compares like with like.
- Docs: `docs/claims.md` CheckEnv row; `ix verify` prints covered and excluded counts (M3 fix).

---

## 6. IxVM-A side (question 6)

**`NoBlockAssumedRef`** (SB:167-175) has exactly one consumer: `topWalkCore_of_closedPartition` instantiates it at
`m.topRec`, a **walked** record (`IxVM_A_Refinement/Endpoint/ConditionalShards.lean:3040, 3296, 3464`). Two facts
settle R12's doubt:
- References resolved lazily already fail on a block. `Ingress::get_ci` (IG:88-140) has no `Muts` arm, so a lookup of a
  `muts` address has no trace.
- Walked references skip `assert_not_block_ref` only for assumed addresses (KC:486-490).

**Fix (S8):**
- make KC:486-490 unconditional;
- restate the hypothesis over walked records (`NoBlockAssumedRefWalked`);
- derive it from the walk's assertion.

`walk_covered` references (KC:484) are role-bound, and those are never blocks (`assert_ref_allowed`).
Open question Q-P8: if the proof turns out to need every hashed record, add the `Muts` rejection to the
reference-decoding path instead.

**From R12 list B, IxVM-A adopts:**
- B1 (above);
- B2: refuse unsafe and partial records on every walk. Closes D-4;
- B3: refuse owned non-standard axioms. Closes D-3; IxVM-A's theorem never covered them (`InScopeTyping`);
- strict CheckEnv (§5a). Closes D-10.

**Not adopted:**
- B5: IxVM-A's group-ordered natives. Verdicts agree; D-9 is performance only;
- B6: a single kernel.

---

## 7. Differential gate (question 7)

**Where it lives.**
- `Tests/Ix/IxVM/BackendDiff.lean`, a root-package test target `ixvm-backend-diff`.
- The divergence register `Tests/Ix/IxVM/Divergences.lean` replaces both
  `MustReject.knownDivergences` (`Tests/Ix/IxVM/MustReject.lean:169-177`) and the prose list at
  `docs/claims.md:165-171`. The docs then cite the register.

**v1 (S1).** For every case of every `Tests/Ix/IxVM` suite:
- execute both pinned artifacts through the existing harness host, `ixvm-proof test` in execution mode. The plumbing
  exists: `useIxvmC`, `programArtifact`, `programHost` (`Harness.lean:56-80, 515-530`). No proving;
- compare the accept bits;
- fail on any disagreement not in the register.

**v2 (S2).**
- A Frames → `ClaimWitness` IO-buffer converter (the channel map in R12 §C), so every `Fixtures.lean` frame also runs on
  IxVM-A.
- Native `IxCCAiur.IxVM.verify` in a `lean_exe` for IxVM-C.
- The D1b §E positive builder `verifyParamsOfEnv`.
- The R12 §C.3 mutation pass on each honest model-advice case.

**Register at start:**
- D-1 to D-9 from R12 §C;
- D-10 (`aliasIdentity`, agree: both accept).

| Step | Register effect |
|---|---|
| S5 | Moves D-10 to "C rejects" |
| S8 | Closes D-10, D-3, D-4 |
| S9-S11 | Close D-1 and D-6 (S11) |
| S9, with D-7 accepted as "both reject" | Shrinks D-5 and D-7 |

Every later step runs v1 and v2.

---

## 8. Capstones after convergence (question 8)

**Single leaf (P2).** Every kind, every claim shape. Hypotheses: **2** (`hΩ`, `hV`).

```lean
theorem verify_leaf_fidelity
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d : DigestWords}
    (hV : IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) :
    RunHashedCollision p ∨
    ∃ (c : KernelClaim) (rt : WRoleTable) (st : LoadedEnv) (steps : List LeafStep)
      (res : FinalEnv .anon × Env .anon),
      blake3PureWords p.claim = d ∧
      parseKernelClaim p.claim = some c ∧          -- executed dispatch in verifyClaimStore
      prepareLeaf p.index c = some (rt, st, steps) ∧
      runInterleavedWith rt st steps = some res ∧
      LeafMeaning.{u} hΩ p.index c rt res.2
```

`LeafMeaning` is defined once. `pub X := ⟨X.consts.filter (¬ ·.name.isAux)⟩`.

```lean
def LeafMeaning (hΩ) (ix : StoreIndex) (c : KernelClaim) (rt : WRoleTable) (X : Env .anon) : Prop :=
  ∀ X₀ : Env .anon,
    (∀ a ∈ c.assumed, PlainAt ix rt X₀ a) → Nonempty (Model (VSet hΩ) X₀) →
    ∃ X₁, X₀ ⊑ X₁ ∧ Nonempty (Model (VSet hΩ) (pub X₁)) ∧ Consistent (pub X₁) ∧
      (∀ a ∈ c.subjects, PlainAt ix rt X₁ a) ∧
      (c.kind = .checkEnv → ∀ a ∈ c.subjects, RefsIn ix a (c.subjects ∪ c.assumed ∪ roleKeys rt))

def PlainAt (ix) (rt) (X : Env .anon) (a : DigestWords) : Prop :=
  ∃ bs, ix.readConst a = some bs ∧ blake3PureWords bs = a ∧
    ∀ k ∈ keysOf rt a bs, ∃ ci, X.find? k = some ci ∧
      eraseHint ci = eraseHint (installedForm X (readDecl rt a bs) k)
```

`installedForm` is the kernel's own annotated install of the plain reading. Its only departures from the bytes are:
- the ζ annotation (existing);
- the modeled `.proj` elaboration below;
- `eraseHint` (D1b §D).

**Why this is shorter than D1b §C.3 (5 hypotheses) and D5:**
- `hD` is derived, because `verify` compares the digest (PV:131-134).
- `hKind` is gone: `LeafMeaning` is indexed by kind.
- `hSC` is gone: one driver and the relative clause cover `asm ≠ none`. For `asm = none`, `X₀` is the basis
  environment.
- No `ReachLoaded`, `reachEnv` or `claimRoots`: `pub` is a key filter, because every public key holds a plain reading
  (§1).
- No `ProjRewriteOf` disjunct (S11).
- `p.advice = []` is gone from the CheckEnv corollary.
- `ShardedLeafContract` leaves `IxVMCompiledConclusion` (`CC:173`).

**Aggregate (P5).** D5 §3 unchanged in shape. Hypotheses: **1** (`hV`), plus the named STARK and BLAKE3 disjuncts.

```lean
theorem verify_aggregate_sound
    (hV : FormalAggregate.verifyAccepts pinnedAggrKey pinnedAllowed proofBytes claimBytes = true) :
    StarkBreak proofBytes ∨ Blake3Collision (hashedOf proofBytes claimBytes) ∨
    AggrClaimMeaning (parseClaim claimBytes)
```

`AggrClaimMeaning` is `LeafMeaning` lifted to the root. It is the fold over `TreeSummary.leaves`:
- `asm = some T` keeps the relative ∀-X₀ form;
- validator 4 adds `BindingHolds`.

Gone, relative to D5:
- the per-kind builder premises (one builder);
- `PartitionChannelConsistent` (§1);
- `PartitionCanonicalPreAnnot` (one builder; no `valR`);
- `primValid` (S6).

**The one intended difference from the literal bytes** (D6 §2.4). Stated as a theorem and registered in
`docs/claims.md`:

```lean
theorem annotate_proj_modeled {env T i e us ps cvp nP} (hT : ModeledEligible env T)
    (hfn : env.find? (projFnName T i) = some (.recInfo cvp nP nP [_]))
    (he : inferWhnf env e = .ok (mkAppN (.const T us) ps)) :
    annotate env (.proj T i e) = .ok (mkAppN (.const (projFnName T i) us) (ps ++ [annotate! env e]))
```

- The type of `projFnName T i` is `projFnTy` computed from the public constructor (S9).
- Typing, `proj (mk …) ⇝ aᵢ` and congruence agree with Lean's `infer_proj`, `reduce_proj_core` and
  `is_def_eq_proj`.
- Modeled members get no eta. Lean gives no eta to recursive members; non-recursive mutual members lose it
  (completeness only).

---

## 9. The plan

Step tags:
- **[C]** changes the `ixvm-c` circuit;
- **[A]** changes the `ixvm-a` circuit;
- **[K]** changes IxCK files in IxCC's pinned closure (rotate `IxCC/docs/trusted-externs.json` in the same step,
  AGENTS §5);
- **[P]** proof/test only.

The [C] steps land on one integration branch, with the `ixvm-c` pin gate red until S15's single re-pin, as AGENTS §2
permits ("rotates its pins or leaves the gate red"). Each step also runs:
- `lake -d IxCCAiur build IxCCAiur.IxVM.Fixtures` and the gate (`lake exe ixvm-backend-diff`, `ixvm-c-positive`);
- `-DwarningAsError=true` on changed files;
- `Scripts/KernelReplay.lean --worker` on changed theorem modules.

### Phase A: gates and pure deletions

**S0 [P], under way.** Delete the `*Circuit`/`*Pure` twins (I5: 197 definitions) and re-point the fixtures.
- Commit it with the `aliasIdentity` control as accepted (`Fixtures.lean:258-272`).
- Builds: `lake -d IxCCAiur build IxCCAiur.IxVM.Fixtures IxCCAiur.IxVM.Soundness`.
- Check that the closure manifest (`Tests/Fixtures/ixvm-c-closure-manifest.txt`) is unchanged.

**S1 [P]. Differential gate v1 and register.**
- Files: new `Tests/Ix/IxVM/BackendDiff.lean`, `Tests/Ix/IxVM/Divergences.lean`; a root `lakefile.lean` target.
- Delete `MustReject.knownDivergences`; replace `docs/claims.md:165-171` with a reference to the register.
- Positive control: every agreeing suite case. Negative: a deliberately unregistered divergence fails the gate.
- Build: `lake build ixvm-backend-diff`. Run: execution only, solo.
- Depends on: S0.

**S2 [P]. Gate v2, positive end-to-end fixture, mutation pass.**
- New `Tests/Ix/IxVM/ParamsOfEnv.lean` (D1b §E, about 60 lines) and a `lean_exe ixvm-c-positive`.
- Subjects: `PTree` (`List`-nested), `PRose` (`Array`), `PEv`/`POd`, `PNest`, plus users of `Bool` and `Ordering`.
- Converter: Frames → `ClaimWitness`.
- Expected today: accept on both backends. Every mutation: both reject, or a register entry.
- This is the completeness baseline that settles Q-S4, Q-S5, Q-S7 and Q-S9, and the M1 timing harness.
- Depends on: S1.

**S3 [P]. Delete unused proof scaffolding.**
- `IxVM/RouteAgree.lean` (untracked, 322 lines).
- Any `AdviceIsolation.lean` remnant (I2's module; absent from the tree listing, so confirm).
- No theorem consumer, so no capstone change.
- Build: `lake -d IxCCAiur build IxCCAiur`.

### Phase B: executed changes that remove prover freedom

**S4 [C]. Public readings are channel-7-free (§1); advice closure unconditional (§5).**
- Touch:
  - IW:4437-4445 (delete `keyOfAddrWith`), IW:4974-4996 and 5373-5444 (split into `wSingletonToDeclPre`, plain, and
    `wModelToDecl`);
  - `CV@HEAD:2987-3008, 3100-3130, 4063-4255, 4412-4429, 4659-4740, 4768-4777, 6140, 7793-7862, 8134`;
  - PV:436, 902-970.
- Delete:
  - `keyOfAddrWith`, `buildRefKeysTreeWith`, and the `modelKeys` arguments of the public converters;
  - `remapLargeElimLevel`, `mapWUnivsRec`;
  - the `checkOwnedPreSlotsAt` remap copy;
  - `modelSlotsValid` and its loops;
  - `noRoleBoundInModelKeys`;
  - the `asmSet`-empty branches.
- Theorems:
  - `keyOfAddr_not_aux`;
  - `readDecl_indep_advice` (the public reading does not depend on `st.modelKeys`; `rfl` after the change);
  - repair `DeclMatchesSingleton`/`DeclFromLoaded` (`VerifySemantics.lean:4390-4451, 3600-3611`) by dropping `mk`.
- Fixtures:
  - adversarial: the C1 replay (slot = public two-universe `D`; a subject using `D.{0,1}`) → `verify = 0`;
  - the mutation "slot = loaded non-advice record" no longer changes any verdict;
  - honest: S2 positive.
- Build: `lake -d IxCCAiur build IxCCAiur.IxVM.Fixtures IxCCAiur.IxVM.VerifySemantics IxCCAiur.IxVM.ConsistencyCorollary`.
- Blocked by Q-S4. Depends on: S2.

**S5 [C]. Strict CheckEnv containment (§5a).**
- Touch: PV:1000-1104 (delete), PV:1407-1505 (`strictOwned` becomes derived from kind), PV:1834-1917.
- Flip `Fixtures.lean:272` to `!acceptsCheckEnv`.
- Theorem: `prepareCheckEnvStore_closed` (accept → `RefsIn` for every leaf).
- Fixtures: adversarial = `unownedDepStore`; honest = `checkEnvStore` and an Init slice root from `envCanonicalTree`.
- Register: D-10 becomes "C rejects, A accepts" until S8.
- Blocked by Q-S5 and the closure scan. Depends on: S4.

**S6 [C]. Disable non-Nat natives (§4).**
- Touch `CV@WT:5768` (`validatorAllowsNativePrims`), `CV@HEAD:8386-8431`, `runInterleavedWith`'s parameter, and
  `CS:33-39, 379-440`.
- Delete: `primEnableForPlan`, `primDisableBySteps`, `PrimEnableValidND` uses, `primValid`.
- Fixtures:
  - adversarial: a validator-4 leaf whose accept relied on native String/Int (now kernel-reduced; same verdict or
    reject);
  - honest: `AggrBindingReuse` `id`/`Nat.add_zero` shards.
- Gated by M1. Depends on: S2.

**S7 [C][K]. One classifier (§2).**
- Touch FC:506-516; the `blockIsModeled` gate in `loadModelAdviceStore` (≥ 2-recursor rule); `CV@HEAD:4257-4305, 7974`.
- Delete: the model-presence route, the prior-models family, `collectModeledTypeKeysLoop`.
- IxCK proof: `checkDeclTrieFinal_step`'s modeled case (`IxCK/Kernel/Verify/FinalCheck.lean:1910`) becomes one
  `match` (about −30 lines).
- New lemma: `builder_route_agree`.
- Fixtures:
  - adversarial: C1's `(fun _ => T) (Option T)` with a one-recursor `recBlock` → reject;
  - I4's `S` with `S._model` advice: the environment equals the native one;
  - honest: the S2 nested and mutual cases, and a native structure with no advice.
- Build: `lake build IxCK.Kernel.Verify.FinalCheck`, then `lake -d IxCCAiur build IxCCAiur.IxVM.Fixtures`; rotate the
  IxCC ledger.
- Blocked by Q-S7. Depends on: S4.

**S8 [A]. IxVM-A convergence (§6, §5a).**
- Touch:
  - KC:486-490 (unconditional `assert_not_block_ref`);
  - KC:801-806 (`walk_leaves_owned`/`walk_leaves_transitive` → `env_walk_leaves` with `strict = 1` when
    `asm = None`);
  - B2 and B3 refusals in `assert_claimable`/`check_const`.
- Theorems: `NoBlockAssumedRefWalked` (SB), derived from the walk; the `circuitSound` refinement repaired for the
  changed functions.
- Fixtures: a dead sharing reference to an assumed `muts` → reject; the `aliasIdentity` analogue → reject; S2 honest.
- Rotate the `ixvm-a` pin and its `allowed` blob.
- Build: the IxVM-A refinement module of the touched functions only (ask before the full `IxVM_A_Refinement`).
- Register: closes D-10, D-3, D-4.

**S9 [C]. Delete recursor synthesis (§5).**
- Touch `CV@HEAD:3326-3400` (`CV@WT:2733`), the call sites in `convertMutsIndBlock`, and the producer
  `Ix/IxVM/ClaimHarness.lean` `closureFrom`.
- Fixtures: a block with no recursor record → reject (both backends); honest S2.
- Blocked by Q-S9. Depends on: S7.

**S10 [K][C]. D6 step 2, split in two sessions.**
- S10a: reference `checkModeled` per D6 §2.2:
  - `projFnTy` from the constructor, extended `fwd`, caps `{}`, every eligible member must have its projection models;
  - Cached `checkIndDeclSF`/`checkProjFnS`;
  - `consProjFn` and `ProjPhase` (D6 §4.1 rows 1-3; about 300-450 lines);
  - delete `indBlockCaps`, `checkEtaThm`, `checkUnitThm`, `ctorResidualOk`, `checkProjTy`, `projBack`.
- S10b: `checkModeledFO` gets the projection phase; delete `checkModeledFast`; restate
  `checkModeledFO_eq : checkModeledFO env block = checkModeled .verified (fastOpsSilent …) env block`;
  port `ProjFnsRunJ` into `DeclIndRunJ` (D6: 600-1200 lines).
- Fixtures:
  - adversarial: I4 `proj_0 : S_m → S_m` → reject; an eligible member missing `proj_i` → reject;
  - honest: I4 honest variants; a `DiseqCnstr`-style mutual member.
- Producers: `InModel/Mutual.lean:543-586` and `Nested.lean` emit `proj_i` at `fwd(projFnTy …)` for every eligible
  member.
- Depends on: S7.

**S11 [K][C]. D6 step 3, then step 4.**
- Annotation elaboration (D6 §2.4) in each core copy, with `annotate_proj_modeled`.
- Then delete:
  - `Frontend/ProjRec.lean` and `Reader.lean:1432-1437, 1723, 1812`;
  - the `ClaimVerify` rewrite family (`CV@HEAD:6185-6860`, `CV@WT:4873`; call sites `CV@HEAD:8137-8155, 8869-8887`);
  - `modelRecBlocks`' rewrite use;
  - the `valR` disjuncts (`VerifySemantics.lean:4442-4451`, `MutualMemberSemantics.lean:233-272, 405`);
  - `InModelProjRec`, `CtxAgreeProj`.
- Fixtures:
  - adversarial: R11 §6 `t := rfl` → reject; `.proj` on a Prop nested structure → reject;
  - honest: nested `S` with unrewritten `S.n`, and `(S.mk n xs).n = n := rfl`.
- Register: closes D-1 and D-6.
- Probably two sessions (annotation; deletion plus repair). Depends on: S10.

**S12 [C]. One builder, one owned/assumed rule, no promotion (§3).**
- Touch:
  - `CV@WT:5529` (`buildDeclsFromLoaded`), `6468` (`stepAssumedAt`), `6563` (`buildOwnedDeclsAt`),
    `5422` (`checkOwnedPreSlotsAt`);
  - `CV@HEAD:8433-9235`; PV:1684-1730, 1910-1917.
- Delete the twin builders, `buildAssumed*Cis`, promotion and the second pre-slot check (net deletion of roughly
  1.5k executed lines).
- Theorem: `leafSteps_assumed_eq_owned : step.assumed d ∈ leafSteps … → d = readDecl rt st a` (`rfl`).
- Repair `ConditionalSound` (`CS:3144` premises discharged by `rfl`).
- Fixtures:
  - D5 §6 item 5 (owner/assumer divergence: now impossible);
  - an owned constructor projection of an assumed block → the block is checked;
  - honest D5 §6 items 7-8 (inductive variant).
- Depends on: S11, S6.

**S13 [C]. One driver.**
- `verify` routes self-contained claims through `runInterleavedWith` with an empty frontier; `runCertifiedKernelTrie`
  (`CV@WT:6900`) leaves `verify`.
- Proof: re-derive `IxVMKernelConclusion` (`IxVMCertChain.lean:1601-1630`) from
  `runInterleavedWith_conditional_sound` (`CS:1075`) at `X₀ = basis` (1-2k lines; split if needed).
- Fixtures: the full `Fixtures.lean` and gate v1/v2 unchanged.
- Depends on: S12.

**S14 [P]. Hint-blind meaning (D1b §D).**
- `eraseHint`, a hint-blind `canonCoherent`, and the residual audit of `ConstCoherent` consumers.
- Deletes `LoadedChannelsAgree.1` and `hHintEq` (`PG:15341, 15438-15445`).

**S15 [C]. Single re-pin.**
- `tools/ixvm-c.pin.json`, `ClosureManifest.lean`, `tools/formal-aiur.keys` (`ixvm-c`, `ixvm-c-pin`), the `allowed`
  blobs of `aggregation-c`.
- Run the claim and binder check (AGENTS §5).
- Ask before the circuit compile.

### Phase C: proofs and capstones

**P1 [P]. Relative leaf theorem (D5 (c)).**
- Remove the `ShardedLeafContract` antecedent from `IxVMCompiledConclusion` (`CC:173-190`).
- Delete `ShardedStepsSound`'s assumed-model premise (`CS:4552, 4596`).
- Open question Q-P1 (D5 §7.3): IxCK weakening along `installIdempSpec`.

**P2 [P]. `verify_leaf_fidelity` and `LeafMeaning` (§8).**
- The old `*_no_False_*` corollaries become one-line consequences, or are dropped from the roots.
- Add a non-vacuity witness on the S2 positive fixture (`Scripts/CheckNonVacuityWitnesses.lean`).

**P3 [P]. D5 steps 1-3:**
- `aggrDerivation_sound'` without `WellFounded`;
- `discharge_choice_refines` for `AGG:448`;
- `extract_tree_rooted_rel`.

**P4 [P]. Closed link theorems** `ixAggrLinked` and `innerAggrKeyBound_pinned` (D5 (f)).

**P5 [P]. `verify_aggregate_sound`** as one fold over `TreeSummary.leaves`.

**P6 [P]. Delete** D5 §3's list:
- `TopoShardOrdered*`, `PartitionDagClosed`, `PartitionChannelConsistent`, `PartitionCanonicalPreAnnot`;
- the move1 family, `PcdTreeClosedPartition`, the failure events at `CIA:3614, 3734, 3834`;
- the sharded capstone family.

Update `ClaimPolicy.lean:448-495, 615` theorem lines.

**P7 [P]. Fidelity of the modeled install.** D6 §2.3 `checkModeled_added_bytes_determined` (installs independent of
advice), consumed by P2's inductive clause.

**P8 [P]. IxVM-A.**
- `block_is_modeled` refinement to §2's predicate;
- the D6 eligibility equality;
- `ClosedShardPartition` from P3's extraction;
- the sharded capstone without `NoBlockAssumedRef` (Q-P8).

**P9 [P]. Docs.**
- `docs/claims.md`: the modeled `.proj` elaboration, strict CheckEnv, a link to the register;
- regenerate `docs/claim-binders.md`;
- CLI coverage counts (M3).

### Counts

- 15 build steps (S0-S15, with S10 and S11 likely two sessions each) and 9 proof steps.
- Change `ixvm-c`: S4, S5, S6, S7, S9, S10, S11, S12, S13, re-pinned once at S15.
- Change `ixvm-a`: S8.
- Change IxCK (IxCC ledger): S7, S10, S11.

---

## 10. Hypotheses and advice freedoms in IxVM-C, and where each goes

| Hypothesis or freedom | Removed by |
|---|---|
| Channel-7 slot addresses rename public keys (`modelKeys`, `keyOfAddrWith`) | S4 |
| `remapLarge` on a non-slot, and C1's level collapse | S4 (model readings only, exact-count guard) |
| Second remap copy (`checkOwnedPreSlotsAt`) | S4 |
| `ModelKeysOnlyAux`, `ModelAdviceRemapsAddr`, the `mk` carve-outs in `DeclMatchesSingleton`/`DeclFromLoaded` | S4, P2 |
| Advice closure checked only when `asm ≠ ∅` | S4 |
| Non-closed CheckEnv root (`strictOwned = false`) | S5 (C), S8 (A) |
| `PrimEnableValidND` / `primValid` | S6 |
| Route chosen by model presence (FC:512) | S7 |
| Two route decisions plus prior-models agreement | S7 |
| Single-recursor `recBlock` for a nested block | S7 |
| `recBlock` choice otherwise | Ledger: advice validated by the IxCK recursor and iota checks (R10 §5) |
| Synthesized recursors | S9 |
| Projection-function type from the model (`pty`) | S10 |
| eta/unitlike caps from model theorems | S10 |
| Projection-rewrite on/off (`ℓ` artifact, load order) and the `valR`/`valE` disjunct | S11 |
| Assumed caps re-derived by a twin builder; owner/assumer decl divergence | S12 |
| Promotion loop (fuel 8) | S12 |
| `PartitionCanonicalPreAnnot` | S12, P6 |
| Two kernel drivers | S13 |
| Reducibility hints (channel 3) | S14 (erased from meaning). Ledger: performance-only advice |
| `PartitionChannelConsistent` | S4 + S14, deleted in P6 |
| `ShardedLeafContract` | P1 |
| `hD`, `hKind`, `hSC`, `hPOk`, `p.advice = []`, the 10-hypothesis no-False corollaries | P2 |
| `TopoShardOrdered`, `PartitionDagClosed`, `hPart`, `hDag`, `WellFounded Dep` | P3, P5 |
| `linkA`, `InnerAggrKeyBound` | P4 |
| `Store.absent` (prover may omit assumed records) | Ledger: completeness-only advice. Candidate deletion after M1-style data |
| Model witnesses (kinds 0-3) | Ledger: checked by `verifyModelWitnessesStore`; feeds aux-key comparisons only |
| BLAKE3 collision | Named disjunct (`RunHashedCollision`, `Blake3Collision`) |
| STARK soundness | Named disjunct (`StarkBreak`) |
| Aiur `ptr_eq` may return 0 | Ledger: Aiur semantics, sound-direction use |
| Compiled-link hypotheses `hFrontDrv`, `hLinkDrv`, `hStrict`, `hBind`, `hRunTrans` | Ledger: D4's scope, not this plan |
| IxVM-A `NoBlockAssumedRef` | S8, P8 |
| IxVM-A `ClosedShardPartition` | P8 (P3's extraction) |

**Biggest risk.** S13 and P2: moving the self-contained chain (`IxVMKernelConclusion`, about 108k lines of IxVM proofs
built on `runCertifiedKernelTrie`) onto the interleaved driver.
- The executed change is small; the proof migration is the largest single cost.
- Next in line is S4's completeness (Q-S4). The S2 fixture settles it before any proof work.
