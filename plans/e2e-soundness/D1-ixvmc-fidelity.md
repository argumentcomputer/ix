# D1: IxVM-C claim-verifier fidelity (channel 7 and friends)

Tree: `/home/sam/repos/ix.e2e-soundness` @ `05f10abcd` (`sb/e2e-soundness`, includes C1 fix `1f109ec44`).
Paths below are relative to `IxCCAiur/IxCCAiur/IxVM/` unless they start with a top-level directory. `≈` marks a line I located by grep and did not re-read.

The recommendation has five parts:

1. **One new executed check, `adviceIsolated`.** It runs in `prepareCheck{,Env}Store`. Every loaded record outside the advice set refers only to records outside it, and seeds and assumed addresses are outside it. This makes channel 7 provably invisible to every non-advice record, so `DeclMatchesSingleton` can use plain conversion. Fidelity then follows the IxVM-A `claimedEnv` pattern, and no key-renaming proof is needed.
2. **Channel 3 becomes irrelevant by proof.** `canonCoherent` is changed to erase definition hints.
3. **The route choice becomes a proved agreement lemma**, with no executed change.
4. **The partition theorems are restated over claimed (non-aux) constants**, so leaf-private model declarations stop colliding in the glued environment.

---

## 1. Current state (05f10abcd)

### 1.1 Channel 7 (`modelKeys`) path

- **Advice loading.** `loadModelAdviceStore` (`PureVerify.lean:831-973`) parses `s.readAdvice blockAddr`, which is unauthenticated, and then:
  - checks witnesses (`verifyModelWitnessesStore`, l.909);
  - checks advice closure only when `asmSet ≠ ∅` (l.919-930);
  - runs `modelSlotsValid` (l.948, added by C1): slots ∈ `pHead.advice`, ∉ `asmSet`, ≠ `blockAddr`/`recBlock`;
  - runs the duplicate-rejecting `insert*Models` (`ClaimVerify.lean ≈4063-4180`);
  - sets `adviceSet ∪= pHead.advice` and `modelKeys := mk4` (l.963-972).
- **Key choice.** `keyOfAddrWith rt mk a` (`IxonWire.lean:4441`) returns `mk[a].key` if present, else `keyOfAddr rt a`. `keyOfAddr` never returns an aux key (`VerifySemantics.lean:1494`).
- **Conversion.**
  - `buildRefKeysTreeWith rt mk refs` (`IxonWire.lean:4489`) keys **every** ref through `keyOfAddrWith`.
  - `wSingletonToDeclPreWith rt mk addr c` (`IxonWire.lean ≈5371-5460`) applies the large remap only when `d.lvls = indLvls+1` (with `lps = indLvls :: range indLvls`). It rejects `.opaq/.axio/.quot` that carry a model key (C1).
- **Declaration building.** `buildDeclsFromLoaded` (host, `ClaimVerify.lean`) converts every loaded singleton with `st.modelKeys`. It also enforces `allModeledBlocksHavePriorModels` and `indDeclHasPriorModelsInTrie` (C1).
- **Seed check.** `seedsStored rt … st trie seeds` (`ClaimVerify.lean ≈12049`) looks seeds up at plain `keyOfAddr`.
- **What is missing.** No executed check stops a **non-advice** record (a user constant, a seed's dependency, an assumed defn) from naming a slot address in `c.refs`. Such a reference is converted to `auxKey … .model`. This is how C1's `S` followed `D` to the aux key. Post-fix, the remap is an α-renaming, but the reference is still to an advice-chosen declaration under a renamed key. No theorem relates this to the plain reading.

### 1.2 Theorems and their carve-outs

- **`DeclMatchesSingleton`** (`VerifySemantics.lean:4390-4399`):
  - `addrModelLookup mk addr = none`;
  - conversion `wSingletonToDeclPreWith rt mk …`, i.e. refs keyed through `mk`;
  - a projection-defn disjunct (`valR` in place of `valE`).
  - The first conjunct is free at seeds, which are plain. The real carve-out is `With mk` on refs.
- **Consumers:**
  - `singleton_keptIn_of_origin` (VerifySemantics `:4575`);
  - `declMatchesSingleton_type_annot` (`:4710`) and `declMatchesSingleton_defn_annot` (`:4785`);
  - use at `:6029`;
  - `singleton_keptIn_of_origin_runHashed` (AxiomsTreeSemantics `:1640/1652`), used at `:1793` and `:2339-2342`;
  - the block-member counterpart (`MutualMemberSemantics.lean:1223`, `:1295`).
- **Single-leaf capstones** (`ConsistencyCorollary.lean:166, 225`, `…_axiomsTree_sound_VSet` `:1485`).
  - Their conclusions are a 3-way run-hashed collision, or `EnvModelT .verified env ∧ Consistent ∧ SeedStoredInEnv ∧ ∀ ci ∈ env, ConstOriginInLoaded rt st ci`.
  - `ConstOriginInLoaded` (`:4383`) goes through `DeclFromLoaded` (`:3548`), which uses `wSingletonToDeclPreWith rt st.modelKeys`.
  - So `env` is the **advice-renamed** environment. Nothing says that the seed's type, read plainly from its bytes and its dependencies' bytes, is inhabited.
- **`IndBlockMemberOrigin`** (`:3533`) explicitly allows `keyOfAddrWith` names.
- **What exists for a renaming proof (option A, not recommended):**
  - `modelKeys_keyOfAddrWith_eq_keyOfAddr` (`:1499`), `ModelKeysOnlyAux` (`:1065`), `keyOfAddr_inj_of_authRoleTable` (`:1722`).
  - No injectivity lemma for `keyOfAddrWith`.
  - IxCK `Verify/Rename/*` is `Key.map` (id→id only), so it cannot express id→aux.
  - `Key.subst` / `ValueModel.substPullback` (`Ix/LeanIngress/Collapse.lean:66`, `Ix/Cert/Quotient.lean:391-578`) has exactly the needed id→key shape. It is specialised to `.source` mode and stops at `ValueModel`; `LawModel.Rel` is "future work".
  - Level-α is covered by `DenotesO.instantiateLevelParams` (`IxCK/Kernel/Model/Open/Levels.lean:134`) and `Rules.LvRen` (`IxCK/Kernel/Model/LevelRen.lean`). Only glue would be needed for the `indLvls :: range indLvls` permutation.

### 1.3 Partition (`PartitionGlue.lean`)

- **`LoadedChannelsAgree`** (`:14936`): `hintTag` and `addrModelLookup` agree on shared loaded addresses.
- **`PartitionChannelConsistent`** (`:14948`) requires this for binding↔leaf and leaf↔leaf.
- **`PartitionCanonicalPreAnnot`** (`:15283`) requires `addrModelLookup st.modelKeys addr = none` at every non-basis assumed defn step (`:15308`). It also requires its slot conversion keyed by `buildRefKeysTreeWith rtB st.modelKeys` (`:15318`).
- **`crossEnvKernelEvalAgree_of_canonical`** (`:15340`) uses `hChan` through `buildRefKeysTreeWithAux_congr` (`:15107`) and through hint equality.
- **`gluePartition_move1_VSet_canonical`** (`:16904`) takes `hΩ hPart hChan hDag hCanon`. It concludes a model of `X_final` plus per-leaf facts about the `wSingletonToDeclPreWith rtB (leafSts j).modelKeys` decl, i.e. the renamed one again.
- **`ConstCoherent`** (`IxCK/Kernel/Model/PartitionCoherence.lean:2807`) is equality of `canonCoherent`. That erases theorem values and non-Prop projection guards, but **not** definition hints. `unfoldDefinition_hint_irrel` (`:3032`) already exists.
- **Prim seam.** `ConditionalSound.lean:33-39`: IxCK `CoreFast/CoreFinal/CoreFastThmBlind` require `PrimEnableValidND ctx.prim envLeaf` on the leaf env, not on the glued `X`.

### 1.4 Route choice

- **Verifier.** It consumes a payload iff `blockIsModeled` (`ClaimVerify.lean ≈3477-3640`, a syntactic scan).
- **Kernel.**
  - `FinalCheck.lean:509-515` picks `checkModeledFO` iff `indexedFind? trie (auxKey T .model)` is some.
  - The `.defnDecl` branch (`:411`) puts no restriction on aux names.
  - `NativeFast.lean:1339-1393` whnf-normalises field domains before positivity.
- **Post-C1.** `allModeledBlocksHavePriorModels` gives one direction: consumed implies the model is installed, which implies the modeled route.

### 1.5 Re-pin status

- `tools/ixvm-c.pin.json` and `IxCCAiur/ClosureManifest.lean` were last touched in `c0ae81602` / `7766d13f4`, which are **before** `1f109ec44`.
- `1f109ec44` changed `PureVerify.verify`'s closure (`PureVerify.lean:948`, host `buildDeclsFromLoaded`, `IxonWire`). The compiled IxVM-C is `IxCCAiur.IxVM.verify` (`IxVMCertChain.lean:1609`).
- **So the committed ixvm-c pin is already stale.** Every change proposed here can ride the same re-pin.

---

## 2. Target statements

### 2.1 Plain reading and claimed environment (new, `VerifySemantics.lean`)

```lean
/-- Records the advice payloads introduced, and projections of advice blocks. -/
def InAdvice (st : LoadedEnv) (a : DigestWords) : Prop :=
  addrSetContains st.adviceSet a = true ∨
  ∃ lc, constTrieLookup st.consts a = some lc ∧ ownerInAdvice st.adviceSet lc.c.info = true

/-- Executed-check content (`adviceIsolatedB st seeds = true`). -/
structure AdviceIsolated (st : LoadedEnv) (seeds : List DigestWords) : Prop where
  refs   : ∀ a lc, constTrieLookup st.consts a = some lc → ¬ InAdvice st a →
             ∀ r ∈ lc.c.refs, ¬ InAdvice st r
  seeds  : ∀ s ∈ seeds, ¬ InAdvice st s
  assumed : ∀ a, addrSetContains st.assumedSet a = true → ¬ InAdvice st a

/-- The constants a run installs under a non-aux key, i.e. what the claim is about. -/
def claimedEnv (env : Env .anon) : Env .anon :=
  ⟨env.consts.filter fun ci => !IxVM.Consistency.isModelAux ci⟩   -- reuse Ix/IxVM_A/Consistency/Statement.lean:523

/-- `ci` is the plain reading of the bytes at `a`: no advice, no model keys. -/
def PlainReadingAt (rt : WRoleTable) (st : LoadedEnv) (a : DigestWords)
    (ci : ConstantInfo .anon) : Prop :=
  ∃ lc, constTrieLookup st.consts a = some lc ∧
    DeclMatchesSingleton rt st.blobs a lc.c ci        -- new, plain form (§2.2)
```

### 2.2 `DeclMatchesSingleton` (replacement)

```lean
def DeclMatchesSingleton (rt : WRoleTable) (blobs : BlobTrie)
    (addr : DigestWords) (c : WConstant) (ci : ConstantInfo .anon) : Prop :=
  ∃ (hintTag : Nat) (d₀ d : Declaration .anon) (pre1 : Bool),
    wSingletonToDeclPre rt addr c (hintOfTag hintTag) blobs = some (d₀, pre1) ∧
    (d = d₀ ∨ ∃ wd pTgt cv valE valR hint,
        c.info = .defn wd ∧ wProjDefnTarget? c wd = some pTgt ∧
        d₀ = .defnDecl cv valE hint ∧ d = .defnDecl cv valR hint ∧
        ProjRewriteSound rt blobs c wd pTgt valE valR) ∧
    StoredFromDecl d ci
```

- The `mk` parameter and the `addrModelLookup` conjunct are gone, and conversion is plain.
- `ProjRewriteSound` names the existing projection rewrite's definitional-equality fact. If none exists, it is an open item (§7). The `valR` disjunct is the other carve-out: the stored value is not the byte reading.

### 2.3 Single-leaf fidelity (new, `ConsistencyCorollary.lean`)

```lean
theorem verify_check_fidelity_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d : DigestWords}
    (hPOk : ParamsByteListOk p) (hSC : ClaimBytesSelfContained p.claim)
    (hKind : (parseClaimHeader p.claim).kind = .check ∨ (parseClaimHeader p.claim).kind = .checkEnv)
    (hV : verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1)
    (hD : blake3PureWords p.claim = d) :
    RunHashedCollision p ∨
    ∃ (rt : WRoleTable) (st : LoadedEnv) (seeds : List DigestWords) (env : Env .anon),
      ClaimRoleTable p rt ∧ ClaimSeeds p seeds ∧
      AdviceIsolated st seeds ∧
      @Nonempty (@Ix.Kernel.Model .anon Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) (claimedEnv env)) ∧
      Ix.Kernel.Consistent (claimedEnv env) ∧
      (∀ ci ∈ (claimedEnv env).consts,
        (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasisCI ci ∨ PublicInductiveFrom rt st ci ∨
        ∃ a, keyOfAddr rt a = ci.name ∧ PlainReadingAt rt st a ci) ∧
      ∀ s ∈ seeds, ∃ ci, (claimedEnv env).find? (keyOfAddr rt s) = some ci ∧
        (PinnedBasisCI ci ∨ PlainReadingAt rt st s ci)
```

- **What it means.** Every subject is found at its plain key in a model of an environment whose every non-aux constant is the plain reading of committed bytes (or a basis pin, projection table, or public inductive constant). The model's existence makes the subject's type inhabited in a model of exactly the plainly-read environment.
- **Inductive constants.** `PublicInductiveFrom` covers types, constructors, recursors and projection functions installed by native or modeled install. It requires their types to come from the block/recursor bytes under plain keys.
- **Model aux constants.** These are the only things advice decides, and they are not in `claimedEnv`.
- **Compositional variant.** The same statement with `hSC` replaced by the assumption-tree premises, and `claimedEnv env ⊇ assumed plain readings`.

### 2.4 Partition (restated)

```lean
theorem gluePartition_move1_VSet_claimed
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {pBind bindRef b shards}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hDag  : PartitionDagClosedClaimed pBind b shards) :   -- see §2.5; target: executed
    PartitionLoadedCollision pBind bindRef b shards ∨
    ∃ rtB stB … X_final leafSts leafSeeds leafRess,
      … ∧ Nonempty (Model V (claimedEnv X_final)) ∧ Consistent (claimedEnv X_final) ∧
      ∀ j, ShardPreparedAt … ∧ AdviceIsolated (leafSts j) (leafSeeds j) ∧
        ∀ a ∈ leafSeeds j, ∃ ci, (claimedEnv X_final).find? (keyOfAddr rtB a) = some ci ∧
          (PinnedBasisCI ci ∨ PlainReadingAt rtB (leafSts j) a ci)
```

- `hChan` is removed: ch7 by `AdviceIsolated`, ch3 by hint-blind `canonCoherent`.
- `hCanon`'s `modelKeys = none` clause is removed, derived from `AdviceIsolated.assumed`.
- `PartitionCanonicalPreAnnot`'s remaining F42/pre-annotation owner tie stays a hypothesis unless D-partition discharges it (§2.5).

### 2.5 Classification of remaining hypotheses

| Hypothesis | Where | Class | Action |
|---|---|---|---|
| `ParamsByteListOk` | `PartitionGlue.lean ≈140` | executed (decode), already in `IxVMKernelConclusion` (`IxVMCertChain.lean:1605-1608`) | none |
| `VerifiedPartition` | `:5994` | executed: each leaf `verify = 1`, `ShardClaimInScope` | none |
| `hΩ : OmegaUniverses` | — | ledger (set-theoretic) | list in `docs/claims.md` |
| `PartitionLoadedCollision` disjunct | `≈12800` | crypto ledger (BLAKE3) | none |
| `PartitionChannelConsistent` (ch3) | `:14948` | **removed (a)**: hint-blind `canonCoherent` | proof |
| `PartitionChannelConsistent` (ch7) | `:14948` | **removed (a), given executed `AdviceIsolated`** | proof + check |
| `PartitionCanonicalPreAnnot.modelKeys = none` | `:15308` | **removed**, from `AdviceIsolated.assumed` | proof + check |
| `PartitionCanonicalPreAnnot` (F42 / pre-annot owner tie, refs loaded in owner, `stOwn.blobs = st.blobs`) | `:15303-15340` | open prover-input obligation | `blobs` equality: replace with agreement on referenced blobs (content-addressed, so it follows from no-collision). Owner tie: needs aggregator-side ordering (D-partition). |
| `PartitionDagClosed` (freshness of owned keys vs earlier owners, assumed-step resolution, owner provenance) | `≈14960-15040` | open prover-input obligation | Freshness of **aux** keys becomes unnecessary under `claimedEnv` gluing (§4.4). Freshness of non-aux keys follows from no-collision plus `seedsStored`. Ordering and resolution need the join circuit to check `asms ⊆ earlier seeds` (as IxVM-A's `ClosedShardPartition.dagClosed`, `Ix/Cert/Aggr/IxVMAConditionalShardBridge.lean:157`). |
| `CrossEnvKernelEvalAgree` | `:15063` | discharged by `crossEnvKernelEvalAgree_of_canonical` given `hCanon` | keep the derivation, drop `hChan` from it |
| `ShardedLeafContract` / `InterleavedLeafCoherent` (`ConditionalSound.lean:1075, 4693, 5130`) | — | open prover-input obligation (abstract leaf contract) | out of D1 scope. Note: the contract is stated over `X`, which must become `claimedEnv X` for consistency with §2.4. |
| `PrimEnableValidND ctx.prim envLeaf` (`ConditionalSound.lean:33-39`) | IxCK `CoreFast/CoreFinal/CoreFastThmBlind` | open prover-input obligation for partial leaves with `prim ≠ none` | Generalise the three IxCK modules to take `PrimEnv X` separately from lookup env `envLeaf` (stated fix in the header). Interim: executed rejection of `prim ≠ none` on compositional leaves (`validatorAllowsNativePrims` gate), so the seam is vacuous. That interim fix changes the circuit. |

---

## 3. Executed-code changes

### E1. `adviceIsolatedB`

`adviceIsolatedB (st : LoadedEnv) (seeds : List DigestWords) : Bool` goes in `ClaimVerify.lean`, as a host function next to `modelSlotsValid`. It is called in `prepareCheckStore` and `prepareCheckEnvStore` right after `stOpt` resolves (`PureVerify.lean:1798` and the CheckEnv twin `≈1900`), before `buildDeclsFromLoaded` and before `.compositional`. It checks:

- **Refs:** a single pass over `st.order` ∪ loaded records: for each `lc` with `¬inAdvice lc.addr`, all `r ∈ lc.c.refs` have `¬inAdvice r`.
  - `inAdvice a := addrSetContains st.adviceSet a || ownerInAdvice st.adviceSet (lookup a).info`.
- **Seeds:** for all `s ∈ seeds`, `¬inAdvice s`.
- **Assumed:** `st.assumedSet ∩ adviceSet = ∅`, by a fold over `st.assumedSet`.

Notes:

- Use **all** `c.refs`, not used refs, because `buildRefKeysTreeWithAux_congr` (`PartitionGlue.lean:15107`) quantifies over the whole list.
- The same function goes in the `*Circuit` and `*Pure` twins (`ClaimVerify.lean ≈10204, ≈13356` callers) for the Lean twin.
- **Re-pin: changes the compiled IxVM-C circuit, hence its VK.** That means `tools/ixvm-c.pin.json`, `ClosureManifest.lean` (55-root closure hash), and every `FormalAiurKeys`/aggregation consumer of the ixvm-c pin (`Ix/Cli/FormalAggregate.lean:236-355` builds the `allowed` set from it).
- **EP1 ELF:** its bytes change only if they embed an outer VK that transitively commits the IxVM-C VK. Check `Ix/Cert/MultiStark/OuterCompiledPinned.lean`. The ELF pins the outer key only (H1 note), so the ELF re-pins only if the aggregation-c VK changes.
- **No change to the IxCK kernel.**

### E2 (optional, defence in depth). Route agreement as an executed check

- In `FinalCheck.lean:509-515`, pass `isModeledBlock : Bool` from `st.modelRecBlocks` and reject if it disagrees with `(indexedFind? trie (auxKey T .model)).isSome`.
- This changes IxCK FinalCheck, which is compiled into IxVM-C, so it alters circuit and VK.
- **Not recommended** given §4.3: the lemma suffices, and the C1 fix already forces one direction.

### E3 (interim, only if the PrimEnable generalisation is deferred)

- Reject `allowNativePrims` on compositional leaves.
- This alters the circuit, and is a completeness regression for leaves that need native prims.

### Coalescing

E1 (and E2/E3 if taken) should land **together with** the already-owed re-pin from `1f109ec44`. That gives one re-pin.

---

## 4. Proof plan

### 4.1 Plain = With on non-advice records (core lemma, ~250 lines)

```lean
theorem wSingletonToDeclPreWith_eq_plain_of_isolated
    (hIso : AdviceIsolated st seeds) (hSlot : ∀ a, addrModelLookup st.modelKeys a ≠ none → InAdvice st a)
    (hFind : constTrieLookup st.consts a = some lc) (hNA : ¬ InAdvice st a) :
    wSingletonToDeclPreWith rt st.modelKeys a lc.c hint st.blobs =
      wSingletonToDeclPre rt a lc.c hint st.blobs
```

- **`hSlot`:** a new invariant from `modelSlotsValid` (slots ∈ `pHead.advice`) and from `loadModelAdviceStore` setting `adviceSet ∪= pHead.advice` in the same step (`PureVerify.lean:966-967`). Thread it through `LoadedEnvInv` (`VerifySemantics.lean:1966`) as a new field `slotsInAdvice` (~150 lines across collector invariants).
- **Proof:**
  1. `unfold wSingletonToDeclPreWith`.
  2. The `hasModelKey` test is false by `hSlot`/`hNA`.
  3. Rewrite `buildRefKeysTreeWith` with `buildRefKeysTreeWithAux_congr` (make it non-`private`, and move it to VerifySemantics) using `hIso.refs` and `hSlot`.
  4. Finish with `buildRefKeysTreeAux_eq_with_empty`.
- **Risk:** any other use of `mk` inside `wSingletonToDeclPreWith` (e.g. a projection target lookup). Must be read end to end when implementing. If one exists, extend the congruence.

### 4.2 `DeclMatchesSingleton` consumers (mechanical, ~200 lines net)

- **`singleton_keptIn_of_origin` (`VerifySemantics.lean:4575`) and `_runHashed` (`AxiomsTreeSemantics.lean:1640`):**
  - add the premises `hIso` and `hSlot`;
  - from `DeclFromLoaded` (With form), rewrite with §4.1 at the seed address, which is non-advice by `hIso.seeds`;
  - the old `addrModelLookup = none` conjunct is no longer produced.
- **`declMatchesSingleton_type_annot` / `_defn_annot` (`:4710/:4785`):** drop `mk` and replace `wSingletonToDeclPreWith rt mk` with `wSingletonToDeclPre rt`. The bodies are unchanged: same case split, and `rfl` via `wSingletonToDeclPreWith_eq_plain_of_empty` (`:4704`).
- **Use sites** (`VerifySemantics.lean:6029`, `AxiomsTreeSemantics.lean:1793, 2339-2342`, the `MutualMemberSemantics.lean:1223/1295` block counterpart, and `ConsistencyCorollary` capstones): thread `hIso`/`hSlot`. These come from `verify = 1` via the executed check, with a `adviceIsolatedB_spec` lemma (~80 lines).
- **`gluePartition_move1_VSet_canonical`'s conclusion** (`PartitionGlue.lean:16904`), which mentions `(leafSts j).modelKeys`: rewrite to plain via §4.1.

### 4.3 Route-agreement lemma (Direction 4, ~300-500 lines, no executed change)

```lean
theorem route_agrees_on_accept
    (hBuild : buildDeclsFromLoaded rt H st = some (ds, ev, pre))
    (hRun : runCertifiedKernelTrie … ds … = some res)
    (hInv : LoadedEnvInv rt st) (hSlot : SlotsInAdvice st)
    (hMem : .indDecl block isUnsafe ∈ ds) (hT : block.head?.map (·.name) = some T)
    (trie : FinalTrie .anon) (hAt : KernelTrieBefore res (.indDecl block isUnsafe) trie) :
    ((indexedFind? trie 0 (auxKey T .model)).isSome = true) ↔
      ∃ bAddr r, IndDeclFromBlock rt st bAddr block ∧ addrDigestLookup st.modelRecBlocks bAddr = some r
```

- **(←)** is `allModeledBlocksHavePriorModels` plus `indDeclHasPriorModelsInTrie` (C1): extract their specs.
- **(→)** has two parts.
  - A constant at `auxKey T .model` is installed only by a singleton whose `keyOfAddrWith` is that key, because `keyOfAddr` is never aux (`:1494`) and IxCK installs no `.model` aux keys of its own. Only `.projInfo` uses aux (`projTableName`), which is a different aux tag.
  - That singleton's address has a `modelKeys` entry with `key = auxKey T .model`. By the `insertSimpleModels` spec, `T = typeKeys[i]` for the block whose payload was consumed. Distinct blocks have distinct `typeKeys` unless there is a BLAKE3 collision on the `iPrj` address. So it is that block, and `modelRecBlocks` contains it (`PureVerify.lean:969`).
- The lemma gives "single decision" as a theorem. Soundness does not need it once §2.3 holds, since both routes are sound in IxCK. It is defence in depth and documents why the whnf/syntactic scan mismatch (`NativeFast.lean:1339`) is harmless.

### 4.4 Fidelity theorem assembly (~800-1200 lines)

- **Model of `claimedEnv env`:** from `EnvModelT .verified env` via `Model.restrict` (`IxCK/Kernel/Model/Restrict.lean`). This copies `Ix/IxVM_A/Consistency/Restrict.lean` (`KeptKey`, `claimedEnv_find?`, `claimedEnv_findProj?`, `storedClosed_claimedEnv`), which is already generic over `Env .anon`: **import, don't copy**.
- **Obligation `RefsIn KeptKey`** for every claimed constant's type and value:
  - **Singletons:** a plain reading (§4.1) has only `keyOfAddr` keys, which are non-aux (`:1494`). Lemma `wSingletonToDeclPre_refsNonAux` (~150 lines over the converter; mirror `exprNonAuxB_eq_true_iff`, `IxVM_A_Refinement/Decl/DeclsGlue.lean:95`).
  - **Native inductive installs:** plain by the same lemma.
  - **Modeled install public constants** (`IxCK/Kernel/Inductives/Modeled.lean`):
    - types and constructors are the block's plain reading (`checkMemberVal` requires `cvA.type.renameConsts f == cvm.type`, with `cvA` from bytes);
    - recursor types come from recursor bytes;
    - **projection functions** are built as `mty.renameConsts (projBack …)` (`checkProjFn`). They need a lemma that `projBack`'s range covers every model key reachable from `mty`. Otherwise they need an executed `exprNonAuxB` check on the built type, which is an IxCK change and a circuit change.
    - **Hard part #1.** Estimate 300-600 lines if provable from `checkProjFn`'s existing comparison of `mty` against the public constructor's field types.
- **`Consistent (claimedEnv env)`:** immediate (a filter of a consistent env).
- **Seed clause:** `SeedStoredInEnv` (`:2781`, plain keys) plus `claimedEnv_find?` at a non-aux key, plus §4.2.

### 4.5 Channel 3: hint-blind coherence (~300-800 lines, IxCK proof-only)

- Redefine `canonCoherent` (`PartitionCoherence.lean`) to also map `.defnInfo cv v h` to `.defnInfo cv v .opaque` (a fixed hint).
- Re-prove the users of `ConstCoherent`. Defn cases go through `unfoldDefinition_hint_irrel` (`:3032`). The `Rules`/`Denotes` layer is hint-free.
- **Hard part #2.** Any lemma relating **kernel runs** across envs (as opposed to `Rules` derivations) is hint-sensitive, because lazy delta compares hints. Audit every consumer: if a run equality across envs is needed, the change fails and the fallback is (b).
- **Fallback (b):** canonicalise hints in the verifier, ignoring channel 3 except as a performance hint whose value is re-derived. This is **not** executable without loss of hint fidelity. So the real fallback is to bind hints into the leaf output, which changes the claim format. Avoid.
- Then `LoadedChannelsAgree.1` is unnecessary.

### 4.6 Channel 7 across leaves (~600-1500 lines, PartitionGlue restatement)

- **Non-advice addresses.** With `AdviceIsolated` in every leaf, every non-advice record is converted plainly in every leaf (§4.1), so cross-leaf agreement on them is byte agreement, which is the no-collision disjunct. `LoadedChannelsAgree.2` is needed only at advice addresses.
- **Advice addresses.** These are installed under aux keys. Two leaves may consume **different payloads** for one block. Today that breaks `DeclNonBasisFreshIn` in `PartitionDagClosed`, so the theorem is vacuous for such accepted partitions.
- **Fix:** glue only `claimedEnv` of each leaf.
  - A leaf's aux declarations stay leaf-private.
  - Idempotent re-install of a modeled block (`LeafStep.ownedIdemp`) compares only public constants.
  - Under `AdviceIsolated`, plus the `RefsIn KeptKey` facts from §4.4, no claimed constant of any leaf references an aux model key. So leaf derivations of claimed constants transfer to `claimedEnv X` by `Model.restrict`.
  - **Hard part #3.** This needs a Rules-strengthening lemma: a derivation over `envLeaf` whose terms mention only kept keys is a derivation over `claimedEnv envLeaf`. Check whether IxCK's kernel-run soundness theorems are already stated over "envs agreeing on mentioned keys". If so, this is cheap; if not, it is the biggest single item. Kernel whnf for a modeled recursor uses public `recInfo` rules only (to confirm in `Modeled.lean`).

### 4.7 Size summary

| Item | Lines (est.) |
|---|---|
| §4.1 | 400 |
| §4.2 | 300 |
| §4.3 | 400 |
| §4.4 | 1000-1600 |
| §4.5 | 300-800 |
| §4.6 | 600-1500 |
| Executed E1 + specs | 150 code + 300 proof |

Total ≈ 3.5-5k lines. Option A (renaming proof, no executed change) would replace §4.1 and E1 with about 2-3k lines (generalise `Key.subst` pullback to `.anon` and `LawModel`, plus injectivity of `keyOfAddrWith` on loaded addresses, plus level-α glue). It would still need §4.4-4.6. Rejected: more proof, and it keeps an advice-dependent environment as the meaning.

---

## 5. Order of work (each step leaves the tree building)

1. **Lemma extraction, no behaviour change.**
   - Un-`private` and move `buildRefKeysTreeWithAux_congr` / `buildRefKeysTreeAux_eq_with_empty` into VerifySemantics.
   - Prove `wSingletonToDeclPre_refsNonAux`.
   - Import `Ix/IxVM_A/Consistency/Restrict.lean` generics.
2. **Route-agreement lemma (§4.3).** Proof-only, standalone.
3. **Hint-blind `canonCoherent` (§4.5).** IxCK proof-only. Partition theorems keep `hChan` but no longer use its first conjunct. Then weaken `LoadedChannelsAgree` to the ch7 conjunct.
4. **E1 executed check** in `PureVerify` and the twins, plus `adviceIsolatedB_spec`, plus `SlotsInAdvice` in `LoadedEnvInv`. Existing theorems are unaffected: the check is one more `match … | false => none`, and `verify = 1` proofs pick up one extra case.
   - Add the fixtures (§6) in the same commit.
   - **Do not re-pin yet.**
5. **§4.1 + §4.2:** new `DeclMatchesSingleton`, consumers migrated, capstones gain `AdviceIsolated` in their conclusion.
6. **§4.4:** `verify_check_fidelity_VSet` and the CheckEnv / compositional variants.
7. **§4.6:** partition restated over `claimedEnv`. Drop `hChan`, and the `modelKeys = none` clause of `hCanon`.
8. **PrimEnable seam.** Either the IxCK generalisation (large, separate workstream) or E3.
9. **Single re-pin** covering `1f109ec44` + E1 (+E2/E3): `tools/ixvm-c.pin.json`, `ClosureManifest.lean`, aggregation pins, and the EP1 ELF only if the outer VK moves. Update `docs/claims.md`: list `OmegaUniverses` and the remaining open partition obligations.

---

## 6. Adversarial negative-control fixtures

Put the Lean `#guard`s next to the C1 controls (`Fixtures.lean ≈2189-2316`), using the same `c1*` builder.

1. **`c1RefSlot`.** C1 payload A/B with the remap guard satisfied. User theorem `S` references slot address `D` directly. Expect `verify = 0` (E1 refs clause).
2. **`advSeed`.** The seed address is listed in `pHead.advice` of some modeled block. Expect `0` (E1 seeds clause).
3. **`advAssumed`.** In a compositional claim, a transitively assumed defn address appears in `pHead.advice` (not as a slot, so `modelSlotsValid` passes). Expect `0` (E1 assumed clause).
4. **`advViaNonSlot`.** User `S` → non-slot advice record `X` → slot. Expect `0` (E1: `X` is advice, `S` is not).
5. **`advProjOwner`.** User record references a `cPrj` whose owner block is in `adviceSet`. Expect `0` (`ownerInAdvice` branch).
6. **Positive control `honestModeled`.** An existing nested/mutual fixture whose honest payload has non-slot helpers. Expect `1`. This guards completeness: honest user records must not reference advice records.
7. **`routeMismatch`.** The C1 whnf-redex block `T | mk : ((fun _ => T) (Option T)) → T` with an honest payload. Expect `1`, and `#guard` that the kernel trace takes `checkModeledFO` (exercises §4.3 ←).
8. **Hint divergence (partition).** Two leaves with different channel-3 hints for one shared defn. Expect both `1`. This is a host-level test of the partition glue (`ConditionalSound` fixture section) that §4.5's restated theorem covers.
9. **Payload divergence (partition).** Two leaves re-check one modeled block with different valid payloads. Expect both `1`. A host test that the `claimedEnv` glue (§4.6) has no freshness failure.

Also run Rust-side regressions in the IxVM-C prover tests (wherever the existing `c1*` prover fixtures live) for 1-6, so the compiled circuit, not only the Lean `verify`, rejects.

---

## 7. Open questions and risks

1. **Completeness of E1 (biggest executed risk).** Does any honest generated non-slot advice record get referenced by a non-advice record? Two places to check:
   - Shared byte-identical records: the generator's `extEqHelpers` / `Eq.refl` helpers in `Ix/IxVM/Model.lean:1074-1093` might coincide with a user constant.
   - Native inductive blocks in advice that are also user dependencies.
   - If either happens, the honest prover must rename or wrap generated helpers. That is a prover-side change (`Ix/IxVM/Model.lean blockAdvice`), not a circuit change.
   - Measure before step 4 by running the existing modeled fixtures through a host-only `adviceIsolatedB`.
2. **Other uses of `mk` in `wSingletonToDeclPreWith`** beyond `buildRefKeysTreeWith` and the self `hasModelKey`. Read end to end (`IxonWire.lean ≈5371-5460`).
3. **Modeled projection-function types** (`Modeled.lean checkProjFn`) may keep model keys (§4.4, hard part #1). If so, IxCK needs an executed `exprNonAuxB` check, which is a circuit change. Fold it into the same re-pin.
4. **Hint-sensitivity of cross-env run lemmas** (§4.5, hard part #2).
5. **Rules strengthening to `claimedEnv`** (§4.6, hard part #3).
6. **The `valR` projection-rewrite carve-out.** Its stored value is not the byte reading. Confirm that an existing lemma shows `valR` and `valE` are definitionally equal in the env. Otherwise add `ProjRewriteSound` and prove it.
7. **The partition DAG ordering and F42 owner tie** remain prover-input obligations. The IxVM-A route (`ClosedShardPartition.dagClosed`) shows the shape of an executed join-side check. That belongs to the aggregation workstream.

### Item 5: inventory of unauthenticated advice in `VerifyParams`

| Input | Authenticated? | What makes the verdict's meaning independent of it |
|---|---|---|
| `claim` | digest = public input | — |
| `consts` (ch2), `blobs`, `roles` (ch6) | hash-checked (`Store.readAuth`, `readRole` + `blake3PureWords = addr`) | content addressing; collision disjunct |
| `trees` | Merkle-checked against claim | same |
| `hints` (ch3) | **no**; only `< 2^56` (`IxVMKernelConclusion` `allHintsLt56`) | single leaf: IxCK theorems quantify over hints (`checkDeclsSilentPre_strongModel`; δ is hint-free). Partition: **none today**; §4.5 makes it so. |
| `advice` (ch7) payload | **no** | single leaf, model-aux consts: the modeled-install soundness theorem quantifies over the payload. Non-aux consts: **none today** (the renamed env is the meaning); §4.1 + E1 make the claimed env payload-independent. Partition: none today; §4.6. |
| model witnesses (`verifyModelWitnessesStore`) | no, path-checked against loaded bytes | witnesses only gate what advice may reference. Their soundness is subsumed by the modeled install check. Under E1 they cannot affect claimed constants. |
| `preAnnotated` / binder blocks | derived from `c.binders` in hashed bytes; pre-slot values from prover via F42 | single leaf: `checkDeclsSilentPre_strongModel` quantifies over them (`checkOwnedPreSlotsAt` re-checks). Partition: `PartitionCanonicalPreAnnot` owner tie (open). |
| ch8 skip hints | absent from compiled `verify` (`Store.absent`, `PureVerify.lean:12-18, 151`). Present only in the `*Circuit` twin (`ClaimVerify.lean:9521, 12330-12333`). | compiled: absence fails closed. Twin: "zero-TCB" comment only; the twin is not the compiled artefact. |

### Item 6: twins

- **Lean twin** (`ClaimVerify.lean` `*Circuit` / `*Pure`, and generator `Ix/IxVM/Model.lean`).
  - The `*Circuit` and `*Pure` loaders already mirror `modelSlotsValid` and duplicate rejection (`≈10204`, `≈13356`). They need E1 mirrored (step 4).
  - No separate theorem is needed if the twin's equivalence with the host `Store` path is already proved. Otherwise state it as `*Circuit = *Store` under `Store.absent ⇔ ch8 skip`.
  - `Ix/IxVM/Model.lean` is prover-side only. It needs the completeness fix from §7.1 if one turns out to be needed.
- **IxVM-A** (`IxVM_A/IxVM_A/Source/KernelModeled.lean`, `IxVM_A_Refinement/`).
  - It already states fidelity in this design's form.
  - `ConsistentReadOver` (`Ix/IxVM_A/Consistency/TableValid.lean:504-516`) requires a model of `claimedEnv env`, with every claimed constant `KeptIn` = `ReadsIn` (the host IxCK reader's plain reading) ∧ `StoredAs`, and seeds found at `keyOf t a'`.
  - `claimedEnv_models_of_installs` (`IxVM_A_Refinement/Assembly/ClaimedModelAssembly.lean:320`) discharges it from `DeclNonAux`.
  - So `circuitComposed` (`IxVM_A_Refinement/Endpoint/ComposedResidual.lean:367`) and `circuitShardedComposed` (`Endpoint/ConditionalShards.lean:3586`) **do** give fidelity for IxVM-A:
    - `circuitShardedComposed` is conditional on `NoBlockAssumedRef` (`Ix/Cert/Aggr/IxVMAConditionalShardBridge.lean:167`, L17);
    - and on `ClosedShardPartition` (`:152`), whose `dagClosed` is a hypothesis.
  - **Remaining IxVM-A question:** route agreement. In `KernelModeled.lean:10-13`, `block_is_modeled` is "two or more types, or a syntactic nested occurrence". This is the same syntactic-versus-whnf shape as C1 (`nested_scan`, `:163`). IxVM-A reads the payload by block address, and `fire_ok`/`proj_ctor` consult `block_is_modeled` at use sites, so verifier and kernel share one decision function. That closes Direction 4 by construction there, but it should be confirmed by a reviewer.
  - Its `KeptIn`/`ReadsIn` clause already forces every claimed constant to be the plain host reading, whatever the payload. So an analogue of E1 is needed only if `ReadsIn` turns out to be discharged with payload-dependent keys in `IxVM_A_Refinement/Binding/*`. I have not checked that.
