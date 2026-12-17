# D1b: IxVM-C fidelity, revised

Tree: `/home/sam/repos/ix.e2e-soundness` @ `05f10abcd`, plus uncommitted `ConvRefs.lean`, `RouteAgree.lean`, `AdviceIsolation.lean`, and the lemma move in `VerifySemantics.lean`/`PartitionGlue.lean`. Paths without a directory are in `IxCCAiur/IxCCAiur/IxVM/`.

This note replaces D1 §2, §3 and §5, and D1 §4.1, §4.4 and §4.5 where they conflict. It follows the owner's constraints:

1. Theorems are about executed functions.
2. Remove prover freedom rather than prove it harmless.
3. Existentials are pinned to hashes.
4. One capstone per accept path, with a short list of hypotheses.
5. Duplicated machinery is deleted unless it is there for performance.
6. Use one decision in code rather than a proof that two decisions agree.
7. Keep a simplification inventory.

---

## 0. Summary of decisions

| Topic | Decision | Circuit? |
|---|---|---|
| A. Executed check | **`slotsUnreachableB`**: a fueled walk from the claim roots along `c.refs` and projection-owner edges, rejecting if it reaches any `modelKeys` slot. Plus **`slotsAreSingletonsB`**: every slot is loaded as a `.defn` record. A linear pass over `st.order` is **not** possible, because `st.order` is not a topological order (§A.1). The kernel runs on everything. | yes |
| B. Loader copies | The compiled circuit runs only `PureVerify.verify` and the `*Store` functions, plus the shared host `ClaimVerify` core. The `*Circuit` family and the `*Pure` family are **not in the compiled closure** and have **no equality theorem**. The `*Pure` family carries most of the advice negative controls, so those test a copy. Delete both families and re-point the fixtures. | no (proof/test only) |
| C. Fidelity | One capstone per kernel kind. The claimed environment is the restriction of the kernel's final environment to keys of records reachable from the roots. Each such constant is the output of `wSingletonToDeclPreWith rt .empty a lc.c` (hint erased) on the record whose bytes hash to `a`. `remapLarge` fires only on slots, which are never reachable. | no |
| D. Hints | The hint is not in the hashed bytes, so it is free advice. The kernel uses it only to order lazy delta, so meaning is hint-blind. Keep the channel for performance and erase hints from meaning: `eraseHint` in the capstone, and a hint-blind `canonCoherent`. No executed fix is viable without a completeness or performance cost (§D). | no |
| E. Fixture | A host builder from `Ixon.Env` with attached model advice to `IxCCAiur.IxVM.VerifyParams`. Run `verify` natively in a `lean_exe` on a `List`-nested inductive whose closure also contains a `Bool` user. | no |
| Route agreement | **Not needed** for fidelity once slots are unreachable: both routes are sound and install the block reading. Drop `RouteAgree.lean` from the capstone path. | no |

---

## A. The executed check, revised

### A.1 Order: neither `st.order` nor the kernel supplies "references precede users"

**`st.order` is a DFS post-order over an augmented graph, not over `refs ∪ owner`.**
- `collectStoreFuel` adds an address to `order` at `.exit` (`PureVerify.lean:1414-1424`).
- An owned inductive block pushes `.checkModel addr :: .exit addr false` after its children (`PureVerify.lean:1391-1396`).
- `.checkModel` prepends `loadModelAdviceStore`'s `nextWork`, which is the recursor deps and every `pHead.advice` address (`PureVerify.lean:971-973`, `1425-1431`). So advice records are entered while the block `B` is still in `visiting`.
- An `.enter` of an address in `visiting` is skipped (`PureVerify.lean:1446-1448`).
- So an advice record that references `iPrj(B)` (a type of the block being modeled, which the advice-closure allow-list `allowed0` explicitly admits: `PureVerify.lean:909-915`) exits before `iPrj(B)` and `B`, whenever the walk reached `B` through `iPrj(B)`.
- Evidence proofs give the same shape: `loadEvProofsStore … (evProofAddrsForDivMod rt addr)` pushes proofs that mention `addr` while `addr` is on the stack (`PureVerify.lean:1385`, `1401`).
- A taint pass over `st.order` that fails closed on an unprocessed reference would therefore reject honest modeled runs.

**The collector follows only used references.** `cDeps` come from `refInfo.constRefs` (`PureVerify.lean:1364-1370`). Unused `c.refs` entries are never loaded, so "all references are processed" cannot hold for them.

**The kernel's declare-before-use check is the wrong relation.**
- `indexedFind? trie limit` hides constants installed after `limit` (`IxCK/Kernel/Env/Indexed.lean:43-47`).
- That orders *keys used by kernel terms* in `ds` order. It does not cover unused refs or projection-owner edges, and its keys are exactly the `keyOfAddrWith` keys whose plainness we are trying to establish.

**`refs ∪ owner` itself is acyclic modulo BLAKE3 collision**: a record cannot contain the hash of a record that contains its hash. So a fueled walk with a visited set terminates without fuel concerns in honest runs.

### A.2 The function

Its home is `ClaimVerify.lean`, next to `modelSlotsValid` (`:4247`), in the style of the collectors. It replaces `AdviceIsolation.lean` wholesale.

```lean
/-- Walk `todo` along `c.refs` and projection-owner edges of the loaded records of `st`, failing
when an address with a channel-7 key override is reached. Unloaded addresses are tested but not
expanded. -/
def slotFreeWalkFuel (st : LoadedEnv) : Nat → AddrNatTrie → List DigestWords → Bool
  | 0, _, _ => false
  | _, _, [] => true
  | fuel + 1, seen, a :: todo =>
    match addrModelLookup st.modelKeys a with
    | some _ => false
    | none =>
      match addrSetContains seen a with
      | true => slotFreeWalkFuel st fuel seen todo
      | false =>
        let seen' := addrSetInsert seen a
        match constTrieLookup st.consts a with
        | none => slotFreeWalkFuel st fuel seen' todo
        | some lc =>
          let next := listAppendDigestWords lc.c.refs todo
          match wConstOwnerBlock? lc.c.info with
          | some b => slotFreeWalkFuel st fuel seen' (b :: next)
          | none => slotFreeWalkFuel st fuel seen' next

/-- The assumed addresses of `st`, in load order. -/
def assumedOf (st : LoadedEnv) : List DigestWords → List DigestWords
  | [] => []
  | a :: rest =>
    match addrSetContains st.assumedSet a with
    | true => a :: assumedOf st rest
    | false => assumedOf st rest

/-- The claim roots: seeds, assumed addresses, role-bound addresses and evidence addresses. -/
def claimRoots (rt : WRoleTable) (st : LoadedEnv) (seeds : List DigestWords) : List DigestWords :=
  listAppendDigestWords seeds
    (listAppendDigestWords (assumedOf st st.order)
      (listAppendDigestWords (roleBindingAddrs rt.bound) (evidenceAddrs rt.evidence)))

def slotsUnreachableB (rt : WRoleTable) (st : LoadedEnv) (seeds : List DigestWords) : Bool :=
  slotFreeWalkFuel st claimWalkFuel .empty (claimRoots rt st seeds)
```

Notes on the function:

- **Root list helpers.** `roleBindingAddrs` and `evidenceAddrs` are one-line maps over the role-table lists that `noRoleBoundInModelKeys` (`PureVerify.lean:436`) and `resolveEvEntries` already traverse. Reuse whatever list form exists there.
- **Why roles and evidence are roots.** Literal conversion and the kernel's pinned names (`False`, `Eq`, `Bool` ctors, `PUnit`, Nat ops) need those keys in the claimed environment: `Model.restrict` demands `K falseName`, `K eqName`, `hbool` and `LitKeys K` (`IxCK/Kernel/Model/Restrict.lean:228-242`).
- **Fuel.** `claimWalkFuel` is `2^62-1` (`ClaimVerify.lean:55`). The same fuel-erasure argument as the collectors applies.
- **All refs, not used refs.** `ConvRefs.wSingletonToDeclPreWith_refsIn` (`ConvRefs.lean:712`) and `buildRefKeysTreeWithAux_congr` (`VerifySemantics.lean`, uncommitted) quantify over the whole `c.refs`. This costs nothing in completeness: honest refs never name slots (I2 §3: 0 non-advice→slot refs).

**Second clause: slots are standalone records.**

```lean
/-- Every slot of `st.modelKeys` is loaded as a `.defn` record. -/
def slotsAreSingletonsB (st : LoadedEnv) : AddrModelTrie → Bool   -- structural walk, same shape as
  -- `AdviceIsolation.constTrieRefsIsolatedB`; at each entry `a`:
  --   match constTrieLookup st.consts a with | some lc => (lc.c.info matches .defn _) | none => false
```

Why this clause is needed:

- `modelKeys` is consulted not only for references but also for **derived projection addresses**:
  - mutual-definition members: `keyOfAddrWith rt st.modelKeys mAddr` (`ClaimVerify.lean:4777`);
  - recursor keys (`:4393`, `:4429`);
  - recur keys (`:6140`).
- A slot equal to `dPrj(X, j)` of a reachable block `X` would rename member `j`, and the walk never names `dPrj(X, j)` (the block does not reference its own projections).
- Requiring slots to be loaded `.defn` records puts every slot at the hash of a singleton's bytes. A derived projection address is the hash of a projection record (`mutMemberProjAddr`), so equality is a BLAKE3 collision. That collision becomes a named disjunct.
- Honest slots are always singletons: `encDefinition` emits `sharedRecord (.defn …)` (`Ix/IxVM/Model.lean:353`), and `modelOf` reads them from `nm.gen` (`:1288-1304`).
- This removes freedom instead of adding a walk over derived addresses (constraint 2).

### A.3 Call sites (every accept path that loads advice)

Insert `match slotsUnreachableB rt st seeds && slotsAreSingletonsB st st.modelKeys with | false => none | true => …` right after `| some st =>`, before branching on `pAsm.hasAddr`:

| Path | Site | Seeds |
|---|---|---|
| `prepareCheckStore` | `PureVerify.lean:1797` | `[pTarget.addr]` |
| `prepareCheckEnvStore` | `:1909` | owned leaves |
| `prepareEvalStore` | `:2013` | `[in, out]` |
| `verifyBindingStore` | `:2084` | `nonInertBindingAddrs rt.bound` |

- All four call `collectStoreFuel`, and therefore `loadModelAdviceStore` (`:1425-1431`). Both the self-contained and the compositional branches are covered.
- Not in the `*Circuit` or `*Pure` copies: they are deleted (§B).
- **Cost.**
  - One visit per reachable address. Each visit is one `addrModelLookup`, one `AddrNatTrie` membership test plus insert, and one `constTrieLookup`, then a list append of that record's `refs`.
  - That is `O(Σ_{reachable} (|refs|+1))` trie operations: the same order as one extra collector pass, with no hashing.
  - `slotsAreSingletonsB` costs one lookup per slot.
  - Both change the compiled circuit, and batch with the owed re-pin for `1f109ec44`.

### A.4 Kernel input: everything, not just untainted records

- `buildDeclsFromLoaded` and `runInterleavedWith` stay unchanged and receive all records.
- The unreachable part is prover scaffolding: model definitions, tags, `aux` blocks and helpers. The modeled route consumes it: `checkModeledFO` looks up `auxKey T .model` (`IxCK/Kernel/Checker/FinalCheck.lean:512-516`), and `allModeledBlocksHavePriorModels` requires the models first (`ClaimVerify.lean:8232`).
- Filtering the kernel input would break modeled blocks.
- The meaning is cut out afterwards, in the statement, by restriction (§C).

### A.5 Completeness against I2's findings

| I2 finding | Outcome under the new check |
|---|---|
| `Bool`/`Ordering` tags in advice, 1766 refs into them | They are not slots, so the walk passes through them. Under the walk, they convert plainly. |
| CheckEnv that owns `Bool` | Passes. |
| Compositional leaf that assumes `Bool` | Passes. This is the F52 positive control 4. |
| Non-slot helpers that reference slots (30/142) | They are reachable only from advice, never from user records (I2 §3), so they stay outside the walk. |

---

## B. The three loader copies

### B.1 What the compiled circuit runs

- **Root.** `tools/ixvm-c.pin.json:9` has `"roots": ["IxCCAiur.IxVM.verify"]`. `Scripts/CheckIxvmFirDriver.lean:86` compiles `--consts IxCCAiur.IxVM.verify`, and `Scripts/CheckNonVacuityWitnesses.lean:618` rejects any other root.
- **Call chain.** `verify` (`PureVerify.lean:2144`) → `verifyClaimStore` (`:2124`) → `verify{Check,CheckEnv,Eval,Binding}Store` → `prepare*Store`, `collectStoreFuel` (`:1407`), `loadModelAdviceStore` (`:831`) → the shared `ClaimVerify` host functions (`buildDeclsFromLoaded` `ClaimVerify.lean:8118`, `seedsStored` `:12244`, `runInterleavedWith`, `blockIsModeled` `:3623`, `modelSlotsValid`, `insert*Models`).
- **Closure check.** In `Tests/Fixtures/ixvm-c-closure-manifest.txt` (the definitional closure of the 55 roots, including `verify`), no `*Circuit` or loader-`*Pure` function appears. The only hits are auxiliary `.match_n`/`._sparseCasesOn_n` constants that Lean shares between structurally identical matchers, e.g. `buildDeclsFromLoadedCircuit.buildList.match_*`, `blockIsModeledCircuit.match_1`.
  - `buildDeclsFromLoaded`, `blockIsModeled`, `seedsStored`, `runInterleavedWith` and `loadModelAdviceStore` (11 entries) are present.
  - The three real `*Pure` names present (`recIdxOfPure`, `closeRoleTelescopePure`, `checkOneRoleEqPureStrictFO`) are shared helpers, not twins.
- **Capstones.** They are all stated about `IxCCAiur.IxVM.verify`: `IxVMKernelConclusion` (`IxVMCertChain.lean:1601-1630`) and the `ConsistencyCorollary` / `AxiomsTreeSemantics` theorems.
- **"Single-source".** `lakefile.toml` says it, and it is true of `verify`. It is false of the module, which also carries two parallel verifiers.

### B.2 Variants not on that line

| Family | Examples | Status | Equality theorem to `*Store`? |
|---|---|---|---|
| `*Circuit` (IO-placeholder reads `Wire.ioRead*`, `Wire.blake3Hash*`, ch8 skip hints `shouldSkipAssumedCircuit` `ClaimVerify.lean:9521`) | `loadModelAdviceCircuit` `:10092`, `collectCircuitFuel` `:10743`, `buildDeclsFromLoadedCircuit` `:7987`, `prepareCheckCircuit` `:12277`, `verifyClaimCircuit` `:12754` | (i) dead for deployment. Its only "entry" is `Entry.verifyClaim` (`Entry.lean:114`), which is scheduled in the sidecar `Schedule.lean:165` but is not a pinned root and has no consumer (grep over `.lean`/`.rs`/`.json`/`.nix`). It is used by theorems in `Soundness.lean` (`:510-531`), `EvalSound.lean:1830` and `PrimEqnsBridge`. | **none** |
| `*Pure` (store-parameterized "host twins", `hashWordsFn` argument) | `loadModelAdvicePure` `:13253`, `collectPureFuel` `:13599`, `verifyCheckPure` `:13690`, `verifyCheckEnvWithAsmPure` `:14079`, `verifyEvalPure`, `verifyBindingPure` | (ii) on **no** deployed accept path, but it is the **test** accept path. `Fixtures.lean` calls `verifyCheckPure` ×16, `verifyCheckEnvWithAsmPure` ×15, `verifyOneModelWitnessPure` ×14, `loadModelAdvicePure` ×11, and others. `Soundness.lean:1003-1053` proves `verify*Pure_sound` (an env-level property, not equality). | **none** |
| host `ClaimVerify` functions with `hashWordsFn` (`buildDeclsFromLoaded`, `collectModeledTypeKeysLoop`, `convertMutsIndBlock`, …) | | **on** the compiled line, instantiated with `blake3PureWords` | n/a (they are the line) |

### B.3 Findings

- **B1. Spec/test divergence.** Most channel-7 negative controls test `*Pure`, not the compiled function: `loadModelAdvicePure`, the `rej*Pure` controls, `verifyOneModelWitnessPure`, `collectAssumedNodePure`, `findAssumedModeledMajorsPure`. A divergence between `loadModelAdvicePure` and `loadModelAdviceStore` goes unnoticed.
  - Concrete drift exists in the analogous circuit pair: `buildDeclsFromLoadedCircuit` uses `allMutsRecsMajorOkCircuit … false` where the host uses `allMutsRecsMajorNoAsm` (`ClaimVerify.lean:8074` vs `:8205`).
  - I did not diff `loadModelAdvicePure` against `loadModelAdviceStore` line by line.
  - **Fix:** re-point every such `#guard` to `IxCCAiur.IxVM.verify` (whole params) or to the `*Store` function (loader level, as the F52 controls already do with `emptyStoreForCtrl`, `Fixtures.lean:1641`, `:1826`). Then delete the `*Pure` loader family.
- **B2. Dead duplicate verifier (`*Circuit`).**
  - **Fix:** delete it together with `Entry.verifyClaim`/`verifyContains`/`verifyReveal`, the `Schedule.lean` entries for them, and the `Soundness.lean` sections and `EvalSound`/`PrimEqnsBridge` lemmas stated over `*Circuit`.
  - If a theorem there is reused by a capstone, re-state it over the host function; none of the pinned roots needs a `*Circuit` body.
  - No `ixvm-c` circuit change.
- **B3. Not performance machinery.** Neither family exists for performance. The compiled artefact is the `*Store` line, and the `*Circuit` line's purpose (IO placeholders) was superseded by `VerifyParams` (`PureVerify.lean:7-18`). Constraint 5 therefore says delete, and nothing needs an equality theorem.

---

## C. The fidelity statement, revised

### C.1 Why plain keys hold for every reachable record (proof outline, not new hypotheses)

From `slotsUnreachableB rt st seeds = true`, the walk spec gives, for every `a` with `ReachLoaded st (claimRoots rt st seeds) a`: `addrModelLookup st.modelKeys a = none`. If `a` is loaded with `lc`, every `r ∈ lc.c.refs` and its owner block are reachable too.

- **Singletons.**
  - `keyOfAddrWith rt st.modelKeys x = keyOfAddr rt x` at every non-slot `x`, by `rfl` after unfolding (`IxonWire.lean:4441-4445`).
  - `buildRefKeysTreeWithAux_congr` plus `buildRefKeysTreeAux_eq_with_empty` (both now public in `VerifySemantics`) give `wSingletonToDeclPreWith rt st.modelKeys a lc.c h b = wSingletonToDeclPreWith rt .empty a lc.c h b`.
  - The self-test at `IxonWire.lean:5381-5383` is `none`.
- **`remapLarge`.**
  - It is set only from a `some entry` self lookup (`IxonWire.lean:5381-5383`), and `remapLarge` is otherwise `false` (`:5383`).
  - The `indLvls :: levelParamsRange indLvls` case (`:5397-5398`) and `mapWUnivsLargeIxon` (`:5388-5390`) therefore apply **only to slots**.
  - Slots are unreachable, so **a remapped record is never in the claimed environment**.
  - The same holds for `checkOwnedPreSlotsAt` (`ClaimVerify.lean:7793`), which reads `remapLarge` from the same self lookup.
- **Blocks** (`convertMutsIndBlock` `:4666`, `convertMutsDefnBlock` `:4768-4777`, `convertModelRecBlock` `:4412-4429`, standalone recursors `:3108-3127`).
  - Reference keys go through `buildRefKeysTreeWith st.modelKeys c.refs`, which is plain by the walk (the block is reached via the owner edge of any reachable projection).
  - Member, ctor and recursor keys go through `keyOfAddrWith` of *derived projection addresses*, which are not slots by `slotsAreSingletonsB` unless there is a projection-address collision.
  - **Needed:** one congruence lemma per converter, stated generically as "the output depends on `mk` only through `addrModelLookup mk` at `c.refs` ∪ the self/derived addresses". That is four converters.
  - Each is the `buildRefKeysTreeWithAux_congr` argument plus `keyOfAddrWith` congruence at the derived addresses.

### C.2 Restricting the model

- **Source.** The kernel run gives a model of the full final environment `env`: `EnvModelT .verified env` from the existing chain (`ConsistencyCorollary.lean:166, 225`).
- **Restriction.** Restrict with `Ix.Kernel.Model.restrict` (`IxCK/Kernel/Model/Restrict.lean:228`) to `envR := ⟨env.consts.filter (fun ci => decide (ReachKey ci.name))⟩`, where `ReachKey k := ∃ a, ReachLoaded st (claimRoots rt st seeds) a ∧ k ∈ keysInstalledFrom rt a`.
  - For a singleton, that key is its `keyOfAddr` key.
  - For a block, it is the keys of its members, ctors and recursors, plus their projection-table names.
- **Obligations.**
  - `hfind`, `hsub`, `hname`: from the filter. Use `Ix/IxVM_A/Consistency/Restrict.lean`'s generic `find?_filter_kept` (`:62`) and `claimedEnv_find?` pattern (`:76`): import them, don't copy.
  - `htype`/`hvalue`/`hrhs`: from `ConvRefs.wSingletonToDeclPreWith_refsIn` (`ConvRefs.lean:712`) with `K := ReachKey ∨ role/literal key`.
    - Its `hRefs` premise is exactly "every `r ∈ c.refs` is reachable and non-slot", which the walk supplies.
    - The block converters need the analogous `…_refsIn` lemma. `ConvRefs`'s expression-level lemmas (`wExprToKernelExprTreeFuel_refsIn`, `convertRootSlotCtx_refsIn`) are reusable unchanged.
  - `hlit`/`hF`/`hE`/`hbool`: role keys, roots by construction.
  - `hproj`/`hctor`/`hbody`: projection tables must be kept whole. This is §C.4's open item.

### C.3 The single-leaf capstone (one theorem, Check and CheckEnv)

```lean
theorem verify_kernelClaim_fidelity
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d : DigestWords}
    (hV : IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1)
    (hD : blake3PureWords p.claim = d)
    (hKind : (parseClaimHeader p.claim).kind = .check ∨ (parseClaimHeader p.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained p.claim) :
    RunHashedCollision p ∨
    ∃ (v : Nat) (pl : ByteList) (rt : WRoleTable) (st : LoadedEnv) (seeds : List DigestWords)
      (ds : List (Declaration .anon)) (ev : Evidences .anon) (pre : Bool)
      (res : FinalEnv .anon × Env .anon),
      -- the executed accept path, verbatim
      prepareKernelStore p.index (parseClaimHeader p.claim) = some (.selfContained rt st seeds ds ev pre) ∧
      runCertifiedKernelTrie pre ev ds = some res ∧
      seedsStored rt blake3PureWords st res.1.trie seeds = true ∧
      slotsUnreachableB rt st seeds = true ∧
      -- hash tie for every loaded record
      (∀ a lc, constTrieLookup st.consts a = some lc →
        ∃ bs pc, p.index.readConst a = some bs ∧ parseWConstantWithRefs bs = some pc ∧ lc.c = pc.c) ∧
      -- the model of the claimed (reachable) part
      Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
        (reachEnv rt st seeds res.2)) ∧
      Ix.Kernel.Consistent (reachEnv rt st seeds res.2) ∧
      (∀ a lc, ReachLoaded st (claimRoots rt st seeds) a → constTrieLookup st.consts a = some lc →
        a ∉ st.assumedSet →
        (lc.c.info.isSingleton → ∃ d₀ pre₀ ci,
            wSingletonToDeclPreWith rt .empty a lc.c .opaque st.blobs = some (d₀, pre₀) ∧
            (reachEnv rt st seeds res.2).find? (keyOfAddr rt a) = some ci ∧
            (StoredFromDecl (eraseDeclHint d₀) (eraseHint ci) ∨ ProjRewriteOf rt st a lc d₀ ci))) ∧
      ∀ s ∈ seeds, ((reachEnv rt st seeds res.2).find? (keyOfAddr rt s)).isSome = true
```

- **`prepareKernelStore`.** It is `prepareCheckStore`/`prepareCheckEnvStore` selected by `hKind`. It is literally the executed dispatch in `verifyClaimStore`; if no such dispatcher exists, state two theorems with identical bodies.
- **Hypothesis count.**
  - Target: **4** (`hΩ`, `hV`, `hD`, `hKind`, `hSC`, where `hSC` is a claim-shape restriction).
  - Today's consumer corollary `verify_check_no_False_anyAdvice_VSet` (`ConsistencyCorollary.lean:183-201`) has **10**: `hΩ h hPOk hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst`.
  - `hPOk` (`ParamsByteListOk`) should become derived: `IxVMKernelConclusion` already gets it from `toPureVerifyParams` (`IxVMCertChain.lean:179-185`). If it cannot be derived at this type, it is the fifth.
  - The four `ref*` hypotheses disappear because the statement is about the record whose hash is `a`, not about a separately supplied reference byte string.
- **Collision disjunct.** `RunHashedCollision p` gains one disjunct: a loaded singleton's bytes and a projection record's bytes with equal BLAKE3 (`slotsAreSingletonsB` argument, §A.2).
- **Inductive clause.** Not shown. It has the same shape with `convertMutsIndBlock rt blake3PureWords { st with modelKeys := .empty } none a lc.c ms = some (.indDecl block nP)` and every `ci ∈ block` found at its key. Recursors use `convertModelRecBlock` with `.empty`, and mutual-defn members use `convertMutsDefnBlock` with `.empty`.
- **Compositional (`pAsm.hasAddr`) leaves.** Same statement, with `.compositional`, `runInterleavedWith`, and assumed addresses excluded by `a ∉ st.assumedSet`.

**Auxiliary predicates in the statement** (each must be a thin wrapper):

| Name | Definition | Why faithful |
|---|---|---|
| `ReachLoaded st roots` | inductive: `root`, `ref` (`r ∈ lc.c.refs`), `owner` (`wConstOwnerBlock? lc.c.info = some b`) over `constTrieLookup st.consts` | The scope of the claim, not a re-description of a check. One lemma `slotFreeWalkFuel_spec` ties the Bool walk to it. |
| `claimRoots`, `assumedOf` | executed functions (§A.2) | executed |
| `reachEnv rt st seeds env` | `⟨env.consts.filter (decide ∘ ReachKey)⟩` | a list filter |
| `eraseHint` / `eraseDeclHint` | replace the `.defnInfo`/`.defnDecl` hint by `.opaque` | §D |
| `StoredFromDecl` | existing, `VerifySemantics.lean:3087` | existing |
| `ProjRewriteOf` | the executed `tryProjRewriteDefn rt blake3PureWords st trie lc.c wd cv valE = some valR` with `ci`'s value `valR` (`ClaimVerify.lean:8137-8155`) | executed. Open: `valR` vs `valE` defeq (D1 §7.6). |

**What a relying party gets.** If `verify` accepts a Check/CheckEnv claim and BLAKE3 has no collision on the supplied records, then every subject is present at its plain key in a set-theoretic model of exactly those constants that are decoded, with no channel-7 table, from the hash-authenticated records reachable from the claim. So the subject's type, as its own bytes and its dependencies' bytes say, is inhabited and that environment is consistent. Prover advice can influence only the erased reducibility hint and the (separately justified) projection-rewrite value.

### C.4 Inductive constants: what ties them to block bytes today, and what is missing

- **Native route** (`checkNativeFast`, `FinalCheck.lean:515`). It installs the types, ctors and recursors that `convertMutsIndBlock` produced from the block bytes.
  - The tie today is `IndBlockMemberOrigin` (`VerifySemantics.lean:3533`, With-form keys) and `MutualMemberSemantics.lean:1223, 1295`.
  - Missing: the With→`.empty` congruence for `convertMutsIndBlock`/`collectStandaloneRecs` (§C.1).
- **Modeled route, types and ctors.** `checkMemberVal` requires `cvA.type.renameConsts f == cvm.type` (`IxCK/Kernel/Inductives/Modeled.lean:401`), with `cvA` from the block conversion. The installed public constant is `cvA`, the byte reading. Same congruence needed.
- **Modeled route, recursors.** They are converted from the `recBlock` bytes (`convertModelRecBlock`, `ClaimVerify.lean:4412-4429`). `recBlock` is chosen by advice (`pHead.recBlock`, `PureVerify.lean:854`), but it enters the claimed environment only if reachable through an `rPrj` that a reachable record names by hash, so it is pinned by content. Same congruence.
- **Modeled route, projection functions — OPEN, and the biggest remaining risk.**
  - `checkProjFn` stores `.recInfo ⟨projFnName T i, lps, pty⟩` with `pty := mty.renameConsts (projBack …)`, where `mty` is the model's `proj_i` type, i.e. advice (`Modeled.lean:502-514`, `573-587`).
  - The roundtrip check pins `pty` only up to `projFwd`. `pty` may still mention other aux keys (tag or helpers) that `constsResolve env'` accepts.
  - `Model.restrict` needs `hproj` (projection tables kept whole) and `hctor`/`hbody` for kept structures (`Restrict.lean:230, 241-242`). So if a reachable structure is modeled, its projection functions are in the claimed environment with an advice-determined type.
  - **Executed fix, preferred under constraint 2:** derive `pty` from the public constructor `cvj` (the byte reading), as the native structure-projection derivation does, and use the model's `proj_i` only as the checked witness, i.e. compare instead of copy. This is an IxCK change, so the circuit changes; batch it with the re-pin.
  - The fallback (an `exprNonAuxB pty` check, or a proof from `checkProjShape`, `:577`) is weaker.
  - I did not read `checkProjShape`/`checkProjRule` end to end, so I cannot say whether `pty` is already forced.
- **C1 universe collapse.** It lived in `remapLarge` on a non-slot. `remapLarge` is now provably slot-only (§C.1), and slots are unreachable. The case the C1 fix still permits (`d.lvls = indLvls+1`, `lps = indLvls :: range indLvls`) is confined to scaffolding.

---

## D. Reducibility hints (channel 3)

### Where the hint comes from and what uses it

- **Source.**
  - `Store.readHint` returns `p.hints[addr]`, clamped to `< 2^56` and otherwise unauthenticated (`PureVerify.lean:144-149`).
  - It is read only for `.defn` records of kind `.defn` (`constHintTagStore`, `:316-322`; dPrj at `:1276`).
  - It is not in the hashed record: Ixon `.defn` is `{kind, safety, lvls, typ, value}` (`Ix/IxVM/Model.lean:353`).
  - The prover takes it from `Ixon.Env.anonHints`/`modelHints` metadata (`Ix/IxVM/PwHints.lean:290-305`, `Ix/IxVM/ClaimHarness.lean:323-354`).
  - It is pure advice.
- **Flow.** `LoadedConst.hintTag` → `hintOfTag` (`ClaimVerify.lean:2179`) → the converter's `hint` argument, stored verbatim in `.defnDecl … hint` (`IxonWire.lean:5412`).
- **Kernel use.** Only lazy-delta ordering: `reducibilityHintLtFO`/`SameRegularFO` (`IxCK/Kernel/Checker/CoreFinal.lean:1102-1132`; also `CoreFast.lean:877`, `Core.lean:1708`). Unfolding is hint-blind (`unfoldDefinition_hint_irrel`, `IxCK/Kernel/Model/PartitionCoherence.lean:3032`). So the hint affects which unfolding happens first: completeness under fuel, and cost.
- **Meaning.** `Rules`/`Denotes` are hint-free (D1 item 5). The meaning of an accepted run is independent of the hint. Only the syntactic `ConstantInfo` differs.
- **Partition use.** The one use of `LoadedChannelsAgree.1` is `hHintEq` (`PartitionGlue.lean:15341`). It only closes `ConstCoherent.refl` after rewriting the hint (`:15438`, `:15445`).

### Options

| Option | Executed? | Cost |
|---|---|---|
| D-a. Fixed hint (ignore `p.hints`) | yes | **Completeness/performance risk, possibly exponential.** With equal hints, lazy delta unfolds both sides at different heads (`CoreFinal.lean:1130-1132`). Example: a tower `f_{k+1} x := f_k (f_k x)` with `f_10 x =?= f_9 (f_9 x)` resolves in one step with heights and blows up without them. Instance towers are common in real code. Needs measurement before it could be accepted. |
| D-b. Verifier-computed height (Lean's rule: `1 + max` of used defn refs' heights, computed in `buildDeclsFromLoaded` order) | yes | Preserves most performance. **Not content-determined.** Missing or back-edge refs (§A.1) and absent assumed refs (`Store.absent`, prover-chosen) contribute differently, so two leaves can compute different heights for one address. It would not discharge `hHintEq`, and it adds a pass plus an `AddrNatTrie`. Lean's `.abbrev` is not derivable from bytes. |
| D-c. Bind into the content hash | — | Impossible without an Ixon format change: the hint is not in the bytes. Putting it in the claim changes the claim format. |
| D-d. **Erase from meaning** (proof) | no | One wrapper `eraseHint` in the capstone, plus `canonCoherent` erasing defn hints. The `hHintEq` site becomes `ConstCoherent` of two constants that differ only in hint, true by definition. |

**Recommendation: D-d.**

- By constraint 5, the hint channel exists for performance, and the reasoning should happen once on the simple (hint-erased) version. Here the "equality theorem" is `unfoldDefinition_hint_irrel`, which exists.
- Constraint 2's preferred executed fix is unavailable without D-a's measured risk or D-b's non-determinism.
- **Residual audit (D1 hard part #2).** Check that no other `ConstCoherent` consumer needs kernel-*run* equality across environments. I could not settle this by reading. If one does, D-a with a measurement on the Mathlib-scale benches is the fallback.
- The single-leaf capstone needs nothing beyond `eraseHint`. Its existing chain already quantifies over hints (`checkDeclsSilentPre_strongModel`, per D1).

---

## E. Positive end-to-end fixture

- **What exists in-tree.**
  - The real prover path is Lean `IxVM.Model.attach` → `Ixon.Env.{modelRecords, modelHints, modelBlobs, models, modelDeps}`, serialized by `ClaimHarness.modelAdviceBytes` (`Ix/IxVM/ClaimHarness.lean:336-363`) and decoded by Rust `crates/ixon/src/model_advice.rs` into streams (channel 7 = payloads, `crates/ixvm/src/io.rs:65-74`).
  - `ParamsEntry.VerifyParams` is converted by `toPureVerifyParams` (`IxVMCertChain.lean:169-176`).
  - The Lean witness builder `buildClaimWitness` (`ClaimHarness.lean:520`) targets the IOBuffer ABI.
  - No in-tree function maps an `Ixon.Env` straight to `IxCCAiur.IxVM.VerifyParams` (I2 §7 agrees).
- **Cheapest honest fixture.**
  1. **Builder (~60 lines Lean, test-only, under `Tests/`).** `verifyParamsOfEnv (env : Ixon.Env) (claim : Ix.Claim) : IxCCAiur.IxVM.VerifyParams` with:
     - `consts` = `closureFromRoots` records ∪ `modelRecords` (`Ixon.ser` bytes);
     - `hints` = `anonHints ∪ modelHints` via the `hintToG` encoding (`ClaimHarness.lean:326-329`);
     - `blobs`, `roles` = the role-table bytes, `trees`;
     - `advice` = `env.models`.
     This reuses `closureFromRoots` (`:280`) and `withDefaultRoleBinding` (`:123`).
  2. **Subject.** A `Check` claim on `def useTree : PTree → Bool := fun _ => true` with `inductive PTree | mk : List PTree → PTree`. Its closure contains `Bool` and `List`, and the `PTree` tag coincides with `Bool` (I2 §3). That is exactly the overlap that killed the old design. Add a `CheckEnv` variant owning `Bool`.
  3. **Run.** `IxCCAiur.IxVM.verify` compiled natively in a small `lean_exe` (not `#guard`: the interpreter is slow on the kernel). Assert `= 1`. Then assert `= 0` after one mutation per new clause:
     - a user record referencing a slot (`c1RefSlot`);
     - a slot that is a projection address;
     - a seed that is a slot.
  4. **CI.** A `lake exe` target in the test library.
- **Cost.**
  - Building the env is a Lean elaboration plus `loadSharedIxonEnv` and `Model.attach`: seconds to a minute (I2 ran the same on a larger set).
  - The native `verify` run on a closure of roughly 100 records is likely seconds, but I have not measured it. The first build of the exe links the IxVM closure.
  - This is a dev-shell `lake` build, run solo and serially. No proving.

---

## Route choice (constraint 6)

- **The choice exists for completeness, not performance.**
  - The kernel takes `checkModeledFO` if a native shape exists and `auxKey T .model` is installed, or if no native shape exists (`IxCK/Kernel/Checker/FinalCheck.lean:510-516`).
  - The verifier consumes a payload iff `blockIsModeled` (`ClaimVerify.lean:3623`; `PureVerify.lean:839-842`).
  - The native route handles blocks the modeled route does not need, and the modeled route handles nested and mutual blocks.
- **Fidelity does not need agreement.**
  - Both routes are sound in IxCK, and both install the block reading (§C.4).
  - The "advice-chosen declaration under a renamed key" problem disappears because reachable records never see a slot.
  - So `RouteAgree.runCertifiedKernelTrie_modeled_of_consumed` (`RouteAgree.lean:245`) is not on any capstone path.
- **A one-decision executed design (pass the verifier's `modelRecBlocks` classification into `FinalCheck`) is not recommended.**
  - It changes the IxCK kernel interface, which is compiled into IxVM-C, to buy defence in depth that the capstone does not consume.
  - If a single decision is wanted anyway, the simpler form is the opposite direction: drop the verifier's `blockIsModeled` gate on *reading* the payload and read advice for every inductive block that has one. The kernel's route test is then the only decision.
  - This removes `blockIsModeled`/`blockIsModeledWithPreloadStore` from the consumption path but keeps them for `buildOwnedDeclsAt`'s promotion rules (`PureVerify.lean:1219`), so the saving is partial.

---

## Hypothesis counts

| Capstone | Today | Target |
|---|---|---|
| Single-leaf Check/CheckEnv | 10 (`verify_check_no_False_anyAdvice_VSet`); it says no-`False`, not fidelity | 4–5: `hΩ`, `hV`, `hD`, `hKind`, `hSC` (+`hPOk` if not derivable). Conclusion as §C.3. |
| Partition (`gluePartition_move1_VSet_canonical`, `PartitionGlue.lean:16853`) | 5: `hΩ`, `hPart`, `hChan`, `hDag`, `hCanon` | 3: `hΩ`, `hPart`, `hDag`. |

How the partition count drops:

- `hChan` goes away. Channel 3 is handled by D-d. Channel 7 is handled because shared **reachable** addresses convert with `.empty` in every leaf, so cross-leaf agreement is byte agreement, under the collision disjunct.
- `hCanon`'s `modelKeys = none` clause (`:15308`) is derived from the walk.
- `hCanon`'s owner tie stays until D-partition makes it executed.
- Glue over `X_final` must restrict to the union of leaves' `reachEnv` (D1 §4.6), so leaf-private scaffolding never collides.
- `hDag` remains a prover-input obligation until the join circuit checks `asms ⊆ earlier seeds` (D1 §2.5).

---

## F. Revised order of work

Each step leaves the tree building. **[C]** marks a compiled-circuit change, batched into the owed re-pin. **[P]** marks proof/test only.

1. **[P] Keep the uncommitted lemma move** (`buildRefKeysTreeAux_eq_with_empty`, `buildRefKeysTreeWithAux_congr` public in `VerifySemantics`) and **keep `ConvRefs.lean`** as is. It is exactly the `RefsIn` engine §C.2 needs.
2. **[P] Fixtures re-point** (B1): every `*Pure` `#guard` moves to `verify`/`*Store`. Add the positive builder and exe (§E), which currently expects `= 1` on the honest run. This is the completeness baseline *before* the check lands.
3. **[P] Delete** the `*Circuit` and `*Pure` families, `Entry.verifyClaim*`, their `Schedule.lean` lines, and the `Soundness`/`EvalSound`/`PrimEqnsBridge` theorems over them (B2). Check that `ClosureManifest` is unchanged; it should be, since those bodies are not in the closure.
4. **[C] Executed checks**:
   - `slotFreeWalkFuel`, `claimRoots`, `slotsUnreachableB`, `slotsAreSingletonsB` in `ClaimVerify`, called at the four sites (§A.3);
   - negative fixtures (§E step 3, plus D1 §6 items 1–2 reworded for slots).
   - **Drop `AdviceIsolation.lean`**: its `adviceSet`-based clauses are the ones I2 showed reject honest runs.
   - `verify = 1` proofs pick up one `| false => none` case each.
5. **[C] `checkProjTy` derives `pty` from the public ctor** (§C.4), if the read of `checkProjShape` confirms `pty` is not already forced.
6. **[P] Specs:**
   - `slotFreeWalkFuel_spec` (Bool → `ReachLoaded` closure + non-slot);
   - `slotsAreSingletonsB_spec`;
   - four converter congruences (§C.1);
   - `…_refsIn` for the block converters (on top of `ConvRefs`).
7. **[P] Capstone** `verify_kernelClaim_fidelity` (§C.3), via `Model.restrict`. Replace `DeclMatchesSingleton`'s `mk` with `.empty` only where a consumer is on this path. The old `*_no_False_*` corollaries become one-line consequences, or are dropped from `ClosureManifest` roots in the re-pin.
8. **[P] Hint-blind `canonCoherent`** (D-d), plus the residual audit. Restate the partition capstone over `reachEnv`, without `hChan`.
9. **[C] Single re-pin**: `1f109ec44` + step 4 (+ step 5) — `tools/ixvm-c.pin.json`, `ClosureManifest.lean`, aggregation pins.

**`RouteAgree.lean`:** keep the file if it already builds, but do not wire it into any capstone. Delete it in step 3 if the owner prefers zero unused theorems.

---

## Simplification inventory (ordered by soundness value per unit of work)

1. **Delete the `*Pure` loader family and re-point its fixtures** (B1).
   - Removes: the false confidence that the advice negative controls test the compiled loader, and the `verify*Pure_sound` theorems (`Soundness.lean:1003-1053`).
   - Low work.
2. **Delete the `*Circuit` family and `Entry.verifyClaim*`** (B2).
   - Removes about 5k lines of a second verifier with ch8 skip hints and its theorems (`Soundness.lean` §3-§4 over `stepAssumedAtCircuit`, `EvalSound.verifyEvalCircuit_*`).
   - Low work.
3. **Replace `AdviceIsolation`'s three clauses with the slot walk.**
   - Removes the `InAdvice`/`ownerInAdvice` predicate pair from D1's design, `SlotsInAdvice` in `LoadedEnvInv` (D1 §4.1), and the `claimedEnv`-by-`isModelAux` filter that I2 showed wrong.
   - Low work (the code is ~40 lines).
4. **Erase hints from meaning** (D-d).
   - Removes `LoadedChannelsAgree.1`, `hHintEq`, and with step 3 `PartitionChannelConsistent` entirely.
   - Medium work, with the audit risk.
5. **Drop route agreement from the proof path.** Removes `RouteAgree.lean` (322 lines) and D1 §4.3's (→) direction (300–500 lines planned). Zero work.
6. **`DeclMatchesSingleton` and `IndBlockMemberOrigin` without `mk`** (`VerifySemantics.lean:4390`, `:3533`).
   - Once every consumer is on reachable records, the `With`-form carve-outs and `modelKeys_keyOfAddrWith_eq_keyOfAddr` (`:1499`) become unnecessary.
   - Medium work.
7. **Ask whether `blockIsModeled` must gate payload *consumption*** (Route choice). Reading every inductive block's payload when present removes one decision function from the consumption path. Medium work; circuit change.
8. **`remapLarge`.** It exists so that a large-eliminator model can have one extra universe parameter. It is completeness machinery for the modeled route, confined to slots by §C.1. Keep it; no theorem about it is needed on the fidelity path.

**Biggest remaining risk.** Modeled projection functions (§C.4): their stored type is derived from the advice model, and `Model.restrict` must keep projection tables whole. Until `checkProjTy` builds `pty` from the public constructor (or a proof shows it is already forced), a reachable modeled structure's projection type is not pinned to the bytes.
