# R13: review of 29e4825e0 (delete `*Circuit` / `*Pure` verifier copies)

Repo: `/home/sam/repos/ix.e2e-soundness`, commit `29e4825e0` against `29e4825e0~1`.
Method: read-only. Split every touched Lean file into top-level declarations before and after (perl
splitter), compared bodies, then stripped comments and the deleted declarations from the pre-commit
files and diffed the remainder against the post-commit files. Ran a word-boundary `git grep` of every
deleted name (256) over the whole tree at HEAD. Traced the parser and verifier paths by hand. No build,
so no `#guard` was executed.

**Verdict: safe to keep, no soundness regression. Before merge: regenerate the stale generated data
(the commit message already says so) and fix three stale comments.**

## 1. Nothing shipped changed

- `PureVerify.lean` (`verify`, all `*Store` functions) is not in the diff.
- In ClaimVerify, Entry, Soundness, EvalSound, PrimEqnsBridge and WireLift, every declaration that
  exists after the commit has a byte-identical body before and after. The diff of the stripped files
  shows only (a) deleted declarations, (b) `#print axioms` / `#guard_msgs` lines for deleted
  theorems, and (c) conjuncts of `#guard` controls in ClaimVerify Section 7 that call `*Circuit`
  functions. No kept body changed.
- Closure manifest cross-check (`Tests/Fixtures/ixvm-c-closure-manifest.txt`): no deleted
  declaration is in the closure under its own name. The only hits are auxiliaries owned by deleted
  declarations, such as `parseATreeBodyCircuit.match_1`, `checkEqEvPairs.match_3` and
  `isCanonicalPUnitMutsBlockCircuit._sparseCasesOn_4`. Lean reused these matchers for structurally
  identical matches in shipped code, so after the deletion they are regenerated under shipped
  names. The content is the same and only the names move.
- No live code anywhere still references a deleted name. Every grep hit is one of:
  - A different declaration with the same name:
    - `Compression/Refine/EndToEnd/CompiledIxVMAggrChecks.lean:103` `checkFrontier`.
    - The private copies `execInterleavedFinalLoop_noLateAux` and
      `listReverseInterleavedStepAux_mem` in `ConditionalSound.lean:331,103`,
      `PartitionGlue.lean:4071` and `PartitionCoherence.lean`.
  - A dangling string or stale generated data (see section 5).
- The untracked `RouteAgree.lean` and `ModeledProjFixture.lean` in the working tree reference no
  deleted name.
- Entry, RuntimeAudit and Schedule only lost entries that named deleted constants. The
  `standaloneEntryRoots` of RuntimeAudit now point at the shipped `verifyContainsStore` /
  `verifyRevealStore`, and `kernelEntryRoots` at `verify` alone. That is an improvement. Whether
  the `standaloneEntryRulings` audit still passes on the new roots needs a build; it fails loudly if
  not.
- No capstone changed. The commit leaves these files untouched: `ConsistencyCorollary`,
  `AxiomsTreeSemantics`, `MutualMemberSemantics`, `PartitionGlue`, `ConditionalSound`,
  `IxVMCertChain`, `CompiledChain`, `Compression/Refine/EndToEnd/*` and `Ix/Cert/**`.
  `CertifiedBuild.lean` changed only in a docstring.

## 2. Deleted theorems and how shipped coverage stands

Every deleted theorem is about a copy, or is a hypothesis-carrying variant that goes through
`stepAssumedAtCircuit`. Shipped counterparts:

| Deleted | Shipped counterpart (post-commit) |
|---|---|
| `verify{Check,CheckEnv,Eval,Binding}Pure_sound`, `verify{Check,CheckEnv,Eval}Circuit_selfContained_sound`, `verifyClaim_selfContained_sound` | `Soundness.lean:725,758,791,818,835` (`verify*Store_selfContained_sound`, `verifyBindingStore_sound`, `verify_selfContained_kernel_sound`); `VerifySemantics.lean:5209,5348,5510,5666` |
| `verify{Check,CheckEnv,Eval,Binding}Circuit_sound`, `verifyClaim_kernel_sound`, `runInterleavedCircuit{,With}_bundle`, `execInterleavedFinalLoop_envModelT`, `AssumedStepsSound`, `StepsAssumedWitnessed`, `planInterleavedLoopCircuit_steps_witnessed` | `ConditionalSound.lean:4693` `runInterleavedWith_sound`; `:5130,5285,5459` `verify_{check,checkEnv,eval}_sharded_semantic`; `:5663` `verify_kernel_semantic` |
| `runCertifiedKernel_bundle`, `runCertifiedKernelTrieFrom_bundle` (about deleted, unshipped runners) | the shipped runner is `runCertifiedKernelTrie`: `EvalSound.lean:1315` `runCertifiedKernelTrie_full` |
| EvalSound `verifyEval{Pure,Circuit}_*semantic`, `*_model_eq`, `*_model_eq_of_noBinders`, `runInterleavedCircuit{,With}_full` | `EvalSound.lean:1587,1630,1657` (`verifyEvalStore_selfContained_{sound_semantic,model_eq,groundedEval}`). `model_eq` is unconditional, so it subsumes `_of_noBinders`. |
| PrimEqnsBridge `*_of_checkRoleEquationsPure`, `checkOneRoleEqPure_sound`, `checkEqEvPairs_mem`, `checkRoleEquations{Aux,Pure}_mem`, `primEqnEnv_of_runCertifiedKernelTrie`, `primEqnEnv_of_verifyBindingCircuit`, `bindingRoleShapes_of_checkMinFinal` | shipped binding uses `checkRoleEquationsStrictFO`: `PrimEqnsBridge.lean:2398,2620,2665,2924,2942,3858` |
| WireLift `parseATreeBodyCircuit_refines_getBody`, `parseATree_refines_assumptionTreeDe` (+ `atreeRootCircuit`, `atreeDepth`, `atreeLeaves`) | **none**, see G1 |

The private helper lemmas deleted from Soundness (`advanceAssumed*_noLateAux`,
`indexedFind?_isNone_of_le_ixvm`, `refreshFinalEnvCaps_trie_ixvm`, `absurd_none_eq_some`) were used
only by the deleted theorems.

- **G1 (PRE-EXISTING GAP).** Before the commit, the only theorem relating the claim's
  AssumptionTree byte parser to the official decoder `Ix.AssumptionTree.de` was stated about
  `parseATreeBodyCircuit`. The shipped `parseATreeBodyPure` (`PureVerify.lean:166`) never had one.
  `Frontend/CompiledEndToEnd.lean:2957` (private) relates it only to the local `CanonATree` /
  `parseBodyWithRest` spec. No capstone consumed the deleted theorem, so nothing was lost, but the
  gap is now visible. The proof ports almost verbatim (swap the hash function); worth recording or
  doing.

## 3. Fixtures, control by control

- **Every whole-verifier call was re-pointed at `verify`.** Each pre-commit call to a whole
  `verify*Pure` verifier now goes through `acceptsCheck`, `acceptsCheckEnv`, `acceptsEval` or
  `acceptsBinding` (that is, `verify`), with the same inputs and the same verdict. The one exception
  is the CheckEnv control below.
- **The flipped CheckEnv control is analysed correctly.**
  - Old: `verifyCheckEnvPure` with no assumption tree called
    `collectPureFuel … false true` (`strictOwned = true`).
  - Shipped: `prepareCheckEnvStore` calls `collectStoreFuel s rt pAsm.hasAddr pAsm.hasAddr`
    (`PureVerify.lean:1897`) and `mkWorkItems pAsm.hasAddr`. With no assumption tree,
    `strictOwned = false` (`childEnforce`, `:1499`), so the dependency `identity` is loaded, checked
    and accepted.
  - The deleted twin `verifyCheckEnvWithAsmPure` with `none`, and the Circuit copy
    (`prepareCheckEnvCircuit`, which also used `pAsm.hasAddr`), already behaved like the shipped
    function. Only `verifyCheckEnvPure` was strict.
  - `Fixtures.lean:273-274` now records both sides. The new negative rejects because
    `readConst identity` is `none` during collection.
  - **G2 (PRE-EXISTING GAP).** Nothing proves or documents whether a CheckEnv claim with no
    assumption tree must own a closed set. `docs/claims.md:67` ties margin tables to "the whole
    claimable set of the proven environment". This should be decided and documented, not left as
    test folklore.
- **Dropped guards.** Each was the Pure half of a pair whose Store half survives with the same
  inputs and verdict:
  - 34e: 3 dropped. `rejAdvStore` and `rejCollStore` at `:1727` and below.
  - 34f: 1 dropped. `rejCollEqStore`, `:1778`.
  - 34g: 7 dropped. `:1881` and below. Same payloads and assumption sets; the advice is now in
    `Store.advice`.
  - 34i: 4 dropped. `:2110` and below.
  - 34j: 4 dropped. `:2194` and below.
  - The Pure halves exercised code that never runs, so no coverage of shipped code is lost.
  - In ClaimVerify Section 7, about 35 `*Circuit` conjuncts were dropped and every shipped
    conjunct was kept. The Finding 39 conjuncts `preloadBlockRefsPure` and
    `blockIsModeledWithPreloadPure` moved to `Fixtures.lean:2325` as `preloadBlockRefsStore` and
    `blockIsModeledWithPreloadStore`. They reject because `listAddr` is absent, the intended reason
    (`PureVerify.lean:459,525`).
- **Loader-level calls where a whole-`verify` call was feasible:** none new. The remaining loader
  calls test internal properties that `verify` does not expose: 29b, 30c(2) and 30g
  (`collectStoreFuel` / `collectOwnedSetEnvStoreFuel`), and 33 (`verifyOneModelWitnessStore`).
  Each replaced a loader-level Pure call.
- **Negatives still fail for the intended reason.** Traced:
  - 6: kernel rejects the forged thm value.
  - 7: `readAuth` hash mismatch.
  - 11 new: missing dependency record.
  - 12: `checkEvalEnvPair` normal-form mismatch.
  - 13 (empty table) and 30d (partial table): `allRolesBoundB` false.
  - 13 (bad version): `parseWRoleTableExact` fails.
  - 17: `anyDigestInSet asmSet ownedList` (`:1879`).
  - 18 negative: strict `collectOwnedSetEnvStoreFuel` rejects `identity`, which is neither owned
    nor assumed.
  - 19: Eval normal-form mismatch.
  - 28b and 29c: kernel rejects the forged proof.
  - Finding 39: preload fails on the absent `listAddr`.

  Each negative's sibling positive uses the same helper and store, so the claim wrapper is
  well-formed. Binding has no positive control; I checked `bindingClaim` by hand
  (`Wire.lean:1183`, `PureVerify.lean:2057`): header 232/2, format 4, validator 3, then spec digest
  and binding address. 30c(1) I could not trace fully by reading; it is unchanged from before.

## 4. Helpers

`Frames.params` fills exactly the seven `VerifyParams` fields (`claim`, `consts`, `blobs`, `roles`,
`trees`, `hints` (from `tags`), `advice` (from `models`)). `runVerifyOn` passes
`blake3PureWords p.claim`, which is what `readClaim` checks.

The claim builders match the shipped parsers:
- `checkClaim` and `checkEnvClaim`: `[228|229, 4, v] ++ spec ++ binding ++ 0 ++ target|root ++ (0 | 1 ++ asm)`
  (`parseClaimContext` `ClaimVerify.lean:70`, `prepareCheckStore` `:1731`, `prepareCheckEnvStore` `:1834`).
- `evalClaim`: `prepareEvalStore` with validator 3.
- `bindingClaim`: as traced in section 3.

The test data hashes with `realBlake3`, while `verify` uses `Blake3Linear`. The positive controls
would fail loudly if the two diverged. Positives are genuine accepts of the shipped entry point.

## 5. Other findings (NIT unless noted)

- **Stale generated data (gates red until regenerated; acknowledged in the commit message):**
  - `Tests/Fixtures/*closure-manifest*.txt`: about 100 auxiliary names in the IxVM-C and
    compiled-e2e manifests.
  - `tools/ixvm-c.pin.json`: `closure_blake3`, and possibly `program_blake3` if the compiled
    function names change. That would be a circuit change requiring pin rotation through the
    gate, never a hand edit.
  - `Translate/Slice/Data.lean:6254` `cidTable` (`parseATreeBodyCircuit.match_1`; "generated, do
    not edit"; consumed at runtime by `ixvm-translate-check`).
  - The commit message lists `docs/claim-binders.md`, but I found no deleted name in it.
- **Dangling strings:** `CertifiedBindings23.lean:332-333` `leanNames` lists `hashLeaf33Circuit`
  and `hashNode65Circuit`. Their only consumer is `CertifiedBuild.lean:5079`, a membership theorem
  about the canonical names, so they are harmless but stale. They were left alone because
  `CertifiedBindings23` is in the capstone closure.
- **Stale references in comments the commit edited:**
  - `Fixtures.lean:625` still names the deleted `runCertifiedKernelTrieFrom`.
  - `crates/ix-prover/src/lazy_assumed.rs:3304` now says `ClaimVerify.buildAssumedMutsIndCis`
    uses `piResultSortAssumed`. It does not: that function was dead even before the commit and
    has now been deleted.
- **Leftover wording:**
  - `Fixtures.lean:2041` has a dangling "ACCEPTED by" line break.
  - `IxCCAiur/README.md` still calls ClaimVerify "pure reference entrypoints".
  - The README build example swapped the deleted `Entry.verifyReveal` for `Entry.entryCheckSlice`
    but kept the Reveal-case `/tmp/case.ixi` flow. I could not check by reading that the example
    still works.
- I found no comment that narrates the change.

## Unsettled by reading

Whether all `#guard`s and the RuntimeAudit `run_cmd`s pass. That needs the build, and so far the
expected verdicts rest on manual traces. Whether the IxVM-C program hash changes.
