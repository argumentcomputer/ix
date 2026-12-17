# I5 twins inventory (ClaimVerify / Entry / Schedule)

## Method
- SHIPPED = Lean closure of `IxCCAiur.IxVM.verify` (only root in tools/ixvm-c.pin.json), computed in a
  scratch `lean --run` over the imported env (9179 constants); cross-checked against
  Tests/Fixtures/ixvm-c-closure-manifest.txt (no copy definition or theorem appears there; only
  shared `.match_n` auxiliaries of Circuit defs, which Lean shares with structurally identical shipped
  matchers, plus shipped `recIdxOfPure`, `closeRoleTelescopePure`, `checkOneRoleEqPureStrictFO`).
- CAP = closure of the capstone roots (ConsistencyCorollary, AxiomsTreeSemantics, MutualMemberSemantics,
  PartitionGlue, ConditionalSound, IxVMCertChain, CompiledChain, Compression/Refine/EndToEnd/*, Ix/Cert/**).
  33/55 roots were in the analysed env; the other 22 are covered by the closure manifest.
- True users of non-shipped names: textual references (comments stripped) across all tracked files,
  because shared matchers make Circuit parents look used by shipped code in the Lean graph.
- Keep-fixpoint: a non-shipped name is kept if a kept/shipped/CAP or Fixtures-tested item uses it.

## ClaimVerify.lean top-level declarations: 700
- SHIPPED: 488 (unchanged).
- Non-shipped: 212 = 197 DELETE + 15 KEEP.

### KEEP (independent, non-shipped)
addrListDisjointFrom, addrSetOfDigestList, checkOptExprHash, checkRevealConstant, checkRevealCtors,
checkRevealDef, checkRevealMutEntries, checkRevealRec, checkRevealRecRules, natBit, nthWCtor?,
checkTrailingRest [CAP], evEntriesContainAddr [CAP], evItemsContainAddr [CAP], runInterleaved [CAP].

### DELETE, `*Circuit` family (124)
allIndOwnedRecsMatchBlockCircuit allModeledBlocksHavePriorModelsCircuit allMutsRecsMajorOkCircuit 
allMutsRecsMajorOkCircuitAux anyCtorOwnedCircuit axiomsTreeOkCircuit basisBlockMatchesKindCircuit 
blockIsModeledAtCircuit blockIsModeledCircuit blockIsModeledWithPreloadCircuit blockPromotedToOwnedCircuit 
buildAssumedInlineRecCisCircuit buildAssumedMutsDefnCisCircuit buildAssumedMutsIndCisCircuit 
buildAssumedMutsRecsCisCircuit buildAssumedOneMutsDefnCisCircuit buildAssumedSingletonCisCircuit 
buildAssumedStandaloneRecCisCircuit buildDeclsFromLoadedCircuit buildIndcRecurKeysTreeCircuit 
buildOwnedDeclsAtCircuit buildRecurKeysForIdxsCircuit checkAdviceAddrsClosureCircuit 
checkAdviceRefListCircuit checkOneMutStreamCircuit checkOptExprStreamCircuit checkOwnedPreSlotsAtCircuit 
checkPreSlotDefValCircuit checkPreSlotsMutsDefnLoopCircuit checkProjTargetAssumedModeledCircuit 
checkRevealDefStreamCircuit checkRevealFlag13StreamCircuit checkRevealIndStreamCircuit 
checkRevealRecRulesStreamCircuit checkRevealRecStreamCircuit checkRoleBindingKindsCircuit 
checkTrailingEvalRootCircuit collectAssumedNodeCircuit collectBlockTypeAndCtorKeysCircuit collectCircuitFuel 
collectModeledTypeKeysLoopCircuit collectNestedContainerRefsCircuit collectOwnedNodeCircuit 
collectOwnedSetEnvCircuitFuel collectProjOwnerBlocksCircuit collectRecBlockMetaCircuit 
collectStandaloneRecsCircuit collectWitnessContainerRefBlocksCircuit constHintTagCircuit 
convertAssumedCtorsCircuit convertModelRecBlockCircuit convertMutsDefnBlockCircuit convertMutsIndBlockCircuit 
convertWCtorsCircuit ctorKeysOfRecMajorCircuit findAssumedModeledMajorsCircuit findFirstMutsRecInfoCircuit 
findRecForStructCircuit findRecForStructMutsCircuit finishAssumedRefsCircuit hasOwnedIndProjCircuit 
hasOwnedStandaloneRecCircuit hashLeaf33Circuit hashNode65Circuit hashProjSmallCircuit 
insertBlockIndCtorProjsCircuit insertIndCtorsProjsCircuit isAssumedStepNodeCircuit 
isCanonicalBasisMutsBlockCircuit isCanonicalPUnitMutsBlockCircuit loadAssumptionTreeCircuit loadBlobsCircuit 
loadBlockCachedCircuit loadConstForWitCircuit loadEvProofsCircuit loadModelAdviceCircuit 
loadOneEvConstCircuit loadRoleTableCircuit majorIndInfoCircuit mutCtorProjAddrCircuit 
mutMemberProjAddrCircuit mutRecurKeysCircuit parseATreeBodyCircuit planInterleavedLoopCircuit 
preloadBlockRefsCircuit preloadConstsForWitCircuit preloadIndRefsCircuit prepareCheckCircuit 
prepareCheckEnvCircuit prepareEvalCircuit promoteAssumedModeledLoopCircuit recMatchesBlockCircuit 
resolveEvEntriesCircuit resolveEvItemsCircuit resolveRecurSiblingAddrsCircuit rewriteMutsDefnDeclsCircuit 
roleBindingKindOkCircuit runInterleavedCircuit runInterleavedCircuitWith scanMutsDefnProjMajorsCircuit 
seedCtorsStoredCircuit seedMutsStoredCircuit seedStoredCircuit seedsStoredCircuit shouldSkipAssumedCircuit 
stepAssumedAtCircuit tryProjRewriteDefnCircuit verifyBasisRecPinCircuit verifyBindingCircuit 
verifyCheckCircuit verifyCheckEnvCircuit verifyClaimCircuit verifyContainsCircuit verifyEvalCircuit 
verifyModelWitnessesCircuit verifyOneModelWitnessCircuit verifyPreSlotsSelfContainedCircuit 
verifyPromotedBlockCircuit verifyPromotedBlocksCircuit verifyRevealCircuit verifyRevealStreamCircuit 
wCtorKeysCircuit walkModelDepPathAuxCircuit walkModelDepPathCircuit 

### DELETE, `*Pure` / PureStore family and helpers only they use (73)
PureStore blockIsModeledAt blockIsModeledWithPreloadPure byteListListToDigestList byteListListToList 
checkAdviceAddrsClosurePure checkAdviceRefListPure checkEnvFrontier checkEqEvPairs checkFrontier 
checkMoreMutEntriesStream checkOneRoleEqDefeq checkOneRoleEqProof checkOneRoleEqPure 
checkProjTargetAssumedModeledPure checkRevealCtorsStreamAux checkRevealMutStreamAux checkRoleEquationsAux 
checkRoleEquationsPure claimFrontier collectAssumedNodePure collectOwnedSetEnvPureFuel 
collectProjOwnerBlocksPure collectPureFuel collectWRecRulesShareIdxs collectWRecShareIdxs 
collectWitnessContainerRefBlocksPure evalFrontier findAssumedModeledMajorsPure finishAssumedRefsPure 
hashWordsOfFn listAppendDecl listGetDLevel loadBlobsPure loadBlockCachedPure loadConstForWitPure 
loadEvProofsPure loadModelAdvicePure loadOneEvConstPure mutsTotalCtors noRoleBoundInModelKeysCV 
piResultSortAssumed piResultSortAssumedAux preloadBlockRefsPure preloadConstsForWitPure preloadIndRefsPure 
promoteAssumedModeledLoopPure recMatchesBlockPure runCertifiedKernel runCertifiedKernelTrieFrom 
scanMutsDefnProjMajorsPure skipModelWitnesses storeLookupBytes storeLookupBytesWords storeLookupTag 
storeLookupTagWords structProjGuardJoin structProjGuardsPure structProjGuardsPureAux verifyBindingPure 
verifyCheckEnvPure verifyCheckEnvWithAsmPure verifyCheckPure verifyContainsEntry verifyEvalPure 
verifyModelWitnessesPure verifyOneModelWitnessPure verifyPromotedBlockPure verifyPromotedBlocksPure 
verifyRevealEntry wRecMajorRecurIdx? walkModelDepPathAuxPure walkModelDepPathPure 

### Entry.lean
DELETE: verifyClaim, verifyContains, verifyReveal (IO-intrinsic copies of `verify`'s arms).
KEEP: verifyPure (thin alias of `verify`), entryCheckSlice, entryCheckCoreSlice.

### Schedule.lean
Remove attribute entries naming any deleted constant (235 lines, plus the emptied
`circuit_intrinsic "blake3.hash_proj"` block). Shipped entries untouched.

## Theorems mentioning copies (all NOT on any capstone path; delete)
- Soundness.lean: AssumedStepsSound, StepsAssumedWitnessed, planInterleavedLoopCircuit_steps_witnessed,
  runInterleavedCircuitWith_bundle, runInterleavedCircuit_bundle, runCertifiedKernelTrieFrom_bundle,
  runCertifiedKernel_bundle, verify{Check,CheckEnv,Eval,Binding}Pure_sound,
  verify{Check,CheckEnv,Eval}Circuit_{sound,selfContained_sound}, verifyBindingCircuit_sound,
  verifyClaim_kernel_sound, verifyClaim_selfContained_sound.
- EvalSound.lean: planInterleavedLoopCircuit_steps_witnessed', runInterleavedCircuitWith_full,
  runInterleavedCircuit_full, verifyEvalCircuit_selfContained_sound_semantic{,_model_eq,_model_eq_of_noBinders},
  verifyEvalCircuit_sound_semantic, verifyEvalPure_sound_semantic.
- PrimEqnsBridge.lean: checkEqEvPairs_mem, checkRoleEquationsAux_mem, checkRoleEquationsPure_mem,
  checkOneRoleEqPure_sound, shapes_of_checkRoleEquationsPure, {int,str}PrimEqns_of_checkRoleEquationsPure,
  primEqnEnv_of_checkRoleEquationsPure, primEqnEnv_of_runCertifiedKernelTrie,
  primEqnEnv_of_verifyBindingCircuit, eqStored_of_checkRoleEquationsPure.
- WireLift.lean: atreeRootCircuit, parseATreeBodyCircuit_refines_getBody (+ users found at build).
- Capstone-closure theorems that mention copies only in docstrings: docstring edit only.
No theorem on a capstone path depends on a copy, so no re-statement over `verify` is required.

## Other references
- RuntimeAudit.lean: Entry roots -> verify / verify{Contains,Reveal}Store; drop *Circuit forbidden names.
- CertifiedBindings23.lean:332-333 string list names ClaimVerify.hashLeaf33Circuit (capstone closure
  definition; left unchanged, string only).
- Comment-only: Driver.lean, Ix/Cli/FormalAggregate.lean, crates/ix-prover/src/lazy_assumed.rs,
  crates/aiur/src/execute/demand.rs, IxCCAiur/README.md.

## Expected stale (not edited)
Tests/Fixtures/ixvm-c-closure-manifest.txt and other closure manifests, tools/ixvm-c.pin.json and
schedule pins: shared `.match_n` auxiliary names move when Circuit owners are deleted, and Schedule
entries change.
