import IxCCAiur.CertifiedBuild

open IxCC.AiurBackend.CertifiedBuild

/-! Fail-closed policy checks for `CertifiedCutoverReport` (compiled IxVM `--certified-build`).
Mirrors `IxCCAiur/tests/general-certified-gate/Report.lean`. -/

private def passingBase : CertifiedChecksReport where
  noConstFold := true
  constFoldChangedCount := 0
  fuelEraseOk := true
  deadFieldEraseOk := true
  polyCloneOk := true
  splitProgramOk := true
  bigCoreOk := true
  worldReportOk := true
  typedWorldFinalOk := true
  rawTypedWorldOk := true
  runTierEqOk := true
  runSubOk := true
  kernelPrimWorldOk := true
  emptyBindingsOk := true
  p4RootOk := true
  skipNonProgOk := true
  skipNonIxVMIOOk := true
  noCallsToSkipOk := true
  typedTierPreFuseOk := true
  inlineFuseSideCondOk := true
  prunedFnsOk := true
  onlyPrunedOk := true
  noDollarCallsOk := true
  progNonGenericOk := true
  noDollarMapsOk := true
  libNoProgCallsStrictOk := false
  libNoProgCallsExceptWrapperOk := true
  helpersSelfContainedOk := true
  paramsEntryActive := true
  paramsDescMatchesOk := true
  paramsBigRepCleanOk := true
  paramsFnsOrReadersOk := true
  inlineFuseEnabled := false
  certifiedLinkMode := true
  byteListElimFired := false
  opaqueContainerElimFired := false
  ptrEqWrapFns := []
  anyPtrEqWrapRecursive := false
  ptrEqCtorBoundedOk := true
  totalLinkedBindings := 23
  inlinedBindingsCount := 0

private def passingCutover : CertifiedCutoverReport where
  base := passingBase
  unfusedOnlyOk := true
  fuelFloor55Ok := true
  unfusedBigLoweredWorldOk := true
  blake3WorldOk := true
  ixvmIOWorldOk := true
  aliasSelectedOk := true
  bigCoreLowOk := true
  paramsDescLowMatchesOk := true
  paramsBigRepCleanLowOk := true
  paramsEntryFnOk := true
  paramsAliasOk := true
  frontProvided := true
  frontFirMatchesInputOk := true
  frontPureVerifyRootNameOk := true
  frontPureVerifyCIdsFound := true
  frontPureVerifyArityOk := true
  frontPureVerifyCtorsOk := true
  frontPureVerifyDescOk := true
  frontPureVerifyP4Ok := true
  ptrEqCtorBoundedOk := true
  guessesCompleteOk := true
  bytesPrimWorldOk := true
  noRecursivePtrEqWrapsOk := true

private def refused (r : CertifiedCutoverReport) (reason : String) : Bool :=
  !r.mandatoryOk && r.failedMandatory == [reason]

private def strictRefused (r : CertifiedCutoverReport) (reason : String) : Bool :=
  !r.strictOk && r.failedStrict == [reason]

#guard passingCutover.mandatoryOk && passingCutover.failedMandatory.isEmpty
#guard passingCutover.strictOk && passingCutover.failedStrict.isEmpty
#guard refused { passingCutover with base := { passingBase with noConstFold := false } } "noConstFold"
#guard refused { passingCutover with unfusedOnlyOk := false } "unfusedOnly(!inlineFuse)"
#guard refused { passingCutover with fuelFloor55Ok := false } "fuelFloor>=2^55"
#guard refused { passingCutover with base := { passingBase with paramsEntryActive := false } } "paramsEntryActive"
#guard refused { passingCutover with blake3WorldOk := false } "checkBlake3World"
#guard refused { passingCutover with ixvmIOWorldOk := false } "checkIxvmIOFunctions"
#guard refused { passingCutover with paramsAliasOk := false } "checkParamsAliasWorldStrict"
#guard refused { passingCutover with frontPureVerifyRootNameOk := false } "h3:rootNameVerify"
#guard refused { passingCutover with bytesPrimWorldOk := false } "checkBytesPrimWorld"
#guard refused { passingCutover with noRecursivePtrEqWrapsOk := false } "noRecursivePtrEqWraps"
#guard refused { passingCutover with certifiedBindingsAllowlistOk := false } "certifiedBindingsAllowlist"
#guard strictRefused { passingCutover with certifiedBindingsAllowlistOk := false } "certifiedBindingsAllowlist"
#guard strictRefused { passingCutover with ptrEqCtorBoundedOk := false } "ptrEqCtorBounded"
#guard ({ passingCutover with ptrEqCtorBoundedOk := false }).mandatoryOk
#guard checkNoUncertifiedPasses false false false false
#guard !checkNoUncertifiedPasses true false false false
#guard !checkNoUncertifiedPasses false true false false
#guard !checkNoUncertifiedPasses false false true false
#guard !checkNoUncertifiedPasses false false false true
