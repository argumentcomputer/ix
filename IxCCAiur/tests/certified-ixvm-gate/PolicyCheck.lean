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

-- Certified optimizer checks (`DeadJpErase` + `--const-fold` + `--inline-fuse` + 8x 2^56 depth cap).
#guard checkNoUncertifiedPassesOpt false false false
#guard !checkNoUncertifiedPassesOpt true false false
#guard !checkNoUncertifiedPassesOpt false true false
#guard !checkNoUncertifiedPassesOpt false false true

private def passingFusedCutover : CertifiedCutoverReport :=
  { passingCutover with base := { passingBase with inlineFuseEnabled := true } }

#guard passingFusedCutover.mandatoryOk && passingFusedCutover.failedMandatory.isEmpty
#guard passingFusedCutover.strictOk && passingFusedCutover.failedStrict.isEmpty

private def fusedIxvmPin : RowCapPin where
  rowCap := 2 ^ 37
  fuelEraseMin := 2 ^ 61
  inlinedFnCount := 3394
  maxExpandDepth := 5
  inlineFuse := true
  bindSlope := 63
  bindSlack := 256
  u32D := 16
  certifiedBuild := true
  certifiedArtifact := true
  staticHfuelOk := true
  constFold := true

#guard fusedIxvmPin.isValid
#guard fusedIxvmPin.admitsLogicalRows (2 ^ 37)
#guard !fusedIxvmPin.admitsLogicalRows (2 ^ 37 + 1)
#guard checkGroupedCallDepthCap (2 ^ 37) 3394 5 true 16
#guard checkStaticHfuelParametric true (2 ^ 37) (2 ^ 61) 3394 5 63 256 0 0 0 16 true
-- 8x 2^56 depth-cap refusal at rowCap = 2^39 (even when fuelEraseMin = 2^63 satisfies hfuel):
#guard checkStaticHfuelParametric true (2 ^ 39) (2 ^ 63) 3394 5 63 256 0 0 0 16 true
#guard !checkGroupedCallDepthCap (2 ^ 39) 3394 5 true 16
#guard !({ fusedIxvmPin with rowCap := 2 ^ 39, fuelEraseMin := 2 ^ 63 }).isValid
-- Exact +1024 constFold fuel-slack boundary:
#guard checkStaticHfuelParametric false (2 ^ 30)
    (groupedClockBoundVal 3394 5 (2 ^ 30) 63 256 0 0 0 + 1024) 3394 5 63 256 0 0 0 0 true
#guard !checkStaticHfuelParametric false (2 ^ 30)
    (groupedClockBoundVal 3394 5 (2 ^ 30) 63 256 0 0 0 + 1023) 3394 5 63 256 0 0 0 0 true
