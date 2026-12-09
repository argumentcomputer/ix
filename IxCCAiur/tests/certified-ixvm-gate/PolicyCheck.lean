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
  codecPrimWorldOk := true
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
#guard refused { passingCutover with codecPrimWorldOk := false } "checkCodecPrimWorld"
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
-- Fused 2^39 rowCap parity at fuelEraseMin = 2^62 - 1 when inlinedFnCount <= 2700:
private def fusedIxvm2p39Pin : RowCapPin :=
  { fusedIxvmPin with
    rowCap := 2 ^ 39
    fuelEraseMin := 2 ^ 62 - 1
    inlinedFnCount := 2650
    ptrSlope := 1
    ptrSlack := 45
    romDepth := 2 ^ 39 * 90000
    romDepthPerRow? := some 90000 }
#guard fusedIxvm2p39Pin.isValid
#guard fusedIxvm2p39Pin.admitsLogicalRows (2 ^ 39)
#guard !({ fusedIxvm2p39Pin with inlinedFnCount := 2731 }).isValid
-- Exact +1024 constFold fuel-slack boundary:
#guard checkStaticHfuelParametric false (2 ^ 30)
    (groupedClockBoundVal 3394 5 (2 ^ 30) 63 256 0 0 0 + 1024) 3394 5 63 256 0 0 0 0 true
#guard !checkStaticHfuelParametric false (2 ^ 30)
    (groupedClockBoundVal 3394 5 (2 ^ 30) 63 256 0 0 0 + 1023) 3394 5 63 256 0 0 0 0 true

-- Fused u32_d >= 16 enforcement (`u32SpecDepth = 16`):
#guard checkGroupedCallDepthCap (2 ^ 37) 3394 5 true 16
#guard !checkGroupedCallDepthCap (2 ^ 37) 3394 5 true 0
#guard !checkGroupedCallDepthCap (2 ^ 37) 3394 5 true 15
#guard !({ fusedIxvmPin with u32D := 0 }).isValid
#guard !({ fusedIxvmPin with u32D := 15 }).isValid

-- Mandatory const_fold and optional rom_depth_per_row JSON / pin parity checks:
private def fusedIxvmPinFields : List (String × Lean.Json) :=
  [ ("format", .str "ixcc-aiur-pin/1"),
    ("certified_build", .bool true),
    ("certified_artifact", .bool true),
    ("const_fold", .bool true),
    ("inline_fuse", .bool true),
    ("fuel_erase_min", Lean.toJson (2 ^ 61 : Nat)),
    ("inlined_fn_count", Lean.toJson (3394 : Nat)),
    ("max_expand_depth", Lean.toJson (5 : Nat)),
    ("bind_slope", Lean.toJson (63 : Nat)),
    ("bind_slack", Lean.toJson (256 : Nat)),
    ("ptr_slope", Lean.toJson (0 : Nat)),
    ("ptr_slack", Lean.toJson (0 : Nat)),
    ("rom_depth", Lean.toJson (0 : Nat)),
    ("rom_depth_per_row", Lean.toJson (0 : Nat)),
    ("u32_d", Lean.toJson (16 : Nat)),
    ("row_cap", Lean.toJson (2 ^ 37 : Nat)),
    ("static_hfuel_ok", .bool true) ]

#guard (checkPinJsonRowCap (Lean.Json.mkObj fusedIxvmPinFields) (2 ^ 37)).isOk
-- Missing const_fold refused fail-closed:
#guard !(RowCapPin.fromPinJson (Lean.Json.mkObj (fusedIxvmPinFields.filter (·.1 != "const_fold")))).isOk
-- u32_d = 0 and u32_d = 15 refused when inline_fuse = true:
#guard !(checkPinJsonRowCap
  (Lean.Json.mkObj ((fusedIxvmPinFields.filter (·.1 != "u32_d")) ++ [("u32_d", Lean.toJson (0 : Nat))]))
  (2 ^ 37)).isOk
#guard !(checkPinJsonRowCap
  (Lean.Json.mkObj ((fusedIxvmPinFields.filter (·.1 != "u32_d")) ++ [("u32_d", Lean.toJson (15 : Nat))]))
  (2 ^ 37)).isOk
-- Mismatched rom_depth_per_row refused when ptr_slope = 0:
#guard !(RowCapPin.fromPinJson
  (Lean.Json.mkObj ((fusedIxvmPinFields.filter (·.1 != "rom_depth_per_row")) ++
    [("rom_depth_per_row", Lean.toJson (1 : Nat))]))).isOk
#guard !({ fusedIxvmPin with romDepthPerRow? := some 1 }).isValid
#guard ({ fusedIxvmPin with romDepthPerRow? := some 0 }).isValid
-- Positive & negative rom_depth_per_row checks when ptr_slope > 0:
#guard ({ fusedIxvmPin with
  rowCap := 2 ^ 30, ptrSlope := 1, romDepth := 2 ^ 30 * 3, romDepthPerRow? := some 3 }).isValid
#guard !({ fusedIxvmPin with
  rowCap := 2 ^ 30, ptrSlope := 1, romDepth := 2 ^ 30 * 3, romDepthPerRow? := some 2 }).isValid
