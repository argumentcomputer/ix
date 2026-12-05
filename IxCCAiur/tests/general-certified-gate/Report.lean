import IxCCAiur.CertifiedBuild

open IxCC.AiurBackend.CertifiedBuild

private def passing : GeneralCertifiedReport where
  shapeCheckCanonOk := true
  noOpaqueOk := true
  noGuessesOk := true
  noCsimpOk := true
  noArrayLimbOk := true
  frontFirMatchesInputOk := true
  noConstFoldOk := true
  fuelEraseOk := true
  deadFieldEraseOk := true
  polyCloneOk := true
  splitProgramOk := true
  worldOk := true
  unfusedOnlyOk := true
  unfusedBigLoweredWorldOk := true
  rootExportOk := true
  ptrEqCtorBoundedOk := true
  guessesCompleteOk := true
  bigCoreOk := true
  exportParamsOk := true
  emptyBindingsOk := true
  p4RootOk := true
  entrySelectedOk := true
  groundCheckOk := true
  allRelTermsOk := true

private def refused (r : GeneralCertifiedReport) (reason : String) : Bool :=
  !r.mandatoryOk && r.failedMandatory == [reason]

#guard passing.mandatoryOk && passing.failedMandatory.isEmpty
#guard refused { passing with bigCoreOk := false } "bigCoreProgram"
#guard refused { passing with exportParamsOk := false } "exportParamsOk"
#guard refused { passing with emptyBindingsOk := false } "emptyBindings"
#guard refused { passing with p4RootOk := false } "p4Root"
#guard refused { passing with entrySelectedOk := false } "entrySelected"
#guard refused { passing with groundCheckOk := false } "groundCheck"
#guard refused { passing with allRelTermsOk := false } "allRelTerms"
