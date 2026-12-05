import IxCCAiur.CertifiedBuild

open IxCC.AiurBackend.CertifiedBuild
open IxCC.AiurBackend.CertifiedBindings23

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
  certifiedBindingsAllowlistOk := true

private def refused (r : GeneralCertifiedReport) (reason : String) : Bool :=
  !r.mandatoryOk && r.failedMandatory == [reason]

#guard passing.mandatoryOk && passing.failedMandatory.isEmpty
#guard refused { passing with bigCoreOk := false } "bigCoreProgram"
#guard refused { passing with exportParamsOk := false } "exportParamsOk"
#guard refused { passing with emptyBindingsOk := false } "emptyBindings"
#guard refused { passing with p4RootOk := false } "p4Root"
#guard refused { passing with certifiedBindingsAllowlistOk := false } "certifiedBindingsAllowlist"

/-- `S8-02`: `CertifiedCutoverReport.mandatoryOk` unconditionally fails closed whenever
`certifiedBindingsAllowlistOk = false`, and reports `"certifiedBindingsAllowlist"`. -/
theorem cutover_refuses_unallowlisted (r : CertifiedCutoverReport)
    (h : r.certifiedBindingsAllowlistOk = false) :
    r.mandatoryOk = false ∧ "certifiedBindingsAllowlist" ∈ r.failedMandatory := by
  constructor
  · simp [CertifiedCutoverReport.mandatoryOk, h]
  · simp [CertifiedCutoverReport.failedMandatory, h]

private def s8Addr1 : IxCC.Ixon.Address := IxCC.Ixon.Address.blake3Pure "s8-02-gate-1".toUTF8
private def s8Addr2 : IxCC.Ixon.Address := IxCC.Ixon.Address.blake3Pure "s8-02-gate-2".toUTF8

#guard checkCertifiedExternalSchedule {} == true
#guard checkCertifiedExternalSchedule { groups := [("g0", ["Prog::f0"])], budget := { maxChips := some 4 } } == true
#guard checkCertifiedExternalSchedule { byAddress := [(s8Addr1, { intrinsic := some "blake3.hash" })] } == false
#guard checkCertifiedExternalSchedule { byFun := [(0, { group := some "g" })] } == false
#guard checkCertifiedExternalSchedule { aiurConfig := { maxDegree := 5 } } == false

#guard checkScheduleBindingsAllowlist
  { byAddress := [(s8Addr1, { intrinsic := some "blake3.hash" })] } [] == false
#guard checkScheduleBindingsAllowlist
  { byAddress := [(s8Addr1, { intrinsic := some "blake3.hash" })] }
  [{ addr := s8Addr2, kind := .blake3Hash }] == false
#guard checkScheduleBindingsAllowlist
  { byAddress := [(s8Addr1, { intrinsic := some "blake3.hash" })] }
  [{ addr := s8Addr1, kind := .blake3Hash }] == true
#guard checkScheduleBindingsAllowlist
  { byAddress := [(s8Addr1, { intrinsic := some "ixvm.io.read_claim" })] }
  [{ addr := s8Addr1, kind := .blake3Hash }] == false
#guard checkScheduleBindingsAllowlist
  { byFun := [(0, { intrinsic := some "blake3.hash" })] }
  [{ addr := s8Addr1, kind := .blake3Hash }] == false
