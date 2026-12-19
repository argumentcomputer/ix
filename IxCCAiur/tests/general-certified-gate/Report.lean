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

-- S8-04 RowCapPin JSON parse & enforcement checks
private def samplePinFields (rowCap : Nat) (staticOk : Bool) : List (String × Lean.Json) :=
  [ ("format", .str "ixcc-aiur-pin/1"),
    ("certified_build", .bool true),
    ("certified_artifact", .bool true),
    ("const_fold", .bool false),
    ("inline_fuse", .bool false),
    ("fuel_erase_min", Lean.toJson (2 ^ 55)),
    ("inlined_fn_count", Lean.toJson 3394),
    ("max_expand_depth", Lean.toJson 5),
    ("bind_slope", Lean.toJson 63),
    ("bind_slack", Lean.toJson 256),
    ("ptr_slope", Lean.toJson 0),
    ("ptr_slack", Lean.toJson 0),
    ("rom_depth", Lean.toJson 0),
    ("u32_d", Lean.toJson 0),
    ("row_cap", Lean.toJson rowCap),
    ("static_hfuel_ok", .bool staticOk) ]

private def samplePinJson (rowCap : Nat) (staticOk : Bool) : Lean.Json :=
  Lean.Json.mkObj (samplePinFields rowCap staticOk)

#guard (checkPinJsonRowCap (samplePinJson (2 ^ 30) true) (2 ^ 30)).isOk == true
#guard (checkPinJsonRowCap (samplePinJson (2 ^ 30) true) (2 ^ 30 + 1)).isOk == false
#guard (checkPinJsonRowCap (samplePinJson (2 ^ 39) true) (2 ^ 30)).isOk == false
#guard (checkPinJsonRowCap (samplePinJson (2 ^ 30) false) 100).isOk == false
-- Mandatory const_fold and optional rom_depth_per_row parity controls:
#guard (checkPinJsonRowCap
  (Lean.Json.mkObj ((samplePinFields (2 ^ 30) true).filter (·.1 != "const_fold")))
  (2 ^ 30)).isOk == false
#guard (checkPinJsonRowCap
  (Lean.Json.mkObj ((samplePinFields (2 ^ 30) true) ++ [("rom_depth_per_row", Lean.toJson (0 : Nat))]))
  (2 ^ 30)).isOk == true
#guard (checkPinJsonRowCap
  (Lean.Json.mkObj ((samplePinFields (2 ^ 30) true) ++ [("rom_depth_per_row", Lean.toJson (1 : Nat))]))
  (2 ^ 30)).isOk == false
